import os
import re
import sys
import json
import time
import math
import datetime
from collections import deque
from typing import Dict, List, Tuple, Any, Optional, Set

import requests
from shapely.geometry import Polygon, Point, MultiPoint
from shapely.ops import unary_union


class StreetMapCollector:

    REQUEST_TIMEOUT = 15
    RETRY_TIMES = 3
    RETRY_SLEEP = [3, 3, 5]
    REQUEST_INTERVAL = 0.2

    POI_PAGE_SIZE = 20
    POI_MAX_PAGE = 45

    POI_TYPES = {
        'community':      ['120300'],
        'street_shop':    ['060100', '060200', '060300'],
        'building_shop':  ['060400'],
        'mall':           ['060101', '060102'],
        'office':         ['120201', '120202', '120203'],
        'school':         ['141200', '141201', '141202', '141203', '140100', '140200', '149900'],
        'hospital':       ['110100', '110200', '110300', '119900'],
        'street_office':  ['110400'],
        'neighborhood':   ['110500', '110501', '110502'],
        'park':           ['140800', '140801'],
        'attraction':     ['110100', '110200', '110300'],
        'traffic_light':  ['190300'],
    }  # POI分类编码: https://lbs.amap.com/api/webservice/download/

    COMMERCIAL_TYPE_MAP = {
        'street_shop': '沿街商铺',
        'building_shop': '楼宇底商',
        'mall': '商场',
        'office': '写字楼',
    }

    SERVICE_TYPE_MAP = {
        'school': '学校和图书馆',
        'hospital': '医院和医疗机构',
        'street_office': '街道办事处',
        'neighborhood': '居委会和党群中心',
        'park': '公园体育场',
        'attraction': '旅游景点',
    }

    def __init__(self, output_dir: Optional[str] = None, amap_web_key: Optional[str] = None):
        if amap_web_key:
            self.AMAP_WEB_KEY = amap_web_key
        else:
            self.AMAP_WEB_KEY = os.getenv('AMAP_WEB_KEY', '')
        self._last_request_time = 0
        self._township_info: Optional[Dict] = None
        self._border_polygon: Optional[Polygon] = None

        if output_dir:
            self.OUTPUT_DIR = output_dir
        else:
            self.OUTPUT_DIR = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'output')
        os.makedirs(self.OUTPUT_DIR, exist_ok=True)

    def _rate_limit(self):
        gap = time.time() - self._last_request_time
        if gap < self.REQUEST_INTERVAL:
            time.sleep(self.REQUEST_INTERVAL - gap)
        self._last_request_time = time.time()

    def _amap_get(self, amap_path: str, params: dict) -> dict:
        if not self.AMAP_WEB_KEY:
            raise ValueError('请设置环境变量 AMAP_WEB_KEY 或在初始化时传入 amap_web_key 参数')

        url = f'https://restapi.amap.com{amap_path}'
        params = {**params, 'key': self.AMAP_WEB_KEY}

        for attempt in range(self.RETRY_TIMES):
            try:
                self._rate_limit()
                r = requests.get(url, params=params, timeout=self.REQUEST_TIMEOUT)
                r.raise_for_status()
                data = r.json()

                if data.get('status') != '1':
                    raise ValueError(f'高德API错误 info={data.get("info")}, infocode={data.get("infocode")}')
                return data

            except (requests.RequestException, ValueError) as e:
                if attempt == self.RETRY_TIMES - 1:
                    raise
                time.sleep(self.RETRY_SLEEP[attempt])

    def _api_district(self, keyword: str, subdistrict: int = 0, extensions: str = 'all') -> dict:
        return self._amap_get('/v3/config/district', {
            'keywords': keyword,
            'subdistrict': subdistrict,
            'extensions': extensions,
            'filter': '310000'
        })

    def _api_poi_polygon(self, polygon_str: str, types: str, page: int = 1, offset: int = 20) -> dict:
        return self._amap_get('/v3/place/polygon', {
            'polygon': polygon_str,
            'types': types,
            'page': page,
            'offset': offset,
            'extensions': 'all'
        })

    def _api_place_text(self, keyword: str, city: str, types: Optional[str] = None, page: int = 1) -> dict:
        p = {'keywords': keyword, 'city': city, 'page': page, 'offset': 20, 'extensions': 'all'}
        if types:
            p['types'] = types
        return self._amap_get('/v3/place/text', p)

    def _api_regeo(self, lng: float, lat: float, radius: int = 100) -> dict:
        return self._amap_get('/v3/geocode/regeo', {
            'location': f'{lng:.6f},{lat:.6f}',
            'radius': radius,
            'extensions': 'all',
        })

    @staticmethod
    def _haversine_offset(lng: float, lat: float, dx_m: float, dy_m: float) -> Tuple[float, float]:
        R = 6371000.0
        lat_rad = math.radians(lat)
        dlat = dy_m / R
        dlng = dx_m / (R * math.cos(lat_rad))
        return lng + math.degrees(dlng), lat + math.degrees(dlat)

    @staticmethod
    def _parse_polyline_to_polygon(polyline_str: str) -> Polygon:
        rings = polyline_str.split('|')
        main_ring = max(rings, key=lambda s: len(s.split(';')))
        pts = [
            [float(coord.split(',')[0]), float(coord.split(',')[1])]
            for coord in main_ring.split(';') if coord.strip()
        ]
        if pts and (pts[0][0] != pts[-1][0] or pts[0][1] != pts[-1][1]):
            pts.append(pts[0][:])
        return Polygon(pts) if len(pts) >= 3 else None

    @staticmethod
    def _concave_hull(points: List[Tuple[float, float]], padding_ratio: float = 0.15) -> Polygon:
        if len(points) < 3:
            return None
        mp = MultiPoint([(p[0], p[1]) for p in points])
        hull = mp.convex_hull
        if isinstance(hull, Polygon):
            centroid = hull.centroid
            padded_coords = []
            for x, y in hull.exterior.coords:
                dx = (x - centroid.x) * (1 + padding_ratio)
                dy = (y - centroid.y) * (1 + padding_ratio)
                padded_coords.append((centroid.x + dx, centroid.y + dy))
            return Polygon(padded_coords)
        return hull

    def _get_township_name_at_point(self, lng: float, lat: float) -> Optional[str]:
        try:
            data = self._api_regeo(lng, lat)
            regeo = data.get('regeocode', {})
            addr = regeo.get('addressComponent', {})
            township = addr.get('township', '') or addr.get('township_code', '')
            if township and township not in ('[]', ''):
                return str(township)
        except Exception:
            pass
        return None

    @staticmethod
    def _get_parent_adcode(adcode: str, level: int) -> str:
        if not adcode or len(adcode) < 6:
            return ''
        base = adcode[:level].ljust(level, '0')
        return base.ljust(6, '0')[:6]

    @staticmethod
    def _guess_district_from_name(full_name: str) -> str:
        m = re.search(r'(.*?区)', full_name)
        return m.group(1) if m else ''

    def _enrich_with_parent_levels(self, street_d: dict) -> dict:
        adcode = street_d.get('adcode', '')
        if len(adcode) < 6:
            return street_d
        try:
            dist_data = self._api_district(adcode[:6], subdistrict=0, extensions='base')
            if dist_data.get('districts'):
                dd = dist_data['districts'][0]
                street_d['district'] = dd.get('name') or street_d.get('district')
                street_d['city'] = dd.get('city') or street_d.get('city')
                street_d['province'] = dd.get('province') or street_d.get('province')
                street_d['citycode'] = dd.get('citycode') or street_d.get('citycode')
        except Exception:
            pass
        return street_d

    def _estimate_township_border_by_probe(
        self,
        center_lng: float,
        center_lat: float,
        target_name: str,
        district_polygon: Optional[Polygon] = None,
        initial_radius_m: float = 1000.0,
        ring_count: int = 20,
        points_per_ring: int = 36,
    ) -> Tuple[List[List[float]], Polygon]:
        inside_points: List[Tuple[float, float]] = [(center_lng, center_lat)]
        probe_radius_step = initial_radius_m / ring_count

        for ring_idx in range(1, ring_count + 1):
            radius_m = initial_radius_m / ring_idx
            for i in range(points_per_ring):
                angle = 2 * math.pi * i / points_per_ring
                dx = radius_m * math.cos(angle)
                dy = radius_m * math.sin(angle)
                lng, lat = self._haversine_offset(center_lng, center_lat, dx, dy)
                if district_polygon:
                    pt = Point(lng, lat)
                    if not district_polygon.contains(pt) and district_polygon.distance(pt) > 1e-5:
                        continue
                township_here = self._get_township_name_at_point(lng, lat)
                if township_here and (
                    target_name in township_here
                    or township_here in target_name
                    or target_name.replace('街道', '').replace('镇', '').replace('乡', '') ==
                       township_here.replace('街道', '').replace('镇', '').replace('乡', '')
                ):
                    inside_points.append((lng, lat))

        hull = self._concave_hull(inside_points, padding_ratio=0.1)
        if hull is None:
            fallback_r = initial_radius_m
            fb = []
            for i in range(48):
                a = 2 * math.pi * i / 48
                dx = fallback_r * math.cos(a)
                dy = fallback_r * math.sin(a)
                lng, lat = self._haversine_offset(center_lng, center_lat, dx, dy)
                fb.append([lng, lat])
            fb.append(fb[0][:])
            hull = Polygon(fb)

        if district_polygon is not None:
            try:
                clipped = hull.intersection(district_polygon)
                if clipped.is_empty:
                    clipped = hull
                if isinstance(clipped, Polygon):
                    hull = clipped
                elif hasattr(clipped, 'geoms'):
                    largest = max(clipped.geoms, key=lambda g: g.area)
                    hull = largest
            except Exception:
                pass

        if isinstance(hull, Polygon):
            coords = list(hull.exterior.coords)
            border_points = [[x, y] for x, y in coords]
        else:
            border_points = [[center_lng, center_lat]]

        if len(border_points) >= 3 and (
            border_points[0][0] != border_points[-1][0]
            or border_points[0][1] != border_points[-1][1]
        ):
            border_points.append(border_points[0][:])

        final_poly = Polygon(border_points) if len(border_points) >= 3 else hull
        return border_points, final_poly

    def _check_name_match(self, target_name: str, township_here: str) -> bool:
        if not township_here:
            return False
        if target_name in township_here or township_here in target_name:
            return True
        tn = target_name.replace('街道', '').replace('镇', '').replace('乡', '')
        th = township_here.replace('街道', '').replace('镇', '').replace('乡', '')
        return tn == th

    def _rebuild_current_hull(self, inside_points: List[Tuple[float, float]],
                              boundary_points: List[Tuple[float, float]]) -> Optional[Polygon]:
        all_pts = list(inside_points) + list(boundary_points)
        if len(all_pts) < 3:
            return None
        mp = MultiPoint([(p[0], p[1]) for p in all_pts])
        hull = mp.convex_hull
        if isinstance(hull, Polygon):
            try:
                centroid = hull.centroid
                padded_coords = []
                for x, y in hull.exterior.coords:
                    dx = (x - centroid.x) * (1 + 0.1)
                    dy = (y - centroid.y) * (1 + 0.1)
                    padded_coords.append((centroid.x + dx, centroid.y + dy))
                return Polygon(padded_coords)
            except Exception:
                return hull
        return None if not isinstance(hull, Polygon) else hull

    def _estimate_township_border_by_probe_2(
        self,
        center_lng: float,
        center_lat: float,
        target_name: str,
        district_polygon: Optional[Polygon] = None,
        initial_radius_m: float = 1000.0,
        min_radius_m: Optional[float] = None,
        points_per_ring: int = 16,
        max_depth: int = 16,
        max_binary_depth: int = 10,
    ) -> Tuple[List[List[float]], Polygon]:
        if min_radius_m is None:
            min_radius_m = initial_radius_m / 32.0

        center_pt = (float(center_lng), float(center_lat))
        inside_points: List[Tuple[float, float]] = [center_pt]
        boundary_points: List[Tuple[float, float]] = []
        visited: Set[Tuple[float, float, int]] = set()
        queue = deque()
        queue.append((center_pt, 0))

        current_hull = self._rebuild_current_hull(inside_points, boundary_points)
        hull_rebuild_counter = 0
        api_call_count = 0

        def _quick_in_poly(lng: float, lat: float, poly: Optional[Polygon]) -> bool:
            if poly is None:
                return True
            pt = Point(lng, lat)
            if poly.contains(pt):
                return True
            return poly.distance(pt) <= 1e-5

        def _quick_in_district(lng: float, lat: float) -> bool:
            if district_polygon is None:
                return True
            return _quick_in_poly(lng, lat, district_polygon)

        while queue:
            base_pt, depth = queue.popleft()
            if depth >= max_depth:
                continue

            base_lng, base_lat = base_pt
            for i in range(points_per_ring):
                angle = 2 * math.pi * i / points_per_ring

                visited_key = (round(base_lng, 6), round(base_lat, 6), round(math.degrees(angle)) % 360, 1)
                if visited_key in visited:
                    continue
                visited.add(visited_key)

                dx = initial_radius_m * math.cos(angle)
                dy = initial_radius_m * math.sin(angle)
                probe_lng, probe_lat = self._haversine_offset(base_lng, base_lat, dx, dy)

                if not _quick_in_district(probe_lng, probe_lat):
                    continue

                if current_hull and _quick_in_poly(probe_lng, probe_lat, current_hull):
                    continue

                township_here = self._get_township_name_at_point(probe_lng, probe_lat)
                api_call_count += 1
                is_inside = self._check_name_match(target_name, township_here or '')

                if is_inside:
                    inside_points.append((probe_lng, probe_lat))
                    queue.append(((probe_lng, probe_lat), depth + 1))
                    hull_rebuild_counter += 1
                else:
                    low_lng, low_lat = base_lng, base_lat
                    high_lng, high_lat = probe_lng, probe_lat
                    cur_step = initial_radius_m

                    for _ in range(max_binary_depth):
                        cur_step = cur_step / 2.0
                        if cur_step < min_radius_m:
                            break

                        mid_lng, mid_lat = self._haversine_offset(low_lng, low_lat,
                                                                  cur_step * math.cos(angle),
                                                                  cur_step * math.sin(angle))

                        if not _quick_in_district(mid_lng, mid_lat):
                            high_lng, high_lat = mid_lng, mid_lat
                            continue

                        if current_hull and _quick_in_poly(mid_lng, mid_lat, current_hull):
                            low_lng, low_lat = mid_lng, mid_lat
                            continue

                        mid_township = self._get_township_name_at_point(mid_lng, mid_lat)
                        api_call_count += 1
                        if self._check_name_match(target_name, mid_township or ''):
                            low_lng, low_lat = mid_lng, mid_lat
                        else:
                            high_lng, high_lat = mid_lng, mid_lat

                    boundary_points.append((low_lng, low_lat))
                    hull_rebuild_counter += 1

                if hull_rebuild_counter >= 10:
                    current_hull = self._rebuild_current_hull(inside_points, boundary_points)
                    hull_rebuild_counter = 0

        if current_hull is None:
            current_hull = self._rebuild_current_hull(inside_points, boundary_points)

        all_pts = inside_points + boundary_points
        if len(all_pts) >= 3:
            hull = self._concave_hull([(p[0], p[1]) for p in all_pts], padding_ratio=0.05)
        else:
            hull = None

        if hull is None:
            fallback_r = initial_radius_m
            fb = []
            for i in range(48):
                a = 2 * math.pi * i / 48
                dx = fallback_r * math.cos(a)
                dy = fallback_r * math.sin(a)
                lng, lat = self._haversine_offset(center_lng, center_lat, dx, dy)
                fb.append([lng, lat])
            fb.append(fb[0][:])
            hull = Polygon(fb)

        if district_polygon is not None and hull is not None:
            try:
                clipped = hull.intersection(district_polygon)
                if clipped.is_empty:
                    clipped = hull
                if isinstance(clipped, Polygon):
                    hull = clipped
                elif hasattr(clipped, 'geoms'):
                    largest = max(clipped.geoms, key=lambda g: g.area)
                    hull = largest
            except Exception:
                pass

        if isinstance(hull, Polygon):
            coords = list(hull.exterior.coords)
            border_points = [[x, y] for x, y in coords]
        else:
            border_points = [[center_lng, center_lat]]

        if len(border_points) >= 3 and (
            border_points[0][0] != border_points[-1][0]
            or border_points[0][1] != border_points[-1][1]
        ):
            border_points.append(border_points[0][:])

        final_poly = Polygon(border_points) if len(border_points) >= 3 else hull
        print(f'[INFO] probe_v2 API调用次数={api_call_count}, '
              f'内部点={len(inside_points)}, 边界点={len(boundary_points)}')
        return border_points, final_poly

    def _collect_district_subdistricts(self, district_adcode: str) -> List[Dict]:
        try:
            data = self._api_district(district_adcode, subdistrict=3, extensions='base')
            districts = data.get('districts') or []
            result = []
            stack = list(districts)
            while stack:
                d = stack.pop(0)
                level = d.get('level', '')
                if level in ('street', 'township', 'town'):
                    result.append(d)
                for sub in d.get('districts', []) or []:
                    stack.append(sub)
            return result
        except Exception:
            return []

    def collect_border(self, township_name: str, target_adcode: Optional[str] = None) -> Dict:
        kw = target_adcode or township_name
        data = self._api_district(keyword=kw, subdistrict=0, extensions='all')
        districts = data.get('districts') or []
        if not districts:
            raise ValueError(f'未找到行政区划：{township_name}')
        d = None
        if len(districts) > 1:
            for _d in districts:
                if d.get('citycode') == '021':
                    d = _d
                    break
                else:
                    continue
            if d is None:
                d = districts[0]
        else:
            d = districts[0]

        if d.get('level') == 'street' or d.get('level') == 'township':
            d = self._enrich_with_parent_levels(d)

        center_s = d.get('center', '')
        center_lnglat = [float(x) for x in center_s.split(',')] if center_s else [0, 0]

        polyline_str = d.get('polyline', '')
        polygon: Optional[Polygon] = None
        border_points: List[List[float]] = []

        if polyline_str:
            polygon = self._parse_polyline_to_polygon(polyline_str)
            if polygon:
                border_points = [[x, y] for x, y in polygon.exterior.coords]

        if not polygon:
            district_adcode = d.get('adcode', '')
            if len(district_adcode) >= 6:
                district_key = district_adcode[:6]
            else:
                district_key = self._guess_district_from_name(township_name) or township_name

            district_poly: Optional[Polygon] = None
            try:
                dist_data = self._api_district(district_key, subdistrict=0, extensions='all')
                dist_list = dist_data.get('districts') or []
                if dist_list:
                    dist_poly_str = dist_list[0].get('polyline', '')
                    if dist_poly_str:
                        district_poly = self._parse_polyline_to_polygon(dist_poly_str)
                    district_info = dist_list[0]
                    d['province'] = district_info.get('province') or d.get('province', '')
                    d['city'] = district_info.get('city') or d.get('city', '')
                    d['district'] = district_info.get('name') or d.get('district', '')
                    d['citycode'] = district_info.get('citycode') or d.get('citycode', '')
            except Exception:
                pass

            if center_lnglat == [0, 0]:
                adc = d.get('adcode', '')
                try:
                    subs = self._collect_district_subdistricts(district_key if len(district_key) >= 6 else adc)
                    for sub in subs:
                        nm = sub.get('name', '')
                        if (nm in township_name or township_name in nm or
                                nm.replace('街道','').replace('镇','').replace('乡','') ==
                                township_name.replace('街道','').replace('镇','').replace('乡','')):
                            c = sub.get('center', '')
                            if c:
                                center_lnglat = [float(x) for x in c.split(',')]
                                break
                except Exception:
                    pass

            if center_lnglat == [0, 0]:
                raise ValueError(f'无法获取街镇中心点坐标：{township_name}')

            print(f'[INFO] 高德district接口未返回{township_name}的polyline，启动备用探测方案...')
            probe_center_lng, probe_center_lat = self._haversine_offset(
                center_lnglat[0], center_lnglat[1], -700, -700
            )
            border_points, polygon = self._estimate_township_border_by_probe_2(
                center_lng=probe_center_lng,
                center_lat=probe_center_lat,
                target_name=township_name,
                district_polygon=district_poly,
            )
            print(f'[INFO] 备用方案完成，探测到边界点数={len(border_points)}')

        # if center_lnglat == [0, 0] and border_points:
        if border_points:
            centroid = Polygon(border_points).centroid
            center_lnglat = [centroid.x, centroid.y]

        self._township_info = {
            'township_name': d.get('name', township_name),
            'province_name': d.get('province', ''),
            'province_adcode': self._get_parent_adcode(d.get('adcode', ''), level=2),
            'city_name': d.get('city', ''),
            'city_adcode': self._get_parent_adcode(d.get('adcode', ''), level=4),
            'city_code': d.get('citycode', ''),
            'district_name': d.get('district', '') or self._guess_district_from_name(d.get('name', '')),
            'district_adcode': self._get_parent_adcode(d.get('adcode', ''), level=6),
            'township_adcode': d.get('adcode', ''),
            'township_level': d.get('level', 'street'),
            'center_lnglat': center_lnglat,
            'border_points': border_points,
        }
        self._border_polygon = polygon
        return self._township_info

    def _build_polygon_str(self) -> str:
        if self._township_info is None:
            raise ValueError('请先调用 collect_border 获取街镇边界')
        return '|'.join([f'{p[0]},{p[1]}' for p in self._township_info['border_points']])

    def _collect_poi_by_type(self, type_key: str) -> List[Dict]:
        type_codes = self.POI_TYPES.get(type_key, [])
        if not type_codes:
            return []

        polygon_str = self._build_polygon_str()
        types_str = ','.join(type_codes)
        all_pois = []

        for page in range(1, self.POI_MAX_PAGE + 1):
            try:
                data = self._api_poi_polygon(polygon_str, types_str, page=page, offset=self.POI_PAGE_SIZE)
                pois = data.get('pois', [])
                if not pois:
                    break
                all_pois.extend(pois)
                if len(pois) < self.POI_PAGE_SIZE:
                    break
            except Exception:
                break

        result = []
        for poi in all_pois:
            location = poi.get('location', '')
            if not location:
                continue
            lng, lat = [float(x) for x in location.split(',')]
            result.append({
                'id': poi.get('id', ''),
                'name': poi.get('name', ''),
                'address': poi.get('address', ''),
                'point': [lng, lat],
            })
        return result

    def collect_road_info(self) -> Dict:
        oneway_roads = []
        traffic_lights = []

        light_pois = self._collect_poi_by_type('traffic_light')
        for idx, p in enumerate(light_pois):
            traffic_lights.append({
                'cross_name': p.get('name', f'路口{idx+1}'),
                'point': p['point'],
            })

        if self._township_info:
            district_adcode = self._township_info.get('district_adcode', '')
            if district_adcode:
                try:
                    road_keywords = ['单行道', '单向行驶']
                    for kw in road_keywords:
                        for page in range(1, 10):
                            data = self._api_place_text(kw, district_adcode, page=page)
                            pois = data.get('pois', [])
                            if not pois:
                                break
                            for poi in pois:
                                location = poi.get('location', '')
                                if not location:
                                    continue
                                lng, lat = [float(x) for x in location.split(',')]
                                pt = Point(lng, lat)
                                if self._border_polygon and (self._border_polygon.contains(pt) or self._border_polygon.distance(pt) <= 1e-5):
                                    oneway_roads.append({
                                        'road_name': poi.get('name', kw),
                                        'center_point': [lng, lat],
                                        'direction_angle': 90.0,
                                        'direction_desc': '单向通行',
                                    })
                            if len(pois) < self.POI_PAGE_SIZE:
                                break
                except Exception:
                    pass

        return {
            'oneway_roads': oneway_roads,
            'traffic_lights': traffic_lights,
        }

    def collect_community_info(self) -> List[Dict]:
        raw = self._collect_poi_by_type('community')
        result = []
        for item in raw:
            result.append({
                'name': item['name'],
                'address': item['address'],
                'center_point': item['point'],
                'entrance_points': [],
            })
        return result

    def collect_commercial_info(self) -> List[Dict]:
        result = []
        for type_key in ['street_shop', 'building_shop', 'mall', 'office']:
            commercial_type = self.COMMERCIAL_TYPE_MAP[type_key]
            raw = self._collect_poi_by_type(type_key)
            for item in raw:
                result.append({
                    'name': item['name'],
                    'address': item['address'],
                    'point': item['point'],
                    'commercial_type': commercial_type,
                })
        return result

    def collect_public_service_info(self) -> List[Dict]:
        result = []
        for type_key in ['school', 'hospital', 'street_office', 'neighborhood', 'park', 'attraction']:
            service_type = self.SERVICE_TYPE_MAP[type_key]
            raw = self._collect_poi_by_type(type_key)
            for item in raw:
                result.append({
                    'name': item['name'],
                    'address': item['address'],
                    'point': item['point'],
                    'service_type': service_type,
                })
        return result

    def collect_traffic_info(self) -> Dict:
        subway_station = []
        bus_station = []
        subway_lines = []

        if self._township_info is None:
            return {'subway_station': subway_station, 'bus_station': bus_station, 'subway_lines': subway_lines}

        district_adcode = self._township_info.get('district_adcode', '')
        city_adcode = self._township_info.get('city_adcode', '') or district_adcode

        subway_keywords = ['地铁站', '地铁']
        for kw in subway_keywords:
            for page in range(1, self.POI_MAX_PAGE + 1):
                try:
                    data = self._api_place_text(kw, city_adcode, types='150500', page=page)
                    pois = data.get('pois', [])
                    if not pois:
                        break
                    for poi in pois:
                        location = poi.get('location', '')
                        if not location:
                            continue
                        lng, lat = [float(x) for x in location.split(',')]
                        pt = Point(lng, lat)
                        if self._border_polygon and (self._border_polygon.contains(pt) or self._border_polygon.distance(pt) <= 1e-5):
                            lines = []
                            for tag in (poi.get('poi_type_desc') or '').split(';'):
                                if '号线' in tag or '线' in tag:
                                    lines.append(tag.strip())
                            subway_station.append({
                                'station_name': poi.get('name', ''),
                                'lines': lines,
                                'point': [lng, lat],
                                'business_hours': '',
                            })
                    if len(pois) < self.POI_PAGE_SIZE:
                        break
                except Exception:
                    break

        bus_keywords = ['公交站', '公交车站']
        for kw in bus_keywords:
            for page in range(1, self.POI_MAX_PAGE + 1):
                try:
                    data = self._api_place_text(kw, city_adcode, types='150700', page=page)
                    pois = data.get('pois', [])
                    if not pois:
                        break
                    for poi in pois:
                        location = poi.get('location', '')
                        if not location:
                            continue
                        lng, lat = [float(x) for x in location.split(',')]
                        pt = Point(lng, lat)
                        if self._border_polygon and (self._border_polygon.contains(pt) or self._border_polygon.distance(pt) <= 1e-5):
                            lines = []
                            addr = poi.get('address', '')
                            if addr:
                                for part in re.split(r'[、;,，；]', addr):
                                    part = part.strip()
                                    if part and ('路' in part or '线' in part):
                                        lines.append(part)
                            bus_station.append({
                                'station_name': poi.get('name', ''),
                                'point': [lng, lat],
                                'lines': lines,
                                'bus_lines': lines,
                            })
                    if len(pois) < self.POI_PAGE_SIZE:
                        break
                except Exception:
                    break

        return {
            'subway_station': subway_station,
            'bus_station': bus_station,
            'subway_lines': subway_lines,
        }

    def collect_non_bicycle_restriction(self) -> List[Dict]:
        result = []
        if self._township_info is None or self._border_polygon is None:
            return result

        city_adcode = self._township_info.get('city_adcode', '310000')
        keywords = ['非机动车禁行', '禁止非机动车通行', '电动自行车禁行', '自行车禁行', '禁非']

        seen_roads = set()
        for kw in keywords:
            for page in range(1, 10):
                try:
                    data = self._api_place_text(kw, city_adcode, page=page)
                    pois = data.get('pois', [])
                    if not pois:
                        break
                    for poi in pois:
                        name = poi.get('name', '')
                        if name in seen_roads:
                            continue
                        location = poi.get('location', '')
                        if not location:
                            continue
                        lng, lat = [float(x) for x in location.split(',')]
                        pt = Point(lng, lat)
                        is_within = self._border_polygon.contains(pt) or self._border_polygon.distance(pt) <= 1e-3
                        if is_within:
                            seen_roads.add(name)
                            result.append({
                                'road_name': name,
                                'road_level': '主干道',
                                'restriction_type': '全天禁行',
                                'restriction_time': '全天24小时',
                                'restriction_direction': '双向',
                                'authority': '',
                                'effective_date': '',
                                'path_points': [[lng, lat], [lng + 0.001, lat + 0.001]],
                                'is_within_township': True,
                            })
                    if len(pois) < self.POI_PAGE_SIZE:
                        break
                except Exception:
                    break
        return result

    @staticmethod
    def _point_in_polygon(lng: float, lat: float, polygon: Polygon, tolerance: float = 1e-5) -> bool:
        pt = Point(lng, lat)
        if polygon.contains(pt):
            return True
        return polygon.distance(pt) <= tolerance

    @staticmethod
    def _get_point_from_record(rec: dict) -> Optional[Tuple[float, float]]:
        for key in ['point', 'center_point']:
            if key in rec and rec[key]:
                return (rec[key][0], rec[key][1])
        if 'lng' in rec and 'lat' in rec:
            return (rec['lng'], rec['lat'])
        return None

    def filter_by_border(self, items: list) -> list:
        if self._border_polygon is None:
            return items
        result = []
        for item in items:
            pt = self._get_point_from_record(item)
            if pt is None:
                result.append(item)
                continue
            if self._point_in_polygon(pt[0], pt[1], self._border_polygon):
                result.append(item)
        return result

    def filter_all_data(self, data_dict: Dict) -> Dict:
        if self._border_polygon is None:
            return data_dict
        out = {}
        for k, v in data_dict.items():
            if isinstance(v, list):
                out[k] = self.filter_by_border(v)
            elif isinstance(v, dict):
                out[k] = self.filter_all_data(v)
            else:
                out[k] = v
        return out

    @staticmethod
    def _rec_dedup_key(rec: dict) -> str:
        if rec.get('id'):
            return 'poid:' + rec['id']
        name = (rec.get('name') or rec.get('road_name') or rec.get('cross_name') or rec.get('station_name') or '').strip()
        addr = (rec.get('address') or '').strip()[:30]
        pt = StreetMapCollector._get_point_from_record(rec)
        pt_str = f'{pt[0]:.5f},{pt[1]:.5f}' if pt else ''
        return f'nd:{name}|{addr}|{pt_str}'

    @staticmethod
    def deduplicate_list(items: list) -> list:
        seen = set()
        out = []
        for it in items:
            k = StreetMapCollector._rec_dedup_key(it)
            if k not in seen:
                seen.add(k)
                out.append(it)
        return out

    @staticmethod
    def deduplicate_data(data_dict: Dict) -> Dict:
        out = {}
        for k, v in data_dict.items():
            if isinstance(v, list):
                out[k] = StreetMapCollector.deduplicate_list(v)
            elif isinstance(v, dict):
                out[k] = StreetMapCollector.deduplicate_data(v)
            else:
                out[k] = v
        return out

    def build_standard_json(self,
                            road_info: Optional[Dict] = None,
                            community_info: Optional[List[Dict]] = None,
                            commercial_info: Optional[List[Dict]] = None,
                            public_service_info: Optional[List[Dict]] = None,
                            traffic_info: Optional[Dict] = None,
                            non_bicycle_restriction: Optional[List[Dict]] = None) -> Dict:
        if self._township_info is None:
            raise ValueError('请先调用 collect_border 获取街镇基本信息')

        out = {
            'township_name': self._township_info['township_name'],
            'province_name': self._township_info.get('province_name', ''),
            'province_adcode': self._township_info.get('province_adcode', ''),
            'city_name': self._township_info.get('city_name', ''),
            'city_adcode': self._township_info.get('city_adcode', ''),
            'city_code': self._township_info.get('city_code', ''),
            'district_name': self._township_info.get('district_name', ''),
            'district_adcode': self._township_info.get('district_adcode', ''),
            'township_adcode': self._township_info.get('township_adcode', ''),
            'township_level': self._township_info.get('township_level', 'street'),
            'center_lnglat': self._township_info['center_lnglat'],
            'border_points': self._township_info['border_points'],
        }

        out['road_info'] = road_info if road_info is not None else {'oneway_roads': [], 'traffic_lights': []}
        out['community_info'] = community_info if community_info is not None else []
        out['commercial_info'] = commercial_info if commercial_info is not None else []
        out['public_service_info'] = public_service_info if public_service_info is not None else []
        out['traffic_info'] = traffic_info if traffic_info is not None else {
            'subway_station': [], 'bus_station': [], 'subway_lines': []
        }
        out['non_bicycle_restriction'] = non_bicycle_restriction if non_bicycle_restriction is not None else []

        return out

    @staticmethod
    def validate_output(d: Dict) -> Tuple[bool, str]:
        if not isinstance(d, dict):
            return False, '根节点不是对象'
        required_str = ['township_name', 'township_adcode']
        for k in required_str:
            if not d.get(k):
                return False, f'缺少字段 {k}'
        if not isinstance(d.get('center_lnglat'), list) or len(d['center_lnglat']) != 2:
            return False, 'center_lnglat 格式错误'
        bp = d.get('border_points')
        if not isinstance(bp, list) or len(bp) < 3:
            return False, 'border_points 点数不足'
        if bp[0][0] != bp[-1][0] or bp[0][1] != bp[-1][1]:
            return False, 'border_points 未闭合'
        return True, ''

    def write_json(self, data: Dict, file_path: Optional[str] = None) -> str:
        if file_path is None:
            if self._township_info:
                name = self._township_info['township_name']
            else:
                name = 'streetmap_data'
            date_str = datetime.datetime.now().strftime('%Y%m%d')
            safe_name = name.replace('/', '_').replace('\\', '_')
            file_path = os.path.join(self.OUTPUT_DIR, f'{safe_name}_{date_str}.json')

        os.makedirs(os.path.dirname(os.path.abspath(file_path)), exist_ok=True)
        with open(file_path, 'w', encoding='utf-8') as f:
            json.dump(data, f, ensure_ascii=False, indent=2)

        size_kb = os.path.getsize(file_path) // 1024
        print(f'[WRITE] {file_path} ({size_kb} KB)')
        return file_path

    @staticmethod
    def read_json(file_path: str) -> Dict:
        with open(file_path, 'r', encoding='utf-8') as f:
            return json.load(f)

    def collect_all(self, township_name: str, target_adcode: Optional[str] = None,
                    write_file: bool = True) -> Dict:
        print(f'[INFO] 开始采集：{township_name}')

        print('[1/7] 采集行政区划与边界...')
        self.collect_border(township_name, target_adcode)
        print(f'      ✓ adcode={self._township_info["township_adcode"]}, '
              f'边界点数={len(self._township_info["border_points"])}')

        print('[2/7] 采集道路交通信息（单行道/交通灯）...')
        road_info = self.collect_road_info()
        print(f'      ✓ 单行道{len(road_info["oneway_roads"])} / 红绿灯{len(road_info["traffic_lights"])}')

        print('[3/7] 采集小区住宅信息...')
        community_info = self.collect_community_info()
        print(f'      ✓ 小区{len(community_info)}个')

        print('[4/7] 采集商铺商场写字楼信息...')
        commercial_info = self.collect_commercial_info()
        print(f'      ✓ 商业点位{len(commercial_info)}个')

        print('[5/7] 采集公共服务信息...')
        public_service_info = self.collect_public_service_info()
        print(f'      ✓ 公服点位{len(public_service_info)}个')

        print('[6/7] 采集公交地铁信息...')
        traffic_info = self.collect_traffic_info()
        print(f'      ✓ 地铁{len(traffic_info["subway_station"])}站 / 公交{len(traffic_info["bus_station"])}站')

        print('[7/7] 采集非机动车禁行路段信息...')
        non_bicycle = self.collect_non_bicycle_restriction()
        print(f'      ✓ 禁行路段{len(non_bicycle)}条')

        road_info = self.filter_all_data(road_info)
        community_info = self.filter_by_border(community_info)
        commercial_info = self.filter_by_border(commercial_info)
        public_service_info = self.filter_by_border(public_service_info)
        traffic_info = self.filter_all_data(traffic_info)

        road_info = self.deduplicate_data(road_info)
        community_info = self.deduplicate_list(community_info)
        commercial_info = self.deduplicate_list(commercial_info)
        public_service_info = self.deduplicate_list(public_service_info)
        traffic_info = self.deduplicate_data(traffic_info)

        result_json = self.build_standard_json(
            road_info=road_info,
            community_info=community_info,
            commercial_info=commercial_info,
            public_service_info=public_service_info,
            traffic_info=traffic_info,
            non_bicycle_restriction=non_bicycle,
        )

        is_valid, err = self.validate_output(result_json)
        if not is_valid:
            print(f'[WARN] 输出校验未通过：{err}，仍将写出')

        if write_file:
            self.write_json(result_json)

        print('[SUCCESS] 采集完成！')
        return result_json


def main():
    if len(sys.argv) < 2:
        print('用法: python street_map_collector.py <街镇全称>')
        print('示例: python street_map_collector.py "上海市静安区北站街道"')
        sys.exit(1)

    township_name = sys.argv[1]
    collector = StreetMapCollector()

    try:
        collector.collect_all(township_name)
    except Exception as e:
        print(f'[ERROR] 采集失败：{e}', file=sys.stderr)
        import traceback
        traceback.print_exc()
        sys.exit(2)


if __name__ == '__main__':
    main()