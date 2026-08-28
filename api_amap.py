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


TOWNSHIP_LEVELS = ('street', 'township', 'town', 'village')


class AMapTownshipClient:
    """
    高德地图 - 街镇地理信息获取客户端

    职责（仅此而已）：
    1. 输入区县名/区县adcode → 获取该区县下辖所有街镇的基础信息列表
    2. 对单个街镇 → 通过探测算法获取地理边界（因为高德官方文档明确：街镇级不返回polyline）
    3. 按街镇输出独立的 JSON 文件到指定目录
    """

    # ========== HTTP / 限流 / 重试 配置 ==========
    REQUEST_TIMEOUT = 15
    RETRY_TIMES = 3
    RETRY_SLEEP = [3, 3, 5]
    REQUEST_INTERVAL = 0.2

    # ========== 探测算法默认参数 ==========
    DEFAULT_PROBE_INITIAL_RADIUS_M = 1000.0
    DEFAULT_PROBE_RING_COUNT = 20
    DEFAULT_PROBE_POINTS_PER_RING = 36
    DEFAULT_PROBE_STEP_M = 200.0
    DEFAULT_PROBE_BINARY_SEARCH_DEPTH = 8
    DEFAULT_PROBE_DIRECTIONS_COUNT = 16
    DEFAULT_PROBE_PADDING_RATIO = 0.05

    def __init__(self, output_dir: Optional[str] = None, amap_web_key: Optional[str] = None):
        if amap_web_key:
            self.AMAP_WEB_KEY = amap_web_key
        else:
            self.AMAP_WEB_KEY = os.getenv('AMAP_WEB_KEY', '')
        if not self.AMAP_WEB_KEY:
            raise ValueError('请设置环境变量 AMAP_WEB_KEY 或在初始化时传入 amap_web_key 参数')

        self._last_request_time = 0

        if output_dir:
            self.OUTPUT_DIR = output_dir
        else:
            self.OUTPUT_DIR = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'output')
        os.makedirs(self.OUTPUT_DIR, exist_ok=True)

    # ============================================================
    #  基础工具
    # ============================================================
    def _rate_limit(self):
        gap = time.time() - self._last_request_time
        if gap < self.REQUEST_INTERVAL:
            time.sleep(self.REQUEST_INTERVAL - gap)
        self._last_request_time = time.time()

    def _amap_get(self, amap_path: str, params: dict) -> dict:
        url = f'https://restapi.amap.com{amap_path}'
        params = {**params, 'key': self.AMAP_WEB_KEY}

        for attempt in range(self.RETRY_TIMES):
            try:
                self._rate_limit()
                r = requests.get(url, params=params, timeout=self.REQUEST_TIMEOUT)
                r.raise_for_status()
                data = r.json()

                if data.get('status') != '1':
                    raise ValueError(
                        f'高德API错误 path={amap_path} info={data.get("info")}, infocode={data.get("infocode")}'
                    )
                return data

            except (requests.RequestException, ValueError) as e:
                if attempt == self.RETRY_TIMES - 1:
                    raise
                time.sleep(self.RETRY_SLEEP[attempt])

    @staticmethod
    def _haversine_offset(lng: float, lat: float, dx_m: float, dy_m: float) -> Tuple[float, float]:
        R = 6371000.0
        lat_rad = math.radians(lat)
        dlat = dy_m / R
        dlng = dx_m / (R * math.cos(lat_rad))
        return lng + math.degrees(dlng), lat + math.degrees(dlat)

    @staticmethod
    def _haversine_distance(lng1: float, lat1: float, lng2: float, lat2: float) -> float:
        R = 6371000.0
        phi1, phi2 = math.radians(lat1), math.radians(lat2)
        dphi = math.radians(lat2 - lat1)
        dlmb = math.radians(lng2 - lng1)
        a = math.sin(dphi / 2) ** 2 + math.cos(phi1) * math.cos(phi2) * math.sin(dlmb / 2) ** 2
        return 2 * R * math.asin(math.sqrt(a))

    @staticmethod
    def _polygon_to_wkt_points(poly: Polygon) -> List[List[float]]:
        return [[float(x), float(y)] for x, y in poly.exterior.coords]

    @staticmethod
    def _pad_polygon(poly: Polygon, padding_ratio: float) -> Polygon:
        centroid = poly.centroid
        padded_coords = []
        for x, y in poly.exterior.coords:
            dx = (x - centroid.x) * (1 + padding_ratio)
            dy = (y - centroid.y) * (1 + padding_ratio)
            padded_coords.append((centroid.x + dx, centroid.y + dy))
        return Polygon(padded_coords)

    @staticmethod
    def _parse_polyline_to_polygon(polyline_str: str) -> Optional[Polygon]:
        if not polyline_str:
            return None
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
    def _get_parent_adcode(adcode: str, level: int) -> str:
        if not adcode:
            return ''
        if level == 'province':
            return (adcode[:2] + '0000').ljust(6, '0')
        elif level == 'city':
            return (adcode[:4] + '00').ljust(6, '0')
        elif level == 'district':
            return adcode[:6].ljust(6, '0')
        else:
            raise ValueError(f'unknown level: {level}')

    # ============================================================
    #  高德 API 封装（薄封装 - 仅此层直接调用接口）
    # ============================================================
    def api_district(
        self,
        keyword: str,
        subdistrict: int = 0,
        extensions: str = 'all',
        filter_adcode_prefix: Optional[str] = None,
    ) -> dict:
        params = {
            'keywords': keyword,
            'subdistrict': subdistrict,
            'extensions': extensions,
        }
        if filter_adcode_prefix:
            params['filter'] = filter_adcode_prefix
        return self._amap_get('/v3/config/district', params)

    def api_regeo(self, lng: float, lat: float, radius: int = 100) -> dict:
        return self._amap_get('/v3/geocode/regeo', {
            'location': f'{lng:.6f},{lat:.6f}',
            'radius': radius,
            'extensions': 'all',
        })

    # ============================================================
    #  逆地理编码：点 → 所属街镇名称
    # ============================================================
    def _get_township_name_at_point(self, lng: float, lat: float) -> Optional[str]:
        try:
            data = self.api_regeo(lng, lat)
            regeo = data.get('regeocode', {})
            addr = regeo.get('addressComponent', {})
            township = addr.get('township', '') or addr.get('township_code', '')
            if township and str(township) not in ('[]', '', '[]'):
                return str(township)
        except Exception:
            pass
        return None

    # ============================================================
    #  能力1：通过区县名/区县adcode 获取下属街镇列表
    # ============================================================
    def get_district_info(
        self,
        district_name: Optional[str] = None,
        district_adcode: Optional[str] = None,
    ) -> Dict:
        """
        查询区县自身的完整信息（含polyline，可用于后续探测时作为区域约束）。

        至少传一个参数：district_name 或 district_adcode。
        返回格式示例：
        {
            'district_name': '静安区',
            'district_adcode': '310106',
            'province_name': '上海市',
            'province_adcode': '310000',
            'city_name': '上海市',
            'city_adcode': '310100',
            'city_code': '021',
            'center_lnglat': [121.448232, 31.230416],
            'district_polygon': Optional[Polygon],   # 区县级边界多边形（大多数区县有）
            'raw': dict,                             # 接口原始返回，供调试
        }
        """
        if not district_name and not district_adcode:
            raise ValueError('district_name 和 district_adcode 至少传一个')
        keyword = district_adcode or district_name

        data = self.api_district(keyword=keyword, subdistrict=0, extensions='all')
        districts = data.get('districts', [])
        if not districts:
            raise ValueError(f'未查询到区县信息: keyword={keyword}')

        d = districts[0]
        adcode = d.get('adcode', '')
        polyline_str = d.get('polyline', '')
        poly = self._parse_polyline_to_polygon(polyline_str) if polyline_str else None

        center_raw = d.get('center', '')
        center_lnglat = None
        if center_raw and ',' in str(center_raw):
            c = str(center_raw).split(',')
            center_lnglat = [float(c[0]), float(c[1])]

        return {
            'district_name': d.get('name', ''),
            'district_adcode': adcode,
            'province_name': d.get('province') or None,
            'province_adcode': self._get_parent_adcode(adcode, 'province'),
            'city_name': d.get('city') or None,
            'city_adcode': self._get_parent_adcode(adcode, 'city'),
            'city_code': d.get('citycode', '') or '',
            'center_lnglat': center_lnglat,
            'district_polygon': poly,
            'raw': d,
        }

    def get_district_townships(
        self,
        district_name: Optional[str] = None,
        district_adcode: Optional[str] = None,
    ) -> Tuple[Dict, List[Dict]]:
        """
        输入区县（name 或 adcode 二选一必传），获取：
          1) 区县自身完整信息（同 get_district_info 返回）
          2) 该区县下辖的街镇列表（街道/镇/乡）

        街镇列表每一项格式：
        {
            'township_name': '北站街道',
            'township_adcode': '310106012000',
            'township_level': 'street',           # street / township / town / ...
            'center_lnglat': [121.480922, 31.248387],
            # 继承自父级区县的字段（方便后续单独写JSON时用）：
            'province_name': '上海市', 'province_adcode': '310000',
            'city_name': '上海市', 'city_adcode': '310100', 'city_code': '021',
            'district_name': '静安区', 'district_adcode': '310106',
        }

        返回: (district_info, township_list)
        """
        if not district_name and not district_adcode:
            raise ValueError('district_name 和 district_adcode 至少传一个')
        keyword = district_adcode or district_name

        data = self.api_district(keyword=keyword, subdistrict=2, extensions='all')
        districts = data.get('districts', [])
        if not districts:
            raise ValueError(f'未查询到区县信息: keyword={keyword}')

        d = districts[0]
        adcode = d.get('adcode', '')
        polyline_str = d.get('polyline', '')
        district_poly = self._parse_polyline_to_polygon(polyline_str) if polyline_str else None

        center_raw = d.get('center', '')
        district_center = None
        if center_raw and ',' in str(center_raw):
            c = str(center_raw).split(',')
            district_center = [float(c[0]), float(c[1])]

        district_info = {
            'district_name': d.get('name', ''),
            'district_adcode': adcode,
            'province_name': d.get('province') or None,
            'province_adcode': self._get_parent_adcode(adcode, 'province'),
            'city_name': d.get('city') or None,
            'city_adcode': self._get_parent_adcode(adcode, 'city'),
            'city_code': d.get('citycode', '') or '',
            'center_lnglat': district_center,
            'district_polygon': district_poly,
            'raw': d,
        }

        sub_list = d.get('districts', []) or []
        townships: List[Dict] = []

        for sub in sub_list:
            sub_level = (sub.get('level') or '').lower()
            sub_name = sub.get('name', '')
            sub_adcode = sub.get('adcode', '')
            if sub_level in TOWNSHIP_LEVELS:
                c_raw = sub.get('center', '')
                c_ll = None
                if c_raw and ',' in str(c_raw):
                    c_parts = str(c_raw).split(',')
                    c_ll = [float(c_parts[0]), float(c_parts[1])]
                townships.append({
                    'township_name': sub_name,
                    'township_adcode': sub_adcode,
                    'township_level': sub_level,
                    'center_lnglat': c_ll,
                    'province_name': district_info['province_name'],
                    'province_adcode': district_info['province_adcode'],
                    'city_name': district_info['city_name'],
                    'city_adcode': district_info['city_adcode'],
                    'city_code': district_info['city_code'],
                    'district_name': district_info['district_name'],
                    'district_adcode': district_info['district_adcode'],
                    '_raw': sub,
                })
            elif sub_level == 'street' and False:
                pass

        return district_info, townships

    # ============================================================
    #  能力2：通过探测算法获取单个街镇的地理边界
    #
    #  注意：根据高德官方API文档，街镇级行政区不会返回polyline，
    #        因此必须通过"点探测 + 逆地理编码判定归属 + 多边形拟合"
    #        的方式近似推断边界。
    # ============================================================
    def _quick_in_poly(self, lng: float, lat: float, poly: Optional[Polygon]) -> bool:
        if poly is None:
            return True
        try:
            return poly.contains(Point(lng, lat))
        except Exception:
            return True

    def estimate_township_border_by_probe(
        self,
        township_name: str,
        center_lng: float,
        center_lat: float,
        district_polygon: Optional[Polygon] = None,
        initial_radius_m: float = None,
        directions_count: int = None,
        step_m: float = None,
        binary_search_depth: int = None,
        padding_ratio: float = None,
    ) -> Tuple[List[List[float]], Polygon]:
        """
        通过BFS + 二分边界逼近，估计单个街镇的边界多边形。

        返回:
            border_points: List[List[float]]  边界点坐标列表（可直接序列化写JSON）
            final_poly:    Polygon             由border_points构造的shapely多边形（与border_points对应）
        """
        initial_radius_m = initial_radius_m or self.DEFAULT_PROBE_INITIAL_RADIUS_M
        directions_count = directions_count or self.DEFAULT_PROBE_DIRECTIONS_COUNT
        step_m = step_m or self.DEFAULT_PROBE_STEP_M
        binary_search_depth = binary_search_depth or self.DEFAULT_PROBE_BINARY_SEARCH_DEPTH
        padding_ratio = padding_ratio if padding_ratio is not None else self.DEFAULT_PROBE_PADDING_RATIO

        VISITED_KEY = 3
        visited: Set[Tuple[int, int]] = set()
        inside_points: List[Tuple[float, float]] = []
        boundary_points: List[Tuple[float, float]] = []
        queue: deque = deque()

        def _grid_key(plng, plat):
            return (int(round(plng * 1e5)), int(round(plat * 1e5)))

        def _binary_search_edge(p1_lng, p1_lat, p2_lng, p2_lat, depth):
            low_lng, low_lat = p1_lng, p1_lat
            high_lng, high_lat = p2_lng, p2_lat
            for _ in range(depth):
                mid_lng = (low_lng + high_lng) / 2
                mid_lat = (low_lat + high_lat) / 2
                if not self._quick_in_poly(mid_lng, mid_lat, district_polygon):
                    high_lng, high_lat = mid_lng, mid_lat
                    continue
                nm = self._get_township_name_at_point(mid_lng, mid_lat)
                if nm and township_name in nm:
                    low_lng, low_lat = mid_lng, mid_lat
                else:
                    high_lng, high_lat = mid_lng, mid_lat
            return ((low_lng + high_lng) / 2, (low_lat + high_lat) / 2)

        start_name = self._get_township_name_at_point(center_lng, center_lat)
        if start_name and township_name in start_name:
            visited.add(_grid_key(center_lng, center_lat))
            inside_points.append((center_lng, center_lat))
            queue.append((center_lng, center_lat))

        current_hull: Optional[Polygon] = None
        current_inside_set: Set[Tuple[int, int]] = set()
        current_inside_set.add(_grid_key(center_lng, center_lat))

        processed = 0
        while queue:
            clng, clat = queue.popleft()
            processed += 1

            if processed > 1 and len(inside_points) >= 5:
                if len(inside_points) % 20 == 0:
                    try:
                        mp = MultiPoint([(p[0], p[1]) for p in inside_points])
                        current_hull = mp.convex_hull
                    except Exception:
                        current_hull = None

            for i in range(directions_count):
                angle = 2 * math.pi * i / directions_count
                dlng_off = math.cos(angle)
                dlat_off = math.sin(angle)

                max_radius_m = initial_radius_m
                if current_hull is not None and isinstance(current_hull, Polygon):
                    ext = list(current_hull.exterior.coords)
                    max_d = 0.0
                    for x, y in ext:
                        d = self._haversine_distance(clng, clat, x, y)
                        if d > max_d:
                            max_d = d
                    if max_d > 0:
                        max_radius_m = max(max_radius_m, max_d * 1.2)

                prev_inside = True
                prev_lng, prev_lat = clng, clat
                steps = int(math.ceil(max_radius_m / step_m))
                for s in range(1, steps + 1):
                    r_m = s * step_m
                    plng, plat = self._haversine_offset(clng, clat, r_m * dlng_off, r_m * dlat_off)
                    gk = _grid_key(plng, plat)

                    if not self._quick_in_poly(plng, plat, district_polygon):
                        if prev_inside:
                            ep = _binary_search_edge(prev_lng, prev_lat, plng, plat, binary_search_depth)
                            boundary_points.append(ep)
                        break

                    if gk in visited:
                        prev_inside = (gk in current_inside_set)
                        if prev_inside:
                            prev_lng, prev_lat = plng, plat
                        continue

                    visited.add(gk)
                    nm = self._get_township_name_at_point(plng, plat)
                    is_inside = bool(nm and township_name in nm)

                    if is_inside:
                        inside_points.append((plng, plat))
                        current_inside_set.add(gk)
                        queue.append((plng, plat))
                        prev_inside = True
                        prev_lng, prev_lat = plng, plat
                    else:
                        if prev_inside:
                            ep = _binary_search_edge(prev_lng, prev_lat, plng, plat, binary_search_depth)
                            boundary_points.append(ep)
                        prev_inside = False
                        break

        all_points = list(inside_points) + list(boundary_points)
        if len(all_points) < 3:
            raise ValueError(f'探测街镇边界失败：有效点不足3个（township_name={township_name}）')

        try:
            mp = MultiPoint([(p[0], p[1]) for p in all_points])
            hull = mp.convex_hull
            if isinstance(hull, Polygon):
                final_poly = self._pad_polygon(hull, padding_ratio)
            else:
                final_poly = hull.buffer(padding_ratio)
                if isinstance(final_poly, Polygon):
                    pass
                else:
                    final_poly = Polygon(list(final_poly.exterior.coords))
        except Exception:
            final_poly = Polygon(all_points[:3] + all_points[:1])

        border_points = self._polygon_to_wkt_points(final_poly)

        return border_points, final_poly

    # ============================================================
    #  JSON 序列化 / 文件输出
    # ============================================================
    @staticmethod
    def _build_township_json_dict(
        township_meta: Dict,
        border_points: List[List[float]],
    ) -> Dict:
        return {
            'township_name': township_meta['township_name'],
            'province_name': township_meta.get('province_name'),
            'province_adcode': township_meta.get('province_adcode', ''),
            'city_name': township_meta.get('city_name'),
            'city_adcode': township_meta.get('city_adcode', ''),
            'city_code': township_meta.get('city_code', ''),
            'district_name': township_meta.get('district_name'),
            'district_adcode': township_meta.get('district_adcode', ''),
            'township_adcode': township_meta.get('township_adcode', ''),
            'township_level': township_meta.get('township_level', ''),
            'center_lnglat': township_meta.get('center_lnglat'),
            'border_points': border_points,
        }

    def _output_file_path(self, township_name: str, date_suffix: Optional[str] = None) -> str:
        if date_suffix is None:
            date_suffix = datetime.date.today().strftime('%Y%m%d')
        safe_name = re.sub(r'[\\/:*?"<>|]', '_', township_name)
        return os.path.join(self.OUTPUT_DIR, f'{safe_name}_{date_suffix}.json')

    def save_township_json(
        self,
        township_meta: Dict,
        border_points: List[List[float]],
        date_suffix: Optional[str] = None,
    ) -> str:
        d = self._build_township_json_dict(township_meta, border_points)
        path = self._output_file_path(township_meta['township_name'], date_suffix)
        with open(path, 'w', encoding='utf-8') as f:
            json.dump(d, f, ensure_ascii=False, indent=2)
        return path

    # ============================================================
    #  主入口：批量获取区县下所有街镇 + 探测边界 + 写JSON
    # ============================================================
    def collect_district_townships(
        self,
        district_name: Optional[str] = None,
        district_adcode: Optional[str] = None,
        skip_existing: bool = True,
        date_suffix: Optional[str] = None,
        only_collect_list: bool = False,
        probe_kwargs: Optional[Dict[str, Any]] = None,
    ) -> Dict:
        """
        批量收集指定区县下辖的所有街镇。

        Args:
            district_name:    区县名（例："静安区"），与 district_adcode 二选一
            district_adcode:  区县adcode（例："310106"）
            skip_existing:    output目录已有JSON的街镇是否跳过（断点续跑）
            date_suffix:      输出文件名日期后缀，默认今天 YYYYMMDD
            only_collect_list:
                True  → 仅获取街镇列表（不调用探测，不写JSON，极快，几毫秒）
                False → 对每个街镇进行边界探测 + 写JSON（慢，取决于街镇数量和探测参数）
            probe_kwargs:     覆盖探测算法默认参数，例:
                              {'initial_radius_m': 1500, 'directions_count': 32}

        Returns:
            {
                'district_info': Dict,                # 区县自身信息
                'township_list': List[Dict],          # 全部街镇列表（含meta）
                'results': [                          # 仅 only_collect_list=False 时有内容
                    {
                        'township_name': '北站街道',
                        'status': 'OK' | 'SKIP' | 'FAIL',
                        'border_points_count': 31,
                        'file_path': 'output/北站街道_20260828.json',
                        'error': None | str,
                        'elapsed_seconds': 178.3,
                    },
                    ...
                ],
                'summary': {
                    'total': 13,
                    'ok': 12,
                    'skip': 0,
                    'fail': 1,
                    'failures': [('天目西路街道', '错误原因')],
                }
            }
        """
        district_info, township_list = self.get_district_townships(district_name, district_adcode)
        district_poly: Optional[Polygon] = district_info.get('district_polygon')

        if date_suffix is None:
            date_suffix = datetime.date.today().strftime('%Y%m%d')

        result = {
            'district_info': {k: v for k, v in district_info.items() if k != 'raw' and k != 'district_polygon'},
            'township_list': [{k: v for k, v in t.items() if k != '_raw'} for t in township_list],
            'results': [],
            'summary': {
                'total': len(township_list),
                'ok': 0,
                'skip': 0,
                'fail': 0,
                'failures': [],
            },
        }

        if only_collect_list:
            return result

        district_poly_ref = district_poly
        probe_kwargs = probe_kwargs or {}

        for idx, ts in enumerate(township_list, 1):
            tname = ts['township_name']
            print(f'[{idx}/{len(township_list)}] 处理: {tname}')
            t0 = time.time()

            file_path = self._output_file_path(tname, date_suffix)
            if skip_existing and os.path.exists(file_path):
                print(f'  └─ SKIP: 文件已存在 {file_path}')
                result['summary']['skip'] += 1
                result['results'].append({
                    'township_name': tname,
                    'status': 'SKIP',
                    'border_points_count': None,
                    'file_path': file_path,
                    'error': None,
                    'elapsed_seconds': 0.0,
                })
                continue

            center = ts.get('center_lnglat')
            if not center:
                err_msg = '缺少中心点坐标'
                print(f'  └─ FAIL: {err_msg}')
                result['summary']['fail'] += 1
                result['summary']['failures'].append((tname, err_msg))
                result['results'].append({
                    'township_name': tname,
                    'status': 'FAIL',
                    'border_points_count': None,
                    'file_path': None,
                    'error': err_msg,
                    'elapsed_seconds': time.time() - t0,
                })
                continue

            try:
                border_points, _poly = self.estimate_township_border_by_probe(
                    township_name=tname,
                    center_lng=center[0],
                    center_lat=center[1],
                    district_polygon=district_poly_ref,
                    **probe_kwargs,
                )
                saved_path = self.save_township_json(ts, border_points, date_suffix)
                elapsed = time.time() - t0
                print(f'  └─ OK: 边界点={len(border_points)}个, 耗时={elapsed:.1f}s, 输出={saved_path}')
                result['summary']['ok'] += 1
                result['results'].append({
                    'township_name': tname,
                    'status': 'OK',
                    'border_points_count': len(border_points),
                    'file_path': saved_path,
                    'error': None,
                    'elapsed_seconds': elapsed,
                })
            except Exception as e:
                elapsed = time.time() - t0
                err_msg = f'{type(e).__name__}: {e}'
                print(f'  └─ FAIL: {err_msg}')
                result['summary']['fail'] += 1
                result['summary']['failures'].append((tname, err_msg))
                result['results'].append({
                    'township_name': tname,
                    'status': 'FAIL',
                    'border_points_count': None,
                    'file_path': None,
                    'error': err_msg,
                    'elapsed_seconds': elapsed,
                })

        s = result['summary']
        print(f'\n{"=" * 60}')
        print(f'区县: {district_info["district_name"]} ({district_info["district_adcode"]})')
        print(f'汇总: 合计{s["total"]} | 成功{s["ok"]} | 跳过{s["skip"]} | 失败{s["fail"]}')
        if s['failures']:
            print('失败清单:')
            for n, err in s['failures']:
                print(f'  - {n}: {err}')
        print(f'{"=" * 60}')

        return result


if __name__ == '__main__':
    """
    命令行使用示例：

    1) 仅列出静安区下所有街镇（不探测，快速）:
       python api_amap.py list 静安区

    2) 收集静安区下所有街镇（探测边界 + 写JSON，慢）:
       python api_amap.py collect 静安区

    3) 用 adcode + 自定义输出目录:
       python api_amap.py collect 310106 --output-dir ./output/jingan
    """
    def _main():
        import argparse
        parser = argparse.ArgumentParser(description='高德地图 - 街镇地理信息批量获取')
        parser.add_argument('action', choices=['list', 'collect'],
                            help='list=仅列街镇列表; collect=探测边界+写JSON')
        parser.add_argument('district', help='区县名或区县adcode，例：静安区 / 310106')
        parser.add_argument('--output-dir', default=None, help='输出目录（默认 ./output）')
        parser.add_argument('--key', default=None, help='高德Web服务Key（默认读环境变量AMAP_WEB_KEY）')
        parser.add_argument('--no-skip', action='store_true', help='不跳过已存在的JSON（默认跳过）')
        parser.add_argument('--date-suffix', default=None, help='文件名日期后缀（默认今天）')

        parser.add_argument('--probe-radius', type=float, default=None,
                            help='探测：初始半径（米），默认1000')
        parser.add_argument('--probe-directions', type=int, default=None,
                            help='探测：BFS每点方向数，默认16')
        parser.add_argument('--probe-step', type=float, default=None,
                            help='探测：步长（米），默认200')
        parser.add_argument('--probe-depth', type=int, default=None,
                            help='探测：二分搜索深度，默认8')
        parser.add_argument('--probe-padding', type=float, default=None,
                            help='探测：凸包外扩比例，默认0.05')
        args = parser.parse_args()

        client = AMapTownshipClient(output_dir=args.output_dir, amap_web_key=args.key)

        is_adcode = args.district.isdigit() and len(args.district) >= 6
        dn = None if is_adcode else args.district
        da = args.district if is_adcode else None

        probe_kwargs = {}
        for k, v in [
            ('initial_radius_m', args.probe_radius),
            ('directions_count', args.probe_directions),
            ('step_m', args.probe_step),
            ('binary_search_depth', args.probe_depth),
            ('padding_ratio', args.probe_padding),
        ]:
            if v is not None:
                probe_kwargs[k] = v

        if args.action == 'list':
            di, tl = client.get_district_townships(dn, da)
            print(f'\n区县: {di["district_name"]} adcode={di["district_adcode"]}')
            print(f'下辖街镇: {len(tl)} 个\n')
            for i, t in enumerate(tl, 1):
                c = t.get('center_lnglat')
                c_str = f'({c[0]:.6f}, {c[1]:.6f})' if c else 'N/A'
                print(f'  {i:2d}. {t["township_name"]:12s}  level={t["township_level"]:8s}  '
                      f'adcode={t["township_adcode"]:12s}  center={c_str}')
        else:
            result = client.collect_district_townships(
                district_name=dn,
                district_adcode=da,
                skip_existing=not args.no_skip,
                date_suffix=args.date_suffix,
                probe_kwargs=probe_kwargs if probe_kwargs else None,
            )

    _main()