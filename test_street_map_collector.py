from street_map_collector import StreetMapCollector
import json
import os


if __name__ == '__main__':
    collector = StreetMapCollector()

    print('【测试1】上海市静安区北站街道')
    info1 = collector.collect_border('北站街道')
    print(f'  名称: {info1["township_name"]}')
    print(f'  adcode: {info1["township_adcode"]}')
    print(f'  级别: {info1["township_level"]}')
    print(f'  中心点: {info1["center_lnglat"]}')
    print(f'  所属区县: {info1["district_name"]} ({info1["district_adcode"]})')
    print(f'  边界点数: {len(info1["border_points"])}')
    print(f'  边界点: {info1["border_points"]}')
