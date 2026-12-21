"""Regression checks for the Commercial Bank Law corpus and Article 23 source binding."""
from __future__ import annotations

import hashlib
import json
import re
import sys
import unittest
from dataclasses import replace
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from court_sources import extract_official_text
from fetch_corpus import SPECS


ROOT = Path(__file__).resolve().parents[2]
SPEC = next(spec for spec in SPECS if spec.id == "commercial_bank_law")


class CommercialBankLawSourceTest(unittest.TestCase):
    def test_registered_start_is_the_body_chapter_not_the_toc_or_first_article(self):
        source = SPEC.official_source
        self.assertIsNotNone(source)
        self.assertEqual(source.body_selector, "class:law_bt0")
        self.assertEqual(source.start_marker, "第一章 总则")
        self.assertEqual(source.start_occurrence, 2)
        self.assertEqual(source.end_marker, "第九十五条")

    def test_extractor_skips_toc_and_keeps_body_heading_items_and_final_article(self):
        source = replace(SPEC.official_source, expected_text_sha256=None)
        html = (
            '<div class="header"><p>第一条 站外链接</p></div>'
            '<div class="article"><div class="law_bt0">'
            '<p>中华人民共和国商业银行法</p><p>目录</p>'
            '<p>第一章&nbsp;总则</p><p>第二章&nbsp;设立和组织机构</p>'
            '<p>第一章&nbsp;总则</p>'
            '<p>第一条&nbsp;正文首条。</p>'
            '<p>第三条&nbsp;可以经营：</p><p>（一）吸收公众存款；</p>'
            '<p>（二）发放贷款。</p>'
            '<p>第九十五条&nbsp;本法自2015年10月1日起施行。</p>'
            '</div><p>免责声明不纳入正文</p></div>'
        )
        self.assertEqual(
            extract_official_text(source, html),
            "## 第一章 总则\n\n第一条 正文首条。\n\n"
            "第三条 可以经营：\n\n（一）吸收公众存款；\n\n（二）发放贷款。\n\n"
            "第九十五条 本法自2015年10月1日起施行。\n",
        )

    def test_generated_corpus_matches_pin_manifest_and_official_layout(self):
        source = SPEC.official_source
        path = ROOT / "corpus" / SPEC.local_file
        raw_bytes = path.read_bytes()
        raw = raw_bytes.decode("utf-8")
        self.assertNotIn("\r", raw)
        header, body = raw.split("<!-- INFO END -->\n\n", 1)
        self.assertEqual(header, (
            "# 中华人民共和国商业银行法\n\n"
            f"来源：{source.url}\n\n"
            "文号：1995年5月10日第八届全国人民代表大会常务委员会第十三次会议通过；"
            "版本日期：2015-08-29；生效日期：2015-10-01。\n\n"
        ))
        self.assertEqual(hashlib.sha256(body.encode("utf-8")).hexdigest(),
                         source.expected_text_sha256)
        self.assertEqual(source.expected_text_sha256,
                         "0ca18d3ffb20ec5e5a85f87f475e9ae1bb5ee88370ddf0deb6902229caba70e2")
        self.assertTrue(body.startswith("## 第一章 总则\n\n第一条 为了保护商业银行"))
        self.assertIn("第三条 商业银行可以经营下列部分或者全部业务：\n\n（一）吸收公众存款；\n\n（二）", body)
        self.assertIn("（十四）经国务院银行业监督管理机构批准的其他业务。\n\n经营范围", body)
        self.assertIn(
            "商业银行及其分支机构自取得营业执照之日起无正当理由超过六个月未开业的，"
            "或者开业后自行停业连续六个月以上的，由国务院银行业监督管理机构吊销其经营许可证，并予以公告。",
            body,
        )
        self.assertTrue(body.endswith(
            "## 第九章 附则\n\n第九十一条 本法施行前，按照国务院的规定经批准设立的商业银行不再办理审批手续。\n\n"
            "第九十二条 外资商业银行、中外合资商业银行、外国商业银行分行适用本法规定，法律、行政法规另有规定的，依照其规定。\n\n"
            "第九十三条 城市信用合作社、农村信用合作社办理存款、贷款和结算等业务，适用本法有关规定。\n\n"
            "第九十四条 邮政企业办理商业银行的有关业务，适用本法有关规定。\n\n"
            "第九十五条 本法自2015年10月1日起施行。\n"
        ))
        self.assertEqual(len(re.findall(r"^第[零〇一二三四五六七八九十百]+条 ", body, re.M)), 95)
        manifest = json.loads((ROOT / "corpus" / "manifest.json").read_text(encoding="utf-8"))
        entry = next(item for item in manifest["corpora"] if item["id"] == SPEC.id)
        self.assertEqual(entry["sha256"], hashlib.sha256(raw_bytes).hexdigest())
        self.assertEqual(entry["bytes"], len(raw_bytes))
        self.assertEqual(entry["lines"], raw.count("\n"))


if __name__ == "__main__":
    unittest.main()
