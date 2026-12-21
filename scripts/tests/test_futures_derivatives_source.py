"""Replay and wrong-edition rejection for the registered Futures and Derivatives Law source."""
from __future__ import annotations

from dataclasses import replace
import hashlib
import json
from pathlib import Path
import sys
import unittest

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "scripts"))

from corpus_sources import BODY_SEPARATOR, verify_official_corpus
from court_sources import extract_official_text
from fetch_corpus import SPECS, official_markdown_header
from parsers import parse_single_markdown

SOURCE_URL = "https://jdjc.mof.gov.cn/fgzd/202205/t20220518_3811215.htm"


def _spec():
    return next(spec for spec in SPECS if spec.id == "futures_derivatives_law")


def _page_from_body(body: str) -> str:
    """Rebuild the official TRS page layout from the pinned paragraph text."""
    paragraphs = []
    for block in body.strip("\n").split("\n\n"):
        if block.startswith("## "):
            block = block[3:]
        paragraphs.append('<p align="justify">\u3000\u3000' + block + "</p>")
    return (
        '<html><body><div class="box_content"><div class="my_doccontent">'
        '<div class=TRS_Editor><style type="text/css">.TRS_Editor P{font-size:12pt;}</style>'
        + "\n".join(paragraphs)
        + "</div></div></div></body></html>"
    )


class FuturesDerivativesSourceTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.spec = _spec()
        cls.source = cls.spec.official_source
        cls.manifest = json.loads((ROOT / "corpus/manifest.json").read_text(encoding="utf-8"))
        cls.entry = next(e for e in cls.manifest["corpora"] if e["id"] == cls.spec.id)
        cls.raw = (ROOT / cls.entry["local_file"]).read_bytes()
        cls.metadata, cls.separator, cls.body_bytes = cls.raw.partition(BODY_SEPARATOR)
        cls.body = cls.body_bytes.decode("utf-8")

    def test_registered_official_source_matches_manifest_and_pin(self):
        self.assertIsNotNone(self.source)
        self.assertEqual(self.spec.lawrefbook_path, "")
        self.assertEqual(self.source.url, SOURCE_URL)
        self.assertEqual(self.source.body_selector, "class:my_doccontent")
        self.assertEqual(self.entry["source_url"], self.source.url)
        self.assertEqual(self.manifest["schema_version"], "0.1.0")
        self.assertEqual(self.separator, BODY_SEPARATOR)
        self.assertEqual(self.metadata, official_markdown_header(self.spec).encode("utf-8"))
        self.assertRegex(self.source.expected_text_sha256 or "", r"^[0-9a-f]{64}$")
        self.assertEqual(hashlib.sha256(self.body_bytes).hexdigest(), self.source.expected_text_sha256)
        self.assertEqual(self.entry["sha256"], hashlib.sha256(self.raw).hexdigest())
        self.assertEqual(self.entry["bytes"], len(self.raw))
        self.assertEqual(self.entry["lines"], self.raw.count(b"\n"))
        self.assertNotIn(b"\r", self.raw)
        self.assertFalse(self.raw.startswith(b"\xef\xbb\xbf"))
        self.assertEqual(verify_official_corpus(ROOT, self.manifest, [self.spec]), 1)

    def test_pinned_official_page_layout_extracts_the_corpus_body_exactly(self):
        page = _page_from_body(self.body)
        self.assertEqual(extract_official_text(self.source, page), self.body)

    def test_changed_wording_in_same_layout_is_rejected_by_the_pin(self):
        original = "处以二十万元以上二百万元以下的罚款"
        self.assertIn(original, self.body)
        page = _page_from_body(self.body).replace(original, "处以十万元以上一百万元以下的罚款")
        with self.assertRaisesRegex(ValueError, "Official source text drift"):
            extract_official_text(self.source, page)

    def test_other_document_or_missing_end_marker_is_rejected(self):
        unpinned = replace(self.source, expected_text_sha256=None)
        page = _page_from_body(self.body)
        with self.assertRaisesRegex(ValueError, "matches 0"):
            extract_official_text(
                unpinned, page.replace("第一百五十五条 本法自2022年8月1日起施行。", "第一百五十五条 本法自2023年1月1日起施行。"),
            )
        other_law = '<div class="my_doccontent"><p>第一条 为了规范期货交易，制定本条例。</p></div>'
        with self.assertRaisesRegex(ValueError, "matches 0"):
            extract_official_text(unpinned, other_law)
        with self.assertRaisesRegex(ValueError, "No official content body"):
            extract_official_text(unpinned, "<div class=\"other\"><p>第一条 测试。</p></div>")

    def test_article_text_keeps_article_127_liability_band_and_effective_date(self):
        articles = parse_single_markdown(self.spec.id, ROOT / self.entry["local_file"], self.entry["local_file"])
        self.assertEqual([a.article_no for a in articles], list(range(1, 156)))
        article_127 = articles[126]
        self.assertEqual(len(article_127.paragraphs), 4)
        first = article_127.paragraphs[0].text
        self.assertIn("编造、传播虚假信息或者误导性信息，扰乱期货市场、衍生品市场的", first)
        self.assertIn("没有违法所得或者违法所得不足二十万元的，处以二十万元以上二百万元以下的罚款", first)
        self.assertIn("对直接负责的主管人员和其他直接责任人员给予警告，并处以十万元以上一百万元以下的罚款", first)
        article_155 = articles[154]
        self.assertEqual(len(article_155.paragraphs), 1)
        self.assertEqual(article_155.paragraphs[0].text, "本法自2022年8月1日起施行。")


if __name__ == "__main__":
    unittest.main()
