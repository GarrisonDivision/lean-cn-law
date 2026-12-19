"""工会法勘误的正反向映射必须对称：漏改、重复与已应用都要被拒绝。

维护者 review（CHANGES_REQUESTED @67d4448b）指出：反向替换对未勘误正文也原样返回，
于是原版与勘误版都能通过同一个来源 pin 校验，"勘误是否真的应用过"无从判断。
"""
from __future__ import annotations

import hashlib
from pathlib import Path
import sys
import unittest

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "scripts"))

from fetch_corpus import (
    TRADE_UNION_CORRECTIONS,
    apply_trade_union_corrections,
    revert_trade_union_corrections,
)

OLD, NEW = TRADE_UNION_CORRECTIONS[0]
FILLER = "第一条 为保障工会在国家政治、经济和社会生活中的地位，制定本法。\n"


def source_text() -> str:
    """模拟源页面原文：含勘误前表述一次。"""
    return FILLER + "第二十条 " + OLD + "\n"


def corrected_text() -> str:
    """模拟公报勘误后的语料：含勘误后表述一次。"""
    return FILLER + "第二十条 " + NEW + "\n"


class ApplyCorrectionsTests(unittest.TestCase):
    def test_normal_text_is_corrected(self):
        out = apply_trade_union_corrections(source_text())
        self.assertIn(NEW, out)
        self.assertNotIn(OLD, out)

    def test_missing_target_is_rejected(self):
        with self.assertRaises(ValueError):
            apply_trade_union_corrections(FILLER)

    def test_duplicate_target_is_rejected(self):
        doubled = FILLER + OLD + "\n" + OLD + "\n"
        with self.assertRaises(ValueError):
            apply_trade_union_corrections(doubled)

    def test_already_corrected_is_rejected(self):
        with self.assertRaises(ValueError):
            apply_trade_union_corrections(corrected_text())


class RevertCorrectionsTests(unittest.TestCase):
    def test_normal_text_is_reverted(self):
        out = revert_trade_union_corrections(corrected_text())
        self.assertIn(OLD, out)
        self.assertNotIn(NEW, out)

    def test_uncorrected_text_is_rejected(self):
        """漏改：正文还是源页面原文时，反向替换不能静默通过。"""
        with self.assertRaises(ValueError):
            revert_trade_union_corrections(source_text())

    def test_duplicate_corrected_text_is_rejected(self):
        doubled = FILLER + NEW + "\n" + NEW + "\n"
        with self.assertRaises(ValueError):
            revert_trade_union_corrections(doubled)

    def test_round_trip_restores_source(self):
        self.assertEqual(revert_trade_union_corrections(apply_trade_union_corrections(source_text())), source_text())


class CorpusContentTests(unittest.TestCase):
    def test_header_records_gazette_basis_and_review_flag(self):
        """语料文件头须写明公报期号、页码，并标注待法学复核。"""
        from corpus_sources import BODY_SEPARATOR
        from fetch_corpus import SPECS, official_markdown_header

        spec = next(s for s in SPECS if s.id == "trade_union_law")
        raw = (ROOT / "corpus" / "trade_union_law.md").read_bytes()
        metadata, separator, _body = raw.partition(BODY_SEPARATOR)
        self.assertTrue(separator, "语料缺少 INFO END 分隔标记")
        header = metadata.decode("utf-8")
        self.assertEqual(header, official_markdown_header(spec), "文件头须与注册 header 一致")
        for fragment in ("2022 年第 1 号", "总号第 355 号", "第 139 页", "needs-legal-review"):
            self.assertIn(fragment, header)

    def test_corpus_holds_corrected_text_exactly_once(self):
        body = (ROOT / "corpus" / "trade_union_law.md").read_text(encoding="utf-8")
        self.assertEqual(body.count(NEW), 1, "语料必须恰好含勘误后文本一次")
        self.assertEqual(body.count(OLD), 0, "语料不得残留勘误前文本")

    def test_revert_restores_pinned_source_body(self):
        """还原后的正文摘要必须与 SPECS 登记的官方 body pin 一致。"""
        from corpus_sources import BODY_SEPARATOR
        from fetch_corpus import SPECS

        spec = next(s for s in SPECS if s.id == "trade_union_law")
        pin = spec.official_source.expected_text_sha256
        raw = (ROOT / "corpus" / "trade_union_law.md").read_bytes()
        _metadata, separator, body = raw.partition(BODY_SEPARATOR)
        self.assertTrue(separator, "语料缺少 INFO END 分隔标记")
        reverted = revert_trade_union_corrections(body.decode("utf-8"))
        self.assertEqual(hashlib.sha256(reverted.encode("utf-8")).hexdigest(), pin)


if __name__ == "__main__":
    unittest.main()
