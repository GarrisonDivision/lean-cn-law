"""Compile the source-binding and Article 10 branch guards for the general provisions."""

import subprocess
import unittest
from pathlib import Path


ROOT = Path(__file__).resolve().parents[2]
MODULE = "CnLaw.Semantics.CivilCommercial.ForeignRelated.GeneralProvisions"
CONTRACTS = ROOT / "tests/semantics/ForeignRelatedGeneralProvisions.lean"


class ForeignRelatedGeneralProvisionsTests(unittest.TestCase):
    def test_per_article_sources_and_article10_branches(self):
        self.assertTrue(CONTRACTS.is_file())
        subprocess.run(["lake", "build", MODULE], cwd=ROOT, check=True)
        subprocess.run(["lake", "env", "lean", str(CONTRACTS)], cwd=ROOT, check=True)
