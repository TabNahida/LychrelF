"""Check the published Markdown, including restrictions applied after GFM parsing."""
from pathlib import Path
import re
import unittest

ROOT = Path(__file__).resolve().parents[1]

# GitHub's math-renderer filters these before conversion to MathML.
BLOCKED = (
    "DeclareMathOperator", "DeclarePairedDelimiters", "renewtagform", "newtagform",
    "colorbox", "fcolorbox", "hphantom", "vphantom", "phantom", "operatorname",
    "Newextarrow", "definecolor", "mathchoice", "unicode", "mmlToken",
)


def commands(text):
    """Ignore translated comments but compare executable examples verbatim."""
    for body in re.findall(r"^(?:```|~~~)(?:bash|sh|python)\n(.*?)^(?:```|~~~)$", text, re.M | re.S):
        yield [line for line in body.splitlines() if not line.startswith("#")]


def base_rows(text):
    for line in text.splitlines():
        if line.startswith("| [") and "ordinary_catalog.json#L" in line:
            fields = line.split("|")
            yield fields[1], "★" in fields[2], fields[3], fields[4], fields[6]
        elif re.match(r"^\| \d+ \|", line) and "../results/" in line:
            fields = line.split("|")
            yield fields[1], "★" in fields[2], fields[3], re.findall(r"\]\(([^)]+)\)", line)


class PublicDocsTests(unittest.TestCase):
    def test_github_math(self):
        # Equation tags can create mlabeledtr rows unsupported by MathML Core.
        unsupported = re.compile(r"\\(?:" + "|".join(BLOCKED) + r"|tag\{)")
        for folder in (ROOT, ROOT / "docs", ROOT / "results"):
            pages = folder.glob("*.md") if folder == ROOT else folder.rglob("*.md")
            for page in pages:
                for i, line in enumerate(page.read_text(encoding="utf-8").splitlines(), 1):
                    if "\\" in line:
                        self.assertNotRegex(line, unsupported, f"{page.relative_to(ROOT)}:{i}")

    def test_chinese_math_delimiters(self):
        # GitHub can leave a literal dollar after full-width punctuation.
        for page in [*ROOT.glob("*.zh-CN.md"), *(ROOT / "docs").rglob("*.zh-CN.md")]:
            self.assertNotRegex(page.read_text(encoding="utf-8"), r"[\u3002\uff0c\u3001\uff08\uff1a\uff1b\uff1f]\$",
                                str(page.relative_to(ROOT)))

    def test_translated_examples(self):
        for stem in ("README", "docs/README", "docs/results", "docs/bases", "docs/commands",
                     "docs/positive-steps", "docs/ternary-lychrel", "docs/native-search",
                     "docs/verified/README"):
            with self.subTest(page=stem):
                en, zh = (ROOT / (stem + ext) for ext in (".md", ".zh-CN.md"))
                original = en.read_text(encoding="utf-8")
                translation = zh.read_text(encoding="utf-8")
                self.assertIn(f"]({zh.name})", original)
                self.assertIn(f"]({en.name})", translation)
                self.assertEqual(list(commands(original)), list(commands(translation)))

    def test_base_index(self):
        en, zh = (list(base_rows((ROOT / "docs" / name).read_text(encoding="utf-8")))
                  for name in ("bases.md", "bases.zh-CN.md"))
        self.assertEqual(len(en), 222)
        self.assertEqual(en, zh)
