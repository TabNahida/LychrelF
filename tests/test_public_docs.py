"""Check the published Markdown, including restrictions applied after GFM parsing."""
from collections import Counter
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


def proof_target(url):
    # Numbered sections keep their number but have translated heading slugs.
    url = url.replace(".zh-CN.md", ".md")
    return re.sub(r"(\.md#\d+)-.*$", r"\1", url)


def base_rows(text):
    for line in text.splitlines():
        if re.match(r"^\| \[\d+\]\(\.\./results/[\w-]+\.json#L\d+\)", line):
            fields = line.split("|")
            yield fields[1], "★" in fields[2], fields[3], fields[4], fields[6]
        elif re.match(r"^\| \d+ \|", line) and "../results/" in line:
            fields = line.split("|")
            links = re.findall(r"\]\(([^)]+)\)", line)
            yield fields[1], "★" in fields[2], fields[3], [proof_target(url) for url in links]


def research_content(text):
    """Allow different word order, but keep repeated formulas and all fenced blocks."""
    fences = re.compile(r"^ *(`{3,}|~{3,})(.*?)^ *\1 *$", re.M | re.S)
    blocks = [body for _, body in fences.findall(text)]
    prose = fences.sub("", text)
    formulas = re.findall(r"\$\$[^$]+\$\$|\$[^$\n]+\$", prose)
    return blocks, Counter(formulas)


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
                     "docs/related-research",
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
        self.assertEqual(len(en), 846)
        bases = {int(re.search(r"\d+", row[0])[0]) for row in en}
        self.assertEqual(len(bases), len(en))
        self.assertEqual(sum(b % 2 for b in bases), 147)
        self.assertNotIn(10, bases)
        self.assertTrue({603201, 705351, 705883, 744201, 802801, 803201, 811201,
                         849201, 876139, 960739} <= bases)
        self.assertTrue({254603, 311947, 353219, 423987, 497201} <= bases)
        self.assertTrue({8762, 17666, 22242, 29754, 42626, 63870, 90866} <= bases)
        self.assertEqual(en, zh)

    def test_research_overviews(self):
        # The two editions use different heading slugs but cite the same evidence.
        def references(text):
            links = re.findall(r"\]\(([^)#]+)(?:#[^)]*)?\)", text)
            return Counter(url.replace(".zh-CN.md", ".md") for url in links)

        for stem in ("README", "docs/related-research"):
            with self.subTest(page=stem):
                en, zh = ((ROOT / (stem + ext)).read_text(encoding="utf-8")
                          for ext in (".md", ".zh-CN.md"))
                self.assertEqual(references(en), references(zh))
                self.assertEqual(research_content(en), research_content(zh))
                # GitHub leaves plain inline math in link labels or after a hyphen unrendered.
                for page in (en, zh):
                    self.assertNotRegex(page, r"[A-Za-z]-\$(?!`)|\[[^\[\]\n]*\$[^$\n]+\$[^\[\]\n]*\]\(")

    def test_bilingual_topics(self):
        docs = ROOT / "docs"
        guides = {"README", "bases", "commands", "native-search", "positive-steps", "related-research",
                  "results", "ternary-lychrel", "verified/README", "topics"}
        records = {"experiments", "submission-status"}
        topics = {p.relative_to(docs).as_posix()[:-3] for p in docs.rglob("*.md")
                  if not p.name.endswith(".zh-CN.md")} - guides - records
        for suffix in (".md", ".zh-CN.md"):
            text = (docs / ("topics" + suffix)).read_text(encoding="utf-8")
            rows = [re.findall(r"\]\(([^)]+\.md)\)", line)
                    for line in text.splitlines() if line.startswith("| [")]
            expected = Counter((stem + ".md", stem + ".zh-CN.md") for stem in topics)
            self.assertEqual(Counter(tuple(sorted(row)) for row in rows), expected)

        for stem in sorted(topics):
            with self.subTest(article=stem):
                en = docs / (stem + ".md")
                zh = docs / (stem + ".zh-CN.md")
                original = en.read_text(encoding="utf-8")
                translation = zh.read_text(encoding="utf-8")
                # Some originals are checksum-bound inputs to archived proof packages.
                self.assertIn(f"[English]({en.name})", translation)
                self.assertIn("topics.zh-CN.md)", translation)
                self.assertNotRegex(translation, r"ZX[0-9]+")
                self.assertEqual(research_content(original), research_content(translation))
