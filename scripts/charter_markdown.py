"""Write the GitHub readers from the Lean sources: CHARTER.md from a Proviso document, and
COMPLIANCE_POLICY.md from the first surface, whose Verso paragraphs are synchronized too."""
from pathlib import Path
import re
import sys

root = Path(__file__).resolve().parents[1]
operative = re.compile(r'^[ \t]*legal_(rule|limit|fact|powers|recognition|pair|status|definition)\b', re.M)
literal = re.compile(r'^[ \t]*legal_(?:(?:rule|limit|powers|recognition|pair|status|definition) "([\d.]+)"|fact) "([^"\n]+\.)"')
items = re.compile(r'^  \| \w+ => "(To [^"\n]+\.)"$')


def clause_text(code, number):
    paragraphs = []
    prose = []
    for start in operative.finditer(code):
        statement = code[start.start():]
        head = literal.match(statement)
        if not head or (head[1] and head[1] != number):
            sys.exit(f"Unrecognized or misnumbered provision in {number}")
        if start[1] != "powers":
            prose.append(head[2])
            continue
        if prose:
            paragraphs.append(" ".join(prose))
            prose = []
        declaration = statement.split("\n\n", 1)[0]
        _, where, rows = declaration.partition(" where\n")
        entries = [items.fullmatch(row) for row in rows.splitlines()]
        if not where or not entries or not all(entries):
            sys.exit(f"Unrecognized power list in {number}")
        paragraphs.extend([head[2], "\n".join(
            f"{n}. {item[1]}" for n, item in enumerate(entries, 1))])
    if prose:
        paragraphs.append(" ".join(prose))
    return "\n\n".join(paragraphs)


def render(source_path, reader_path):
    source = source_path.read_text()
    parts = re.split(r"(?ms)^(/-!\n.*?^-/)[ \t]*$", source)
    clauses = set()
    covered = 0
    for i, doc in enumerate(parts):
        heading = re.match(r"(/-!\n### (\d+\.\d+) [^\n]+)", doc)
        if not heading:
            continue
        number = heading[2]
        code = parts[i + 1]
        text = clause_text(code, number)
        if not text or number in clauses:
            sys.exit(f"Missing or duplicate clause {number} in {source_path.name}")
        covered += len(operative.findall(code))
        clauses.add(number)
        parts[i] = heading[1] + "\n\n" + text + "\n-/"

    if covered != len(operative.findall(source)):
        sys.exit(f"An operative sentence is outside a numbered clause in {source_path.name}")

    blocks = []
    for part in parts:
        if part.startswith("/-!\n"):
            blocks.append(part[3:-2].strip())
        else:
            code = "\n".join(line for line in part.splitlines()
                             if not line.startswith(("import ", "namespace ", "open ", "end "))).strip()
            if code:
                blocks.append("<details><summary>Lean definitions</summary>\n\n```lean\n" + code + "\n```\n\n</details>")
    name = source_path.relative_to(root)
    return {source_path: "".join(parts), reader_path:
            f"<!-- Generated from {name} -->\n\n" + "\n\n".join(blocks) + "\n"}


hidden = re.compile(r'(import|namespace|open|end)\b')
article = re.compile(r'article (\w+) "([^"]+)"(?: mode \w+)?')
clause = re.compile(r'  clause ([\d.]+) "([^"]+)"')
sentence = re.compile(r'\s*"([^"]+[.:;]|\(\w+\) [^"]+; (?:and|or))"')
item = re.compile(r'(\d+\.|\(\w+\)) ')
preamble = re.compile(r"(?ms)^/-! ## Preamble\n(.*?)\n-/\n")


def details(lines):
    code = "\n".join(lines).strip("\n")
    indent = min((len(l) - len(l.lstrip()) for l in code.splitlines() if l.strip()), default=0)
    code = re.sub(r"\n{3,}", "\n\n", "\n".join(l[indent:] for l in code.splitlines()))
    return f"<details><summary>Lean definitions</summary>\n\n```lean\n{code}\n```\n\n</details>" if code else ""


def render_proviso(source_path, reader_path, title):
    """A Proviso document is its own text. The source is read and never rewritten."""
    source = source_path.read_text()
    opening = preamble.search(source)
    if not opening:
        sys.exit(f"No preamble in {source_path.name}")
    blocks = [f"# {title}", opening[1].strip()]
    paragraphs, code, numbers, current = [], [], set(), None

    def close():
        blocks.extend(text for _, text in paragraphs)
        blocks.append(details(code))
        paragraphs.clear()
        code.clear()

    for n, line in enumerate(preamble.sub("", source).splitlines(), 1):
        if heading := article.fullmatch(line):
            close()
            current = heading[1]
            blocks.append(f"## {heading[1]}. {heading[2]}")
        elif heading := clause.fullmatch(line):
            close()
            if heading[1] in numbers or current is None:
                sys.exit(f"Duplicate or misplaced clause {heading[1]} in {source_path.name}")
            numbers.add(heading[1])
            blocks.append(f"### {heading[1]} {heading[2]}")
        elif re.match(r"\s*(article|clause)\b", line):
            sys.exit(f"Unrecognized heading in {source_path.name}: {line.strip()}")
        elif text := sentence.fullmatch(line):
            kind = "item" if item.match(text[1]) else "prose"
            entry = text[1] if kind == "prose" or text[1][0].isdigit() else "* " + text[1]
            # The sentence that introduces a list starts its own paragraph.
            if paragraphs and paragraphs[-1][0] == kind and not text[1].endswith(":"):
                paragraphs[-1] = (kind, paragraphs[-1][1] + (" " if kind == "prose" else "\n") + entry)
            else:
                paragraphs.append((kind, entry))
        elif re.match(r'\s*("|read as\b|sorry\b(?! owner "))', line):
            sys.exit(f"Unrecognized sentence in {source_path.name}: {line.strip()}")
        elif not hidden.match(line):
            code.append(line)
    close()
    return {reader_path: f"<!-- Generated from {source_path.relative_to(root)} -->\n\n"
            + "\n\n".join(b for b in blocks if b) + "\n"}


files = render_proviso(root / "Charter.lean", root / "CHARTER.md", "Governance charter")
files.update(render(root / "Charter" / "Sanctions.lean", root / "COMPLIANCE_POLICY.md"))
for file, expected in files.items():
    if not file.exists() or file.read_text() != expected:
        if sys.argv[1:] == ["--check"]:
            sys.exit(f"Regenerate {file.name} with python3 scripts/charter_markdown.py")
        file.write_text(expected)
