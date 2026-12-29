#!/usr/bin/env python3
"""Build a browsable, offline edition of the project documentation."""

import html
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
from dataclasses import dataclass
from functools import lru_cache
from html.parser import HTMLParser
from pathlib import Path
from urllib.parse import quote, unquote, urlsplit, urlunsplit

ROOT = Path(__file__).resolve().parents[1]
OUTPUT = ROOT / "target/book"
READER = (
    "markdown+gfm_auto_identifiers-raw_html-native_divs-native_spans"
    "-markdown_in_html_blocks-raw_tex-raw_attribute"
)
GUIDE = {
    "README.md": "Overview",
    "docs/vision.md": "A compiler for mathematical physics",
    "docs/protocol.md": "Signed words and certificates",
    "docs/groups.md": "Stabilisers and symmetry",
    "docs/networks.md": "Port networks",
    "docs/paired.md": "Twenty ports, forty-two diagrams",
    "docs/plan.md": "Algorithm roadmap",
    "docs/handoff.md": "Handoff and verification status",
    "docs/qed-programme.md": "Three-loop photon scattering",
    "CONTRIBUTING.md": "Reproducing the checks",
    "docs/reading.md": "Building the reading edition",
}
PROOFS = {
    "README.md": "Proof index",
    "answer.md": "Verifier contract",
    "action.md": "Validation and signed action",
    "orbit.md": "Orbit certificates",
    "signed.md": "Sign transport and cancellation",
    "existence.md": "Certificate existence",
    "search.md": "Bounded FIFO search",
    "extract.md": "Certificate extraction",
    "solve.md": "Reference solver",
    "fixed.md": "Fixed words",
    "cyclic.md": "Actions with one generator",
    "composition.md": "Successive stabilisers",
    "order.md": "Exact counts",
    "skeleton.md": "Transport between inputs",
    "gauge-descent.md": "Solve at one object per orbit",
    "schreier.md": "Schreier generators",
    "chain.md": "Stabiliser chains",
    "build-chain.md": "Building a stabiliser chain",
    "network.md": "Signed port moves",
    "alternating.md": "Alternating cycles",
    "wiring.md": "Classifying paired wirings",
    "cycle-symmetry.md": "Symmetries of alternating cycles",
    "partitions.md": "Counting partitions",
    "paired.md": "Stabilisers and surviving classes",
    "wiring-orbit.md": "Counting labelled wirings",
    "successor.md": "Streaming partitions",
    "pair-check.md": "Complete paired verification",
}


def pandoc(source, data, *options):
    result = subprocess.run(
        ["pandoc", "--fail-if-warnings", *options],
        input=data, capture_output=True, encoding="utf-8",
    )
    if result.returncode:
        raise ValueError(f"{source}\n{result.stderr.strip()}")
    return result.stdout


def nodes(value):
    """Walk the Pandoc JSON tree in postorder."""
    if isinstance(value, list):
        for child in value:
            yield from nodes(child)
    elif isinstance(value, dict) and "t" in value:
        yield from nodes(value.get("c"))
        yield value


def plain(value):
    if isinstance(value, list):
        return "".join(plain(child) for child in value)
    if not isinstance(value, dict):
        return ""
    kind, content = value["t"], value.get("c")
    if kind == "Str":
        return content
    if kind in {"Space", "SoftBreak", "LineBreak"}:
        return " "
    if kind in {"Code", "Math", "CodeBlock"}:
        return content[-1] + (" " if kind == "CodeBlock" else "")
    return plain(content) + (" " if kind in {"Para", "Plain"} else "")


def relative(destination, page):
    return quote(os.path.relpath(destination, page.parent).replace(os.sep, "/"))


def anchor(identifier):
    return "#" + quote(identifier, safe="")


def link(url, label, attributes=""):
    return f'<a href="{html.escape(url)}"{attributes}>{html.escape(label)}</a>'


def write(path, content):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(content, encoding="utf-8")


@dataclass
class Chapter:
    source: Path
    page: Path
    title: str
    label: str
    group: str
    ast: dict

    @classmethod
    def read(cls, source, label, group):
        data = (ROOT / source).read_text(encoding="utf-8")
        ast = json.loads(pandoc(source, data, "--from=" + READER, "--to=json"))
        blocks = ast["blocks"]
        if not blocks or blocks[0]["t"] != "Header" or blocks[0]["c"][0] != 1:
            raise ValueError(f"{source} must begin with a level-one heading")
        title = plain(blocks[0]["c"][2])
        page = source.with_suffix(".html")
        if source.name == "README.md":
            page = source.with_name("index.html")
        return cls(source, page, title, label or title, group, ast)

    def headings(self):
        for node in nodes(self.ast["blocks"][1:]):
            if node["t"] == "Header":
                level, (identifier, _, _), inlines = node["c"]
                yield level, identifier, plain(inlines)

    def search_entries(self):
        heading, identifier, parts = "", "", []
        for block in self.ast["blocks"][1:]:
            if block["t"] == "Header":
                yield self.search_entry(heading, identifier, parts)
                _, (identifier, _, _), inlines = block["c"]
                heading, parts = plain(inlines), []
            else:
                parts.append(plain(block))
        yield self.search_entry(heading, identifier, parts)

    def search_entry(self, heading, identifier, parts):
        url = quote(self.page.as_posix()) + (anchor(identifier) if identifier else "")
        return [url, self.title, heading, " ".join(" ".join(parts).split())]


def chapters():
    guide = {Path(path): label for path, label in GUIDE.items() if (ROOT / path).is_file()}
    for path in sorted(ROOT.glob("docs/*.md")):
        guide.setdefault(path.relative_to(ROOT), "")
    proofs = {
        Path("docs/proofs", path): label for path, label in PROOFS.items()
        if (ROOT / "docs/proofs" / path).is_file()
    }
    for path in sorted(ROOT.glob("docs/proofs/*.md")):
        proofs.setdefault(path.relative_to(ROOT), "")
    measurements = {
        path.relative_to(ROOT): "" for path in sorted(ROOT.glob("docs/measurements/*.md"))
    }
    for group, files in (("Guide", guide), ("Proofs", proofs), ("Measurements", measurements)):
        for path, label in files.items():
            yield Chapter.read(path, label, group)


def frame(page, title, content, *, kind="", search=False):
    home = link(relative(Path("index.html"), page), "Canonicalisation", ' id="book-home"')
    css = relative(Path("assets/book.css"), page)
    scripts = ["search-index.js", "book.js"] if search else ["book.js"]
    js = "\n".join(
        f'<script defer src="{relative(Path("assets", script), page)}"></script>'
        for script in scripts
    )
    return f"""<!doctype html>
<html lang="en">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>{html.escape(title)}</title>
<link rel="stylesheet" href="{css}">
{js}
</head>
<body class="{kind}">
<a class="skip" href="#book-main">Skip to content</a>
<header class="masthead">
  <div class="masthead-inner">
    {home}
    <label class="theme" id="theme" hidden>
      Theme
      <select>
        <option value="system">System</option>
        <option value="light">Light</option>
        <option value="dark">Dark</option>
      </select>
    </label>
  </div>
</header>
{content}
</body>
</html>
"""


def contents(chapter, reading_order):
    groups = {}
    for entry in reading_order:
        attributes = ' aria-current="page"' if entry is chapter else ""
        item = link(relative(entry.page, chapter.page), entry.label, attributes)
        groups.setdefault(entry.group, []).append(f"<li>{item}</li>")
    full_list = "".join(
        f"<p>{group}</p><ul>{''.join(items)}</ul>" for group, items in groups.items()
    )
    return f"""<aside class="contents">
  <nav aria-label="Book contents">
    <details class="contents-panel" open>
      <summary>Contents</summary>
      <div id="book-search" role="search" hidden>
        <label for="search-query">Search the book</label>
        <input id="search-query" type="search" autocomplete="off" aria-controls="search-results">
        <p id="search-count" role="status"></p>
        <ul id="search-results"></ul>
      </div>
      <div id="chapter-list">{full_list}</div>
    </details>
  </nav>
</aside>"""


def section_nav(chapter):
    items = "".join(
        f'<li data-level="{level}">{link(anchor(identifier), title)}</li>'
        for level, identifier, title in chapter.headings()
    )
    if not items:
        return ""
    return f"""<nav class="section-nav" aria-label="On this page">
  <details class="section-panel" open>
    <summary>On this page</summary>
    <ul>{items}</ul>
  </details>
</nav>"""


def chapter_footer(chapter, previous, following):
    moves = []
    for direction, entry in (("Previous", previous), ("Next", following)):
        if entry:
            url = relative(entry.page, chapter.page)
            moves.append(
                f'<a href="{url}" rel="{direction.lower()}">'
                f'<span>{direction}</span>{html.escape(entry.label)}</a>'
            )
    return '<nav class="chapter-footer" aria-label="Reading order">' + "".join(moves) + "</nav>"


@lru_cache(maxsize=1)
def math_option():
    """Keep MathML on older Pandoc versions, including distribution packages."""
    help_text = subprocess.check_output(["pandoc", "--help"], encoding="utf-8")
    return "--math-method=mathml" if "--math-method=" in help_text else "--mathml"


def chapter_html(chapter, reading_order, previous, following):
    rendered = pandoc(
        chapter.source, json.dumps(chapter.ast),
        "--from=json", "--to=html5", math_option(), "--wrap=none",
    )
    heading, _, body = rendered.partition("</h1>")
    page = f"""<div class="layout">
{contents(chapter, reading_order)}
<main id="book-main" tabindex="-1">
  <article class="chapter">
    {heading}</h1>
    {section_nav(chapter)}
    <div class="chapter-text">{body}</div>
    {chapter_footer(chapter, previous, following)}
  </article>
</main>
</div>"""
    is_home = chapter.page == Path("index.html")
    title = chapter.title if is_home else f"{chapter.title} | Canonicalisation"
    return frame(chapter.page, title, page, kind="home" if is_home else "", search=True)


def source_html(source, page, content):
    lines = "\n".join(
        f'<span class="source-line" id="L{i}">'
        f'<a href="#L{i}" tabindex="-1" aria-hidden="true" data-line="{i}"></a>'
        f'{html.escape(line)}</span>'
        for i, line in enumerate(content.removesuffix("\n").split("\n"), 1)
    )
    title = html.escape(source.as_posix())
    body = f"""<main class="source" id="book-main" tabindex="-1">
  <h1>{title}</h1>
  <div class="source-code" role="region" aria-label="Source text" tabindex="0">
    <pre><code>{lines}</code></pre>
  </div>
</main>"""
    return frame(page, f"{source} | Source", body)


def copy_file(root, source, as_text):
    target = ROOT / source
    if as_text and source.suffix != ".csv":
        page = (Path("sources") / source).with_name(source.name + ".html")
        if (root / page).exists():
            return page
        try:
            content = target.read_text(encoding="utf-8")
        except UnicodeDecodeError:
            content = None
        if content is not None and "\0" not in content:
            write(root / page, source_html(source, page, content))
            return page
    page = Path("assets/files") / source
    if not (root / page).exists():
        (root / page).parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(target, root / page)
    return page


def local_target(root, pages, chapter, destination, kind):
    url = urlsplit(destination)
    if url.scheme or url.netloc:
        if kind == "Link" and (url.scheme in {"http", "https", "mailto"} or not url.scheme):
            return destination if url.scheme else "https:" + destination
        if kind == "Image" and destination.startswith("data:image/"):
            return destination
        raise ValueError(f"{chapter.source} has an unsupported {kind.lower()} {destination!r}")
    if not url.path:
        return destination

    path = unquote(url.path)
    base = ROOT if path.startswith("/") else ROOT / chapter.source.parent
    target = (base / path.lstrip("/")).resolve()
    if not target.is_relative_to(ROOT) or not target.exists():
        raise ValueError(f"{chapter.source} links to missing local path {destination!r}")
    if target.is_dir():
        index = target / "README.md"
        if not index.is_file():
            url_path = relative(target, OUTPUT / chapter.page)
            return urlunsplit(("", "", url_path + "/", url.query, url.fragment))
        target = index
    source = target.relative_to(ROOT)
    fragment = url.fragment
    if kind == "Link" and source in pages:
        page = pages[source]
    else:
        if not target.is_file():
            raise ValueError(f"{chapter.source} links to a path that is not a file {destination!r}")
        page = copy_file(root, source, as_text=(kind == "Link"))
        if page.parts[0] == "sources":
            match = re.fullmatch(r"(L[1-9]\d*)(?:-L[1-9]\d*)?", unquote(fragment))
            if match:
                fragment = match[1]
    return urlunsplit(("", "", relative(page, chapter.page), url.query, fragment))


def decorate(node, classes, attributes=()):
    inner = node.copy()
    node.update(t="Div", c=[["", classes, list(attributes)], [inner]])


def prepare(root, pages, chapter):
    for node in nodes(chapter.ast["blocks"]):
        kind, data = node["t"], node.get("c")
        if kind in {"Link", "Image"}:
            data[-1][0] = local_target(root, pages, chapter, data[-1][0], kind)
        elif kind == "Math":
            # Pandoc's TeX reader accepts the modern grouped form.
            data[1] = re.sub(r"{\\rm\s+([^{}]+)}", r"{\\mathrm{\1}}", data[1])
        elif kind in {"Table", "CodeBlock"}:
            label = "Table" if kind == "Table" else "Code block"
            classes = ["scrollable", "table-wrap"] if kind == "Table" else ["scrollable"]
            decorate(node, classes, (("tabindex", "0"), ("role", "region"), ("aria-label", label)))
        elif kind == "Para" and data:
            first = data[0]
            if len(data) == 1 and first["t"] == "Math" and first["c"][0]["t"] == "DisplayMath":
                decorate(node, ["scrollable", "equation"], (
                    ("tabindex", "0"), ("role", "region"), ("aria-label", "Equation"),
                ))
            elif chapter.group == "Proofs" and first["t"] == "Strong" and re.match(r"⟨1⟩\d+\.", plain(first)):
                decorate(node, ["proof-step"])
        elif kind == "BlockQuote" and chapter.group == "Proofs" and plain(data).lstrip().startswith("⟨"):
            node.update(t="Div", c=[["", ["subproof"], []], data])


class PageLinks(HTMLParser):
    def __init__(self):
        super().__init__(convert_charrefs=True)
        self.ids = set()
        self.references = []

    def handle_starttag(self, tag, attributes):
        for key, value in attributes:
            if key == "id":
                if value in self.ids:
                    raise ValueError(f"duplicate HTML id {value!r}")
                self.ids.add(value)
            if key in {"href", "src"} and value:
                self.references.append((tag, value))


def check_links(root):
    pages = {}
    for file in sorted(root.rglob("*.html")):
        if file.relative_to(root).parts[:2] == ("assets", "files"):
            continue
        page = PageLinks()
        try:
            page.feed(file.read_text(encoding="utf-8"))
            page.close()
        except ValueError as error:
            raise ValueError(f"{file.relative_to(root)} has {error}") from error
        pages[file] = page
    for file, page in pages.items():
        for tag, link_url in page.references:
            url = urlsplit(link_url)
            if url.scheme or url.netloc:
                if tag == "a" or (tag == "img" and link_url.startswith("data:image/")):
                    continue
                raise ValueError(f"{file.relative_to(root)} loads a remote asset {link_url!r}")
            target = (file.parent / unquote(url.path)).resolve() if url.path else file
            if target.is_relative_to(root) and target.is_file():
                if target not in pages or not url.fragment or unquote(url.fragment) in pages[target].ids:
                    continue
            elif url.path.endswith("/") and tag == "a":
                checkout_path = (OUTPUT / file.relative_to(root).parent / unquote(url.path)).resolve()
                if checkout_path.is_relative_to(ROOT) and checkout_path.is_dir():
                    continue
            raise ValueError(f"{file.relative_to(root)} has a broken link {link_url!r}")


def build(root):
    reading_order = list(chapters())
    pages = {chapter.source: chapter.page for chapter in reading_order}
    if len(set(pages.values())) != len(pages):
        raise ValueError("two Markdown documents map to the same output page")
    for filename in ("book.css", "book.js"):
        destination = root / "assets" / filename
        destination.parent.mkdir(exist_ok=True, parents=True)
        shutil.copyfile(ROOT / "tools" / filename, destination)
    index = [entry for chapter in reading_order for entry in chapter.search_entries()]
    write(root / "assets/search-index.js", f"const bookSearchIndex = {json.dumps(index)};\n")

    for i, chapter in enumerate(reading_order):
        prepare(root, pages, chapter)
        previous = reading_order[i - 1] if i else None
        following = reading_order[i + 1] if i + 1 < len(reading_order) else None
        write(root / chapter.page, chapter_html(chapter, reading_order, previous, following))

    check_links(root)
    return len(reading_order)


def main():
    if not shutil.which("pandoc"):
        raise ValueError("pandoc is required on PATH")
    if OUTPUT.is_symlink() or (OUTPUT.exists() and not OUTPUT.is_dir()):
        raise ValueError(f"{OUTPUT} must be a directory")
    OUTPUT.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(prefix=".book-", dir=OUTPUT.parent) as temp:
        staging, backup = Path(temp) / "new", Path(temp) / "old"
        count = build(staging)
        if OUTPUT.exists():
            OUTPUT.rename(backup)
        try:
            staging.rename(OUTPUT)
        except OSError:
            if backup.exists():
                backup.rename(OUTPUT)
            raise
    print(f"Built {count} chapters. Open {(OUTPUT / 'index.html').as_uri()}")


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError) as error:
        sys.exit(f"Book build failed. {error}")
