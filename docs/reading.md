# Reading the documentation offline

Build the reading edition from the project root.

```sh
python3 tools/book.py
```

Open `target/book/index.html` in a modern browser. The build prints its
`file://` URL. Run the same command after updating the Markdown. A
successful build replaces the previous copy in `target/book/`.

## Read and navigate

Start with the [project overview](../README.md) or go directly to the
[proof index](proofs/README.md). Use **Contents** to move between chapters
and **On this page** to jump to a section. The previous and next links
follow the reading order. To find a term or Lean declaration across
chapters, use **Search the book** under **Contents**.

The theme follows your system by default. Choose light or dark from the
header to override it. The browser remembers this choice when it permits
storage for local files. Navigation and formulas work with JavaScript
disabled. Search and manual theme selection use the bundled script.

## Build and maintain the edition

The builder requires Python 3.10 or later and Pandoc on your path. It
uses the Python standard library. The edition uses native MathML, system
fonts and local assets. A current browser with MathML support gives the
intended formula layout. External references open normally when you
follow them.

The builder includes the root README and contributing guide, plus each
Markdown file directly in `docs/` and `docs/proofs/`. Start a new chapter
with a level-one heading. Unlisted chapters are appended to their group
in filename order. To place one in a specific reading sequence, update
the ordering in `tools/book.py`.

Use relative Markdown links for chapters and repository files. A text
file such as a Lean module opens as a numbered source copy. A citation
ending in `#L15` jumps to line 15. A line range opens at its first line.
Directory links use a README when one exists and otherwise open the
directory in this checkout. The build checks local links and heading
targets before replacing the output.
