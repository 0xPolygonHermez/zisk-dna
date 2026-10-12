# pil-lean presentation

Slides explaining the current state of pil-lean. Written in [Typst](https://typst.app) with the
[Touying](https://touying-typ.github.io) slide framework.

## Files

- `main.typ`: the slides, including the speaker notes. This is the entry point.
- `template.typ`: the theme (colors, layouts, and the definition/theorem/proof boxes).
- `diagrams.typ`: the three diagrams (bus flow, circular AIR, ZisK system), drawn with
  [fletcher](https://typst.app/universe/package/fletcher).

## Compiling

You need Typst (`brew install typst`); tested with 0.15.1. The first compile downloads the
`touying`, `fletcher`, `codly` and `codly-languages` packages, so it needs network access.

From this directory:

```sh
# PDF
typst compile main.typ main.pdf

# live preview: recompiles on every save
typst watch main.typ main.pdf
```

## Speaker notes

The notes are written with `#speaker-note[...]` in `main.typ` and do not appear in the normal
PDF. Two ways to see them:

```sh
# each page is the slide with its notes printed to the right (double-width pages)
typst compile --input notes=true main.typ main-notes.pdf

# notes for a presenter app such as pdfpc (`brew install pdfpc`)
typst query --root . main.typ --field value --one "<pdfpc-file>" > main.pdfpc
pdfpc main.pdf
```

pdfpc shows the slides on the projector and the notes, next slide and a timer on your screen.

Fonts are Avenir Next (text) and Menlo (code), both shipped with macOS. On other systems Typst
falls back to a default font and prints a warning.