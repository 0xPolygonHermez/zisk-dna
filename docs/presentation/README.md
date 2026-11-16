# pil-lean presentation

Slides explaining the current state of pil-lean. Written in [Typst](https://typst.app) with the
[Touying](https://touying-typ.github.io) slide framework.

## Files

- `main.typ`: the slides. This is the entry point.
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

Fonts are Avenir Next (text) and Menlo (code), both shipped with macOS. On other systems Typst
falls back to a default font and prints a warning.