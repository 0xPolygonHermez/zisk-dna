# The Website

A static site that explains the verification: each page pairs plain prose with the Lean
statements it is about, and every declaration is one click away, with its docstring, its
statement, its proof and what it relies on.

Everything the site shows about the code comes from the built Lean libraries, so it cannot drift
from them. Only the prose in `pages/` is written by hand, and `check.py` fails if it cites a
declaration that no longer exists.

## Files

- `Extract.lean`: loads `PilLean`, `Zisk` and `Examples` and writes `data/decls.json`: every
  declaration with its kind, docstring, statement (as written and as Lean prints it), source,
  location and the declarations it uses; and every module with its docstrings.
- `pages/*.md`: the prose, one file per page. The list of pages is `PAGES` in `app.js`.
- `index.html`, `style.css`, `app.js`: the site. It loads `marked` and `dagre` from cdnjs.
- `check.py`: checks that every declaration the pages cite exists.

## Building and Viewing

From the root of the repository, after `lake build`:

```sh
lake env lean --run docs/site/Extract.lean docs/site/data/decls.json
python3 docs/site/check.py
python3 docs/site/serve.py                     # then open http://localhost:8000
```

`serve.py` is a plain static server that tells the browser not to cache, so an edit to a page,
`style.css` or `app.js` shows on a normal reload. `data/decls.json` is generated, and not
committed.

## Writing Pages

Pages are Markdown, with these additions:

- `[[Name]]` or `[[Name|label]]` links a declaration. `Name` is a full name
  (`Zisk.ziskSystem_run`) or the end of exactly one (`ziskSystem_run`). `[[PilLean/IR/Expr.lean]]`
  links a module: it opens in the Explorer with its proofs hidden.
- The Explorer's addresses can be linked like any page: `#explorer/Zisk/Correct.lean` opens a
  file, `#explorer/Zisk/Correct.lean:Zisk.ziskSystem_run` a declaration in it, and
  `#explorer/Zisk/Airs` a folder.
- A line `{{decl Name}}` shows a declaration's card; `{{decl Name source}}` opens it on its source.
- A line `{{list A B …}}` lists declarations with the first paragraph of their docstrings;
  `{{graph A B …}}` draws which of them each proof uses; `{{trust A B …}}` lists the definitions
  reachable from them, through definitions only; `{{differences}}` collects the "Differences from
  ZisK" sections of every module; `{{stats}}` counts the declarations; `{{longest 15}}` splits the
  lines between spec and proofs, and lists the 15 longest proofs.
- A line `{{map A B …}}` draws the map of the theorems: every declaration stated with `theorem`
  (not `lemma`, and not in `Examples`), and which each one's proof relies on, through lemmas. It
  opens on `A B …`, and each node can show what it relies on. A line
  `{{plan id | what it states | after: a b | before: c}}` adds a result still to prove to the map of
  its page, drawn dashed: `after` lists what it will rely on and `before` what will rely on it,
  declarations or the ids of other plans.

Raw HTML passes through, which the pages use for figures (inline SVG, styled by the `.fig`
classes of `style.css`) and callouts (`<div class="callout trusted">`, `proved` or `missing`).
Leave a blank line after an opening `<div>` so the Markdown inside it is rendered.

Most of the explanation lives in the docstrings, which the cards show: when a card reads badly,
improve the docstring rather than the page.

## Publishing

CI publishes the site on GitHub Pages, at <https://0xpolygonhermez.github.io/zisk-lean/>, on every
push to `main`.

## TODO: A Blueprint

The site should state the main theorems, and sketch their proofs, in mathematical language, as
[leanblueprint](https://github.com/PatrickMassot/leanblueprint) does: a reader follows the maths,
and goes to the Lean to check that it matches. The plan:

- Write the blueprint as its own Markdown pages, like a paper: sections, definitions, and for each
  theorem its statement and a proof in prose, with LaTeX rendered by KaTeX. Each entry names the
  declaration it describes, which `check.py` checks as it does the other citations.
- Keep it separate from the docstrings, which stay the short description of the code.
- Take the dependencies from the code, not from hand-written `\uses`: the Map already extracts
  them. The Map's nodes would open the blueprint's entry, and show which theorems have none yet.
- Start with the headline theorems and the layers just below them.
