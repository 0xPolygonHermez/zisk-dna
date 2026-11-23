"""Checks that the website's pages cite only declarations that exist.

Run from the root of the repository, after the extractor:

    python3 docs/site/check.py

Every `[[Name]]` in `docs/site/pages/*.md`, and every name a `{{decl …}}`, `{{list …}}`,
`{{graph …}}` or `{{trust …}}` line gives, must name exactly one declaration of
`docs/site/data/decls.json`: its full name, or the end of exactly one full name. The site resolves
names the same way. A `[[Path/To/Module.lean]]` must name a module. The check fails, and lists the
names, if any does not.
"""

import json
import pathlib
import re
import sys

SITE = pathlib.Path(__file__).resolve().parent
NAMED = {"decl", "list", "graph", "trust"}


def resolve(name, names):
    """The declaration `name` stands for, or why there is none."""
    if name in names:
        return name, None
    found = [n for n in names if n.endswith("." + name)]
    if len(found) == 1:
        return found[0], None
    if not found:
        return None, "not found"
    return None, "ambiguous: " + ", ".join(sorted(found)[:5])


def main():
    data = json.loads((SITE / "data" / "decls.json").read_text())
    names = {d["name"] for d in data["decls"]}
    modules = {m["name"] for m in data["modules"]}
    errors = []
    cited = 0
    for page in sorted((SITE / "pages").glob("*.md")):
        text = page.read_text()
        refs = [m.group(1).strip() for m in re.finditer(r"\[\[([^\]|]+)(?:\|[^\]]+)?\]\]", text)]
        for m in re.finditer(r"^\{\{(\w+)([^}]*)\}\}\s*$", text, re.M):
            if m.group(1) in NAMED:
                args = m.group(2).split()
                refs += args[:1] if m.group(1) == "decl" else args
        for ref in refs:
            cited += 1
            if ref.endswith(".lean"):
                module = ref[: -len(".lean")].replace("/", ".")
                why = None if module in modules else "is not a module"
            else:
                _, why = resolve(ref, names)
            if why:
                errors.append(f"{page.name}: [[{ref}]] {why}")
    if errors:
        print("\n".join(errors))
        print(f"{len(errors)} of {cited} citations do not name a declaration.")
        return 1
    print(f"All {cited} citations name a declaration.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
