// The website of the ZisK verification. Everything it shows about the code comes from
// `data/decls.json`, which `Extract.lean` writes from the built Lean libraries; the prose comes
// from `pages/*.md`. In the prose, `[[Name]]` links a declaration, and a line `{{directive args}}`
// inserts a component: `decl`, `list`, `graph`, `trust`, `differences`, `stats` or `longest`.
'use strict';

// Where the source is browsable, e.g. 'https://github.com/<org>/pil-lean/blob/main'. While it is
// empty, the site shows the source itself and links nowhere else.
const SOURCE_URL = '';
const MATHLIB_DOCS = 'https://leanprover-community.github.io/mathlib4_docs/find/?pattern=';

const PAGES = [
  { id: 'overview', title: 'Overview', group: 'Start Here' },
  { id: 'statement', title: 'The Statement, Unfolded', group: 'Start Here' },
  { id: 'framework', title: 'The Framework', group: 'How It is Proved' },
  { id: 'system', title: 'The ZisK System', group: 'How It is Proved' },
  { id: 'arguments', title: 'Arguments on Lists', group: 'How It is Proved' },
  { id: 'memory', title: 'Memory', group: 'How It is Proved' },
  { id: 'run', title: 'From Rows to a Run', group: 'How It is Proved' },
  { id: 'scope', title: 'Scope and Deviations', group: 'Status' },
  { id: 'explorer', title: 'Explorer', group: 'Reference' },
];

const $ = (sel, root = document) => root.querySelector(sel);
const esc = (s) => String(s).replace(/[&<>"']/g, (c) => ({ '&': '&amp;', '<': '&lt;', '>': '&gt;', '"': '&quot;', "'": '&#39;' }[c]));

const DB = { decls: [], modules: [], byName: new Map(), usedBy: new Map(), byModule: new Map(), modByName: new Map() };

function shortName(n) {
  return n.replace(/^(PilLean|Zisk)\./, '');
}

function moduleFile(m) {
  return m.replace(/\./g, '/') + '.lean';
}

function sourceHref(d) {
  return SOURCE_URL ? `${SOURCE_URL}/${moduleFile(d.module)}#L${d.line}-L${d.endLine}` : '';
}

// ---------------------------------------------------------------------------------------------
// Loading

async function loadData() {
  const res = await fetch('data/decls.json', { cache: 'no-cache' });
  if (!res.ok) throw new Error('data/decls.json is missing: run the extractor (see docs/site/README.md).');
  const data = await res.json();
  DB.decls = data.decls;
  DB.modules = data.modules;
  for (const m of DB.modules) {
    DB.modByName.set(m.name, m);
    DB.byModule.set(m.name, []);
  }
  for (const d of DB.decls) {
    d.lemma = d.kind === 'theorem' && /^(@\[[^\]]*\]\s*)*((private|protected)\s+)*lemma\b/.test(d.header);
    DB.byName.set(d.name, d);
    DB.byModule.get(d.module)?.push(d);
  }
  // the namespaces each module declares things in, innermost first
  DB.modNs = new Map();
  for (const [m, ds] of DB.byModule) {
    const ns = new Set();
    for (const d of ds) {
      const parts = d.name.split('.');
      for (let k = parts.length - 1; k >= 1; k--) ns.add(parts.slice(0, k).join('.'));
    }
    DB.modNs.set(m, [...ns].sort((a, b) => b.split('.').length - a.split('.').length));
  }
  for (const d of DB.decls) {
    for (const u of d.uses) {
      if (u === d.name || !DB.byName.has(u)) continue;
      if (!DB.usedBy.has(u)) DB.usedBy.set(u, []);
      DB.usedBy.get(u).push(d.name);
    }
  }
}

// A name as the prose writes it: a full name, or the end of exactly one full name.
function resolveRef(text) {
  const t = text.trim();
  if (DB.byName.has(t)) return t;
  let found = null;
  for (const n of DB.byName.keys()) {
    if (n.endsWith('.' + t)) {
      if (found) return null;
      found = n;
    }
  }
  return found;
}

// ---------------------------------------------------------------------------------------------
// Lean code

const KEYWORDS = new Set(['theorem', 'lemma', 'def', 'abbrev', 'structure', 'inductive', 'class',
  'instance', 'where', 'extends', 'fun', 'λ', 'let', 'in', 'have', 'show', 'from', 'by', 'at',
  'with', 'match', 'if', 'then', 'else', 'do', 'return', 'for', 'mut', 'calc', 'open', 'namespace',
  'end', 'section', 'variable', 'private', 'protected', 'noncomputable', 'partial', 'deriving',
  'Type', 'Prop', 'Sort', 'omit', 'set_option', 'decreasing_by', 'termination_by']);
const SYMBOLS = new Set(['∀', '∃', '→', '↔', '∧', '∨', '¬', ':=', '|', '⟨', '⟩', '←', '↦', '∘', '∑', '∈', '∉']);
const ID = String.raw`[\p{L}_][\p{L}\p{N}_'!?]*(?:\.[\p{L}_][\p{L}\p{N}_'!?]*)*`;
const TOKEN_RE = new RegExp(String.raw`(\/-[\s\S]*?-\/)|(--[^\n]*)|("(?:[^"\\]|\\.)*")|(\b0x[0-9a-fA-F]+\b|\b\d+\b)|(${ID})|(:=|[\s\S])`, 'gu');

// The declaration an identifier in the code of `ctx` names: one it refers to, or one in its
// namespaces.
function resolveIdent(tok, ctx) {
  const refs = ctx ? [...ctx.uses, ...ctx.typeRefs, ...(ctx.ctors || [])] : [];
  const parts = tok.split('.');
  for (let k = 0; k < parts.length; k++) {
    const suf = parts.slice(k).join('.');
    let ext = null;
    for (const c of refs) {
      if (c === suf || c.endsWith('.' + suf)) {
        const d = DB.byName.get(c);
        // a bare name that only matches a field is a local variable, like `publics`
        if (d && parts.length === 1 && c !== suf && d.kind === 'field') continue;
        if (d) return { name: c, ours: true };
        ext = ext || c;
      }
    }
    if (ext) return { name: ext, ours: false };
    if (k === 0 && ctx) {
      const ns = ctx.name.split('.');
      for (let i = ns.length - 1; i >= 1; i--) {
        const cand = ns.slice(0, i).join('.') + '.' + suf;
        if (DB.byName.has(cand)) return { name: cand, ours: true };
      }
    }
  }
  return null;
}

// A link for the identifier `tok`, or nothing if it names no declaration.
function identLink(tok, ctx) {
  const r = ctx && resolveIdent(tok, ctx);
  if (r && r.ours && r.name !== ctx.name) return `<a class="tk-id" data-decl="${esc(r.name)}" title="${esc(r.name)}">${esc(tok)}</a>`;
  if (r && !r.ours) return `<a class="tk-ext" href="${MATHLIB_DOCS}${encodeURIComponent(r.name)}#doc" target="_blank" rel="noopener" title="${esc(r.name)} (Lean or Mathlib)">${esc(tok)}</a>`;
  return null;
}

// A dotted identifier the whole of which names nothing, like `air.rowTerms.map`: from left to
// right, the longest run of parts that names a declaration is linked, and the rest is left as is.
function dottedLinks(tok, ctx) {
  const parts = tok.split('.');
  const out = [];
  for (let k = 0; k < parts.length;) {
    let j = parts.length;
    let link = null;
    for (; j > k; j--) {
      link = identLink(parts.slice(k, j).join('.'), ctx);
      if (link) break;
    }
    if (link) { out.push(link); k = j; } else { out.push(esc(parts[k])); k++; }
  }
  return out.join('.');
}

// A comment or docstring, its code spans (`a`) set apart as Lean's editor shows them.
function commentHtml(text) {
  return text.split(/(`[^`\n]+`)/).map((part) => part.startsWith('`') && part.length > 1
    ? `<span class="tk-cm-code">${esc(part)}</span>` : esc(part)).join('');
}

function highlight(code, ctx) {
  let out = '';
  for (const m of code.matchAll(TOKEN_RE)) {
    const [tok, bc, lc, str, num, id] = m;
    if (bc || lc) out += `<span class="tk-cm">${commentHtml(tok)}</span>`;
    else if (str) out += `<span class="tk-str">${esc(tok)}</span>`;
    else if (num) out += `<span class="tk-num">${esc(tok)}</span>`;
    else if (id) {
      if (KEYWORDS.has(tok)) { out += `<span class="tk-kw">${esc(tok)}</span>`; continue; }
      out += identLink(tok, ctx) || (tok.includes('.') ? dottedLinks(tok, ctx) : esc(tok));
    } else if (SYMBOLS.has(tok)) out += `<span class="tk-kw">${esc(tok)}</span>`;
    else out += esc(tok);
  }
  return out;
}

// PIL, as the docstrings quote it, colored as the pil2 VS Code extension colors it: keywords,
// declarations of columns and values, identifiers, numbers and comments.
const PIL_KEYWORDS = new Set(['airtemplate', 'airgroup', 'air', 'const', 'expr', 'int', 'fe',
  'string', 'for', 'in', 'if', 'else', 'while', 'switch', 'case', 'default', 'break', 'continue',
  'return', 'function', 'use', 'include', 'require', 'container', 'alias', 'private', 'on', 'final']);
const PIL_DECLS = new Set(['col', 'witness', 'fixed', 'cached', 'public', 'proofval', 'airval',
  'challenge']);
const PIL_RE = /(\/\*[\s\S]*?\*\/)|(\/\/[^\n]*)|("(?:[^"\\]|\\.)*")|(\b0x[0-9a-fA-F_]+\b|\b\d[\d_]*\b)|([A-Za-z_]\w*)|([\s\S])/g;

function highlightPil(code) {
  let out = '';
  for (const m of code.matchAll(PIL_RE)) {
    const [tok, bc, lc, str, num, id] = m;
    const cls = bc || lc ? 'pil-cm' : str ? 'tk-str' : num ? 'pil-num' : !id ? null :
      PIL_KEYWORDS.has(tok) ? 'tk-kw' : PIL_DECLS.has(tok) ? 'pil-decl' : 'pil-id';
    out += cls ? `<span class="${cls}">${esc(tok)}</span>` : esc(tok);
  }
  return out;
}

// ---------------------------------------------------------------------------------------------
// Markdown

function md(text) {
  return window.marked ? window.marked.parse(text) : `<pre>${esc(text)}</pre>`;
}

// The namespaces a docstring is written in, innermost first: those of its declaration, then those
// of the declarations of its module.
function docNamespaces(module, name) {
  const own = name ? name.split('.').slice(0, -1).map((_, k, a) => a.slice(0, a.length - k).join('.')) : [];
  return [...own, ...(DB.modNs.get(module) || [])];
}

// What a code span of a docstring names: a declaration, by its full name, in one of the
// docstring's namespaces, or, for a name with a dot or at least six letters, by the end of exactly
// one full name; or a module. Short names like `r` or `na` are only looked up in the docstring's
// own namespaces, where they are columns of its AIR.
function docTarget(text, namespaces, self) {
  if (!/^[\p{L}_][\p{L}\p{N}_'!?.₀-₉]*$/u.test(text)) return null;
  const pick = (n) => (n && n !== self ? { decl: n } : null);
  if (DB.byName.has(text)) return pick(text);
  if (DB.modByName.has(text)) return { module: text };
  for (const ns of namespaces) if (DB.byName.has(`${ns}.${text}`)) return pick(`${ns}.${text}`);
  if (text.includes('.') || text.length >= 6) {
    const n = resolveRef(text);
    if (n && DB.byName.get(n).kind !== 'field') return pick(n);
  }
  return null;
}

// A code block of a docstring: a block tagged `pil` is highlighted, any other is left as it is.
function docBlock(html) {
  const unesc = (s) => s.replace(/&lt;/g, '<').replace(/&gt;/g, '>').replace(/&#39;/g, "'")
    .replace(/&quot;/g, '"').replace(/&amp;/g, '&');
  return html.replace(/^<pre><code(?: class="language-(\w+)")?>([\s\S]*?)<\/code><\/pre>$/, (whole, lang, body) => {
    const code = unesc(body);
    return lang === 'pil' ? `<pre class="pil"><code>${highlightPil(code)}</code></pre>` : whole;
  });
}

// A docstring as HTML, its code spans linked to what they name, and its PIL highlighted.
function docMd(text, module, name) {
  const namespaces = docNamespaces(module, name);
  const unesc = (s) => s.replace(/&#39;/g, "'").replace(/&quot;/g, '"').replace(/&amp;/g, '&');
  return md(text).split(/(<pre[\s\S]*?<\/pre>)/).map((part) => part.startsWith('<pre') ? docBlock(part) :
    part.replace(/<code>([^<]+)<\/code>/g, (whole, code) => {
      const t = docTarget(unesc(code), namespaces, name);
      if (!t) return whole;
      if (t.module) return `<a class="code-ref" data-module="${esc(t.module)}" title="${esc(t.module)}">${whole}</a>`;
      return `<a class="code-ref" data-decl="${esc(t.decl)}" title="${esc(t.decl)}">${whole}</a>`;
    })).join('');
}

function refLink(name, label) {
  const d = DB.byName.get(name);
  const title = d ? d.name : 'not found';
  return `<a class="ref" data-decl="${esc(name)}" title="${esc(title)}">${esc(label ?? shortName(name))}</a>`;
}

// Turns `[[Name]]`, `[[Name|label]]` and directive lines into HTML before Markdown.
function preprocess(text) {
  return text
    .replace(/^\{\{(\w+)([^}]*)\}\}[ \t]*$/gm, (_, dir, arg) =>
      `\n<div class="dir" data-dir="${dir}" data-arg="${esc(arg.trim())}"></div>\n`)
    .replace(/\[\[([^\]|]+)(?:\|([^\]]+))?\]\]/g, (_, name, label) => {
      // `[[PilLean/IR/Expr.lean]]` opens a module, proofs hidden
      if (name.trim().endsWith('.lean')) {
        const m = name.trim().replace(/\.lean$/, '').replace(/\//g, '.');
        if (!DB.modByName.has(m)) return `<a class="ref broken" title="no such module">${esc(label || name)}</a>`;
        return `<a class="ref mod" data-module="${esc(m)}" data-spec="1" title="Read ${esc(m)}, proofs hidden">${esc(label || name.trim())}</a>`;
      }
      const n = resolveRef(name);
      if (!n) return `<a class="ref broken" title="not found">${esc(label || name)}</a>`;
      return refLink(n, label || name.trim());
    });
}

// ---------------------------------------------------------------------------------------------
// Declaration cards

function kindLabel(k) {
  return k === 'def' ? 'def' : k;
}

// The label of a declaration. Lean records a `lemma` as a theorem; its source tells them apart.
function kindBadge(d) {
  const k = d.lemma ? 'lemma' : d.kind;
  return `<span class="kind ${esc(k)}">${esc(kindLabel(k))}</span>`;
}

function declCard(name, opts = {}) {
  const d = DB.byName.get(name);
  const el = document.createElement('div');
  el.className = 'decl';
  if (!d) {
    el.innerHTML = `<div class="decl-head"><span class="kind">missing</span><span class="decl-name">${esc(name)}</span></div><div class="decl-doc"><p>This declaration is not in the extracted data.</p></div>`;
    return el;
  }
  const views = [['written', 'As written']];
  if (d.type && d.kind !== 'field') views.push(['printed', 'Full statement']);
  if (d.source && d.source.trim() !== d.header.trim()) views.push(['source', d.kind === 'theorem' ? 'Proof' : 'Source']);
  const used = DB.usedBy.get(d.name) || [];
  const uses = d.uses.filter((u) => u !== d.name && DB.byName.has(u));
  const href = sourceHref(d);
  el.innerHTML = `
    <div class="decl-head">
      ${kindBadge(d)}
      <a class="decl-name" data-decl="${esc(d.name)}">${esc(shortName(d.name))}</a>
      <span class="decl-where" title="${esc(moduleFile(d.module))}">${esc(d.module)} · ${d.line}</span>
    </div>
    ${d.doc ? `<div class="decl-doc">${docMd(d.doc, d.module, d.name)}</div>` : '<div class="decl-doc muted"><p>No docstring.</p></div>'}
    <pre class="decl-code"></pre>
    <div class="decl-tabs">
      ${views.map(([v, l]) => `<button type="button" data-view="${v}">${l}</button>`).join('')}
      <button type="button" data-panel="uses">Uses ${uses.length}</button>
      <button type="button" data-panel="usedby">Used by ${used.length}</button>
      ${href ? `<a class="src-link" href="${esc(href)}" target="_blank" rel="noopener">Source ↗</a>` : ''}
    </div>
    <div class="decl-panel" hidden></div>`;
  const pre = $('.decl-code', el);
  const panel = $('.decl-panel', el);
  const show = (v) => {
    const text = v === 'printed' ? `${shortName(d.name)} :\n  ${d.type.replace(/\n/g, '\n  ')}` : v === 'source' ? d.source : d.header;
    pre.innerHTML = highlight(text, d);
    for (const b of el.querySelectorAll('[data-view]')) b.classList.toggle('on', b.dataset.view === v);
  };
  show(opts.view || 'written');
  if (opts.maxHeight) pre.style.maxHeight = opts.maxHeight;
  el.addEventListener('click', (e) => {
    const vb = e.target.closest('[data-view]');
    if (vb) { show(vb.dataset.view); return; }
    const pb = e.target.closest('[data-panel]');
    if (!pb) return;
    const which = pb.dataset.panel;
    const on = pb.classList.contains('on');
    for (const b of el.querySelectorAll('[data-panel]')) b.classList.remove('on');
    if (on) { panel.hidden = true; return; }
    pb.classList.add('on');
    const list = which === 'uses' ? uses : used;
    panel.innerHTML = list.length
      ? `<div class="chips">${list.slice().sort().map((n) => refLink(n)).join('')}</div>`
      : `<span class="muted">${which === 'uses' ? 'It uses no other declaration of this repository.' : 'No other declaration of this repository uses it.'}</span>`;
    panel.hidden = false;
  });
  return el;
}

// ---------------------------------------------------------------------------------------------
// The drawer

const drawerHistory = [];

function openDrawer(name, push = true) {
  const drawer = $('#drawer');
  if (push && drawer.dataset.current && drawer.dataset.current !== name) drawerHistory.push(drawer.dataset.current);
  drawer.dataset.current = name;
  const d = DB.byName.get(name);
  drawer.innerHTML = `
    <div class="drawer-bar">
      <button type="button" data-act="back" title="${drawerHistory.length ? `Back to ${esc(shortName(drawerHistory[drawerHistory.length - 1]))}` : 'Back to the page'}">← Back</button>
      <span class="spacer"></span>
      ${d ? '<button type="button" data-act="module">Open its module</button>' : ''}
      <button type="button" data-act="close" aria-label="Close">Close</button>
    </div>`;
  drawer.appendChild(declCard(name, { view: 'written' }));
  drawer.hidden = false;
  drawer.scrollTop = 0;
}

// Back to the declaration opened before this one, or to the page if this is the first.
function drawerBack() {
  if (drawerHistory.length) openDrawer(drawerHistory.pop(), false);
  else closeDrawer();
}

function closeDrawer() {
  const drawer = $('#drawer');
  drawer.hidden = true;
  drawer.dataset.current = '';
  drawerHistory.length = 0;
}

// ---------------------------------------------------------------------------------------------
// Directives

// What a reader must read to believe a statement: the definitions reachable from `seeds`, through
// definitions only. Theorems are checked by Lean, and the channels and specs of
// `PilLean.Security` and the arguments of `PilLean.Arguments` are proof devices, so neither needs
// reading.
function trustClosure(seeds) {
  const seen = new Set();
  const stack = [...seeds];
  while (stack.length) {
    const n = stack.pop();
    if (seen.has(n)) continue;
    const d = DB.byName.get(n);
    if (!d || d.kind === 'theorem') continue;
    if (d.module.startsWith('PilLean.Security') || d.module.startsWith('PilLean.Arguments')) continue;
    seen.add(n);
    for (const u of d.uses) stack.push(u);
  }
  return [...seen].map((n) => DB.byName.get(n));
}

function linesOf(ds) {
  return ds.reduce((s, d) => s + (d.endLine - d.line + 1), 0);
}

function renderTrust(el, args) {
  const seeds = args.map(resolveRef).filter(Boolean);
  const ds = trustClosure(seeds).filter((d) => d.kind !== 'field' && d.kind !== 'constructor');
  const groups = new Map();
  for (const d of ds) {
    if (!groups.has(d.module)) groups.set(d.module, []);
    groups.get(d.module).push(d);
  }
  const mods = [...groups.keys()].sort((a, b) => groups.get(b).length - groups.get(a).length);
  el.innerHTML = `
    <div class="stat-row">
      <div class="stat"><b>${ds.length}</b><span>definitions to read</span></div>
      <div class="stat"><b>${linesOf(ds).toLocaleString('en')}</b><span>lines of them</span></div>
      <div class="stat"><b>${mods.length}</b><span>modules they sit in</span></div>
    </div>
    ${mods.map((m) => {
      const g = groups.get(m).sort((a, b) => a.line - b.line);
      return `<details class="group-list"><summary><span class="mono">${esc(m)}</span><span class="count">${g.length} · ${linesOf(g)} lines</span></summary>
        <div class="chips">${g.map((d) => refLink(d.name)).join('')}</div></details>`;
    }).join('')}`;
}

// Edges between the given declarations, as `[b, a]` when the proof of `a` uses `b`: `b` is
// reachable from `a`'s uses through theorems only. Definitions stop the search, since what a
// definition refers to is part of what it means, not of a proof; `ziskSystem`, for one, packs every
// AIR's soundness theorem. Edges implied by two others are dropped.
function graphEdges(nodes) {
  const set = new Set(nodes);
  const deps = new Map(nodes.map((a) => [a, new Set()]));
  for (const a of nodes) {
    const seen = new Set([a]);
    const stack = [...(DB.byName.get(a)?.uses || [])];
    while (stack.length) {
      const n = stack.pop();
      if (seen.has(n)) continue;
      seen.add(n);
      if (set.has(n)) { deps.get(a).add(n); continue; }
      const d = DB.byName.get(n);
      if (d && d.kind === 'theorem') for (const u of d.uses) stack.push(u);
    }
  }
  // the transitive reduction: drop `b → a` when `a` also depends on `b` through another node
  const reach = (from, target, skip) => {
    const seen = new Set();
    const stack = [...deps.get(from)].filter((x) => x !== skip);
    while (stack.length) {
      const n = stack.pop();
      if (n === target) return true;
      if (seen.has(n)) continue;
      seen.add(n);
      for (const m of deps.get(n) || []) stack.push(m);
    }
    return false;
  };
  const edges = [];
  for (const a of nodes) for (const b of deps.get(a)) if (!reach(a, b, b)) edges.push([b, a]);
  return edges;
}

function renderGraph(el, args) {
  const nodes = args.map(resolveRef).filter(Boolean);
  if (!window.dagre) { el.innerHTML = '<p class="muted">The graph needs the dagre library, which did not load.</p>'; return; }
  const g = new dagre.graphlib.Graph();
  g.setGraph({ rankdir: 'TB', nodesep: 18, ranksep: 34, marginx: 12, marginy: 12 });
  g.setDefaultEdgeLabel(() => ({}));
  for (const n of nodes) g.setNode(n, { width: shortName(n).length * 7.3 + 22, height: 28 });
  const edges = graphEdges(nodes);
  for (const [a, b] of edges) g.setEdge(a, b);
  dagre.layout(g);
  const W = Math.ceil(g.graph().width), H = Math.ceil(g.graph().height);
  let svg = `<svg viewBox="0 0 ${W} ${H}" width="${W}" role="img" aria-label="Which of these declarations each one relies on">`;
  svg += '<defs><marker id="arr" viewBox="0 0 8 8" refX="7" refY="4" markerWidth="7" markerHeight="7" orient="auto"><path class="arrow" d="M0,0 L8,4 L0,8 z"/></marker></defs>';
  for (const e of g.edges()) {
    const pts = g.edge(e).points;
    svg += `<path class="edge" marker-end="url(#arr)" d="M${pts.map((p) => `${p.x.toFixed(1)},${p.y.toFixed(1)}`).join(' L')}"/>`;
  }
  for (const n of g.nodes()) {
    const v = g.node(n);
    const d = DB.byName.get(n);
    svg += `<g class="node ${d ? esc(d.kind) : ''}" data-decl="${esc(n)}" transform="translate(${(v.x - v.width / 2).toFixed(1)},${(v.y - v.height / 2).toFixed(1)})">
      <rect width="${v.width}" height="${v.height}" rx="6"/><text x="${v.width / 2}" y="18.5" text-anchor="middle">${esc(shortName(n))}</text></g>`;
  }
  svg += '</svg>';
  el.className = 'graph';
  el.innerHTML = svg;
}

function differencesOf(doc) {
  const out = [];
  const re = /(^|\n)(## Differences from ZisK|Where it deviates from ZisK:)([\s\S]*?)(?=\n## |$)/g;
  for (const m of doc.matchAll(re)) out.push(m[3].trim());
  return out;
}

function renderDifferences(el) {
  let html = '';
  for (const m of DB.modules) {
    const parts = m.docs.flatMap((b) => differencesOf(b.doc));
    if (!parts.length) continue;
    html += `<h4><a data-module="${esc(m.name)}">${esc(shortName(m.name))}</a></h4>${parts.map((t) => docMd(t, m.name)).join('')}`;
  }
  el.innerHTML = html;
}

function renderStats(el) {
  const thms = DB.decls.filter((d) => d.kind === 'theorem' && !d.lemma);
  const lemmas = DB.decls.filter((d) => d.lemma);
  const defs = DB.decls.filter((d) => ['def', 'structure', 'inductive', 'instance'].includes(d.kind));
  el.innerHTML = `<div class="stat-row">
    <div class="stat"><b>${thms.length}</b><span>theorems</span></div>
    <div class="stat"><b>${lemmas.length}</b><span>lemmas</span></div>
    <div class="stat"><b>${defs.length}</b><span>definitions</span></div>
    <div class="stat"><b>${DB.modules.filter(hasDecls).length}</b><span>modules</span></div>
    <div class="stat"><b>${linesOf(DB.decls).toLocaleString('en')}</b><span>lines of declarations</span></div>
  </div>`;
}

// How the lines split between the spec and the proofs, and the `n` longest proofs.
function renderLongest(el, args) {
  const n = parseInt(args[0], 10) || 15;
  const lines = (t) => t.split('\n').length;
  const thms = DB.decls.filter((d) => d.kind === 'theorem');
  const proof = (d) => lines(d.source) - lines(d.header);
  const proofLines = thms.reduce((k, d) => k + proof(d), 0);
  const specLines = DB.decls.filter((d) => d.kind !== 'field' && d.kind !== 'constructor')
    .reduce((k, d) => k + lines(d.kind === 'theorem' ? d.header : d.source), 0);
  const top = thms.slice().sort((a, b) => proof(b) - proof(a)).slice(0, n);
  el.innerHTML = `<div class="stat-row">
      <div class="stat"><b>${specLines.toLocaleString('en')}</b><span>lines of spec: definitions and statements</span></div>
      <div class="stat"><b>${proofLines.toLocaleString('en')}</b><span>lines of proof</span></div>
    </div>
    <table><thead><tr><th>Proof</th><th>Module</th><th>Lines</th></tr></thead><tbody>
    ${top.map((d) => `<tr><td>${refLink(d.name)}</td><td><a data-module="${esc(d.module)}" data-spec="1">${esc(moduleFile(d.module))}</a></td><td>${proof(d)}</td></tr>`).join('')}
    </tbody></table>`;
}

function renderList(el, args) {
  el.innerHTML = args.map(resolveRef).filter(Boolean).map((n) => rowDecl(DB.byName.get(n))).join('');
}

function renderDirectives(root) {
  for (const el of root.querySelectorAll('.dir')) {
    const dir = el.dataset.dir;
    const args = (el.dataset.arg || '').split(/\s+/).filter(Boolean);
    if (dir === 'decl') {
      const n = resolveRef(args[0] || '');
      el.replaceWith(declCard(n || args[0], { view: args[1] }));
    } else if (dir === 'graph') renderGraph(el, args);
    else if (dir === 'trust') renderTrust(el, args);
    else if (dir === 'differences') renderDifferences(el);
    else if (dir === 'stats') renderStats(el);
    else if (dir === 'longest') renderLongest(el, args);
    else if (dir === 'list') renderList(el, args);
  }
}

// ---------------------------------------------------------------------------------------------
// Pages

const pageCache = new Map();

async function pageText(id) {
  if (!pageCache.has(id)) {
    const res = await fetch(`pages/${id}.md`, { cache: 'no-cache' });
    pageCache.set(id, res.ok ? await res.text() : `# Not found\n\nThe page \`${id}\` is missing.`);
  }
  return pageCache.get(id);
}

function renderNav(active, headings = []) {
  const nav = $('#nav');
  let html = '';
  let group = '';
  for (const p of PAGES) {
    if (p.group !== group) { group = p.group; html += `<div class="group">${esc(group)}</div>`; }
    html += `<a class="page ${p.id === active ? 'active' : ''}" href="#${p.id}">${esc(p.title)}</a>`;
    if (p.id === active && headings.length) {
      html += `<div class="toc">${headings.map((h, i) => `<a data-scroll="${i}">${esc(h.textContent)}</a>`).join('')}</div>`;
    }
  }
  nav.innerHTML = html;
}

async function showPage(id) {
  const main = $('#main');
  if (id === 'explorer') { renderNav(id); showExplorer(); return; }
  const text = await pageText(id);
  const wrap = document.createElement('div');
  wrap.className = 'prose';
  wrap.innerHTML = md(preprocess(text));
  const first = wrap.querySelector('h1 + p');
  if (first) first.classList.add('lede');
  renderDirectives(wrap);
  main.replaceChildren(wrap);
  const headings = [...wrap.querySelectorAll('h2')];
  renderNav(id, headings);
  $('#nav').addEventListener('click', (e) => {
    const a = e.target.closest('[data-scroll]');
    if (a) headings[+a.dataset.scroll].scrollIntoView({ behavior: 'smooth', block: 'start' });
  });
  window.scrollTo(0, 0);
}

// ---------------------------------------------------------------------------------------------
// Explorer

const explorer = { module: 'Zisk.Correct', query: '', kinds: new Set(['theorem', 'lemma', 'def']), spec: true };

// What the Explorer's filter calls a declaration: a theorem, a lemma or a definition.
function category(d) {
  if (d.kind === 'theorem') return d.lemma ? 'lemma' : 'theorem';
  return 'def';
}

function rowDecl(d) {
  const firstPara = (d.doc || '').split(/\n\n/)[0];
  return `<div class="row-decl">
    ${kindBadge(d)}
    <a class="rd-name" data-decl="${esc(d.name)}">${esc(shortName(d.name))}</a>
    <div class="rd-doc">${firstPara ? docMd(firstPara, d.module, d.name) : '<p>No docstring.</p>'}</div>
  </div>`;
}

// A declaration as the spec shows it: its docstring and its code, a theorem without its proof.
function specDecl(d) {
  const code = d.kind === 'theorem' ? d.header : d.source;
  return `<div class="spec-decl">
    <div class="sd-head">${kindBadge(d)}
      <a class="rd-name" data-decl="${esc(d.name)}">${esc(shortName(d.name))}</a></div>
    ${d.doc ? `<div class="sd-doc">${docMd(d.doc, d.module, d.name)}</div>` : ''}
    <pre class="decl-code">${highlight(code, d)}</pre>
  </div>`;
}

// The counts of the module tree, after the filter changes.
function showExplorerCounts() {
  for (const a of document.querySelectorAll('.mod-tree a[data-module]')) {
    const n = a.querySelector('.n');
    if (n) n.textContent = (DB.byModule.get(a.dataset.module) || []).filter(visibleDecl).length;
  }
}

function visibleDecl(d) {
  if (d.kind === 'field' || d.kind === 'constructor') return false;
  return explorer.kinds.has(category(d));
}

// A module with declarations. The others only import the rest (`PilLean.lean`, `Zisk.lean`) or
// check axioms (`Axioms.lean`), which the explorer cannot show.
function hasDecls(m) {
  return (DB.byModule.get(m.name) || []).length > 0;
}

function showExplorer() {
  const main = $('#main');
  const wrap = document.createElement('div');
  wrap.className = 'prose wide';
  const dirs = new Map();
  for (const m of DB.modules.filter(hasDecls)) {
    const dir = m.name.includes('.') ? m.name.split('.').slice(0, -1).join('/') : m.name;
    if (!dirs.has(dir)) dirs.set(dir, []);
    dirs.get(dir).push(m);
  }
  const tree = [...dirs.entries()].map(([dir, ms]) => `<div class="dir">${esc(dir)}</div>${ms.map((m) =>
    `<a data-module="${esc(m.name)}" class="${m.name === explorer.module ? 'active' : ''}">${esc(m.name.split('.').pop())}<span class="n">${(DB.byModule.get(m.name) || []).filter(visibleDecl).length}</span></a>`).join('')}`).join('');
  wrap.innerHTML = `
    <h1>Explorer</h1>
    <p class="lede">Every theorem and definition of <code>PilLean</code> and <code>Zisk</code>, module by module, with the module's own explanation between them. Select one to see its statement, its source and what it relies on.</p>
    <div class="explorer">
      <div class="mod-tree">${tree}</div>
      <div>
        <div class="filters">
          <input type="search" id="ex-q" placeholder="Filter by name or docstring, across all modules" value="${esc(explorer.query)}" aria-label="Filter declarations">
          <div class="kind-filter" role="group" aria-label="Show">${[['theorem', 'Theorems'], ['lemma', 'Lemmas'], ['def', 'Definitions']].map(([k, l]) =>
            `<button type="button" class="chip ${k}" data-kind="${k}" aria-pressed="${explorer.kinds.has(k)}">${l}</button>`).join('')}</div>
          <label title="Show each declaration in one line, the start of its docstring, instead of its code"><input type="checkbox" id="ex-spec" ${explorer.spec ? '' : 'checked'}> Hide code</label>
        </div>
        <div id="ex-body"></div>
      </div>
    </div>`;
  main.replaceChildren(wrap);
  renderExplorerBody();
  $('#ex-q').addEventListener('input', (e) => { explorer.query = e.target.value; renderExplorerBody(); });
  for (const b of document.querySelectorAll('.kind-filter [data-kind]')) {
    b.addEventListener('click', () => {
      const k = b.dataset.kind;
      if (explorer.kinds.has(k)) explorer.kinds.delete(k); else explorer.kinds.add(k);
      b.setAttribute('aria-pressed', String(explorer.kinds.has(k)));
      showExplorerCounts();
      renderExplorerBody();
    });
  }
  $('#ex-spec').addEventListener('change', (e) => { explorer.spec = !e.target.checked; renderExplorerBody(); });
}

function renderExplorerBody() {
  const body = $('#ex-body');
  const q = explorer.query.trim().toLowerCase();
  if (q) {
    $('.mod-tree .mod-toc')?.remove();
    const hits = DB.decls.filter((d) => visibleDecl(d) && (d.name.toLowerCase().includes(q) || d.doc.toLowerCase().includes(q))).slice(0, 300);
    body.innerHTML = hits.length ? `<p class="muted">${hits.length === 300 ? 'The first 300' : hits.length} matches.</p>${hits.map(rowDecl).join('')}` : '<p class="empty">Nothing matches.</p>';
    return;
  }
  const m = DB.modByName.get(explorer.module) || DB.modules[0];
  const items = [];
  for (const b of m.docs) items.push({ line: b.line, html: `<div class="mod-doc">${docMd(b.doc, m.name)}</div>` });
  const decls = (DB.byModule.get(m.name) || []).filter(visibleDecl);
  for (const d of decls) items.push({ line: d.line, html: explorer.spec ? specDecl(d) : rowDecl(d) });
  items.sort((a, b) => a.line - b.line);
  const href = SOURCE_URL ? `<a href="${esc(`${SOURCE_URL}/${moduleFile(m.name)}`)}" target="_blank" rel="noopener">Source ↗</a>` : '';
  const imports = m.imports.length ? `<p class="muted">Imports ${m.imports.map((i) => `<a data-module="${esc(i)}">${esc(i)}</a>`).join(', ')}.</p>` : '';
  body.innerHTML = `<h2 style="margin-top:0"><span class="mono" style="font-size:0.8em">${esc(moduleFile(m.name))}</span></h2>${imports}${href}${items.map((i) => i.html).join('')}`;
  renderModuleToc(body);
}

// The sections of the open module, from the headings of its docstrings, listed under it in the
// module tree. The first heading is the module's title, and is left out.
function renderModuleToc(body) {
  const tree = $('.mod-tree');
  if (!tree) return;
  tree.querySelector('.mod-toc')?.remove();
  const heads = [...body.querySelectorAll('.mod-doc h1, .mod-doc h2, .mod-doc h3')].slice(1);
  if (!heads.length) return;
  const toc = document.createElement('div');
  toc.className = 'mod-toc';
  toc.innerHTML = heads.map((h, n) => {
    h.id = `sec-${n}`;
    return `<a data-sec="${h.id}" class="l${h.tagName[1]}">${esc(h.textContent)}</a>`;
  }).join('');
  tree.querySelector('a.active')?.after(toc);
}

function openModule(name, spec) {
  explorer.module = name;
  explorer.query = '';
  if (spec !== undefined) explorer.spec = spec;
  if (location.hash !== '#explorer') location.hash = 'explorer';
  else showExplorer();
  window.scrollTo(0, 0);
}

// ---------------------------------------------------------------------------------------------
// Search

function searchDecls(q) {
  const t = q.trim().toLowerCase();
  if (!t) return [];
  const scored = [];
  for (const d of DB.decls) {
    if (d.kind === 'field' || d.kind === 'constructor') continue;
    const s = shortName(d.name).toLowerCase();
    const last = s.split('.').pop();
    let score = 0;
    if (last === t) score = 100;
    else if (last.startsWith(t)) score = 60;
    else if (s.includes(t)) score = 40;
    else if (d.doc.toLowerCase().includes(t)) score = 10;
    if (score) scored.push([score + (d.kind === 'theorem' ? 2 : 0) - s.length / 100, d]);
  }
  return scored.sort((a, b) => b[0] - a[0]).slice(0, 30).map((x) => x[1]);
}

function setupSearch() {
  const input = $('#search');
  const box = $('#search-results');
  let hits = [];
  let sel = 0;
  const draw = () => {
    box.innerHTML = hits.length
      ? hits.map((d, i) => `<button type="button" data-i="${i}" class="${i === sel ? 'sel' : ''}"><div class="r-name">${esc(shortName(d.name))} ${kindBadge(d)}</div><div class="r-doc">${esc((d.doc || '').split('\n')[0].slice(0, 140))}</div></button>`).join('')
      : '<div class="empty" style="padding:10px 12px">Nothing matches.</div>';
    box.hidden = !input.value.trim();
  };
  input.addEventListener('input', () => { hits = searchDecls(input.value); sel = 0; draw(); });
  input.addEventListener('keydown', (e) => {
    if (e.key === 'ArrowDown') { sel = Math.min(sel + 1, hits.length - 1); draw(); e.preventDefault(); }
    else if (e.key === 'ArrowUp') { sel = Math.max(sel - 1, 0); draw(); e.preventDefault(); }
    else if (e.key === 'Enter' && hits[sel]) { openDrawer(hits[sel].name); box.hidden = true; }
    else if (e.key === 'Escape') { box.hidden = true; input.blur(); }
  });
  box.addEventListener('click', (e) => {
    const b = e.target.closest('[data-i]');
    if (b) { openDrawer(hits[+b.dataset.i].name); box.hidden = true; }
  });
  document.addEventListener('click', (e) => { if (!e.target.closest('.search')) box.hidden = true; });
}

// ---------------------------------------------------------------------------------------------
// Wiring

// Pages that were merged into others, by their old names.
const MOVED = { deviations: 'scope', missing: 'scope' };

function route() {
  const id = MOVED[location.hash.slice(1)] || location.hash.slice(1);
  const page = PAGES.find((p) => p.id === id) ? id : 'overview';
  $('#nav').dataset.open = 'false';
  showPage(page);
}

document.addEventListener('click', (e) => {
  const act = e.target.closest('[data-act]');
  if (act) {
    const drawer = $('#drawer');
    if (act.dataset.act === 'close') closeDrawer();
    else if (act.dataset.act === 'back') drawerBack();
    else if (act.dataset.act === 'module') {
      const d = DB.byName.get(drawer.dataset.current);
      closeDrawer();
      if (d) openModule(d.module);
    }
    return;
  }
  const sec = e.target.closest('[data-sec]');
  if (sec) { e.preventDefault(); document.getElementById(sec.dataset.sec)?.scrollIntoView({ behavior: 'smooth', block: 'start' }); return; }
  const mod = e.target.closest('[data-module]');
  if (mod) { e.preventDefault(); openModule(mod.dataset.module, mod.dataset.spec ? true : undefined); return; }
  const ref = e.target.closest('[data-decl]');
  if (ref && DB.byName.has(ref.dataset.decl)) { e.preventDefault(); openDrawer(ref.dataset.decl); }
});
document.addEventListener('keydown', (e) => {
  const typing = ['INPUT', 'TEXTAREA'].includes(document.activeElement?.tagName);
  if (e.key === 'Escape' && !$('#drawer').hidden) closeDrawer();
  if (e.key === 'ArrowLeft' && !$('#drawer').hidden && !typing && !e.altKey && !e.metaKey && !e.ctrlKey) {
    e.preventDefault();
    drawerBack();
  }
  if (e.key === '/' && !typing) { e.preventDefault(); $('#search').focus(); }
});
// The theme: the system's, until the reader picks one with the button of the top bar or `t`. The
// choice is kept in this browser, and `index.html` applies it before the page paints.
const darkQuery = window.matchMedia('(prefers-color-scheme: dark)');

function currentTheme() {
  return document.documentElement.dataset.theme || (darkQuery.matches ? 'dark' : 'light');
}

function showThemeButton() {
  const btn = $('#theme-btn');
  const dark = currentTheme() === 'dark';
  const label = dark ? 'Switch to light mode' : 'Switch to dark mode';
  btn.dataset.shows = dark ? 'dark' : 'light';
  btn.setAttribute('aria-label', label);
  btn.title = `${label} (t)`;
}

function toggleTheme() {
  const next = currentTheme() === 'dark' ? 'light' : 'dark';
  document.documentElement.dataset.theme = next;
  try { localStorage.setItem('theme', next); } catch (e) { /* not kept: private window */ }
  showThemeButton();
}

$('#theme-btn').addEventListener('click', toggleTheme);
darkQuery.addEventListener('change', showThemeButton);
document.addEventListener('keydown', (e) => {
  const typing = ['INPUT', 'TEXTAREA'].includes(document.activeElement?.tagName);
  if (e.key === 't' && !typing && !e.metaKey && !e.ctrlKey && !e.altKey) toggleTheme();
});
showThemeButton();

// The help panel: `pages/help.md`, opened from the `?` button of the top bar, on any page.
async function toggleHelp(open) {
  const pop = $('#help-pop');
  const btn = $('#help-btn');
  const show = open ?? pop.hidden;
  if (show && !pop.innerHTML) pop.innerHTML = md(preprocess(await pageText('help')));
  pop.hidden = !show;
  btn.setAttribute('aria-expanded', String(show));
}
$('#help-btn').addEventListener('click', (e) => { e.stopPropagation(); toggleHelp(); });
document.addEventListener('click', (e) => {
  const pop = $('#help-pop');
  if (pop.hidden) return;
  // a link inside the panel closes it once followed; a click outside closes it too
  if (!e.target.closest('#help-pop') || e.target.closest('a')) toggleHelp(false);
});
document.addEventListener('keydown', (e) => { if (e.key === 'Escape') toggleHelp(false); });
$('#menu-btn').addEventListener('click', () => {
  const nav = $('#nav');
  nav.dataset.open = nav.dataset.open === 'true' ? 'false' : 'true';
});
window.addEventListener('hashchange', route);

loadData().then(() => { setupSearch(); route(); }).catch((err) => {
  $('#main').innerHTML = `<div class="prose"><h1>The data did not load</h1><p>${esc(err.message)}</p></div>`;
});
