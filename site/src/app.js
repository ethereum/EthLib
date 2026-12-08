"use strict";

const D = window.ETHLIB;
const $ = (sel, el = document) => el.querySelector(sel);
const short = (n) => n.split(".").pop();
const esc = (s) => s.replace(/[&<>"]/g, (c) => ({ "&": "&amp;", "<": "&lt;", ">": "&gt;", '"': "&quot;" })[c]);
const STANDARD_AXIOMS = ["propext", "Classical.choice", "Quot.sound"];

/* ---------- Doc comments: paragraphs, inline code, powers ---------- */

function inline(s) {
  return esc(s)
    .replace(/`([^`]+)`/g, (_, c) => `<code>${c.replace(/(\w)\^(\w+)/g, "$1<sup>$2</sup>")}</code>`)
    .replace(/\[([^\]]+)\]\((https?:[^)]+)\)/g, '<a href="$2" target="_blank" rel="noopener">$1</a>');
}
let MODULE_REFS = null;
function moduleRefs() {
  if (!MODULE_REFS) {
    MODULE_REFS = {};
    for (const m of D.doc.matchAll(/^\[([^\]]+)\]:\s*(\S+)/gm)) MODULE_REFS[m[1].toLowerCase()] = m[2];
  }
  return MODULE_REFS;
}

/* Markdown paragraphs, with the reference links `[text][label]` that `[label]: url` lines define. */
function md(s) {
  if (!s) return "";
  // A doc comment may use a label that the module doc defines.
  const refs = { ...(window.ETHLIB && ETHLIB.doc ? moduleRefs() : {}) };
  s = s.replace(/^\[([^\]]+)\]:\s*(\S+).*$/gm, (_, label, url) => { refs[label.toLowerCase()] = url; return ""; });
  return s.trim().split(/\n\s*\n/).filter((p) => p.trim()).map((p) => {
    let html = inline(p.replace(/\n/g, " "));
    html = html.replace(/\[([^\]]+)\]\[([^\]]*)\]/g, (m, text, label) => {
      const url = refs[(label || text).toLowerCase()];
      return url ? `<a href="${esc(url)}" target="_blank" rel="noopener">${text}</a>` : text;
    });
    return `<p>${html}</p>`;
  }).join("");
}

/* ---------- Lean lexer ---------- */

const KEYWORDS = new Set(("theorem lemma def abbrev inductive structure class instance where extends " +
  "namespace section end open public private protected noncomputable partial unsafe module import " +
  "variable universe if then else match with fun λ let in have show from by do return for at " +
  "deriving termination_by decreasing_by mutual calc ∀ ∃ Type Prop Sort").split(" "));
const TACTICS = new Set(("unfold split rename_i simp simp_all simp_arith dsimp rw rwa exact intro " +
  "intros rintro constructor omega obtain refine induction cases rcases generalize apply decide rfl " +
  "use exists trivial aesop norm_num linarith nlinarith positivity ext funext subst congr exfalso " +
  "contradiction assumption specialize change exact? apply? grind nofun nomatch").split(" "));
const isIdStart = (c) => /[\p{L}_]/u.test(c) && c !== "λ";
const isIdRest = (c) => /[\p{L}\p{N}_'!?.₀-₉]/u.test(c);

/* Classes for each character of the joined lines. */
function lex(text) {
  const cls = new Array(text.length).fill("");
  let i = 0;
  const mark = (a, b, c) => { for (let k = a; k < b; k++) cls[k] = c; };
  while (i < text.length) {
    const c = text[i];
    if (text.startsWith("--", i)) {
      let j = text.indexOf("\n", i); if (j < 0) j = text.length;
      mark(i, j, "t-com"); i = j;
    } else if (text.startsWith("/-", i)) {
      const doc = text[i + 2] === "-" || text[i + 2] === "!";
      let depth = 1, j = i + 2;
      while (j < text.length && depth) {
        if (text.startsWith("/-", j)) { depth++; j += 2; }
        else if (text.startsWith("-/", j)) { depth--; j += 2; }
        else j++;
      }
      mark(i, j, doc ? "t-doc" : "t-com"); i = j;
    } else if (c === '"') {
      let j = i + 1;
      while (j < text.length && text[j] !== '"') j += text[j] === "\\" ? 2 : 1;
      mark(i, j + 1, "t-str"); i = j + 1;
    } else if (/[0-9]/.test(c)) {
      let j = i; while (j < text.length && /[0-9_xa-fA-F]/.test(text[j])) j++;
      mark(i, j, "t-num"); i = j;
    } else if (isIdStart(c)) {
      let j = i + 1; while (j < text.length && isIdRest(text[j])) j++;
      const w = text.slice(i, j);
      mark(i, j, KEYWORDS.has(w) ? "t-kw" : TACTICS.has(w) ? "t-tac" : w === "sorry" ? "t-sorry" : "");
      i = j;
    } else if (text.startsWith("@[", i)) {
      mark(i, i + 2, "t-kw"); i += 2;
    } else if ("∀∃λ·".includes(c)) {
      mark(i, i + 1, "t-kw"); i++;
    } else if ("→↔∧∨¬≤≥≠<>=+-*/%^|:⟨⟩×∘∣∈∉⊆".includes(c)) {
      mark(i, i + 1, "t-op"); i++;
    } else i++;
  }
  return cls;
}

/* ---------- Code rendering with references ---------- */

function renderCode(code) {
  const text = code.lines.map((l) => l.text).join("\n");
  const cls = lex(text);
  const pre = document.createElement("pre");
  pre.className = "code";
  let base = 0;
  for (const line of code.lines) {
    const spans = code.spans.filter((s) => s.l === line.n)
      .map((s) => ({ s: s.s - line.from, e: s.e - line.from, c: s.c }))
      .filter((s) => s.s >= 0 && s.e <= line.text.length);
    let html = "", i = 0;
    const plain = (a, b) => {
      let k = a;
      while (k < b) {
        let j = k; while (j < b && cls[base + j] === cls[base + k]) j++;
        const t = esc(line.text.slice(k, j));
        html += cls[base + k] ? `<span class="${cls[base + k]}">${t}</span>` : t;
        k = j;
      }
    };
    for (const s of spans) {
      if (s.s < i) continue;
      plain(i, s.s);
      const t = esc(line.text.slice(s.s, s.e));
      if (s.c) {
        const local = D.where[s.c] ? " local-decl" : "";
        html += `<span class="h c${local}" data-c="${esc(s.c)}">${t}</span>`;
      } else html += `<span class="h v">${t}</span>`;
      i = s.e;
    }
    plain(i, line.text.length);
    const pad = " ".repeat(line.from);
    pre.insertAdjacentHTML("beforeend",
      `<div class="line"><span class="ln">${line.n}</span><span class="lc">${pad}${html}</span></div>`);
    base += line.text.length + 1;
  }
  return pre;
}

/* ---------- Links ---------- */

function hrefOf(name) {
  const page = D.where[name];
  if (!page) return null;
  return page === D.module ? `#${name}` : `${page}.html#${name}`;
}

function axiomsBadge(axioms) {
  const sorry = axioms.includes("sorryAx");
  const extra = axioms.filter((a) => !STANDARD_AXIOMS.includes(a));
  const title = axioms.length ? `Axioms: ${axioms.join(", ")}` : "No axioms";
  if (sorry) return `<span class="badge bad" title="${title}">contains sorry</span>`;
  if (extra.length) return `<span class="badge bad" title="${title}">extra axioms: ${esc(extra.join(", "))}</span>`;
  return `<span class="badge ok" title="${title}">✓ kernel-checked</span>`;
}

/* ---------- Page ---------- */

function theoremCard(t) {
  const el = document.createElement("article");
  el.className = "thm";
  el.id = t.name;
  el.dataset.search = (t.name + " " + (t.doc || "")).toLowerCase();
  const relies = t.relies.length
    ? `<span>Builds on</span><span class="chips">${t.relies.map((r) => {
        const h = hrefOf(r);
        return h ? `<a class="chip" href="${h}">${esc(short(r))}</a>` : `<span class="chip ext" title="${esc(r)}">${esc(short(r))}</span>`;
      }).join("")}</span>`
    : "";
  const also = t.also.length
    ? `<span>Also about</span><span class="chips">${t.also.map((a) =>
        `<a class="chip spec" href="#${esc(a)}">${esc(short(a))}</a>`).join("")}</span>`
    : "";
  el.innerHTML = `
    <div class="thm-body">
      <div class="thm-top">
        <span class="k k-theorem">theorem</span>
        <a class="thm-name" href="#${esc(t.name)}">${esc(short(t.name))}</a>
        ${axiomsBadge(t.axioms)}
        <a class="proof-link" href="${t.proofLink}" target="_blank" rel="noopener"
           title="The proof, at the commit of this build">proof · ${t.proofLines} lines ↗</a>
      </div>
      <div class="doc">${md(t.doc) || '<p class="nodoc">No doc comment.</p>'}</div>
      <div class="stmt"></div>
      ${relies || also ? `<div class="thm-foot">${relies}${also}</div>` : ""}
    </div>`;
  $(".stmt", el).append(renderCode(t.code));
  return el;
}

function specSection(item) {
  const sec = document.createElement("section");
  sec.className = "spec";
  sec.id = item.name;
  sec.dataset.search = (item.name + " " + (item.doc || "")).toLowerCase();
  const n = item.theorems.length;
  sec.innerHTML = `
    <div class="spec-head">
      <span class="k k-${item.kind}">${item.kind}</span>
      <h2>${esc(short(item.name))}</h2>
      <a class="src-link" href="${item.link}" target="_blank" rel="noopener">${esc(D.path)} L${item.code.from}–${item.code.to} ↗</a>
    </div>
    <div class="doc">${md(item.doc)}</div>
    ${item.ctors.length ? `<div class="ctors">${item.ctors.map((c) =>
      `<div class="ctor"><span class="mono">.${esc(short(c.name))}</span><span class="d">${inline(c.doc || "")}</span></div>`).join("")}</div>` : ""}
    <div class="def-code"></div>
    ${n ? `<div class="proven-title"><span class="check">✓</span> ${n} ${n > 1 ? "properties" : "property"} proven about <code>${esc(short(item.name))}</code></div>`
        : item.kind === "def" ? `<div class="proven-title none">No theorem states a property of <code>${esc(short(item.name))}</code> yet.</div>` : ""}
    <div class="thms"></div>`;
  $(".def-code", sec).append(renderCode(item.code));
  for (const t of item.theorems) $(".thms", sec).append(theoremCard(t));
  return sec;
}

function setupCommit() {
  const sha = D.git.sha.slice(0, 7);
  const commit = $("#commit");
  commit.href = `https://github.com/${D.git.repo}/commit/${D.git.sha}`;
  commit.title = `Built from ${D.git.branch ? D.git.branch + " at " : ""}${sha}: ${D.git.subject}\n${D.git.date}` +
    (D.git.dirty.length ? `\nUncommitted changes in: ${D.git.dirty.join(", ")}` : "");
  commit.innerHTML = `<span class="dot"></span>${D.git.branch ? esc(D.git.branch) + " · " : ""}${sha}${D.git.dirty.length ? " + local changes" : ""}`;
  if (D.git.dirty.length) commit.classList.add("dirty");
}

function render() {
  const main = $("#main");
  const parts = D.module.split(".");
  $("#crumbs").innerHTML = `<a href="index.html">EthLib</a> / ` +
    parts.slice(1).map((p, i) => i === parts.length - 2 ? `<b>${esc(p)}</b>` : esc(p)).join(" / ");

  const all = D.items.flatMap((i) => i.theorems).concat(D.facts);
  const axioms = [...new Set(all.flatMap((t) => t.axioms))];
  const sorries = all.filter((t) => t.axioms.includes("sorryAx")).length;
  const defs = D.items.filter((i) => i.kind === "def" || i.kind === "opaque").length;
  const types = D.items.filter((i) => i.kind === "inductive").length;
  const [title, ...rest] = D.doc.split(/\n\s*\n/);
  const hero = document.createElement("div");
  hero.className = "hero";
  hero.innerHTML = `
    <div class="eyebrow">${esc(D.module)}</div>
    <h1>${md(title + "\n\n" + (D.doc.match(/^\[[^\]]+\]:.*$/gm) || []).join("\n")).replace(/^<p>|<\/p>$/g, "")}</h1>
    <div class="lede">${md(rest.join("\n\n"))}</div>
    <div class="stats">
      ${D.proofOnly ? "" : `<div class="stat"><b>${defs}</b><span>${defs === 1 ? "definition" : "definitions"}</span></div>
      <div class="stat"><b>${types}</b><span>${types === 1 ? "type" : "types"}</span></div>`}
      <div class="stat"><b>${all.length}</b><span>${all.length === 1 ? "theorem" : "theorems"}</span></div>
      <div class="stat ${sorries ? "" : "ok"}"><b>${sorries}</b><span>sorry</span></div>
    </div>
    <div class="trust">${axioms.length ? "Every theorem is checked by Lean's kernel. Axioms used:" : all.length ? "Every theorem is checked by Lean's kernel, with no axiom." : ""}
      ${axioms.map((a) => `<span class="ax">${esc(a)}</span>`).join("")}</div>
    ${D.proofModules.map((p) => `<div class="proved"><div class="proved-label">What the proofs establish <span class="mono">${esc(p.name)}</span></div>${md(p.doc)}</div>`).join("")}
    <div class="files">
      <a href="${D.specLink}" target="_blank" rel="noopener">${D.proofOnly ? "proofs" : "spec"} · ${esc(D.path)} ↗</a>
      ${D.proofModules.map((p) => `<a href="${p.link}" target="_blank" rel="noopener">proofs · ${esc(p.path)} ↗</a>`).join("")}
    </div>`;
  main.append(hero);
  for (const item of D.items) main.append(specSection(item));
  if (D.facts.length) {
    const g = document.createElement("section");
    g.className = "general";
    g.id = "general";
    g.innerHTML = D.proofOnly
      ? `<h2>Theorems</h2><p>Facts that the proofs of the specification build on.</p>`
      : `<h2>Supporting facts</h2>
      <p>Theorems in the proof modules that state no property of a definition above, but that the proofs build on.</p>`;
    for (const t of D.facts) g.append(theoremCard(t));
    main.append(g);
  }
  renderToc();
}

function renderToc() {
  const toc = $("#toc");
  let html = D.items.length ? `<div class="toc-group"><div class="toc-title">Specification</div><div class="toc">` : "";
  for (const i of D.items) {
    html += `<a href="#${esc(i.name)}" data-target="${esc(i.name)}"><span class="k k-${i.kind}">${{ inductive: "type", instance: "inst" }[i.kind] || i.kind}</span>${esc(short(i.name))}${i.theorems.length ? `<span class="count">${i.theorems.length}</span>` : ""}</a>`;
    for (const t of i.theorems) html += `<a class="sub" href="#${esc(t.name)}" data-target="${esc(t.name)}">${esc(short(t.name))}</a>`;
  }
  if (D.items.length) html += `</div></div>`;
  if (D.facts.length) {
    html += `<div class="toc-group"><div class="toc-title">${D.proofOnly ? "Theorems" : "Supporting facts"}</div><div class="toc">`;
    for (const t of D.facts) html += `<a class="sub flat" href="#${esc(t.name)}" data-target="${esc(t.name)}">${esc(short(t.name))}</a>`;
    html += `</div></div>`;
  }
  toc.innerHTML = modulesNav() + html;
}

/* The other pages of the same namespace, then a link to every module. */
function modulesNav() {
  const parent = D.module.split(".").slice(0, -1).join(".");
  const siblings = D.nav.filter((p) => p.name.split(".").slice(0, -1).join(".") === parent ||
    p.name === D.module);
  return `<div class="toc-group"><div class="toc-title"><a href="index.html">All modules</a> · ${esc(parent)}</div>
    <select class="mod-select" onchange="location.href=this.value + '.html'">${siblings.map((p) =>
      `<option value="${esc(p.name)}" ${p.name === D.module ? "selected" : ""}>${esc(p.name.slice(parent.length + 1))}${p.proofOnly ? "  (proofs)" : ""}</option>`).join("")}</select></div>`;
}

/* ---------- Index ---------- */

function renderIndex() {
  $("#crumbs").innerHTML = "<b>EthLib</b>";
  $("#sidebar").remove();
  document.querySelector(".layout").classList.add("wide");
  const total = (k) => D.nav.reduce((a, p) => a + p[k], 0);
  const groups = new Map();
  for (const p of D.nav) {
    const dir = p.name.split(".").slice(0, -1).join(".");
    if (!groups.has(dir)) groups.set(dir, []);
    groups.get(dir).push(p);
  }
  const card = (p) => `
    <a class="mod-card" href="${esc(p.name)}.html" data-search="${esc((p.name + " " + p.title).toLowerCase())}">
      <div class="mod-name">${esc(short(p.name))}${p.proofOnly ? ' <span class="k k-theorem">proofs</span>' : ""}</div>
      <div class="mod-title">${inline(p.title)}</div>
      <div class="mod-stats">${p.defs ? `<span>${p.defs} def${p.defs > 1 ? "s" : ""}</span>` : ""}${p.types ? `<span>${p.types} type${p.types > 1 ? "s" : ""}</span>` : ""}<span class="ok">✓ ${p.theorems} theorem${p.theorems === 1 ? "" : "s"}</span>${p.sorry ? `<span class="bad">${p.sorry} sorry</span>` : ""}</div>
    </a>`;
  $("#main").innerHTML = `
    <div class="hero">
      <div class="eyebrow">EthLib</div>
      <h1>The specification, and what is proven about it</h1>
      <div class="lede"><p>Each page shows the definitions of one module of the specification, and under each definition the statements that Lean's kernel has checked about it.</p>
      <p>Proofs are not shown: each theorem links to its proof at the commit of this build.</p></div>
      <div class="stats">
        <div class="stat"><b>${D.nav.length}</b><span>modules</span></div>
        <div class="stat"><b>${total("defs")}</b><span>definitions</span></div>
        <div class="stat"><b>${total("theorems")}</b><span>theorems</span></div>
        <div class="stat ${total("sorry") ? "" : "ok"}"><b>${total("sorry")}</b><span>sorry</span></div>
      </div>
      <input class="search big" id="isearch" placeholder="Filter modules…  /" autocomplete="off">
    </div>
    ${[...groups].map(([dir, ps]) => `<section class="mod-group"><h2 class="mono">${esc(dir)}</h2>
      <div class="mod-grid">${ps.map(card).join("")}</div></section>`).join("")}`;
  $("#isearch").addEventListener("input", (e) => {
    const q = e.target.value.trim().toLowerCase();
    document.querySelectorAll(".mod-card").forEach((c) => { c.hidden = q && !c.dataset.search.includes(q); });
  });
}

/* ---------- Filter, hovers, theme, keys ---------- */

function filter(q) {
  q = q.trim().toLowerCase();
  document.querySelectorAll(".thm").forEach((el) => { el.hidden = q && !el.dataset.search.includes(q); });
  document.querySelectorAll(".spec").forEach((el) => {
    const self = el.dataset.search.includes(q);
    const any = [...el.querySelectorAll(".thm")].some((t) => !t.hidden);
    if (self && q) el.querySelectorAll(".thm").forEach((t) => { t.hidden = false; });
    el.hidden = q && !self && !any;
  });
  document.querySelectorAll("#toc a").forEach((a) => {
    const target = document.getElementById(a.dataset.target);
    a.classList.toggle("hidden", !!(target && target.hidden));
  });
}

function setupHover() {
  const box = $("#hover");
  document.addEventListener("mouseover", (e) => {
    const el = e.target.closest(".h.c");
    if (!el) { box.hidden = true; return; }
    const name = el.dataset.c;
    const sym = D.symbols[name];
    if (!sym) return;
    box.innerHTML = `<div class="sig">${lexHtml(sym.signature)}</div>` +
      (sym.doc ? `<div class="hd">${md(sym.doc.split(/\n\s*\n/)[0])}</div>` : "") +
      `<div class="meta">${esc(sym.kind)} · ${esc(sym.module || name)}${hrefOf(name) ? " · click to open" : ""}</div>`;
    box.hidden = false;
    const r = el.getBoundingClientRect();
    const w = Math.min(560, window.innerWidth - 24);
    box.style.left = `${Math.max(12, Math.min(r.left, window.innerWidth - w - 12))}px`;
    const below = r.bottom + 8;
    box.style.top = `${below + box.offsetHeight > window.innerHeight ? r.top - box.offsetHeight - 8 : below}px`;
  });
  document.addEventListener("click", (e) => {
    const el = e.target.closest(".h.c");
    if (!el) return;
    const h = hrefOf(el.dataset.c);
    if (h) location.href = h;
  });
  window.addEventListener("scroll", () => { box.hidden = true; }, { passive: true });
}

function lexHtml(text) {
  const cls = lex(text);
  let out = "", k = 0;
  while (k < text.length) {
    let j = k; while (j < text.length && cls[j] === cls[k]) j++;
    out += cls[k] ? `<span class="${cls[k]}">${esc(text.slice(k, j))}</span>` : esc(text.slice(k, j));
    k = j;
  }
  return out;
}

function setupSpy() {
  const links = new Map([...document.querySelectorAll("#toc a")].map((a) => [a.dataset.target, a]));
  const obs = new IntersectionObserver((entries) => {
    for (const e of entries) {
      if (!e.isIntersecting) continue;
      document.querySelectorAll("#toc a.active").forEach((a) => a.classList.remove("active"));
      const a = links.get(e.target.id);
      if (a) { a.classList.add("active"); a.scrollIntoView({ block: "nearest" }); }
    }
  }, { rootMargin: "-80px 0px -70% 0px" });
  document.querySelectorAll(".spec, .thm").forEach((el) => obs.observe(el));
}

function flashTarget() {
  const el = location.hash && document.getElementById(decodeURIComponent(location.hash.slice(1)));
  if (!el) return;
  el.classList.remove("flash"); void el.offsetWidth; el.classList.add("flash");
  setTimeout(() => el.classList.remove("flash"), 1600);
}

function setupTheme() {
  const saved = localStorage.getItem("ethlib-theme");
  const dark = saved ? saved === "dark" : matchMedia("(prefers-color-scheme: dark)").matches;
  document.documentElement.dataset.theme = dark ? "dark" : "light";
  const toggle = () => {
    const next = document.documentElement.dataset.theme === "dark" ? "light" : "dark";
    document.documentElement.dataset.theme = next;
    localStorage.setItem("ethlib-theme", next);
  };
  $("#theme").addEventListener("click", toggle);
  return toggle;
}

const toggleTheme = setupTheme();
setupCommit();
if (D.mode === "index") {
  renderIndex();
} else {
  render();
  setupHover();
  setupSpy();
  $("#search").addEventListener("input", (e) => filter(e.target.value));
}
window.addEventListener("hashchange", flashTarget);
document.addEventListener("keydown", (e) => {
  if (e.target.matches("input")) { if (e.key === "Escape") { e.target.value = ""; filter(""); e.target.blur(); } return; }
  if (e.key === "/") { e.preventDefault(); ($("#search") || $("#isearch")).focus(); }
  if (e.key === "t") toggleTheme();
});
if (location.hash) { const el = document.getElementById(decodeURIComponent(location.hash.slice(1))); if (el) el.scrollIntoView(); flashTarget(); }
