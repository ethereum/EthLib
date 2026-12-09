// The folders of the site: each module's path is a folder, which may hold a module and others.
import { readSite, type Summary } from "./model";

export interface Totals {
  modules: number;
  defs: number;
  theorems: number;
}

export interface Folder {
  /** The path from the root of the site, such as `Base/Uint64/`, or `` for the root. */
  path: string;
  /** The module of the same name, such as `EthLib.Base.Uint64`. */
  module: string;
  /** The page of that module, when it has one. */
  page: Summary | null;
  /** The title of the module, from its page or from its doc. */
  title: string;
  children: Folder[];
  totals: Totals;
}

const add = (a: Totals, b: Totals): Totals => ({
  modules: a.modules + b.modules,
  defs: a.defs + b.defs,
  theorems: a.theorems + b.theorems,
});

const own = (page: Summary | null): Totals =>
  page
    ? { modules: 1, defs: page.defs, theorems: page.theorems }
    : { modules: 0, defs: 0, theorems: 0 };

let root: Folder | undefined;

/** The tree of every folder, with the totals of each. */
export function tree(): Folder {
  if (root) return root;
  const folders = new Map<string, Folder>();
  const folder = (parts: string[]): Folder => {
    const path = parts.length ? `${parts.join("/")}/` : "";
    let f = folders.get(path);
    if (!f) {
      const module = ["EthLib", ...parts].join(".");
      f = { path, module, page: null, title: readSite().titles[module] ?? "", children: [], totals: own(null) };
      folders.set(path, f);
      if (parts.length) folder(parts.slice(0, -1)).children.push(f);
    }
    return f;
  };
  for (const page of readSite().nav) {
    const f = folder(page.module.split(".").slice(1));
    f.page = page;
    f.title = page.title;
  }
  const total = (f: Folder): Totals => {
    f.children.sort((a, b) => a.path.localeCompare(b.path));
    f.totals = f.children.map(total).reduce(add, own(f.page));
    return f.totals;
  };
  root = folder([]);
  total(root);
  return root;
}

/** Every folder, the root first. */
export function folders(): Folder[] {
  const out: Folder[] = [];
  const walk = (f: Folder): void => {
    out.push(f);
    f.children.forEach(walk);
  };
  walk(tree());
  return out;
}


export type { Summary };
