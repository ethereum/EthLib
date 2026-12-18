// The JSON that `model.py` writes, and the functions that read it at build time.
import { readFileSync, existsSync } from "node:fs";
import { join, resolve } from "node:path";

/** The directory of the model, which `build.sh` names. */
const MODEL = resolve(process.env.SITE_MODEL ?? ".build/model");

/** A reference inside a snippet: start, end, constant, kind and link from the root of the site. */
export type Ref = [number, number, string | null, string, string | null];

export interface Code {
  text: string;
  /** The 1-based line of the first line of the snippet in its file. */
  line: number;
  refs: Ref[];
}

export interface Theorem {
  name: string;
  kind: "theorem";
  doc: string | null;
  /** The axioms beyond those of Lean's logic. */
  axioms: string[];
  code: Code;
  /** The rule whose main contract the theorem states, with its link, if `coverage/characterizes.txt` says so. */
  characterizes: [string, string | null] | null;
  proof: string;
  lines: number;
}

/** An instance of a class of laws, listed under a definition that it covers. */
export interface Law {
  name: string;
  /** The link to the instance where its page shows it. */
  href: string | null;
  /** The class of laws, with its link. */
  class: [string, string | null];
  /** The doc comment of the class. */
  doc: string | null;
  axioms: string[];
  /** Each law of the class, specialized to the instance, after its doc comment. */
  code: Code;
  proof: string;
  lines: number;
}

export interface Definition {
  name: string;
  kind: string;
  doc: string | null;
  axioms: string[];
  code: Code;
  source: string;
  /** The theorems of the page about this definition. */
  theorems: Theorem[];
  /** The instances of classes of laws that cover this definition, from any page. */
  laws: Law[];
}

/** A proof module that mirrors the module of a page, such as `Base/Proofs/Address` for `Base/Address`. */
export interface Proofs {
  module: string;
  path: string;
  source: string;
  /** Its definitions and theorems, in the order of its file. */
  items: (Definition | Theorem)[];
}

export interface Page {
  module: string;
  path: string;
  heading: string;
  doc: string;
  proofModule: boolean;
  /** The definitions and theorems of the module, in the order of its file. */
  items: (Definition | Theorem)[];
  /** The proof modules that mirror this module, shown after its own declarations. */
  proofs: Proofs[];
  source: string;
}

export interface Summary {
  module: string;
  title: string;
  proof: boolean;
  defs: number;
  types: number;
  theorems: number;
  axioms: string[];
}

export interface Git {
  repo: string;
  sha: string;
  branch: string;
  date: string;
  subject: string;
}

export interface Site {
  git: Git;
  nav: Summary[];
  /** The title of each module without a page, such as `EthLib.Consensus`. */
  titles: Record<string, string>;
}

export interface Changed {
  name: string;
  k: string;
  m: string;
  diff: [string, string][];
}

export interface Changes {
  base: Git;
  added: { name: string; k: string; m: string; s: string }[];
  removed: { name: string; k: string; m: string; s: string }[];
  changed: Changed[];
}

const read = <T>(path: string): T => JSON.parse(readFileSync(join(MODEL, path), "utf8")) as T;

let site: Site | undefined;
/** The commit and the navigation of the build. */
export const readSite = (): Site => (site ??= read<Site>("site.json"));

/** The page of one module. */
export const readPage = (module: string): Page => read<Page>(join("pages", `${module}.json`));

/** The statements that changed since the base branch, if the build compared them. */
export const readChanges = (): Changes | null =>
  existsSync(join(MODEL, "changes.json")) ? read<Changes>("changes.json") : null;

/** The path of a module inside the site, without the `EthLib` prefix: `Base/Uint64/`. */
export const modulePath = (module: string): string => `${module.split(".").slice(1).join("/")}/`;

/** Whether an item of a page is a theorem rather than a definition. */
export const isTheorem = (item: Definition | Theorem): item is Theorem => item.kind === "theorem";

/** Every declaration of a page: its own, those of its proof modules, and the theorems under them. */
export const allItems = (page: Page): (Definition | Theorem)[] => {
  const items = page.items.concat(page.proofs.flatMap((p) => p.items));
  return items.concat(items.flatMap((i) => (isTheorem(i) ? [] : i.theorems)));
};

/** The last component of a name. */
export const short = (name: string): string => name.slice(name.lastIndexOf(".") + 1);

/** A link from the root of the site, resolved against the base of this build. */
export const url = (path: string): string => `${import.meta.env.BASE_URL}${path}`;
