# Building EthLib

Two commands build everything.
`lake exe cache get` fetches Mathlib's published artifacts, so that Mathlib is not compiled from source.
`lake build --wfail` then compiles EthLib and checks every proof, with warnings treated as errors.

## Module boundaries

EthLib uses the module system of Lean v4.36.0.
A module decides which of its declarations other files can see, and how much of each one they see.
That matters for two reasons.
Clients need the definitions of the specification, and sometimes their bodies, to state and prove things about them.
A proof, on the other hand, is nobody else's business, so when only a proof changes, the files that import it should not have to rebuild.
The language rules are in [Source Files and Modules, sections 5.4 and 5.6.1](https://lean-lang.org/doc/reference/4.36.0/Source-Files-and-Modules/).

A definition file has this shape:

```lean
module

public import EthLib.Cryptography.Hash.Sha256

/-! A module docstring. -/

@[expose] public section

-- Definitions, and the theorems that ARCHITECTURE.md keeps beside them.
```

Each part of that shape has a reason.
A public import keeps the names that clients receive through the library roots.
An exposed definition keeps its body visible, so the reductions that client proofs rely on still work.
The proof of a theorem stays private, even inside an exposed section.
A file that only imports other files needs no section.
The helper definitions of an exposed implementation must be public as well, since the exposed body refers to them.
C exports use a plain `public section`, because clients execute them through the bindings.

A module that hides its representation is the other exception.
It holds a container that many specifications and proofs share, such as a registry.
A module hides such a container only when a measured change of its representation breaks code outside the file of its laws.
An intermediate description whose clients are its own theory, such as the SSZ layout, keeps its bodies exposed.

Such a module uses a plain `public section`, with a private constructor and private fields.
A public abstraction function maps the container to the model that the source uses.
Each primitive operation has one law, a public theorem that states the operation through that function.
Only the operations built from the primitives carry `@[expose]`.
A client then reasons through the laws, so a change of representation breaks only the proofs of the laws.
The file of the laws imports the module with a targeted `import all`, as the next paragraph describes.
Even so, prove each law with tactics that unfold the primitive, such as `unfold` and then `rfl`, not with the term `rfl`.
Lean checks a public theorem whose proof is the term `rfl` against exposed bodies only, so it rejects such a law.

Proofs sometimes need more than the public interface offers.
A proof-only import can use a plain `import` when it contributes nothing to the public API.
When you reason about a dependency, prefer its public equations.
If a proof needs the body of a definition in EthLib, a targeted `import all` can provide it.
Comment the exact definition whose body the proof needs.
A module outside EthLib, such as one of the Lean toolchain or of Batteries, can change its private declarations and bodies in any new version.
So only one module under `EthLib/Base/Proofs/Toolchain/` writes an `import all` of such a module, and it states the equations that the proofs need as public theorems.
Other proofs import that module with a plain `import` and cite its theorems.
A new version then breaks one file per module outside EthLib, apart from the exceptions below.
`scripts/check_layers.py` checks this rule, and `scripts/check_layers_baseline.txt` lists the exceptions under the label `import-all`, each with its reason.
EthLib does not set Lake's option `allowImportAll`, so a package that depends on EthLib cites the laws of a hidden module instead.
Lake v4.36.0 does not enforce that option, so the build allows such an import, and this is a rule of the repository.
Give a public definition an explicit result type when a delayed proof cannot infer it.
Keep compatibility options such as `backward.proofsInPublic` disabled.

The module system hides a body only from files that have a `module` header.
In such a file, `rfl`, `unfold`, `decide` and `decide +kernel` stop at the hidden body, and the proof cites a law instead.
A downstream file without a `module` header sees hidden bodies, so the module system does not hold it to the laws.

The `EthLib` library holds the specification, and `Proofs` holds its properties.
`PythonConversions` holds the shared Python conversion core and the proofs of its laws, with the hex reader that the core shares with the specification.
`Exports` holds the remaining C exports that the Python bindings call, except those in `LeanVMExports`.
`LeanVMExports` holds the leanSPHINCS export, the consensus exports that check leanXMSS and the test exports for PQ.
It reaches Mathlib and VCVio through lean-sphincs.
It precompiles nothing, so Lake builds no shared library of Mathlib or VCVio for it.
The conversion library imports only the Lean toolchain, so both exports and properties can use it without a cycle between native libraries.

The exports library has one root and a library name that matches its module initializer.
Lake then treats it as a plugin, and Lean loads the specification plugin before it.
The export globs assign each domain's export modules to that library, except for the separately owned conversion core.
So each module of `Base/Exports/` is listed by name; a missing entry fails the build with a cycle.
The modules of `Execution/Exports/` and `Engine/Exports/` are listed by name too, since both directories hold modules of `LeanVMExports`.
This load order lets a property module import a C export.

The specification imports `Statement.LeanXmss`, so precompiling `Exports` also builds `Statement:shared`.
The pinned statement package lists guest modules whose [inputs leanVM generates with Rust](https://github.com/leanEthereum/leanVM/blob/ae8153db6b1d4e1baa47e4921bbf64352d99e7f0/formal/check-all.sh#L146-L152).
The `statementShared` build rule in `lakefile.lean` omits modules that need missing guest data from that shared library.
It leaves the sources and other targets of the package unchanged.
Lake registers the rule for the whole workspace.
It delegates every other library to Lake's default rule, so it can replace a downstream project's custom rule for the same `shared` target.

To keep your project's `shared` rule, set `disableStatementShared` to `"1"` on the EthLib dependency.
For example, a project with a local checkout can use this declaration in `lakefile.lean` after `open Lake DSL System`.

```lean
require EthLib from "../EthLib" with NameMap.empty.insert `disableStatementShared "1"
```

In `lakefile.toml`, add `options = { disableStatementShared = "1" }` to the `[[require]]` entry for EthLib.
Run `lake -R build` after changing the option so Lake reads the new configuration.

Precompiling a module's imports can build `Statement:shared` even if the module imports only leanXMSS.
With EthLib's rule disabled, your rule must handle the missing guest data for that target or you must generate the data first.

Conversion laws enter the exports through `public meta import` during elaboration.
The Python extension links only ordinary runtime imports and calls the runtime initializer of `EthLib.Exports`.
It then calls the runtime initializer of `EthLib.Engine.Exports.LeanVM`, which `EthLib.Exports` does not import.
`scripts/leanvm_deps.py` archives the objects of the other packages that those exports reach.
The linker takes only the members of the archive that the extension needs, and hides their symbols.
The linker discards EthLib's unused compile-time and legacy initializers while preserving runtime initializers and the C exports.

Import property theorems from the `Proofs` tree.
The import path follows the file layout even when a theorem uses the namespace of its specification.
For example, these imports provide the `Except` success properties and the theorem that relates the SSZ writer to its JSON reference:

```lean
module

public import EthLib.Base.Proofs.Except
public import EthLib.Serialization.Proofs.Exports.Ssz

#check EthLib.Base.ensure_ok_iff
#check EthLib.Serialization.Ssz.Exports.Proofs.pyOfValue_eq_json
```

The declaration checker loads modules at Lean's `.private` level, so that it can inspect proof bodies and private helpers.
Its fixtures include module files, and a classic root that loads their private information.

After you change these boundaries, run the following checks.

```bash
bash scripts/test_module_system.sh
bash scripts/test_export_proofs.sh
bash scripts/test_shared_rule.sh
```

The module regression checks ordinary imports.
It also checks that changing a private proof leaves the public artifact unchanged, so that a downstream build is skipped.
Public metadata still changes when source positions move, so a proof edit does not always avoid downstream builds.

The export proof regression checks fresh builds, shared exports and precompiled downstream consumers.
It links and runs a native fixture with the production settings.
A separate assertion requires the real Python link inputs to include every export module and exclude every property module.
An ordinary import of a property must fail that assertion, even when compile-time proof objects are present in the cache.

The last check builds a downstream library with `disableStatementShared` set to `"1"`.
The project's own `shared` rule writes a file, so the check detects when Lake builds the library without running that rule.

## Test the 160-bit leanXMSS verifier

The [leanXMSS](https://github.com/ethereum/lean-xmss/blob/627950c605b243fa4abbf5942ec8037e30951586/formal/Scheme/Spec.lean#L188-L207) and leanSPHINCS packages both name their verifier module `Scheme.Spec`.
The [test package](tests/xmss/lakefile.toml) imports leanVM's [`Spec.Schemes.LeanXmss`](https://github.com/leanEthereum/leanVM/blob/9e2be15fa108cebd2b374f20e7e5955af6cacdbf/formal/Spec/Schemes/LeanXmss.lean) alongside leanSPHINCS.
It also checks that the leanXMSS verifier alone imports no Mathlib or VCVio module.

Run these commands after the root build.
The Python command uses a separate environment for protocol 12.

```bash
cd tests/xmss
MATHLIB_NO_CACHE_ON_UPDATE=1 lake build --wfail
uv run --no-project --python 3.12 --with py-lean-pq==0.25.0 python -I check.py
```

Lean computes the [EIP-8483 registration message](https://github.com/ethereum/EIPs/blob/35150b7f2bd6bc6bb7291e2e370d09ddb7d24dc2/EIPS/eip-8483.md#add-pq-registration-request) for the [sys-asm proof of possession](tests/execution/pq_registration/README.md).
Both verifiers must accept the proof.
Each must reject a swap of the public key halves, a reversal of the four leaf bytes and a change to the last byte of the message.

## CI cache and timing

A full build of EthLib is slow, so CI caches it.
CI restores EthLib's `.lake/build` only from successful pushes to `master`, while Mathlib uses its own published cache.
The EthLib cache key includes the operating system, the architecture, the toolchain and the dependency manifest.
A run restores the newest entry for its toolchain and manifest.
With no such entry, it restores the newest entry for its toolchain, and Lake rebuilds each module whose sources or imports changed.
It never restores an entry of another toolchain, since each module's trace holds the Lean version and Lake could use none of it.
Pull requests read the cache but never publish one.

The library and the library `Exports` import no module of Mathlib, VCVio or their dependencies.
So the jobs that build only those two first run `lake env true`, which loads the workspace: the `spec-exports` job and the workflow `vectors-slow`.
Then they fetch the part of the Mathlib cache that lean-sphincs reaches, and build `LeanVMExports`.
`scripts/mathlib_cache.py modules EthLib/Cryptography/Xmss/Verify.lean EthLib/Execution/Exports/LeanSphincs.lean` lists that part.
The archive of `scripts/leanvm_deps.py` has a cache of its own, whose key holds the toolchain, the manifest, the two verifiers and the scripts.
On a miss, the `spec-exports` job builds the archive and saves it.

Before Lake can build anything, it clones the packages of the manifest and compiles their Lake configurations into `.lake/config`.
Both depend only on the toolchain and the manifest, so CI caches the package sources and `.lake/config`.
Its key holds the operating system, the architecture, the toolchain and the dependency manifest.
Before it saves, the job removes the `.lake` directory inside each package, which holds that package's builds.
The Mathlib and dependency caches hold those.
The `spec-exports` job saves it on the first successful push to `master` after the manifest changes.
Each job of `ci`, `replay` and `vectors-slow` that runs Lake restores it.
When it hits, Lake clones nothing.
It compiles again only a configuration whose file changed since the save, such as EthLib's own `lakefile.lean`.

A new push to a pull request cancels the run still in progress on that pull request.
On `master`, the run in progress finishes, and the latest push waits until it ends.
GitHub keeps one waiting run for each group, so a newer push replaces the older waiting run.

The Mathlib cache does not hold the builds of VCVio, PolyFun and cslib, which the proofs import.
So CI caches their `.lake/build` directories separately, under a key of the operating system, the architecture, the toolchain and the dependency manifest.
Each successful push to `master` saves this cache under a new key, and a run restores it in the same way.
The proof shards, the `build` job and the `replay` workflow restore it.
So a module of these packages that EthLib starts to import is cached after the next push to `master`.
Lake compares content hashes, so it rebuilds a restored module whose inputs differ.

The jobs that build proofs fetch only the part of the Mathlib cache that EthLib reaches.
`scripts/mathlib_cache.py modules` lists each module of Mathlib, or of a package that Mathlib requires, that a Lean file of the repository imports.
It follows the imports of the other packages, such as VCVio, whose builds the Mathlib cache does not hold.
Given Lean files, it starts from the imports of those files alone.
`lake exe cache get` then fetches the listed modules and the modules that they import.
After the build, `scripts/mathlib_cache.py check-log` reads the Lake logs.
It fails the job if Lake built a module of Mathlib from source.
The cache holds every module of Mathlib, so the list then missed that module.
A module of a package that Mathlib requires, such as Batteries, only warns.
The cache holds such a module only if Mathlib imports it.

The manual workflow's `clean_build` input skips these restores, and that of the package sources.
The run then clones the packages, and builds EthLib and these packages from scratch.

The cache saves the most time when a change rebuilds only the proofs that it affects.
`EthLib` does not set `precompileModules`, so a proof that imports the specification waits only for the `.olean` files of its imports.
So a downstream package that imports one module builds the import closure of that module, and no native code of the specification, unless it precompiles its imports.
A specification module that fails to elaborate also stops only the proofs that import it.
The `Exports` library sets `precompileModules`, so Lake builds the objects of the exports and of the specification that `setup.py` links.
By default, Lake adds the shared libraries of a precompiled library to the trace of each module that imports it.
The `Proofs` and `Exports` libraries set `platformIndependent`, which keeps platform-dependent inputs such as these shared libraries out of the traces of their modules.
A proof or an export then does not rebuild for a change to a specification module that it does not import.
The shared libraries of the exports are still relinked, because they link against the specification's shared library.
This is safe because no export runs compiled code of the specification while it is elaborated.
`scripts/check_lean_commands.py` fails on a `#` command, such as `#eval`, in any module under `EthLib`.
Review must still reject a `run_cmd`, an `initialize` or a `meta import` of a specification module in an export.
The one exception is a specification module whose own imports are all in the Lean toolchain, which `scripts/check_layers.py` accepts.

Before saving, CI deletes `*.setup.json`, `*.irsetup.json` and `bin/` from the build directory.
Setup files contain absolute runner paths, and Lake regenerates them.
Checker binaries in `bin/` are not default targets, so dropping them removes over 1 GiB from the cache.
The spec and full caches use version `v3`, so they do not restore entries saved under an earlier version.

Native objects are platform-specific.
The build therefore does not claim the platform independence that CompPoly's library-only release archive relies on.

CI builds `EthLib`, `Exports` and `LeanVMExports` once in the `spec-exports` job and uploads their artifacts, with the archive of leanVM's packages.
The six Python `suites` jobs and `parity-sample` download those artifacts and set `ETHLIB_SKIP_LAKE=1`.
`setup.py` then compiles the C wrappers in parallel without running Lake again.
The `suites` jobs also set `ETHLIB_TEST_EXPORTS=1`, so the extension holds the module that only the tests use.
That module, `ethlib.cryptography._test_exports`, runs the PQ vectors with the stand-in for STARK proofs of their source.
The release workflow never sets the variable, and the test of each release wheel checks that the module is absent.

The Python 3.12 job runs `bash scripts/test_wheel_modes.sh` to build a test wheel, a release wheel and another test wheel in the same checkout.
The two modes write their objects and package files under `build/tests` and `build/release` so that neither can reuse the other's extension or stubs.
A fresh Python process loads each wheel and checks that only the test wheels expose the test module and its type stub.

In parallel, the `proofs` shards that `scripts/proof_shards.py` defines build their proof targets.
Each proof module has one owning shard, which uploads its build files to the `build` job.
A module that several shards import is built in each of them, but only its owner uploads it.
The `build` job merges those shards, finishes `EthLib.Engine.Proofs` and the umbrella modules, and saves `ethlib-build-v3` on `master`.
Its full `lake build --wfail` builds any module that no shard uploaded, and replays the warnings of the others, so no module escapes the check.
It then builds every checker and fixture library once.
The kernel vectors, the declaration check, the theorem baseline and the downstream package run as steps of their own.
The other verification checks run in parallel with `scripts/run_build_checks.py`.
That script sets `ETHLIB_PREBUILT=1`, so the fixture scripts use the built targets instead of building them again; run it locally only after the same build.
The job runs even when a shard fails, so every check still reports, and the job then fails too.

The job summary reports the wall time and the CPU work of each build and test stage.
The exports are measured before the bindings are installed, to keep their timing separate from the uv package build.
The `ethlib-build-timing` artifact holds the logs, the timing records, the module tables and the report of the `build` job.
The `ethlib-suites-timing` artifact holds the logs and the report of the `suites` job.
The `ethlib-spec-timing` artifact holds the logs and the timing records of the `spec-exports` job.
Each proof shard uploads `ethlib-shard-timing-<shard>`, with its build log, its timing record and its report.
The report gives the number of modules that the shard rebuilt, and the 20 slowest.
The log lists them all, so the work of every shard can be measured.

Per-module comparisons use the last samples stored with the restored build.
They compare the same rebuilt modules, and keep the precision Lake reports.
Native compilation counts in the command timings, but not in the elaboration table.
A small difference can come from parallel load or from noise on the runner.

The build pipeline regressions build an isolated Lean project with the default libraries of `lakefile.lean` and their settings.
They change one export, and check that its timing reaches the report.
They change a specification module that the proof of the project does not import, and check that the proof does not rebuild.
Then they change the module that the proof imports, and check that the proof rebuilds.
They also inspect a saved tar archive, restore it, and check that Lake needs no rebuild of any default target.
Run them after installing the test dependencies:

```bash
uv run --no-sync python -m unittest discover -s scripts -p 'build_pipeline_regressions.py'
```

To time a local command:

```bash
export BUILD_TIMING_LOG_DIR=/tmp/ethlib-timing
bash scripts/build_timing_report.sh run library_build "$BUILD_TIMING_LOG_DIR/results.jsonl" -- lake build --wfail EthLib
bash scripts/build_timing_report.sh render "$BUILD_TIMING_LOG_DIR/results.jsonl"
```

The setup follows [ArkLib's migration](https://github.com/Verified-zkEVM/ArkLib/blob/bc367f8d53f603a48c5502e1ad7d39b7b3be725c/docs/wiki/module-system.md) and [VCVio's boundary policy](https://github.com/Verified-zkEVM/VCVio/blob/aae1c9cbd6c00311091d691b74f2d0032d76d9bd/docs/agents/module-system.md).
[CompPoly's cache guide](https://github.com/Verified-zkEVM/CompPoly/blob/9be21b026e43ff9b032113dc9b766d2b17fd6c3c/docs/wiki/build-cache.md) distinguishes dependency caches from release archives.
The sources and license of the ported timing scripts are recorded in [BUILD_TIMING_SOURCES.md](scripts/BUILD_TIMING_SOURCES.md).

## Memory

CI builds EthLib on a GitHub runner with 16 GB of memory, and Lake elaborates several files at once.
A file that needs too much memory can therefore stop the whole build.
So on a pull request, CI elaborates each Lean file that the pull request adds or changes once more, after the proofs.
The job summary gives the time and the peak memory of each of these files.
A file that needs more than 4 GiB gets a warning, and a file that needs more than 6 GiB fails the job.

A clean build runs as many Lean processes at once as `LEAN_NUM_THREADS` allows, so their memory adds up.
On master `b001695`, a clean `lake build --wfail` peaked at 8.1 GiB of Lean processes with 4 at once, and at 9.2 GiB with 8.
No file needed more than 3.8 GiB, and the largest is the order certificate of secp256k1.
Known answers stay out of the default build, since one of them can need several GiB, as [CONTRIBUTING.md](CONTRIBUTING.md#known-answers) asks.
To build with fewer processes, set the thread count with the CPU affinity, as in `LEAN_NUM_THREADS=4 taskset -c 0-3 lake build --wfail`, because Lake ignores `taskset` when it sizes its pool.

To measure files on your machine, build their imports first, then run:

```bash
uv run --no-project --python 3.12 python scripts/check_memory.py <file>...
```

## API documentation

[doc-gen4](https://github.com/leanprover/doc-gen4) renders the doc comments of the specification as HTML, one page per module.
It runs in `docbuild/`, a separate Lake package that requires EthLib, so EthLib itself does not depend on doc-gen4.

```bash
lake build EthLib
cd docbuild
lake build EthLib:docs
python3 -m http.server -d .lake/build/doc
```

The pages are in `docbuild/.lake/build/doc`.
Open them through a local server, because a browser blocks some of their scripts when it opens them as files.

`docbuild` keeps its packages in the repository root's `.lake/packages`, through `packagesDir`.
So doc-gen4 and its own dependencies are fetched there, beside those of EthLib.
The manifest of `docbuild` is not committed: Lake writes it when it is missing.
EthLib's dependencies then keep the pins of the root manifest, and doc-gen4's dependencies take the pins of doc-gen4's manifest.
`Cli` is a dependency of both, and the two manifests pin it to the same commit.
The doc-gen4 tag in `docbuild/lakefile.toml` names the toolchain version.
No check raises it, so a pull request that upgrades the toolchain raises it to the same tag.

Only the library `EthLib` has pages, not `Proofs`, `Exports` or `PythonConversions`.
Most of the output documents `Init`, `Lean`, `Lake` and `Std`, which doc-gen4 always includes.

## The site of statements

The site shows each definition of the specification with the theorems that state its properties.
A reader can check what is proven without reading a proof.
The kernel checks the proofs, so a theorem shows its statement only, and a definition shows its code without the proofs that its recursion terminates.
Each theorem shows its doc comment, its statement and any axiom beyond the three of Lean's logic.
It links to its proof on GitHub, at the commit of the build.
A name in the code links to the page that defines it, on this site or in the documentation of Mathlib, and hovering it shows its signature.

```bash
site/build.sh
cd site && npx astro preview
```

The script needs Node, at the version in `site/.node-version`, and a built library.
With `SITE_SKIP_LAKE=1` it skips `lake build`, and with `SITE_NO_CAP=1` it runs without the memory cap, as CI does.

### How the site is built

The build reads only what `lake build` writes, so it elaborates no file again.
It has three steps:

1. `site/extract/Extract.lean` imports every module of `EthLib` and of the proof libraries that `lakefile.lean` lists.
   It imports them at the `server` level, which loads the doc comments without the proof bodies.
   The `.olean` files give the kind, the doc comment, the signature and the axioms of each declaration.
   The `.ilean` files give the range of each declaration and the position of each name that it refers to.
2. `site/model.py` turns these into one JSON page per module, in `site/.build/model`.
   It fails when no root imports a tracked module, so a new proof library cannot drop pages silently.
3. Astro renders the pages into `site/dist`, Shiki colors the Lean code, and Pagefind indexes every page for search.
   `npm run check` checks the TypeScript of the front end first, under its strictest settings.

`site/test_model.py` and `site/test_publish.py` test the model and the publication, and CI runs them next to the unit tests of the scripts.

### Where a theorem appears

Each page shows one specification module, with its definitions in the order of its file.
It also shows each proof module that mirrors it, whose name is the same without `Proofs`, such as `Base/Proofs/Address` for `Base/Address`.
A proof module that mirrors no specification module has a page of its own.

A theorem of a page shows under the definition of that page that it is about, which `site/model.py` chooses in this order:

- the definition that `coverage/characterizes.txt` names for it;
- the definition that the theorem is named after, such as `toAddressMasked` for `toAddressMasked_toU256`;
- a definition that its statement mentions, a function before a type or a constant, one of its conclusion first, then the one that the fewest theorems of the page mention.

The choice is only among the definitions that the page's own module declares.
So a theorem never leaves the page of its file, and never shows on the page of a definition that it only uses.
A theorem about no such definition shows after the definitions, in the section of its file.
`site/model.py` fails when a declaration would show on no page or on two.

### Branches and previews

CI builds the site after the proofs, on `master`, on `pq` and on every pull request, and keeps it as the `site` artifact of the run for 7 days.
The workflow `site.yml` then publishes it with GitHub Pages:

- `master` is the root of the site, and `pq` is `branch/pq/`, whose changes page lists the statements that differ from `master`;
- a passing pull request from a branch of this repository goes to `pr/<number>/`, and a comment gives its link;
- a pull request from a fork goes there only when a maintainer adds the label `site-preview`, once per label;
- the preview of a closed pull request goes.

The site of a fork runs on the domain of the repository, so a maintainer reads the change before adding the label.
The version switcher at the top of every page lists the branches and the previews, from `versions.json` at the root.

A preview keeps only the pages that differ from its base branch, and its changes page lists the statements that it adds, changes or removes.
The root `404.html` sends a reader of any other page of a preview to the same page of the base, with a banner that says so.
GitHub Pages serves at most 1 GB, so above 950 MB the oldest previews go first.

GitHub Pages keeps no files between deployments.
So each run of `site.yml` starts from the files of the previous deployment, which it keeps for 90 days as the artifact `site-pages`.
It takes that artifact only from its own runs on the default branch, since a pull request can upload an artifact of any name.
Each run then brings `master` and `pq` to their last passing build, adds its preview if it has one, and removes the previews of closed pull requests.
So a run that GitHub drops from its queue delays the branches only until the next run.
A run that has no build of `master` to show deploys nothing, so the live site never loses its root.

The label and the closing of a pull request start `site.yml` again on the default branch, since by default the environment `github-pages` accepts deployments only from there.
A build comes from code that a pull request controls, so `site/publish.py` checks the paths, the commit and the date that it gives before it uses them.
To add a branch, add it to `BRANCHES` in `site/publish.py`, to the two lists of branches in `site.yml`, and to the push branches of `ci.yml`.

The repository needs one setting: in Settings, Pages, the source is "GitHub Actions".
After a change of settings, running `site.yml` by hand deploys the site again.
