import Lake
open Lake DSL System

/-!
Lake build for `EthLib`.

The package is pure Lean, with no external C dependencies.

Lake produces:

* per-Lean-module `.c.o.export` object files in `.lake/build/ir/`,
* per-module `.olean` files in `.lake/build/lib/lean/`.

`setup.py` builds the Python C extension under `bindings/python/`, not Lake.

It selects `.c.o.export` files through the ordinary imports of `EthLib.Exports`.

It links these objects into one Python extension beside the shared Lean runtime.
-/

package «EthLib» where
  -- The release version, the same as in `pyproject.toml` (`scripts/release_manifest.py`).
  version := v!"0.3.0"
  moreLeancArgs := #["-fPIC", "-ffunction-sections", "-fdata-sections"]
  -- Turn on two linters for every library of this package.
  --
  -- `lake build --wfail` fails when one of them warns.
  leanOptions := #[
    -- Warn on each tactic that never runs.
    --
    -- Such a tactic is dead code, and it hides which step closes a goal.
    ⟨`linter.extra.unreachableTactic, true⟩,
    -- Warn on each `t <;> s` where `t` always leaves one goal, so `s` can be the next step.
    --
    -- Such a combinator makes a reader look for cases that do not exist.
    ⟨`linter.extra.unnecessarySeqFocus, true⟩]

require "leanprover-community" / "mathlib" @ git "v4.36.0"

-- Probability and oracle computations, for the security proofs.
--
-- `SOUNDNESS.md` (D2) lists the proofs that import it, directly or through another file.
--
-- `scripts/soundness_facts.py` generates that list.
--
-- The library code never imports it.
--
-- A commit of VCVio's main branch, built against the same Mathlib.
require VCVio from git "https://github.com/Verified-zkEVM/VCVio.git" @
  "de1c84d6a948a3f7f6b379d94dd4358904188b34"

@[default_target]
lean_lib «EthLib» where
  -- Lean v4.36.0, Source Files and Modules, section 5.4.
  --
  -- Ordinary importers load public definitions without private proof bodies.
  requiresModuleSystem := true
  -- Off, so that a proof waits only for the `.olean` files of its imports.
  --
  -- The exports precompile their imports, which builds the objects that `setup.py` links.
  precompileModules := false

/-- Proofs about the specification.

The executable specification never depends on this library. -/
@[default_target]
lean_lib «Proofs» where
  requiresModuleSystem := true
  -- Each domain's proof tree is a root, so its modules belong here and not to `EthLib`.
  roots := #[`EthLib.Proofs, `EthLib.Serialization.Proofs, `EthLib.Cryptography.Proofs, `EthLib.Networking.Proofs,
    `EthLib.Execution.Proofs, `EthLib.Consensus.Proofs, `EthLib.Base.Proofs, `EthLib.Engine.Proofs]
  -- This library builds no native objects, since default targets need no native proof objects.
  --
  -- The Python extension links only the runtime imports of `EthLib.Exports`.
  precompileModules := false
  -- This keeps the specification's shared library out of each proof's trace.
  --
  -- A proof then rebuilds only when a module it imports changes.
  platformIndependent := true
  -- Mathlib's concrete-instances linter flags an instance assumption without variables.
  --
  -- It asks for a global instance in its place, or for its removal when one exists.
  --
  -- The random-oracle bounds hold for every sampler of digests, and a removal keeps one.
  --
  -- So either fix narrows a statement.
  leanOptions := #[⟨`weak.linter.concreteInstances, false⟩]

/-- The C exports the Python extension calls, and nothing else.

It is a separate library, so that the specification never imports an `@[export]` symbol.

The extension initializes only runtime imports.

The linker discards EthLib's unused compile-time and legacy initializers. -/
@[default_target]
lean_lib «Exports» where
  requiresModuleSystem := true
  -- One root and its initializer name make this library a plugin.
  --
  -- The specification's plugin then loads first.
  roots := #[`EthLib.Exports]
  libName := "EthLib_EthLib_Exports"
  -- The globs assign each domain's export tree to this library.
  --
  -- The conversion core and its laws belong to `PythonConversions` below.
  globs := #[.one `EthLib.Exports, .one `EthLib.Base.Exports,
    .one `EthLib.Base.Exports.Bindings, .one `EthLib.Base.Exports.ChainConfig,
    .one `EthLib.Base.Exports.Echo, .one `EthLib.Base.Exports.Fin,
    .one `EthLib.Base.Exports.PyDerive, .one `EthLib.Base.Exports.PyValue,
    .one `EthLib.Base.Exports.PyValueJson,
    .andSubmodules `EthLib.Cryptography.Exports, .andSubmodules `EthLib.Networking.Exports,
    .andSubmodules `EthLib.Execution.Exports, .andSubmodules `EthLib.Consensus.Exports,
    .andSubmodules `EthLib.Serialization.Exports, .andSubmodules `EthLib.Engine.Exports]
  -- This builds the objects that `setup.py` links.
  precompileModules := true
  -- This keeps the specification's shared library out of each export's trace.
  --
  -- An export then re-elaborates only when a module that it imports changes.
  --
  -- No export runs compiled code of the specification while it is elaborated.
  --
  -- So that library cannot change what an export elaborates to.
  platformIndependent := true
  defaultFacets := #[LeanLib.leanArtsFacet, LeanLib.staticExportFacet]

/-- Python conversion types and the proofs of their laws.

These modules belong to neither `Exports` nor `Proofs`.

Lake assigns a module to the last library whose globs match it, so this block stays after `Proofs`.

A downstream project can then precompile the exports without a native library cycle. -/
lean_lib «PythonConversions» where
  requiresModuleSystem := true
  -- The core and the hex reader import only the Lean toolchain.
  --
  -- The proofs of the hex reader import only the reader, and the law module only the core.
  roots := #[`EthLib.Base.HexDigits, `EthLib.Base.Proofs.HexDigits, `EthLib.Base.Exports.Result,
    `EthLib.Base.Exports.PyValueCore, `EthLib.Base.Proofs.Exports.PyValue]
  libName := "EthLib_PythonConversions"
  -- The bindings link the core's runtime objects, but not the meta-imported law module.
  precompileModules := true

/-- Checks the compiled declarations of every library.

It checks their axioms, and any construct the kernel cannot unfold or the compiler runs differently.

Run it after `lake build` with `lake exe check-decls`. -/
lean_exe «check-decls» where
  srcDir := "scripts"
  root := `CheckDecls
  supportInterpreter := true
  -- The checker loads private proof bodies to inspect their dependencies.
  allowNonModules := true

/-- Runs pinned test vectors and checks the embedded setup, through the compiled specification.

No default target builds it.

`lake exe known-answers` builds and runs it. -/
lean_exe «known-answers» where
  srcDir := "scripts"
  root := `KnownAnswers

/-- The gas rules that the fixture observer can distinguish. -/
lean_lib «EvmGasCoverage» where
  srcDir := "scripts"

/-- Answers requests from the Python gas coverage report.

No default target builds it. -/
lean_exe «gas-coverage» where
  srcDir := "scripts"
  root := `GasCoverage

/-- A library of known answers that the kernel checks.

Each file stays within the budget that `CONTRIBUTING.md` sets.

No default target imports it.

`lake build KernelVectors` builds it, and `scripts/check_memory.py` measures each of its files. -/
lean_lib «KernelVectors» where
  requiresModuleSystem := true
  srcDir := "tests/kernel"
  globs := #[.submodules `KernelVectors]

/-- Writes the binding contract and C constructor tags from the compiled exports.

With `--check`, it rejects stale files and checks C result readers against export types. -/
lean_exe «gen-bindings» where
  srcDir := "scripts"
  root := `GenBindings
  -- The generator loads this module at run time, so its imports must be up to date.
  needs := #[`+EthLib.Exports:olean]
  supportInterpreter := true

/-- Tests of constructor tags and of the types that C reads from results.

Not a default target: CI builds it after `lake exe gen-bindings --check`. -/
lean_lib «GenBindingsTest» where
  srcDir := "scripts"
  roots := #[`GenBindings, `GenBindingsTest]
  -- The same needs as the generator, so both targets share one build of its module.
  needs := #[`+EthLib.Exports:olean]

/-- Declarations the check must catch, and one module it must pass.

Not a default target: `scripts/test_check_decls.sh` builds and checks it. -/
lean_lib «CheckDeclsTest» where
  srcDir := "scripts"
  roots := #[`CheckDeclsTest, `CheckDeclsForeign]
  -- The classic root checks findings behind ordinary module boundaries.
  allowNonModules := true

/-- Lists the defaulting accessors of the specification, such as `xs[i]!`, `set!` and `xs.getD i d`.

It compares them with an exact list that may only shrink, and with the list of the sources.

Run it after `lake build` with `lake exe check-accessors`. -/
lean_exe «check-accessors» where
  srcDir := "scripts"
  root := `CheckAccessors
  supportInterpreter := true
  -- The checker loads private definition bodies to find the accessors they call.
  allowNonModules := true

/-- Sites the accessor check must count, and sites it must skip.

Not a default target: `scripts/test_check_accessors.sh` builds and checks it. -/
lean_lib «CheckAccessorsTest» where
  srcDir := "scripts"
  roots := #[`CheckAccessorsTest]

/-- Writes the value of each fork-indexed rule at each fork, from the compiled code.

Run it after `lake build EthLib` with `lake exe rule-history`.

With `--check`, it fails when `tests/execution/history/rules.tsv` differs from the code. -/
lean_exe «rule-history» where
  srcDir := "scripts"
  root := `RuleHistory
  supportInterpreter := true

/-- Finds the declarations, namespaces and modules that names in backticks of the documents denote.

`scripts/check_doc_names.py` runs it after `lake build`. -/
lean_exe «doc-names» where
  srcDir := "scripts"
  root := `DocNames
  supportInterpreter := true

/-- Lists the anonymous constructors that build an EthLib structure in a Lean file.

`scripts/check_named_fields.py` runs it after `lake build`. -/
lean_exe «named-fields» where
  srcDir := "scripts"
  root := `NamedFields
  supportInterpreter := true

/-- Declarations that the document check must resolve, in two files.

Not a default target: `scripts/test_doc_names.sh` builds and checks it. -/
lean_lib «DocNamesTest» where
  srcDir := "scripts"
  roots := #[`DocNamesTest]

/-- Rules that the rule history must list, and declarations that it must skip.

Not a default target: `scripts/test_rule_history.sh` builds and checks it. -/
lean_lib «RuleHistoryTest» where
  srcDir := "scripts"
  roots := #[`RuleHistoryTest]

/-- Source attribute inspection used by the theorem placement check.

It also defines a specification module, for that check and for the coverage report. -/
lean_lib «CheckTheoremSupport» where
  srcDir := "scripts"
  roots := #[`CheckTheoremAttributes]
  allowNonModules := true

/-- Checks that specification theorems support definitions, instances or simplification.

It compares the remaining theorems with an exact baseline that may only shrink.

Run it after `lake build` with `lake exe check-theorems`. -/
lean_exe «check-theorems» where
  srcDir := "scripts"
  root := `CheckTheorems
  supportInterpreter := true
  -- The dependency search loads private definition and proof bodies.
  allowNonModules := true

/-- Theorems the placement check must keep, report or skip.

Not a default target: `scripts/test_check_theorems.sh` builds and checks it. -/
lean_lib «CheckTheoremsTest» where
  srcDir := "scripts"
  roots := #[`CheckTheoremsTest]

/-- Persistent theorem attributes on which the placement check must stop.

Not a default target: `scripts/test_check_theorems.sh` builds and checks it. -/
lean_lib «CheckTheoremsAttributesTest» where
  srcDir := "scripts"
  roots := #[`CheckTheoremsAttributesTest]
  allowNonModules := true

/-- Grades each consensus rule at each beacon fork: executable, touched or characterized.

Run it after `lake build` with `lake exe proof-coverage`.

With `--check`, it fails when the grades differ from `scripts/proof_coverage_baseline.txt`. -/
lean_exe «proof-coverage» where
  srcDir := "scripts"
  root := `ProofCoverage
  supportInterpreter := true
  -- The report shares the definition of a specification module with the theorem check.
  allowNonModules := true

/-- Rules and theorems whose grades the coverage report must compute.

Not a default target: `scripts/test_proof_coverage.sh` builds and checks it. -/
lean_lib «ProofCoverageTest» where
  srcDir := "scripts"
  roots := #[`ProofCoverageTest]
