module

public import EthLib.Cryptography.Proofs.Xmss.Security.Fresh.Graph

/-!
# Fresh leanXMSS proof: the games

The adversary with verification folded in, and the games `G0`, `G1`, `G1o`, `G2` and `G3`.

`G1o`, `G2` and `G3` share one handler; every table read is a query, and the games answer them.
-/

@[expose] public section

open OracleComp OracleSpec ENNReal
open EthLib.Cryptography.HashSig (sequenceFin)

namespace XmssSecurity.Fresh

/-! ## The adversary and the win -/

/-- A hash query of the adversary.

It copies the predicate of the existing proof, whose module imports that proof. -/
def IsAdvHash : (OracleWorld + SigningSpec).Domain → Prop
  | .inl (.inr _) => True
  | _ => False

/-- Whether a query is a hash query of the adversary, decided classically. -/
noncomputable instance : DecidablePred IsAdvHash := Classical.decPred _

/-- `A'`: the adversary, then the verification of its forgery, as one oracle program. -/
noncomputable def advPrime (A : Adversary) (pk : PublicKey) :
    OracleComp (OracleWorld + SigningSpec) (Forgery × Bool) := do
  let forgery ← A.main pk
  let verified ← liftComp
    (Concrete.scheme.verify pk forgery.leafIndex forgery.message forgery.signature)
    (OracleWorld + SigningSpec)
  pure (forgery, verified)

/-- The game's output: a valid transcript, a forgery it does not contain, and verification. -/
def winOf (out : Forgery × Bool) (log : QueryLog SigningSpec) : Bool :=
  decide (SigningTranscript.Valid log ∧ ¬SigningTranscript.Contains log out.1) && out.2

/-! ## Slices of slot `bd(a)` -/

/-- A slice of slot `bd(a)`: the cached answers at its cells `(m, rho)`. -/
abbrev Slice := Message × Randomness → Option HashOutput

/-- The slice of slot `bd(a)` in a cache. -/
def sliceOf (P : PublicParameter) (a : LeafIndex) (c : QueryCache HashSpec) : Slice :=
  fun u => c (encodingInput P a u)

/-! ## `G0`: one handler for the random oracle, the log and the snapshots -/

/-- The state of `G0`: the shared cache, the signing log, and the snapshots of `bd(a)`. -/
structure G0State where
  cache : QueryCache HashSpec
  log : QueryLog SigningSpec
  snap : LeafIndex → Option Slice

/-- The handler of `G0`: the random oracle, and the logged signer under it.

With the repeat check, a second request at a leaf is logged with `none` and not signed. -/
noncomputable def impl0 (sk : SecretKey) (repeatCheck : Bool) :
    QueryImpl (OracleWorld + SigningSpec) (StateT G0State ProbComp) where
  toFun
  | .inl t => StateT.mk fun s => do
      let (u, c) ← (XmssSecurity.romImpl t).run s.cache
      pure (u, { s with cache := c })
  | .inr req => StateT.mk fun s =>
      if repeatCheck && (s.snap req.leafIndex).isSome then
        pure (none, { s with log := s.log ++ [⟨req, none⟩] })
      else do
        -- The snapshot is the pre-state `sigma_a^-` of the leaf's first request.
        let snap := if (s.snap req.leafIndex).isSome then s.snap
          else Function.update s.snap req.leafIndex
            (some (sliceOf sk.parameter req.leafIndex s.cache))
        let (σ, c) ← (simulateQ XmssSecurity.romImpl
          (Concrete.precomputedCappedSign sk req.leafIndex req.message)).run s.cache
        pure (σ, { cache := c, log := s.log ++ [⟨req, σ⟩], snap := snap })

/-- The empty `G0` state over a cache. -/
def G0State.init (c : QueryCache HashSpec) : G0State := ⟨c, [], fun _ => none⟩

/-- `G0` (no repeat check) and `G0'` (repeat check): keygen, then `A'` under one handler. -/
noncomputable def G0 (repeatCheck : Bool) (A : Adversary) : ProbComp Bool := do
  let ((pk, sk), cache) ← (simulateQ XmssSecurity.romImpl Concrete.precomputedKeygen).run ∅
  let (out, s) ← (simulateQ (impl0 sk repeatCheck) (advPrime A pk)).run (G0State.init cache)
  pure (winOf out s.log)

/-- `G1`: keygen is one uniform table, and the run starts from keygen's cache. -/
noncomputable def G1 (A : Adversary) : ProbComp Bool := do
  let g ← $ᵗ Table
  let (out, s) ← (simulateQ (impl0 g.secretKey true) (advPrime A (publicKeyOfRest g.rest))).run
    (G0State.init (keygenCache g))
  pure (winOf out s.log)

/-! ## The run state of the oracle form -/

/-- The state of `G1o`, `G2` and `G3`.

- `cache` is `c_A`: the answers written by fresh draws, never keygen's.
- `sel a` is the selected cell `u*_a` and its digest `D_S(a)`.
- `signedAt a` and `topRevealed b` are the revealed codewords.
- `recorded h` is `Y_h`, the payloads probed at hidden cell `h`, kept by `G3` only. -/
structure RunState where
  cache : QueryCache HashSpec
  log : QueryLog SigningSpec
  snap : LeafIndex → Option Slice
  sel : LeafIndex → Option ((Message × Randomness) × Digest)
  signedAt : LeafIndex → Option Encoding
  topRevealed : TopIndex → Option Encoding
  bad : Bool
  probes : Nat
  recorded : HidDom → Finset Digest

/-- The initial run state. -/
def RunState.init : RunState :=
  ⟨∅, [], fun _ => none, fun _ => none, fun _ => none, fun _ => none, false, 0, fun _ => ∅⟩

/-- `r(c)`: the revealed digit of a chain, 3 if unrevealed. -/
def RunState.reveal (s : RunState) : ChainId → Nat
  | .inl (e, i) => match s.signedAt e with
    | some x => (x i).val
    | none => chainLength - 1
  | .inr (b, i) => match s.topRevealed b with
    | some x => (x i).val
    | none => chainLength - 1

/-- Chain step `(c, mu)` is hidden: `mu < r(c)`. -/
def RunState.hidden (s : RunState) (h : HidDom) : Bool :=
  decide (h.2.val < s.reveal h.1)

/-! ## The oracle-form handler

Every table read is a query.

A hidden cell `h` is read as the annotated query `(h, Y_h)`, and a remaining cell as a plain query.

The games differ only in how they answer these queries, and in two switches:

- `test`: case 2 reads the hidden value (`G1o`, `G2`), or records the payload (`G3`);
- `mask`: a hidden-slot query is answered fresh (`G2`, `G3`), or by keygen (`G1o`). -/

/-- Annotated reads of the hidden cells: every hidden value is a digest. -/
abbrev HidSpec := AnnSpec (fun _ : HidDom => Digest)

/-- Reads of the remaining cells. -/
abbrev RestSpec : OracleSpec RestCell := OracleSpec.ofFn RestRange

/-- The oracle of the oracle-form handler: coins, hidden reads and remaining reads. -/
abbrev QSpec := unifSpec + (HidSpec + RestSpec)

/-- A table read as a free query: the graph's computations are written once as programs on it. -/
def tabQuery (d : TabDom) : OracleComp TabSpec (TabRange d) := liftM (TabSpec.query d)

/-- The cell reader at a state: a hidden read carries the payloads `Y_h` recorded so far. -/
def qread (s : RunState) : QueryImpl TabSpec (OracleComp QSpec) where
  toFun
  | .inl h => liftM (QSpec.query (.inr (.inl ⟨h, s.recorded h⟩)))
  | .inr r => liftM (QSpec.query (.inr (.inr r)))

/-- A uniform sample inside the oracle form. -/
noncomputable def sampleIn (α : Type) [SampleableType α] : OracleComp QSpec α :=
  liftComp ($ᵗ α) QSpec

/-- A hash query of `A'` (L4).

1. A cached answer of `c_A` is returned.
2. At a hidden chain slot the payload is tested or recorded; with `mask` the answer is fresh.
3. Otherwise keygen's input `in(pos)` is answered by `T(pos)`.
4. Otherwise the answer is fresh and written to `c_A`. -/
noncomputable def hashStep (test mask : Bool) (x : HashInput) :
    StateT RunState (OracleComp QSpec) HashOutput := StateT.mk fun s => do
  let P : PublicParameter ← qread s (.inr .parameter)
  let probe := (chainSlot P x).filter fun hv => s.hidden hv.1
  -- Every query at a hidden slot is a probe; `G3` records its payload in `Y_h`.
  let s1 := match probe with
    | some (h, v) => { s with
        probes := s.probes + 1
        recorded := if test then s.recorded
          else Function.update s.recorded h (insert v (s.recorded h)) }
    | none => s
  match s.cache x with
  | some u => pure (u, s1)
  | none => do
    let flag ← match probe with
      | some (h, v) =>
        if test then (fun w : Digest => decide (w = v)) <$> qread s (.inl h) else pure false
      | none => pure false
    let s2 := { s1 with bad := s1.bad || flag }
    let fresh : OracleComp QSpec (HashOutput × RunState) := do
      let u ← sampleIn HashOutput
      pure (u, { s2 with cache := s2.cache.cacheQuery x u })
    if mask && probe.isSome then fresh
    else do
      match ← simulateQ (qread s2) (keygenAnswer tabQuery x) with
      | some u => pure (u, s2)
      | none => fresh

/-- A signer trial: the cached answer of `c_A`, or a fresh one written to `c_A`. -/
noncomputable def cacheOrFresh (x : HashInput) :
    StateT RunState (OracleComp QSpec) HashOutput := StateT.mk fun s =>
  match s.cache x with
  | some u => pure (u, s)
  | none => do
    let u ← sampleIn HashOutput
    pure (u, { s with cache := s.cache.cacheQuery x u })

/-- The signer's scan of cells `(m, R0 + t)`: the first codeword, its digest and codeword. -/
noncomputable def scanTrials (P : PublicParameter) (a : LeafIndex) (m : Message)
    (base : Randomness) :
    Nat → Nat → StateT RunState (OracleComp QSpec) (Option (Randomness × Digest × Encoding))
  | 0, _ => pure none
  | fuel + 1, t => do
    let ρ := base + BitVec.ofNat randomnessBits t
    let u ← cacheOrFresh (encodingInput P a (m, ρ))
    match TargetSum.decodeDigest (truncateHash u) with
    | some x => pure (some (ρ, truncateHash u, x))
    | none => scanTrials P a m base fuel (t + 1)

section Build

variable {M : Type → Type} [Monad M] (read : (d : TabDom) → M (TabRange d))

/-- The signature at leaf `a` from the table: chain values, path and top part.

The table is read only here, once a cell was selected and the top key signed. -/
def buildSig (a : LeafIndex) (ρ : Randomness) (x : Encoding) (ρt : Randomness) (xt : Encoding) :
    M Signature := do
  let chains ← sequenceFin fun i => chainValue read (.inl (a, i)) (x i)
  let path ← sequenceFin fun level : MerkleLevel =>
    nodeValue read level.val (Concrete.authenticationPathNode a level)
  let b := topKeyOf a
  let topChains ← sequenceFin fun i => chainValue read (.inr (b, i)) (xt i)
  let topPath ← sequenceFin fun level : MerkleLevel =>
    topNodeValue read level.val (Concrete.topPathNode b level)
  pure { randomness := ρ, chainValue := chains, authPath := path, top := ⟨ρt, topChains, topPath⟩ }

end Build

/-- A signing request (L4b).

A repeated leaf is logged with `none`.

Otherwise the step snapshots `bd(a)`, scans, then tests the top key, and only then reads values. -/
noncomputable def signStep (req : SignRequest) :
    StateT RunState (OracleComp QSpec) (Option Signature) := StateT.mk fun s => do
  let a := req.leafIndex
  if (s.snap a).isSome then pure (none, { s with log := s.log ++ [⟨req, none⟩] }) else do
  let P : PublicParameter ← qread s (.inr .parameter)
  let s1 := { s with snap := Function.update s.snap a (some (sliceOf P a s.cache)) }
  let base ← sampleIn Randomness
  let (found, s2) ← (scanTrials P a req.message base signingAttemptLimit 0).run s1
  let s3 := { s2 with
    sel := Function.update s2.sel a (found.map fun f => ((req.message, f.1), f.2.1)) }
  let tops ← simulateQ (qread s3) (topSigned tabQuery (topKeyOf a))
  match found, tops with
  | some (ρ, _, x), some (ρt, xt) => do
      let σ ← simulateQ (qread s3) (buildSig tabQuery a ρ x ρt xt)
      pure (some σ, { s3 with
        log := s3.log ++ [⟨req, some σ⟩]
        signedAt := Function.update s3.signedAt a (some x)
        topRevealed := Function.update s3.topRevealed (topKeyOf a) (some xt) })
  | _, _ => pure (none, { s3 with log := s3.log ++ [⟨req, none⟩] })

/-- The oracle-form handler of `G1o`, `G2` and `G3`. -/
noncomputable def implO (test mask : Bool) :
    QueryImpl (OracleWorld + SigningSpec) (StateT RunState (OracleComp QSpec)) where
  toFun
  | .inl (.inl n) => liftM (liftM (QSpec.query (.inl n)) : OracleComp QSpec _)
  | .inl (.inr x) => hashStep test mask x
  | .inr req => signStep req

/-! ## `G1o` and `G2`: the table as an oracle -/

/-- The answers of a full table to the oracle-form queries; annotations are ignored. -/
noncomputable def tableAnswer (g : Table) : QueryImpl QSpec ProbComp :=
  unifSpec.passthrough +
    ((⟨fun y => pure (g (.inl y.1))⟩ : QueryImpl HidSpec ProbComp) +
      (⟨fun r => pure (g (.inr r))⟩ : QueryImpl RestSpec ProbComp))

/-- `impl_g`: the handler of `G1o` (`mask = false`) or `G2` (`mask = true`) at the table `g`. -/
noncomputable def implAt (mask : Bool) (g : Table) :
    QueryImpl (OracleWorld + SigningSpec) (StateT RunState ProbComp) :=
  (tableAnswer g).mapStateTBase (implO true mask)

/-- `G1o`: the oracle form of `G1`. -/
noncomputable def G1o (A : Adversary) : ProbComp Bool := do
  let g ← $ᵗ Table
  let (out, s) ← (simulateQ (implAt false g) (advPrime A (publicKeyOfRest g.rest))).run
    RunState.init
  pure (winOf out s.log)

/-! ## Ghost observations of `G2` -/

/-- The ghost record of a `G2` run, kept outside the handler so `G3` never reads it.

- `hit`: some cold target query hit its target.
- `targetQueries`: the number of cold target queries.
- `selPartner a`: the event `Sel_a`. -/
structure Ghost where
  hit : Bool
  targetQueries : Nat
  selPartner : LeafIndex → Bool

/-- The initial ghost record. -/
def Ghost.init : Ghost := ⟨false, 0, fun _ => false⟩

/-- The target of an input at a state: the slot's, or `D_S(a)` once a cell of `a` is selected.

An input of slot `bd(a)` has a target only if it is a cell `(m, rho)`.

A chain-slot input has its slot's target whatever its payload.

So "cold target query" also counts malformed chain inputs, and each still costs at most one unit. -/
noncomputable def targetAt (g : Table) (s : RunState) (x : HashInput) : Option Digest :=
  match parse (readParameter (M := Id) g) x with
  | some (.encoding a, _) =>
      if (encodingCell (readParameter (M := Id) g) a x).isSome then (s.sel a).map Prod.snd
      else none
  | some (d, _) => Id.run (slotTarget (M := Id) g d)
  | none => none

/-- `Sel_a` right after `a`'s signing step: a cell other than `u*_a` has the digest `D_S(a)`. -/
def SelPartnered (g : Table) (s : RunState) (a : LeafIndex) : Prop :=
  ∃ sel ∈ s.sel a, ∃ u, u ≠ sel.1 ∧ ∃ y,
    sliceOf (readParameter (M := Id) g) a s.cache u = some y ∧ truncateHash y = sel.2

/-- The ghost update of a step: cold target queries of `A'`, and `Sel_a` at `a`'s signing. -/
noncomputable def ghostUpdate (g : Table) :
    (t : (OracleWorld + SigningSpec).Domain) → RunState → (OracleWorld + SigningSpec).Range t →
      RunState → Ghost → Ghost
  | .inl (.inr x), s, u, s', gh => by
      classical
      exact if s.cache x = none ∧ s'.cache x = some u then
        match targetAt g s x with
        | some v => { gh with
            targetQueries := gh.targetQueries + 1
            hit := gh.hit || decide (truncateHash u = v) }
        | none => gh
      else gh
  | .inr req, s, _, s', gh => by
      classical
      exact if (s.snap req.leafIndex).isNone then
        let partnered := @decide (SelPartnered g s' req.leafIndex) (Classical.propDecidable _)
        { gh with selPartner := Function.update gh.selPartner req.leafIndex partnered }
      else gh
  | .inl (.inl _), _, _, _, gh => gh

/-- The `G2` handler at table `g`, with its ghost record. -/
noncomputable def impl2 (g : Table) :
    QueryImpl (OracleWorld + SigningSpec) (StateT (RunState × Ghost) ProbComp) :=
  (implAt true g).extendState (ghostUpdate g)

/-- A `G2` run: `A'`'s output, the final state and the ghost record. -/
abbrev Run := (Forgery × Bool) × (RunState × Ghost)

/-- The `G2` run at table `g`. -/
noncomputable def run2 (A : Adversary) (g : Table) : ProbComp Run :=
  (simulateQ (impl2 g) (advPrime A (publicKeyOfRest g.rest))).run (RunState.init, Ghost.init)

/-- An outcome of `G2`: the table and the run at it.

The table is kept because the potentials of a never-requested leaf read the live slice under `P`. -/
abbrev Outcome := Table × Run

/-- `G2`: a uniform table, then the run at that table. -/
noncomputable def G2 (A : Adversary) : ProbComp Outcome := do
  let g ← $ᵗ Table
  let z ← run2 A g
  pure (g, z)

/-- The win of a run. -/
def Run.win (z : Run) : Prop := winOf z.1 z.2.1.log = true

/-- `bad`: a hidden keygen input was queried. -/
def Run.bad (z : Run) : Prop := z.2.1.bad = true

/-- `Hit`: a cold target query hit its target. -/
def Run.hit (z : Run) : Prop := z.2.2.hit = true

/-- `Sel_a`. -/
def Run.sel (z : Run) (a : LeafIndex) : Prop := z.2.2.selPartner a = true

/-- The keygen inputs and `c_A` together: the cache that `A'` and its verifier see. -/
noncomputable def fullCache (g : Table) (s : RunState) : QueryCache HashSpec :=
  QueryCache.ofFn fun x => (s.cache x).or (keygenCache g x)

/-- The cache that the verifier's queries can reach on a clean run.

It is `c_A`, and keygen's inputs at slots that are not hidden. -/
noncomputable def visibleCache (g : Table) (s : RunState) : QueryCache HashSpec :=
  QueryCache.ofFn fun x => (s.cache x).or
    (if ((chainSlot (readParameter (M := Id) g) x).any fun hv => s.hidden hv.1) then none
      else keygenCache g x)

/-! ## `G3`: the hidden values as a lazy annotated oracle -/

/-- Fix the remaining cells at `gR`; hidden reads stay annotated queries. -/
noncomputable def restFix (gR : RestTable) :
    QueryImpl QSpec (OracleComp (unifSpec + HidSpec)) where
  toFun
  | .inl n => liftM ((unifSpec + HidSpec).query (.inl n))
  | .inr (.inl y) => liftM ((unifSpec + HidSpec).query (.inr y))
  | .inr (.inr r) => pure (gR r)

/-- Every hidden cell, in a fixed order. -/
noncomputable def allHid : List HidDom := (Finset.univ : Finset HidDom).toList

/-- `finalize`: read every hidden cell with its annotation, after the run, and keep the values. -/
noncomputable def finalize {α : Type} (z : α × RunState) :
    OracleComp QSpec ((α × RunState) × List (HidDom × Digest)) := do
  let values ← allHid.mapM fun h =>
    (fun v => (h, v)) <$> (qread z.2 (.inl h) : OracleComp QSpec Digest)
  pure (z, values)

/-- The `G3` run at fixed remaining cells, with V2's flag and charge. -/
noncomputable def G3 (A : Adversary) (gR : RestTable) :
    ProbComp ((((Forgery × Bool) × RunState) × List (HidDom × Digest)) ×
      ((ofFn fun _ : HidDom => Digest).QueryCache × (Bool × ℝ≥0∞))) :=
  (simulateQ (annotated fun _ : HidDom => Digest) (simulateQ (restFix gR)
    ((simulateQ (implO false true) (advPrime A (publicKeyOfRest gR))).run RunState.init >>=
      finalize))).run (∅, (false, 0))

end XmssSecurity.Fresh
