module

public import EthLib.Cryptography.Proofs.Xmss.Security.Fresh.Potentials
public import EthLib.Cryptography.Proofs.Xmss.Security.Fresh.Deferral
public import EthLib.Cryptography.Proofs.Xmss.Security.Fresh.Signer

/-!
# Fresh leanXMSS proof, slice 0: the statements L0 to L16

Every lemma of the blueprint's main line, stated against the games of this directory.

The proofs are left open: slice 0 checks that the statements fit together.
-/

@[expose] public section

open OracleComp OracleSpec ENNReal

namespace XmssSecurity.Fresh

/-! ## EthLib facts that the proof reuses

They are proved in modules of the existing proof, which this slice does not import. -/

/-- The verifier makes at most 172 queries of any class (`XmssSecurity/CachedSelectionBound.lean`). -/
theorem verify_isQueryBoundP (p : OracleWorld.Domain → Prop) [DecidablePred p]
    (publicKey : PublicKey) (leafIndex : LeafIndex) (message : Message) (signature : Signature) :
    IsQueryBoundP (Concrete.scheme.verify publicKey leafIndex message signature) p 172 := by
  sorry

/-- One top search queries each input at most once (prototype `fresh-coupling/TopTrials.lean`). -/
theorem topSignFrom_queryBound_one (parameter : PublicParameter) (key : TopIndex)
    (root : Digest) (base : Randomness) (target : HashInput) :
    (Concrete.topSignFrom parameter key root base signingAttemptLimit 0 :
      OracleComp HashSpec (Option (Randomness × Encoding))).IsQueryBoundP (· = target) 1 := by
  sorry

variable (A : Adversary)

/-! ## L0: one handler, verification folded into the adversary -/

/-- L0: the forgery advantage is the win of `G0` without the repeat check. -/
theorem forgeAdvantage_eq_G0 :
    forgeAdvantage Concrete.scheme A = Pr{let b ← G0 false A}[b = true] := by
  sorry

/-- L0: `A'` makes at most `q + 172` hash queries. -/
theorem advPrime_isQueryBoundP (q : Nat)
    (hadv : ∀ pk, IsQueryBoundP (A.main pk) IsAdvHash q) (pk : PublicKey) :
    IsQueryBoundP (advPrime A pk) IsAdvHash (q + 172) := by
  sorry

/-! ## L1: repeated leaves -/

/-- L1: logging a repeated leaf with `none`, without signing, keeps the win. -/
theorem G0_false_eq_G0_true :
    Pr{let b ← G0 false A}[b = true] = Pr{let b ← G0 true A}[b = true] := by
  sorry

/-! ## L3: keygen is the eager honest table -/

/-- The relabelling of keygen's byte inputs to positions. -/
noncomputable def relabel (κ : Coins) : QueryImpl HashSpec (OracleComp (Pos →ₒ HashOutput)) :=
  fun x => liftM ((Pos →ₒ HashOutput).query (posOf κ x))

/-- The answers of keygen under a table of answers, through the relabelling. -/
noncomputable def eagerAnswer (κ : Coins) (T : Pos → HashOutput) : QueryImpl HashSpec Id :=
  fun x => T (posOf κ x)

/-- L3 (a): the honest input of a position lies in its slot. -/
theorem parse_honestInput (g : Table) (pos : Pos) :
    (parse (readParameter (M := Id) g) (honestInput (M := Id) g pos)).map Prod.fst =
      some pos.slot := by
  sorry

/-- L3 (a): the trial inputs of one top search are distinct. -/
theorem trialInput_injective (g : Table) (b : TopIndex) :
    Function.Injective fun c : Fin signingAttemptLimit =>
      honestInput (M := Id) g (.off (.trial b c)) := by
  sorry

/-- L3 (b): logged keygen queries each byte input at most once. -/
theorem keygen_freshKeyQueries (κ : Coins) :
    FreshKeyQueries some Set.univ (keygenProgram κ).withQueryLog := by
  sorry

/-- L3 (c): the relabelled keygen queries each position at most once. -/
theorem relabel_freshKeyQueries (κ : Coins) :
    FreshKeyQueries some Set.univ (simulateQ (relabel κ) (keygenProgram κ).withQueryLog) := by
  sorry

/-- L3 (c): on fresh keys the relabelling keeps the law of keygen's output and log. -/
theorem keygen_run_eq_relabel (κ : Coins) :
    ∀ y, Pr{let u ← (simulateQ randomOracle (keygenProgram κ).withQueryLog).run' ∅}[u = y] =
      Pr{let u ← (simulateQ randomOracle
        (simulateQ (relabel κ) (keygenProgram κ).withQueryLog)).run' ∅}[u = y] := by
  sorry

/-- L3 (d): the relabelled run from the empty cache reads one eager table of answers. -/
theorem relabel_run_eq_eager (κ : Coins) :
    ∀ y, Pr{let u ← (simulateQ randomOracle
        (simulateQ (relabel κ) (keygenProgram κ).withQueryLog)).run' ∅}[u = y] =
      Pr{let u ← $ᵗ (Pos → HashOutput) >>= fun T =>
        pure (evalWithAnswerFn (eagerAnswer κ T) (keygenProgram κ).withQueryLog)}[u = y] := by
  sorry

/-- L3 (e): the replayed keygen log of a table is its keygen cache. -/
theorem hashCacheOfLog_eq_keygenCache (g : Table) :
    hashCacheOfLog (runLog (eagerAnswer g.coins g.answers) (keygenProgram g.coins)) =
      keygenCache g := by
  sorry

/-- L3 (e): keygen's output under a table is the table's root and top searches. -/
theorem keygen_output_eq (g : Table) :
    evalWithAnswerFn (eagerAnswer g.coins g.answers) (keygenProgram g.coins) =
      ((publicKeyOfRest g.rest).root, fun b => Id.run (topSigned (M := Id) g b)) := by
  sorry

/-- L3 (f): a table is its coins and its answers. -/
theorem coins_answers_bijective : Function.Bijective fun g : Table => (g.coins, g.answers) := by
  sorry

/-- L3: the logged keygen run from the empty cache is the eager honest table. -/
theorem keygen_eq_eager (κ : Coins) :
    ∀ y, Pr{let u ← (simulateQ randomOracle (keygenProgram κ).withQueryLog).run ∅}[u = y] =
      Pr{let u ← $ᵗ (Pos → HashOutput) >>= fun T =>
        pure ((evalWithAnswerFn (eagerAnswer κ T) (keygenProgram κ),
            runLog (eagerAnswer κ T) (keygenProgram κ)),
          hashCacheOfLog (runLog (eagerAnswer κ T) (keygenProgram κ)))}[u = y] := by
  sorry

/-- L3, game form: `G0'` is `G1`. -/
theorem G0_true_eq_G1 : Pr{let b ← G0 true A}[b = true] = Pr{let b ← G1 A}[b = true] := by
  sorry

/-! ## L4b, L4a, L4: the oracle form and the mask -/

/-- The answers whose digest is a codeword. -/
noncomputable def acceptedAnswers : Finset HashOutput :=
  Finset.univ.filter fun y => IsCodewordDigest (truncateHash y) = true

/-- The signer's step from one randomizer to the next, `rho -> rho + 1`. -/
def increment : Equiv.Perm Randomness where
  toFun ρ := ρ + 1
  invFun ρ := ρ - 1
  left_inv ρ := BitVec.add_sub_cancel ρ 1
  right_inv ρ := BitVec.sub_add_cancel ρ 1

/-- L4b with V4 (a): the signer's trial loop is the scan of the orbit `R0, R0 + 1, ...`. -/
theorem selectTrial_eq_scan (P : PublicParameter) (a : LeafIndex) (m : Message)
    (base : Randomness) :
    SignerPilot.selectTrial P a m base signingAttemptLimit 0 =
      liftM ((fun o => o.bind fun ry => (TargetSum.decodeDigest (truncateHash ry.2)).map (ry.1, ·)) <$>
        scanWithAnswer acceptedAnswers (fun ρ => encodingInput P a (m, ρ))
          (orbit increment signingAttemptLimit base)) := by
  sorry

/-- L4a: `G1` and its oracle form `G1o` have the same win. -/
theorem G1_eq_G1o : Pr{let b ← G1 A}[b = true] = Pr{let b ← G1o A}[b = true] := by
  sorry

/-- L4: at every table the masked handler agrees with `G1o`'s until `bad`. -/
theorem implAt_agreeUntilBad (g : Table) :
    QueryImpl.AgreeUntilBad (implAt false g) (implAt true g) fun s => s.bad = true := by
  sorry

/-- L4: both handlers keep `bad` once set. -/
theorem implAt_preservesInv_bad (mask : Bool) (g : Table) :
    QueryImpl.PreservesInv (implAt mask g) fun s => s.bad = true := by
  sorry

/-- L4: the win of `G1o` is at most a clean win of `G2` plus `bad`. -/
theorem G1o_le_G2 :
    Pr{let b ← G1o A}[b = true] ≤
      Pr{let z ← G2 A}[Run.win z.2 ∧ ¬Run.bad z.2] + Pr{let z ← G2 A}[Run.bad z.2] := by
  sorry

/-! ## L5: deferring the hidden values -/

/-- L5, first step: a uniform table is a uniform hidden part and a uniform remaining part. -/
theorem evalDist_table_eq_join :
    ∀ g, Pr{let u ← $ᵗ Table}[u = g] = Pr{let u ← do
      let gH ← $ᵗ HidTable
      let gR ← $ᵗ RestTable
      pure (joinTable gH gR)}[u = g] := by
  sorry

-- L5 itself, `G2_eq_G3`, is in `Fresh/Deferral.lean`.

/-! ## Invariants that L5 and L8 consume (REVIEW-slice0-2, m1 to m3) -/

/-- The cell reader that refuses the hidden cells of a state and answers the others from `g`. -/
def exposedAnswer (g : Table) (s : RunState) : QueryImpl TabSpec Option
  | .inl h => if s.hidden h then none else some (g (.inl h))
  | .inr r => some (g (.inr r))

/-- m3: deciding `KI` at an input that is not a probe reads only exposed hidden cells.

With the hidden cells of `s` refused, the decision still succeeds, with the table's answer. -/
theorem keygenAnswer_reads_exposed (g : Table) (s : RunState) (x : HashInput)
    (notProbe : (chainSlot (readParameter (M := Id) g) x).filter (fun hv => s.hidden hv.1) = none) :
    simulateQ (exposedAnswer g s) (keygenAnswer tabQuery x) =
      some (Id.run (keygenAnswer (M := Id) g x)) := by
  sorry

/-- m2: a codeword determines its digest. -/
theorem decodeDigest_injective {d d' : Digest} {x : Encoding}
    (h : TargetSum.decodeDigest d = some x) (h' : TargetSum.decodeDigest d' = some x) : d = d' := by
  sorry

/-- The reveals, the selection, the top reveal and the log agree, as a signing step sets them. -/
def RevealConsistent (g : Table) (s : RunState) : Prop :=
  (∀ e x, s.signedAt e = some x → ∃ m ρ D ρt xt,
      s.sel e = some ((m, ρ), D) ∧ TargetSum.decodeDigest D = some x ∧
      Id.run (topSigned (M := Id) g (topKeyOf e)) = some (ρt, xt) ∧
      s.topRevealed (topKeyOf e) = some xt ∧
      (⟨⟨e, m⟩, some (Id.run (buildSig (M := Id) g e ρ x ρt xt))⟩ :
        (t : SigningSpec.Domain) × SigningSpec.Range t) ∈ s.log) ∧
  ∀ b xt, s.topRevealed b = some xt → ∃ ρt, Id.run (topSigned (M := Id) g b) = some (ρt, xt)

/-- m1: every reachable `G2` state is reveal-consistent. -/
theorem reveal_consistent (g : Table) :
    ∀ z ∈ support (run2 A g), RevealConsistent g z.2.1 := by
  sorry

/-! ## L6a to L8: classification -/

/-- The honest position of a slot: a chain step, a leaf, a node, or the selected top trial. -/
def slotPos (g : Table) : HashDomain → Option Pos
  | .chain e i step => some (.chain (.inl (e, i)) step)
  | .topChain b i step => some (.chain (.inr (b, i)) step)
  | .leaf e => some (.off (.leaf e))
  | .merkle level j => some (.off (.node level j))
  | .topLeaf b => some (.off (.topLeaf b))
  | .topMerkle level j => some (.off (.topNode level j))
  | .encoding _ => none
  | .topEncoding b => match Id.run (topSearch (M := Id) g b) with
    | some (t, _) => if ht : t < signingAttemptLimit then some (.off (.trial b ⟨t, ht⟩)) else none
    | none => none

/-- L6a: on a clean final state, `c_A` avoids keygen's inputs.

An entry of `c_A` that matches its target sets `Hit`, unless it is in `bd(a)`.

There it is in `a`'s snapshot (written before `sigma_a^-`), or it is `u*_a`.

Its proof will use the revised V6 of the VCVio worktree `xmss-fresh-vlemmas`. -/
theorem cache_provenance (g : Table) :
    ∀ z ∈ support (run2 A g), ¬Run.bad z → ∀ x u, z.2.1.cache x = some u →
      keygenCache g x = none ∧
      ∀ v, targetAt g z.2.1 x = some v → truncateHash u = v →
        Run.hit z ∨ ∃ a cell, encodingCell (readParameter (M := Id) g) a x = some cell ∧
          (((z.2.1.snap a).bind (· cell)).isSome ∨ (z.2.1.sel a).map Prod.fst = some cell) := by
  sorry

/-- L6: in a slot other than `bd(a)`, a cached input that matches the target is honest, or `Hit`. -/
theorem slot_honest_or_hit (g : Table) :
    ∀ z ∈ support (run2 A g), ¬Run.bad z → ∀ x u d payload,
      parse (readParameter (M := Id) g) x = some (d, payload) → (∀ a, d ≠ .encoding a) →
      fullCache g z.2.1 x = some u → Id.run (slotTarget (M := Id) g d) = some (truncateHash u) →
      Run.hit z ∨ ∃ pos, slotPos g d = some pos ∧ Id.run (honestInput (M := Id) g pos) = x := by
  sorry

section Recover

variable {m : Type → Type} [Monad m] [HasQuery HashSpec m]

/-- The climb from a leaf through a path to a root, with key `e` choosing the sides. -/
def climb (hashNode : MerkleLevel → Nat → Digest → Digest → m Digest) (e : Nat) (leaf : Digest)
    (path : Fin treeHeight → Digest) : m Digest :=
  (List.finRange treeHeight).foldlM (fun y level =>
    let j := e / 2 ^ level.val
    if j % 2 = 0 then hashNode level (j / 2) y (path level)
    else hashNode level (j / 2) (path level) y) leaf

/-- The verifier on the bottom layer: the digest's codeword and the root its signature reaches. -/
def bottomRecover (P : PublicParameter) (e : LeafIndex) (msg : Message) (σ : Signature) :
    m (Option (Encoding × Digest)) := do
  let digest ← Concrete.encodingHash P e msg σ.randomness
  match TargetSum.decodeDigest digest with
  | none => pure none
  | some x => do
    let ends ← Concrete.recoverEndpoints P e x σ
    let leaf ← Concrete.leafHash P e ends
    let root ← climb (fun level j l r => Concrete.nodeHash P level (Concrete.merkleNodeOfNat j) l r)
      e.val leaf σ.authPath
    pure (some (x, root))

/-- The verifier on the top layer, signing bottom root `root` by key `b`. -/
def topRecover (P : PublicParameter) (b : TopIndex) (root : Digest) (part : LayerSignature) :
    m (Option (Encoding × Digest)) := do
  let digest ← Concrete.topEncodingHash P b root part.randomness
  match TargetSum.decodeDigest digest with
  | none => pure none
  | some x => do
    let ends ← EthLib.Cryptography.HashSig.sequenceFin fun i =>
      Concrete.topChainWalk P b i (x i).val (chainLength - 1 - (x i).val) (part.chainValue i)
    let leaf ← Concrete.topLeafHash P b ends
    let topRoot ← climb (fun level j l r => Concrete.topNodeHash P level (Concrete.topNodeOfNat j) l r)
      b.val leaf part.authPath
    pure (some (x, topRoot))

end Recover

/-- A program of hash queries answered from a cache, and by 0 off it. -/
noncomputable def replay {α : Type} (cache : QueryCache HashSpec) (oa : OracleComp HashSpec α) : α :=
  evalWithAnswerFn (Concrete.replayHash cache) oa

/-- Case E on the bottom layer: `e` signed codeword `x`, and the chain values and path are honest. -/
def HonestBottom (g : Table) (s : RunState) (e : LeafIndex) (x : Encoding) (σ : Signature) : Prop :=
  s.signedAt e = some x ∧
  (∀ i, σ.chainValue i = chainValue (M := Id) g (.inl (e, i)) (x i)) ∧
  ∀ level : MerkleLevel,
    σ.authPath level = nodeValue (M := Id) g level.val (Concrete.authenticationPathNode e level)

/-- Case E on the top layer: tree `b` revealed codeword `x`, and its values and path are honest. -/
def HonestTop (g : Table) (s : RunState) (b : TopIndex) (x : Encoding) (part : LayerSignature) :
    Prop :=
  s.topRevealed b = some x ∧
  (∀ i, part.chainValue i = chainValue (M := Id) g (.inr (b, i)) (x i)) ∧
  ∀ level : MerkleLevel,
    part.authPath level = topNodeValue (M := Id) g level.val (Concrete.topPathNode b level)

/-- Every query of a replay lies in the cache's domain: no query falls through to the default. -/
def Covered {α : Type} (cache : QueryCache HashSpec) (oa : OracleComp HashSpec α) : Prop :=
  ∀ q ∈ runLog (Concrete.replayHash cache) oa, (cache q.1).isSome

/-- L7, bottom layer: a covered replay on the visible cache that reaches bottom tree `b`'s root
forces `Hit` or case E. -/
theorem bottom_layer_hit_or_honest (g : Table) :
    ∀ z ∈ support (run2 A g), ¬Run.bad z → ∀ e msg σ x root,
      Covered (visibleCache g z.2.1) (bottomRecover (readParameter (M := Id) g) e msg σ) →
      replay (visibleCache g z.2.1) (bottomRecover (readParameter (M := Id) g) e msg σ) =
        some (x, root) →
      root = Id.run (bottomRoot (M := Id) g (topKeyOf e)) →
      Run.hit z ∨ HonestBottom g z.2.1 e x σ := by
  sorry

/-- L7, top layer: a covered replay on the visible cache that reaches the public root forces `Hit`
or case E. -/
theorem top_layer_hit_or_honest (g : Table) :
    ∀ z ∈ support (run2 A g), ¬Run.bad z → ∀ b root part x topRoot,
      Covered (visibleCache g z.2.1) (topRecover (readParameter (M := Id) g) b root part) →
      replay (visibleCache g z.2.1) (topRecover (readParameter (M := Id) g) b root part) =
        some (x, topRoot) →
      topRoot = (publicKeyOfRest g.rest).root →
      Run.hit z ∨ HonestTop g z.2.1 b x part := by
  sorry

/-- The verification of the forgery, replayed on the visible cache of a run, accepts.

Both layers are covered, the top layer signs the bottom root, and it reaches the public root. -/
def VerifierReplays (g : Table) (z : Run) : Prop :=
  let P := readParameter (M := Id) g
  let V := visibleCache g z.2.1
  let f := z.1.1
  ∃ x root xt,
    Covered V (bottomRecover P f.leafIndex f.message f.signature) ∧
    replay V (bottomRecover P f.leafIndex f.message f.signature) = some (x, root) ∧
    Covered V (topRecover P (topKeyOf f.leafIndex) root f.signature.top) ∧
    replay V (topRecover P (topKeyOf f.leafIndex) root f.signature.top) =
      some (xt, (publicKeyOfRest g.rest).root)

/-- L8, link: on a run whose folded verification accepted, the visible cache replays it.

Each verifier query was answered from `c_A`, by a fresh draw written to `c_A`, or from `KI` at a
slot that is exposed then and stays exposed. -/
theorem verifierReplays_of_verified (g : Table) :
    ∀ z ∈ support (run2 A g), z.1.2 = true → VerifierReplays g z := by
  sorry

/-- L8: a clean win whose verification replays sets `Hit` or some `Sel_a`. -/
theorem hit_or_sel_of_verifierReplays (g : Table) :
    ∀ z ∈ support (run2 A g), ¬Run.bad z → Run.win z → VerifierReplays g z →
      Run.hit z ∨ ∃ a, Run.sel z a := by
  sorry

/-! ## L10, L11: probes and hits -/

/-- L10: `bad` costs one `1/N` per probe. -/
theorem prEvent_bad_le :
    Pr{let z ← G2 A}[Run.bad z.2] ≤
      expect (G2 A) (fun z => (z.2.2.1.probes : ℝ≥0∞)) / digestCount := by
  sorry

/-- L11: `Hit` costs one `1/N` per cold target query. -/
theorem prEvent_hit_le :
    Pr{let z ← G2 A}[Run.hit z.2] ≤
      expect (G2 A) (fun z => (z.2.2.2.targetQueries : ℝ≥0∞)) / digestCount := by
  sorry

/-! ## L12 to L15: selection partners -/

/-- L12: `Sel_a` costs the partnered weight and the stopped fresh rate. -/
theorem prEvent_sel_le (a : LeafIndex) :
    Pr{let z ← G2 A}[Run.sel z.2 a] ≤
      expect (G2 A) (fun z => (Outcome.slice z a).Phi) / digestCount +
        expect (G2 A) (fun z => ((Outcome.slice z a).S.card : ℝ≥0∞)) /
          (codewordRate * digestCount) := by
  sorry

/-- L13: the compensated potential bounds the expected partnered weight. -/
theorem expect_Phi_le (a : LeafIndex) :
    digestCount * expect (G2 A) (fun z => (Outcome.slice z a).Phi) ≤
      expect (G2 A) (fun z => ((Outcome.slice z a).V : ℝ≥0∞) * (Outcome.slice z a).H) /
        codewordRate := by
  sorry

/-- L14: the selection mass of a slice. -/
theorem Slice.H_le (sl : Slice) :
    sl.H ≤ sl.n + sl.V * (1 - codewordRate) / codewordRate := by
  sorry

/-- The number of codewords: `|C| = 323504418562481994618807509487594`. -/
theorem codeword_card :
    (Finset.univ.filter fun d : Digest => IsCodewordDigest d = true).card =
      323504418562481994618807509487594 := by
  sorry

/-- `0 < p`. -/
theorem codewordRate_ne_zero : codewordRate ≠ 0 := by
  sorry

/-- `p < 1`. -/
theorem codewordRate_lt_one : codewordRate < 1 := by
  sorry

/-- A slice has no more codeword digests than codeword cells. -/
theorem Slice.card_S_le_V (sl : Slice) : sl.S.card ≤ sl.V := by
  sorry

/-- L15: `theta' < 1` below the trivial range. -/
theorem theta_lt_one (q' : Nat) (hq : q' < 2 ^ 127) : theta q' < 1 := by
  sorry

/-- L15: Wald's identity for the codeword cells of a slice. -/
theorem expect_V_le (a : LeafIndex) :
    expect (G2 A) (fun z => ((Outcome.slice z a).V : ℝ≥0∞)) ≤
      codewordRate * expect (G2 A) (fun z => ((Outcome.slice z a).n : ℝ≥0∞)) := by
  sorry

/-- L15: the second moment bounds the compensated reserve by `theta'` per cell. -/
theorem expect_VH_le (q' : Nat) (hcap : ∀ pk, IsQueryBoundP (advPrime A pk) IsAdvHash q')
    (a : LeafIndex) :
    expect (G2 A) (fun z => ((Outcome.slice z a).V : ℝ≥0∞) * (Outcome.slice z a).H) /
        codewordRate ≤
      theta q' * digestCount * expect (G2 A) (fun z => ((Outcome.slice z a).n : ℝ≥0∞)) := by
  sorry

/-! ## L16: accounting -/

/-- L16, pathwise: each hash query of `A'` pays at most 2 units.

The proof uses the weighted cap `IsQueryBoundP.cost_le_mul_of_mem_support_run_simulateQ`. -/
theorem probes_add_targetQueries_add_cells_le (q' : Nat)
    (hcap : ∀ pk, IsQueryBoundP (advPrime A pk) IsAdvHash q') :
    ∀ z ∈ support (G2 A),
      z.2.2.1.probes + z.2.2.2.targetQueries + 2 * ∑ a, (Outcome.slice z a).n ≤ 2 * q' := by
  sorry

/-- L16, in expectation: probes, cold target queries and `(1 + theta')` per cell cost `2q'/N`. -/
theorem accounting_le (q' : Nat) (hq : q' < 2 ^ 127)
    (hcap : ∀ pk, IsQueryBoundP (advPrime A pk) IsAdvHash q') :
    expect (G2 A) (fun z => (z.2.2.1.probes : ℝ≥0∞)) / digestCount +
        expect (G2 A) (fun z => (z.2.2.2.targetQueries : ℝ≥0∞)) / digestCount +
        ∑ a, (1 + theta q') * expect (G2 A) (fun z => ((Outcome.slice z a).n : ℝ≥0∞)) /
          digestCount ≤
      ((2 * q' : Nat) : ℝ≥0∞) / digestCount := by
  sorry

end XmssSecurity.Fresh
