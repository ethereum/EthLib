module

public import EthLib.Cryptography.Proofs.Xmss.Security.Fresh.Classify
import EthLib.Cryptography.Proofs.Xmss.Security.XmssSecurity.Translate
import EthLib.Cryptography.Proofs.Xmss.Security.XmssSecurity.Proof.HashInputLemmas
import Mathlib.Data.Nat.Bitwise

/-!
# Fresh leanXMSS proof: one layer of the verifier (L7) and the classification (L8)

The verifier's two layers, replayed on the visible cache of a `G2` run. A covered replay is the
cache's run; along it the slot lemma (L6) descends from the root to the leaf, and from each chain
end to the signed digit (the descent lemma V7, inlined). The link lemma reads an accepted folded
verification as two covered replays: every hash answer of a `G2` run stays in the visible cache.
-/

@[expose] public section

open OracleComp OracleSpec ENNReal

namespace XmssSecurity.Fresh

/-! ## The verifier's layers -/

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

/-! ## Replays as cache runs -/

/-- A program of hash queries answered from a cache, failing off it. -/
noncomputable def oRun {α : Type} (cache : QueryCache HashSpec) (oa : OracleComp HashSpec α) :
    Option α :=
  simulateQ (fun x => cache x : QueryImpl HashSpec Option) oa

theorem runLog_pure {α : Type} (ans : QueryImpl HashSpec Id) (a : α) :
    runLog ans (pure a : OracleComp HashSpec α) = [] := rfl

theorem runLog_query_bind {α : Type} (ans : QueryImpl HashSpec Id) (t : HashInput)
    (k : HashOutput → OracleComp HashSpec α) :
    runLog ans (liftM (HashSpec.query t) >>= k) = ⟨t, ans t⟩ :: runLog ans (k (ans t)) := by
  simp [runLog, QueryImpl.withLogging_apply]
  rfl

/-- A covered replay is the cache's run. -/
theorem oRun_of_covered {α : Type} {cache : QueryCache HashSpec} {oa : OracleComp HashSpec α}
    (h : Covered cache oa) : oRun cache oa = some (replay cache oa) := by
  induction oa using OracleComp.inductionOn with
  | pure a => rfl
  | query_bind t k ih =>
    unfold Covered at h
    rw [runLog_query_bind] at h
    obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp (h _ List.mem_cons_self)
    have hans : Concrete.replayHash cache t = u := by simp [Concrete.replayHash, hu]
    rw [hans] at h
    have := ih u (fun q hq => h q (List.mem_cons_of_mem _ hq))
    simp only [oRun, replay, simulateQ_bind, simulateQ_query] at this ⊢
    simp only [OracleQuery.cont_query, OracleQuery.input_query, id_map]
    erw [hu]
    rw [evalWithAnswerFn_bind, evalWithAnswerFn_liftM_query, hans]
    exact this

theorem oRun_bind {α β : Type} (cache : QueryCache HashSpec) (oa : OracleComp HashSpec α)
    (f : α → OracleComp HashSpec β) :
    oRun cache (oa >>= f) = (oRun cache oa).bind fun a => oRun cache (f a) := by
  simp [oRun, simulateQ_bind]

theorem oRun_pure {α : Type} (cache : QueryCache HashSpec) (a : α) :
    oRun cache (pure a : OracleComp HashSpec α) = some a := rfl

theorem oRun_map {α β : Type} (cache : QueryCache HashSpec) (oa : OracleComp HashSpec α)
    (f : α → β) : oRun cache (f <$> oa) = (oRun cache oa).map f := by
  simp [oRun, simulateQ_map]

theorem oRun_tweakableHash (cache : QueryCache HashSpec) (P : PublicParameter) (d : HashDomain)
    (p : HashInput) :
    oRun cache (Concrete.tweakableHash (m := OracleComp HashSpec) P d p) =
      (cache (tweakableHashInput P d p)).map truncateHash := by
  simp [oRun, Concrete.tweakableHash, EthLib.Cryptography.HashSig.oracleHash]

/-! ## Descent along a chain -/

/-- One step of a chain walk under a cache run, as both layers' walks unfold. -/
def WalkStep (cache : QueryCache HashSpec) (P : PublicParameter) (c : ChainId)
    (W : Nat → Nat → Digest → OracleComp HashSpec Digest) : Prop :=
  (∀ pos v, W pos 0 v = pure v) ∧
  ∀ pos k v, oRun cache (W pos (k + 1) v) = (oRun cache (W pos k v)).bind fun prev =>
    if h : pos + k < chainLength - 1 then
      (cache (tweakableHashInput P (c.domain ⟨pos + k, h⟩) (Concrete.digestBytes prev))).map
        truncateHash
    else some 0

theorem walkStep_bottom (cache : QueryCache HashSpec) (P : PublicParameter) (e : LeafIndex)
    (i : ChainIndex) :
    WalkStep cache P (.inl (e, i)) (Concrete.chainWalk (m := OracleComp HashSpec) P e i) := by
  refine ⟨fun _ _ => rfl, fun pos k v => ?_⟩
  rw [Concrete.chainWalk, oRun_bind]
  congr 1
  funext prev
  split
  · rw [Concrete.chainHash_eq, oRun_tweakableHash]
    rfl
  · rfl

theorem walkStep_top (cache : QueryCache HashSpec) (P : PublicParameter) (b : TopIndex)
    (i : ChainIndex) :
    WalkStep cache P (.inr (b, i)) (Concrete.topChainWalk (m := OracleComp HashSpec) P b i) := by
  refine ⟨fun _ _ => rfl, fun pos k v => ?_⟩
  rw [Concrete.topChainWalk, oRun_bind]
  congr 1
  funext prev
  split
  · rw [Concrete.topChainHash_eq, oRun_tweakableHash]
    rfl
  · rfl

/-- Descent along a chain: if every cached step whose output is the next honest value has the
honest input (or `Hit`), a walk that ends at the honest chain end started from the honest value,
and its first input is cached. -/
theorem walk_descent {cache : QueryCache HashSpec} {P : PublicParameter} {c : ChainId}
    {W : Nat → Nat → Digest → OracleComp HashSpec Digest} (hW : WalkStep cache P c W)
    {C : Nat → Digest} {Hit : Prop}
    (prov : ∀ μ (hμ : μ < chainLength - 1) v u,
      cache (tweakableHashInput P (c.domain ⟨μ, hμ⟩) (Concrete.digestBytes v)) = some u →
        truncateHash u = C (μ + 1) → Hit ∨ v = C μ) :
    ∀ k pos v w, oRun cache (W pos k v) = some w → pos + k ≤ chainLength - 1 →
      w = C (pos + k) → Hit ∨ (v = C pos ∧ (k ≠ 0 → ∀ hpos : pos < chainLength - 1,
        (cache (tweakableHashInput P (c.domain ⟨pos, hpos⟩) (Concrete.digestBytes v))).isSome))
  | 0, pos, v, w, h, _, hw => by
    rw [hW.1, oRun_pure] at h
    cases h
    exact Or.inr ⟨hw, fun h => (h rfl).elim⟩
  | k + 1, pos, v, w, h, hk, hw => by
    rw [hW.2, Option.bind_eq_some_iff] at h
    obtain ⟨prev, hprev, h⟩ := h
    have hlt : pos + k < chainLength - 1 := by omega
    simp only [hlt, ↓reduceDIte, Option.map_eq_some_iff] at h
    obtain ⟨u, hu, rfl⟩ := h
    rcases prov (pos + k) hlt prev u hu (by rw [hw]; rfl) with h | h
    · exact Or.inl h
    rcases walk_descent hW prov k pos v prev hprev (by omega) h with h' | ⟨hv, hc⟩
    · exact Or.inl h'
    refine Or.inr ⟨hv, fun _ hpos => ?_⟩
    rcases k with _ | k
    · rw [hW.1, oRun_pure] at hprev
      cases hprev
      rw [show (⟨pos, hpos⟩ : ChainStep) = ⟨pos + 0, hlt⟩ from rfl, hu]
      rfl
    · exact hc (by omega) hpos

/-! ## Descent along a Merkle path -/

/-- Descent along a climb: if every cached node whose output is the next honest value has the
honest children (or `Hit`), a climb that ends at the honest root started from the honest leaf, and
its path is the honest siblings. -/
theorem climb_descent {cache : QueryCache HashSpec} {P : PublicParameter}
    {dom : MerkleLevel → Nat → HashDomain}
    {hashNode : MerkleLevel → Nat → Digest → Digest → OracleComp HashSpec Digest}
    (hH : ∀ level j l r, oRun cache (hashNode level j l r) =
      (cache (tweakableHashInput P (dom level j) (Concrete.nodePayload l r))).map truncateHash)
    {Hv : Nat → Nat → Digest} {Hit : Prop}
    (prov : ∀ (level : MerkleLevel) j l r u,
      cache (tweakableHashInput P (dom level j) (Concrete.nodePayload l r)) = some u →
        truncateHash u = Hv (level.val + 1) j →
          Hit ∨ (l = Hv level.val (2 * j) ∧ r = Hv level.val (2 * j + 1)))
    (e : Nat) (leaf : Digest) (path : Fin treeHeight → Digest) (root : Digest)
    (h : oRun cache (climb hashNode e leaf path) = some root)
    (hroot : root = Hv treeHeight (e / 2 ^ treeHeight)) :
    Hit ∨ (leaf = Hv 0 e ∧
      ∀ level : MerkleLevel, path level = Hv level.val (e / 2 ^ level.val ^^^ 1)) := by
  let f : Digest → Fin treeHeight → OracleComp HashSpec Digest := fun y level =>
    let j := e / 2 ^ level.val
    if j % 2 = 0 then hashNode level (j / 2) y (path level)
    else hashNode level (j / 2) (path level) y
  have key : ∀ m n, n + m = treeHeight → ∀ y yN,
      oRun cache (((List.finRange treeHeight).drop n).foldlM f y) = some yN →
      yN = Hv treeHeight (e / 2 ^ treeHeight) →
      Hit ∨ (y = Hv n (e / 2 ^ n) ∧
        ∀ level : MerkleLevel, n ≤ level.val → path level = Hv level.val (e / 2 ^ level.val ^^^ 1)) := by
    intro m
    induction m with
    | zero =>
      intro n hn y yN h hN
      simp only [Nat.add_zero] at hn
      subst hn
      rw [List.drop_of_length_le (by simp), List.foldlM_nil, oRun_pure] at h
      cases h
      exact Or.inr ⟨hN, fun level hl => absurd level.isLt (by omega)⟩
    | succ m ih =>
      intro n hn y yN h hN
      have hlt : n < treeHeight := by omega
      rw [List.drop_eq_getElem_cons (by simpa using hlt), List.foldlM_cons, oRun_bind,
        Option.bind_eq_some_iff] at h
      obtain ⟨y1, hy1, h⟩ := h
      rcases ih (n + 1) (by omega) y1 yN h hN with h' | ⟨hy1v, hpath⟩
      · exact Or.inl h'
      simp only [List.getElem_finRange, Fin.cast_mk, f] at hy1
      have hj2 : e / 2 ^ (n + 1) = e / 2 ^ n / 2 := by rw [Nat.div_div_eq_div_mul, Nat.pow_succ]
      rw [hj2] at hy1v
      split at hy1
      · rename_i heven
        rw [hH, Option.map_eq_some_iff] at hy1
        obtain ⟨u, hu, hu'⟩ := hy1
        rcases prov _ _ _ _ u hu (by rw [hu', hy1v]) with h' | ⟨hl, hr⟩
        · exact Or.inl h'
        refine Or.inr ⟨?_, fun level hl' => ?_⟩
        · rw [hl]; congr 1; omega
        · by_cases heq : level.val = n
          · have : level = ⟨n, hlt⟩ := Fin.ext heq
            subst this
            rw [hr, Nat.xor_one_of_even (Nat.even_iff.mpr heven)]
            congr 1; omega
          · exact hpath level (by omega)
      · rename_i hodd
        rw [hH, Option.map_eq_some_iff] at hy1
        obtain ⟨u, hu, hu'⟩ := hy1
        rcases prov _ _ _ _ u hu (by rw [hu', hy1v]) with h' | ⟨hl, hr⟩
        · exact Or.inl h'
        refine Or.inr ⟨?_, fun level hl' => ?_⟩
        · rw [hr]; congr 1; omega
        · by_cases heq : level.val = n
          · have : level = ⟨n, hlt⟩ := Fin.ext heq
            subst this
            have hodd' : Odd (e / 2 ^ n) := Nat.odd_iff.mpr (by omega)
            rw [hl, Nat.xor_one_of_odd hodd']
            congr 1; omega
          · exact hpath level (by omega)
  rcases key treeHeight 0 (by simp) leaf root (by simpa [climb] using h) hroot with h' | ⟨hl, hp⟩
  · exact Or.inl h'
  · exact Or.inr ⟨by simpa using hl, fun level => hp level (Nat.zero_le _)⟩

/-! ## The slot lemma on the visible cache -/

theorem visibleCache_sub (g : Table) (s : RunState) {x : HashInput} {u : HashOutput}
    (h : visibleCache g s x = some u) : fullCache g s x = some u := by
  change (s.cache x).or _ = some u at h
  change (s.cache x).or (keygenCache g x) = some u
  rcases hc : s.cache x with _ | u'
  · rw [hc] at h
    simp only [Option.none_or] at h ⊢
    split at h
    · cases h
    · exact h
  · rw [hc] at h; exact h

theorem oRun_sequenceFin {α : Type} (cache : QueryCache HashSpec) :
    ∀ {n : Nat} (f : Fin n → OracleComp HashSpec α) (v : Fin n → α),
      oRun cache (EthLib.Cryptography.HashSig.sequenceFin f) = some v →
        ∀ i, oRun cache (f i) = some (v i)
  | 0, _, _, _, i => i.elim0
  | n + 1, f, v, h, i => by
    unfold EthLib.Cryptography.HashSig.sequenceFin at h
    rw [oRun_bind, Option.bind_eq_some_iff] at h
    obtain ⟨hd, hhd, h⟩ := h
    rw [oRun_bind, Option.bind_eq_some_iff] at h
    obtain ⟨tl, htl, h⟩ := h
    rw [oRun_pure, Option.some.injEq] at h
    subst h
    refine Fin.cases hhd (fun i => ?_) i
    exact oRun_sequenceFin cache (fun i => f i.succ) tl htl i

/-- A keygen chain input is answered by keygen's table. -/
theorem keygenCache_honest_chain (g : Table) (c : ChainId) (μ : ChainStep) :
    keygenCache g (Id.run (honestInput (M := Id) g (.chain c μ))) =
      some (Id.run (readCell (M := Id) g (.chain c μ))) := by
  change Id.run (keygenAnswer (M := Id) g _) = _
  rw [honestInput_chain]
  unfold keygenAnswer candidate
  simp only [Id.run_bind, readParameter]
  erw [parse_tweakable]
  have key := chainSlot_tweakable (g (.inr .parameter)) (c, μ) (g (.inl (c, μ)))
  rcases c with ⟨e, i⟩ | ⟨b, i⟩ <;>
  · simp only [ChainId.domain, Id.run_pure] at key ⊢
    erw [key]
    simp only [Option.map_some, Id.run_bind, Id.run_pure, isKeygen]
    simp only [honestInput_chain, ChainId.domain, and_true, ↓reduceIte]
    rfl

/-- A codeword digest decodes to a word of the code. -/
theorem valid_of_decodeDigest {D : Digest} {x : Encoding}
    (h : TargetSum.decodeDigest D = some x) : TargetSum.Valid x := by
  unfold TargetSum.decodeDigest at h
  split at h
  · rename_i hv
    cases h
    exact hv.2
  · cases h

/-- Two codewords, one dominating the other digit by digit, are equal. -/
theorem eq_of_valid_le {x x' : Encoding} (hx : TargetSum.Valid x) (hx' : TargetSum.Valid x')
    (h : ∀ i, (x' i).val ≤ (x i).val) : x' = x := by
  have hs : ∑ i, (x' i).val = ∑ i, (x i).val := hx'.trans hx.symm
  rw [Finset.sum_eq_sum_iff_of_le (fun i _ => h i)] at hs
  exact funext fun i => Fin.ext (hs i (Finset.mem_univ _))

/-- The all-top word is not in the code: its digit sum is 174, not 106. -/
theorem not_valid_of_top {x : Encoding} (h : ∀ i, chainLength - 1 ≤ (x i).val) :
    ¬TargetSum.Valid x := by
  intro hv
  have hle : ∑ _i : ChainIndex, (chainLength - 1) ≤ ∑ i, (x i).val :=
    Finset.sum_le_sum fun i _ => h i
  have : TargetSum.sum x = targetSum := hv
  simp only [TargetSum.sum] at this
  rw [this] at hle
  simp [chainLength, winternitzBits, targetSum, numChains] at hle

/-- A reveal dominated by a codeword, that is unrevealed or itself a codeword, is that codeword. -/
theorem reveal_eq_of_le {r : Option Encoding} {x : Encoding} {rv : ChainIndex → Nat}
    (hx : TargetSum.Valid x) (hr : ∀ x', r = some x' → TargetSum.Valid x')
    (hnone : r = none → ∀ i, rv i = chainLength - 1)
    (hsome : ∀ x', r = some x' → ∀ i, rv i = (x' i).val) (hle : ∀ i, rv i ≤ (x i).val) :
    r = some x := by
  rcases r with _ | x'
  · exact (not_valid_of_top (fun i => (hnone rfl i).symm.trans_le (hle i)) hx).elim
  · exact congrArg some (eq_of_valid_le hx (hr x' rfl) fun i =>
      (hsome x' rfl i).symm.trans_le (hle i))

section Layer

variable (A : Adversary) (g : Table) {z : Run} (hz : z ∈ support (run2 A g)) (hbad : ¬Run.bad z)
include hz hbad

/-- L6 at a visible cached input of a slot other than `bd(a)`. -/
theorem visible_slot {d : HashDomain} {p : HashInput} {u : HashOutput}
    (hd : ∀ a, d ≠ .encoding a)
    (hu : visibleCache g z.2.1 (tweakableHashInput (readParameter (M := Id) g) d p) = some u)
    (ht : Id.run (slotTarget (M := Id) g d) = some (truncateHash u)) :
    Run.hit z ∨ ∃ pos, slotPos g d = some pos ∧
      Id.run (honestInput (M := Id) g pos) = tweakableHashInput (readParameter (M := Id) g) d p :=
  slot_honest_or_hit A g z hz hbad _ u d p (parse_tweakable _ d p) hd (visibleCache_sub g _ hu) ht

/-- A chain step whose output is the next chain value has the honest input. -/
theorem chain_prov (c : ChainId) (μ : Nat) (hμ : μ < chainLength - 1) (v : Digest) (u : HashOutput)
    (hu : visibleCache g z.2.1 (tweakableHashInput (readParameter (M := Id) g)
      (c.domain ⟨μ, hμ⟩) (Concrete.digestBytes v)) = some u)
    (ht : truncateHash u = Id.run (chainValue (M := Id) g c ⟨μ + 1, by omega⟩)) :
    Run.hit z ∨ v = Id.run (chainValue (M := Id) g c ⟨μ, by omega⟩) := by
  have hd : ∀ a, c.domain ⟨μ, hμ⟩ ≠ .encoding a := fun a => by
    rcases c with ⟨e, i⟩ | ⟨b, i⟩ <;> simp [ChainId.domain]
  have hst : Id.run (slotTarget (M := Id) g (c.domain ⟨μ, hμ⟩)) = some (truncateHash u) := by
    rw [ht]; rcases c with ⟨e, i⟩ | ⟨b, i⟩ <;> rfl
  rcases visible_slot A g hz hbad hd hu hst with h | ⟨pos, hpos, hh⟩
  · exact Or.inl h
  have : pos = .chain c ⟨μ, hμ⟩ := by
    rcases c with ⟨e, i⟩ | ⟨b, i⟩ <;> simp [ChainId.domain, slotPos] at hpos <;> exact hpos.symm
  subst this
  rw [honestInput_chain] at hh
  refine Or.inr ((Concrete.digestBytes_injective (tweakableHashInput_inj hh).2).symm.trans ?_)
  simp [chainValue, readHid, hμ, Id.run]

/-- A bottom node whose output is the honest node has the honest children. -/
theorem node_prov (level : MerkleLevel) (j : Nat) (l r : Digest) (u : HashOutput)
    (hu : visibleCache g z.2.1 (tweakableHashInput (readParameter (M := Id) g)
      (.merkle level (Concrete.merkleNodeOfNat j)) (Concrete.nodePayload l r)) = some u)
    (ht : truncateHash u = Id.run (nodeValue (M := Id) g (level.val + 1) (Concrete.merkleNodeOfNat j))) :
    Run.hit z ∨ (l = Id.run (nodeValue (M := Id) g level.val (Concrete.merkleNodeOfNat (2 * j))) ∧
      r = Id.run (nodeValue (M := Id) g level.val (Concrete.merkleNodeOfNat (2 * j + 1)))) := by
  rcases visible_slot A g hz hbad (fun a => by simp) hu (by rw [ht]; rfl) with h | ⟨pos, hpos, hh⟩
  · exact Or.inl h
  simp only [slotPos, Option.some.injEq] at hpos
  subst hpos
  obtain ⟨hl, hr⟩ := Prod.mk.inj (Concrete.nodePayload_injective (tweakableHashInput_inj hh).2)
  refine Or.inr ⟨hl.symm.trans ?_, hr.symm.trans ?_⟩ <;>
    · congr 1
      simp only [Concrete.childNode, Concrete.merkleNodeOfNat, Fin.mk.injEq]
      simp only [lifetime, treeHeight, Nat.reducePow, Nat.reduceMul, Bool.false_eq_true,
        ↓reduceIte]
      omega

/-- A top node whose output is the honest node has the honest children. -/
theorem topNode_prov (level : MerkleLevel) (j : Nat) (l r : Digest) (u : HashOutput)
    (hu : visibleCache g z.2.1 (tweakableHashInput (readParameter (M := Id) g)
      (.topMerkle level (Concrete.topNodeOfNat j)) (Concrete.nodePayload l r)) = some u)
    (ht : truncateHash u =
      Id.run (topNodeValue (M := Id) g (level.val + 1) (Concrete.topNodeOfNat j))) :
    Run.hit z ∨ (l = Id.run (topNodeValue (M := Id) g level.val (Concrete.topNodeOfNat (2 * j))) ∧
      r = Id.run (topNodeValue (M := Id) g level.val (Concrete.topNodeOfNat (2 * j + 1)))) := by
  rcases visible_slot A g hz hbad (fun a => by simp) hu (by rw [ht]; rfl) with h | ⟨pos, hpos, hh⟩
  · exact Or.inl h
  simp only [slotPos, Option.some.injEq] at hpos
  subst hpos
  obtain ⟨hl, hr⟩ := Prod.mk.inj (Concrete.nodePayload_injective (tweakableHashInput_inj hh).2)
  refine Or.inr ⟨hl.symm.trans ?_, hr.symm.trans ?_⟩ <;>
    · congr 1
      simp only [Concrete.topChildNode, Concrete.topNodeOfNat, Fin.mk.injEq]
      simp only [topLifetime, treeHeight, Nat.reducePow, Bool.false_eq_true, ↓reduceIte]
      omega

/-- A bottom leaf whose output is the honest leaf has the honest chain ends. -/
theorem leaf_prov (e : LeafIndex) (ends : ChainIndex → Digest) (u : HashOutput)
    (hu : visibleCache g z.2.1 (tweakableHashInput (readParameter (M := Id) g) (.leaf e)
      (Concrete.leafPayload ends)) = some u)
    (ht : truncateHash u = Id.run (nodeValue (M := Id) g 0 e)) :
    Run.hit z ∨ ends = fun i => Id.run (chainValue (M := Id) g (.inl (e, i)) lastDigit) := by
  rcases visible_slot A g hz hbad (fun a => by simp) hu (by rw [ht]; rfl) with h | ⟨pos, hpos, hh⟩
  · exact Or.inl h
  simp only [slotPos, Option.some.injEq] at hpos
  subst hpos
  refine Or.inr ((Concrete.leafPayload_injective (tweakableHashInput_inj hh).2).symm.trans ?_)
  exact idRun_sequenceFin _

/-- A top leaf whose output is the honest top leaf has the honest top chain ends. -/
theorem topLeaf_prov (b : TopIndex) (ends : ChainIndex → Digest) (u : HashOutput)
    (hu : visibleCache g z.2.1 (tweakableHashInput (readParameter (M := Id) g) (.topLeaf b)
      (Concrete.leafPayload ends)) = some u)
    (ht : truncateHash u = Id.run (topNodeValue (M := Id) g 0 b)) :
    Run.hit z ∨ ends = fun i => Id.run (chainValue (M := Id) g (.inr (b, i)) lastDigit) := by
  rcases visible_slot A g hz hbad (fun a => by simp) hu (by rw [ht]; rfl) with h | ⟨pos, hpos, hh⟩
  · exact Or.inl h
  simp only [slotPos, Option.some.injEq] at hpos
  subst hpos
  refine Or.inr ((Concrete.leafPayload_injective (tweakableHashInput_inj hh).2).symm.trans ?_)
  exact idRun_sequenceFin _

/-- A covered keygen chain input is exposed at the end of the run. -/
theorem visible_honest_chain (c : ChainId) (μ : ChainStep)
    (h : (visibleCache g z.2.1 (Id.run (honestInput (M := Id) g (.chain c μ)))).isSome) :
    z.2.1.hidden (c, μ) = false := by
  set x := Id.run (honestInput (M := Id) g (.chain c μ))
  change ((z.2.1.cache x).or _).isSome at h
  rcases hc : z.2.1.cache x with _ | u
  · rw [hc] at h
    simp only [Option.none_or] at h
    split at h
    · cases h
    · rename_i hnot
      have hcs : chainSlot (readParameter (M := Id) g) x = some ((c, μ), g (.inl (c, μ))) := by
        rw [show x = _ from honestInput_chain g c μ]
        exact chainSlot_tweakable _ (c, μ) _
      rw [hcs] at hnot
      simpa using hnot
  · have := (cache_provenance A g z hz hbad x u hc).1
    rw [keygenCache_honest_chain] at this
    cases this

/-- One chain of a layer: a covered walk from digit `d` that reaches the honest chain end
started from the honest value at `d`, and `d` is at or above the chain's reveal. -/
theorem chain_honest (c : ChainId) {W : Nat → Nat → Digest → OracleComp HashSpec Digest}
    (hW : WalkStep (visibleCache g z.2.1) (readParameter (M := Id) g) c W) (d : Digit)
    (v w : Digest) (h : oRun (visibleCache g z.2.1) (W d.val (chainLength - 1 - d.val) v) = some w)
    (hw : w = Id.run (chainValue (M := Id) g c lastDigit)) :
    Run.hit z ∨ (v = Id.run (chainValue (M := Id) g c d) ∧ z.2.1.reveal c ≤ d.val) := by
  let C : Nat → Digest := fun μ =>
    if hμ : μ < chainLength then Id.run (chainValue (M := Id) g c ⟨μ, hμ⟩) else 0
  have hd := d.isLt
  have prov : ∀ μ (hμ : μ < chainLength - 1) v u,
      visibleCache g z.2.1 (tweakableHashInput (readParameter (M := Id) g) (c.domain ⟨μ, hμ⟩)
        (Concrete.digestBytes v)) = some u → truncateHash u = C (μ + 1) → Run.hit z ∨ v = C μ := by
    intro μ hμ v u hu ht
    have h1 : μ + 1 < chainLength := by omega
    have h0 : μ < chainLength := by omega
    simp only [C, h1, h0, dite_true] at ht ⊢
    exact chain_prov A g hz hbad c μ hμ v u hu ht
  have hl : (lastDigit : Digit) = ⟨d.val + (chainLength - 1 - d.val), by omega⟩ :=
    Fin.ext (by simp only [lastDigit]; omega)
  rcases walk_descent hW prov _ d.val v w h (by omega) (by
      rw [hw, hl]; simp only [C, show d.val + (chainLength - 1 - d.val) < chainLength by omega,
        dite_true]) with h' | ⟨hv, hexp⟩
  · exact Or.inl h'
  refine Or.inr ⟨by simpa [C, hd] using hv, ?_⟩
  by_cases hd3 : d.val < chainLength - 1
  · have hsome := hexp (by omega) hd3
    have hvv : v = g (.inl (c, ⟨d.val, hd3⟩)) := by
      rw [show v = C d.val from hv]; simp [C, hd, chainValue, readHid, hd3, Id.run]
    rw [hvv] at hsome
    erw [← honestInput_chain] at hsome
    have := visible_honest_chain A g hz hbad c ⟨d.val, hd3⟩ hsome
    simp only [RunState.hidden, decide_eq_false_iff_not, not_lt] at this
    exact this
  · exact (reveal_le _ c).trans (by omega)

end Layer

/-- A successful top search reveals a codeword. -/
theorem topSigned_valid {g : Table} {b : TopIndex} {ρ : Randomness} {xt : Encoding}
    (h : Id.run (topSigned (M := Id) g b) = some (ρ, xt)) : TargetSum.Valid xt := by
  simp only [topSigned, Id.run_bind, Id.run_pure, Option.map_eq_some_iff] at h
  obtain ⟨⟨t, x⟩, ht, he⟩ := h
  obtain ⟨-, rfl⟩ := Prod.mk.inj he
  obtain ⟨_, hd, -⟩ := searchFrom_spec g b _ 0 t x ht
  exact valid_of_decodeDigest hd

/-! ## The forgery against the log -/

/-- The top digest payload determines the bottom root and the randomizer. -/
theorem topEncodingPayload_inj {r r' : Digest} {ρ ρ' : Randomness}
    (h : Concrete.topEncodingPayload r ρ = Concrete.topEncodingPayload r' ρ') : r = r' ∧ ρ = ρ' := by
  obtain ⟨h1, h2⟩ := List.append_inj h ((length_bytesLE 16 r).trans (length_bytesLE 16 r').symm)
  exact ⟨bytesLE_injective 16 h1, bytesLE_injective 16 h2⟩

/-- The signature a table signs at leaf `e`, field by field. -/
theorem buildSig_eq (g : Table) (e : LeafIndex) (ρ : Randomness) (x : Encoding) (ρt : Randomness)
    (xt : Encoding) : Id.run (buildSig (M := Id) g e ρ x ρt xt) =
      { randomness := ρ
        chainValue := fun i => Id.run (chainValue (M := Id) g (.inl (e, i)) (x i))
        authPath := fun level =>
          Id.run (nodeValue (M := Id) g level.val (Concrete.authenticationPathNode e level))
        top := ⟨ρt, fun i => Id.run (chainValue (M := Id) g (.inr (topKeyOf e, i)) (xt i)),
          fun level => Id.run (topNodeValue (M := Id) g level.val
            (Concrete.topPathNode (topKeyOf e) level))⟩ } := by
  simp only [buildSig, Id.run_bind, Id.run_pure, idRun_sequenceFin]

/-- The first query of a covered replay: the digest input is cached, with the replayed digest. -/
theorem replay_digest {α : Type} {V : QueryCache HashSpec} {P : PublicParameter} {d : HashDomain}
    {p : HashInput} {k : Digest → OracleComp HashSpec (Option α)} {a : α}
    (h : oRun V (Concrete.tweakableHash (m := OracleComp HashSpec) P d p >>= k) = some (some a)) :
    ∃ u, V (tweakableHashInput P d p) = some u ∧ oRun V (k (truncateHash u)) = some (some a) := by
  rw [oRun_bind, Option.bind_eq_some_iff, oRun_tweakableHash] at h
  obtain ⟨D, hD, h⟩ := h
  obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp hD
  exact ⟨u, hu, h⟩

/-- A signature is determined by its fields. -/
theorem signature_eq {σ : Signature} {r : Randomness} {cv : ChainIndex → Digest}
    {ap : Fin treeHeight → Digest} {tr : Randomness} {tcv : ChainIndex → Digest}
    {tap : Fin treeHeight → Digest} (h1 : σ.randomness = r) (h2 : ∀ i, σ.chainValue i = cv i)
    (h3 : ∀ l, σ.authPath l = ap l) (h4 : σ.top.randomness = tr)
    (h5 : ∀ i, σ.top.chainValue i = tcv i) (h6 : ∀ l, σ.top.authPath l = tap l) :
    σ = ⟨r, cv, ap, ⟨tr, tcv, tap⟩⟩ := by
  obtain ⟨r', cv', ap', ⟨tr', tcv', tap'⟩⟩ := σ
  simp only at h1 h2 h3 h4 h5 h6
  subst h1 h4
  rw [funext h2, funext h3, funext h5, funext h6]

/-! ## L7 and L8 -/

section Layers

variable (A : Adversary)

/-- L7, bottom layer: a covered replay on the visible cache that reaches bottom tree `b`'s root
forces `Hit` or case E. -/
theorem bottom_layer_hit_or_honest (g : Table) :
    ∀ z ∈ support (run2 A g), ¬Run.bad z → ∀ e msg σ x root,
      Covered (visibleCache g z.2.1) (bottomRecover (readParameter (M := Id) g) e msg σ) →
      replay (visibleCache g z.2.1) (bottomRecover (readParameter (M := Id) g) e msg σ) =
        some (x, root) →
      root = Id.run (bottomRoot (M := Id) g (topKeyOf e)) →
      Run.hit z ∨ HonestBottom g z.2.1 e x σ := by
  intro z hz hbad e msg σ x root hcov hrep hroot
  by_cases hhit : Run.hit z
  · exact Or.inl hhit
  refine Or.inr ?_
  set V := visibleCache g z.2.1
  set P := readParameter (M := Id) g
  have ho := oRun_of_covered hcov
  rw [hrep] at ho
  unfold bottomRecover at ho
  rw [oRun_bind, Option.bind_eq_some_iff] at ho
  obtain ⟨D, hD, ho⟩ := ho
  rw [Concrete.encodingHash_eq, oRun_tweakableHash] at hD
  rcases hdec : TargetSum.decodeDigest D with _ | x'
  · rw [hdec] at ho; cases ho
  rw [hdec] at ho
  simp only at ho
  rw [oRun_bind, Option.bind_eq_some_iff] at ho
  obtain ⟨ends, hends, ho⟩ := ho
  rw [oRun_bind, Option.bind_eq_some_iff] at ho
  obtain ⟨leaf, hleaf, ho⟩ := ho
  rw [oRun_bind, Option.bind_eq_some_iff] at ho
  obtain ⟨root', hroot', ho⟩ := ho
  rw [oRun_pure, Option.some.injEq, Option.some.injEq, Prod.mk.injEq] at ho
  obtain ⟨rfl, rfl⟩ := ho
  -- The climb: the leaf and the path are honest.
  rcases climb_descent (dom := fun level j => .merkle level (Concrete.merkleNodeOfNat j))
      (Hv := fun k j => Id.run (nodeValue (M := Id) g k (Concrete.merkleNodeOfNat j)))
      (fun level j l r => by rw [Concrete.nodeHash_eq, oRun_tweakableHash])
      (fun level j l r u hu ht => node_prov A g hz hbad level j l r u hu ht) e.val leaf σ.authPath
      root' hroot' (by
        rw [hroot]
        simp only [bottomRoot]
        congr 2
        simp only [Concrete.merkleNodeOfNat, Concrete.bottomRootNode, topKeyOf, Fin.mk.injEq]
        have := e.isLt
        simp only [lifetime, treeHeight] at this ⊢
        omega) with h | ⟨hl, hpath⟩
  · exact (hhit h).elim
  -- The leaf: the chain ends are honest.
  rw [Concrete.leafHash_eq, oRun_tweakableHash, Option.map_eq_some_iff] at hleaf
  obtain ⟨u, hu, rfl⟩ := hleaf
  have hl' : truncateHash u = Id.run (nodeValue (M := Id) g 0 e) := by
    rw [hl]; congr 2; ext; simp [Concrete.merkleNodeOfNat, lifetime, treeHeight]
    simpa [lifetime, treeHeight] using e.isLt
  rcases leaf_prov A g hz hbad e ends u hu hl' with h | hends'
  · exact (hhit h).elim
  -- The chains: each is honest from its digit, and its digit is at or above the reveal.
  have hch : ∀ i, σ.chainValue i = Id.run (chainValue (M := Id) g (.inl (e, i)) (x' i)) ∧
      z.2.1.reveal (.inl (e, i)) ≤ (x' i).val := fun i =>
    (chain_honest A g hz hbad (.inl (e, i)) (walkStep_bottom V P e i) (x' i) (σ.chainValue i)
      (ends i) (oRun_sequenceFin V _ ends hends i) (by rw [hends'])).resolve_left hhit
  have hsig : z.2.1.signedAt e = some x' := by
    refine reveal_eq_of_le (rv := fun i => z.2.1.reveal (.inl (e, i)))
      (valid_of_decodeDigest hdec) (fun x'' hx'' => ?_)
      (fun h i => by simp [RunState.reveal, h]) (fun x'' h i => by simp [RunState.reveal, h])
      fun i => (hch i).2
    obtain ⟨-, -, D'', -, -, -, hD'', -⟩ := reveal_consistent A g z hz e x'' hx''
    exact valid_of_decodeDigest hD''
  exact ⟨hsig, fun i => (hch i).1, fun level => hpath level⟩

/-- L7, top layer: a covered replay on the visible cache that reaches the public root forces `Hit`
or case E. -/
theorem top_layer_hit_or_honest (g : Table) :
    ∀ z ∈ support (run2 A g), ¬Run.bad z → ∀ b root part x topRoot,
      Covered (visibleCache g z.2.1) (topRecover (readParameter (M := Id) g) b root part) →
      replay (visibleCache g z.2.1) (topRecover (readParameter (M := Id) g) b root part) =
        some (x, topRoot) →
      topRoot = (publicKeyOfRest g.rest).root →
      Run.hit z ∨ HonestTop g z.2.1 b x part := by
  intro z hz hbad b root part x topRoot hcov hrep hroot
  by_cases hhit : Run.hit z
  · exact Or.inl hhit
  refine Or.inr ?_
  set V := visibleCache g z.2.1
  set P := readParameter (M := Id) g
  have ho := oRun_of_covered hcov
  rw [hrep] at ho
  unfold topRecover at ho
  rw [oRun_bind, Option.bind_eq_some_iff] at ho
  obtain ⟨D, hD, ho⟩ := ho
  rcases hdec : TargetSum.decodeDigest D with _ | x'
  · rw [hdec] at ho; cases ho
  rw [hdec] at ho
  simp only at ho
  rw [oRun_bind, Option.bind_eq_some_iff] at ho
  obtain ⟨ends, hends, ho⟩ := ho
  rw [oRun_bind, Option.bind_eq_some_iff] at ho
  obtain ⟨leaf, hleaf, ho⟩ := ho
  rw [oRun_bind, Option.bind_eq_some_iff] at ho
  obtain ⟨root', hroot', ho⟩ := ho
  rw [oRun_pure, Option.some.injEq, Option.some.injEq, Prod.mk.injEq] at ho
  obtain ⟨rfl, rfl⟩ := ho
  rcases climb_descent (dom := fun level j => .topMerkle level (Concrete.topNodeOfNat j))
      (Hv := fun k j => Id.run (topNodeValue (M := Id) g k (Concrete.topNodeOfNat j)))
      (fun level j l r => by rw [Concrete.topNodeHash_eq, oRun_tweakableHash])
      (fun level j l r u hu ht => topNode_prov A g hz hbad level j l r u hu ht) b.val leaf
      part.authPath root' hroot' (by
        rw [hroot]
        have hb : b.val / 2 ^ treeHeight = 0 :=
          Nat.div_eq_of_lt (by simpa [topLifetime, treeHeight] using b.isLt)
        simp only [hb]
        rfl) with h | ⟨hl, hpath⟩
  · exact (hhit h).elim
  rw [Concrete.topLeafHash_eq, oRun_tweakableHash, Option.map_eq_some_iff] at hleaf
  obtain ⟨u, hu, rfl⟩ := hleaf
  have hl' : truncateHash u = Id.run (topNodeValue (M := Id) g 0 b) := by
    rw [hl]; congr 2; ext; simp [Concrete.topNodeOfNat, topLifetime, treeHeight]
    simpa [topLifetime, treeHeight] using b.isLt
  rcases topLeaf_prov A g hz hbad b ends u hu hl' with h | hends'
  · exact (hhit h).elim
  have hch : ∀ i, part.chainValue i = Id.run (chainValue (M := Id) g (.inr (b, i)) (x' i)) ∧
      z.2.1.reveal (.inr (b, i)) ≤ (x' i).val := fun i =>
    (chain_honest A g hz hbad (.inr (b, i)) (walkStep_top V P b i) (x' i) (part.chainValue i)
      (ends i) (oRun_sequenceFin V _ ends hends i) (by rw [hends'])).resolve_left hhit
  have htop : z.2.1.topRevealed b = some x' := by
    refine reveal_eq_of_le (rv := fun i => z.2.1.reveal (.inr (b, i)))
      (valid_of_decodeDigest hdec) (fun x'' hx'' => ?_)
      (fun h i => by simp [RunState.reveal, h]) (fun x'' h i => by simp [RunState.reveal, h])
      fun i => (hch i).2
    obtain ⟨ρ, hρ⟩ := (provInv_run2 A g z hz).revealMono.topRevealed_eq b x'' hx''
    exact topSigned_valid hρ
  exact ⟨htop, fun i => (hch i).1, fun level => hpath level⟩

/-! ## The link: an accepted verification replays on the visible cache -/

section ClimbEq

variable {m : Type → Type} [Monad m] [HasQuery HashSpec m]

/-- One level of a climb: the node above `y` and its sibling, the side read off the leaf index. -/
def climbStep (P : PublicParameter) (layer : EthLib.Cryptography.Xmss.Layer) (e : Nat)
    (path : Fin treeHeight → Digest) (y : Digest) (level : Fin treeHeight) : m Digest :=
  if e / 2 ^ level.val % 2 = 0 then
    Concrete.nodeAt P layer ⟨level.val + 1, e / 2 ^ level.val / 2⟩ y (path level)
  else Concrete.nodeAt P layer ⟨level.val + 1, e / 2 ^ level.val / 2⟩ (path level) y

/-- EthLib's climb from level `k` along consecutive levels is a fold of `climbStep`. -/
theorem merkle_climb_eq_foldlM (P : PublicParameter) (layer : EthLib.Cryptography.Xmss.Layer)
    (e : Nat) (path : Fin treeHeight → Digest) :
    ∀ (ls : List (Fin treeHeight)) (k : Nat) (y : Digest),
      ls.map Fin.val = List.range' k ls.length →
      EthLib.Cryptography.Merkle.climb (Concrete.nodeAt (m := m) P layer) ⟨k, e / 2 ^ k⟩ y
          (ls.map path) =
        ls.foldlM (climbStep P layer e path) y
  | [], _, y, _ => rfl
  | i :: rest, k, y, h => by
    simp only [List.map_cons, List.length_cons, List.range'_succ, List.cons.injEq] at h
    obtain ⟨hi, hrest⟩ := h
    have hdiv : e / 2 ^ k / 2 = e / 2 ^ (k + 1) := by
      rw [Nat.div_div_eq_div_mul, pow_succ]
    simp only [List.map_cons, EthLib.Cryptography.Merkle.climb, List.foldlM_cons]
    have ih := merkle_climb_eq_foldlM P layer e path rest (k + 1)
    unfold climbStep
    rw [hi]
    simp only [EthLib.Cryptography.Merkle.ordered, EthLib.Cryptography.Merkle.Position.isLeft,
      EthLib.Cryptography.Merkle.Position.parent]
    by_cases hpar : e / 2 ^ k % 2 = 0
    · simp only [hpar, decide_true, ↓reduceIte]
      refine bind_congr fun parent => ?_
      rw [hdiv]
      exact ih parent hrest
    · simp only [hpar, decide_false, ↓reduceIte, Bool.false_eq_true]
      refine bind_congr fun parent => ?_
      rw [hdiv]
      exact ih parent hrest

/-- `nodeAt` reduces the node index modulo the layer's leaves. -/
theorem nodeAt_mod (P : PublicParameter) (layer : EthLib.Cryptography.Xmss.Layer) (k j : Nat)
    (l r : Digest) :
    Concrete.nodeAt (m := m) P layer ⟨k + 1, j % Concrete.layerLeaves layer⟩ l r =
      Concrete.nodeAt P layer ⟨k + 1, j⟩ l r := by
  simp only [Concrete.nodeAt, Nat.mod_mod]

/-- The bottom recovery's climb is the bottom layer's climb of `Concrete.verify`. -/
theorem climb_bottom_eq (P : PublicParameter) (e : Nat) (leaf : Digest)
    (path : Fin treeHeight → Digest) :
    climb (m := m) (fun level j l r => Concrete.nodeHash P level (Concrete.merkleNodeOfNat j) l r)
        e leaf path =
      EthLib.Cryptography.Merkle.climb (Concrete.nodeAt P .bottom) ⟨0, e⟩ leaf
        (List.ofFn path) := by
  have hfun : (fun y level =>
      let j := e / 2 ^ level.val
      if j % 2 = 0 then
        Concrete.nodeHash (m := m) P level (Concrete.merkleNodeOfNat (j / 2)) y (path level)
      else Concrete.nodeHash P level (Concrete.merkleNodeOfNat (j / 2)) (path level) y) =
      climbStep P .bottom e path := by
    funext y level
    simp only [climbStep, Concrete.nodeHash, Concrete.merkleNodeOfNat]
    have := nodeAt_mod (m := m) P .bottom level.val (e / 2 ^ level.val / 2)
    simp only [Concrete.layerLeaves] at this
    split <;> rw [this]
  unfold climb
  rw [hfun, List.ofFn_eq_map, ← merkle_climb_eq_foldlM P .bottom e path _ 0 leaf
    (by simp [List.range_eq_range'])]
  simp

/-- The top recovery's climb is the top layer's climb of `Concrete.verify`. -/
theorem climb_top_eq (P : PublicParameter) (b : Nat) (leaf : Digest)
    (path : Fin treeHeight → Digest) :
    climb (m := m) (fun level j l r => Concrete.topNodeHash P level (Concrete.topNodeOfNat j) l r)
        b leaf path =
      EthLib.Cryptography.Merkle.climb (Concrete.nodeAt P .top) ⟨0, b⟩ leaf (List.ofFn path) := by
  have hfun : (fun y level =>
      let j := b / 2 ^ level.val
      if j % 2 = 0 then
        Concrete.topNodeHash (m := m) P level (Concrete.topNodeOfNat (j / 2)) y (path level)
      else Concrete.topNodeHash P level (Concrete.topNodeOfNat (j / 2)) (path level) y) =
      climbStep P .top b path := by
    funext y level
    simp only [climbStep, Concrete.topNodeHash, Concrete.topNodeOfNat]
    have := nodeAt_mod (m := m) P .top level.val (b / 2 ^ level.val / 2)
    simp only [Concrete.layerLeaves] at this
    split <;> rw [this]
  unfold climb
  rw [hfun, List.ofFn_eq_map, ← merkle_climb_eq_foldlM P .top b path _ 0 leaf
    (by simp [List.range_eq_range'])]
  simp


/-- The verifier is the bottom layer's recovery, then the top layer's, then the root check. -/
theorem verify_eq_recover [LawfulMonad m] (pk : PublicKey) (e : LeafIndex) (msg : Message)
    (σ : Signature) :
    Concrete.verify (m := m) pk e msg σ = (do
      match ← bottomRecover pk.parameter e msg σ with
      | none => pure false
      | some (_, root) =>
        match ← topRecover pk.parameter (topKeyOf e) root σ.top with
        | none => pure false
        | some (_, topRoot) => pure (decide (topRoot = pk.root))) := by
  rw [Concrete.verify_eq]
  unfold bottomRecover
  simp only [bind_assoc]
  refine bind_congr fun digest => ?_
  cases TargetSum.decodeDigest digest with
  | none => simp
  | some x =>
    simp only [bind_assoc, pure_bind]
    refine bind_congr fun ends => ?_
    refine bind_congr fun leaf => ?_
    rw [Concrete.verifyAfterLeaf_eq, climb_bottom_eq]
    refine bind_congr fun root => ?_
    rw [Concrete.verifyTop_eq]
    unfold topRecover
    simp only [bind_assoc]
    refine bind_congr fun digest' => ?_
    cases TargetSum.decodeDigest digest' with
    | none => simp
    | some xt =>
      simp only [bind_assoc, pure_bind]
      refine bind_congr fun ends' => ?_
      refine bind_congr fun leaf' => ?_
      rw [climb_top_eq]

end ClimbEq
/-- From state `s` to `t`, every entry of the visible cache stays. -/
def VisMono (g : Table) (s t : RunState) : Prop :=
  ∀ x u, visibleCache g s x = some u → visibleCache g t x = some u

/-- The visible cache at an input: `c_A`, then keygen's answer at a slot that is not hidden. -/
theorem visibleCache_apply (g : Table) (s : RunState) (x : HashInput) :
    visibleCache g s x = (s.cache x).or
      (if ((chainSlot (readParameter (M := Id) g) x).any fun hv => s.hidden hv.1) then none
        else keygenCache g x) := rfl

/-- A hash step of `G2` at a table leaves its answer in the visible cache and keeps every entry
there: hiddenness does not change, and `c_A` grows only at a cold input that is a probe or not a
keygen input. -/
theorem hashStep_visible (g : Table) (x : HashInput) (s : RunState) :
    ∀ y ∈ support (simulateQ (tableAnswer g) ((hashStep true true x).run s)),
      visibleCache g y.2 x = some y.1 ∧ VisMono g s y.2 := by
  intro y hy
  obtain ⟨-, -, hsig, htop, -⟩ :=
    hashStep_fields true true x s y (support_simulateQ_subset _ _ hy)
  have hhid : ∀ h, y.2.hidden h = s.hidden h := fun h => by
    unfold RunState.hidden RunState.reveal
    rw [hsig, htop]
  have hk' : ∀ s' : RunState,
      simulateQ (tableAnswer g) (simulateQ (qread s') (keygenAnswer tabQuery x)) =
      pure (keygenCache g x) := fun s' => by
    rw [simulateQ_tableAnswer_qread_prog]
    exact simulateQ_keygenAnswer_pure g _ (fun _ => rfl) x
  simp only [hashStep, StateT.run, StateT.mk, simulateQ_bind] at hy
  erw [simulateQ_tableAnswer_qread, pure_bind] at hy
  -- Entries of `c_A` only grow, at `x` and only where it was empty.
  have mono_of : (y.2.cache = s.cache ∨ (s.cache x = none ∧ y.2.cache = s.cache.cacheQuery x y.1 ∧
      (keygenCache g x = none ∨
        ((chainSlot (readParameter (M := Id) g) x).any fun hv => s.hidden hv.1) = true))) →
      VisMono g s y.2 := by
    intro hc x' u' hx'
    rw [visibleCache_apply] at hx' ⊢
    simp only [hhid]
    rcases hc with hc | ⟨hx, hc, hk⟩
    · rw [hc]; exact hx'
    · rw [hc]
      by_cases e : x' = x
      · subst e
        rw [hx, Option.none_or] at hx'
        rcases hk with hk | hk
        · rw [hk] at hx'; split at hx' <;> cases hx'
        · rw [hk] at hx'; cases hx'
      · rw [QueryCache.cacheQuery_of_ne _ _ e]; exact hx'
  rcases hc : s.cache x with _ | u <;>
    rcases hp : Option.filter (fun hv => s.hidden hv.1)
      (chainSlot (g (Sum.inr RestCell.parameter)) x) with _ | ⟨h, v⟩
  · -- Cold and not a probe: keygen's answer, or a fresh write at a non-keygen input.
    simp [hc, hp, hk'] at hy
    rcases hkx : keygenCache g x with _ | w
    · simp [hkx, simulateQ_tableAnswer_sampleIn] at hy
      obtain ⟨u, -, rfl⟩ := hy
      refine ⟨by simp [visibleCache_apply], mono_of (Or.inr ⟨hc, rfl, Or.inl hkx⟩)⟩
    · simp [hkx] at hy
      subst hy
      refine ⟨?_, mono_of (Or.inl rfl)⟩
      have hany : ((chainSlot (readParameter (M := Id) g) x).any fun hv => s.hidden hv.1) =
          false := by
        change ((chainSlot (g (Sum.inr RestCell.parameter)) x).any fun hv => s.hidden hv.1) = false
        rcases hcs : chainSlot (g (Sum.inr RestCell.parameter)) x with _ | hv
        · rfl
        · rw [hcs] at hp
          simpa [Option.filter] using hp
      rw [visibleCache_apply]
      simp only [hhid, hc, hany, hkx]
      rfl
  · -- A cold probe: a fresh write.
    simp [hc, hp, simulateQ_tableAnswer_sampleIn] at hy
    obtain ⟨b, hb, u, -, rfl⟩ := hy
    refine ⟨by simp [visibleCache_apply], mono_of (Or.inr ⟨hc, rfl, Or.inr ?_⟩)⟩
    obtain ⟨hcs, hh⟩ := Option.filter_eq_some_iff.mp hp
    change ((chainSlot (g (Sum.inr RestCell.parameter)) x).any fun hv => s.hidden hv.1) = true
    rw [hcs]
    exact hh
  · simp [hc, hp] at hy
    subst hy
    exact ⟨by simp [visibleCache_apply, hc], mono_of (Or.inl rfl)⟩
  · simp [hc, hp] at hy
    subst hy
    exact ⟨by simp [visibleCache_apply, hc], mono_of (Or.inl rfl)⟩


/-- A single query of the cache's run. -/
theorem oRun_query (cache : QueryCache HashSpec) (x : HashInput) :
    oRun cache (liftM (HashSpec.query x) : OracleComp HashSpec HashOutput) = cache x := by
  simp [oRun]

theorem VisMono.refl (g : Table) (s : RunState) : VisMono g s s := fun _ _ h => h

theorem VisMono.trans {g : Table} {s t r : RunState} (h : VisMono g s t) (h' : VisMono g t r) :
    VisMono g s r := fun x u hx => h' x u (h x u hx)

/-- The hash handler of `G2` at a table, as a handler of the hash oracle alone. -/
noncomputable def hashAt (g : Table) : QueryImpl HashSpec (StateT RunState ProbComp) :=
  fun x => implAt true g (.inl (.inr x))

/-- A hash-only program lifted into `A'` runs through the hash handler alone. -/
theorem simulateQ_implAt_liftComp {α : Type} (g : Table) (oa : OracleComp HashSpec α) :
    simulateQ (implAt true g)
        (liftComp (liftM oa : OracleComp OracleWorld α) (OracleWorld + SigningSpec)) =
      simulateQ (hashAt g) oa := by
  induction oa using OracleComp.inductionOn with
  | pure a => rfl
  | query_bind x k ih =>
    rw [← liftComp_eq_liftM, liftComp_bind, liftComp_bind, simulateQ_bind, simulateQ_bind]
    simp only [liftComp_eq_liftM] at ih ⊢
    simp only [ih]
    refine congrArg (· >>= _) ?_
    rfl

/-- A hash-only program run by `G2`'s handler: each answer stays in the visible cache, so the
visible cache at any later state replays the program to the run's output. -/
theorem hashAt_run_visible (g : Table) {α : Type} (oa : OracleComp HashSpec α) :
    ∀ s, ∀ y ∈ support ((simulateQ (hashAt g) oa).run s),
      VisMono g s y.2 ∧ ∀ t, VisMono g y.2 t → oRun (visibleCache g t) oa = some y.1 := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro s y hy
    simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at hy
    subst hy
    exact ⟨VisMono.refl g s, fun t _ => oRun_pure _ _⟩
  | query_bind x k ih =>
    intro s y hy
    rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at hy
    obtain ⟨⟨u, s1⟩, h1, hy⟩ := hy
    obtain ⟨hvis, hm1⟩ := hashStep_visible g x s (u, s1) h1
    obtain ⟨hm2, hrun⟩ := ih u s1 y hy
    refine ⟨hm1.trans hm2, fun t ht => ?_⟩
    rw [oRun_bind, oRun_query, hm2.trans ht x u hvis, Option.bind_some]
    exact hrun t ht

/-- A replay that the cache's run completes is covered and agrees with it. -/
theorem covered_of_oRun {α : Type} {cache : QueryCache HashSpec} {oa : OracleComp HashSpec α}
    {a : α} (h : oRun cache oa = some a) : Covered cache oa ∧ replay cache oa = a := by
  induction oa using OracleComp.inductionOn with
  | pure a' =>
    obtain rfl := Option.some.inj h
    exact ⟨fun q hq => by simp [runLog_pure] at hq, rfl⟩
  | query_bind t k ih =>
    rw [oRun_bind, oRun_query, Option.bind_eq_some_iff] at h
    obtain ⟨u, hu, hk⟩ := h
    have hans : Concrete.replayHash cache t = u := by simp [Concrete.replayHash, hu]
    obtain ⟨hcov, hrep⟩ := ih u hk
    refine ⟨fun q hq => ?_, ?_⟩
    · rw [runLog_query_bind, hans] at hq
      rcases List.mem_cons.mp hq with rfl | hq
      · simp [hu]
      · exact hcov q hq
    · simp only [replay] at hrep ⊢
      rw [evalWithAnswerFn_bind, evalWithAnswerFn_liftM_query, hans]
      exact hrep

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
  intro z hz hv
  have hz' : (z.1, z.2.1) ∈ support
      ((simulateQ (implAt true g) (advPrime A (publicKeyOfRest g.rest))).run RunState.init) := by
    rw [← extendState_run_proj_eq (implAt true g) (ghostUpdate g) _ RunState.init Ghost.init]
    rw [support_map]
    exact ⟨z, hz, rfl⟩
  simp only [advPrime, simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hz'
  obtain ⟨⟨f, s1⟩, -, ⟨v, s2⟩, hver, hfin⟩ := hz'
  simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff, Prod.mk.injEq] at hfin
  obtain ⟨hz1, hz2⟩ := hfin
  obtain ⟨z1, z2⟩ := z
  dsimp only at hz1 hz2 hv ⊢
  subst hz1 hz2
  dsimp only at hv
  subst hv
  set pk := publicKeyOfRest g.rest
  have hP : pk.parameter = readParameter (M := Id) g := rfl
  change (true, z2.1) ∈ support ((simulateQ (implAt true g) (liftComp
    (liftM (Concrete.verify (m := OracleComp HashSpec) pk f.leafIndex f.message f.signature) :
      OracleComp OracleWorld Bool) (OracleWorld + SigningSpec))).run s1) at hver
  rw [simulateQ_implAt_liftComp] at hver
  have hrun := (hashAt_run_visible g _ s1 _ hver).2 z2.1 (VisMono.refl g z2.1)
  rw [verify_eq_recover, oRun_bind, Option.bind_eq_some_iff] at hrun
  obtain ⟨rb, hrb, hrun⟩ := hrun
  rcases rb with _ | ⟨x, root⟩
  · simp [oRun_pure] at hrun
  rw [oRun_bind, Option.bind_eq_some_iff] at hrun
  obtain ⟨rt, hrt, hrun⟩ := hrun
  rcases rt with _ | ⟨xt, topRoot⟩
  · simp [oRun_pure] at hrun
  simp only [oRun_pure, Option.some.injEq, decide_eq_true_eq] at hrun
  subst hrun
  obtain ⟨hcb, hrb'⟩ := covered_of_oRun hrb
  obtain ⟨hct, hrt'⟩ := covered_of_oRun hrt
  exact ⟨x, root, xt, hcb, hrb', hct, hrt'⟩

/-- L8: a clean win whose verification replays sets `Hit` or some `Sel_a`. -/
theorem hit_or_sel_of_verifierReplays (g : Table) :
    ∀ z ∈ support (run2 A g), ¬Run.bad z → Run.win z → VerifierReplays g z →
      Run.hit z ∨ ∃ a, Run.sel z a := by
  intro z hz hbad hwin hrep
  obtain ⟨x, root, xt, hcb, hrb, hct, hrt⟩ := hrep
  by_cases hhit : Run.hit z
  · exact Or.inl hhit
  set f := z.1.1
  set P := readParameter (M := Id) g
  set V := visibleCache g z.2.1
  set e := f.leafIndex
  set b := topKeyOf e
  have hinv := provInv_run2 A g z hz
  -- Top layer: the top part is honest, and its digest input is the selected top trial.
  obtain ⟨htop, htch, htpath⟩ :=
    (top_layer_hit_or_honest A g z hz hbad b root f.signature.top xt _ hct hrt rfl).resolve_left
      hhit
  obtain ⟨ρt, hρt⟩ := hinv.revealMono.topRevealed_eq b xt htop
  have hto := oRun_of_covered hct
  rw [hrt] at hto
  unfold topRecover at hto
  rw [Concrete.topEncodingHash_eq] at hto
  obtain ⟨ut, hut, hto⟩ := replay_digest hto
  have hdect : TargetSum.decodeDigest (truncateHash ut) = some xt := by
    rcases hd : TargetSum.decodeDigest (truncateHash ut) with _ | x'
    · rw [hd] at hto; cases hto
    · rw [hd] at hto
      simp only [oRun_bind, Option.bind_eq_some_iff, oRun_pure, Option.some.injEq,
        Prod.mk.injEq] at hto
      obtain ⟨_, _, _, _, _, _, rfl, -⟩ := hto
      rfl
  simp only [topSigned, Id.run_bind, Id.run_pure, Option.map_eq_some_iff] at hρt
  obtain ⟨⟨t, xt'⟩, hts, hρ⟩ := hρt
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hρ
  obtain ⟨ht, hdt, -⟩ := searchFrom_spec g b _ 0 t xt' hts
  have hD := decodeDigest_injective hdect hdt
  rcases visible_slot A g hz hbad (d := .topEncoding b) (fun a => by simp) hut (by
      simp only [slotTarget, Id.run_bind]
      rw [show Id.run (topSearch (M := Id) g b) = some (t, xt') from hts]
      simp only [ht, dite_true, hD]
      rfl) with h | ⟨pos, hpos, hh⟩
  · exact (hhit h).elim
  simp only [slotPos, show Id.run (topSearch (M := Id) g b) = some (t, xt') from hts, ht,
    dite_true, Option.some.injEq] at hpos
  subst hpos
  obtain ⟨hroot, hρ'⟩ := topEncodingPayload_inj (tweakableHashInput_inj hh).2
  -- Bottom layer: the bottom part is honest and `e` signed the forged codeword.
  obtain ⟨hsig, hbch, hbpath⟩ :=
    (bottom_layer_hit_or_honest A g z hz hbad e f.message f.signature x root hcb hrb
      hroot.symm).resolve_left hhit
  obtain ⟨m, ρ, D, ρt', xt'', hsel, hdD, hts', htop', hlog⟩ :=
    reveal_consistent A g z hz e x hsig
  rw [htop] at htop'
  obtain rfl := Option.some.inj htop'
  have hρt' : ρt' = f.signature.top.randomness := by
    simp only [topSigned, Id.run_bind, Id.run_pure, Option.map_eq_some_iff] at hts'
    obtain ⟨⟨t', x''⟩, hts'', he⟩ := hts'
    rw [show Id.run (topSearch (M := Id) g (topKeyOf e)) = some (t, xt') from hts] at hts''
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hts'')
    rw [← hρ']
    exact (Prod.mk.inj he).1.symm
  -- The bottom digest input is cached in `c_A`, with the selected digest.
  have hbo := oRun_of_covered hcb
  rw [hrb] at hbo
  unfold bottomRecover at hbo
  rw [Concrete.encodingHash_eq] at hbo
  obtain ⟨ud, hud, hbo⟩ := replay_digest hbo
  have hdecb : TargetSum.decodeDigest (truncateHash ud) = some x := by
    rcases hd : TargetSum.decodeDigest (truncateHash ud) with _ | x'
    · rw [hd] at hbo; cases hbo
    · rw [hd] at hbo
      simp only [oRun_bind, Option.bind_eq_some_iff, oRun_pure, Option.some.injEq,
        Prod.mk.injEq] at hbo
      obtain ⟨_, _, _, _, _, _, rfl, -⟩ := hbo
      rfl
  have hDu : D = truncateHash ud := decodeDigest_injective hdD hdecb
  set w : Message × Randomness := (f.message, f.signature.randomness)
  have hzD : tweakableHashInput P (.encoding e)
      (Concrete.encodingPayload f.message f.signature.randomness) = encodingInput P e w := rfl
  rw [hzD] at hud
  have hcache : z.2.1.cache (encodingInput P e w) = some ud := by
    change (z.2.1.cache (encodingInput P e w)).or
      (if ((chainSlot P (encodingInput P e w)).any fun hv => z.2.1.hidden hv.1) then none
        else keygenCache g (encodingInput P e w)) = some ud at hud
    have hk : keygenCache g (encodingInput P e w) = none := keygenAnswer_encodingInput g e w
    rw [hk, ite_self] at hud
    rcases hc : z.2.1.cache (encodingInput P e w) with _ | u'
    · rw [hc] at hud; cases hud
    · rw [hc] at hud; exact hud
  by_cases hcell : w = (m, ρ)
  · -- The forgery is the logged signature: `Contains` holds, so it does not win.
    exfalso
    obtain ⟨hm', hρ⟩ := Prod.mk.inj hcell
    have hσ : f.signature = Id.run (buildSig (M := Id) g e ρ x ρt' (t, xt').2) := by
      rw [buildSig_eq]
      exact signature_eq hρ hbch hbpath hρt'.symm htch htpath
    simp only [Run.win, winOf, Bool.and_eq_true, decide_eq_true_eq] at hwin
    refine hwin.1.2 ⟨_, hlog, ?_, by rw [hσ]⟩
    change SignRequest.mk e m = SignRequest.mk f.leafIndex f.message
    rw [← hm']
  · -- Another cell has the selected digest: it is in `e`'s snapshot, so `Sel_e` holds.
    have htgt : targetAt g z.2.1 (encodingInput P e w) = (z.2.1.sel e).map Prod.snd :=
      targetAt_encodingInput g z.2.1 e w
    rcases hinv.provenance (encodingInput P e w) ud hcache (truncateHash ud)
        (by rw [htgt, hsel, hDu]; rfl) rfl with
      h | ⟨a, cell, hc, hprov⟩
    · exact (hhit h).elim
    have hce := encodingCell_spec hc
    obtain ⟨hd, hp⟩ := tweakableHashInput_inj hce
    cases hd
    obtain rfl : cell = w := Concrete.encodingPayload_injective (a₁ := cell) (a₂ := w) hp.symm
    rcases hprov with hsnap | hsel'
    · rcases hs : z.2.1.snap e with _ | sl
      · rw [hs] at hsnap; cases hsnap
      rw [hs, Option.bind_some] at hsnap
      obtain ⟨yv, hyv⟩ := Option.isSome_iff_exists.mp hsnap
      obtain ⟨hc', hp'⟩ := hinv.snap e sl hs _ yv hyv
      rw [hcache] at hc'
      obtain rfl := Option.some.inj hc'
      refine Or.inr ⟨e, hp' _ hsel hcell ?_⟩
      rw [hDu]
    · rw [hsel] at hsel'
      exact (hcell (Option.some.inj hsel').symm).elim

end Layers

end XmssSecurity.Fresh
