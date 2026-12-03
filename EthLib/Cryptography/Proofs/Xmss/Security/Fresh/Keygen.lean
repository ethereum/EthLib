module

public import EthLib.Cryptography.Proofs.Xmss.Security.Fresh.Lemmas
import EthLib.Cryptography.Proofs.Xmss.Security.XmssSecurity.Proof.StatementLemmas
import EthLib.Cryptography.Proofs.Xmss.Security.XmssSecurity.Translate
import EthLib.Cryptography.Proofs.Xmss.Security.XmssSecurity.HashOracle
import VCVio.OracleComp.QueryTracking.RandomOracle.EagerTable
import VCVio.OracleComp.Constructions.SampleableType.Measure

/-!
# Fresh leanXMSS proof: key generation is the eager honest table (L3)

Key generation under the lazy random oracle from the empty cache has the law of one uniform table.

Its output is the table's root and top searches.

Its log holds the table's honest inputs, and its cache is `keygenCache`.

So `G0'` is `G1` (`G0_true_eq_G1`).

The route:

* keygen queries each position at most once on every path (`keygen_fresh`);
* so every query gets a fresh draw, on byte inputs and on positions (`keygen_run_eq_relabel`);
* the position oracle is one eager table, by VCVio's lazy-eager lemma (`relabel_run_eq_eager`);
* at a table, the eager run is the table's graph (`keygen_output_eq`);
* its log records `keygenCache` (`hashCacheOfLog_eq_keygenCache`);
* coins and answers make a table (`coins_answers_bijective`);
* so keygen's draws are one uniform table (`samples_tableOf`).

A position is read from an input's slot and a trial's counter, never from the answers.
-/

@[expose] public section

open OracleComp OracleSpec ENNReal

namespace XmssSecurity.Fresh

/-! ## L3: keygen is the eager honest table -/

/-- The relabelling of keygen's byte inputs to positions. -/
noncomputable def relabel (κ : Coins) :
    QueryImpl HashSpec (OracleComp (Pos →ₒ HashOutput)) where
  toFun x := liftM ((Pos →ₒ HashOutput).query (posOf κ x))

/-- The answers of keygen under a table of answers, through the relabelling. -/
noncomputable def eagerAnswer (κ : Coins) (T : Pos → HashOutput) : QueryImpl HashSpec Id where
  toFun x := T (posOf κ x)

/-! ## Fresh keys and visited keys -/

section KeyFacts

variable {ι κ' : Type} {spec : OracleSpec ι} {key : ι → Option κ'}

/-- A query and its continuation are fresh when the query's key is available.

Each continuation must then be fresh on the keys left. -/
theorem _root_.OracleComp.freshKeyQueries_query_bind_iff {α : Type} {A : Set κ'} {q : ι}
    {next : spec q → OracleComp spec α} :
    FreshKeyQueries key A (liftM (spec.query q) >>= next) ↔
      (∀ c ∈ key q, c ∈ A) ∧ ∀ x, FreshKeyQueries key
        (match key q with | some c => A \ {c} | none => A) (next x) := Iff.rfl

/-- After a query with no key, each continuation of a fresh program is fresh on the same keys. -/
theorem _root_.OracleComp.FreshKeyQueries.of_query_bind_none {α : Type} {A : Set κ'} {q : ι}
    {next : spec q → OracleComp spec α} (hq : key q = none)
    (h : FreshKeyQueries key A (liftM (spec.query q) >>= next)) (x : spec q) :
    FreshKeyQueries key A (next x) := by
  have h' := (freshKeyQueries_query_bind_iff.1 h).2 x
  simp only [hq] at h'
  exact h'

/-- A fresh program's query with key `c` finds `c` available.

Each continuation is then fresh without `c`. -/
theorem _root_.OracleComp.FreshKeyQueries.of_query_bind_some {α : Type} {A : Set κ'} {q : ι}
    {c : κ'} {next : spec q → OracleComp spec α} (hq : key q = some c)
    (h : FreshKeyQueries key A (liftM (spec.query q) >>= next)) :
    c ∈ A ∧ ∀ x, FreshKeyQueries key (A \ {c}) (next x) := by
  have h' := freshKeyQueries_query_bind_iff.1 h
  simp only [hq] at h'
  exact ⟨h'.1 c rfl, h'.2⟩

/-- More available keys keep a program fresh. -/
theorem _root_.OracleComp.FreshKeyQueries.mono_set {α : Type} {A B : Set κ'}
    {oa : OracleComp spec α} (h : FreshKeyQueries key A oa) (hAB : A ⊆ B) :
    FreshKeyQueries key B oa := by
  induction oa using OracleComp.inductionOn generalizing A B with
  | pure x => exact FreshKeyQueries.pure _ _ x
  | query_bind t k ih =>
    rcases hk : key t with _ | c
    · exact FreshKeyQueries.query_bind hk fun u =>
        ih u (FreshKeyQueries.of_query_bind_none hk h u) hAB
    · obtain ⟨hc, hn⟩ := FreshKeyQueries.of_query_bind_some hk h
      exact FreshKeyQueries.key_bind hk (hAB hc) fun u => ih u (hn u)
        (Set.sdiff_subset_sdiff_left hAB)

/-- Two programs fresh on disjoint key sets, in sequence, are fresh on the union. -/
theorem _root_.OracleComp.FreshKeyQueries.bind_union {α β : Type} {A₁ A₂ : Set κ'}
    {oa : OracleComp spec α} {f : α → OracleComp spec β} (h : FreshKeyQueries key A₁ oa)
    (hf : ∀ x, FreshKeyQueries key A₂ (f x)) (hd : Disjoint A₁ A₂) :
    FreshKeyQueries key (A₁ ∪ A₂) (oa >>= f) := by
  induction oa using OracleComp.inductionOn generalizing A₁ with
  | pure x => simpa using FreshKeyQueries.mono_set (hf x) Set.subset_union_right
  | query_bind t k ih =>
    rw [bind_assoc]
    rcases hk : key t with _ | c
    · exact FreshKeyQueries.query_bind hk fun u =>
        ih u (FreshKeyQueries.of_query_bind_none hk h u) hd
    · obtain ⟨hc, hn⟩ := FreshKeyQueries.of_query_bind_some hk h
      refine FreshKeyQueries.key_bind hk (Or.inl hc) fun u => ?_
      have hc₂ : c ∉ A₂ := Set.disjoint_left.1 hd hc
      rw [Set.union_sdiff_distrib, Set.sdiff_singleton_eq_self hc₂]
      exact ih u (hn u) (hd.mono_left Set.sdiff_subset)

/-- The program visits every key of `S` when its queries are answered by `ans`. -/
def Visits {α : Type} (ans : QueryImpl spec Id) (k : ι → κ') (S : Set κ')
    (oa : OracleComp spec α) : Prop :=
  ∀ p ∈ S, ∃ e ∈ runLog ans oa, k e.1 = p

namespace Visits

variable {ans : QueryImpl spec Id} {k : ι → κ'}

/-- A program that visits `S` still visits `S` with a continuation after it. -/
theorem bind_left {α β : Type} {S : Set κ'} {oa : OracleComp spec α}
    {f : α → OracleComp spec β} (h : Visits ans k S oa) : Visits ans k S (oa >>= f) := by
  intro p hp
  obtain ⟨e, he, rfl⟩ := h p hp
  exact ⟨e, by rw [runLog_bind]; exact List.mem_append_left _ he, rfl⟩

/-- A continuation that visits `S` on the program's answered value makes the sequence visit `S`.
-/
theorem bind_right {α β : Type} {S : Set κ'} {oa : OracleComp spec α}
    {f : α → OracleComp spec β} (h : Visits ans k S (f (evalWithAnswerFn ans oa))) :
    Visits ans k S (oa >>= f) := by
  intro p hp
  obtain ⟨e, he, rfl⟩ := h p hp
  exact ⟨e, by rw [runLog_bind]; exact List.mem_append_right _ he, rfl⟩

/-- A program that visits `S` and visits `T` visits their union. -/
theorem union {α : Type} {S T : Set κ'} {oa : OracleComp spec α} (hS : Visits ans k S oa)
    (hT : Visits ans k T oa) : Visits ans k (S ∪ T) oa := by
  rintro p (hp | hp)
  exacts [hS p hp, hT p hp]

/-- Every program visits the empty set. -/
theorem empty {α : Type} (oa : OracleComp spec α) : Visits ans k ∅ oa := fun _ hp => hp.elim

end Visits

end KeyFacts

/-! ## The position of a keygen input -/

/-- The position key of an input under coins: the relabelling's selector. -/
noncomputable abbrev posKey (κ : Coins) (x : HashInput) : Option Pos := some (posOf κ x)

/-- An input in the slot of chain step `(c, mu)` has that step as its position. -/
theorem posOf_tweakable_chain (κ : Coins) (c : ChainId) (μ : ChainStep) (p : HashInput) :
    posOf κ (tweakableHashInput κ.parameter (c.domain μ) p) = .chain c μ := by
  unfold posOf
  rw [parse_tweakable]
  rcases c with ⟨e, i⟩ | ⟨b, i⟩ <;> rfl

/-- An input in the slot of an off-chain position other than a trial has that position. -/
theorem posOf_tweakable_off (κ : Coins) (q : OffPos) (hq : ∀ b c, q ≠ .trial b c)
    (p : HashInput) :
    posOf κ (tweakableHashInput κ.parameter (Pos.off q).slot p) = .off q := by
  unfold posOf
  rw [parse_tweakable]
  rcases q with e | ⟨level, j⟩ | b | ⟨level, j⟩ | ⟨b, c⟩
  · rfl
  · rfl
  · rfl
  · rfl
  · exact (hq b c rfl).elim

/-- A trial counter below the cap survives the randomizer arithmetic. -/
theorem trial_toNat (base : Randomness) (c : Nat) (hc : c < signingAttemptLimit) :
    ((base + BitVec.ofNat randomnessBits c) - base).toNat = c := by
  have hlim : signingAttemptLimit ≤ 2 ^ randomnessBits := by
    unfold signingAttemptLimit randomnessBits
    exact Nat.pow_le_pow_right (by norm_num) (by norm_num)
  rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (hc.trans_le hlim)]

/-- The encoding input of top key `b` at `R0top[b] + c`, with `c` below the cap, is at trial `c`.
-/
theorem posOf_tweakable_trial (κ : Coins) (b : TopIndex) (r : Digest) (c : Nat)
    (hc : c < signingAttemptLimit) :
    posOf κ (tweakableHashInput κ.parameter (.topEncoding b)
      (Concrete.topEncodingPayload r (κ.topBase b + BitVec.ofNat randomnessBits c))) =
        .off (.trial b ⟨c, hc⟩) := by
  unfold posOf
  rw [parse_tweakable]
  dsimp only
  split
  · rename_i h
    have hρ : h.choose_spec.choose = κ.topBase b + BitVec.ofNat randomnessBits c :=
      (topEncodingPayload_inj h.choose_spec.choose_spec).2.symm
    simp only [hρ, trial_toNat _ _ hc, hc, dite_true]
  · rename_i h
    exact (h ⟨r, _, rfl⟩).elim

/-! ## Families and single hashes -/

section Sequence

variable {ι κ' : Type} {spec : OracleSpec ι} {key : ι → Option κ'}

/-- A union over `Fin (n + 1)` is the member at `0` and the union of the rest. -/
theorem iUnion_fin_succ {n : Nat} (S : Fin (n + 1) → Set κ') :
    (⋃ i, S i) = S 0 ∪ ⋃ i : Fin n, S i.succ := by
  ext p
  simp only [Set.mem_iUnion, Set.mem_union, Fin.exists_fin_succ]

/-- A family run in order is fresh on the union of disjoint key sets of its members. -/
theorem freshKeyQueries_sequenceFin {α : Type} :
    ∀ {n : Nat} (f : Fin n → OracleComp spec α) (S : Fin n → Set κ'),
      (∀ i, FreshKeyQueries key (S i) (f i)) → Pairwise (Function.onFun Disjoint S) →
        FreshKeyQueries key (⋃ i, S i) (EthLib.Cryptography.HashSig.sequenceFin f)
  | 0, _, _, _, _ => FreshKeyQueries.pure _ _ _
  | n + 1, f, S, hf, hd => by
    unfold EthLib.Cryptography.HashSig.sequenceFin
    rw [iUnion_fin_succ]
    refine FreshKeyQueries.bind_union (hf 0) (fun _ => FreshKeyQueries.bind_right
      (freshKeyQueries_sequenceFin (fun i => f i.succ) (fun i => S i.succ) (fun i => hf i.succ)
        fun i j hij => hd (fun h => hij (Fin.succ_injective _ h)))
      fun _ => allQueriesSatisfy_pure _ _) ?_
    exact Set.disjoint_iUnion_right.2 fun i => hd (Fin.succ_ne_zero i).symm

/-- A family run in order visits what its members visit. -/
theorem visits_sequenceFin {α : Type} (ans : QueryImpl spec Id) (k : ι → κ') :
    ∀ {n : Nat} (f : Fin n → OracleComp spec α) (S : Fin n → Set κ'),
      (∀ i, Visits ans k (S i) (f i)) →
        Visits ans k (⋃ i, S i) (EthLib.Cryptography.HashSig.sequenceFin f)
  | 0, _, _, _ => fun _ hp => by simp at hp
  | n + 1, f, S, hf => by
    unfold EthLib.Cryptography.HashSig.sequenceFin
    rw [iUnion_fin_succ]
    exact (hf 0).bind_left.union (Visits.bind_right (Visits.bind_left
      (visits_sequenceFin ans k (fun i => f i.succ) (fun i => S i.succ) fun i => hf i.succ)))

end Sequence

/-- A tweakable hash is one hash query, truncated. -/
theorem tweakableHash_query (P : PublicParameter) (d : HashDomain) (p : HashInput) :
    (Concrete.tweakableHash P d p : OracleComp HashSpec Digest) =
      liftM (HashSpec.query (tweakableHashInput P d p)) >>= fun u => pure (truncateHash u) := rfl

/-- One hash is fresh on its position. -/
theorem freshKeyQueries_tweakableHash (κ : Coins) (d : HashDomain) (p : HashInput) {pos : Pos}
    (h : posOf κ (tweakableHashInput κ.parameter d p) = pos) :
    FreshKeyQueries (posKey κ) {pos}
      (Concrete.tweakableHash κ.parameter d p : OracleComp HashSpec Digest) := by
  rw [tweakableHash_query]
  exact FreshKeyQueries.key_bind (congrArg some h) rfl fun _ => FreshKeyQueries.pure _ _ _

/-- One hash visits its position. -/
theorem visits_tweakableHash (κ : Coins) (ans : QueryImpl HashSpec Id) (d : HashDomain)
    (p : HashInput) {pos : Pos} (h : posOf κ (tweakableHashInput κ.parameter d p) = pos) :
    Visits ans (posOf κ) {pos}
      (Concrete.tweakableHash κ.parameter d p : OracleComp HashSpec Digest) := by
  rintro _ rfl
  rw [tweakableHash_query, runLog_query_bind]
  exact ⟨_, List.mem_cons_self, h⟩

/-! ## Chain walks -/

/-- A chain walk unfolds into hashes at its chain's slots, as both layers' walks do. -/
def WalkEq (P : PublicParameter) (c : ChainId)
    (W : Nat → Nat → Digest → OracleComp HashSpec Digest) : Prop :=
  (∀ pos v, W pos 0 v = pure v) ∧ ∀ pos k v, W pos (k + 1) v = W pos k v >>= fun prev =>
    if h : pos + k < chainLength - 1 then
      Concrete.tweakableHash P (c.domain ⟨pos + k, h⟩) (Concrete.digestBytes prev)
    else pure 0

/-- A bottom chain walk unfolds into hashes at its chain's slots. -/
theorem walkEq_bottom (P : PublicParameter) (e : LeafIndex) (i : ChainIndex) :
    WalkEq P (.inl (e, i)) (Concrete.chainWalk (m := OracleComp HashSpec) P e i) := by
  refine ⟨fun _ _ => rfl, fun pos k v => ?_⟩
  rw [Concrete.chainWalk]
  congr 1
  funext prev
  split
  · rw [Concrete.chainHash_eq]
    rfl
  · rfl

/-- A top chain walk unfolds into hashes at its chain's slots. -/
theorem walkEq_top (P : PublicParameter) (b : TopIndex) (i : ChainIndex) :
    WalkEq P (.inr (b, i)) (Concrete.topChainWalk (m := OracleComp HashSpec) P b i) := by
  refine ⟨fun _ _ => rfl, fun pos k v => ?_⟩
  rw [Concrete.topChainWalk]
  congr 1
  funext prev
  split
  · rw [Concrete.topChainHash_eq]
    rfl
  · rfl

/-- The first `k` steps of chain `c`. -/
def chainSet (c : ChainId) (k : Nat) : Set Pos := {p | ∃ μ : ChainStep, μ.val < k ∧ p = .chain c μ}

/-- The first `k + 1` steps of a chain are its first `k` steps and step `k`. -/
theorem chainSet_succ (c : ChainId) (k : Nat) (hk : 0 + k < chainLength - 1) :
    chainSet c (k + 1) = chainSet c k ∪ {.chain c ⟨0 + k, hk⟩} := by
  ext p
  simp only [chainSet, Set.mem_union, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨μ, hμ, rfl⟩
    by_cases h : μ.val < k
    · exact Or.inl ⟨μ, h, rfl⟩
    · exact Or.inr (congrArg _ (Fin.ext (by simp only; omega)))
  · rintro (⟨μ, hμ, rfl⟩ | rfl)
    · exact ⟨μ, by omega, rfl⟩
    · exact ⟨_, by simp, rfl⟩

/-- Step `k` of a chain is not among its first `k` steps. -/
theorem chain_not_mem_chainSet (c : ChainId) (k : Nat) (hk : 0 + k < chainLength - 1) :
    Disjoint (chainSet c k) {.chain c ⟨0 + k, hk⟩} := by
  refine Set.disjoint_singleton_right.2 ?_
  rintro ⟨μ, hμ, h⟩
  have := congrArg Fin.val (Pos.chain.inj h).2
  simp only at this
  omega

/-- The first `k` steps of a chain walk from its start are fresh on those steps. -/
theorem freshKeyQueries_walk (κ : Coins) {c : ChainId}
    {W : Nat → Nat → Digest → OracleComp HashSpec Digest} (hW : WalkEq κ.parameter c W) :
    ∀ k, k ≤ chainLength - 1 → ∀ v, FreshKeyQueries (posKey κ) (chainSet c k) (W 0 k v)
  | 0, _, v => by
    rw [hW.1]
    exact FreshKeyQueries.pure _ _ _
  | k + 1, hk, v => by
    have hlt : 0 + k < chainLength - 1 := by omega
    rw [hW.2, chainSet_succ c k hlt]
    refine FreshKeyQueries.bind_union (freshKeyQueries_walk κ hW k (by omega) v) (fun prev => ?_)
      (chain_not_mem_chainSet c k hlt)
    rw [dite_eq_left_of_eq_true (eq_true hlt)]
    exact freshKeyQueries_tweakableHash κ _ _ (posOf_tweakable_chain κ c _ _)

/-- The first `k` steps of a chain walk from its start visit those steps. -/
theorem visits_walk (κ : Coins) (ans : QueryImpl HashSpec Id) {c : ChainId}
    {W : Nat → Nat → Digest → OracleComp HashSpec Digest} (hW : WalkEq κ.parameter c W) :
    ∀ k, k ≤ chainLength - 1 → ∀ v, Visits ans (posOf κ) (chainSet c k) (W 0 k v)
  | 0, _, v => fun _ ⟨μ, hμ, _⟩ => (Nat.not_lt_zero _ hμ).elim
  | k + 1, hk, v => by
    have hlt : 0 + k < chainLength - 1 := by omega
    rw [hW.2, chainSet_succ c k hlt]
    refine (visits_walk κ ans hW k (by omega) v).bind_left.union (Visits.bind_right ?_)
    rw [dite_eq_left_of_eq_true (eq_true hlt)]
    exact visits_tweakableHash κ ans _ _ (posOf_tweakable_chain κ c _ _)

/-! ## Merkle trees

Both layers' trees, as one shape: a node of height `h` hashes its two subtrees. -/

/-- A Merkle tree of keygen, read through the positions of its inputs. -/
structure TreeShape (κ : Coins) where
  /-- The number of leaves. -/
  N : Nat
  /-- The node computation at a height and an index. -/
  T : Nat → Fin N → OracleComp HashSpec Digest
  /-- The left (`false`) or right (`true`) child of a node. -/
  child : Fin N → Bool → Fin N
  /-- The positions a leaf's computation queries. -/
  leafSet : Fin N → Set Pos
  /-- The position of an inner node at a level. -/
  nodePos : MerkleLevel → Fin N → Pos
  /-- The hash domain of an inner node at a level. -/
  dom : MerkleLevel → Fin N → HashDomain
  /-- The children of node `j` are `2j` and `2j + 1`, modulo `N`. -/
  child_val : ∀ j b, (child j b).val = (2 * j.val + if b then 1 else 0) % N
  /-- A node one level up hashes its two children. -/
  T_succ : ∀ h (hh : h < treeHeight) j, T (h + 1) j = T h (child j false) >>= fun l =>
    T h (child j true) >>= fun r =>
      Concrete.tweakableHash κ.parameter (dom ⟨h, hh⟩ j) (Concrete.nodePayload l r)
  /-- An input in a node's domain lies at that node's position. -/
  posOf_dom : ∀ l j p, posOf κ (tweakableHashInput κ.parameter (dom l j) p) = nodePos l j
  /-- Distinct leaves query disjoint positions. -/
  leaf_disjoint : Pairwise (Function.onFun Disjoint leafSet)
  /-- No node position is a leaf position. -/
  node_not_leaf : ∀ l j e, nodePos l j ∉ leafSet e
  /-- Node positions determine their level and index. -/
  nodePos_inj : ∀ l j l' j', nodePos l j = nodePos l' j' → l = l' ∧ j = j'

namespace TreeShape

variable {κ : Coins} (t : TreeShape κ)

/-- The positions below node `j` at height `h`. -/
def Under (h : Nat) (j : Fin t.N) : Set Pos :=
  {p | (∃ e : Fin t.N, e.val / 2 ^ h = j.val ∧ p ∈ t.leafSet e) ∨
    ∃ (l : MerkleLevel) (j' : Fin t.N), l.val < h ∧ j'.val / 2 ^ (h - (l.val + 1)) = j.val ∧
      p = t.nodePos l j'}

/-- Dividing by `2^(a + 1)` is dividing by `2^a`, then by `2`. -/
theorem div_pow_succ (x a : Nat) : x / 2 ^ (a + 1) = x / 2 ^ a / 2 := by
  rw [pow_succ, Nat.div_div_eq_div_mul]

/-- Let the subtree of height `h + 1` at node `j` fit.

Then a child of `j` is `2j` or `2j + 1`, and its subtree of height `h` fits. -/
theorem child_val_lt {h : Nat} {j : Fin t.N} (hj : 2 ^ (h + 1) * (j.val + 1) ≤ t.N) (b : Bool) :
    (t.child j b).val = 2 * j.val + (if b then 1 else 0) ∧
      2 ^ h * ((t.child j b).val + 1) ≤ t.N := by
  have h2 : 2 ^ (h + 1) * (j.val + 1) = 2 ^ h * (2 * j.val + 2) := by rw [pow_succ]; ring
  have hpos : 1 ≤ 2 ^ h := Nat.one_le_two_pow
  have hb : (if b then 1 else 0) ≤ 1 := by split <;> omega
  have hlt : 2 * j.val + (if b then 1 else 0) < t.N := by nlinarith
  have hv : (t.child j b).val = 2 * j.val + (if b then 1 else 0) := by
    rw [t.child_val, Nat.mod_eq_of_lt hlt]
  refine ⟨hv, ?_⟩
  rw [hv]
  calc 2 ^ h * (2 * j.val + (if b then 1 else 0) + 1) ≤ 2 ^ h * (2 * j.val + 2) :=
        Nat.mul_le_mul_left _ (by omega)
    _ ≤ t.N := h2 ▸ hj

/-- The positions below a node one level up: those below its two children, and the node itself.
-/
theorem under_succ {h : Nat} (hh : h < treeHeight) {j : Fin t.N}
    (hj : 2 ^ (h + 1) * (j.val + 1) ≤ t.N) :
    t.Under (h + 1) j = t.Under h (t.child j false) ∪
      (t.Under h (t.child j true) ∪ {t.nodePos ⟨h, hh⟩ j}) := by
  have h0 := (t.child_val_lt hj false).1
  have h1 := (t.child_val_lt hj true).1
  simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at h0 h1
  ext p
  simp only [Under, Set.mem_union, Set.mem_ofPred_eq, Set.mem_singleton_iff, h0, h1]
  constructor
  · rintro (⟨e, he, hp⟩ | ⟨l, j', hl, hj', rfl⟩)
    · rw [div_pow_succ] at he
      have : e.val / 2 ^ h = 2 * j.val ∨ e.val / 2 ^ h = 2 * j.val + 1 := by omega
      rcases this with h' | h'
      · exact Or.inl (Or.inl ⟨e, h', hp⟩)
      · exact Or.inr (Or.inl (Or.inl ⟨e, h', hp⟩))
    · by_cases hlh : l.val < h
      · rw [show h + 1 - (l.val + 1) = h - (l.val + 1) + 1 by omega, div_pow_succ] at hj'
        have : j'.val / 2 ^ (h - (l.val + 1)) = 2 * j.val ∨
            j'.val / 2 ^ (h - (l.val + 1)) = 2 * j.val + 1 := by omega
        rcases this with h' | h'
        · exact Or.inl (Or.inr ⟨l, j', hlh, h', rfl⟩)
        · exact Or.inr (Or.inl (Or.inr ⟨l, j', hlh, h', rfl⟩))
      · have hl' : l = ⟨h, hh⟩ := Fin.ext (by simp only; omega)
        rw [show h + 1 - (l.val + 1) = 0 by omega, pow_zero, Nat.div_one] at hj'
        subst hl'
        exact Or.inr (Or.inr (by rw [Fin.ext hj']))
  · rintro ((⟨e, he, hp⟩ | ⟨l, j', hl, hj', rfl⟩) | ((⟨e, he, hp⟩ | ⟨l, j', hl, hj', rfl⟩) | rfl))
    · exact Or.inl ⟨e, by rw [div_pow_succ, he]; omega, hp⟩
    · refine Or.inr ⟨l, j', by omega, ?_, rfl⟩
      rw [show h + 1 - (l.val + 1) = h - (l.val + 1) + 1 by omega, div_pow_succ, hj']
      omega
    · exact Or.inl ⟨e, by rw [div_pow_succ, he]; omega, hp⟩
    · refine Or.inr ⟨l, j', by omega, ?_, rfl⟩
      rw [show h + 1 - (l.val + 1) = h - (l.val + 1) + 1 by omega, div_pow_succ, hj']
      omega
    · exact Or.inr ⟨⟨h, hh⟩, j, by simp, by simp, rfl⟩

/-- Distinct nodes at one height have disjoint positions below them. -/
theorem disjoint_under {h : Nat} {j j' : Fin t.N} (hne : j ≠ j') :
    Disjoint (t.Under h j) (t.Under h j') := by
  rw [Set.disjoint_left]
  rintro p (⟨e, he, hp⟩ | ⟨l, i, hl, hi, rfl⟩) (⟨e', he', hp'⟩ | ⟨l', i', hl', hi', hq⟩)
  · have hee : e ≠ e' := fun h' => hne (Fin.ext (by rw [← he, ← he', h']))
    exact Set.disjoint_left.1 (t.leaf_disjoint hee) hp hp'
  · exact t.node_not_leaf _ _ _ (hq ▸ hp)
  · exact t.node_not_leaf _ _ _ hp'
  · obtain ⟨rfl, rfl⟩ := t.nodePos_inj _ _ _ _ hq
    exact hne (Fin.ext (by rw [← hi, ← hi']))

/-- A node at level `h` is not below any node at height `h`. -/
theorem node_not_mem_under {h : Nat} (hh : h < treeHeight) (j : Fin t.N) (j' : Fin t.N) :
    t.nodePos ⟨h, hh⟩ j ∉ t.Under h j' := by
  rintro (⟨e, -, hp⟩ | ⟨l, i, hl, -, hq⟩)
  · exact t.node_not_leaf _ _ _ hp
  · have := congrArg Fin.val (t.nodePos_inj _ _ _ _ hq).1
    simp only at this
    omega

/-- Let each leaf be fresh on its positions.

Then each node whose subtree fits is fresh on the positions below it. -/
theorem freshKeyQueries_T (hleaf : ∀ j, FreshKeyQueries (posKey κ) (t.leafSet j) (t.T 0 j)) :
    ∀ h, h ≤ treeHeight → ∀ j : Fin t.N, 2 ^ h * (j.val + 1) ≤ t.N →
      FreshKeyQueries (posKey κ) (t.Under h j) (t.T h j)
  | 0, _, j, _ => by
    refine FreshKeyQueries.mono_set (hleaf j) ?_
    intro p hp
    exact Or.inl ⟨j, by simp, hp⟩
  | h + 1, hh, j, hj => by
    have hlt : h < treeHeight := by omega
    rw [t.T_succ h hlt, t.under_succ hlt hj]
    refine FreshKeyQueries.bind_union (freshKeyQueries_T hleaf h (by omega) _
      (t.child_val_lt hj false).2) (fun _ => FreshKeyQueries.bind_union
        (freshKeyQueries_T hleaf h (by omega) _ (t.child_val_lt hj true).2)
        (fun _ => freshKeyQueries_tweakableHash κ _ _ (t.posOf_dom _ _ _)) ?_) ?_
    · exact Set.disjoint_singleton_right.2 (t.node_not_mem_under hlt _ _)
    · refine Set.disjoint_union_right.2 ⟨t.disjoint_under fun he => ?_,
        Set.disjoint_singleton_right.2 (t.node_not_mem_under hlt _ _)⟩
      have := congrArg Fin.val he
      rw [(t.child_val_lt hj false).1, (t.child_val_lt hj true).1] at this
      simp at this

/-- When each leaf visits its positions, each node whose subtree fits visits the positions below it.
-/
theorem visits_T (ans : QueryImpl HashSpec Id)
    (hleaf : ∀ j, Visits ans (posOf κ) (t.leafSet j) (t.T 0 j)) :
    ∀ h, h ≤ treeHeight → ∀ j : Fin t.N, 2 ^ h * (j.val + 1) ≤ t.N →
      Visits ans (posOf κ) (t.Under h j) (t.T h j)
  | 0, _, j, _ => by
    rintro p (⟨e, he, hp⟩ | ⟨l, i, hl, -, -⟩)
    · rw [pow_zero, Nat.div_one] at he
      exact hleaf j p (Fin.ext he ▸ hp)
    · exact (Nat.not_lt_zero _ hl).elim
  | h + 1, hh, j, hj => by
    have hlt : h < treeHeight := by omega
    rw [t.T_succ h hlt, t.under_succ hlt hj]
    exact (visits_T ans hleaf h (by omega) _ (t.child_val_lt hj false).2).bind_left.union
      (Visits.bind_right ((visits_T ans hleaf h (by omega) _
        (t.child_val_lt hj true).2).bind_left.union
        (Visits.bind_right (visits_tweakableHash κ ans _ _ (t.posOf_dom _ _ _)))))

end TreeShape

/-! ## The two layers' trees -/

/-- The layer of a position: `0` for the bottom trees, `1` for the top tree, `2` for a trial. -/
def Pos.layer : Pos → Nat
  | .chain (.inl _) _ => 0
  | .chain (.inr _) _ => 1
  | .off (.leaf _) => 0
  | .off (.node _ _) => 0
  | .off (.topLeaf _) => 1
  | .off (.topNode _ _) => 1
  | .off (.trial _ _) => 2

/-- The one-time key that owns a position of a leaf: its chain steps and its leaf. -/
def Pos.owner : Pos → Option (LeafIndex ⊕ TopIndex)
  | .chain (.inl (e, _)) _ => some (.inl e)
  | .chain (.inr (b, _)) _ => some (.inr b)
  | .off (.leaf e) => some (.inl e)
  | .off (.topLeaf b) => some (.inr b)
  | _ => none

/-- The positions of one-time key `o`: its chain steps and its leaf. -/
def leafSetOf (o : LeafIndex ⊕ TopIndex) : Set Pos :=
  (⋃ i, chainSet (Sum.elim (fun e => .inl (e, i)) (fun b => .inr (b, i)) o) (chainLength - 1)) ∪
    {Sum.elim (fun e => .off (.leaf e)) (fun b => .off (.topLeaf b)) o}

/-- A position of one-time key `o` is owned by `o`. -/
theorem owner_of_mem_leafSetOf {o : LeafIndex ⊕ TopIndex} {p : Pos} (hp : p ∈ leafSetOf o) :
    p.owner = some o := by
  rcases hp with hp | rfl
  · obtain ⟨i, μ, -, rfl⟩ := Set.mem_iUnion.1 hp
    rcases o with e | b <;> rfl
  · rcases o with e | b <;> rfl

/-- Distinct one-time keys have disjoint positions. -/
theorem leafSetOf_disjoint : Pairwise (Function.onFun Disjoint leafSetOf) := fun _ _ hne =>
  Set.disjoint_left.2 fun _ hp hp' =>
    hne (Option.some.inj ((owner_of_mem_leafSetOf hp).symm.trans (owner_of_mem_leafSetOf hp')))

/-- A position of a one-time key is in the key's layer: `0` for the bottom, `1` for the top. -/
theorem layer_of_mem_leafSetOf {o : LeafIndex ⊕ TopIndex} {p : Pos} (hp : p ∈ leafSetOf o) :
    p.layer = Sum.elim (fun _ => 0) (fun _ => 1) o := by
  rcases hp with hp | rfl
  · obtain ⟨i, μ, -, rfl⟩ := Set.mem_iUnion.1 hp
    rcases o with e | b <;> rfl
  · rcases o with e | b <;> rfl

/-- A one-time key's leaf is fresh on its chain steps and its leaf. -/
theorem freshKeyQueries_leaf (κ : Coins) (o : LeafIndex ⊕ TopIndex)
    (W : ChainIndex → Nat → Nat → Digest → OracleComp HashSpec Digest)
    (hW : ∀ i, WalkEq κ.parameter (Sum.elim (fun e => .inl (e, i)) (fun b => .inr (b, i)) o)
      (W i))
    (start : ChainIndex → Digest) (d : HashDomain)
    (hd : ∀ p, posOf κ (tweakableHashInput κ.parameter d p) =
      Sum.elim (fun e => .off (.leaf e)) (fun b => .off (.topLeaf b)) o) :
    FreshKeyQueries (posKey κ) (leafSetOf o)
      (EthLib.Cryptography.HashSig.sequenceFin (fun i => W i 0 (chainLength - 1) (start i)) >>=
        fun ends => Concrete.tweakableHash κ.parameter d (Concrete.leafPayload ends)) := by
  refine FreshKeyQueries.bind_union (freshKeyQueries_sequenceFin _ _
    (fun i => freshKeyQueries_walk κ (hW i) _ le_rfl _) ?_)
    (fun _ => freshKeyQueries_tweakableHash κ _ _ (hd _)) ?_
  · intro i i' hne
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨μ, -, rfl⟩ ⟨μ', -, h⟩
    rcases o with e | b <;>
    · have := (Pos.chain.inj h).1
      simp only [Sum.elim_inl, Sum.elim_inr, Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq] at this
      exact hne this.2
  · refine Set.disjoint_singleton_right.2 fun hp => ?_
    obtain ⟨i, μ, -, h⟩ := Set.mem_iUnion.1 hp
    rcases o with e | b <;> cases h

/-- A one-time key's leaf visits its chain steps and its leaf. -/
theorem visits_leaf (κ : Coins) (ans : QueryImpl HashSpec Id) (o : LeafIndex ⊕ TopIndex)
    (W : ChainIndex → Nat → Nat → Digest → OracleComp HashSpec Digest)
    (hW : ∀ i, WalkEq κ.parameter (Sum.elim (fun e => .inl (e, i)) (fun b => .inr (b, i)) o)
      (W i))
    (start : ChainIndex → Digest) (d : HashDomain)
    (hd : ∀ p, posOf κ (tweakableHashInput κ.parameter d p) =
      Sum.elim (fun e => .off (.leaf e)) (fun b => .off (.topLeaf b)) o) :
    Visits ans (posOf κ) (leafSetOf o)
      (EthLib.Cryptography.HashSig.sequenceFin (fun i => W i 0 (chainLength - 1) (start i)) >>=
        fun ends => Concrete.tweakableHash κ.parameter d (Concrete.leafPayload ends)) :=
  (visits_sequenceFin ans _ _ _ fun i => visits_walk κ ans (hW i) _ le_rfl _).bind_left.union
    (Visits.bind_right (visits_tweakableHash κ ans _ _ (hd _)))

/-- The bottom trees of keygen. -/
noncomputable def bottomShape (κ : Coins) : TreeShape κ where
  N := lifetime
  T h j := Concrete.treeNode κ.parameter κ.secret h j
  child := Concrete.childNode
  leafSet e := leafSetOf (.inl e)
  nodePos l j := .off (.node l j)
  dom l j := .merkle l j
  child_val _ _ := rfl
  T_succ h hh j := by
    rw [Concrete.treeNode_succ_eq]
    simp only [hh, ↓reduceDIte, Concrete.nodeHash_eq]
  posOf_dom l j p := posOf_tweakable_off κ (.node l j) (by simp) p
  leaf_disjoint _ _ hne := leafSetOf_disjoint fun h => hne (Sum.inl.inj h)
  node_not_leaf l j e h := by cases owner_of_mem_leafSetOf h
  nodePos_inj l j l' j' h := by simpa using h

/-- The top tree of keygen. -/
noncomputable def topShape (κ : Coins) : TreeShape κ where
  N := topLifetime
  T h j := Concrete.topTreeNode κ.parameter κ.topSecret h j
  child := Concrete.topChildNode
  leafSet b := leafSetOf (.inr b)
  nodePos l j := .off (.topNode l j)
  dom l j := .topMerkle l j
  child_val _ _ := rfl
  T_succ h hh j := by
    rw [Concrete.topTreeNode_succ_eq]
    simp only [hh, ↓reduceDIte, Concrete.topNodeHash_eq]
  posOf_dom l j p := posOf_tweakable_off κ (.topNode l j) (by simp) p
  leaf_disjoint _ _ hne := leafSetOf_disjoint fun h => hne (Sum.inr.inj h)
  node_not_leaf l j e h := by cases owner_of_mem_leafSetOf h
  nodePos_inj l j l' j' h := by simpa using h

/-- The bottom shape computes the bottom layer's Merkle nodes. -/
theorem bottomShape_T (κ : Coins) : (bottomShape κ).T = Concrete.treeNode κ.parameter κ.secret :=
  rfl

/-- The top shape computes the top layer's Merkle nodes. -/
theorem topShape_T (κ : Coins) : (topShape κ).T = Concrete.topTreeNode κ.parameter κ.topSecret :=
  rfl

/-- The coins of a table read its public parameter. -/
theorem Table.coins_parameter (g : Table) : g.coins.parameter = g (.inr .parameter) := rfl

/-- The coins of a table read the bottom chain starts. -/
theorem Table.coins_secret (g : Table) : g.coins.secret = secretOf g := rfl

/-- The coins of a table read the top chain starts. -/
theorem Table.coins_topSecret (g : Table) : g.coins.topSecret = topSecretOf g := rfl

/-- The honest input of trial `c` of top key `b`: the encoding of the bottom root at `R0top[b] + c`.
-/
theorem honestInput_trial (g : Table) (b : TopIndex) (c : Fin signingAttemptLimit) :
    Id.run (honestInput (M := Id) g (.off (.trial b c))) =
      tweakableHashInput (g (.inr .parameter)) (.topEncoding b)
        (Concrete.topEncodingPayload (Id.run (bottomRoot (M := Id) g b))
          (g (.inr (.topBase b)) + BitVec.ofNat randomnessBits c.val)) :=
  rfl

/-- A bottom leaf is fresh on its chain steps and its leaf. -/
theorem freshKeyQueries_bottomLeaf (κ : Coins) (e : LeafIndex) :
    FreshKeyQueries (posKey κ) ((bottomShape κ).leafSet e) ((bottomShape κ).T 0 e) := by
  change FreshKeyQueries _ _ (Concrete.treeNode κ.parameter κ.secret 0 e)
  rw [Concrete.treeNode_zero_eq, Concrete.leafAt, Concrete.oneTimePublicKey]
  simp only [Concrete.leafHash_eq]
  exact freshKeyQueries_leaf κ (.inl e) _ (fun i => walkEq_bottom _ e i) _ _
    (fun p => posOf_tweakable_off κ (.leaf e) (by simp) p)

/-- A top leaf is fresh on its chain steps and its leaf. -/
theorem freshKeyQueries_topLeaf (κ : Coins) (b : TopIndex) :
    FreshKeyQueries (posKey κ) ((topShape κ).leafSet b) ((topShape κ).T 0 b) := by
  change FreshKeyQueries _ _ (Concrete.topTreeNode κ.parameter κ.topSecret 0 b)
  rw [Concrete.topTreeNode_zero_eq, Concrete.topLeafAt, Concrete.topOneTimePublicKey]
  simp only [Concrete.topLeafHash_eq]
  exact freshKeyQueries_leaf κ (.inr b) _ (fun i => walkEq_top _ b i) _ _
    (fun p => posOf_tweakable_off κ (.topLeaf b) (by simp) p)

/-- Let every leaf and node position of a shape be in layer `n`.

Then every position below a node is in layer `n`. -/
theorem layer_of_mem_under {κ : Coins} (t : TreeShape κ) (n : Nat)
    (hleaf : ∀ e, ∀ p ∈ t.leafSet e, p.layer = n) (hnode : ∀ l j, (t.nodePos l j).layer = n)
    {h : Nat} {j : Fin t.N} {p : Pos} (hp : p ∈ t.Under h j) : p.layer = n := by
  rcases hp with ⟨e, -, hp⟩ | ⟨l, j', -, -, rfl⟩
  exacts [hleaf e p hp, hnode l j']

/-- A position below a bottom-tree node is in layer `0`. -/
theorem bottom_layer {κ : Coins} {h : Nat} {j : Fin (bottomShape κ).N} {p : Pos}
    (hp : p ∈ (bottomShape κ).Under h j) : p.layer = 0 :=
  layer_of_mem_under _ 0 (fun _ _ hq => layer_of_mem_leafSetOf hq) (fun _ _ => rfl) hp

/-- A position below a top-tree node is in layer `1`. -/
theorem top_layer {κ : Coins} {h : Nat} {j : Fin (topShape κ).N} {p : Pos}
    (hp : p ∈ (topShape κ).Under h j) : p.layer = 1 :=
  layer_of_mem_under _ 1 (fun _ _ hq => layer_of_mem_leafSetOf hq) (fun _ _ => rfl) hp

/-! ## Top searches -/

/-- The trials of top search `b` from trial `t` on. -/
def trialSet (b : TopIndex) (t : Nat) : Set Pos :=
  {p | ∃ c : Fin signingAttemptLimit, t ≤ c.val ∧ p = .off (.trial b c)}

/-- The trials from `t` on, with `t` below the cap, are trial `t` and the trials from `t + 1` on. -/
theorem trialSet_succ (b : TopIndex) (t : Nat) (ht : t < signingAttemptLimit) :
    trialSet b t = {.off (.trial b ⟨t, ht⟩)} ∪ trialSet b (t + 1) := by
  ext p
  simp only [trialSet, Set.mem_union, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨c, hc, rfl⟩
    by_cases h : c.val = t
    · obtain rfl : c = ⟨t, ht⟩ := Fin.ext h
      exact Or.inl rfl
    · exact Or.inr ⟨c, by omega, rfl⟩
  · rintro (rfl | ⟨c, hc, rfl⟩)
    · exact ⟨_, le_rfl, rfl⟩
    · exact ⟨c, by omega, rfl⟩

/-- One more trial of a top search hashes trial `t`.

It stops at a codeword and otherwise goes on. -/
theorem topSignFrom_succ_eq (P : PublicParameter) (b : TopIndex) (root : Digest)
    (base : Randomness) (fuel t : Nat) :
    (Concrete.topSignFrom P b root base (fuel + 1) t : OracleComp HashSpec _) =
      Concrete.tweakableHash P (.topEncoding b)
          (Concrete.topEncodingPayload root (base + BitVec.ofNat randomnessBits t)) >>=
        fun digest => match TargetSum.decodeDigest digest with
          | some encoding => pure (some (base + BitVec.ofNat randomnessBits t, encoding))
          | none => Concrete.topSignFrom P b root base fuel (t + 1) := by
  rw [Concrete.topSignFrom, Concrete.topEncodingHash_eq]
  rfl

/-- A top search from trial `t` is fresh on the trials from `t` on. -/
theorem freshKeyQueries_topSignFrom (κ : Coins) (b : TopIndex) (root : Digest) :
    ∀ fuel t, t + fuel ≤ signingAttemptLimit →
      FreshKeyQueries (posKey κ) (trialSet b t)
        (Concrete.topSignFrom κ.parameter b root (κ.topBase b) fuel t :
          OracleComp HashSpec (Option (Randomness × Encoding)))
  | 0, t, _ => FreshKeyQueries.pure _ _ _
  | fuel + 1, t, ht => by
    have htl : t < signingAttemptLimit := by omega
    rw [topSignFrom_succ_eq, trialSet_succ b t htl]
    refine FreshKeyQueries.bind_union
      (freshKeyQueries_tweakableHash κ _ _ (posOf_tweakable_trial κ b root t htl))
      (fun digest => ?_) ?_
    · split
      · exact FreshKeyQueries.pure _ _ _
      · exact freshKeyQueries_topSignFrom κ b root fuel (t + 1) (by omega)
    · refine Set.disjoint_singleton_left.2 ?_
      rintro ⟨c, hc, h⟩
      have := congrArg Fin.val (OffPos.trial.inj (Pos.off.inj h)).2
      simp only at this
      omega

/-! ## Keygen is fresh on positions -/

/-- Keygen runs the bottom trees and top searches of each top key, then the top tree. -/
theorem keygenProgram_eq (κ : Coins) :
    keygenProgram κ = (EthLib.Cryptography.HashSig.sequenceFin (fun b : TopIndex =>
        (bottomShape κ).T treeHeight (Concrete.bottomRootNode b) >>= fun root =>
          Concrete.topSignFrom κ.parameter b root (κ.topBase b) signingAttemptLimit 0) >>=
      fun ts => (topShape κ).T treeHeight Concrete.rootNode >>= fun root => pure (root, ts)) := by
  simp only [keygenProgram, Concrete.honestKeygen, pure_bind]
  rfl

/-- The subtree of each bottom root fits in the bottom layer. -/
theorem bottomRoot_bound (b : TopIndex) :
    2 ^ treeHeight * ((Concrete.bottomRootNode b).val + 1) ≤ lifetime := by
  have hb := b.isLt
  change 2 ^ treeHeight * (b.val + 1) ≤ 2 ^ (2 * treeHeight)
  rw [show 2 * treeHeight = treeHeight + treeHeight by omega, pow_add]
  exact Nat.mul_le_mul_left _ hb

-- The top tree is concrete at the tree height; keep elaboration from unfolding it.
attribute [local irreducible] Concrete.topTreeNode in
/-- Keygen queries each position at most once. -/
theorem keygen_fresh (κ : Coins) : FreshKeyQueries (posKey κ) Set.univ (keygenProgram κ) := by
  rw [keygenProgram_eq]
  have hroot : 2 ^ treeHeight * ((Concrete.rootNode : Fin (topShape κ).N).val + 1) ≤
      (topShape κ).N := le_of_eq (by simp [topShape, Concrete.rootNode, topLifetime])
  have htop := (topShape κ).freshKeyQueries_T (freshKeyQueries_topLeaf κ) _ le_rfl _ hroot
  have hkey (b : TopIndex) := FreshKeyQueries.bind_union ((bottomShape κ).freshKeyQueries_T
    (freshKeyQueries_bottomLeaf κ) _ le_rfl _ (bottomRoot_bound b))
    (fun root => freshKeyQueries_topSignFrom κ b root signingAttemptLimit 0 (by omega))
  refine FreshKeyQueries.mono_set (FreshKeyQueries.bind_union
    (freshKeyQueries_sequenceFin _ _ (fun b => hkey b ?_) ?_)
    (fun _ => FreshKeyQueries.bind_right htop fun _ => allQueriesSatisfy_pure _ _) ?_)
    (Set.subset_univ _)
  · refine Set.disjoint_left.2 fun p hp hq => ?_
    obtain ⟨c, -, hc⟩ := hq
    have := bottom_layer hp
    rw [hc] at this
    cases this
  · intro b b' hne
    refine Set.disjoint_union_left.2 ⟨Set.disjoint_union_right.2 ⟨(bottomShape κ).disjoint_under
        fun h => hne (Fin.ext (by have := congrArg Fin.val h; exact this)),
        Set.disjoint_left.2 fun p hp hq => ?_⟩,
      Set.disjoint_union_right.2 ⟨Set.disjoint_left.2 fun p hq hp => ?_,
        Set.disjoint_left.2 fun p hq hq' => ?_⟩⟩
    · obtain ⟨c, -, hc⟩ := hq
      have := bottom_layer hp
      rw [hc] at this
      cases this
    · obtain ⟨c, -, hc⟩ := hq
      have := bottom_layer hp
      rw [hc] at this
      cases this
    · obtain ⟨c, -, hc⟩ := hq
      obtain ⟨c', -, hc'⟩ := hq'
      rw [hc] at hc'
      exact hne (OffPos.trial.inj (Pos.off.inj hc')).1
  · refine Set.disjoint_left.2 fun p hp hq => ?_
    have h1 := top_layer hq
    obtain ⟨b, hb⟩ := Set.mem_iUnion.1 hp
    rcases hb with hb | ⟨c, -, rfl⟩
    · rw [bottom_layer hb] at h1
      cases h1
    · cases h1

/-- Logging keeps a program fresh. -/
theorem freshKeyQueries_withQueryLog {κ' : Type} [DecidableEq κ'] {key : HashInput → Option κ'}
    {A : Set κ'} {α : Type} {oa : OracleComp HashSpec α} (h : FreshKeyQueries key A oa) :
    FreshKeyQueries key A oa.withQueryLog := by
  rw [freshKeyQueries_iff_isQueryBoundP] at h ⊢
  exact ⟨fun c hc => (isQueryBoundP_withQueryLog_iff _ _ _).2 (h.1 c hc),
    (allQueriesSatisfy_withQueryLog_iff _ _).2 h.2⟩

/-- Fresh positions make fresh inputs. -/
theorem freshKeyQueries_some_of_posKey (κ : Coins) {α : Type} :
    ∀ {A : Set Pos} {oa : OracleComp HashSpec α}, FreshKeyQueries (posKey κ) A oa →
      FreshKeyQueries some (posOf κ ⁻¹' A) oa := by
  intro A oa h
  induction oa using OracleComp.inductionOn generalizing A with
  | pure x => exact FreshKeyQueries.pure _ _ x
  | query_bind x k ih =>
    obtain ⟨hc, hn⟩ := FreshKeyQueries.of_query_bind_some (key := posKey κ) rfl h
    refine FreshKeyQueries.key_bind rfl hc fun u => FreshKeyQueries.mono_set (ih u (hn u)) ?_
    rintro y ⟨hy, hne⟩
    exact ⟨hy, fun h' => hne (by rw [Set.mem_singleton_iff.1 h']; rfl)⟩

/-- The relabelling turns fresh positions into fresh position queries. -/
theorem freshKeyQueries_simulateQ_relabel (κ : Coins) {α : Type} :
    ∀ {A : Set Pos} {oa : OracleComp HashSpec α}, FreshKeyQueries (posKey κ) A oa →
      FreshKeyQueries some A (simulateQ (relabel κ) oa) := by
  intro A oa h
  induction oa using OracleComp.inductionOn generalizing A with
  | pure x => simpa using FreshKeyQueries.pure some A x
  | query_bind x k ih =>
    obtain ⟨hc, hn⟩ := FreshKeyQueries.of_query_bind_some (key := posKey κ) rfl h
    rw [simulateQ_query_bind]
    exact FreshKeyQueries.key_bind rfl hc fun u => ih u (hn u)

/-- L3 (b): logged keygen queries each byte input at most once. -/
theorem keygen_freshKeyQueries (κ : Coins) :
    FreshKeyQueries some Set.univ (keygenProgram κ).withQueryLog :=
  freshKeyQueries_withQueryLog (freshKeyQueries_some_of_posKey κ (keygen_fresh κ))

/-- L3 (c): the relabelled keygen queries each position at most once. -/
theorem relabel_freshKeyQueries (κ : Coins) :
    FreshKeyQueries some Set.univ (simulateQ (relabel κ) (keygenProgram κ).withQueryLog) :=
  freshKeyQueries_simulateQ_relabel κ (freshKeyQueries_withQueryLog (keygen_fresh κ))

/-- Caching is invisible on fresh keys.

Let a program be fresh on `A`, and let a cache be empty on `A`.

From that cache, the lazy random oracle answers each query of the program with a fresh uniform draw.

This is VCVio's `run'_simulateQ_parallelStateT_withCaching_eq` without a side oracle. -/
theorem run'_randomOracle_of_fresh {D R : Type} [DecidableEq D] [SampleableType R] {α : Type}
    (oa : OracleComp (D →ₒ R) α) {A : Set D} (h : FreshKeyQueries some A oa)
    (c : (D →ₒ R).QueryCache) (hc : ∀ x ∈ A, c x = none) :
    (simulateQ randomOracle oa).run' c = simulateQ uniformSampleImpl oa := by
  induction oa using OracleComp.inductionOn generalizing A c with
  | pure x => simp
  | query_bind x k ih =>
    obtain ⟨hx, hn⟩ := FreshKeyQueries.of_query_bind_some (key := some) rfl h
    simp only [simulateQ_query_bind, OracleQuery.input_query, OracleQuery.cont_query,
      monadLift_self, StateT.run'_eq, StateT.run_bind, map_bind]
    rw [QueryImpl.withCaching_run_none _ (hc x hx), bind_map_left]
    refine bind_congr fun u => ?_
    rw [← StateT.run'_eq]
    refine ih u (hn u) _ fun y hy => ?_
    rw [QueryCache.cacheQuery_of_ne _ _ fun e => hy.2 (Set.mem_singleton_iff.mpr e)]
    exact hc y hy.1

/-- L3 (c): on fresh keys the relabelling keeps the law of keygen's output and log. -/
theorem keygen_run_eq_relabel (κ : Coins) :
    ∀ y, Pr{let u ← (simulateQ randomOracle (keygenProgram κ).withQueryLog).run' ∅}[u = y] =
      Pr{let u ← (simulateQ randomOracle
        (simulateQ (relabel κ) (keygenProgram κ).withQueryLog)).run' ∅}[u = y] := by
  intro y
  rw [run'_randomOracle_of_fresh _ (keygen_freshKeyQueries κ) ∅ fun _ _ => rfl,
    run'_randomOracle_of_fresh _ (relabel_freshKeyQueries κ) ∅ fun _ _ => rfl,
    QueryImpl.simulateQ_simulateQ_eq_of_apply (impl := uniformSampleImpl) fun x => ?_]
  change simulateQ uniformSampleImpl (liftM ((Pos →ₒ HashOutput).query (posOf κ x))) = _
  rw [simulateQ_spec_query]
  rfl

/-- L3 (d): the relabelled run from the empty cache reads one eager table of answers. -/
theorem relabel_run_eq_eager (κ : Coins) :
    ∀ y, Pr{let u ← (simulateQ randomOracle
        (simulateQ (relabel κ) (keygenProgram κ).withQueryLog)).run' ∅}[u = y] =
      Pr{let u ← $ᵗ (Pos → HashOutput) >>= fun T =>
        pure (evalWithAnswerFn (eagerAnswer κ T) (keygenProgram κ).withQueryLog)}[u = y] := by
  intro y
  have h : (simulateQ randomOracle
      (simulateQ (relabel κ) (keygenProgram κ).withQueryLog)).run' ∅ =ᵈ
      ($ᵗ (Pos → HashOutput) >>= fun T =>
        pure (evalWithAnswerFn (eagerAnswer κ T) (keygenProgram κ).withQueryLog)) := by
    let : MeasurableSpace
        ((Digest × (TopIndex → Option (Randomness × Encoding))) × QueryLog HashSpec) := ⊤
    refine evalDistEq_iff_evalDist_eq.2 ?_
    refine (evalDist_simulateQ_randomOracle_run'_empty_eq_uniformTable _).trans ?_
    simp only [evalWithAnswerFn_simulateQ]
    rfl
  exact h.prEvent_eq (· = y)

/-! ## Keygen at a table

At a table, the eager answers agree with `keygenCache`, and keygen's run is the honest graph.

The run visits every keygen position. -/

/-- The candidate position of trial `c`'s honest input is trial `c`. -/
theorem candidate_honest_trial (g : Table) (b : TopIndex) (c : Fin signingAttemptLimit) :
    Id.run (candidate (M := Id) g (Id.run (honestInput (M := Id) g (.off (.trial b c))))) =
      some (.off (.trial b c)) := by
  have hx : Id.run (honestInput (M := Id) g (.off (.trial b c))) =
      tweakableHashInput (g (.inr .parameter)) (.topEncoding b)
        (Concrete.topEncodingPayload (Id.run (bottomRoot (M := Id) g b))
          (g (.inr (.topBase b)) + BitVec.ofNat randomnessBits c.val)) := rfl
  rw [hx]
  unfold candidate
  simp only [Id.run_bind, readParameter]
  rw [show (Id.run (g (.inr .parameter)) : PublicParameter) = g (.inr .parameter) from rfl,
    parse_tweakable]
  dsimp only
  split
  · rename_i h
    have hρ : h.choose_spec.choose = g (.inr (.topBase b)) + BitVec.ofNat randomnessBits c.val :=
      (topEncodingPayload_inj h.choose_spec.choose_spec).2.symm
    have hc' : (h.choose_spec.choose - g (.inr (.topBase b))).toNat = c.val := by
      rw [hρ, trial_toNat _ _ c.isLt]
    change (if hc : (h.choose_spec.choose - g (.inr (.topBase b))).toNat < signingAttemptLimit then
      some (Pos.off (OffPos.trial b ⟨_, hc⟩)) else none) = _
    simp only [hc', c.isLt, ↓reduceDIte]
  · rename_i h
    exact (h ⟨_, _, rfl⟩).elim

/-- The honest input of a position lies at that position. -/
theorem posOf_honestInput (g : Table) (pos : Pos) :
    posOf g.coins (Id.run (honestInput (M := Id) g pos)) = pos := by
  rcases pos with ⟨c, μ⟩ | q
  · rw [honestInput_chain]
    exact posOf_tweakable_chain g.coins c μ _
  · by_cases hq : ∃ b c, q = .trial b c
    · obtain ⟨b, c, rfl⟩ := hq
      exact posOf_tweakable_trial g.coins b _ c.val c.isLt
    · obtain ⟨p, hp⟩ := honestInput_slot g (.off q)
      rw [hp]
      exact posOf_tweakable_off g.coins q (fun b c h => hq ⟨b, c, h⟩) p

/-- The eager answers of a table agree with its keygen cache. -/
theorem eagerAnswer_of_keygenCache (g : Table) {x : HashInput} {u : HashOutput}
    (h : keygenCache g x = some u) : eagerAnswer g.coins g.answers x = u := by
  obtain ⟨pos, rfl, -, rfl⟩ := keygenAnswer_spec h
  change g.answers (posOf g.coins (Id.run (honestInput (M := Id) g pos))) = _
  rw [posOf_honestInput]
  rfl

/-- A run on a cache that answers it covers the run with any answers that agree with the cache.

Both give the same value, and every logged query is cached with its logged answer. -/
theorem oRun_answer {α : Type} {C : QueryCache HashSpec} {ans : QueryImpl HashSpec Id}
    (hans : ∀ x u, C x = some u → ans x = u) {oa : OracleComp HashSpec α} {v : α}
    (h : oRun C oa = some v) :
    evalWithAnswerFn ans oa = v ∧ ∀ e ∈ runLog ans oa, C e.1 = some e.2 := by
  induction oa using OracleComp.inductionOn with
  | pure a => exact ⟨Option.some.inj h, by simp⟩
  | query_bind t k ih =>
    simp only [oRun, simulateQ_bind, simulateQ_query, OracleQuery.cont_query,
      OracleQuery.input_query, id_map] at h
    rcases hc : C t with _ | u
    · rw [hc] at h
      cases h
    · rw [hc] at h
      have hu : ans t = u := hans t u hc
      obtain ⟨h1, h2⟩ := ih u h
      refine ⟨?_, ?_⟩
      · rw [evalWithAnswerFn_bind, evalWithAnswerFn_liftM_query, hu]
        exact h1
      · rw [runLog_query_bind]
        rintro e (_ | ⟨_, he⟩)
        · rw [hu]
          exact hc
        · rw [hu] at he
          exact h2 e he

/-- One more trial of a table's top search reads trial `t`.

It stops at a codeword and otherwise goes on. -/
theorem searchFrom_succ (g : Table) (b : TopIndex) (fuel t : Nat)
    (ht : t < signingAttemptLimit) :
    Id.run (searchFrom (M := Id) g b (fuel + 1) t) =
      match TargetSum.decodeDigest
          (truncateHash (Id.run (readCell (M := Id) g (.off (.trial b ⟨t, ht⟩))))) with
      | some x => some (t, x)
      | none => Id.run (searchFrom (M := Id) g b fuel (t + 1)) := by
  rw [searchFrom]
  simp only [ht, ↓reduceDIte]
  rfl

/-- A table's top search from trial `t` finds a trial at least `t`. -/
theorem searchFrom_ge (g : Table) (b : TopIndex) :
    ∀ fuel t t' x, Id.run (searchFrom (M := Id) g b fuel t) = some (t', x) → t ≤ t'
  | 0, _, _, _, h => by cases h
  | fuel + 1, t, t', x, h => by
    by_cases ht : t < signingAttemptLimit
    · rw [searchFrom_succ g b fuel t ht] at h
      split at h
      · cases h
        exact le_rfl
      · exact (Nat.le_succ t).trans (searchFrom_ge g b fuel (t + 1) t' x h)
    · rw [searchFrom] at h
      simp only [ht, ↓reduceDIte] at h
      cases h

/-- A top search replayed on keygen's cache is the table's search. -/
theorem oRun_topSignFrom (g : Table) (b : TopIndex) :
    ∀ fuel t, t + fuel = signingAttemptLimit →
      Id.run (topSearch (M := Id) g b) = Id.run (searchFrom (M := Id) g b fuel t) →
      oRun (keygenCache g) (Concrete.topSignFrom (g (.inr .parameter)) b
          (Id.run (bottomRoot (M := Id) g b)) (g (.inr (.topBase b))) fuel t) =
        some ((Id.run (searchFrom (M := Id) g b fuel t)).map fun tx =>
          (g (.inr (.topBase b)) + BitVec.ofNat randomnessBits tx.1, tx.2))
  | 0, _, _, _ => rfl
  | fuel + 1, t, hft, hS => by
    have ht : t < signingAttemptLimit := by omega
    have hk : Id.run (isKeygen (M := Id) g (.off (.trial b ⟨t, ht⟩))) = true := by
      change (match Id.run (topSearch (M := Id) g b) with
        | some (t', _) => decide (t ≤ t')
        | none => true) = true
      rw [hS]
      rcases hs : Id.run (searchFrom (M := Id) g b (fuel + 1) t) with _ | ⟨t', x⟩
      · rfl
      · exact decide_eq_true (searchFrom_ge g b (fuel + 1) t t' x hs)
    have hkey := keygenCache_honest_off g (.trial b ⟨t, ht⟩) (candidate_honest_trial g b _) hk
    rw [honestInput_trial] at hkey
    rw [topSignFrom_succ_eq, oRun_bind, oRun_tweakableHash, hkey]
    rw [Option.map_some, Option.bind_some, searchFrom_succ g b fuel t ht]
    split
    · rfl
    · rename_i hd
      refine oRun_topSignFrom g b fuel (t + 1) (by omega) ?_
      rw [hS, searchFrom_succ g b fuel t ht, hd]

/-- Keygen replayed on the keygen cache of a table is the table's root and top searches. -/
theorem oRun_keygen (g : Table) :
    oRun (keygenCache g) (keygenProgram g.coins) =
      some (Id.run (topNodeValue (M := Id) g treeHeight Concrete.rootNode),
        fun b => Id.run (topSigned (M := Id) g b)) := by
  have hb (b : TopIndex) : oRun (keygenCache g)
      ((bottomShape g.coins).T treeHeight (Concrete.bottomRootNode b) >>= fun root =>
        Concrete.topSignFrom g.coins.parameter b root (g.coins.topBase b) signingAttemptLimit 0) =
      some (Id.run (topSigned (M := Id) g b)) := by
    have htree := tree_honest g treeHeight le_rfl (Concrete.bottomRootNode b)
      (by rw [show 2 * treeHeight - treeHeight = treeHeight by omega]; exact b.isLt)
    rw [oRun_bind, bottomShape_T, Table.coins_parameter, Table.coins_secret, htree]
    rw [Option.bind_some]
    exact oRun_topSignFrom g b signingAttemptLimit 0 (by omega) rfl
  have htop := topTree_honest g treeHeight le_rfl Concrete.rootNode
    (by simp [Concrete.rootNode])
  rw [keygenProgram_eq, oRun_bind, oRun_sequenceFin_of _ _ _ hb, Option.bind_some, oRun_bind,
    topShape_T, Table.coins_parameter, Table.coins_topSecret, htop]
  rfl

/-- The trials a top search visits at a table: from `t` up to the first codeword, if any. -/
def trialVisit (g : Table) (b : TopIndex) (fuel t : Nat) : Set Pos :=
  {p | ∃ c : Fin signingAttemptLimit, t ≤ c.val ∧
    (match Id.run (searchFrom (M := Id) g b fuel t) with
      | some (t', _) => c.val ≤ t'
      | none => True) ∧ p = .off (.trial b c)}

/-- A top search at a table visits its trials from `t` up to its first codeword. -/
theorem visits_topSignFrom (g : Table) (b : TopIndex) (root : Digest) :
    ∀ fuel t, t + fuel = signingAttemptLimit →
      Visits (eagerAnswer g.coins g.answers) (posOf g.coins) (trialVisit g b fuel t)
        (Concrete.topSignFrom g.coins.parameter b root (g.coins.topBase b) fuel t :
          OracleComp HashSpec (Option (Randomness × Encoding)))
  | 0, t, h, _, ⟨c, hc, _, _⟩ => by
    have := c.isLt
    omega
  | fuel + 1, t, hft, p, ⟨c, hc, hm, hp⟩ => by
    have ht : t < signingAttemptLimit := by omega
    have hpos := posOf_tweakable_trial g.coins b root t ht
    rw [topSignFrom_succ_eq]
    by_cases hct : c.val = t
    · obtain rfl : c = ⟨t, ht⟩ := Fin.ext hct
      exact (visits_tweakableHash g.coins _ _ _ hpos).bind_left p hp
    · have hev : evalWithAnswerFn (eagerAnswer g.coins g.answers)
          (Concrete.tweakableHash g.coins.parameter (.topEncoding b)
            (Concrete.topEncodingPayload root (g.coins.topBase b +
              BitVec.ofNat randomnessBits t)) : OracleComp HashSpec Digest) =
          truncateHash (Id.run (readCell (M := Id) g (.off (.trial b ⟨t, ht⟩)))) := by
        rw [tweakableHash_query, evalWithAnswerFn_bind, evalWithAnswerFn_liftM_query]
        change truncateHash (g.answers (posOf g.coins _)) = _
        rw [hpos]
        rfl
      refine (Visits.bind_right (S := {p}) ?_) p rfl
      rw [hev]
      rw [searchFrom_succ g b fuel t ht] at hm
      rcases hd : TargetSum.decodeDigest
          (truncateHash (Id.run (readCell (M := Id) g (.off (.trial b ⟨t, ht⟩))))) with _ | x
      · simp only [hd] at hm ⊢
        intro q hq
        exact visits_topSignFrom g b root fuel (t + 1) (by omega) q
          ⟨c, by omega, hm, (Set.mem_singleton_iff.1 hq).trans hp⟩
      · simp only [hd] at hm
        omega

/-- A bottom leaf visits its chain steps and its leaf. -/
theorem visits_bottomLeaf (κ : Coins) (ans : QueryImpl HashSpec Id) (e : LeafIndex) :
    Visits ans (posOf κ) ((bottomShape κ).leafSet e) ((bottomShape κ).T 0 e) := by
  change Visits _ _ _ (Concrete.treeNode κ.parameter κ.secret 0 e)
  rw [Concrete.treeNode_zero_eq, Concrete.leafAt, Concrete.oneTimePublicKey]
  simp only [Concrete.leafHash_eq]
  exact visits_leaf κ ans (.inl e) _ (fun i => walkEq_bottom _ e i) _ _
    (fun p => posOf_tweakable_off κ (.leaf e) (by simp) p)

/-- A top leaf visits its chain steps and its leaf. -/
theorem visits_topLeaf (κ : Coins) (ans : QueryImpl HashSpec Id) (b : TopIndex) :
    Visits ans (posOf κ) ((topShape κ).leafSet b) ((topShape κ).T 0 b) := by
  change Visits _ _ _ (Concrete.topTreeNode κ.parameter κ.topSecret 0 b)
  rw [Concrete.topTreeNode_zero_eq, Concrete.topLeafAt, Concrete.topOneTimePublicKey]
  simp only [Concrete.topLeafHash_eq]
  exact visits_leaf κ ans (.inr b) _ (fun i => walkEq_top _ b i) _ _
    (fun p => posOf_tweakable_off κ (.topLeaf b) (by simp) p)

/-- Keygen at a table visits every keygen position. -/
theorem visits_keygen (g : Table) (pos : Pos)
    (hpos : Id.run (isKeygen (M := Id) g pos) = true) :
    ∃ e ∈ runLog (eagerAnswer g.coins g.answers) (keygenProgram g.coins),
      posOf g.coins e.1 = pos := by
  set ans := eagerAnswer g.coins g.answers
  have hroot : 2 ^ treeHeight * ((Concrete.rootNode : Fin (topShape g.coins).N).val + 1) ≤
      (topShape g.coins).N := le_of_eq (by simp [topShape, Concrete.rootNode, topLifetime])
  have hV : Visits ans (posOf g.coins)
      ((⋃ b : TopIndex, (bottomShape g.coins).Under treeHeight (Concrete.bottomRootNode b) ∪
          trialVisit g b signingAttemptLimit 0) ∪
        (topShape g.coins).Under treeHeight Concrete.rootNode) (keygenProgram g.coins) := by
    rw [keygenProgram_eq]
    exact (visits_sequenceFin ans _ _ _ fun b =>
      ((bottomShape g.coins).visits_T ans (visits_bottomLeaf _ ans) _ le_rfl _
        (bottomRoot_bound b)).bind_left.union
        (Visits.bind_right (visits_topSignFrom g b _ _ 0 (by omega)))).bind_left.union
      (Visits.bind_right ((topShape g.coins).visits_T ans (visits_topLeaf _ ans) _ le_rfl _
        hroot).bind_left)
  refine hV pos ?_
  have hlife : lifetime = 2 ^ treeHeight * 2 ^ treeHeight := by
    rw [lifetime, two_mul, pow_add]
  have hbot (p : Pos) (b : TopIndex)
      (h : p ∈ (bottomShape g.coins).Under treeHeight (Concrete.bottomRootNode b)) :
      p ∈ (⋃ b : TopIndex, (bottomShape g.coins).Under treeHeight (Concrete.bottomRootNode b) ∪
          trialVisit g b signingAttemptLimit 0) ∪
        (topShape g.coins).Under treeHeight Concrete.rootNode :=
    Or.inl (Set.mem_iUnion.2 ⟨b, Or.inl h⟩)
  have hkey (e : LeafIndex) : e.val / 2 ^ treeHeight < topLifetime :=
    Nat.div_lt_of_lt_mul (by rw [topLifetime, ← hlife]; exact e.isLt)
  rcases pos with ⟨⟨e, i⟩ | ⟨b, i⟩, μ⟩ | (e | ⟨l, j⟩ | b | ⟨l, j⟩ | ⟨b, c⟩)
  · exact hbot _ ⟨_, hkey e⟩ (Or.inl ⟨e, rfl, Or.inl (Set.mem_iUnion.2 ⟨i, μ, μ.isLt, rfl⟩)⟩)
  · exact Or.inr (Or.inl ⟨b, Nat.div_eq_of_lt b.isLt,
      Or.inl (Set.mem_iUnion.2 ⟨i, μ, μ.isLt, rfl⟩)⟩)
  · exact hbot _ ⟨_, hkey e⟩ (Or.inl ⟨e, rfl, Or.inr rfl⟩)
  · have hj : j.val < 2 ^ (2 * treeHeight - (l.val + 1)) := of_decide_eq_true hpos
    have hl := l.isLt
    have hb : j.val / 2 ^ (treeHeight - (l.val + 1)) < topLifetime := by
      refine Nat.div_lt_of_lt_mul ?_
      rw [topLifetime, ← pow_add, show treeHeight - (l.val + 1) + treeHeight =
        2 * treeHeight - (l.val + 1) by omega]
      exact hj
    exact hbot _ ⟨_, hb⟩ (Or.inr ⟨l, j, hl, rfl, rfl⟩)
  · exact Or.inr (Or.inl ⟨b, Nat.div_eq_of_lt b.isLt, Or.inr rfl⟩)
  · have hj : j.val < 2 ^ (treeHeight - (l.val + 1)) := of_decide_eq_true hpos
    exact Or.inr (Or.inr ⟨l, j, l.isLt, Nat.div_eq_of_lt hj, rfl⟩)
  · refine Or.inl (Set.mem_iUnion.2 ⟨b, Or.inr ⟨c, Nat.zero_le _, ?_, rfl⟩⟩)
    have hk : (match Id.run (searchFrom (M := Id) g b signingAttemptLimit 0) with
        | some (t, _) => decide (c.val ≤ t)
        | none => true) = true := hpos
    revert hk
    rcases Id.run (searchFrom (M := Id) g b signingAttemptLimit 0) with _ | ⟨t, x⟩
    · exact fun _ => trivial
    · exact fun hk => of_decide_eq_true hk

/-- A logged query carries the answer of the run. -/
theorem runLog_snd {α : Type} (ans : QueryImpl HashSpec Id) (oa : OracleComp HashSpec α) :
    ∀ e ∈ runLog ans oa, e.2 = ans e.1 := by
  induction oa using OracleComp.inductionOn with
  | pure a => simp
  | query_bind t k ih =>
    rw [runLog_query_bind]
    rintro e (_ | ⟨_, he⟩)
    · rfl
    · exact ih _ e he

/-- A log whose answers are those of `ans` records `ans` at its inputs. -/
theorem extendHashCacheWithLog_apply (ans : QueryImpl HashSpec Id) :
    ∀ (log : QueryLog HashSpec) (c : QueryCache HashSpec) (x : HashInput),
      (∀ e ∈ log, e.2 = ans e.1) →
        extendHashCacheWithLog c log x = if ∃ e ∈ log, e.1 = x then some (ans x) else c x
  | [], c, x, _ => by simp [extendHashCacheWithLog]
  | ⟨i, o⟩ :: tail, c, x, h => by
    rw [extendHashCacheWithLog, extendHashCacheWithLog_apply ans tail _ x
      fun e he => h e (List.mem_cons_of_mem _ he)]
    have ho : o = ans i := h ⟨i, o⟩ List.mem_cons_self
    subst ho
    by_cases hx : ∃ e ∈ tail, e.1 = x
    · have hx' : ∃ e ∈ (⟨i, ans i⟩ :: tail : QueryLog HashSpec), e.1 = x := by
        obtain ⟨e, he, rfl⟩ := hx
        exact ⟨e, List.mem_cons_of_mem _ he, rfl⟩
      simp only [hx, hx', ↓reduceIte]
    · simp only [hx, ↓reduceIte]
      by_cases hix : i = x
      · subst hix
        have hx' : ∃ e ∈ (⟨i, ans i⟩ :: tail : QueryLog HashSpec), e.1 = i :=
          ⟨⟨i, ans i⟩, List.mem_cons_self, rfl⟩
        simp only [QueryCache.cacheQuery_self, hx', ↓reduceIte]
      · have hx' : ¬ ∃ e ∈ (⟨i, ans i⟩ :: tail : QueryLog HashSpec), e.1 = x := by
          rintro ⟨e, he, rfl⟩
          rcases List.mem_cons.1 he with rfl | he
          · exact hix rfl
          · exact hx ⟨e, he, rfl⟩
        rw [QueryCache.cacheQuery_of_ne _ _ (Ne.symm hix)]
        simp only [hx', ↓reduceIte]

/-- L3 (e): the replayed keygen log of a table is its keygen cache. -/
theorem hashCacheOfLog_eq_keygenCache (g : Table) :
    hashCacheOfLog (runLog (eagerAnswer g.coins g.answers) (keygenProgram g.coins)) =
      keygenCache g := by
  set ans := eagerAnswer g.coins g.answers
  have hlog := (oRun_answer (ans := ans) (fun _ _ h => eagerAnswer_of_keygenCache g h)
    (oRun_keygen g)).2
  ext1 x
  rw [hashCacheOfLog, extendHashCacheWithLog_apply ans _ ∅ x (runLog_snd ans _)]
  split_ifs with hx
  · obtain ⟨e, he, rfl⟩ := hx
    rw [hlog e he, runLog_snd ans _ e he]
  · rcases hk : keygenCache g x with _ | u
    · rfl
    · exfalso
      obtain ⟨pos, hpos, hkg, -⟩ := keygenAnswer_spec hk
      obtain ⟨e, he, hep⟩ := visits_keygen g pos hkg
      obtain ⟨pos', hpos', -, -⟩ := keygenAnswer_spec (hlog e he)
      have hpp : pos' = pos := by rw [← hep, ← hpos', posOf_honestInput]
      exact hx ⟨e, he, by rw [← hpos', hpp, hpos]⟩

/-- L3 (e): keygen's output under a table is the table's root and top searches. -/
theorem keygen_output_eq (g : Table) :
    evalWithAnswerFn (eagerAnswer g.coins g.answers) (keygenProgram g.coins) =
      ((publicKeyOfRest g.rest).root, fun b => Id.run (topSigned (M := Id) g b)) := by
  rw [(oRun_answer (fun _ _ h => eagerAnswer_of_keygenCache g h) (oRun_keygen g)).1]
  rfl

/-! ## A table is its coins and its answers -/

/-- The chain start of chain `c` in the coins. -/
def Coins.chainStart (κ : Coins) : ChainId → Digest
  | .inl (e, i) => κ.secret e i
  | .inr (b, i) => κ.topSecret b i

/-- The table of coins and answers.

A hidden value `C(c, mu + 1)` is the truncated answer at step `mu`.

A chain step's high half and the chain end are read off its answer. -/
noncomputable def tableOf (x : Coins × (Pos → HashOutput)) : Table
  | .inl (c, μ) =>
      if h : μ.val = 0 then x.1.chainStart c
      else truncateHash (x.2 (.chain c ⟨μ.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) μ.isLt⟩))
  | .inr .parameter => x.1.parameter
  | .inr (.topBase b) => x.1.topBase b
  | .inr (.chainHigh c s) => EthLib.Cryptography.HashSig.highDigest (x.2 (.chain c s))
  | .inr (.chainEndLow c) => truncateHash (x.2 (.chain c ⟨chainLength - 2, by decide⟩))
  | .inr (.off p) => x.2 (.off p)

/-- The high half of two joined digests is the first. -/
theorem highDigest_joinDigest (high low : Digest) :
    EthLib.Cryptography.HashSig.highDigest (EthLib.Cryptography.HashSig.joinDigest high low) =
      high :=
  congrArg Prod.fst (EthLib.Cryptography.HashSig.hashOutputEquivDigestPair.right_inv (high, low))

/-- An answer is its high half joined with its truncation. -/
theorem joinDigest_highDigest (u : HashOutput) :
    EthLib.Cryptography.HashSig.joinDigest (EthLib.Cryptography.HashSig.highDigest u)
      (truncateHash u) = u :=
  EthLib.Cryptography.HashSig.hashOutputEquivDigestPair.left_inv u

/-- The answer of a chain step joins its high half and the next chain value. -/
theorem readCell_chain (g : Table) (c : ChainId) (μ : ChainStep) :
    Id.run (readCell (M := Id) g (.chain c μ)) =
      EthLib.Cryptography.HashSig.joinDigest (g (.inr (.chainHigh c μ)))
        (Id.run (chainValue (M := Id) g c (stepNext μ))) := by
  unfold readCell chainValue readHid stepNext
  by_cases h : μ.val + 1 < chainLength - 1 <;> simp only [h, ↓reduceDIte] <;> rfl

/-- The table of a table's coins and answers is that table. -/
theorem tableOf_coins_answers (g : Table) : tableOf (g.coins, g.answers) = g := by
  funext d
  rcases d with ⟨c, ⟨_ | k, hk⟩⟩ | (_ | b | ⟨c, s⟩ | c | p)
  · rcases c with ⟨e, i⟩ | ⟨b, i⟩ <;> rfl
  · have hk' : k < chainLength - 1 := by omega
    change truncateHash (Id.run (readCell (M := Id) g (.chain c ⟨k, hk'⟩))) = _
    rw [truncateHash_readCell_chain]
    simp only [chainValue, stepNext, readHid, hk, ↓reduceDIte]
    rfl
  · rfl
  · rfl
  · change EthLib.Cryptography.HashSig.highDigest (Id.run (readCell (M := Id) g (.chain c s))) = _
    rw [readCell_chain, highDigest_joinDigest]
  · change truncateHash (Id.run (readCell (M := Id) g (.chain c ⟨chainLength - 2, by decide⟩))) =
      _
    rw [truncateHash_readCell_chain]
    rfl
  · rfl

/-- The coins of the table of `x` are the coins of `x`. -/
theorem tableOf_coins (x : Coins × (Pos → HashOutput)) : (tableOf x).coins = x.1 := by
  obtain ⟨⟨P, s, ts, tb⟩, T⟩ := x
  rfl

/-- The answers of the table of `x` are the answers of `x`. -/
theorem tableOf_answers (x : Coins × (Pos → HashOutput)) : (tableOf x).answers = x.2 := by
  funext pos
  rcases pos with ⟨c, μ⟩ | p
  · change Id.run (readCell (M := Id) (tableOf x) (.chain c μ)) = _
    rw [readCell_chain]
    have hlow : Id.run (chainValue (M := Id) (tableOf x) c (stepNext μ)) =
        truncateHash (x.2 (.chain c μ)) := by
      by_cases h : μ.val + 1 < chainLength - 1
      · simp only [chainValue, stepNext, readHid, h, ↓reduceDIte]
        show tableOf x (.inl (c, ⟨μ.val + 1, h⟩)) = _
        simp only [tableOf, Nat.add_one_ne_zero, ↓reduceDIte, Nat.add_sub_cancel]
      · simp only [chainValue, stepNext, h, ↓reduceDIte]
        have hμ : μ = ⟨chainLength - 2, by decide⟩ := Fin.ext (by have := μ.isLt; simp only; omega)
        subst hμ
        rfl
    rw [hlow]
    exact joinDigest_highDigest _
  · rfl

/-- L3 (f): a table is its coins and its answers. -/
theorem coins_answers_bijective : Function.Bijective fun g : Table => (g.coins, g.answers) :=
  Function.bijective_iff_has_inverse.2 ⟨tableOf, tableOf_coins_answers,
    fun x => Prod.ext (tableOf_coins x) (tableOf_answers x)⟩

/-! ## L3 -/

/-- L3: the logged keygen run from the empty cache is the eager honest table. -/
theorem keygen_eq_eager (κ : Coins) :
    ∀ y, Pr{let u ← (simulateQ randomOracle (keygenProgram κ).withQueryLog).run ∅}[u = y] =
      Pr{let u ← $ᵗ (Pos → HashOutput) >>= fun T =>
        pure ((evalWithAnswerFn (eagerAnswer κ T) (keygenProgram κ),
            runLog (eagerAnswer κ T) (keygenProgram κ)),
          hashCacheOfLog (runLog (eagerAnswer κ T) (keygenProgram κ)))}[u = y] := by
  intro y
  have hE : (simulateQ randomOracle (keygenProgram κ).withQueryLog).run' ∅ =ᵈ
      ($ᵗ (Pos → HashOutput) >>= fun T =>
        pure (evalWithAnswerFn (eagerAnswer κ T) (keygenProgram κ).withQueryLog)) :=
    evalDistEq_of_forall_prEvent_eq_output fun v =>
      (keygen_run_eq_relabel κ v).trans (relabel_run_eq_eager κ v)
  have hrun : Pr{let u ← (simulateQ randomOracle (keygenProgram κ).withQueryLog).run ∅}[u = y] =
      Pr{let u ← (fun v => (v, hashCacheOfLog v.2)) <$>
        (simulateQ randomOracle (keygenProgram κ).withQueryLog).run' ∅}[u = y] := by
    rw [StateT.run'_eq, Functor.map_map]
    refine (prEvent_congr_of_support _ _ _ fun r hr => ?_).trans (prEvent_map _ _ _).symm
    rw [show r = (r.1, hashCacheOfLog r.1.2) from
      Prod.ext rfl (withQueryLog_finalCache_eq_extendHashCacheWithLog _ ∅ r hr)]
  rw [hrun, (hE.map fun v => (v, hashCacheOfLog v.2)).prEvent_eq (· = y)]
  simp only [map_bind, map_pure, evalWithAnswerFn_withQueryLog]

/-! ## Keygen's coins and answers are one uniform table -/

/-- A uniform draw, then a draw uniform in law, paired, is a uniform pair. -/
theorem pair_evalDistEq {α β : Type} {iα : SampleableType α} {iβ : SampleableType β}
    {my : ProbComp β} (hy : my =ᵈ (@uniformSample β iβ)) :
    (do let a ← @uniformSample α iα; let b ← my; pure (a, b)) =ᵈ
      (@uniformSample (α × β) (@instSampleableTypeProd α β iα iβ)) :=
  (EvalDistEq.bind_right _ fun _ => hy.bind fun _ => EvalDistEq.rfl).trans
    (SampleableType.evalDistEq_uniformSample_pair_of_bijective (f := Prod.mk)
      ⟨fun _ _ h => h, fun z => ⟨z, rfl⟩⟩)

/-- Keygen's four coin draws and a uniform answer table make a uniform table. -/
theorem samples_tableOf :
    (do
      let P ← Concrete.samplePublicParameter
      let s ← Concrete.sampleSecret
      let ts ← Concrete.sampleTopSecret
      let tb ← Concrete.sampleTopBase
      let T ← $ᵗ (Pos → HashOutput)
      pure (tableOf (⟨P, s, ts, tb⟩, T))) =ᵈ ($ᵗ Table) := by
  have h1 : Concrete.samplePublicParameter =ᵈ ($ᵗ PublicParameter) := by
    unfold Concrete.samplePublicParameter
    exact uniform_evalDistEq _ _
  have h2 : Concrete.sampleSecret =ᵈ ($ᵗ (LeafIndex → ChainIndex → Digest)) := by
    unfold Concrete.sampleSecret
    exact uniform_evalDistEq _ _
  have h3 : Concrete.sampleTopSecret =ᵈ ($ᵗ (TopIndex → ChainIndex → Digest)) := by
    unfold Concrete.sampleTopSecret
    exact uniform_evalDistEq _ _
  have h4 : Concrete.sampleTopBase =ᵈ ($ᵗ (TopIndex → Randomness)) := by
    unfold Concrete.sampleTopBase
    exact uniform_evalDistEq _ _
  have hQ : (do
      let P ← $ᵗ PublicParameter
      let x ← (do
        let s ← $ᵗ (LeafIndex → ChainIndex → Digest)
        let y ← (do
          let ts ← $ᵗ (TopIndex → ChainIndex → Digest)
          let z ← (do
            let tb ← $ᵗ (TopIndex → Randomness)
            let T ← $ᵗ (Pos → HashOutput)
            pure (tb, T))
          pure (ts, z))
        pure (s, y))
      pure (P, x)) =ᵈ ($ᵗ (PublicParameter × ((LeafIndex → ChainIndex → Digest) ×
        ((TopIndex → ChainIndex → Digest) × ((TopIndex → Randomness) × (Pos → HashOutput)))))) :=
    pair_evalDistEq (pair_evalDistEq (pair_evalDistEq (pair_evalDistEq EvalDistEq.rfl)))
  -- The four draws, nested, are the coins.
  have hcoins : Function.Bijective fun q : PublicParameter × ((LeafIndex → ChainIndex → Digest) ×
      ((TopIndex → ChainIndex → Digest) × ((TopIndex → Randomness) × (Pos → HashOutput)))) =>
        ((⟨q.1, q.2.1, q.2.2.1, q.2.2.2.1⟩ : Coins), q.2.2.2.2) :=
    Function.bijective_iff_has_inverse.2
      ⟨fun x => (x.1.parameter, x.1.secret, x.1.topSecret, x.1.topBase, x.2), fun _ => rfl,
        fun _ => rfl⟩
  -- A table is its coins and its answers, and `tableOf` inverts that bijection.
  have htab : Function.Bijective tableOf := by
    have hl : Function.LeftInverse tableOf fun g : Table => (g.coins, g.answers) :=
      tableOf_coins_answers
    exact ⟨(hl.rightInverse_of_surjective coins_answers_bijective.2).injective, hl.surjective⟩
  have hbij := htab.comp hcoins
  refine ((h1.bind fun _ => h2.bind fun _ => h3.bind fun _ => h4.bind fun _ =>
    EvalDistEq.rfl).trans ?_).trans
      ((hQ.map _).trans (SampleableType.map_uniformSample_evalDistEq_of_bijective hbij))
  simp only [map_bind, map_pure, bind_assoc, pure_bind]
  exact EvalDistEq.rfl

/-- Keygen under the random oracle from the empty cache has the law of a uniform table's keys.

The output is the table's public key and secret key, with its keygen cache. -/
theorem keygen_evalDistEq :
    (simulateQ XmssSecurity.romImpl Concrete.precomputedKeygen).run ∅ =ᵈ
      (do
        let g ← $ᵗ Table
        pure ((publicKeyOfRest g.rest, g.secretKey), keygenCache g)) := by
  have hrun : (simulateQ XmssSecurity.romImpl Concrete.precomputedKeygen).run ∅ = (do
      let P ← Concrete.samplePublicParameter
      let s ← Concrete.sampleSecret
      let ts ← Concrete.sampleTopSecret
      let tb ← Concrete.sampleTopBase
      let r ← (simulateQ randomOracle (keygenProgram ⟨P, s, ts, tb⟩).withQueryLog).run ∅
      pure ((⟨r.1.1.1, P⟩, Concrete.precomputedSecretKey P s ts r.1.1.2 (hashCacheOfLog r.1.2)),
        r.2)) := by
    rw [Concrete.precomputedKeygen.eq_def]
    simp only [simulateQ_bind, StateT.run_bind, lift_sample_romImpl, lift_hash_romImpl,
      bind_map_left, simulateQ_pure, StateT.run_pure]
    rfl
  have hK (κ : Coins) := evalDistEq_of_forall_prEvent_eq_output (keygen_eq_eager κ)
  have hF (g : Table) :
      ((⟨(evalWithAnswerFn (eagerAnswer g.coins g.answers) (keygenProgram g.coins)).1,
          g.coins.parameter⟩,
        Concrete.precomputedSecretKey g.coins.parameter g.coins.secret g.coins.topSecret
          (evalWithAnswerFn (eagerAnswer g.coins g.answers) (keygenProgram g.coins)).2
          (hashCacheOfLog (runLog (eagerAnswer g.coins g.answers) (keygenProgram g.coins)))),
        hashCacheOfLog (runLog (eagerAnswer g.coins g.answers) (keygenProgram g.coins))) =
      ((publicKeyOfRest g.rest, g.secretKey), keygenCache g) := by
    rw [keygen_output_eq, hashCacheOfLog_eq_keygenCache]
    rfl
  rw [hrun]
  refine (EvalDistEq.bind_right _ fun P => EvalDistEq.bind_right _ fun s =>
    EvalDistEq.bind_right _ fun ts => EvalDistEq.bind_right _ fun tb =>
      (hK ⟨P, s, ts, tb⟩).bind fun _ => EvalDistEq.rfl).trans ?_
  have hR : (do let g ← $ᵗ Table; pure ((publicKeyOfRest g.rest, g.secretKey), keygenCache g)) =
      (fun g => ((publicKeyOfRest g.rest, g.secretKey), keygenCache g)) <$> ($ᵗ Table) := by
    rw [map_eq_bind_pure_comp]
    rfl
  rw [hR]
  refine EvalDistEq.trans ?_ (samples_tableOf.map fun g =>
    ((publicKeyOfRest g.rest, g.secretKey), keygenCache g))
  simp only [map_bind, map_pure, bind_assoc, pure_bind]
  refine EvalDistEq.bind_right _ fun P => EvalDistEq.bind_right _ fun s =>
    EvalDistEq.bind_right _ fun ts => EvalDistEq.bind_right _ fun tb =>
      EvalDistEq.bind_right _ fun T => ?_
  have := hF (tableOf (⟨P, s, ts, tb⟩, T))
  rw [tableOf_coins, tableOf_answers] at this
  rw [this]

variable (A : Adversary) in
/-- L3, game form: `G0'` is `G1`. -/
theorem G0_true_eq_G1 : Pr{let b ← G0 true A}[b = true] = Pr{let b ← G1 A}[b = true] := by
  have h : G0 true A =ᵈ G1 A := by
    unfold G0 G1
    refine (keygen_evalDistEq.bind fun _ => EvalDistEq.rfl).trans ?_
    simp only [bind_assoc, pure_bind]
    exact EvalDistEq.rfl
  exact h.prEvent_eq (· = true)

end XmssSecurity.Fresh
