module

public import EthLib.Cryptography.Proofs.Sphincs.Security.SphincsSecurity.GraphView.Secrets
public import EthLib.Cryptography.Proofs.Sphincs.Security.SphincsSecurity.Seed.Coupling

@[expose] public section

section

/-!
# Hash-call counts of the honest computations

This module counts the hash calls of the honest seeded computations on a fixed answer function.

It covers chains, one-time keys, tree and FORS nodes, encodings, message digests and signing.

Every chain start and every FORS secret is one `PRF` call.

So a one-time key costs `64 + 64 · 3 = 256` hash calls.

A FORS leaf costs its secret and its hash.
-/

open OracleComp OracleSpec

namespace SphincsSecurity.Security.Prefix

variable [Params]
open Concrete

attribute [local irreducible] encodingAttemptLimit digestAttemptLimit Seeded.treeNode
  Seeded.forsNode Seeded.forsKey Seeded.forsOpen Seeded.treePath Seeded.signLayer chainWalk
  deriveKey

def hashCalls {α : Type} (f : QueryImpl HashSpec Id) (computation : OracleComp HashSpec α) : Nat :=
  (queriedInputs f computation).length

omit [Params] in
@[simp] theorem hashCalls_pure {α : Type} (f : QueryImpl HashSpec Id) (value : α) :
    hashCalls f (pure value) = 0 := rfl

omit [Params] in
theorem hashCalls_bind {α β : Type} (f : QueryImpl HashSpec Id)
    (computation : OracleComp HashSpec α) (next : α → OracleComp HashSpec β) :
    hashCalls f (computation >>= next) = hashCalls f computation +
      hashCalls f (next (evalWithAnswerFn f computation)) := by
  simp only [hashCalls, queriedInputs_bind, List.length_append]

omit [Params] in
@[simp] theorem hashCalls_oracleHash (f : QueryImpl HashSpec Id) (input : HashInput) :
    hashCalls f (oracleHash input : OracleComp HashSpec HashOutput) = 1 := by
  change (queriedInputs f (liftM (HashSpec.query input) >>= fun answer => pure answer)).length = 1
  rw [queriedInputs_query_bind, queriedInputs_pure]
  rfl

@[simp] theorem hashCalls_tweakableHash (f : QueryImpl HashSpec Id)
    (parameter : PublicParameter) (domain : HashDomain) (payload : HashInput) :
    hashCalls f (tweakableHash parameter domain payload : OracleComp HashSpec Digest) = 1 := by
  simp only [hashCalls, queriedInputs_tweakableHash, List.length_singleton]

@[simp] theorem hashCalls_deriveKey (f : QueryImpl HashSpec Id)
    (parameter : PublicParameter) (domain : KeygenDomain) (seed : MasterSeed) :
    hashCalls f (deriveKey parameter domain seed : OracleComp HashSpec Digest) = 1 := by
  simp only [deriveKey, hashCalls_bind, hashCalls_oracleHash, hashCalls_pure, Nat.add_zero]

-- The body returns a `Digest`, not a `PublicParameter`, so `rw` cannot match the bind lemma.
omit [Params] in
@[simp] theorem hashCalls_derivePublicSeed (f : QueryImpl HashSpec Id) (seed : MasterSeed) :
    hashCalls f (derivePublicSeed seed : OracleComp HashSpec PublicParameter) = 1 :=
  (hashCalls_bind f (oracleHash (keySeedInput seed 0)) _).trans (by rw [hashCalls_oracleHash]; rfl)

omit [Params] in
@[simp] theorem hashCalls_derivePrf (f : QueryImpl HashSpec Id) (seed : MasterSeed) :
    hashCalls f (derivePrf seed : OracleComp HashSpec HashOutput) = 1 := by
  simp only [derivePrf, hashCalls_oracleHash]

omit [Params] in
theorem hashCalls_sequenceFin {α : Type} {n : Nat} (f : QueryImpl HashSpec Id)
    (computation : Fin n → OracleComp HashSpec α) :
    hashCalls f (sequenceFin computation) = ∑ i, hashCalls f (computation i) := by
  induction n with
  | zero => simp [sequenceFin]
  | succ n ih =>
      simp only [sequenceFin, hashCalls_bind, hashCalls_pure, Nat.add_zero, ih,
        Fin.sum_univ_succ]

theorem hashCalls_chainWalk (f : QueryImpl HashSpec Id) (parameter : PublicParameter)
    (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) (chain : ChainIndex)
    (start steps : Nat) (value : Digest) (hsteps : start + steps ≤ chainLength - 1) :
    hashCalls f (chainWalk parameter lay tree leaf chain start steps value :
      OracleComp HashSpec Digest) = steps := by
  induction steps generalizing start value with
  | zero => simp only [chainWalk, hashCalls_pure]
  | succ steps ih =>
      rw [chainWalk, hashCalls_bind, dite_eq_left (by omega), hashCalls_tweakableHash,
        ih _ _ (by omega)]

/-- The 64 chain starts of a one-time key cost 64 seed derivations. -/
theorem hashCalls_otsSecrets (f : QueryImpl HashSpec Id) (parameter : PublicParameter)
    (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) (seed : MasterSeed) :
    hashCalls f (Seeded.otsSecrets parameter lay tree leaf seed :
      OracleComp HashSpec (ChainIndex → Digest)) = 64 := by
  simp only [Seeded.otsSecrets, hashCalls_sequenceFin, hashCalls_deriveKey]
  decide

/-- A one-time key costs `64 + 64 · 3 = 256` calls. -/
theorem hashCalls_oneTimePublicKey (f : QueryImpl HashSpec Id) (parameter : PublicParameter)
    (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) (seed : MasterSeed) :
    hashCalls f (Seeded.oneTimePublicKey parameter lay tree leaf seed :
      OracleComp HashSpec (ChainIndex → Digest)) = 256 := by
  simp only [Seeded.oneTimePublicKey, hashCalls_sequenceFin, hashCalls_bind, hashCalls_otsSecrets]
  have walk (chain : ChainIndex) (value : Digest) :
      hashCalls f (chainWalk parameter lay tree leaf chain 0 (chainLength - 1) value :
        OracleComp HashSpec Digest) = chainLength - 1 :=
    hashCalls_chainWalk f parameter lay tree leaf chain 0 (chainLength - 1) value (by omega)
  simp only [walk]
  decide

theorem hashCalls_treeNode (f : QueryImpl HashSpec Id) (parameter : PublicParameter)
    (lay : Layer) (tree : TreeIndex) (seed : MasterSeed) (level nodeIdx : Nat) :
    hashCalls f (Seeded.treeNode parameter lay tree seed level nodeIdx :
      OracleComp HashSpec Digest) =
      258 * 2 ^ level - 1 := by
  induction level generalizing nodeIdx with
  | zero =>
      simp [Seeded.treeNode_zero, Seeded.treeLeaf, hashCalls_bind, hashCalls_oneTimePublicKey,
        leafHash]
  | succ level ih =>
      simp only [Seeded.treeNode_succ, hashCalls_bind, ih, hashCalls_tweakableHash]
      have hpos : 0 < 2 ^ level := Nat.two_pow_pos level
      rw [pow_succ]
      omega

/-- A FORS node at level `level ≤ a` costs `3 · 2^level - 1` hash calls.

Each of its `2^level` leaves costs a secret and a hash, and each node above them costs one hash. -/
theorem hashCalls_forsNode (f : QueryImpl HashSpec Id) (parameter : PublicParameter)
    (index : Index) (κ : FTree) (seed : MasterSeed) (level node : Nat)
    (hlevel : level ≤ forsHeight) :
    hashCalls f (Seeded.forsNode parameter index κ seed level node : OracleComp HashSpec Digest) =
      3 * 2 ^ level - 1 := by
  induction level generalizing node with
  | zero =>
      rw [Seeded.forsNode_zero, Seeded.forsLeaf, hashCalls_bind, Seeded.forsSecret,
        hashCalls_deriveKey, forsLeafHash, hashCalls_tweakableHash]
      rfl
  | succ level ih =>
      rw [Seeded.forsNode_succ, hashCalls_bind, hashCalls_bind, dite_eq_left (by omega),
        hashCalls_tweakableHash, ih _ (by omega), ih _ (by omega)]
      have hp : 0 < 2 ^ level := Nat.two_pow_pos level
      rw [pow_succ]
      omega

/-- The FORS public key of `k` trees of height `a` costs `k · (3 · 2^a - 1) + 1` hash calls.

Each tree costs `3 · 2^a - 1` calls up to its root, and `T_k` of the roots costs one more. -/
theorem hashCalls_forsKey (f : QueryImpl HashSpec Id) (parameter : PublicParameter)
    (index : Index) (seed : MasterSeed) :
    hashCalls f (Seeded.forsKey parameter index seed : OracleComp HashSpec Digest) =
      forsTrees * (3 * 2 ^ forsHeight - 1) + 1 := by
  have hroot (κ : FTree) :
      hashCalls f (Seeded.forsNode parameter index κ seed forsHeight 0 :
        OracleComp HashSpec Digest) =
        3 * 2 ^ forsHeight - 1 :=
    hashCalls_forsNode f parameter index κ seed forsHeight 0 le_rfl
  rw [Seeded.forsKey, hashCalls_bind, hashCalls_sequenceFin, forsPublicKey,
    hashCalls_tweakableHash]
  simp only [hroot, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

theorem hashCalls_encode (f : QueryImpl HashSpec Id) (parameter : PublicParameter)
    (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) (message : HashInput)
    (counter : Counter) :
    hashCalls f (encode parameter lay tree leaf message counter :
      OracleComp HashSpec (Option Encoding)) = 1 := by
  simp only [encode, hashCalls_bind, hashCalls_tweakableHash, hashCalls_pure, Nat.add_zero]

/-- The cost of running the computations from the last index down, through the first failure. -/
def seqCost : {n : Nat} → (Fin n → Bool) → (Fin n → Nat) → Nat
  | 0, _, _ => 0
  | _ + 1, ok, cost =>
      cost (Fin.last _) + if ok (Fin.last _) then
        seqCost (fun i => ok i.castSucc) (fun i => cost i.castSucc) else 0

omit [Params] in
/-- Scaling every step's cost scales the cost of the sequence. -/
theorem seqCost_mul : ∀ {n : Nat} (ok : Fin n → Bool) (scale : ℕ) (cost : Fin n → Nat),
    seqCost ok (fun i => scale * cost i) = scale * seqCost ok cost
  | 0, _, _, _ => rfl
  | _ + 1, ok, scale, cost => by
      simp only [seqCost, seqCost_mul _ scale, Nat.mul_add]
      split <;> simp

omit [Params] in
/-- A sequence of steps that each cost nothing costs nothing. -/
theorem seqCost_zero : ∀ {n : Nat} (ok : Fin n → Bool), seqCost ok (fun _ => 0) = 0
  | 0, _ => rfl
  | _ + 1, ok => by simp [seqCost, seqCost_zero]

theorem hashCalls_messageDigestCall (f : QueryImpl HashSpec Id) (parameter : PublicParameter)
    (root : Digest) (message : Message) (randomness : Randomness) (call : DigestCall) :
    hashCalls f (messageDigestCall parameter root message randomness call :
      OracleComp HashSpec HashOutput) = 1 :=
  hashCalls_oracleHash f _

theorem hashCalls_messageDigest (f : QueryImpl HashSpec Id) (parameter : PublicParameter)
    (root : Digest) (message : Message) (randomness : Randomness) :
    hashCalls f (messageDigest parameter root message randomness :
      OracleComp HashSpec MessageDigest) = digestCalls := by
  simp only [messageDigest, hashCalls_bind, hashCalls_sequenceFin, hashCalls_messageDigestCall,
    hashCalls_pure, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one,
    Nat.add_zero]

theorem hashCalls_signAttempt (f : QueryImpl HashSpec Id) (sk : Seeded.SecretKey)
    (message : Message) (randomness : Randomness) :
    hashCalls f (Seeded.signAttempt sk message randomness :
      OracleComp HashSpec (Option Index)) = 1 := by
  rw [Seeded.signAttempt, hashCalls_bind, hashCalls_messageDigestCall]
  split <;> rfl

end SphincsSecurity.Security.Prefix

end

section

/-!
Counting the hash calls of a lifted hash computation in the fixed-function world.

On a fixed answer function, the count returns the value together with its number of hash calls.
-/

open OracleComp OracleSpec

namespace SphincsSecurity.Security.Prefix

variable [Params]
open Concrete
open EthLib.Cryptography.HashSig (counted counted_pure counted_query_bind countHashQueries
  countHashQueries_pure countHashQueries_query_bind)
open EthLib.Cryptography.SufCma (isHashCall_inr)

attribute [local irreducible] encodingAttemptLimit digestAttemptLimit Seeded.finishSign
  Seeded.signAttempt

omit [Params] in
theorem countHashQueries_lift_hash {α : Type} (computation : OracleComp HashSpec α) :
    countHashQueries (liftM computation : OracleComp OracleWorld α) =
    (liftM (counted (fun _ => True) computation) : OracleComp OracleWorld (α × Nat)) := by
  induction computation using OracleComp.inductionOn with
  | pure value => simp only [liftM_pure, countHashQueries_pure, counted_pure]
  | query_bind input next ih =>
      simp only [liftM_bind]
      change countHashQueries
          (liftM (OracleWorld.query (.inr input)) >>= fun output => liftM (next output)) = _
      simp only [countHashQueries_query_bind, counted_query_bind, isHashCall_inr, ite_true, ih,
        liftM_bind, liftM_pure]
      rfl

omit [Params] in
theorem eval_counted_hash {α : Type} (f : QueryImpl HashSpec Id)
    (computation : OracleComp HashSpec α) :
    evalWithAnswerFn f (counted (fun _ => True) computation) =
      (evalWithAnswerFn f computation, hashCalls f computation) := by
  induction computation using OracleComp.inductionOn with
  | pure value => rfl
  | query_bind input next ih =>
      simp only [counted_query_bind, evalWithAnswerFn_bind, evalWithAnswerFn_pure,
        show evalWithAnswerFn f (liftM (HashSpec.query input)) = f input from
          simulateQ_spec_query f input,
        ih, ite_true]
      simp only [hashCalls, queriedInputs_query_bind, List.length_cons, Nat.add_comm]

omit [Params] in
theorem fixedHashWorld_countHashQueries_lift_hash {α : Type} (f : QueryImpl HashSpec Id)
    (computation : OracleComp HashSpec α) :
    simulateQ (fixedHashWorld f)
        (countHashQueries (liftM computation : OracleComp OracleWorld α)) =
      pure (evalWithAnswerFn f computation, hashCalls f computation) := by
  rw [countHashQueries_lift_hash, fixedHashWorld_lift_hash, eval_counted_hash]

end SphincsSecurity.Security.Prefix

end

section

/-!
The exact hash cost of key generation: `PK.seed`, `SK.prf`, the top kept subtree and its spine.

Key generation costs `258 · 2^k + 1 + 2 · (h - k)` hash calls.

Here `h` is the height of the top layer and `k` is the height of its kept subtree.
-/

open OracleComp OracleSpec

namespace SphincsSecurity.Security.Prefix

variable [Params]
open Concrete Completeness SeedModel

attribute [local irreducible] Seeded.treeNode Seeded.spineNode Seeded.treeRoot
  programCache

theorem hashCalls_spineNode (f : QueryImpl HashSpec Id) (parameter : PublicParameter)
    (lay : Layer) (tree : TreeIndex) (seed : MasterSeed) (steps : Nat)
    (hsteps : steps ≤ layerHeight lay - keptHeight lay) :
    hashCalls f (Seeded.spineNode parameter lay tree seed steps : OracleComp HashSpec Digest) =
      (258 * 2 ^ keptHeight lay - 1) + 2 * steps := by
  induction steps with
  | zero => simp only [Seeded.spineNode, hashCalls_treeNode, Nat.mul_zero, Nat.add_zero]
  | succ steps ih =>
      have hkl := Completeness.keptHeight_le lay
      have hll := layerHeight_le lay
      have hlevel : keptHeight lay + steps < maxLayerHeight := by omega
      rw [Seeded.spineNode, hashCalls_bind, ih (by omega), hashCalls_bind]
      simp only [Seeded.surrogate, dite_eq_left hlevel, hashCalls_deriveKey]
      split <;> rw [hashCalls_tweakableHash] <;> omega

/-- The cost of a layer's tree root: its kept part and its spine. -/
theorem hashCalls_treeRoot (f : QueryImpl HashSpec Id) (parameter : PublicParameter)
    (lay : Layer) (tree : TreeIndex) (seed : MasterSeed) :
    hashCalls f (Seeded.treeRoot parameter lay tree seed : OracleComp HashSpec Digest) =
      (258 * 2 ^ keptHeight lay - 1) + 2 * (layerHeight lay - keptHeight lay) := by
  rw [Seeded.treeRoot, hashCalls_spineNode f _ _ _ seed _ (le_refl _)]

/-- The hash calls of key generation: `PK.seed`, `SK.prf`, the top kept subtree and its spine. -/
def keygenHashCost : Nat :=
  258 * 2 ^ keptHeight topLayer + 1 + 2 * (layerHeight topLayer - keptHeight topLayer)

theorem hashCalls_keygenFromSeed (f : QueryImpl HashSpec Id) (seed : MasterSeed) :
    hashCalls f (Seeded.keygenFromSeed seed) = keygenHashCost := by
  unfold keygenHashCost
  simp only [Seeded.keygenFromSeed, hashCalls_bind, hashCalls_derivePublicSeed,
    hashCalls_derivePrf, hashCalls_treeRoot, hashCalls_pure, Nat.add_zero]
  have := Nat.two_pow_pos (keptHeight topLayer)
  omega

end SphincsSecurity.Security.Prefix

end

section

/-!
The fixed-function cost world, where a private draw costs nothing and a hash call costs one.

Mapping the base monad commutes with query logging and with lifting.
-/

open OracleComp OracleSpec

namespace SphincsSecurity.Security.Prefix

variable [Params]
open Concrete Completeness SeedModel
open SeedCoupling
open EthLib.Cryptography.HashSig (counted counted_pure counted_query_bind countHashQueries
  countHashQueries_pure countHashQueries_query_bind)
open EthLib.Cryptography.SufCma (isHashCall_inr)

set_option maxHeartbeats 40000
attribute [local irreducible] digestAttemptLimit encodingAttemptLimit

noncomputable def fixedWorldCost (f : QueryImpl HashSpec Id) :
    QueryImpl OracleWorld (AddWriterT Nat ProbComp) :=
  (fixedHashWorld f).withAddCost EthLib.Cryptography.SufCma.hashCost

omit [Params] in
theorem map_logging_query {I J : Type} {spec : OracleSpec I} {target : OracleSpec J}
    {m : Type → Type} [Monad m] [LawfulMonad m]
    (outer : QueryImpl target m) (inner : QueryImpl spec (OracleComp target)) (input : I) :
    (outer.writerTMapBase inner.withLogging) input =
      (QueryImpl.withLogging (spec := spec) (fun t => simulateQ outer (inner t))) input := by
  apply WriterT.ext
  simp only [QueryImpl.writerTMapBase, QueryImpl.run_withLogging_apply]
  change simulateQ outer (inner input >>= fun output =>
    pure (output, (show QueryLog spec from [⟨input, output⟩]))) = _
  simp only [simulateQ_bind, simulateQ_pure]

omit [Params] in
theorem map_lift_query {I J : Type} {spec : OracleSpec I} {target : OracleSpec J}
    {m : Type → Type} [Monad m] [LawfulMonad m]
    {log : Type} [EmptyCollection log] [Append log]
    (outer : QueryImpl target m) (inner : QueryImpl spec (OracleComp target)) (input : I) :
    (outer.writerTMapBase (inner.liftTarget (WriterT log (OracleComp target)))) input =
      (liftM (simulateQ outer (inner input)) : WriterT log m (spec.Range input)) := by
  apply WriterT.ext
  change simulateQ outer ((fun output => (output, (∅ : log))) <$> inner input) = _
  rw [simulateQ_map]
  rfl

end SphincsSecurity.Security.Prefix

end
