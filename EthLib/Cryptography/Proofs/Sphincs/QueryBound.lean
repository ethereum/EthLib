module

public import EthLib.Cryptography.Sphincs
public import EthLib.Cryptography.Proofs.Sphincs.Constants
public import EthLib.Cryptography.Proofs.Sphincs.TweakableHash
public import EthLib.Cryptography.Proofs.Sphincs.Encoding
public import EthLib.Cryptography.Proofs.Sphincs.Digest
public import EthLib.Cryptography.Proofs.Sphincs.Serialization
public import EthLib.Cryptography.Proofs.Merkle.QueryBound
public import EthLib.Cryptography.Proofs.QueryAvoidance

/-!
# Proofs: the charges of leanSPHINCS key generation, signing and verification

A charge bounds the total weight of the oracle calls on every path of a computation.

Each call of `H` on `n` bytes is charged at most `w n`, a weight that depends only on `n`.

Every hash input has a fixed length: 44, 64, 68, 80, 84, 93, 432 or 1072 bytes.

So each algorithm is charged a fixed sum of these weights.
-/

@[expose] public section

namespace EthLib.Cryptography.Sphincs

open OracleSpec OracleComp
open EthLib.Cryptography.Sphincs.Constants

open PFunctor.FreeM (IsChargeBound isChargeBound_pure isChargeBound_map_iff' wpFold)
open PFunctor (OpSpec)

/- Concrete heights and trial counts would let Lean unfold whole trees and searches.

So they stay opaque. -/
attribute [local irreducible] MAX_COUNTER_TRIALS TOP_HEIGHT LOWER_HEIGHT FORS_HEIGHT

section Charge

variable {ι : Type} {spec : OracleSpec ι} {c : ι → ℕ} {w : ℕ → ℕ}
  {H : ByteArray → OracleComp spec (Vector UInt8 32)} {prf : Prf (OracleComp spec)}

/-! ## Tweakable hashes -/

/-- A tweakable hash call is one call of `H` on `48` bytes more than its payload. -/
theorem isChargeBound_th (hH : ∀ x, IsChargeBound (H x) c (w x.size)) (pkSeed : PkSeed)
    (adrs : Adrs) (payload : ByteArray) {k : ℕ} (hk : PREFIX_LEN + payload.size = k) :
    IsChargeBound (th H pkSeed adrs payload) c (w k) := by
  have h := hH (thInput pkSeed adrs payload)
  rw [size_thInput, hk] at h
  exact (h.bind fun _ => isChargeBound_pure (B := 0) _).mono le_rfl

/-- A derivation from `SK.seed` is one call of `H` on `80` bytes. -/
theorem isChargeBound_prf (hH : ∀ x, IsChargeBound (H x) c (w x.size)) (pkSeed : PkSeed)
    (skSeed : Seed) (adrs : Adrs) :
    IsChargeBound (Sphincs.prf H pkSeed skSeed adrs) c (w 80) := by
  have h := hH (thInput pkSeed adrs (packBytes skSeed))
  rw [size_thInput_seed] at h
  exact (h.bind fun _ => isChargeBound_pure (B := 0) _).mono le_rfl

/-- A node hash of a layer's tree is one call of `H` on `80` bytes. -/
theorem isChargeBound_nodeHash (hH : ∀ x, IsChargeBound (H x) c (w x.size)) (pkSeed : PkSeed)
    (layer : Layer) (tree : Nat) (p : Merkle.Position) (left right : Digest) :
    IsChargeBound (nodeHash H pkSeed layer tree p left right) c (w 80) :=
  isChargeBound_th hH _ _ _ (by simp only [ByteArray.size_append, Base.size_packBytes]; rfl)

/-- A chain step is one call of `H` on `64` bytes. -/
theorem isChargeBound_chainStep (hH : ∀ x, IsChargeBound (H x) c (w x.size)) (pkSeed : PkSeed)
    (key : OtsKey) (i : Fin V) (mu : Fin (CHAIN_LENGTH - 1)) (value : Digest) :
    IsChargeBound (chainStep H pkSeed key i mu value) c (w 64) :=
  isChargeBound_th hH _ _ _ (by simp only [Base.size_packBytes]; rfl)

/-- The leaf hash of a one-time key is one call of `H` on `1072` bytes. -/
theorem isChargeBound_otsLeafHash (hH : ∀ x, IsChargeBound (H x) c (w x.size))
    (pkSeed : PkSeed) (key : OtsKey) (ends : Vector Digest V) :
    IsChargeBound (otsLeafHash H pkSeed key ends) c (w 1072) :=
  isChargeBound_th hH _ _ _ (by simp only [size_packDigests]; rfl)

/-- An encoding is one call of `H` on `68` bytes. -/
theorem isChargeBound_encode (hH : ∀ x, IsChargeBound (H x) c (w x.size)) (pkSeed : PkSeed)
    (key : OtsKey) (msg : Digest) (counter : UInt32) :
    IsChargeBound (encode H pkSeed key msg counter) c (w 68) :=
  (isChargeBound_map_iff' _ _).2
    (isChargeBound_th hH _ _ _ (by simp only [ByteArray.size_append, Base.size_packBytes]; rfl))

/-- A FORS leaf hash is one call of `H` on `64` bytes. -/
theorem isChargeBound_forsLeafHash (hH : ∀ x, IsChargeBound (H x) c (w x.size))
    (pkSeed : PkSeed) (idx : Nat) (kappa : Fin FORS_TREES) (s : Nat) (secret : Digest) :
    IsChargeBound (forsLeafHash H pkSeed idx kappa s secret) c (w 64) :=
  isChargeBound_th hH _ _ _ (by simp only [Base.size_packBytes]; rfl)

/-- A FORS node hash is one call of `H` on `80` bytes. -/
theorem isChargeBound_forsNodeHash (hH : ∀ x, IsChargeBound (H x) c (w x.size))
    (pkSeed : PkSeed) (idx : Nat) (kappa : Fin FORS_TREES) (p : Merkle.Position)
    (left right : Digest) :
    IsChargeBound (forsNodeHash H pkSeed idx kappa p left right) c (w 80) :=
  isChargeBound_th hH _ _ _ (by simp only [ByteArray.size_append, Base.size_packBytes]; rfl)

/-- `T_k` over the 24 FORS roots is one call of `H` on `432` bytes. -/
theorem isChargeBound_forsPkFromRoots (hH : ∀ x, IsChargeBound (H x) c (w x.size))
    (pkSeed : PkSeed) (idx : Nat) (roots : Vector Digest FORS_TREES) :
    IsChargeBound (forsPkFromRoots H pkSeed idx roots) c (w 432) :=
  isChargeBound_th hH _ _ _ (by simp only [size_packDigests]; rfl)

/-! ## The calls outside the tweakable hash -/

/-- The 93 bytes `PRF_msg` hashes: `SK.prf | opt_rand | M'`. -/
def randomizerInput (skPrf : HashOutput) (optRand : PkSeed) (msg : Message) : ByteArray :=
  packBytes skPrf ++ packBytes optRand ++ framedMessage msg

/-- The key expansion's input has 44 bytes: 11 for the name, 32 for `SK.seed`, 1 for the domain. -/
theorem size_expandInput (seed : Seed) (domain : UInt8) : (expandInput seed domain).size = 44 := by
  rw [expandInput, ByteArray.size_append, ByteArray.size_append, Base.size_packBytes, seed_tag_eq]
  rfl

/-- `PRF_msg`'s input has `32 + 16 + 45 = 93` bytes. -/
theorem size_randomizerInput (skPrf : HashOutput) (optRand : PkSeed) (msg : Message) :
    (randomizerInput skPrf optRand msg).size = 93 := by
  rw [randomizerInput, framedMessage, ByteArray.size_append, ByteArray.size_append,
    ByteArray.size_append, ByteArray.size_append, Base.size_packBytes, Base.size_packBytes,
    Base.size_packBytes, seed_tag_eq]
  rfl

/-- The key expansion is two calls of `H` on `44` bytes. -/
theorem isChargeBound_expandKey (hH : ∀ x, IsChargeBound (H x) c (w x.size)) (seed : Seed) :
    IsChargeBound (expandKey H seed) c (2 * w 44) := by
  unfold expandKey
  refine ((hH _).bind fun _ => (hH _).bind fun _ => isChargeBound_pure (B := 0) _).mono
    (le_of_eq ?_)
  rw [size_expandInput, size_expandInput]
  omega

/-- The randomizer is one call of `H` on `93` bytes. -/
theorem isChargeBound_prfMsg (hH : ∀ x, IsChargeBound (H x) c (w x.size)) (skPrf : HashOutput)
    (optRand : PkSeed) (msg : Message) :
    IsChargeBound (prfMsg H skPrf optRand msg) c (w 93) := by
  unfold prfMsg
  have h := hH (randomizerInput skPrf optRand msg)
  rw [size_randomizerInput] at h
  exact (h.bind fun _ => isChargeBound_pure (B := 0) _).mono le_rfl

/-- The message digest is two calls of `H` on `84` bytes. -/
theorem isChargeBound_hMsg (hH : ∀ x, IsChargeBound (H x) c (w x.size)) (rho : Randomizer)
    (pkSeed : PkSeed) (pkRoot : Digest) (msg : Message) :
    IsChargeBound (hMsg H rho pkSeed pkRoot msg) c (2 * w 84) := by
  unfold hMsg hMsgCalls
  refine ((isChargeBound_ofFnInOrder_const (n := w 84) DIGEST_CALLS _ fun i => ?_).bind fun _ =>
    isChargeBound_pure (B := 0) _).mono (le_of_eq (by rw [Nat.add_zero, digest_calls_eq.1]))
  have h := hH (hMsgInput rho pkSeed pkRoot msg i.val)
  rwa [size_hMsgInput] at h

/-! ## One-time keys -/

/-- The starts of a key's chains are `64` derivations. -/
theorem isChargeBound_chainStarts (hprf : ∀ adrs, IsChargeBound (prf adrs) c (w 80))
    (key : OtsKey) : IsChargeBound (chainStarts prf key) c (64 * w 80) :=
  isChargeBound_ofFnInOrder_const V _ fun _ => hprf _

/-- A walk of `steps` steps on a chain is `steps` calls of `H` on `64` bytes. -/
theorem isChargeBound_sphincsChain (hH : ∀ x, IsChargeBound (H x) c (w x.size))
    (pkSeed : PkSeed) (key : OtsKey) (i : Fin V) (start steps : Nat)
    (h : start + steps < CHAIN_LENGTH) (value : Digest) :
    IsChargeBound (chain H pkSeed key i start steps h value) c (steps * w 64) :=
  isChargeBound_chain _ (fun _ _ => isChargeBound_chainStep hH _ _ _ _ _) _ _ _ _

/-- A key's leaf is `64` derivations, `192` chain steps and its leaf hash. -/
theorem isChargeBound_otsPublicLeaf (hH : ∀ x, IsChargeBound (H x) c (w x.size))
    (hprf : ∀ adrs, IsChargeBound (prf adrs) c (w 80)) (pkSeed : PkSeed) (key : OtsKey) :
    IsChargeBound (otsPublicLeaf H pkSeed prf key) c (64 * w 80 + 192 * w 64 + w 1072) :=
  ((isChargeBound_chainStarts hprf key).bind fun _ =>
    (isChargeBound_ofFnInOrder_const V _ fun _ =>
      isChargeBound_sphincsChain hH _ _ _ _ _ _ _).bind fun _ =>
        isChargeBound_otsLeafHash hH _ _ _).mono
    (le_of_eq (by simp only [V, CHAIN_LENGTH]; ring))

/-- A codeword leaves `3 * 64 - 128 = 64` steps above the positions its digits name. -/
theorem sum_steps_of_sum {x : Codeword} (h : ∑ i : Fin V, (x[i] : Nat) = TARGET_SUM) :
    ∑ i : Fin V, (CHAIN_LENGTH - 1 - (x[i] : Nat)) = CHAIN_HASHES := by
  have hle : ∀ i : Fin V, (x[i] : Nat) ≤ CHAIN_LENGTH - 1 := fun i => by
    have := x[i].isLt
    omega
  have hsum : ∑ i : Fin V, (CHAIN_LENGTH - 1 - (x[i] : Nat)) + ∑ i : Fin V, (x[i] : Nat)
      = V * (CHAIN_LENGTH - 1) := by
    rw [← Finset.sum_add_distrib, Finset.sum_congr rfl fun i _ => Nat.sub_add_cancel (hle i),
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  rw [h] at hsum
  rw [← chain_hashes_eq]
  omega

/-- The counter search is one encoding per trial. -/
theorem isChargeBound_findCounter (hH : ∀ x, IsChargeBound (H x) c (w x.size)) (pkSeed : PkSeed)
    (key : OtsKey) (msg : Digest) (start fuel : Nat) :
    IsChargeBound (Internal.findCounter H pkSeed key msg start fuel) c (fuel * w 68) :=
  isChargeBound_findFirst _ _ (fun _ => isChargeBound_encode hH _ _ _ _) start fuel

/-- Every codeword an encoding gives has the digit sum `128`. -/
theorem wpFold_encode (pkSeed : PkSeed) (key : OtsKey) (msg : Digest) (counter : UInt32) :
    wpFold (OpSpec.demonic _) (encode H pkSeed key msg counter)
      fun r => ∀ x, r = some x → ∑ i : Fin V, (x[i] : Nat) = TARGET_SUM := by
  rw [encode, PFunctor.FreeM.wpFold_map]
  exact (PFunctor.FreeM.wpFold_demonic_iff_allOutputs _ _).2 fun _ _ _ h => sum_of_codeword h

/-- Every codeword the search returns has the digit sum `128`. -/
theorem wpFold_findCounter (pkSeed : PkSeed) (key : OtsKey) (msg : Digest) (start fuel : Nat) :
    wpFold (OpSpec.demonic _) (Internal.findCounter H pkSeed key msg start fuel)
      fun r => ∀ counter x, r = some (counter, x) → ∑ i : Fin V, (x[i] : Nat) = TARGET_SUM :=
  wpFold_findFirst _ _ (fun _ => wpFold_encode pkSeed key msg _) _ _

/-- A one-time signature is at most `2^32` encodings, `64` derivations and `128` chain steps. -/
theorem isChargeBound_otsSign (hH : ∀ x, IsChargeBound (H x) c (w x.size))
    (hprf : ∀ adrs, IsChargeBound (prf adrs) c (w 80)) (pkSeed : PkSeed) (key : OtsKey)
    (msg : Digest) :
    IsChargeBound (otsSign H pkSeed prf key msg) c
      (MAX_COUNTER_TRIALS * w 68 + 64 * w 80 + 128 * w 64) := by
  unfold otsSign
  refine ((isChargeBound_findCounter hH pkSeed key msg 0 MAX_COUNTER_TRIALS).bind_of_wpFold
    (B₂ := 64 * w 80 + 128 * w 64) (wpFold_findCounter pkSeed key msg 0 MAX_COUNTER_TRIALS)
    fun r hr => ?_).mono (le_of_eq (Nat.add_assoc _ _ _).symm)
  rcases r with _ | ⟨counter, x⟩
  · exact isChargeBound_pure _
  · have hsum := hr counter x rfl
    have hchains (starts : Vector Digest V) : IsChargeBound
        (ofFnInOrder V fun i => chain H pkSeed key i 0 x[i] (by simp) starts[i]) c
        (∑ i : Fin V, (x[i] : Nat) * w 64) :=
      isChargeBound_ofFnInOrder V _ _ fun i =>
        isChargeBound_sphincsChain hH pkSeed key i 0 x[i] _ starts[i]
    refine ((isChargeBound_chainStarts hprf key).bind fun starts =>
      (hchains starts).bind fun _ => isChargeBound_pure (B := 0) _).mono (le_of_eq ?_)
    -- The chains walk to the digits of a codeword, which sum to `128`.
    rw [← Finset.sum_mul, hsum]
    rfl

/-- The leaf of a one-time signature is an encoding, `64` chain steps and the leaf hash. -/
theorem isChargeBound_otsLeaf (hH : ∀ x, IsChargeBound (H x) c (w x.size)) (pkSeed : PkSeed)
    (key : OtsKey) (msg : Digest) (counter : UInt32) (y : Vector Digest V) :
    IsChargeBound (otsLeaf H pkSeed key msg counter y) c (w 68 + 64 * w 64 + w 1072) := by
  unfold otsLeaf
  refine ((isChargeBound_encode hH pkSeed key msg counter).bind_of_wpFold
    (B₂ := 64 * w 64 + w 1072) (wpFold_encode pkSeed key msg counter) fun r hr => ?_).mono
    (le_of_eq (Nat.add_assoc _ _ _).symm)
  rcases r with _ | x
  · exact isChargeBound_pure _
  · refine ((isChargeBound_ofFnInOrder V _
      (fun i => (CHAIN_LENGTH - 1 - x[i]) * w 64) fun i =>
        isChargeBound_sphincsChain hH pkSeed key i _ _ _ y[i]).bind fun _ =>
      (isChargeBound_otsLeafHash hH pkSeed key _).bind fun _ =>
        isChargeBound_pure (B := 0) _).mono (le_of_eq ?_)
    -- The chains walk `3 * 64 - 128 = 64` steps from the digits of a codeword to the ends.
    rw [← Finset.sum_mul, sum_steps_of_sum (hr x rfl)]
    rfl

/-! ## Trees of the hypertree -/

/-- A layer's tree of height `h` is `2^h` leaves and `2^h - 1` node hashes. -/
theorem isChargeBound_buildTree (hH : ∀ x, IsChargeBound (H x) c (w x.size))
    (hprf : ∀ adrs, IsChargeBound (prf adrs) c (w 80)) (pkSeed : PkSeed) (layer : Layer)
    (tree : Nat) :
    IsChargeBound (buildTree H pkSeed prf layer tree) c
      (2 ^ layer.height * (64 * w 80 + 192 * w 64 + w 1072) + (2 ^ layer.height - 1) * w 80) :=
  Merkle.isChargeBound_build (fun _ => isChargeBound_otsPublicLeaf hH hprf _ _)
    (fun _ _ _ => isChargeBound_nodeHash hH _ _ _ _ _ _) ⟨layer.height, 0⟩

/-- Computing only a layer's root is charged the same bound as building its tree. -/
theorem isChargeBound_treeRoot (hH : ∀ x, IsChargeBound (H x) c (w x.size))
    (hprf : ∀ adrs, IsChargeBound (prf adrs) c (w 80)) (pkSeed : PkSeed) (layer : Layer)
    (tree : Nat) :
    IsChargeBound (treeRoot H pkSeed prf layer tree) c
      (2 ^ layer.height * (64 * w 80 + 192 * w 64 + w 1072) + (2 ^ layer.height - 1) * w 80) :=
  Merkle.isChargeBound_node (fun _ => isChargeBound_otsPublicLeaf hH hprf _ _)
    (fun _ _ _ => isChargeBound_nodeHash hH _ _ _ _ _ _) ⟨layer.height, 0⟩

/-- A layer's root from a one-time signature is its leaf and one node hash per height. -/
theorem isChargeBound_layerRoot (hH : ∀ x, IsChargeBound (H x) c (w x.size)) (pkSeed : PkSeed)
    (layer : Layer) (idx : Nat) (msg : Digest) (sig : LayerSignature layer) :
    IsChargeBound (layerRoot H pkSeed layer idx msg sig) c
      (w 68 + 64 * w 64 + w 1072 + layer.height * w 80) := by
  unfold layerRoot fold
  refine (isChargeBound_otsLeaf hH _ _ _ _ _).bind fun leaf => ?_
  rcases leaf with _ | leaf
  · exact isChargeBound_pure _
  · have h := Merkle.isChargeBound_climb
      (hash := nodeHash H pkSeed layer (OtsKey.ofIndex layer idx).tree)
      (fun _ _ _ => isChargeBound_nodeHash hH _ _ _ _ _ _) sig.path.toList
      ⟨0, (OtsKey.ofIndex layer idx).leaf⟩ leaf
    rw [Vector.length_toList] at h
    exact (h.bind fun _ => isChargeBound_pure (B := 0) _).mono le_rfl

/-! ## FORS -/

/-- A FORS leaf is a derivation and a leaf hash. -/
theorem isChargeBound_forsLeaves (hH : ∀ x, IsChargeBound (H x) c (w x.size))
    (hprf : ∀ adrs, IsChargeBound (prf adrs) c (w 80)) (pkSeed : PkSeed) (idx : Nat)
    (kappa : Fin FORS_TREES) (s : Nat) :
    IsChargeBound (forsLeaves H pkSeed prf idx kappa s) c (w 80 + w 64) :=
  (hprf _).bind fun _ => isChargeBound_forsLeafHash hH _ _ _ _ _

/-- A FORS tree is `2^10` leaves and `2^10 - 1` node hashes. -/
theorem isChargeBound_forsBuild (hH : ∀ x, IsChargeBound (H x) c (w x.size))
    (hprf : ∀ adrs, IsChargeBound (prf adrs) c (w 80)) (pkSeed : PkSeed) (idx : Nat)
    (kappa : Fin FORS_TREES) :
    IsChargeBound (forsBuild H pkSeed prf idx kappa) c
      (2 ^ FORS_HEIGHT * (w 80 + w 64) + (2 ^ FORS_HEIGHT - 1) * w 80) :=
  Merkle.isChargeBound_build (fun _ => isChargeBound_forsLeaves hH hprf _ _ _ _)
    (fun _ _ _ => isChargeBound_forsNodeHash hH _ _ _ _ _ _) ⟨FORS_HEIGHT, 0⟩

/-- The FORS signature is a derivation and a build per tree, then `T_k` over the roots. -/
theorem isChargeBound_forsSign (hH : ∀ x, IsChargeBound (H x) c (w x.size))
    (hprf : ∀ adrs, IsChargeBound (prf adrs) c (w 80)) (pkSeed : PkSeed) (idx : Nat)
    (leaves : Vector (Fin (2 ^ FORS_HEIGHT)) FORS_TREES) :
    IsChargeBound (forsSign H pkSeed prf idx leaves) c
      (FORS_TREES * (w 80 + (2 ^ FORS_HEIGHT * (w 80 + w 64) + (2 ^ FORS_HEIGHT - 1) * w 80)) +
        w 432) := by
  unfold forsSign treeOpen
  refine ((isChargeBound_ofFnInOrder_const FORS_TREES _ fun _ =>
    (hprf _).bind fun _ => (isChargeBound_forsBuild hH hprf _ _ _).bind fun _ =>
      isChargeBound_pure (B := 0) _).bind fun _ =>
    (isChargeBound_forsPkFromRoots hH _ _ _).bind fun _ =>
      isChargeBound_pure (B := 0) _).mono (le_of_eq ?_)
  simp only [Nat.add_zero]

/-- Recovering one FORS root is a leaf hash and one node hash per height. -/
theorem isChargeBound_treeRecover (hH : ∀ x, IsChargeBound (H x) c (w x.size))
    (pkSeed : PkSeed) (idx : Nat) (kappa : Fin FORS_TREES) (s : Fin (2 ^ FORS_HEIGHT))
    (opening : TreeOpening) :
    IsChargeBound (treeRecover H pkSeed idx kappa s opening) c (w 64 + FORS_HEIGHT * w 80) := by
  unfold treeRecover
  refine (isChargeBound_forsLeafHash hH _ _ _ _ _).bind fun leaf => ?_
  have h := Merkle.isChargeBound_climb (hash := forsNodeHash H pkSeed idx kappa)
    (fun _ _ _ => isChargeBound_forsNodeHash hH _ _ _ _ _ _) opening.path.toList ⟨0, s.val⟩ leaf
  rwa [Vector.length_toList] at h

/-- Recovering the FORS public key is the `24` roots, then `T_k`. -/
theorem isChargeBound_forsRecover (hH : ∀ x, IsChargeBound (H x) c (w x.size))
    (pkSeed : PkSeed) (idx : Nat) (leaves : Vector (Fin (2 ^ FORS_HEIGHT)) FORS_TREES)
    (openings : Vector TreeOpening FORS_TREES) :
    IsChargeBound (forsRecover H pkSeed idx leaves openings) c
      (FORS_TREES * (w 64 + FORS_HEIGHT * w 80) + w 432) := by
  unfold forsRecover
  exact (isChargeBound_ofFnInOrder_const FORS_TREES _ fun _ =>
    isChargeBound_treeRecover hH _ _ _ _ _).bind fun _ => isChargeBound_forsPkFromRoots hH _ _ _

/-! ## The algorithms -/

/-- The public key is the top tree's root. -/
theorem isChargeBound_publicKeyOf (hH : ∀ x, IsChargeBound (H x) c (w x.size))
    (hprf : ∀ adrs, IsChargeBound (prf adrs) c (w 80)) (pkSeed : PkSeed) :
    IsChargeBound (publicKeyOf H pkSeed prf) c
      (2 ^ TOP_HEIGHT * (64 * w 80 + 192 * w 64 + w 1072) + (2 ^ TOP_HEIGHT - 1) * w 80) :=
  ((isChargeBound_treeRoot hH hprf pkSeed .top 0).bind fun _ =>
    isChargeBound_pure (B := 0) _).mono le_rfl

/-- Key generation is the key expansion and the top tree's root. -/
theorem isChargeBound_keyGenWith (hH : ∀ x, IsChargeBound (H x) c (w x.size)) (seed : Seed) :
    IsChargeBound (keyGenWith H seed) c
      (2 * w 44 +
        (2 ^ TOP_HEIGHT * (64 * w 80 + 192 * w 64 + w 1072) + (2 ^ TOP_HEIGHT - 1) * w 80)) :=
  (isChargeBound_expandKey hH seed).bind fun key =>
    ((isChargeBound_publicKeyOf hH (isChargeBound_prf hH key.pkSeed seed) _).bind fun _ =>
      isChargeBound_pure (B := 0) _).mono le_rfl

/-- A layer's signature costs its one-time signature: the path comes from the built tree. -/
theorem isChargeBound_signLayer (hH : ∀ x, IsChargeBound (H x) c (w x.size))
    (hprf : ∀ adrs, IsChargeBound (prf adrs) c (w 80)) (pkSeed : PkSeed) (layer : Layer)
    (idx : Nat) (tree : Merkle.Built Digest) (msg : Digest) :
    IsChargeBound (signLayer H pkSeed prf layer idx tree msg) c
      (MAX_COUNTER_TRIALS * w 68 + 64 * w 80 + 128 * w 64) := by
  unfold signLayer
  refine ((isChargeBound_otsSign hH hprf _ _ _).bind (B₂ := 0) fun r => ?_).mono le_rfl
  rcases r with _ | ⟨counter, chainValues⟩ <;> exact isChargeBound_pure _

/-- Signing from the secrets is the digest, FORS, then each layer's tree and signature. -/
theorem isChargeBound_signDerived (hH : ∀ x, IsChargeBound (H x) c (w x.size))
    (hprf : ∀ adrs, IsChargeBound (prf adrs) c (w 80)) (pkSeed : PkSeed)
    (top : Merkle.Built Digest) (rho : Randomizer) (msg : Message) :
    IsChargeBound (signDerived H prf pkSeed top rho msg) c
      (2 * w 84 +
        (FORS_TREES * (w 80 + (2 ^ FORS_HEIGHT * (w 80 + w 64) + (2 ^ FORS_HEIGHT - 1) * w 80)) +
          w 432) +
        2 * (2 ^ LOWER_HEIGHT * (64 * w 80 + 192 * w 64 + w 1072) +
          (2 ^ LOWER_HEIGHT - 1) * w 80) +
        3 * (MAX_COUNTER_TRIALS * w 68 + 64 * w 80 + 128 * w 64)) := by
  unfold signDerived
  -- The top tree is already built, so only the bottom and middle trees are charged.
  refine ((isChargeBound_hMsg hH _ _ _ _).bind fun d =>
    (isChargeBound_forsSign hH hprf _ _ _).bind fun fors =>
      (isChargeBound_buildTree hH hprf _ .bottom _).bind fun bottomTree =>
        (isChargeBound_signLayer hH hprf _ _ _ _ _).bind (B₂ :=
          2 ^ Layer.middle.height * (64 * w 80 + 192 * w 64 + w 1072) +
            (2 ^ Layer.middle.height - 1) * w 80 +
            (MAX_COUNTER_TRIALS * w 68 + 64 * w 80 + 128 * w 64 +
              (MAX_COUNTER_TRIALS * w 68 + 64 * w 80 + 128 * w 64 + 0))) fun r₀ => ?_).mono
    (le_of_eq ?_)
  · -- A layer that fails ends signing, so the later layers are charged only after a success.
    rcases r₀ with err | bottom
    · exact isChargeBound_pure _
    · refine (isChargeBound_buildTree hH hprf _ .middle _).bind fun middleTree =>
        (isChargeBound_signLayer hH hprf _ _ _ _ _).bind fun r₁ => ?_
      rcases r₁ with err | middle
      · exact isChargeBound_pure _
      · refine ((isChargeBound_signLayer hH hprf _ _ _ _ _).bind (B₂ := 0) fun r₂ => ?_).mono
          le_rfl
        rcases r₂ with err | topSig <;> exact isChargeBound_pure _
  · simp only [Layer.height, LOWER_HEIGHT]
    ring

/-- Signing is the key expansion, the top tree, the randomizer and the signature from them. -/
theorem isChargeBound_signWith (hH : ∀ x, IsChargeBound (H x) c (w x.size)) (sk : SecretKey)
    (msg : Message) :
    IsChargeBound (signWith H sk msg) c
      (2 * w 44 +
        (2 ^ TOP_HEIGHT * (64 * w 80 + 192 * w 64 + w 1072) + (2 ^ TOP_HEIGHT - 1) * w 80) +
        w 93 +
        (2 * w 84 +
          (FORS_TREES * (w 80 + (2 ^ FORS_HEIGHT * (w 80 + w 64) +
            (2 ^ FORS_HEIGHT - 1) * w 80)) + w 432) +
          2 * (2 ^ LOWER_HEIGHT * (64 * w 80 + 192 * w 64 + w 1072) +
            (2 ^ LOWER_HEIGHT - 1) * w 80) +
          3 * (MAX_COUNTER_TRIALS * w 68 + 64 * w 80 + 128 * w 64))) := by
  unfold signWith
  exact ((isChargeBound_expandKey hH sk.seed).bind fun key =>
    (isChargeBound_buildTree hH (isChargeBound_prf hH key.pkSeed sk.seed) _ .top 0).bind
      fun _ => (isChargeBound_prfMsg hH _ _ _).bind fun _ =>
        isChargeBound_signDerived hH (isChargeBound_prf hH key.pkSeed sk.seed) _ _ _ _).mono
    (le_of_eq (by simp only [Nat.add_assoc]; rfl))

/-- Verification is the digest, the FORS public key and the root of each layer. -/
theorem isChargeBound_verifyWith (hH : ∀ x, IsChargeBound (H x) c (w x.size)) (pk : PublicKey)
    (msg : Message) (sig : Signature) :
    IsChargeBound (verifyWith H pk msg sig) c
      (2 * w 84 + (FORS_TREES * (w 64 + FORS_HEIGHT * w 80) + w 432) +
        3 * (w 68 + 64 * w 64 + w 1072) + HEIGHT * w 80) := by
  unfold verifyWith
  refine ((isChargeBound_hMsg hH _ _ _ _).bind fun d =>
    (isChargeBound_forsRecover hH _ _ _ _).bind fun _ =>
      (isChargeBound_layerRoot hH _ .bottom _ _ _).bind (B₂ :=
        w 68 + 64 * w 64 + w 1072 + Layer.middle.height * w 80 +
          (w 68 + 64 * w 64 + w 1072 + Layer.top.height * w 80 + 0)) fun r₀ => ?_).mono
    (le_of_eq ?_)
  · -- A layer that fails ends verification, so it can be charged less.
    rcases r₀ with _ | bottomRoot
    · exact isChargeBound_pure _
    · refine (isChargeBound_layerRoot hH _ .middle _ _ _).bind fun r₁ => ?_
      rcases r₁ with _ | middleRoot
      · exact isChargeBound_pure _
      · refine ((isChargeBound_layerRoot hH _ .top _ _ _).bind (B₂ := 0) fun r₂ => ?_).mono
          le_rfl
        rcases r₂ with _ | root <;> exact isChargeBound_pure _
  · simp only [Layer.height, LOWER_HEIGHT, TOP_HEIGHT, HEIGHT]
    ring

end Charge

/-! ## Charged by Keccak-f[1600] permutations

Keccak-256 absorbs 136 bytes per permutation, with pad10*1 (FIPS 202, §5.1 and §5.2).

So `H` on `n` bytes makes `floor(n / 136) + 1` permutations.

Every input takes one permutation, except `T_k` with 4 and the leaf hash `T_v` with 8.
-/

section Permutations

variable {ι : Type} {spec : OracleSpec ι} {c : ι → ℕ}
  {H : ByteArray → OracleComp spec (Vector UInt8 32)}

/-- The specification's count of permutations is Keccak-256's count of padded blocks. -/
theorem permutations_eq_blockCount (len : Nat) :
    permutations len = Hash.Keccak.blockCount Hash.Keccak.RATE_256 len :=
  rfl

/-- With each call of `H` charged its permutations, key generation is charged at most `271361`. -/
theorem isChargeBound_keyGenWith_permutations
    (hH : ∀ x, IsChargeBound (H x) c (permutations x.size)) (seed : Seed) :
    IsChargeBound (keyGenWith H seed) c 271361 :=
  -- `2 + 2^10 * (64 + 192 + 8) + (2^10 - 1)`: the leaf hash of each one-time key takes 8.
  (isChargeBound_keyGenWith hH seed).mono (by
    norm_num [permutations, KECCAK_RATE, TOP_HEIGHT])

/-- Each call of `H` charged its permutations, signing is charged at most `481350 + 3 * 2^32`. -/
theorem isChargeBound_signWith_permutations
    (hH : ∀ x, IsChargeBound (H x) c (permutations x.size)) (sk : SecretKey) (msg : Message) :
    IsChargeBound (signWith H sk msg) c (481350 + 3 * MAX_COUNTER_TRIALS) :=
  -- Each of the three counter searches is charged all `2^32` counters.
  (isChargeBound_signWith hH sk msg).mono (by
    norm_num [permutations, KECCAK_RATE, TOP_HEIGHT, LOWER_HEIGHT, FORS_HEIGHT, FORS_TREES]
    omega)

/-- With each call of `H` charged its permutations, verification is charged at most `515`. -/
theorem isChargeBound_verifyWith_permutations
    (hH : ∀ x, IsChargeBound (H x) c (permutations x.size)) (pk : PublicKey) (msg : Message)
    (sig : Signature) :
    IsChargeBound (verifyWith H pk msg sig) c VERIFY_PERMUTATIONS :=
  -- The walk meets the count of the specification, call by call.
  (isChargeBound_verifyWith hH pk msg sig).mono (le_of_eq (by
    rw [VERIFY_PERMUTATIONS, digest_calls_eq.1]
    norm_num [permutations, KECCAK_RATE, FORS_TREES,
      FORS_HEIGHT, HEIGHT, TOP_HEIGHT, LOWER_HEIGHT, LAYERS, CHAIN_HASHES, PREFIX_LEN, N, V,
      MESSAGE_LEN, COUNTER_LEN, ADRS_LEN]))

end Permutations

end EthLib.Cryptography.Sphincs
