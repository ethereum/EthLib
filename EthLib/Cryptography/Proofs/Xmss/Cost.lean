module

public import EthLib.Cryptography.Proofs.Xmss.QueryBound
public import EthLib.Cryptography.Proofs.HashSig.Calls
public import EthLib.Cryptography.Proofs.Hash.Keccak.QueryBound

/-!
# Proofs: the hash calls of leanXMSS key generation, signing and verification

For the bounds, each call of `H` makes at most one query on every path.

- Key generation takes at most `1 + 205 * 2^16 = 13434881` calls.
- Signing in a tree the key keeps takes at most `2^32 + 204 = 4294967500` calls.
- Signing with any key takes at most `2^33 + 205 * 2^16 + 407 = 8603369879` calls.
  That covers a tree the key must build, and the top key's signature of its root.
- Verification takes at most `172` calls, as the query bounds of the algorithms already prove.
  Under fixed answers an accepting verification takes exactly `172` calls.

Each call weighted by its Keccak-256 blocks, the same walks give:

- Key generation takes at most `13893633` blocks.
- Signing with any key takes at most `8603828495` blocks.
- Verification takes at most `186` blocks.
-/

@[expose] public section

namespace EthLib.Cryptography.Xmss.Cost

open OracleSpec OracleComp
open EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.Xmss.Internal (signRootWith cacheTreeWith fetchTreeWith)
open EthLib.Cryptography.HashSig (queriesWith queriesWith_bind queriesWith_pure
  length_queriesWith_ofFnInOrder_const length_queriesWith_chain length_queriesWith_node
  queriesWith_build)

/-! ## The constants -/

/-- The bound `1 + 205 * 2^16` of key generation is `13434881`. -/
theorem keyGenCalls_eq : 1 + 205 * 2 ^ LAYER_HEIGHT = 13434881 := by
  decide

/-- The bound `2^32 + 204` of signing in a kept tree is `4294967500`. -/
theorem signKeptCalls_eq : MAX_RANDOMIZER_TRIALS + 204 = 4294967500 := by
  decide

/-- The bound `2^33 + 205 * 2^16 + 407` of signing is `8603369879`. -/
theorem signCalls_eq : 2 * MAX_RANDOMIZER_TRIALS + 205 * 2 ^ LAYER_HEIGHT + 407 = 8603369879 := by
  decide

/-! ## Upper bounds on every path

The signing bounds charge each randomizer search all `2^32` trials.

The top key's path is read from the key, so signing never hashes the top tree.
-/

section Bounds

/- A concrete height would let Lean unfold a whole tree, so the height stays opaque. -/
attribute [local irreducible] LAYER_HEIGHT MAX_RANDOMIZER_TRIALS

open PFunctor.FreeM (IsChargeBound isChargeBound_pure)

/-! ### Charged calls

A call of `H` on `n` lanes is charged at most `w n`.
-/

section Charge

variable {ι : Type} {spec : OracleSpec ι} {c : ι → ℕ} {w : ℕ → ℕ}
  {H : Array UInt64 → OracleComp spec Lanes4}

/-- The scheme seed is one call of `H` on `5` lanes. -/
theorem isChargeBound_schemeSeed (hH : ∀ x, IsChargeBound (H x) c (w x.size)) (seed : Seed) :
    IsChargeBound (schemeSeed H seed) c (w 5) :=
  hH _

/-- A derivation from the scheme seed is one call of `H` on `8` lanes more than its suffix. -/
theorem isChargeBound_seedPrf (hH : ∀ x, IsChargeBound (H x) c (w x.size)) (s : Seed)
    (publicParam : PublicParam) (address : Address) (suffix : Array UInt64) :
    IsChargeBound (seedPrf H s publicParam address suffix) c (w (8 + suffix.size)) := by
  have h := hH (thInput publicParam address (s.toArray ++ suffix))
  rwa [size_thInput, Array.size_append, show s.toArray.size = 4 from rfl,
    ← Nat.add_assoc] at h

/-- Key generation is the scheme seed, the parameter and the top tree. -/
theorem isChargeBound_keyGenWith (hH : ∀ x, IsChargeBound (H x) c (w x.size)) (seed : Seed) :
    IsChargeBound (keyGenWith H seed) c (w 5 + w 8 +
      (2 ^ LAYER_HEIGHT * (203 * w 8 + w 120) + (2 ^ LAYER_HEIGHT - 1) * w 8)) := by
  unfold keyGenWith Internal.keyGenFrom
  refine ((isChargeBound_schemeSeed hH seed).bind fun s =>
    (isChargeBound_publicParamOf (isChargeBound_seedPrf hH s)).bind fun publicParam =>
      (isChargeBound_build hH (isChargeBound_seedPrf hH s) publicParam .top LAYER_HEIGHT
        0).bind fun _ => isChargeBound_pure (B := 0) _).mono (le_of_eq ?_)
  simp only [Nat.add_zero, Nat.add_assoc]

/-- The top key's signature of a root is one search on `2` lanes of message. -/
theorem isChargeBound_signRootWith (hH : ∀ x, IsChargeBound (H x) c (w x.size))
    {prf : SeedPrf (OracleComp spec)} (hprf : ∀ publicParam a suffix, IsChargeBound
      (prf publicParam a suffix) c (w (8 + suffix.size)))
    (sk : SecretKey) (b : Nat) (root : Digest) :
    IsChargeBound (signRootWith H prf sk b root) c
      (w 10 + MAX_RANDOMIZER_TRIALS * w 8 + 135 * w 8) := by
  unfold signRootWith
  simp only [Internal.otsSignTrials_hashTrials]
  refine ((isChargeBound_otsSign hH hprf _ _ _ _).bind (B₂ := 0) fun r => ?_).mono
    (le_of_eq rfl)
  rcases r with _ | ⟨rho, y⟩ <;> exact isChargeBound_pure _

/-- A bottom tree is charged its build and the top key's signature of its root. -/
theorem isChargeBound_cacheTreeWith (hH : ∀ x, IsChargeBound (H x) c (w x.size))
    {prf : SeedPrf (OracleComp spec)} (hprf : ∀ publicParam a suffix, IsChargeBound
      (prf publicParam a suffix) c (w (8 + suffix.size)))
    (sk : SecretKey) (b : Nat) :
    IsChargeBound (cacheTreeWith H prf sk b) c
      (2 ^ LAYER_HEIGHT * (203 * w 8 + w 120) + (2 ^ LAYER_HEIGHT - 1) * w 8 +
        (w 10 + MAX_RANDOMIZER_TRIALS * w 8 + 135 * w 8)) := by
  unfold cacheTreeWith
  exact (isChargeBound_build hH hprf _ .bottom LAYER_HEIGHT b).bind fun _ =>
    ((isChargeBound_signRootWith hH hprf sk b _).bind fun _ =>
      isChargeBound_pure (B := 0) _).mono le_rfl

/-- Fetching a bottom tree is charged at most building it. -/
theorem isChargeBound_fetchTreeWith (hH : ∀ x, IsChargeBound (H x) c (w x.size))
    {prf : SeedPrf (OracleComp spec)} (hprf : ∀ publicParam a suffix, IsChargeBound
      (prf publicParam a suffix) c (w (8 + suffix.size)))
    (sk : SecretKey) (b : Nat) :
    IsChargeBound (fetchTreeWith H prf sk b) c
      (2 ^ LAYER_HEIGHT * (203 * w 8 + w 120) + (2 ^ LAYER_HEIGHT - 1) * w 8 +
        (w 10 + MAX_RANDOMIZER_TRIALS * w 8 + 135 * w 8)) := by
  unfold fetchTreeWith
  split
  · exact isChargeBound_pure _
  · exact ((isChargeBound_cacheTreeWith hH hprf sk b).bind fun _ =>
      isChargeBound_pure (B := 0) _).mono le_rfl

/-- Fetching a bottom tree that the key keeps makes no call. -/
theorem isChargeBound_fetchTreeWith_of_mem {prf : SeedPrf (OracleComp spec)} (sk : SecretKey)
    {b : Nat} (hb : ∃ t ∈ sk.cache, t.index = b) :
    IsChargeBound (fetchTreeWith H prf sk b) c 0 := by
  unfold fetchTreeWith
  split
  · exact isChargeBound_pure _
  · next hnone =>
    obtain ⟨t, ht, rfl⟩ := hb
    exact absurd (List.find?_eq_none.1 hnone t ht) (by simp)

/-- Signing from any derivations: the bottom search, then at most one tree and the top search. -/
theorem isChargeBound_signWithTrials (hH : ∀ x, IsChargeBound (H x) c (w x.size))
    {prf : SeedPrf (OracleComp spec)} (hprf : ∀ publicParam a suffix, IsChargeBound
      (prf publicParam a suffix) c (w (8 + suffix.size)))
    (sk : SecretKey) (idx : LeafIndex) (msg : Message) :
    IsChargeBound (Internal.signWithTrials H prf sk idx msg (hashTrials H)) c
      (w 12 + MAX_RANDOMIZER_TRIALS * w 10 + 135 * w 8 +
        (2 ^ LAYER_HEIGHT * (203 * w 8 + w 120) + (2 ^ LAYER_HEIGHT - 1) * w 8 +
          (w 10 + MAX_RANDOMIZER_TRIALS * w 8 + 135 * w 8))) := by
  unfold Internal.signWithTrials
  simp only [Internal.otsSignTrials_hashTrials]
  refine (isChargeBound_otsSign hH hprf _ .bottom _ _).bind fun r => ?_
  rcases r with _ | ⟨rho, y⟩
  · exact isChargeBound_pure _
  · refine ((isChargeBound_fetchTreeWith hH hprf sk _).bind (B₂ := 0) fun r => ?_).mono le_rfl
    obtain ⟨t, sk'⟩ := r
    dsimp only
    cases t.top <;> exact isChargeBound_pure (B := 0) _

/-- Signing: the bottom search, then at most one bottom tree and the top search. -/
theorem isChargeBound_signWith (hH : ∀ x, IsChargeBound (H x) c (w x.size)) (sk : SecretKey)
    (idx : LeafIndex) (msg : Message) :
    IsChargeBound (signWith H sk idx msg) c
      (w 12 + MAX_RANDOMIZER_TRIALS * w 10 + 135 * w 8 +
        (2 ^ LAYER_HEIGHT * (203 * w 8 + w 120) + (2 ^ LAYER_HEIGHT - 1) * w 8 +
          (w 10 + MAX_RANDOMIZER_TRIALS * w 8 + 135 * w 8))) :=
  isChargeBound_signWithTrials hH (isChargeBound_seedPrf hH _) sk idx msg

/-- Signing in a bottom tree the key keeps is the bottom search alone. -/
theorem isChargeBound_signWith_of_mem (hH : ∀ x, IsChargeBound (H x) c (w x.size))
    (sk : SecretKey) (idx : LeafIndex) (msg : Message)
    (hkept : ∃ t ∈ sk.cache, t.index = bottomTree idx) :
    IsChargeBound (signWith H sk idx msg) c
      (w 12 + MAX_RANDOMIZER_TRIALS * w 10 + 135 * w 8) := by
  unfold signWith Internal.signWithTrials
  simp only [Internal.otsSignTrials_hashTrials]
  refine ((isChargeBound_otsSign hH (isChargeBound_seedPrf hH _) _ .bottom _ _).bind (B₂ := 0)
    fun r => ?_).mono le_rfl
  rcases r with _ | ⟨rho, y⟩
  · exact isChargeBound_pure _
  · refine ((isChargeBound_fetchTreeWith_of_mem (prf := seedPrf H _) sk hkept).bind (B₂ := 0)
      fun r => ?_).mono le_rfl
    obtain ⟨t, sk'⟩ := r
    dsimp only
    cases t.top <;> exact isChargeBound_pure (B := 0) _

end Charge

/-! ### Counted calls

Each bound is the charged one at the weight 1 on every input.
-/

variable {ι : Type} {spec : OracleSpec ι} {p : ι → Prop} [DecidablePred p]
  {H : Array UInt64 → OracleComp spec Lanes4}

/-- The scheme seed is one call of `H`. -/
theorem isQueryBoundP_schemeSeed (hH : ∀ x, IsQueryBoundP (H x) p 1) (seed : Seed) :
    IsQueryBoundP (schemeSeed H seed) p 1 :=
  hH _

/-- A derivation from the scheme seed is one call of `H`. -/
theorem isQueryBoundP_seedPrf (hH : ∀ x, IsQueryBoundP (H x) p 1) (s : Seed)
    (publicParam : PublicParam) (address : Address) (suffix : Array UInt64) :
    IsQueryBoundP (seedPrf H s publicParam address suffix) p 1 :=
  hH _

/-- Key generation is the scheme seed, the parameter and the top tree.

It makes at most `1 + 205 * 2^16` calls. -/
theorem isQueryBoundP_keyGenWith (hH : ∀ x, IsQueryBoundP (H x) p 1) (seed : Seed) :
    IsQueryBoundP (keyGenWith H seed) p (1 + 205 * 2 ^ LAYER_HEIGHT) :=
  (isQueryBoundP_iff_isChargeBound p _ _).2 <| (isChargeBound_keyGenWith (w := fun _ => 1)
    (fun x => (isQueryBoundP_iff_isChargeBound p _ _).1 (hH x)) seed).mono (by simp [LAYER_HEIGHT])

/-- The top key's signature of a root is one search: at most `2^32 + 204` calls. -/
theorem isQueryBoundP_signRootWith (hH : ∀ x, IsQueryBoundP (H x) p 1)
    {prf : SeedPrf (OracleComp spec)} (hprf : ∀ publicParam a suffix, IsQueryBoundP
      (prf publicParam a suffix) p 1)
    (sk : SecretKey) (b : Nat) (root : Digest) :
    IsQueryBoundP (signRootWith H prf sk b root) p (2 ^ 32 + 204) :=
  (isQueryBoundP_iff_isChargeBound p _ _).2 <| (isChargeBound_signRootWith (w := fun _ => 1)
    (fun x => (isQueryBoundP_iff_isChargeBound p _ _).1 (hH x))
    (fun _ _ _ => (isQueryBoundP_iff_isChargeBound p _ _).1 (hprf _ _ _)) sk b root).mono
      (by simp [MAX_RANDOMIZER_TRIALS])

/-- A bottom tree with its top signature: at most `205 * 2^16 - 1 + 2^32 + 204` calls. -/
theorem isQueryBoundP_cacheTreeWith (hH : ∀ x, IsQueryBoundP (H x) p 1)
    {prf : SeedPrf (OracleComp spec)} (hprf : ∀ publicParam a suffix, IsQueryBoundP
      (prf publicParam a suffix) p 1)
    (sk : SecretKey) (b : Nat) :
    IsQueryBoundP (cacheTreeWith H prf sk b) p (2 ^ LAYER_HEIGHT * 205 - 1 + (2 ^ 32 + 204)) :=
  (isQueryBoundP_iff_isChargeBound p _ _).2 <| (isChargeBound_cacheTreeWith (w := fun _ => 1)
    (fun x => (isQueryBoundP_iff_isChargeBound p _ _).1 (hH x))
    (fun _ _ _ => (isQueryBoundP_iff_isChargeBound p _ _).1 (hprf _ _ _)) sk b).mono
      (by simp [MAX_RANDOMIZER_TRIALS, LAYER_HEIGHT])

/-- Fetching a bottom tree costs at most building it. -/
theorem isQueryBoundP_fetchTreeWith (hH : ∀ x, IsQueryBoundP (H x) p 1)
    {prf : SeedPrf (OracleComp spec)} (hprf : ∀ publicParam a suffix, IsQueryBoundP
      (prf publicParam a suffix) p 1)
    (sk : SecretKey) (b : Nat) :
    IsQueryBoundP (fetchTreeWith H prf sk b) p (2 ^ LAYER_HEIGHT * 205 - 1 + (2 ^ 32 + 204)) :=
  (isQueryBoundP_iff_isChargeBound p _ _).2 <| (isChargeBound_fetchTreeWith (w := fun _ => 1)
    (fun x => (isQueryBoundP_iff_isChargeBound p _ _).1 (hH x))
    (fun _ _ _ => (isQueryBoundP_iff_isChargeBound p _ _).1 (hprf _ _ _)) sk b).mono
      (by simp [MAX_RANDOMIZER_TRIALS, LAYER_HEIGHT])

/-- Fetching a bottom tree that the key keeps makes no call. -/
theorem isQueryBoundP_fetchTreeWith_of_mem {prf : SeedPrf (OracleComp spec)} (sk : SecretKey)
    {b : Nat} (hb : ∃ t ∈ sk.cache, t.index = b) :
    IsQueryBoundP (fetchTreeWith H prf sk b) p 0 :=
  (isQueryBoundP_iff_isChargeBound p _ _).2 <| isChargeBound_fetchTreeWith_of_mem sk hb

/-- Signing from any derivations: the bottom search, then at most one tree and the top search.

At most `2^33 + 205 * 2^16 + 407` calls, for any key, when each derivation is one call. -/
theorem isQueryBoundP_signWithTrials (hH : ∀ x, IsQueryBoundP (H x) p 1)
    {prf : SeedPrf (OracleComp spec)} (hprf : ∀ publicParam a suffix, IsQueryBoundP
      (prf publicParam a suffix) p 1)
    (sk : SecretKey) (idx : LeafIndex) (msg : Message) :
    IsQueryBoundP (Internal.signWithTrials H prf sk idx msg (hashTrials H)) p
      (2 * MAX_RANDOMIZER_TRIALS + 205 * 2 ^ LAYER_HEIGHT + 407) :=
  (isQueryBoundP_iff_isChargeBound p _ _).2 <| (isChargeBound_signWithTrials (w := fun _ => 1)
    (fun x => (isQueryBoundP_iff_isChargeBound p _ _).1 (hH x))
    (fun _ _ _ => (isQueryBoundP_iff_isChargeBound p _ _).1 (hprf _ _ _)) sk idx msg).mono
      (by simp [MAX_RANDOMIZER_TRIALS, LAYER_HEIGHT])

/-- Signing: the bottom search, then at most one bottom tree and the top search.

At most `2^33 + 205 * 2^16 + 407` calls, for any key.

It bounds the calls of one signing request, whatever trees the key keeps. -/
theorem isQueryBoundP_signWith (hH : ∀ x, IsQueryBoundP (H x) p 1) (sk : SecretKey)
    (idx : LeafIndex) (msg : Message) :
    IsQueryBoundP (signWith H sk idx msg) p
      (2 * MAX_RANDOMIZER_TRIALS + 205 * 2 ^ LAYER_HEIGHT + 407) :=
  isQueryBoundP_signWithTrials hH (isQueryBoundP_seedPrf hH _) sk idx msg

/-- Signing in a bottom tree the key keeps is the bottom search alone: at most `2^32 + 204` calls.

A key that signing returned after a successful bottom search keeps that tree. -/
theorem isQueryBoundP_signWith_of_mem (hH : ∀ x, IsQueryBoundP (H x) p 1) (sk : SecretKey)
    (idx : LeafIndex) (msg : Message) (hkept : ∃ t ∈ sk.cache, t.index = bottomTree idx) :
    IsQueryBoundP (signWith H sk idx msg) p (MAX_RANDOMIZER_TRIALS + 204) :=
  (isQueryBoundP_iff_isChargeBound p _ _).2 <| (isChargeBound_signWith_of_mem (w := fun _ => 1)
    (fun x => (isQueryBoundP_iff_isChargeBound p _ _).1 (hH x)) sk idx msg hkept).mono
      (by simp; omega)

end Bounds

/-! ## Upper bounds weighted by blocks

As Keccak-256 over a permutation, `H` on `n` lanes makes `8 n / 136 + 1` permutation calls.

Every input of leanXMSS has at most 12 lanes, so one block, except the one-time leaf hash.

That hash takes `4 + 2 * 58 = 120` lanes, 960 bytes, so 8 blocks.
-/

section Blocks

attribute [local irreducible] LAYER_HEIGHT MAX_RANDOMIZER_TRIALS

open Hash.Keccak (hashBlocks)

variable {ι : Type} {spec : OracleSpec ι} {c : ι → ℕ}
  {H : Array UInt64 → OracleComp spec Lanes4}

/-- With each call of `H` charged at most its blocks, key generation is charged at most `13893633`.

That is `1 + 212 * 2^16` blocks. -/
theorem isChargeBound_keyGenWith_hashBlocks
    (hH : ∀ x, PFunctor.FreeM.IsChargeBound (H x) c (hashBlocks x.size)) (seed : Seed) :
    PFunctor.FreeM.IsChargeBound (keyGenWith H seed) c 13893633 :=
  (isChargeBound_keyGenWith hH seed).mono (by
    norm_num [hashBlocks, Hash.Keccak.blockCount, Hash.Keccak.RATE_256, LAYER_HEIGHT])

/-- With each call of `H` charged at most its blocks, signing is charged at most `8603828495`.

That is `2^33 + 212 * 2^16 + 271` blocks, for any key.

Each one-time signature walks its chains to the digits of a codeword, `106` steps in all. -/
theorem isChargeBound_signWith_hashBlocks
    (hH : ∀ x, PFunctor.FreeM.IsChargeBound (H x) c (hashBlocks x.size)) (sk : SecretKey)
    (idx : LeafIndex) (msg : Message) :
    PFunctor.FreeM.IsChargeBound (signWith H sk idx msg) c 8603828495 :=
  (isChargeBound_signWith hH sk idx msg).mono (by
    norm_num [hashBlocks, Hash.Keccak.blockCount, Hash.Keccak.RATE_256, LAYER_HEIGHT,
      MAX_RANDOMIZER_TRIALS])

/-- With each call of `H` charged at most its blocks, verification is charged at most `186`.

That is `2 * (1 + 68 + 8 + 16)` blocks.

Each layer walks its chains from the digits of a codeword to the ends, `68` steps in all. -/
theorem isChargeBound_verifyWith_hashBlocks
    (hH : ∀ x, PFunctor.FreeM.IsChargeBound (H x) c (hashBlocks x.size)) (pk : PublicKey)
    (msg : Message) (sig : Signature) :
    PFunctor.FreeM.IsChargeBound (verifyWith H pk msg sig) c 186 :=
  (isChargeBound_verifyWith hH pk msg sig).mono (by
    norm_num [hashBlocks, Hash.Keccak.blockCount, Hash.Keccak.RATE_256])

end Blocks

/-! ## The exact count of key generation under fixed answers -/

section Exact

variable {ι : Type} {spec : OracleSpec ι} (f : QueryImpl spec Id)
  (H : Array UInt64 → OracleComp spec Lanes4)
  (hH : ∀ x, (queriesWith f (H x)).length = 1)

include hH

/-- A tweakable hash call is one call of `H`. -/
theorem length_queriesWith_th (publicParam : PublicParam) (address : Address)
    (payload : Array UInt64) :
    (queriesWith f (th H publicParam address payload)).length = 1 := by
  rw [th, queriesWith_bind, List.length_append, hH, queriesWith_pure, List.length_nil]

/-- The starts of a key's chains are `29` derivations from the scheme seed. -/
theorem length_queriesWith_chainStarts (s : Seed) (publicParam : PublicParam) (layer : Layer)
    (e : UInt32) : (queriesWith f (chainStarts publicParam
      (seedPrf H s) layer e)).length = V / 2 := by
  rw [chainStarts, queriesWith_bind, List.length_append,
    length_queriesWith_ofFnInOrder_const f (V / 2) 1, queriesWith_pure, List.length_nil,
    Nat.mul_one, Nat.add_zero]
  exact fun _ => hH _

/-- A key's leaf is `29` derivations, `58 * 3` chain steps and one hash: `204` calls. -/
theorem length_queriesWith_otsPublicLeaf (s : Seed) (publicParam : PublicParam) (layer : Layer)
    (e : UInt32) : (queriesWith f (otsPublicLeaf H publicParam
      (seedPrf H s) layer e)).length = 204 := by
  rw [otsPublicLeaf, queriesWith_bind, List.length_append,
    length_queriesWith_chainStarts f H hH, queriesWith_bind, List.length_append,
    length_queriesWith_ofFnInOrder_const f V (CHAIN_LENGTH - 1), otsLeafHash,
    length_queriesWith_th f H hH]
  · decide
  · exact fun _ => length_queriesWith_chain f _ (fun _ _ => length_queriesWith_th f H hH _ _ _)
      _ _ _ _

/-- A node at `level` is `2^level` leaves and `2^level - 1` hashes: `205 * 2^level - 1` calls. -/
theorem length_queriesWith_xmssNode (s : Seed) (publicParam : PublicParam) (layer : Layer)
    (level j : Nat) :
    (queriesWith f (node H publicParam (seedPrf H s) layer level j)).length = 205 * 2 ^ level - 1 :=
  length_queriesWith_node f _ _ 204 (fun _ _ _ => length_queriesWith_th f H hH _ _ _)
    (fun _ => length_queriesWith_otsPublicLeaf f H hH s publicParam layer _) level j

/-- Key generation makes exactly `1 + 205 * 2^16` calls under fixed answers.

It does not search, so every run makes the same number of calls. -/
theorem length_queriesWith_keyGenWith (seed : Seed) :
    (queriesWith f (keyGenWith H seed)).length = 1 + 205 * 2 ^ LAYER_HEIGHT := by
  have hseed : (queriesWith f (schemeSeed H seed)).length = 1 := hH _
  have hpp : ∀ s, (queriesWith f (publicParamOf (seedPrf H s))).length = 1 := fun s => by
    -- The parameter has the type of a digest, but under another name.
    have h := queriesWith_bind f (seedPrf H s ⟨0, 0⟩ .param
      #[]) fun h => (pure (halfOf 0 h) : OracleComp spec PublicParam)
    exact (congrArg List.length h).trans (by rw [List.length_append]; exact congrArg (· + 0) (hH _))
  rw [keyGenWith, queriesWith_bind, List.length_append, hseed, Internal.keyGenFrom,
    queriesWith_bind,
    List.length_append, hpp, queriesWith_bind, List.length_append, build, queriesWith_build,
    ← node, length_queriesWith_xmssNode f H hH, queriesWith_pure, List.length_nil]
  have hpos : 1 ≤ 205 * 2 ^ LAYER_HEIGHT := Nat.one_le_iff_ne_zero.2 (by positivity)
  omega

end Exact

/-! ## The exact count of an accepting verification under fixed answers

A layer that yields a root makes a digest, `68` chain steps, a leaf hash and `16` path hashes.

A valid codeword's digits sum to `106` over `58` chains of length `4`.

So its chains take `3 * 58 - 106 = 68` steps, and two layers make `172` calls.
-/

section ExactVerify

open EthLib.Cryptography.HashSig (length_queriesWith_climb length_queriesWith_ofFnInOrder)

variable {ι : Type} {spec : OracleSpec ι} (f : QueryImpl spec Id)
  (H : Array UInt64 → OracleComp spec Lanes4)
  (hH : ∀ x, (queriesWith f (H x)).length = 1)

include hH

/-- A one-time signature that yields a leaf makes `70` calls.

They are the digest, `68` chain steps and the leaf hash. -/
theorem length_queriesWith_otsLeaf (p : PublicParam) (l : Layer) (e : UInt32) (m : Array UInt64)
    (r : Randomizer) (y : Vector Digest V)
    (h : (evalWithAnswerFn f (otsLeaf H p l e m r y)).isSome) :
    (queriesWith f (otsLeaf H p l e m r y)).length = 70 := by
  rw [otsLeaf, evalWithAnswerFn_bind] at h
  rw [otsLeaf, queriesWith_bind, List.length_append]
  generalize evalWithAnswerFn f (messageDigest H p l e m r) = d at h ⊢
  rcases hx : codeword? d with _ | x
  · rw [hx] at h
    exact absurd h (by simp)
  · simp only [messageDigest, length_queriesWith_th f H hH, queriesWith_bind, List.length_append,
      length_queriesWith_ofFnInOrder, otsLeafHash, queriesWith_pure, List.length_nil, Nat.add_zero]
    have hc : ∀ i : Fin V, (queriesWith f (chain H p l e i x[i] (CHAIN_LENGTH - 1 - x[i])
        (by have := x[i].isLt; omega) y[i])).length = CHAIN_LENGTH - 1 - x[i] := fun i =>
      length_queriesWith_chain f _ (fun _ _ => length_queriesWith_th f H hH _ _ _) _ _ _ _
    have hsum := sum_of_codeword hx
    -- Each chain walks from its digit to the end, so the steps and the digits sum to `3 * 58`.
    have hadd : ∑ i : Fin V, (CHAIN_LENGTH - 1 - (x[i] : Nat)) + ∑ i : Fin V, (x[i] : Nat) =
          ∑ _i : Fin V, 3 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have := x[i].isLt
      simp only [CHAIN_LENGTH] at *
      omega
    rw [Finset.sum_const, Finset.card_fin, smul_eq_mul, hsum] at hadd
    rw [Finset.sum_congr rfl fun i _ => hc i]
    have hV : V * 3 = 174 := rfl
    have hT : TARGET_SUM = 106 := rfl
    omega

/-- A layer that yields a root makes `86` calls: its one-time signature and `16` path hashes. -/
theorem length_queriesWith_layerRoot (p : PublicParam) (l : Layer) (e : Nat) (m : Array UInt64)
    (s : LayerSignature) (h : (evalWithAnswerFn f (layerRoot H p l e m s)).isSome) :
    (queriesWith f (layerRoot H p l e m s)).length = 86 := by
  rw [layerRoot, evalWithAnswerFn_bind] at h
  rw [layerRoot, queriesWith_bind, List.length_append]
  rcases hleaf : evalWithAnswerFn f (otsLeaf H p l (UInt32.ofNat e) m s.randomizer s.chainValues)
    with _ | leaf
  · rw [hleaf] at h
    exact absurd h (by simp)
  · rw [length_queriesWith_otsLeaf f H hH _ _ _ _ _ _ (by rw [hleaf]; rfl)]
    dsimp only
    rw [queriesWith_bind, List.length_append, fold, length_queriesWith_climb f (nodeHash H p l)
      (fun _ _ _ => length_queriesWith_th f H hH _ _ _), Vector.length_toList]
    rfl

/-- An accepting verification makes exactly `172` calls under fixed answers. -/
theorem length_queriesWith_verifyWith (pk : PublicKey) (m : Message) (s : Signature)
    (h : evalWithAnswerFn f (verifyWith H pk m s) = true) :
    (queriesWith f (verifyWith H pk m s)).length = 172 := by
  rw [verifyWith, evalWithAnswerFn_bind] at h
  rw [verifyWith, queriesWith_bind, List.length_append]
  rcases hb : evalWithAnswerFn f
      (layerRoot H pk.publicParam .bottom s.leafIndex.toNat m.toArray s.bottom) with _ | bot
      <;> rw [hb] at h
  · exact absurd h (by simp)
  rw [length_queriesWith_layerRoot f H hH _ _ _ _ _ (by rw [hb]; rfl)]
  dsimp only at h ⊢
  rw [evalWithAnswerFn_bind] at h
  rw [queriesWith_bind, List.length_append]
  rcases ht : evalWithAnswerFn f
      (layerRoot H pk.publicParam .top (bottomTree s.leafIndex) bot.toArray s.top) with _ | root
      <;> rw [ht] at h
  · exact absurd h (by simp)
  rw [length_queriesWith_layerRoot f H hH _ _ _ _ _ (by rw [ht]; rfl)]
  rfl

end ExactVerify

end EthLib.Cryptography.Xmss.Cost
