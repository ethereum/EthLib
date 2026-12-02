module

public import EthLib.Cryptography.Proofs.Wots
public import EthLib.Cryptography.Proofs.Xmss.CodeSize
public import EthLib.Cryptography.Proofs.Xmss.Ots
public import EthLib.Cryptography.Proofs.Xmss.TweakableHash
public import EthLib.Cryptography.Proofs.Xmss.Security.XmssSecurity.Convert

/-!
# Proofs: the codeword search rarely fails, in the random-oracle model

To sign, a one-time key hashes the message under up to `2^32` randomizers, one after another.

It keeps the first whose 16-byte digest is a codeword, and signing fails if none is.

Here the hash is a random oracle, and its cache holds none of the trial inputs yet.

The bound is for one search, so for one layer of a signature.

Whether the signer's cache holds a trial input when the search starts is not proved here.

An empty cache holds none, and a corollary states the bound from it.
-/

@[expose] public section

namespace EthLib.Cryptography.Xmss

open EthLib.Cryptography.Xmss.Constants
open OracleSpec OracleComp ENNReal

/-! ## The codewords among the digests -/

/-- Exactly `|C|` digests are codewords.

A codeword's digest is unique, and padding a codeword with 6 zero digits gives its digest. -/
theorem card_codeword : Nat.card {d : Digest // (codeword? d).isSome} = CODE_SIZE := by
  classical
  let e : {d : Digest // (codeword? d).isSome}
      ≃ {x : Vector (Fin CHAIN_LENGTH) V // Internal.digitSum x = TARGET_SUM} :=
    Equiv.ofBijective
      (fun d => ⟨(codeword? d.1).get d.2,
        (codeword?_eq_some (Option.some_get d.2).symm).2.2⟩) ⟨fun d d' h => ?_, fun x => ?_⟩
  · rw [Nat.card_congr e, card_onTarget]
  · apply Subtype.ext
    have h' := congrArg Subtype.val h
    simp only at h'
    have h1 : codeword? d.1 = some ((codeword? d'.1).get d'.2) := by
      rw [← h']
      exact (Option.some_get _).symm
    exact eq_of_codeword h1 (Option.some_get _).symm
  · obtain ⟨y, hcw⟩ := exists_codeword (by rw [← digitSum_eq_sum]; exact x.2)
    refine ⟨⟨y, by rw [hcw]; rfl⟩, Subtype.ext ?_⟩
    simp [hcw]

/-- The other `2^128 - |C|` digests are not codewords. -/
theorem card_not_codeword : Nat.card {d : Digest // codeword? d = none} = 2 ^ 128 - CODE_SIZE := by
  have h := Nat.card_congr (Equiv.sumCompl fun d : Digest => (codeword? d).isSome)
  rw [Nat.card_sum, card_codeword, Nat.card_eq_fintype_card (α := Digest), card_digest] at h
  rw [← h, Nat.add_sub_cancel_left]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun d => by simp)

/-- The first half of a uniform 32-byte answer is a uniform 16-byte digest. -/
theorem prEvent_halfOf_ofOutput (P : Digest → Prop) :
    Pr{let u ← $ᵗ XmssSecurity.HashOutput}[P (halfOf 0 (Unforgeability.ofOutput u))]
      = (Nat.card {d : Digest // P d} : ℝ≥0∞) / 2 ^ 128 := by
  simp only [Unforgeability.halfOf_zero_ofOutput]
  exact HashSig.prEvent_ofDigestLanes_truncateHash P

/-- One fresh trial misses the code with probability `1 - |C| / 2^128`. -/
theorem prEvent_not_codeword :
    Pr{let u ← $ᵗ XmssSecurity.HashOutput}[codeword? (halfOf 0 (Unforgeability.ofOutput u)) = none]
      = ((2 ^ 128 - CODE_SIZE : ℕ) : ℝ≥0∞) / 2 ^ 128 := by
  rw [prEvent_halfOf_ofOutput (fun d => codeword? d = none), card_not_codeword]

/-- Distinct trials below `2^32` have distinct randomizers. -/
theorem trialRandomizer_inj (base : Randomizer) {j j' : ℕ} (hj : j < 2 ^ 32) (hj' : j' < 2 ^ 32)
    (h : trialRandomizer base j = trialRandomizer base j') : j = j' := by
  have := congrArg Hash.Keccak.Lanes2.toNat h
  simp only [toNat_trialRandomizer] at this
  have hb := Hash.Keccak.Lanes2.toNat_lt base
  omega

/-- The hash input of trial `j` of a search of key `e` on `layer`, from the base `base`. -/
def trialInput (publicParam : PublicParam) (layer : Layer) (e : UInt32) (msg : Array UInt64)
    (base : Randomizer) (j : ℕ) : XmssSecurity.HashInput :=
  Hash.Keccak.lanesBytes
    (thInput publicParam (Address.msg layer e) (msg ++ (trialRandomizer base j).toArray))

/-- Equal trial inputs come from equal randomizers. -/
theorem trialRandomizer_eq_of_trialInput_eq {publicParam : PublicParam} {layer : Layer}
    {e : UInt32} {msg : Array UInt64} {base base' : Randomizer} {j j' : ℕ}
    (h : trialInput publicParam layer e msg base j = trialInput publicParam layer e msg base' j') :
    trialRandomizer base j = trialRandomizer base' j' := by
  have hin := (thInput_inj (Hash.Keccak.lanesBytes_injective h)).2.2
  have hr := (Array.append_inj hin rfl).2
  simp only [Hash.Keccak.Lanes2.toArray, List.toArray, Array.mk.injEq, List.cons.injEq,
    and_true] at hr
  exact Hash.Keccak.Lanes2.ext hr.1 hr.2

/-- A trial of the search over `H` is one query, whose answer's digest is tested. -/
theorem codeword_messageDigest_queryH (publicParam : PublicParam) (layer : Layer) (e : UInt32)
    (msg : Array UInt64) (rho : Randomizer) :
    (codeword? <$> messageDigest Unforgeability.queryH publicParam layer e msg rho :
        OracleComp XmssSecurity.OracleWorld _) =
      (fun u => codeword? (halfOf 0 (Unforgeability.ofOutput u))) <$>
        liftM (XmssSecurity.HashSpec.query
          (Hash.Keccak.lanesBytes (thInput publicParam (Address.msg layer e)
            (msg ++ rho.toArray)))) := by
  simp only [messageDigest, th, Unforgeability.queryH, HashSig.queryLanes,
    map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_apply]
  rfl

/-- **All `2^32` trials miss the code with probability `(1 - |C| / 2^128)^(2^32)`.**

The hash is a lazily sampled random oracle, and the search starts from any cache.

The cache must hold none of the `2^32` inputs that the trials hash.

The randomizer base, the message, the key and its layer are arbitrary. -/
theorem prEvent_findCodeword_none (publicParam : PublicParam) (layer : Layer) (e : UInt32)
    (msg : Array UInt64) (base : Randomizer) (cache : XmssSecurity.HashSpec.QueryCache)
    (hfresh : ∀ j < MAX_RANDOMIZER_TRIALS,
      cache (Hash.Keccak.lanesBytes
        (thInput publicParam (Address.msg layer e) (msg ++ (trialRandomizer base j).toArray)))
        = none) :
    Pr{let z ← (simulateQ XmssSecurity.HashSpec.romImpl (Internal.findCodeword
        Unforgeability.queryH publicParam layer e msg base 0
          MAX_RANDOMIZER_TRIALS)).run' cache}[z = none]
      = (((2 ^ 128 - CODE_SIZE : ℕ) : ℝ≥0∞) / 2 ^ 128) ^ MAX_RANDOMIZER_TRIALS := by
  rw [← prEvent_not_codeword, Internal.findCodeword_eq]
  -- The trial inputs are distinct, so the trials see fresh, independent, uniform digests.
  refine Wots.prEvent_findFirst_romImpl_none (trialRandomizer base)
    (fun rho => Hash.Keccak.lanesBytes
      (thInput publicParam (Address.msg layer e) (msg ++ rho.toArray)))
    (fun u => codeword? (halfOf 0 (Unforgeability.ofOutput u))) _ (fun rho => ?_) _ 0 cache
    (fun j j' _ hj _ hj' h => ?_) (fun j _ hj => hfresh j (by omega))
  · simp only [messageDigest, th, Unforgeability.queryH,
      map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_apply]
    rfl
  · have hrho : trialRandomizer base j = trialRandomizer base j' :=
      trialRandomizer_eq_of_trialInput_eq (publicParam := publicParam) (layer := layer)
        (e := e) (msg := msg) h
    exact trialRandomizer_inj base (by simpa [MAX_RANDOMIZER_TRIALS] using hj)
      (by simpa [MAX_RANDOMIZER_TRIALS] using hj') hrho

/-- With uniform digests, all `2^32` trials miss the code with probability below `exp(-4000)`.

`(1 - p)^(2^32) <= exp(-p)^(2^32) = exp(-2^32 p)`, and `2^32 p >= 4000`.

That is below `2^-5770`. -/
theorem all_trials_fail_probability :
    (1 - (CODE_SIZE : ℝ) / 2 ^ 128) ^ MAX_RANDOMIZER_TRIALS ≤ Real.exp (-4000) := by
  -- One trial succeeds with probability `p = |C| / 2^128 = 2^-20.0045`, about one in 1,051,863.
  set p : ℝ := (CODE_SIZE : ℝ) / 2 ^ 128
  -- So `2^32` trials expect 4083.2 codewords.
  have hmean : (4000 : ℝ) ≤ 2 ^ 32 * p := by
    simp only [p, CODE_SIZE]
    norm_num
  have hp : 0 ≤ 1 - p := by
    simp only [p, CODE_SIZE]
    norm_num
  calc (1 - p) ^ MAX_RANDOMIZER_TRIALS
      ≤ Real.exp (-p) ^ MAX_RANDOMIZER_TRIALS :=
        pow_le_pow_left₀ hp (by linarith [Real.add_one_le_exp (-p)]) _
    _ = Real.exp (-(2 ^ 32 * p)) := by
        rw [← Real.exp_nat_mul, MAX_RANDOMIZER_TRIALS]
        congr 1
        push_cast
        ring
    _ ≤ Real.exp (-4000) := Real.exp_le_exp.mpr (by linarith)

/-- **All `2^32` trials miss the code with probability below `exp(-4000)`.**

The hypotheses are those of the exact probability above. -/
theorem prEvent_findCodeword_none_le (publicParam : PublicParam) (layer : Layer) (e : UInt32)
    (msg : Array UInt64) (base : Randomizer) (cache : XmssSecurity.HashSpec.QueryCache)
    (hfresh : ∀ j < MAX_RANDOMIZER_TRIALS,
      cache (Hash.Keccak.lanesBytes
        (thInput publicParam (Address.msg layer e) (msg ++ (trialRandomizer base j).toArray)))
        = none) :
    Pr{let z ← (simulateQ XmssSecurity.HashSpec.romImpl (Internal.findCodeword
        Unforgeability.queryH publicParam layer e msg base 0
          MAX_RANDOMIZER_TRIALS)).run' cache}[z = none]
      ≤ ENNReal.ofReal (Real.exp (-4000)) := by
  rw [prEvent_findCodeword_none publicParam layer e msg base cache hfresh,
    HashSig.ofReal_one_sub_div _ _ (by simp [CODE_SIZE]),
    ← ENNReal.ofReal_pow (by norm_num [CODE_SIZE])]
  exact ENNReal.ofReal_le_ofReal all_trials_fail_probability

/-- From an empty cache, all `2^32` trials miss the code with probability below `exp(-4000)`. -/
theorem prEvent_findCodeword_none_le_empty (publicParam : PublicParam) (layer : Layer) (e : UInt32)
    (msg : Array UInt64) (base : Randomizer) :
    Pr{let z ← (simulateQ XmssSecurity.HashSpec.romImpl (Internal.findCodeword
        Unforgeability.queryH publicParam layer e msg base 0
          MAX_RANDOMIZER_TRIALS)).run' ∅}[z = none]
      ≤ ENNReal.ofReal (Real.exp (-4000)) :=
  prEvent_findCodeword_none_le publicParam layer e msg base ∅ fun _ _ => rfl

end EthLib.Cryptography.Xmss
