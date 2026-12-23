module

public import EthLib.Execution.Evm.Precompiles.Ecrecover
public import EthLib.Cryptography.Proofs.Secp256k1.Recovery
public import EthLib.Execution.Proofs.Evm.Machine.Memory

/-!
# Proofs: `Evm.Precompiles.Ecrecover`

A nonempty output is the address of a key that verifies the signature.

Conversely, a signature made with a private key returns that key's address.

A call fails exactly when the gas is below its price, and else returns the output.

From Hegotá, a recovery with the check of its signer costs 3000 in all if warm, and 5900 if cold.

The price of an authorization of EIP-8037 is the sum of its parts, a recovery at 3000 among them.
-/

@[expose] public section

namespace EthLib.Execution.Evm.Precompiles.Ecrecover

open EthLib.Base (Fork byteAtOrZero byteAtOrZero_eq_getD ByteOrder.ofBE_toBE ByteOrder.toBE
  ByteOrder.length_toList_toBE)
open EthLib.Cryptography.Secp256k1
open EthLib.Cryptography.Secp256k1.Ecdsa

/-- The call data of a signature: the hash, then `v`, `r` and `s` as 32-byte big-endian integers. -/
def callData (hash : Vector UInt8 32) (v r s : Nat) : ByteArray :=
  ⟨(hash.toList ++ (ByteOrder.toBE 32 v).toList ++ (ByteOrder.toBE 32 r).toList
    ++ (ByteOrder.toBE 32 s).toList).toArray⟩

/-- The 32 bytes a word reads from a list are its slice. -/
private theorem word_toList (l : List UInt8) (start : Nat) (h : start + 32 ≤ l.length) :
    (word ⟨l.toArray⟩ start).toList = (l.drop start).take 32 := by
  apply List.ext_getElem
  · simp
    omega
  · intro i h1 h2
    simp [word, byteAtOrZero_eq_getD]
    rw [List.getElem?_eq_getElem (by simp at h1; omega)]
    rfl

private theorem callData_length (hash : Vector UInt8 32) (v r s : Nat) :
    (hash.toList ++ (ByteOrder.toBE 32 v).toList ++ (ByteOrder.toBE 32 r).toList
      ++ (ByteOrder.toBE 32 s).toList).length = 128 := by
  simp

private theorem callData_list (hash : Vector UInt8 32) (v r s : Nat) :
    hash.toList ++ (ByteOrder.toBE 32 v).toList ++ (ByteOrder.toBE 32 r).toList
      ++ (ByteOrder.toBE 32 s).toList
      = hash.toList
        ++ ((ByteOrder.toBE 32 v).toList
          ++ ((ByteOrder.toBE 32 r).toList ++ (ByteOrder.toBE 32 s).toList)) := by
  simp only [List.append_assoc]

theorem word_callData_hash (hash : Vector UInt8 32) (v r s : Nat) :
    word (callData hash v r s) 0 = hash := by
  apply Vector.toList_inj.mp
  rw [callData, word_toList _ _ (by rw [callData_length]; omega), callData_list, List.drop_zero,
    List.take_left' (by simp)]

private theorem word_callData_v (hash : Vector UInt8 32) (v r s : Nat) :
    (word (callData hash v r s) 32).toList = (ByteOrder.toBE 32 v).toList := by
  rw [callData, word_toList _ _ (by rw [callData_length]; omega), callData_list,
    List.drop_left' (by simp), List.take_left' (ByteOrder.length_toList_toBE 32 v)]

private theorem word_callData_r (hash : Vector UInt8 32) (v r s : Nat) :
    (word (callData hash v r s) 64).toList = (ByteOrder.toBE 32 r).toList := by
  rw [callData, word_toList _ _ (by rw [callData_length]; omega), callData_list,
    show (64 : Nat) = 32 + 32 from rfl, ← List.drop_drop, List.drop_left' (by simp),
    List.drop_left' (ByteOrder.length_toList_toBE 32 v),
      List.take_left' (ByteOrder.length_toList_toBE 32 r)]

private theorem word_callData_s (hash : Vector UInt8 32) (v r s : Nat) :
    (word (callData hash v r s) 96).toList = (ByteOrder.toBE 32 s).toList := by
  rw [callData, word_toList _ _ (by rw [callData_length]), callData_list,
    show (96 : Nat) = 32 + 32 + 32 from rfl, ← List.drop_drop, ← List.drop_drop,
    List.drop_left' (by simp),
    List.drop_left' (ByteOrder.length_toList_toBE 32 v),
      List.drop_left' (ByteOrder.length_toList_toBE 32 r),
    List.take_of_length_le (by rw [ByteOrder.length_toList_toBE])]

/-- The call data of a signature reads back as that signature.

This holds when `v`, `r` and `s` are below `2^256`. -/
theorem compute_callData (hash : Vector UInt8 32) {v r s : Nat} (hv : v < 2 ^ 256)
    (hr : r < 2 ^ 256)
    (hs : s < 2 ^ 256) : compute (callData hash v r s) = output hash v r s := by
  unfold compute
  rw [word_callData_hash, word_callData_v, word_callData_r, word_callData_s, ByteOrder.ofBE_toBE,
    ByteOrder.ofBE_toBE, ByteOrder.ofBE_toBE, Nat.mod_eq_of_lt (by simpa using hv),
    Nat.mod_eq_of_lt (by simpa using hr), Nat.mod_eq_of_lt (by simpa using hs)]

/-- The output is empty or 32 bytes. -/
theorem output_size (hash : Vector UInt8 32) (v r s : Nat) :
    (output hash v r s).size = 0 ∨ (output hash v r s).size = 32 := by
  unfold output
  split
  · split
    · right
      simp [ByteArray.size]
    · left
      rfl
  · left
    rfl

theorem compute_size (data : ByteArray) : (compute data).size = 0 ∨ (compute data).size = 32 :=
  output_size _ _ _ _

/-- Soundness: a nonempty output is the address of a key that verifies the signature. -/
theorem output_verify {hash : Vector UInt8 32} {v r s : Nat}
    (h : output hash v r s ≠ ByteArray.empty) :
    ∃ x y : Fp, verify (.affine x y) hash r s = true
      ∧ output hash v r s = ⟨(List.replicate 12 0 ++ (address x y).toList).toArray⟩ := by
  unfold output at h ⊢
  split at h
  · rename_i hv
    rw [dite_eq_left hv]
    split at h
    · rename_i x y heq
      exact ⟨x, y, verify_recover heq, rfl⟩
    · exact absurd rfl h
  · exact absurd rfl h

/-- The signer of a 32-byte output, 12 zero bytes then an address, is that address. -/
theorem outputSigner_ofAddress (a : Base.Address) :
    outputSigner ⟨(List.replicate 12 0 ++ a.toList).toArray⟩ = some a := by
  have hs : (⟨(List.replicate 12 0 ++ a.toList).toArray⟩ : ByteArray).size = 32 := by
    simp [ByteArray.size]
  unfold outputSigner
  rw [dite_eq_left hs, Option.some.injEq]
  apply Vector.ext
  intro i hi
  simp only [Vector.getElem_ofFn, ByteArray.getElem_eq_getElem_data, List.getElem_toArray]
  rw [List.getElem_append_right (by simp)]
  simp

/-- An empty output names no signer, and any other the address of a key that verifies. -/
theorem outputSigner_output (hash : Vector UInt8 32) (v r s : Nat) :
    (output hash v r s = ByteArray.empty ∧ outputSigner (output hash v r s) = none) ∨
      ∃ x y : Fp, verify (.affine x y) hash r s = true ∧
        outputSigner (output hash v r s) = some (address x y) := by
  by_cases he : output hash v r s = ByteArray.empty
  · refine .inl ⟨he, ?_⟩
    rw [he]
    rfl
  · obtain ⟨x, y, hverify, heq⟩ := output_verify he
    exact .inr ⟨x, y, hverify, by rw [heq, outputSigner_ofAddress]⟩

/-- Completeness: the address of a key that verifies a signature comes back.

It comes back for `v = 27` or for `v = 28`.

The bound `p <= r + n` is the one of `recover_of_verify`. -/
theorem output_of_verify {x y : Fp} {hash : Vector UInt8 32} {r s : Nat}
    (hv : verify (.affine x y) hash r s = true) (hp : Fp.modulus ≤ r + Fn.modulus) :
    ∃ v, (v = 27 ∨ v = 28) ∧
      output hash v r s = ⟨(List.replicate 12 0 ++ (address x y).toList).toArray⟩ := by
  obtain ⟨id, hid⟩ := recover_of_verify hv hp
  refine ⟨id.val + 27, by omega, ?_⟩
  unfold output
  rw [dite_eq_left (by omega)]
  have : (⟨id.val + 27 - 27, by omega⟩ : Fin 2) = id := Fin.ext (by simp)
  rw [this, hid]

/-- A high `s` is accepted.

Flipping `s` to `n - s` and `v` between 27 and 28 gives the same output. -/
theorem output_neg_s (hash : Vector UInt8 32) {v r s : Nat} (hv : v = 27 ∨ v = 28)
    (hs : 0 < s ∧ s < Fn.modulus) :
    output hash (55 - v) r (Fn.modulus - s) = output hash v r s := by
  unfold output
  rw [dite_eq_left (by omega), dite_eq_left hv]
  -- The id `55 - v - 27` is `1 - (v - 27)`.
  have hid : (⟨55 - v - 27, by omega⟩ : Fin 2) = 1 - ⟨v - 27, by omega⟩ := by
    rcases hv with rfl | rfl <;> rfl
  have hback : (1 : Fin 2) - (1 - ⟨v - 27, by omega⟩) = ⟨v - 27, by omega⟩ := by
    rcases hv with rfl | rfl <;> rfl
  rw [hid]
  -- Both recoveries give the same result: the same key, or both fail.
  cases h : recover hash r s ⟨v - 27, by omega⟩ with
  | ok q => rw [recover_neg_s h]
  | error e =>
    cases h' : recover hash r (Fn.modulus - s) (1 - ⟨v - 27, by omega⟩) with
    | error e' => rfl
    | ok q =>
      -- Flipping back would recover a key, a contradiction.
      have := recover_neg_s h'
      rw [show Fn.modulus - (Fn.modulus - s) = s by omega, hback, h] at this
      cases this

/-- Only the first 128 bytes count: two inputs that read the same there give the same output.

So data past 128 bytes is ignored, and a short input is read as if padded with zeros. -/
theorem compute_congr {d1 d2 : ByteArray} (h : ∀ i < 128, byteAtOrZero d1 i = byteAtOrZero d2 i) :
    compute d1 = compute d2 := by
  have hw : ∀ k, k ≤ 96 → word d1 k = word d2 k := fun k hk =>
    Vector.ext fun i hi => by simp only [word, Vector.getElem_ofFn]; exact h _ (by omega)
  unfold compute
  rw [hw 0 (by omega), hw 32 (by omega), hw 64 (by omega), hw 96 (by omega)]

/-- Two inputs that read the same in their first 128 bytes have the same vouch key.

So data past 128 bytes is not part of the key, and a short input is read as if padded with zeros.
-/
theorem vouchSlot_congr {d1 d2 : ByteArray}
    (h : ∀ i < 128, byteAtOrZero d1 i = byteAtOrZero d2 i) : vouchSlot d1 = vouchSlot d2 := by
  have hw : ∀ k, k ≤ 96 → word d1 k = word d2 k := fun k hk =>
    Vector.ext fun i hi => by simp only [word, Vector.getElem_ofFn]; exact h _ (by omega)
  unfold vouchSlot
  rw [hw 0 (by omega), hw 32 (by omega), hw 64 (by omega), hw 96 (by omega)]

/-- From Hegotá, the two charges of a recovery whose signer is warm add to 3000.

They are the price of the call and the check of the signer's code, and 3000 was the price before. -/
theorem ecrecoverGas_add_warm_check {fork : Fork} (h : fork ≥ .hegota) :
    ecrecoverGas fork + externalBaseCost fork .warm = GAS_ECRECOVER := by
  have hg : fork ≥ .glamsterdam :=
    Nat.le_trans (by decide : Fork.glamsterdam.ctorIdx ≤ Fork.hegota.ctorIdx) h
  simp [ecrecoverGas, externalBaseCost, accountAccessCost, h, hg, GAS_ECRECOVER,
    GasCosts.WARM_ACCESS]

/-- From Hegotá, the two charges of a recovery whose signer is cold add to 5900. -/
theorem ecrecoverGas_add_cold_check {fork : Fork} (h : fork ≥ .hegota) :
    ecrecoverGas fork + externalBaseCost fork .cold = 5900 := by
  have hg : fork ≥ .glamsterdam :=
    Nat.le_trans (by decide : Fork.glamsterdam.ctorIdx ≤ Fork.hegota.ctorIdx) h
  simp [ecrecoverGas, externalBaseCost, accountAccessCost, h, hg, GAS_ECRECOVER,
    GasCosts.WARM_ACCESS]

/-- With too little gas, the call fails. -/
theorem ecrecover_outOfGas (fork : Fork) (data : ByteArray) {gas : Nat}
    (h : gas < ecrecoverGas fork) :
    ecrecover fork data gas = .error (.outOfGas (ecrecoverGas fork) gas) := by
  rw [ecrecover, ite_eq_left h]

/-- With enough gas, the call succeeds, with the output of the operation. -/
theorem ecrecover_ok (fork : Fork) (data : ByteArray) {gas : Nat}
    (h : ecrecoverGas fork ≤ gas) :
    ecrecover fork data gas = .ok (compute data) := by
  rw [ecrecover, ite_eq_right (by omega)]

/-- A call succeeds exactly when the gas covers the price, and then returns the output. -/
theorem ecrecover_eq_ok_iff (fork : Fork) (data : ByteArray) (gas : Nat) (out : ByteArray) :
    ecrecover fork data gas = .ok out ↔ ecrecoverGas fork ≤ gas ∧ out = compute data := by
  by_cases short : gas < ecrecoverGas fork
  · rw [ecrecover_outOfGas fork data short]
    constructor
    · intro wrong
      simp at wrong
    · intro ⟨enough, _⟩
      omega
  · rw [ecrecover_ok fork data (by omega)]
    constructor
    · intro same
      exact ⟨by omega, (Except.ok.inj same).symm⟩
    · intro ⟨_, same⟩
      rw [same]

/-- A call fails exactly when the gas is below the price, and the error carries both. -/
theorem ecrecover_eq_error_iff (fork : Fork) (data : ByteArray) (gas : Nat) (e : EcrecoverError) :
    ecrecover fork data gas = .error e ↔
      gas < ecrecoverGas fork ∧ e = .outOfGas (ecrecoverGas fork) gas := by
  by_cases short : gas < ecrecoverGas fork
  · rw [ecrecover_outOfGas fork data short]
    constructor
    · intro same
      exact ⟨short, (Except.error.inj same).symm⟩
    · intro ⟨_, same⟩
      rw [same]
  · rw [ecrecover_ok fork data (by omega)]
    constructor
    · intro wrong
      simp at wrong
    · intro ⟨below, _⟩
      exact absurd below short

/-! ## The three empty outputs

Each documented cause gives the empty output. -/

/-- A `v` other than 27 and 28 gives the empty output. -/
theorem output_of_bad_v (hash : Vector UInt8 32) {v : Nat} (r s : Nat) (hv : ¬(v = 27 ∨ v = 28)) :
    output hash v r s = ByteArray.empty := by
  rw [output, dite_eq_right hv]

/-- An `r` or an `s` outside `[1, n - 1]` gives the empty output. -/
theorem output_of_range (hash : Vector UInt8 32) (v : Nat) {r s : Nat}
    (h : ¬((0 < r ∧ r < Fn.modulus) ∧ (0 < s ∧ s < Fn.modulus))) :
    output hash v r s = ByteArray.empty := by
  unfold output
  split
  · split
    · rename_i heq
      exact absurd (recover_range heq) h
    · rfl
  · rfl

/-- A recovery that fails gives the empty output. -/
theorem output_of_recover_error (hash : Vector UInt8 32) {v r s : Nat} (hv : v = 27 ∨ v = 28) {e}
    (h : recover hash r s ⟨v - 27, by omega⟩ = .error e) : output hash v r s = ByteArray.empty := by
  rw [output, dite_eq_left hv, h]

/-- A recovered key gives its address, left-padded to 32 bytes. -/
theorem output_of_recover (hash : Vector UInt8 32) {v r s : Nat} (hv : v = 27 ∨ v = 28) {x y : Fp}
    (h : recover hash r s ⟨v - 27, by omega⟩ = .ok (.affine x y)) :
    output hash v r s = ⟨(List.replicate 12 0 ++ (address x y).toList).toArray⟩ := by
  rw [output, dite_eq_left hv, h]

/-! ## The signer's address -/

/-- A signature made with the private key `d` returns the address of `d`.

The signer has the nonce `k`, `R = k G = (x, y)` with `x < n`, and `s = k^(-1) (e + x d)`.

Then `v = 27 + parity(y)`, as Appendix F of the Yellow Paper sets it. -/
theorem output_sign (d k : Fn) (hash : Vector UInt8 32) (hd : d ≠ 0) {x y : Fp}
    (hR : Point.mul k .generator = .affine x y) (hx : x.val < Fn.modulus) (hx0 : x.val ≠ 0)
    (hs : k.inv * (Fin.ofNat _ (hashToInt hash) + Fin.ofNat _ x.val * d) ≠ 0) :
    ∃ a, addressOfPrivateKey d = some a ∧
      output hash (27 + (parityId y).val) x.val
        (k.inv * (Fin.ofNat _ (hashToInt hash) + Fin.ofNat _ x.val * d)).val
        = ⟨(List.replicate 12 0 ++ a.toList).toArray⟩ := by
  have hrec := recover_sign d k hash hd hR hx hx0 hs
  have hv : 27 + (parityId y).val = 27 ∨ 27 + (parityId y).val = 28 := by omega
  have hid : (⟨27 + (parityId y).val - 27, by omega⟩ : Fin 2) = parityId y := Fin.ext (by simp)
  unfold addressOfPrivateKey
  cases hQ : Point.mul d .generator with
  | infinity => exact absurd hQ (mul_generator_ne_infinity hd)
  | affine qx qy =>
    refine ⟨address qx qy, rfl, ?_⟩
    rw [hQ] at hrec
    rw [output, dite_eq_left hv, hid, hrec]

/-- Two errors with one code come from one constructor. -/
theorem EcrecoverError.code_injective (e₁ e₂ : EcrecoverError) (h : e₁.code = e₂.code) :
    e₁.ctorIdx = e₂.ctorIdx := by
  -- The type has one constructor, so both errors come from it.
  cases e₁; cases e₂; rfl

end EthLib.Execution.Evm.Precompiles.Ecrecover

namespace EthLib.Execution.Evm

open GasCosts

/-- The price of an authorization is the sum that EIP-8037 gives.

It adds 101 bytes of call data at 16 gas each, ECRECOVER, a cold access and two warm accesses.

The recovery keeps 3000 from Hegotá, where the precompile charges 2800. -/
theorem executionPerAuthBaseCost_eq :
    EXECUTION_PER_AUTH_BASE_COST =
      101 * 16 + Precompiles.Ecrecover.GAS_ECRECOVER +
        accountAccessCost .glamsterdam .cold + 2 * WARM_ACCESS := by
  decide

end EthLib.Execution.Evm
