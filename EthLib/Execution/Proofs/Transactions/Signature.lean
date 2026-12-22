module

public import EthLib.Cryptography.Proofs.Secp256k1.Recovery
public import EthLib.Execution.Proofs.Transactions.Types
public import EthLib.Execution.Transactions.Signature
public import EthLib.Execution.Transactions.Validity
public import EthLib.Serialization.Proofs.Rlp.Scalar

/-!
# Proofs: the sender of a transaction

The theorems say when a signature names a sender, and which sender it names.

They give the recovery id that each transaction signs, and the chain that a legacy one signs.

They also say what each signing hash covers.
-/

@[expose] public section

namespace EthLib.Execution.Transactions

open EthLib.Base
open EthLib.Cryptography.Secp256k1
open EthLib.Serialization.Rlp
open EthLib.Cryptography.Hash.Keccak (keccak256)

/-! ## The ranges of `r` and `s` -/

/-- The range check accepts `s` in `[1, n / 2]` from Homestead, and in `[1, n - 1]` before. -/
theorem validS_eq_true_iff {fork : Fork} {s : Nat} :
    validS fork s = true ↔
      0 < s ∧ (if .homestead ≤ fork then s ≤ Fn.modulus / 2 else s < Fn.modulus) := by
  by_cases hFork : Fork.homestead ≤ fork
  · simp [validS, hFork, Ecdsa.isLowS]
  · simp [validS, hFork]

/-- From Homestead, exactly one of `s` and `n - s` passes the range check whenever `0 < s < n`. -/
theorem validS_modulus_sub {fork : Fork} (hFork : .homestead ≤ fork) {s : Nat}
    (hs : 0 < s) (hn : s < Fn.modulus) :
    validS fork (Fn.modulus - s) = !validS fork s := by
  have hSub : 0 < Fn.modulus - s := by omega
  simp [validS, hFork, hs, hSub, Ecdsa.isLowS_neg]

/-- Before Homestead, `n - s` passes the range check whenever `0 < s < n`. -/
theorem validS_modulus_sub_of_lt_homestead {fork : Fork} (hFork : fork < .homestead) {s : Nat}
    (hs : 0 < s) (hn : s < Fn.modulus) :
    validS fork (Fn.modulus - s) = true := by
  have hNot : ¬ Fork.homestead ≤ fork := Nat.not_le.mpr hFork
  rw [validS_eq_true_iff]
  simp only [hNot, ↓reduceIte]
  omega

/-- The upper endpoint `n / 2` passes the range check from Homestead. -/
theorem validS_modulus_div_two {fork : Fork} (hFork : .homestead ≤ fork) :
    validS fork (Fn.modulus / 2) = true := by
  have hOrder : 2 < Fn.modulus := by decide
  rw [validS_eq_true_iff]
  simp only [hFork, ↓reduceIte]
  omega

/-- Values above `n / 2` fail the range check from Homestead. -/
theorem validS_eq_false_of_half_lt {fork : Fork} (hFork : .homestead ≤ fork)
    {s : Nat} (hs : Fn.modulus / 2 < s) : validS fork s = false := by
  rw [← Bool.not_eq_true, validS_eq_true_iff]
  simp [hFork, Nat.not_le.mpr hs]

/-- Before Homestead, the upper endpoint `n - 1` passes the range check. -/
theorem validS_modulus_sub_one {fork : Fork} (hFork : fork < .homestead) :
    validS fork (Fn.modulus - 1) = true := by
  have hNot : ¬ Fork.homestead ≤ fork := Nat.not_le.mpr hFork
  have hOrder : 2 < Fn.modulus := by decide
  rw [validS_eq_true_iff]
  simp only [hNot, ↓reduceIte]
  omega

/-- A second integer of 0 fails the range check at every fork. -/
theorem validS_zero (fork : Fork) : validS fork 0 = false := by
  rw [← Bool.not_eq_true, validS_eq_true_iff]
  simp

/-- A second integer of `n` or more fails the range check at every fork. -/
theorem validS_eq_false_of_modulus_le {fork : Fork} {s : Nat} (hs : Fn.modulus ≤ s) :
    validS fork s = false := by
  by_cases hFork : Fork.homestead ≤ fork
  · have hOrder : 2 < Fn.modulus := by decide
    exact validS_eq_false_of_half_lt hFork (by omega)
  · rw [← Bool.not_eq_true, validS_eq_true_iff]
    simp [hFork, Nat.not_lt.mpr hs]

/-- A signature whose `r` or `s` falls outside its range names no sender. -/
theorem recoverSender_of_invalid_range {fork : Fork} {tx : Transaction}
    (h : tx.r.toNat = 0 ∨ Fn.modulus ≤ tx.r.toNat ∨ validS fork tx.s.toNat = false) :
    recoverSender fork tx = .error .invalidSignature := by
  have hr : ¬ (0 < tx.r.toNat ∧ tx.r.toNat < Fn.modulus ∧ validS fork tx.s.toNat = true) := by
    rcases h with h | h | h <;> simp [h]
  simp only [recoverSender, hr, ↓reduceIte]

/-- A first integer outside `[1, n - 1]` names no sender. -/
theorem recoverSender_r_out {fork : Fork} {tx : Transaction}
    (h : tx.r.toNat = 0 ∨ Fn.modulus ≤ tx.r.toNat) :
    recoverSender fork tx = .error .invalidSignature :=
  recoverSender_of_invalid_range (h.elim .inl (.inr ∘ .inl))

/-- A second integer of 0 names no sender. -/
theorem recoverSender_s_zero {fork : Fork} {tx : Transaction} (h : tx.s.toNat = 0) :
    recoverSender fork tx = .error .invalidSignature :=
  recoverSender_of_invalid_range (.inr (.inr (h ▸ validS_zero fork)))

/-- A second integer of `n` or more names no sender, at every fork. -/
theorem recoverSender_s_ge {fork : Fork} {tx : Transaction} (h : Fn.modulus ≤ tx.s.toNat) :
    recoverSender fork tx = .error .invalidSignature :=
  recoverSender_of_invalid_range (.inr (.inr (validS_eq_false_of_modulus_le h)))

/-- From Homestead, a second integer above `n / 2` names no sender. -/
theorem recoverSender_high_s {fork : Fork} {tx : Transaction} (hFork : fork ≥ .homestead)
    (h : Fn.modulus / 2 < tx.s.toNat) : recoverSender fork tx = .error .invalidSignature :=
  recoverSender_of_invalid_range (.inr (.inr (validS_eq_false_of_half_lt hFork h)))

/-! ## The `v` of a legacy transaction

The `v` gives the chain and the recovery id, as EIP-155 lays them out.
-/

/-- A `v` of 27 signs no chain, with the recovery id 0. -/
theorem legacyRecovery_27 (fork : Fork) : legacyRecovery fork 27 = .ok (none, 0) := by
  simp [legacyRecovery]

/-- A `v` of 28 signs no chain, with the recovery id 1. -/
theorem legacyRecovery_28 (fork : Fork) : legacyRecovery fork 28 = .ok (none, 1) := by
  simp [legacyRecovery]

/-- From Spurious Dragon, `v = 35 + 2 c + y` signs the chain `c` with the recovery id `y`.

The chain is below 2^64. -/
theorem legacyRecovery_eip155 {fork : Fork} (hFork : fork ≥ .spuriousDragon) (c : Nat)
    (y : Fin 2) (hc : c < 2 ^ 64) :
    legacyRecovery fork (BitVec.ofNat 256 (35 + 2 * c + y.val)) =
      .ok (some (BitVec.ofNat 256 c), y) := by
  have hy := y.isLt
  have hv : (BitVec.ofNat 256 (35 + 2 * c + y.val)).toNat = 35 + 2 * c + y.val := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have h27 : 35 + 2 * c + y.val ≠ 27 := by omega
  have h28 : 35 + 2 * c + y.val ≠ 28 := by omega
  have hc : (35 + 2 * c + y.val - 35) / 2 = c := by omega
  have h35 : 35 ≤ 35 + 2 * c + y.val ∧ (35 + 2 * c + y.val - 35) / 2 < 2 ^ 64 := by omega
  simp only [legacyRecovery, hv, h27, h28, hFork, h35, and_self, ↓reduceIte]
  have hParity : Fin.ofNat 2 ((35 + 2 * c + y.val - 35) % 2) = y := by
    apply Fin.ext
    simp only [Fin.val_ofNat]
    omega
  rw [hc, hParity]

/-- A `v` whose chain is 2^64 or more names no sender. -/
theorem legacyRecovery_chain_ge {fork : Fork} {v : U256} (h27 : v.toNat ≠ 27)
    (h28 : v.toNat ≠ 28) (hc : 2 ^ 64 ≤ (v.toNat - 35) / 2) :
    legacyRecovery fork v = .error .invalidSignature := by
  have : ¬(35 ≤ v.toNat ∧ (v.toNat - 35) / 2 < 2 ^ 64) := fun h => absurd h.2 (by omega)
  simp only [legacyRecovery, h27, h28, this, ↓reduceIte, ite_self]

/-- Before Spurious Dragon, a `v` other than 27 and 28 names no sender. -/
theorem legacyRecovery_pre155 {fork : Fork} (hFork : fork < .spuriousDragon) {v : U256}
    (h27 : v.toNat ≠ 27) (h28 : v.toNat ≠ 28) :
    legacyRecovery fork v = .error .invalidSignature := by
  have : ¬ fork ≥ .spuriousDragon := fun h => absurd (Nat.lt_of_lt_of_le hFork h) (Nat.lt_irrefl _)
  simp [legacyRecovery, h27, h28, this]

/-- Legacy recovery gives no chain and the id `y` exactly when `v` is `27 + y`. -/
theorem legacyRecovery_eq_ok_none_iff {fork : Fork} {v : U256} {id : Fin 2} :
    legacyRecovery fork v = .ok (none, id) ↔ v.toNat = 27 + id.val := by
  have hid := id.isLt
  unfold legacyRecovery
  split_ifs with h27 h28
  · simp only [Except.ok.injEq, Prod.mk.injEq, true_and, h27, Fin.ext_iff]
    omega
  · simp only [Except.ok.injEq, Prod.mk.injEq, true_and, h28, Fin.ext_iff]
    omega
  all_goals
    simp only [Except.ok.injEq, Prod.mk.injEq, reduceCtorEq, false_and, false_iff, ne_eq]
    omega

/-- Legacy recovery gives chain `c` and id `y` exactly when `v = 35 + 2 c + y`, with `c < 2^64`.

It does so only from Spurious Dragon. -/
theorem legacyRecovery_eq_ok_some_iff {fork : Fork} {v c : U256} {id : Fin 2} :
    legacyRecovery fork v = .ok (some c, id) ↔
      .spuriousDragon ≤ fork ∧ 35 ≤ v.toNat ∧ (v.toNat - 35) / 2 < 2 ^ 64 ∧
        c.toNat = (v.toNat - 35) / 2 ∧ id.val = (v.toNat - 35) % 2 := by
  constructor
  · intro h
    unfold legacyRecovery at h
    split at h
    · have hChain := (Prod.mk.inj (Except.ok.inj h)).1
      nomatch hChain
    split at h
    · have hChain := (Prod.mk.inj (Except.ok.inj h)).1
      nomatch hChain
    split at h
    · rename_i hFork
      split at h
      · rename_i hRange
        have hPair := Except.ok.inj h
        have hChain := Option.some.inj (Prod.mk.inj hPair).1
        have hId := (Prod.mk.inj hPair).2
        have hBound : (v.toNat - 35) / 2 < 2 ^ 256 := by omega
        refine ⟨hFork, hRange.1, hRange.2, ?_, ?_⟩
        · rw [← hChain, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hBound]
        · rw [← hId, Fin.val_ofNat, Nat.mod_mod]
      · nomatch h
    · nomatch h
  · rintro ⟨hFork, h35, h64, hc, hid⟩
    have hidLt := id.isLt
    have he : v = BitVec.ofNat 256 (35 + 2 * c.toNat + id.val) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      omega
    have hc' : BitVec.ofNat 256 c.toNat = c := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt c.isLt]
    rw [he, legacyRecovery_eip155 hFork c.toNat id (by omega), hc']

/-- Legacy recovery rejects exactly the `v` that is neither 27 nor 28 and encodes no accepted chain.

A chain is accepted from Spurious Dragon, and only below `2^64`. -/
theorem legacyRecovery_eq_error_iff {fork : Fork} {v : U256} :
    legacyRecovery fork v = .error .invalidSignature ↔
      ¬ (v.toNat = 27 ∨ v.toNat = 28 ∨
        (.spuriousDragon ≤ fork ∧ 35 ≤ v.toNat ∧ (v.toNat - 35) / 2 < 2 ^ 64)) := by
  unfold legacyRecovery
  split_ifs <;> simp_all

/-- The values from 29 through 34 give an invalid signature at every fork. -/
theorem legacyRecovery_gap {fork : Fork} {v : U256} (hLo : 29 ≤ v.toNat)
    (hHi : v.toNat ≤ 34) : legacyRecovery fork v = .error .invalidSignature := by
  rw [legacyRecovery_eq_error_iff]
  rintro (h | h | ⟨_, h, _⟩) <;> omega

/-- From Spurious Dragon, a `v` of `2^65 + 34` gives chain `2^64 - 1` and id 1. -/
theorem legacyRecovery_eip155_max {fork : Fork} (hFork : .spuriousDragon ≤ fork) :
    legacyRecovery fork (.ofNat 256 (2 ^ 65 + 34)) =
      .ok (some (.ofNat 256 (2 ^ 64 - 1)), 1) := by
  -- `exact` checks this much faster than a term proof does.
  exact legacyRecovery_eip155 hFork (2 ^ 64 - 1) 1 (by decide)

/-- Values from `2^65 + 35` upward give an invalid signature at every fork. -/
theorem legacyRecovery_eq_error_of_v_ge {fork : Fork} {v : U256}
    (hv : 2 ^ 65 + 35 ≤ v.toNat) : legacyRecovery fork v = .error .invalidSignature :=
  legacyRecovery_chain_ge (by omega) (by omega) (by omega)

/-- A successful recovery of a legacy `v` determines that `v`, even across forks. -/
theorem legacyRecovery_injective_of_ok {fork fork' : Fork} {v w : U256}
    {result : Option U256 × Fin 2} (hv : legacyRecovery fork v = .ok result)
    (hw : legacyRecovery fork' w = .ok result) : v = w := by
  apply BitVec.eq_of_toNat_eq
  obtain ⟨chain, id⟩ := result
  cases chain with
  | none =>
    exact (legacyRecovery_eq_ok_none_iff.mp hv).trans (legacyRecovery_eq_ok_none_iff.mp hw).symm
  | some c =>
    obtain ⟨_, hv35, _, hvc, hvi⟩ := legacyRecovery_eq_ok_some_iff.mp hv
    obtain ⟨_, hw35, _, hwc, hwi⟩ := legacyRecovery_eq_ok_some_iff.mp hw
    omega

/-! ## The sender is the key that the signature recovers -/

/-- A sender is the address of the key that the signature recovers on the signing hash. -/
theorem recoverSender_eq_ok {fork : Fork} {tx : Transaction} {sender : Address}
    (h : recoverSender fork tx = .ok sender) :
    ∃ hash id x y, signingInput fork tx = .ok (hash, id) ∧
      Ecdsa.recover hash tx.r.toNat tx.s.toNat id = .ok (.affine x y) ∧
      sender = address x y := by
  unfold recoverSender at h
  split at h
  · cases hInput : signingInput fork tx with
    | error e => simp [hInput, bind, Except.bind] at h
    | ok input =>
      obtain ⟨hash, id⟩ := input
      simp only [hInput, bind, Except.bind] at h
      split at h
      · rename_i x y hRecover
        simp only [pure, Except.pure, Except.ok.injEq] at h
        exact ⟨hash, id, x, y, rfl, hRecover, h.symm⟩
      · cases h
  · cases h

/-- A transaction whose signing input reads without error has a chain id that reads without error.

A legacy transaction reads both from `v`, and a `v` of 27 or 28 reads as no chain. -/
theorem chainId_eq_ok_of_signingInput_eq_ok {fork : Fork} {tx : Transaction}
    {input : Hash32 × Fin 2} (hInput : signingInput fork tx = .ok input) :
    ∃ chain, tx.chainId fork = .ok chain := by
  cases tx with
  | legacy tx =>
    cases hv : legacyRecovery fork tx.v with
    | error e => simp [signingInput, hv, bind, Except.bind] at hInput
    | ok r => exact ⟨r.1, by simp [Transaction.chainId, hv, Functor.map, Except.map]⟩
  | _ => exact ⟨_, rfl⟩

/-- The recovery of a legacy `v` gives one result at every fork where it succeeds. -/
theorem legacyRecovery_eq_of_ok {fork fork' : Fork} {v : U256} {r r' : Option U256 × Fin 2}
    (h : legacyRecovery fork v = .ok r) (h' : legacyRecovery fork' v = .ok r') : r = r' := by
  unfold legacyRecovery at h h'
  split_ifs at h h' <;> simp_all

/-- The signing input of a transaction is one at every fork where it succeeds. -/
theorem signingInput_eq_of_ok {fork fork' : Fork} {tx : Transaction} {i i' : Hash32 × Fin 2}
    (h : signingInput fork tx = .ok i) (h' : signingInput fork' tx = .ok i') : i = i' := by
  cases tx with
  | legacy tx =>
    simp only [signingInput, bind, Except.bind] at h h'
    cases hr : legacyRecovery fork tx.v with
    | error e => simp [hr] at h
    | ok r =>
      cases hr' : legacyRecovery fork' tx.v with
      | error e => simp [hr'] at h'
      | ok r' =>
        obtain rfl := legacyRecovery_eq_of_ok hr hr'
        simp only [hr, hr'] at h h'
        rw [h] at h'
        exact Except.ok.inj h'
  | _ => simp only [signingInput] at h h'; rw [h] at h'; exact Except.ok.inj h'

/-- A signature names one sender at every fork where it names one. -/
theorem recoverSender_eq_of_ok {fork fork' : Fork} {tx : Transaction} {sender sender' : Address}
    (h : recoverSender fork tx = .ok sender) (h' : recoverSender fork' tx = .ok sender') :
    sender = sender' := by
  obtain ⟨hash, id, x, y, hi, hr, rfl⟩ := recoverSender_eq_ok h
  obtain ⟨hash', id', x', y', hi', hr', rfl⟩ := recoverSender_eq_ok h'
  cases signingInput_eq_of_ok hi hi'
  rw [hr] at hr'
  cases hr'
  rfl

/-- A sender is the address of a key that verifies the signature on the signing hash. -/
theorem recoverSender_verify {fork : Fork} {tx : Transaction} {sender : Address}
    (h : recoverSender fork tx = .ok sender) :
    ∃ hash id x y, signingInput fork tx = .ok (hash, id) ∧
      Ecdsa.verify (.affine x y) hash tx.r.toNat tx.s.toNat = true ∧
      sender = address x y := by
  obtain ⟨hash, id, x, y, hInput, hRecover, rfl⟩ := recoverSender_eq_ok h
  exact ⟨hash, id, x, y, hInput, Ecdsa.verify_recover hRecover, rfl⟩

/-- An honest signer is the sender. -/
theorem recoverSender_sign {fork : Fork} {tx : Transaction} {hash : Vector UInt8 32}
    -- The signer has the key `d` and the nonce `k`.
    (d k : Fn)
    -- The key is not zero.
    (hd : d ≠ 0)
    -- The points `R` and `Q` have the coordinates `(x, y)` and `(qx, qy)`.
    {x y qx qy : Fp}
    -- The point `R = k G` is the affine point `(x, y)`.
    (hR : Point.mul k .generator = .affine x y)
    -- The coordinate `x` is less than the group order `n`.
    (hx : x.val < Fn.modulus)
    -- The coordinate `x` is not zero.
    (hx0 : x.val ≠ 0)
    -- The `s` of the signature, `k⁻¹ (hash + x d)` modulo `n`, is not zero.
    (hs : k.inv * (Fin.ofNat _ (Ecdsa.hashToInt hash) + Fin.ofNat _ x.val * d) ≠ 0)
    -- The public key `Q = d G` is the affine point `(qx, qy)`.
    (hQ : Point.mul d .generator = .affine qx qy)
    -- The transaction signs `hash`, and its recovery id is the parity of `y`.
    (hInput : signingInput fork tx = .ok (hash, Ecdsa.parityId y))
    -- The transaction carries `r = x`.
    (hr : tx.r.toNat = x.val)
    -- The transaction carries the `s` of the signature.
    (hsTx : tx.s.toNat = (k.inv * (Fin.ofNat _ (Ecdsa.hashToInt hash) + Fin.ofNat _ x.val * d)).val)
    -- Its `s` passes the rule of the fork.
    (hValid : validS fork tx.s.toNat = true) :
    -- The sender is the address of `Q`.
    recoverSender fork tx = .ok (address qx qy) := by
  have hRecover := Ecdsa.recover_sign d k hash hd hR hx hx0 hs
  have hRange : 0 < tx.r.toNat ∧ tx.r.toNat < Fn.modulus ∧ validS fork tx.s.toNat = true :=
    ⟨by omega, by omega, hValid⟩
  simp only [recoverSender, hRange, hInput, bind, Except.bind]
  rw [hr, hsTx, hRecover, hQ]
  rfl

/-! ## The chain of a legacy transaction -/

/-- A legacy transaction that reports no chain signs the hash of its six fields.

The chain that it reports and the hash that it signs both come from its `v`. -/
theorem signingInput_legacy_no_chain {fork : Fork} {tx : LegacyTransaction} {hash : Hash32}
    {id : Fin 2} (h : signingInput fork (.legacy tx) = .ok (hash, id))
    (hc : Transaction.chainId fork (.legacy tx) = .ok none) :
    signingHashPre155 tx = .ok hash := by
  simp only [signingInput, bind, Except.bind] at h
  cases hv : legacyRecovery fork tx.v with
  | error e => simp only [hv] at h; cases h
  | ok r =>
    obtain ⟨chain, i⟩ := r
    obtain rfl : chain = none := by
      simp only [Transaction.chainId, hv, Functor.map, Except.map, Except.ok.injEq] at hc
      exact hc
    simp only [hv] at h
    cases hh : signingHashPre155 tx with
    | error e => simp only [hh, Except.mapError] at h; cases h
    | ok h' =>
      simp only [hh, Except.mapError, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      simp [h.1]

/-- A legacy transaction that reports the chain `c` signs the hash that covers `c`.

[EIP-155](https://eips.ethereum.org/EIPS/eip-155#specification) puts the chain into that hash. -/
theorem signingInput_legacy_chain {fork : Fork} {tx : LegacyTransaction} {hash : Hash32}
    {id : Fin 2} {c : U256} (h : signingInput fork (.legacy tx) = .ok (hash, id))
    (hc : Transaction.chainId fork (.legacy tx) = .ok (some c)) :
    signingHash155 tx c = .ok hash := by
  simp only [signingInput, bind, Except.bind] at h
  cases hv : legacyRecovery fork tx.v with
  | error e => simp only [hv] at h; cases h
  | ok r =>
    obtain ⟨chain, i⟩ := r
    obtain rfl : chain = some c := by
      simp only [Transaction.chainId, hv, Functor.map, Except.map, Except.ok.injEq] at hc
      exact hc
    simp only [hv] at h
    cases hh : signingHash155 tx c with
    | error e => simp only [hh, Except.mapError] at h; cases h
    | ok h' =>
      simp only [hh, Except.mapError, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      simp [h.1]

/-- A legacy transaction that passes the chain check of a network signs one of two hashes.

It is the hash of its six fields, or the hash that covers the chain of that network. -/
theorem signingInput_legacy_of_checkChainId {fork : Fork} {chainId : UInt64}
    {tx : LegacyTransaction} {hash : Hash32} {id : Fin 2}
    (hok : checkChainId fork chainId (.legacy tx) = .ok ())
    (h : signingInput fork (.legacy tx) = .ok (hash, id)) :
    signingHashPre155 tx = .ok hash ∨
      signingHash155 tx (.ofNat 256 chainId.toNat) = .ok hash := by
  unfold checkChainId at hok
  cases hc : Transaction.chainId fork (.legacy tx) with
  | error e => simp [hc, bind, Except.bind] at hok
  | ok signed =>
    cases signed with
    | none => exact .inl (signingInput_legacy_no_chain h hc)
    | some c =>
      have heq : c.toNat = chainId.toNat := by
        by_contra hne
        simp [hc, bind, Except.bind, hne] at hok
      have hc' : c = .ofNat 256 chainId.toNat := by
        apply BitVec.eq_of_toNat_eq
        rw [heq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := chainId.toNat_lt; omega)]
      exact .inr (hc' ▸ signingInput_legacy_chain h hc)

/-! ## The signing hashes

The signature of a transaction is not part of what it signs.
-/

/-- The signing hash of a legacy transaction that signs no chain ignores `v`, `r` and `s`. -/
theorem signingHashPre155_signature (tx : LegacyTransaction) (v r s : U256) :
    signingHashPre155 { tx with v := v, r := r, s := s } = signingHashPre155 tx := rfl

/-- The signing hash of a legacy transaction that signs a chain ignores `v`, `r` and `s`. -/
theorem signingHash155_signature (tx : LegacyTransaction) (chainId v r s : U256) :
    signingHash155 { tx with v := v, r := r, s := s } chainId = signingHash155 tx chainId := rfl

/-- The signing hash of a transaction of type 1 ignores the parity, `r` and `s`. -/
theorem signingHash2930_signature (tx : AccessListTransaction) (yParity r s : U256) :
    signingHash2930 { tx with yParity := yParity, r := r, s := s } = signingHash2930 tx := rfl

/-- The signing hash of a transaction of type 2 ignores the parity, `r` and `s`. -/
theorem signingHash1559_signature (tx : FeeMarketTransaction) (yParity r s : U256) :
    signingHash1559 { tx with yParity := yParity, r := r, s := s } = signingHash1559 tx := rfl

/-- The signing hash of a transaction of type 3 ignores the parity, `r` and `s`. -/
theorem signingHash4844_signature (tx : BlobTransaction) (yParity r s : U256) :
    signingHash4844 { tx with yParity := yParity, r := r, s := s } = signingHash4844 tx := rfl

/-- The signing hash of a transaction of type 4 ignores the parity, `r` and `s`. -/
theorem signingHash7702_signature (tx : SetCodeTransaction) (yParity r s : U256) :
    signingHash7702 { tx with yParity := yParity, r := r, s := s } = signingHash7702 tx := rfl

/-! ## The parity of a typed transaction

A typed transaction carries its recovery id as a parity, which must be 0 or 1.
-/

/-- A parity is accepted exactly when it is the recovery id itself.

So each recovery id of a typed transaction has one accepted parity. -/
theorem parityRecovery_eq_ok_iff {yParity : U256} {id : Fin 2} :
    parityRecovery yParity = .ok id ↔ yParity.toNat = id.val := by
  unfold parityRecovery
  constructor
  · intro h
    split at h
    · rename_i h0
      obtain rfl := Except.ok.inj h
      simpa using h0
    · split at h
      · rename_i h1
        obtain rfl := Except.ok.inj h
        simpa using h1
      · cases h
  · intro h
    obtain ⟨_ | _ | n, hn⟩ := id
    · simp [show yParity.toNat = 0 from h]
    · simp [show yParity.toNat = 1 from h]
    · omega

/-- Parity recovery rejects exactly the values of 2 or more. -/
theorem parityRecovery_eq_error_iff {yParity : U256} :
    parityRecovery yParity = .error .invalidSignature ↔ 2 ≤ yParity.toNat := by
  by_cases h0 : yParity.toNat = 0
  · rw [(parityRecovery_eq_ok_iff (id := 0)).mpr h0]
    simp [h0]
  by_cases h1 : yParity.toNat = 1
  · rw [(parityRecovery_eq_ok_iff (id := 1)).mpr h1]
    simp [h1]
  simp only [parityRecovery, h0, h1, ↓reduceIte, true_iff]
  omega

/-! ## The hash and the sender of a typed transaction -/

/-- A typed branch of the signing input gives a hash and an id exactly when the hash encodes to it.

Its parity must also be that id. -/
private theorem typedInput_eq_ok_iff {e : Except Serialization.Rlp.RlpError Hash32}
    {yParity : U256} {hash : Hash32} {id : Fin 2} :
    (do return (← e.mapError TransactionError.encoding, ← parityRecovery yParity) :
      Except TransactionError (Hash32 × Fin 2)) = .ok (hash, id) ↔
      e = .ok hash ∧ yParity.toNat = id.val := by
  rw [← parityRecovery_eq_ok_iff]
  cases e <;> cases parityRecovery yParity <;>
    simp [bind, Except.bind, Except.mapError, pure, Except.pure]

/-- At every fork, a transaction of type 1 signs the hash of its type and its unsigned fields.

Its parity is the recovery id. -/
theorem signingInput_accessList_eq_ok_iff {fork : Fork} {tx : AccessListTransaction}
    {hash : Hash32} {id : Fin 2} :
    signingInput fork (.accessList tx) = .ok (hash, id) ↔
      signingHash2930 tx = .ok hash ∧ tx.yParity.toNat = id.val :=
  typedInput_eq_ok_iff

/-- At every fork, a transaction of type 2 signs the hash of its type and its unsigned fields.

Its parity is the recovery id. -/
theorem signingInput_feeMarket_eq_ok_iff {fork : Fork} {tx : FeeMarketTransaction}
    {hash : Hash32} {id : Fin 2} :
    signingInput fork (.feeMarket tx) = .ok (hash, id) ↔
      signingHash1559 tx = .ok hash ∧ tx.yParity.toNat = id.val :=
  typedInput_eq_ok_iff

/-- At every fork, a transaction of type 3 signs the hash of its type and its unsigned fields.

Its parity is the recovery id. -/
theorem signingInput_blob_eq_ok_iff {fork : Fork} {tx : BlobTransaction}
    {hash : Hash32} {id : Fin 2} :
    signingInput fork (.blob tx) = .ok (hash, id) ↔
      signingHash4844 tx = .ok hash ∧ tx.yParity.toNat = id.val :=
  typedInput_eq_ok_iff

/-- At every fork, a transaction of type 4 signs the hash of its type and its unsigned fields.

Its parity is the recovery id. -/
theorem signingInput_setCode_eq_ok_iff {fork : Fork} {tx : SetCodeTransaction}
    {hash : Hash32} {id : Fin 2} :
    signingInput fork (.setCode tx) = .ok (hash, id) ↔
      signingHash7702 tx = .ok hash ∧ tx.yParity.toNat = id.val :=
  typedInput_eq_ok_iff

/-- A transaction names no sender when its signing input can only give a recovery id above 1. -/
private theorem recoverSender_ne_of_parity {fork : Fork} {tx : Transaction} {yParity : U256}
    (hInput : ∀ hash id, signingInput fork tx = .ok (hash, id) → yParity.toNat = id.val)
    (h : 1 < yParity.toNat) (sender : Address) : recoverSender fork tx ≠ .ok sender := by
  intro hs
  obtain ⟨hash, id, -, -, hi, -, -⟩ := recoverSender_eq_ok hs
  have := hInput hash id hi
  have := id.isLt
  omega

/-- A transaction of type 1 whose parity is above 1 names no sender.

This holds whatever its other fields, `r` and `s`. -/
theorem recoverSender_accessList_yParity_gt {fork : Fork} {tx : AccessListTransaction}
    (h : 1 < tx.yParity.toNat) (sender : Address) :
    recoverSender fork (.accessList tx) ≠ .ok sender :=
  recoverSender_ne_of_parity (fun _ _ hi => (signingInput_accessList_eq_ok_iff.mp hi).2) h sender

/-- A transaction of type 2 whose parity is above 1 names no sender.

This holds whatever its other fields, `r` and `s`. -/
theorem recoverSender_feeMarket_yParity_gt {fork : Fork} {tx : FeeMarketTransaction}
    (h : 1 < tx.yParity.toNat) (sender : Address) :
    recoverSender fork (.feeMarket tx) ≠ .ok sender :=
  recoverSender_ne_of_parity (fun _ _ hi => (signingInput_feeMarket_eq_ok_iff.mp hi).2) h sender

/-- A transaction of type 3 whose parity is above 1 names no sender.

This holds whatever its other fields, `r` and `s`. -/
theorem recoverSender_blob_yParity_gt {fork : Fork} {tx : BlobTransaction}
    (h : 1 < tx.yParity.toNat) (sender : Address) :
    recoverSender fork (.blob tx) ≠ .ok sender :=
  recoverSender_ne_of_parity (fun _ _ hi => (signingInput_blob_eq_ok_iff.mp hi).2) h sender

/-- A transaction of type 4 whose parity is above 1 names no sender.

This holds whatever its other fields, `r` and `s`. -/
theorem recoverSender_setCode_yParity_gt {fork : Fork} {tx : SetCodeTransaction}
    (h : 1 < tx.yParity.toNat) (sender : Address) :
    recoverSender fork (.setCode tx) ≠ .ok sender :=
  recoverSender_ne_of_parity (fun _ _ hi => (signingInput_setCode_eq_ok_iff.mp hi).2) h sender

/-! ## The bytes that each signing hash covers -/

/-- The hash of a list of items is the Keccak-256 hash of the bytes that decode to that list. -/
theorem hashItems_eq_ok_iff {items : List Item} {hash : Hash32} :
    hashItems items = .ok hash ↔
      ∃ bytes, decode bytes = .ok (.list items) ∧ hash = keccak256 bytes := by
  simp only [hashItems, decode_eq_ok_iff]
  cases encode (.list items) <;> simp [bind, Except.bind, pure, Except.pure]
  exact ⟨fun h => (Except.ok.inj h).symm, fun h => h ▸ rfl⟩

/-- A typed hash is the Keccak-256 hash of the type byte, then the bytes that decode to the list. -/
theorem hashTypedItems_eq_ok_iff {type : TxType} {items : List Item} {hash : Hash32} :
    hashTypedItems type items = .ok hash ↔
      ∃ payload, decode payload = .ok (.list items) ∧
        hash = keccak256 (ByteArray.mk #[type.toByte] ++ payload) := by
  simp only [hashTypedItems, typedBytes, decode_eq_ok_iff]
  cases encode (.list items) <;> simp [bind, Except.bind, pure, Except.pure]
  exact ⟨fun h => (Except.ok.inj h).symm, fun h => h ▸ rfl⟩

/-- Two different lists with one hash give two different byte strings with one Keccak-256 hash. -/
private theorem hashItems_collision {items items' : List Item} {hash : Hash32}
    (h : hashItems items = .ok hash) (h' : hashItems items' = .ok hash) (hne : items ≠ items') :
    ∃ bytes bytes', decode bytes = .ok (.list items) ∧ decode bytes' = .ok (.list items') ∧
      bytes ≠ bytes' ∧ keccak256 bytes = keccak256 bytes' := by
  obtain ⟨bytes, hb, rfl⟩ := hashItems_eq_ok_iff.mp h
  obtain ⟨bytes', hb', hh⟩ := hashItems_eq_ok_iff.mp h'
  refine ⟨bytes, bytes', hb, hb', ?_, hh⟩
  rintro rfl
  rw [hb] at hb'
  exact hne (by injection hb' with hb'; injection hb')

/-- A typed hash equal to the hash of a list names a Keccak-256 collision.

The inputs differ, since the byte of a type is below `0x80` and an encoded list starts at `0xc0`.

So a typed hash and a legacy hash differ, unless Keccak-256 collides. -/
theorem hashTypedItems_eq_hashItems_collision {type : TxType}
    {items items' : List Item} {hash : Hash32} (h : hashTypedItems type items = .ok hash)
    (h' : hashItems items' = .ok hash) :
    ∃ payload bytes, decode payload = .ok (.list items) ∧ decode bytes = .ok (.list items') ∧
      ByteArray.mk #[type.toByte] ++ payload ≠ bytes ∧
      keccak256 (ByteArray.mk #[type.toByte] ++ payload) = keccak256 bytes := by
  obtain ⟨payload, hp, rfl⟩ := hashTypedItems_eq_ok_iff.mp h
  obtain ⟨bytes, hb, hh⟩ := hashItems_eq_ok_iff.mp h'
  refine ⟨payload, bytes, hp, hb, ?_, hh⟩
  rintro rfl
  obtain ⟨first, rest, hl, hf⟩ := encode_list_head items' _ ((decode_eq_ok_iff _ _).mp hb)
  simp only [ByteArray.toList_data_append, List.cons_append, List.nil_append] at hl
  have : type.toByte = first := (List.cons.inj hl).1
  subst this
  exact absurd hf (UInt8.not_le.mpr (UInt8.lt_trans (TxType.toByte_lt_0x80 type) (by decide)))

/-- Equal hashes of two legacy transactions for different chains name a collision of Keccak-256.

So the hashes for two different chains differ, unless Keccak-256 collides. -/
theorem signingHash155_eq_collision {tx tx' : LegacyTransaction} {c c' : U256} (hc : c ≠ c')
    {hash : Hash32} (h : signingHash155 tx c = .ok hash) (h' : signingHash155 tx' c' = .ok hash) :
    ∃ bytes bytes', decode bytes = .ok (.list (tx.signedItems ++
        [.scalar c.toNat, .scalar 0, .scalar 0])) ∧
      decode bytes' = .ok (.list (tx'.signedItems ++ [.scalar c'.toNat, .scalar 0, .scalar 0])) ∧
      bytes ≠ bytes' ∧ keccak256 bytes = keccak256 bytes' := by
  refine hashItems_collision h h' fun he => hc (BitVec.eq_of_toNat_eq ?_)
  have := congrArg (fun l => l[6]?) he
  simp [LegacyTransaction.signedItems] at this
  exact scalar_injective _ _ this

/-- A legacy hash with no chain equal to one with a chain names a collision of Keccak-256.

So a hash with no chain differs from every hash with a chain, unless Keccak-256 collides. -/
theorem signingHashPre155_eq_signingHash155_collision {tx tx' : LegacyTransaction} {c : U256}
    {hash : Hash32} (h : signingHashPre155 tx = .ok hash) (h' : signingHash155 tx' c = .ok hash) :
    ∃ bytes bytes', decode bytes = .ok (.list tx.signedItems) ∧
      decode bytes' = .ok (.list (tx'.signedItems ++ [.scalar c.toNat, .scalar 0, .scalar 0])) ∧
      bytes ≠ bytes' ∧ keccak256 bytes = keccak256 bytes' :=
  hashItems_collision h h' fun he => by
    have := congrArg List.length he
    simp [LegacyTransaction.signedItems] at this

end EthLib.Execution.Transactions
