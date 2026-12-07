module

public import EthLib.Base.Proofs.Except
public import EthLib.Base.Proofs.List
public import EthLib.Execution.Transactions.FrameValidity
import EthLib.Base.Proofs.MapM

/-!
# Proofs: the static rules of a frame transaction

A frame transaction that passes the static rules has one to 64 frames and at most 16 nonce keys.

Its fees are below `2^256`, it has at most 6 blobs, and its execution gas fits the cap of EIP-7825.

Its gas limits sum below `2^64`.

The intrinsic gas and the floor never fall below the gas that every frame transaction pays.
-/

@[expose] public section

namespace EthLib.Execution.Transactions

open EthLib.Base
open EthLib.Execution.FrameTransactions
open EthLib.Execution.Evm.GasCosts

/-! ## The gas -/

/-- The gas that every frame transaction pays is at least the base price of EIP-8141. -/
theorem FRAME_TX_INTRINSIC_COST_le_frameBaseGas (tx : FrameTransaction) :
    FRAME_TX_INTRINSIC_COST ≤ frameBaseGas tx := by
  unfold frameBaseGas
  omega

/-- The intrinsic gas and the floor are each at least the gas that every frame transaction pays. -/
theorem frameBaseGas_le_frameIntrinsicGas {fork : Fork} {tx : FrameTransaction}
    {g : FrameIntrinsicGas} (h : frameIntrinsicGas fork tx = .ok g) :
    frameBaseGas tx ≤ g.execution ∧ frameBaseGas tx ≤ g.calldataFloor := by
  unfold frameIntrinsicGas at h
  cases hn : nonceCalldata tx with
  | error e => simp [hn, bind, Except.bind] at h
  | ok n =>
    simp only [hn, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h
    subst h
    exact ⟨Nat.le_add_right _ _, Nat.le_add_right _ _⟩

/-- Frames that pass after limits summing to `total` keep the running sum below `2^64`. -/
theorem validateFrames_total {tx : FrameTransaction} :
    ∀ {frames : List Frame} {index total : Nat} {seenAssert seenExpiry : Bool},
      validateFrames tx frames index total seenAssert seenExpiry = .ok () → frames ≠ [] →
        total + (frames.map fun f => f.limits.execution.toNat + f.limits.state.toNat).sum <
          2 ^ 64 := by
  intro frames
  induction frames with
  | nil => intro _ _ _ _ _ hne; exact absurd rfl hne
  | cons f rest ih =>
    intro index total seenAssert seenExpiry hv _
    unfold validateFrames at hv
    rw [bind_unit_ok_iff, ensure_ok_iff] at hv
    obtain ⟨hlt, hv⟩ := hv
    cases hf : validateFrame tx index f seenAssert seenExpiry with
    | error e => simp [hf, bind, Except.bind] at hv
    | ok p =>
      simp only [hf, bind, Except.bind] at hv
      by_cases hr : rest = []
      · subst hr
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
        omega
      · have := ih hv hr
        simp only [List.map_cons, List.sum_cons]
        omega

/-! ## The static rules -/

/-- From Hegotá, a frame transaction that passes the static rules has a form that the fork has. -/
theorem validateFrameTransaction_fork_le {fork : Fork} {tx : FrameTransaction}
    {v : FrameValidation} (h : validateFrameTransaction fork tx = .ok v)
    (hegota : .hegota ≤ fork) : tx.fork ≤ fork := by
  unfold validateFrameTransaction at h
  rw [bind_unit_ok_iff, ensure_ok_iff] at h
  rcases h.1 with late | same
  · unfold FrameTransaction.fork
    split
    · exact late
    · exact hegota
  · rw [same]
    exact hegota

/-- From Hegotá, a frame transaction that passes its checks has a form that the fork has. -/
theorem checkFrameTransaction_fork_le {fork : Fork} {chainId : UInt64} {tx : FrameTransaction}
    {v : FrameValidation} (h : checkFrameTransaction fork chainId tx = .ok v)
    (hegota : .hegota ≤ fork) : tx.fork ≤ fork := by
  unfold checkFrameTransaction at h
  split at h
  · exact validateFrameTransaction_fork_le (mapError_ok_iff.mp h) hegota
  · cases h

/-- Before the provisional fork, a frame transaction of a form that the fork has has no nonce key.
-/
theorem nonceKeys_eq_nil_of_fork_le {fork : Fork} {tx : FrameTransaction} (h : tx.fork ≤ fork)
    (early : fork < .provisional) : tx.nonceKeys = [] := by
  unfold FrameTransaction.fork at h
  unfold FrameTransaction.nonceKeys
  cases hk : tx.nonceKeys? with
  | none => rfl
  | some keys =>
    simp only [hk, Option.isSome_some, Bool.true_or, ↓reduceIte] at h
    exact absurd h (Nat.not_le_of_lt early)

/-- Before the provisional fork, a frame transaction that passes its checks has no nonce key. -/
theorem checkFrameTransaction_nonceKeys {fork : Fork} {chainId : UInt64} {tx : FrameTransaction}
    {v : FrameValidation} (h : checkFrameTransaction fork chainId tx = .ok v)
    (early : fork < .provisional) : tx.nonceKeys = [] := by
  unfold checkFrameTransaction at h
  split at h
  · have h := mapError_ok_iff.mp h
    unfold validateFrameTransaction at h
    rw [bind_unit_ok_iff, ensure_ok_iff] at h
    -- The first rule leaves only the form of Hegotá before the provisional fork.
    rcases h.1 with late | same
    · exact absurd late (Nat.not_le_of_lt early)
    · exact nonceKeys_eq_nil_of_fork_le (fork := .hegota) (by rw [same]; decide) (by decide)
  · cases h

/-- What a frame transaction that passes the static rules satisfies, and what they return. -/
theorem validateFrameTransaction_ok {fork : Fork} {tx : FrameTransaction} {v : FrameValidation}
    (h : validateFrameTransaction fork tx = .ok v) :
    -- One to 64 frames, at most 16 nonce keys, fees below `2^256`, at most 6 blobs.
    1 ≤ tx.frames.length ∧ tx.frames.length ≤ MAX_FRAMES ∧
      tx.nonceKeys.length ≤ MAX_NONCE_KEYS ∧
      tx.fees.maxFee < 2 ^ 256 ∧ tx.fees.maxPriorityFeePerGas < 2 ^ 256 ∧
      tx.blobVersionedHashes.length ≤ MAX_BLOBS_PER_TRANSACTION ∧
      -- The gas limits of the frames sum below `2^64`.
      executionLimits tx + stateLimits tx < 2 ^ 64 ∧
      -- The canonical hash and the intrinsic gas of the transaction.
      frameSignatureHash tx = .ok v.signatureHash ∧
      frameIntrinsicGas fork tx = .ok v.intrinsic ∧
      -- The execution dimension is within the cap of EIP-7825.
      max (v.intrinsic.execution + executionLimits tx) v.intrinsic.calldataFloor ≤
        TX_MAX_GAS_LIMIT ∧
      -- The two anchors.
      v.standardGasLimit = v.intrinsic.execution + executionLimits tx + stateLimits tx ∧
      v.maxGas = max v.standardGasLimit (v.intrinsic.calldataFloor + stateLimits tx) := by
  unfold validateFrameTransaction at h
  -- The form of the transaction at the fork.
  rw [bind_unit_ok_iff, ensure_ok_iff] at h
  obtain ⟨_, h⟩ := h
  rw [bind_unit_ok_iff, ensure_ok_iff] at h
  obtain ⟨_, h⟩ := h
  rw [bind_unit_ok_iff, ensure_ok_iff] at h
  obtain ⟨_, h⟩ := h
  rw [bind_unit_ok_iff] at h
  obtain ⟨hk, h⟩ := h
  unfold validateNonceKeys at hk
  rw [bind_unit_ok_iff, ensure_ok_iff] at hk
  rw [bind_unit_ok_iff, ensure_ok_iff] at h
  obtain ⟨hmf, h⟩ := h
  rw [bind_unit_ok_iff, ensure_ok_iff] at h
  obtain ⟨hpf, h⟩ := h
  rw [bind_unit_ok_iff, ensure_ok_iff] at h
  obtain ⟨hb, h⟩ := h
  rw [bind_unit_ok_iff] at h
  obtain ⟨_, h⟩ := h
  rw [bind_unit_ok_iff, ensure_ok_iff] at h
  obtain ⟨hf, h⟩ := h
  cases hvf : validateFrames tx tx.frames 0 0 false false with
  | error e => rw [hvf] at h; cases h
  | ok u =>
    simp only [hvf, bind, Except.bind] at h
    cases hsh : frameSignatureHash tx with
    | error e => simp [hsh, Except.mapError] at h
    | ok sh =>
      simp only [hsh, Except.mapError] at h
      cases hi : frameIntrinsicGas fork tx with
      | error e => simp [hi] at h
      | ok gi =>
        simp only [hi] at h
        split at h
        · cases h
        · rename_i hc
          have hcap := ensure_ok_iff.mp hc
          have hv := Except.ok.inj h
          subst hv
          have htot := validateFrames_total hvf (List.ne_nil_of_length_pos (by omega))
          refine ⟨hf.1, hf.2, hk.1, hmf, hpf, hb, ?_, rfl, rfl, hcap, rfl, rfl⟩
          rw [sum_map_add (fun f : Frame => f.limits.execution.toNat)
            (fun f => f.limits.state.toNat)] at htot
          unfold executionLimits stateLimits
          omega

/-- The settlement anchor is at most the inclusion anchor. -/
theorem standardGasLimit_le_maxGas {fork : Fork} {tx : FrameTransaction} {v : FrameValidation}
    (h : validateFrameTransaction fork tx = .ok v) : v.standardGasLimit ≤ v.maxGas := by
  have := validateFrameTransaction_ok h
  omega

end EthLib.Execution.Transactions
