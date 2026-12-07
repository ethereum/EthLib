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

/-- Each checked proof frame leads or follows a proof frame and satisfies its static rules.

No other checked frame sets the proof-commitment flag. -/
private theorem validateFrame_proofFrame {tx : FrameTransaction} {index : Nat} {frame : Frame}
    {seenAssert seenExpiry : Bool} {flags : Bool × Bool}
    (checked : validateFrame tx index frame seenAssert seenExpiry = .ok flags) :
    (frame.mode = .proof →
      (index = 0 ∨ (tx.frames[index - 1]?.map (·.mode)) = some .proof) ∧
      frame.value = 0 ∧
      frame.limits.state = 0 ∧
      frame.flags = { FrameFlags.none with proofCommit := frame.flags.proofCommit } ∧
      PROOF_CLAIM_LENGTH ≤ frame.data.size ∧
      claimWord frame.data 0 ≠ 0 ∧
      (frame.flags.proofCommit = true → claimWord frame.data 32 ≠ 0)) ∧
    (frame.mode ≠ .proof → frame.flags.proofCommit = false) := by
  unfold validateFrame at checked
  dsimp only at checked
  obtain ⟨_, h1, rest⟩ := bind_ok_iff.mp checked
  have valueRule := ensure_ok_iff.mp h1
  constructor
  · intro isProof
    simp only [isProof, ↓reduceIte] at rest
    obtain ⟨_, hLead, rest⟩ := bind_ok_iff.mp rest
    obtain ⟨_, hFlags, rest⟩ := bind_ok_iff.mp rest
    obtain ⟨_, hState, rest⟩ := bind_ok_iff.mp rest
    obtain ⟨_, hLen, rest⟩ := bind_ok_iff.mp rest
    obtain ⟨_, hKey, rest⟩ := bind_ok_iff.mp rest
    obtain ⟨_, hMsg, -⟩ := bind_ok_iff.mp rest
    have valueZero : frame.value = 0 := by
      rcases valueRule with isSender | zero
      · rw [isProof] at isSender
        cases isSender
      · exact zero
    exact ⟨ensure_ok_iff.mp hLead, valueZero, ensure_ok_iff.mp hState, ensure_ok_iff.mp hFlags,
      ensure_ok_iff.mp hLen, ensure_ok_iff.mp hKey, fun hc => ensure_ok_iff.mp hMsg hc⟩
  · intro notProof
    simp only [notProof, ↓reduceIte] at rest
    obtain ⟨_, hCommit, -⟩ := bind_ok_iff.mp rest
    exact ensure_ok_iff.mp hCommit

/-- Checking a list of frames checks each frame at its offset from the starting index. -/
private theorem validateFrames_each_ok (tx : FrameTransaction) :
    ∀ (frames : List Frame) (index total : Nat) (seenAssert seenExpiry : Bool),
      validateFrames tx frames index total seenAssert seenExpiry = .ok () →
      ∀ (k : Nat) (hk : k < frames.length),
        ∃ sa se flags, validateFrame tx (index + k) (frames[k]'hk) sa se = .ok flags
  | [], _, _, _, _, _, _, hk => by simp at hk
  | frame :: rest, index, total, seenAssert, seenExpiry, checked, k, hk => by
    unfold validateFrames at checked
    dsimp only at checked
    obtain ⟨_, -, afterTotal⟩ := bind_ok_iff.mp checked
    obtain ⟨⟨sa1, se1⟩, hFrame, hTail⟩ := bind_ok_iff.mp afterTotal
    cases k with
    | zero =>
      exact ⟨seenAssert, seenExpiry, (sa1, se1), by simpa using hFrame⟩
    | succ k' =>
      have hk' : k' < rest.length := by simpa using hk
      obtain ⟨sa, se, flags, hRec⟩ :=
        validateFrames_each_ok tx rest (index + 1) _ sa1 se1 hTail k' hk'
      have hIdx : index + 1 + k' = index + (k' + 1) := by omega
      rw [hIdx] at hRec
      exact ⟨sa, se, flags, hRec⟩

/-- Every frame transaction that passes the static rules passes the per-frame checks. -/
private theorem validateFrameTransaction_frames_ok {fork : Fork} {tx : FrameTransaction}
    {v : FrameValidation} (h : validateFrameTransaction fork tx = .ok v) :
    validateFrames tx tx.frames 0 0 false false = .ok () := by
  unfold validateFrameTransaction at h
  obtain ⟨_, -, h⟩ := bind_ok_iff.mp h
  obtain ⟨_, -, h⟩ := bind_ok_iff.mp h
  obtain ⟨_, -, h⟩ := bind_ok_iff.mp h
  obtain ⟨_, -, h⟩ := bind_ok_iff.mp h
  obtain ⟨_, -, h⟩ := bind_ok_iff.mp h
  obtain ⟨_, -, h⟩ := bind_ok_iff.mp h
  obtain ⟨_, -, h⟩ := bind_ok_iff.mp h
  obtain ⟨_, -, h⟩ := bind_ok_iff.mp h
  obtain ⟨_, -, h⟩ := bind_ok_iff.mp h
  obtain ⟨⟨⟩, hFrames, -⟩ := bind_ok_iff.mp h
  exact hFrames

/-- In a valid frame transaction, the proof frames form a prefix and pass their static rules.

No other frame sets the proof-commitment flag. -/
theorem validateFrameTransaction_proofFrames {fork : Fork} {tx : FrameTransaction}
    {v : FrameValidation} (h : validateFrameTransaction fork tx = .ok v) :
    (∀ (i j : Nat) (hi : i < tx.frames.length) (hj : j < i),
      tx.frames[i].mode = .proof →
        (tx.frames[j]'(Nat.lt_trans hj hi)).mode = .proof) ∧
    (∀ frame ∈ tx.frames,
      (frame.mode = .proof →
        frame.value = 0 ∧
        frame.limits.state = 0 ∧
        frame.flags = { FrameFlags.none with proofCommit := frame.flags.proofCommit } ∧
        PROOF_CLAIM_LENGTH ≤ frame.data.size ∧
        claimWord frame.data 0 ≠ 0 ∧
        (frame.flags.proofCommit = true → claimWord frame.data 32 ≠ 0)) ∧
      (frame.mode ≠ .proof → frame.flags.proofCommit = false)) := by
  have hFrames := validateFrameTransaction_frames_ok h
  have hEach : ∀ (k : Nat) (hk : k < tx.frames.length),
      ∃ sa se flags, validateFrame tx k (tx.frames[k]'hk) sa se = .ok flags := fun k hk => by
    simpa using validateFrames_each_ok tx tx.frames 0 0 false false hFrames k hk
  constructor
  · intro i
    induction i with
    | zero =>
      intro j _ hj _
      omega
    | succ i' ih =>
      intro j hi hj isProof
      obtain ⟨_, _, _, hFrame⟩ := hEach (i' + 1) hi
      have hLead := ((validateFrame_proofFrame hFrame).1 isProof).1
      have prevLt : i' < tx.frames.length := by omega
      have prevProof : (tx.frames[i']'prevLt).mode = .proof := by
        rcases hLead with hZero | hPrev
        · omega
        · simp only [Nat.add_sub_cancel, List.getElem?_eq_getElem prevLt, Option.map_some,
            Option.some.injEq] at hPrev
          exact hPrev
      by_cases hEq : j = i'
      · subst hEq
        exact prevProof
      · exact ih j prevLt (by omega) prevProof
  · intro frame mem
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp mem
    obtain ⟨_, _, _, hFrame⟩ := hEach k hk
    have hInv := validateFrame_proofFrame hFrame
    exact ⟨fun isProof => (hInv.1 isProof).2, hInv.2⟩

end EthLib.Execution.Transactions
