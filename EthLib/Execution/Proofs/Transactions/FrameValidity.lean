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

Proof frames lead, assertion frames trail, nonce keys increase, and batches and expiry hold.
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

/-! ## The proof frames -/

/-- A checked proof frame is the first frame or follows a proof frame, and meets its rules. -/
private theorem validateFrame_proofFrame {tx : FrameTransaction} {index : Nat} {frame : Frame}
    {seenAssert seenExpiry : Bool} {flags : Bool × Bool}
    (checked : validateFrame tx index frame seenAssert seenExpiry = .ok flags)
    (isProof : frame.mode = .proof) :
    (index = 0 ∨ (tx.frames[index - 1]?.map (·.mode)) = some .proof) ∧
      frame.value = 0 ∧
      frame.limits.state = 0 ∧
      frame.flags = FrameFlags.none ∧
      PROOF_CLAIM_LENGTH ≤ frame.data.size ∧
      claimWord frame.data 0 ≠ 0 := by
  unfold validateFrame at checked
  dsimp only at checked
  obtain ⟨_, hValue, rest⟩ := bind_ok_iff.mp checked
  simp only [isProof, ↓reduceIte] at rest
  obtain ⟨_, hLead, rest⟩ := bind_ok_iff.mp rest
  obtain ⟨_, hFlags, rest⟩ := bind_ok_iff.mp rest
  obtain ⟨_, hState, rest⟩ := bind_ok_iff.mp rest
  obtain ⟨_, hLen, rest⟩ := bind_ok_iff.mp rest
  obtain ⟨_, hKey, -⟩ := bind_ok_iff.mp rest
  -- A proof frame is not a sender frame, so it sends no value.
  have valueZero : frame.value = 0 := by
    rcases ensure_ok_iff.mp hValue with isSender | zero
    · rw [isProof] at isSender
      cases isSender
    · exact zero
  exact ⟨ensure_ok_iff.mp hLead, valueZero, ensure_ok_iff.mp hState, ensure_ok_iff.mp hFlags,
    ensure_ok_iff.mp hLen, ensure_ok_iff.mp hKey⟩

/-- If the frames pass, each one passes its own check at the starting index plus its position. -/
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

/-- A frame transaction that passes the static rules passes the check of its frames. -/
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

/-- In a frame transaction that passes the static rules, the proof frames come first.

Each proof frame meets the rules of a proof frame. -/
theorem validateFrameTransaction_proofFrames {fork : Fork} {tx : FrameTransaction}
    {v : FrameValidation} (h : validateFrameTransaction fork tx = .ok v) :
    -- Every frame before a proof frame is a proof frame.
    (∀ (i j : Nat) (hi : i < tx.frames.length) (hj : j < i),
      tx.frames[i].mode = .proof →
        (tx.frames[j]'(Nat.lt_trans hj hi)).mode = .proof) ∧
    -- A proof frame sends no value, has no state gas and no flag, and holds a claim with a key.
    (∀ frame ∈ tx.frames, frame.mode = .proof →
      frame.value = 0 ∧
      frame.limits.state = 0 ∧
      frame.flags = FrameFlags.none ∧
      PROOF_CLAIM_LENGTH ≤ frame.data.size ∧
      claimWord frame.data 0 ≠ 0) := by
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
      have hLead := (validateFrame_proofFrame hFrame isProof).1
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
  · intro frame mem isProof
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp mem
    obtain ⟨_, _, _, hFrame⟩ := hEach k hk
    exact (validateFrame_proofFrame hFrame isProof).2

/-! ## The nonce keys -/

/-- If a list of nonce keys passes its order check, each key is below every later key. -/
private theorem checkKeysIncreasing_lt :
    ∀ (keys : List U256) (index : Nat),
      checkKeysIncreasing keys index = .ok () →
      ∀ (i j : Nat) (hi : i < keys.length) (hj : j < keys.length),
        i < j → keys[i].toNat < keys[j].toNat
  | [], _, _, _, _, hi, _, _ => absurd hi (Nat.not_lt_zero _)
  | [_], _, _, i, j, hi, hj, hlt => by
    simp only [List.length_singleton] at hi hj
    omega
  | a :: b :: rest, index, checked, i, j, hi, hj, hlt => by
    unfold checkKeysIncreasing at checked
    rw [bind_unit_ok_iff, ensure_ok_iff] at checked
    obtain ⟨ab, tailOk⟩ := checked
    cases i with
    | zero =>
      cases j with
      | zero => omega
      | succ j1 =>
        cases j1 with
        | zero => exact ab
        | succ j2 =>
          have hj1 : j2 + 1 < (b :: rest).length := by
            simp only [List.length_cons] at hj ⊢
            omega
          have step := checkKeysIncreasing_lt (b :: rest) (index + 1) tailOk 0 (j2 + 1)
            (by simp) hj1 (by omega)
          simp only [List.getElem_cons_zero, List.getElem_cons_succ] at step ⊢
          exact Nat.lt_trans ab step
    | succ i1 =>
      cases j with
      | zero => omega
      | succ j1 =>
        have hi1 : i1 < (b :: rest).length := by
          simp only [List.length_cons] at hi ⊢
          omega
        have hj1 : j1 < (b :: rest).length := by
          simp only [List.length_cons] at hj ⊢
          omega
        exact checkKeysIncreasing_lt (b :: rest) (index + 1) tailOk i1 j1 hi1 hj1
          (Nat.lt_of_succ_lt_succ hlt)

/-- In a frame transaction that passes the static rules, the nonce keys increase strictly.

With no nonce key, the nonce sequence stays below the single-use value. -/
theorem validateFrameTransaction_nonceKeys {fork : Fork} {tx : FrameTransaction}
    {v : FrameValidation} (h : validateFrameTransaction fork tx = .ok v) :
    ¬(tx.nonceKeys = [] ∧ tx.nonceSeq.toNat = MAX_NONCE_SEQ) ∧
      ∀ (i j : Nat) (hi : i < tx.nonceKeys.length) (hj : j < tx.nonceKeys.length),
        i < j → tx.nonceKeys[i].toNat < tx.nonceKeys[j].toNat := by
  unfold validateFrameTransaction at h
  obtain ⟨_, -, h⟩ := bind_ok_iff.mp h
  obtain ⟨_, -, h⟩ := bind_ok_iff.mp h
  obtain ⟨_, noOverflow, h⟩ := bind_ok_iff.mp h
  obtain ⟨_, keysOk, -⟩ := bind_ok_iff.mp h
  unfold validateNonceKeys at keysOk
  rw [bind_unit_ok_iff, ensure_ok_iff] at keysOk
  exact ⟨ensure_ok_iff.mp noOverflow,
    fun i j hi hj hlt => checkKeysIncreasing_lt tx.nonceKeys 0 keysOk.2 i j hi hj hlt⟩

/-! ## The assertion, expiry and batch rules -/

/-- What a single checked frame satisfies beyond the rules of a proof frame. -/
private theorem validateFrame_rules {tx : FrameTransaction} {index : Nat} {frame : Frame}
    {seenAssert seenExpiry seenAssert1 seenExpiry1 : Bool}
    (checked : validateFrame tx index frame seenAssert seenExpiry =
      .ok (seenAssert1, seenExpiry1)) :
    (seenAssert = true → frame.mode = .assert) ∧
      (seenAssert1 = (seenAssert || frame.mode == .assert)) ∧
      (frame.flags.approveExecution = true →
        frame.target = none ∨ frame.target = some tx.sender) ∧
      (frame.flags.atomicBatch = true →
        ∃ hnext : index + 1 < tx.frames.length,
          frame.mode ≠ .verify ∧ frame.mode ≠ .assert ∧
          tx.frames[index + 1].mode ≠ .verify ∧ tx.frames[index + 1].mode ≠ .assert) ∧
      (inAtomicBatch tx.frames index = true → frame.flags.hasApprovalScope = false) ∧
      ((frame.mode = .verify ∧ frame.target = some EXPIRY_VERIFIER) →
        seenExpiry = false ∧ frame.flags = FrameFlags.none ∧ frame.value = 0 ∧
        frame.limits.state = 0 ∧ frame.data.size = EXPIRY_DATA_LENGTH ∧
        seenExpiry1 = true) ∧
      (¬(frame.mode = .verify ∧ frame.target = some EXPIRY_VERIFIER) →
        seenExpiry1 = seenExpiry) := by
  unfold validateFrame at checked
  rw [bind_unit_ok_iff, ensure_ok_iff] at checked
  obtain ⟨_, rest⟩ := checked
  dsimp only at rest
  -- Skip the proof-frame checks when the frame is a proof frame.
  have afterProof :
      (do
        ensure (seenAssert = true → frame.mode = FrameMode.assert)
          (FrameError.invalidFrame index FrameRule.afterAssert)
        ensure (frame.flags.approveExecution = true →
          frame.target = none ∨ frame.target = some tx.sender)
          (FrameError.invalidFrame index FrameRule.approveExecutionTarget)
        if frame.flags.atomicBatch = true then
          ensure (frame.mode ≠ FrameMode.verify)
            (FrameError.invalidFrame index FrameRule.batchedVerify)
          ensure (frame.mode ≠ FrameMode.assert)
            (FrameError.invalidFrame index FrameRule.batchedAssert)
          match tx.frames[index + 1]? with
          | none => throw (FrameError.invalidFrame index FrameRule.batchAtLastFrame)
          | some next =>
            ensure (next.mode ≠ FrameMode.verify)
              (FrameError.invalidFrame index FrameRule.batchBeforeVerify)
            ensure (next.mode ≠ FrameMode.assert)
              (FrameError.invalidFrame index FrameRule.batchBeforeAssert)
        ensure (inAtomicBatch tx.frames index = true → frame.flags.hasApprovalScope = false)
          (FrameError.invalidFrame index FrameRule.batchApprovalScope)
        let seenAssert2 := seenAssert || frame.mode == FrameMode.assert
        if frame.mode = FrameMode.verify ∧ frame.target = some EXPIRY_VERIFIER then
          ensure (¬seenExpiry = true)
            (FrameError.invalidFrame index FrameRule.secondExpiryVerifier)
          ensure (frame.flags = FrameFlags.none)
            (FrameError.invalidFrame index FrameRule.expiryFlags)
          ensure (frame.value = 0) (FrameError.invalidFrame index FrameRule.expiryValue)
          ensure (frame.limits.state = 0)
            (FrameError.invalidFrame index FrameRule.expiryStateGas)
          ensure (frame.data.size = EXPIRY_DATA_LENGTH)
            (FrameError.invalidFrame index (FrameRule.expiryDataLength frame.data.size))
          pure (seenAssert2, true)
        else
          pure (seenAssert2, seenExpiry)) = .ok (seenAssert1, seenExpiry1) := by
    by_cases isProof : frame.mode = FrameMode.proof
    · rw [ite_eq_left_iff.mpr fun h => absurd isProof h] at rest
      rw [bind_unit_ok_iff, ensure_ok_iff] at rest; obtain ⟨_, rest⟩ := rest
      rw [bind_unit_ok_iff, ensure_ok_iff] at rest; obtain ⟨_, rest⟩ := rest
      rw [bind_unit_ok_iff, ensure_ok_iff] at rest; obtain ⟨_, rest⟩ := rest
      rw [bind_unit_ok_iff, ensure_ok_iff] at rest; obtain ⟨_, rest⟩ := rest
      rw [bind_unit_ok_iff, ensure_ok_iff] at rest; obtain ⟨_, rest⟩ := rest
      exact rest
    · rw [ite_eq_right_iff.mpr fun h => absurd h isProof] at rest
      exact rest
  rw [bind_unit_ok_iff, ensure_ok_iff] at afterProof
  obtain ⟨hAssert, rest1⟩ := afterProof
  rw [bind_unit_ok_iff, ensure_ok_iff] at rest1
  obtain ⟨hApprove, rest1⟩ := rest1
  dsimp only at rest1
  -- Unpack the atomic-batch branch when the atomic-batch flag is set.
  have batchAndTail :
      (frame.flags.atomicBatch = true →
        ∃ hnext : index + 1 < tx.frames.length,
          frame.mode ≠ FrameMode.verify ∧ frame.mode ≠ FrameMode.assert ∧
          tx.frames[index + 1].mode ≠ FrameMode.verify ∧
          tx.frames[index + 1].mode ≠ FrameMode.assert) ∧
      (do
        ensure (inAtomicBatch tx.frames index = true → frame.flags.hasApprovalScope = false)
          (FrameError.invalidFrame index FrameRule.batchApprovalScope)
        let seenAssert2 := seenAssert || frame.mode == FrameMode.assert
        if frame.mode = FrameMode.verify ∧ frame.target = some EXPIRY_VERIFIER then
          ensure (¬seenExpiry = true)
            (FrameError.invalidFrame index FrameRule.secondExpiryVerifier)
          ensure (frame.flags = FrameFlags.none)
            (FrameError.invalidFrame index FrameRule.expiryFlags)
          ensure (frame.value = 0) (FrameError.invalidFrame index FrameRule.expiryValue)
          ensure (frame.limits.state = 0)
            (FrameError.invalidFrame index FrameRule.expiryStateGas)
          ensure (frame.data.size = EXPIRY_DATA_LENGTH)
            (FrameError.invalidFrame index (FrameRule.expiryDataLength frame.data.size))
          pure (seenAssert2, true)
        else
          pure (seenAssert2, seenExpiry)) = .ok (seenAssert1, seenExpiry1) := by
    by_cases batched : frame.flags.atomicBatch = true
    · simp only [batched, ↓reduceIte] at rest1
      rw [bind_unit_ok_iff, ensure_ok_iff] at rest1; obtain ⟨hnv, rest1⟩ := rest1
      rw [bind_unit_ok_iff, ensure_ok_iff] at rest1; obtain ⟨hna, rest1⟩ := rest1
      cases hnext : tx.frames[index + 1]? with
      | none =>
        simp [hnext, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at rest1
      | some next =>
        simp only [hnext] at rest1
        rw [bind_unit_ok_iff, ensure_ok_iff] at rest1; obtain ⟨hnnv, rest1⟩ := rest1
        rw [bind_unit_ok_iff, ensure_ok_iff] at rest1; obtain ⟨hnna, rest1⟩ := rest1
        obtain ⟨hlt, hget⟩ := List.getElem?_eq_some_iff.mp hnext
        exact ⟨fun _ => ⟨hlt, hnv, hna, hget ▸ hnnv, hget ▸ hnna⟩, rest1⟩
    · rw [ite_eq_right_iff.mpr fun h => absurd h batched] at rest1
      exact ⟨fun h => absurd h batched, rest1⟩
  obtain ⟨hBatch, rest2⟩ := batchAndTail
  rw [bind_unit_ok_iff, ensure_ok_iff] at rest2
  obtain ⟨hScope, rest2⟩ := rest2
  dsimp only at rest2
  by_cases hexp : frame.mode = FrameMode.verify ∧ frame.target = some EXPIRY_VERIFIER
  · rw [ite_eq_left_iff.mpr fun h => absurd hexp h] at rest2
    rw [bind_unit_ok_iff, ensure_ok_iff] at rest2; obtain ⟨hse, rest2⟩ := rest2
    rw [bind_unit_ok_iff, ensure_ok_iff] at rest2; obtain ⟨hfl, rest2⟩ := rest2
    rw [bind_unit_ok_iff, ensure_ok_iff] at rest2; obtain ⟨hval, rest2⟩ := rest2
    rw [bind_unit_ok_iff, ensure_ok_iff] at rest2; obtain ⟨hst, rest2⟩ := rest2
    rw [bind_unit_ok_iff, ensure_ok_iff] at rest2; obtain ⟨hsz, rest2⟩ := rest2
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at rest2
    obtain ⟨hsa, hse1⟩ := rest2
    have hseFalse : seenExpiry = false := by cases seenExpiry <;> simp_all
    exact ⟨hAssert, hsa.symm, hApprove, hBatch, hScope,
      fun _ => ⟨hseFalse, hfl, hval, hst, hsz, hse1.symm⟩,
      fun hne => absurd hexp hne⟩
  · rw [ite_eq_right_iff.mpr fun h => absurd h hexp] at rest2
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at rest2
    obtain ⟨hsa, hse1⟩ := rest2
    exact ⟨hAssert, hsa.symm, hApprove, hBatch, hScope,
      fun h => absurd h hexp, fun _ => hse1.symm⟩

/-- Propagate the assertion, expiry and batch rules across a list of checked frames. -/
private theorem validateFrames_rules (tx : FrameTransaction) :
    ∀ (frames : List Frame) (index total : Nat) (seenAssert seenExpiry : Bool),
      validateFrames tx frames index total seenAssert seenExpiry = .ok () →
      (seenAssert = true → ∀ (k : Nat) (hk : k < frames.length), frames[k].mode = .assert) ∧
      (∀ (i j : Nat) (hi : i < frames.length) (hj : j < frames.length),
        i < j → frames[i].mode = .assert → frames[j].mode = .assert) ∧
      (seenExpiry = true → ∀ (k : Nat) (hk : k < frames.length),
        ¬(frames[k].mode = .verify ∧ frames[k].target = some EXPIRY_VERIFIER)) ∧
      (∀ (i : Nat) (hi : i < frames.length),
        (frames[i].mode = .verify ∧ frames[i].target = some EXPIRY_VERIFIER) →
        frames[i].flags = .none ∧ frames[i].value = 0 ∧
        frames[i].limits.state = 0 ∧ frames[i].data.size = EXPIRY_DATA_LENGTH ∧
        ∀ (j : Nat) (hj : j < frames.length),
          (frames[j].mode = .verify ∧ frames[j].target = some EXPIRY_VERIFIER) → j = i) ∧
      (∀ (i : Nat) (hi : i < frames.length),
        (frames[i].flags.atomicBatch = true →
          ∃ hnext : index + i + 1 < tx.frames.length,
            frames[i].mode ≠ .verify ∧ frames[i].mode ≠ .assert ∧
            tx.frames[index + i + 1].mode ≠ .verify ∧
            tx.frames[index + i + 1].mode ≠ .assert) ∧
        (inAtomicBatch tx.frames (index + i) = true →
          frames[i].flags.hasApprovalScope = false) ∧
        (frames[i].flags.approveExecution = true →
          frames[i].target = none ∨ frames[i].target = some tx.sender))
  | [], _, _, _, _, _ =>
    ⟨fun _ _ hk => absurd hk (Nat.not_lt_zero _),
      fun _ _ hi => absurd hi (Nat.not_lt_zero _),
      fun _ _ hk => absurd hk (Nat.not_lt_zero _),
      fun _ hi => absurd hi (Nat.not_lt_zero _),
      fun _ hi => absurd hi (Nat.not_lt_zero _)⟩
  | frame :: rest, index, total, seenAssert, seenExpiry, checked => by
    unfold validateFrames at checked
    dsimp only at checked
    obtain ⟨_, -, afterTotal⟩ := bind_ok_iff.mp checked
    obtain ⟨⟨sa1, se1⟩, hFrame, hTail⟩ := bind_ok_iff.mp afterTotal
    obtain ⟨hAssert, hSa1, hApprove, hBatch, hScope, hExpYes, hExpNo⟩ :=
      validateFrame_rules hFrame
    obtain ⟨ihSeenA, ihAssert, ihSeenE, ihExp, ihBatch⟩ :=
      validateFrames_rules tx rest (index + 1) _ sa1 se1 hTail
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro hsa k hk
      cases k with
      | zero => exact hAssert hsa
      | succ k1 =>
        have hsa1 : sa1 = true := by rw [hSa1, hsa]; rfl
        exact ihSeenA hsa1 k1 (by simpa using hk)
    · intro i j hi hj hlt hia
      cases i with
      | zero =>
        cases j with
        | zero => omega
        | succ j1 =>
          simp only [List.getElem_cons_zero] at hia
          have hsa1 : sa1 = true := by simp [hSa1, hia]
          exact ihSeenA hsa1 j1 (by simpa using hj)
      | succ i1 =>
        cases j with
        | zero => omega
        | succ j1 =>
          exact ihAssert i1 j1 (by simpa using hi) (by simpa using hj)
            (Nat.lt_of_succ_lt_succ hlt) hia
    · intro hse k hk
      cases k with
      | zero =>
        intro hexp
        have hfalse := (hExpYes hexp).1
        rw [hse] at hfalse
        cases hfalse
      | succ k1 =>
        have hse1 : se1 = true := by
          by_cases hexp : frame.mode = .verify ∧ frame.target = some EXPIRY_VERIFIER
          · exact (hExpYes hexp).2.2.2.2.2
          · rw [hExpNo hexp, hse]
        exact ihSeenE hse1 k1 (by simpa using hk)
    · intro i hi hexp
      cases i with
      | zero =>
        obtain ⟨_, hfl, hval, hst, hsz, hse1⟩ := hExpYes hexp
        refine ⟨hfl, hval, hst, hsz, fun j hj hexpj => ?_⟩
        cases j with
        | zero => rfl
        | succ j1 => exact absurd hexpj (ihSeenE hse1 j1 (by simpa using hj))
      | succ i1 =>
        obtain ⟨hfl, hval, hst, hsz, huniq⟩ := ihExp i1 (by simpa using hi) hexp
        refine ⟨hfl, hval, hst, hsz, fun j hj hexpj => ?_⟩
        cases j with
        | zero =>
          have hse1 := (hExpYes hexpj).2.2.2.2.2
          exact absurd hexp (ihSeenE hse1 i1 (by simpa using hi))
        | succ j1 =>
          exact congrArg Nat.succ (huniq j1 (by simpa using hj) hexpj)
    · intro i hi
      cases i with
      | zero => simpa using And.intro hBatch (And.intro hScope hApprove)
      | succ i1 =>
        have step := ihBatch i1 (by simpa using hi)
        have hIdx : index + 1 + i1 = index + (i1 + 1) := by omega
        simpa [hIdx] using step

/-- In a frame transaction that passes the static rules, assertion frames come last. -/
theorem validateFrameTransaction_assertFrames {fork : Fork} {tx : FrameTransaction}
    {v : FrameValidation} (h : validateFrameTransaction fork tx = .ok v) :
    ∀ (i j : Nat) (hi : i < tx.frames.length) (hj : j < tx.frames.length),
      i < j → tx.frames[i].mode = .assert → tx.frames[j].mode = .assert :=
  (validateFrames_rules tx tx.frames 0 0 false false (validateFrameTransaction_frames_ok h)).2.1

/-- In a frame transaction that passes the static rules, at most one frame checks expiry.

Any expiry verifier frame has no flag, no value, no state gas and the fixed expiry data size. -/
theorem validateFrameTransaction_expiryFrames {fork : Fork} {tx : FrameTransaction}
    {v : FrameValidation} (h : validateFrameTransaction fork tx = .ok v) :
    ∀ (i : Nat) (hi : i < tx.frames.length),
      (tx.frames[i].mode = .verify ∧ tx.frames[i].target = some EXPIRY_VERIFIER) →
      tx.frames[i].flags = .none ∧ tx.frames[i].value = 0 ∧
      tx.frames[i].limits.state = 0 ∧ tx.frames[i].data.size = EXPIRY_DATA_LENGTH ∧
      ∀ (j : Nat) (hj : j < tx.frames.length),
        (tx.frames[j].mode = .verify ∧ tx.frames[j].target = some EXPIRY_VERIFIER) → j = i :=
  (validateFrames_rules tx tx.frames 0 0 false false
    (validateFrameTransaction_frames_ok h)).2.2.2.1

/-- In a frame transaction that passes the static rules, batches and execution approvals hold.

Each frame with the atomic-batch flag has a next frame, and neither is a verify or assertion frame.

No frame in an atomic batch sets an approval scope, and execution approval targets the sender. -/
theorem validateFrameTransaction_batchesAndApprovals {fork : Fork} {tx : FrameTransaction}
    {v : FrameValidation} (h : validateFrameTransaction fork tx = .ok v) :
    ∀ (i : Nat) (hi : i < tx.frames.length),
      (tx.frames[i].flags.atomicBatch = true →
        ∃ hnext : i + 1 < tx.frames.length,
          tx.frames[i].mode ≠ .verify ∧ tx.frames[i].mode ≠ .assert ∧
          tx.frames[i + 1].mode ≠ .verify ∧ tx.frames[i + 1].mode ≠ .assert) ∧
      (inAtomicBatch tx.frames i = true → tx.frames[i].flags.hasApprovalScope = false) ∧
      (tx.frames[i].flags.approveExecution = true →
        tx.frames[i].target = none ∨ tx.frames[i].target = some tx.sender) := by
  intro i hi
  simpa using (validateFrames_rules tx tx.frames 0 0 false false
    (validateFrameTransaction_frames_ok h)).2.2.2.2 i hi

end EthLib.Execution.Transactions
