module

public import EthLib.Base.Proofs.Except
public import EthLib.Base.Proofs.List
public import EthLib.Execution.Transactions.FrameValidity
import EthLib.Base.Proofs.MapM

/-!
# Proofs: the static rules of a frame transaction

A frame transaction that passes the static rules meets the fee limits and both gas caps.

It has one to 64 frames, no nonce key and the KZG version byte on each blob hash.

The full check adds the chain ID.

The intrinsic gas and the floor never fall below the gas that their side pays for any bytes.

Proof frames come first, at most one frame checks expiry, and an atomic batch holds no verify frame.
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

/-- The intrinsic gas and the floor are each at least the gas that their side pays for any bytes.
-/
theorem frameBaseGas_le_frameIntrinsicGas {fork : Fork} {tx : FrameTransaction}
    {g : FrameIntrinsicGas} (h : frameIntrinsicGas fork tx = .ok g) :
    frameBaseGas tx ≤ g.execution ∧ FRAME_TX_INTRINSIC_COST ≤ g.calldataFloor := by
  unfold frameIntrinsicGas at h
  cases hc : frameContentBytes tx.frames with
  | error e => simp [hc, bind, Except.bind] at h
  | ok c =>
    simp only [hc, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h
    subst h
    exact ⟨Nat.le_add_right _ _, Nat.le_add_right _ _⟩

/-- Frames that pass after limits summing to `total` keep the running sum below `2^64`. -/
theorem validateFrames_total {tx : FrameTransaction} :
    ∀ {frames : List Frame} {index total : Nat} {seenExpiry : Bool},
      validateFrames tx frames index total seenExpiry = .ok () → frames ≠ [] →
        total + (frames.map fun f => f.limits.execution.toNat + f.limits.state.toNat).sum <
          2 ^ 64 := by
  intro frames
  induction frames with
  | nil => intro _ _ _ _ hne; exact absurd rfl hne
  | cons f rest ih =>
    intro index total seenExpiry hv _
    unfold validateFrames at hv
    rw [bind_unit_ok_iff, ensure_ok_iff] at hv
    obtain ⟨hlt, hv⟩ := hv
    cases hf : validateFrame tx index f seenExpiry with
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

/-- A frame transaction that passes the static rules has no nonce key. -/
theorem validateFrameTransaction_nonceKeys_eq_nil {fork : Fork} {tx : FrameTransaction}
    {v : FrameValidation} (h : validateFrameTransaction fork tx = .ok v) : tx.nonceKeys = [] := by
  unfold validateFrameTransaction at h
  rw [bind_unit_ok_iff, ensure_ok_iff] at h
  exact h.1

/-- The check passes exactly when the chain ID matches and the static rules pass. -/
theorem checkFrameTransaction_eq_ok_iff {fork : Fork} {chainId : UInt64} {tx : FrameTransaction}
    {v : FrameValidation} :
    checkFrameTransaction fork chainId tx = .ok v ↔
      tx.chainId = chainId ∧ validateFrameTransaction fork tx = .ok v := by
  unfold checkFrameTransaction
  by_cases hchain : tx.chainId = chainId
  · simp only [hchain, ↓reduceIte, true_and]
    exact mapError_ok_iff
  · simp only [hchain, ↓reduceIte, false_and, iff_false]
    intro h
    cases h

/-- A frame transaction fails its check exactly when its chain ID differs or its static rules fail.

A wrong chain gives the wrong-chain error first, and a static failure wraps its frame error. -/
theorem checkFrameTransaction_eq_error_iff {fork : Fork} {chainId : UInt64}
    {tx : FrameTransaction} {e : TransactionError} :
    checkFrameTransaction fork chainId tx = .error e ↔
      (tx.chainId ≠ chainId ∧ e = .wrongChainId chainId.toNat tx.chainId.toNat) ∨
        (tx.chainId = chainId ∧
          ∃ err, validateFrameTransaction fork tx = .error err ∧ e = .frame err) := by
  unfold checkFrameTransaction
  by_cases hchain : tx.chainId = chainId
  · cases hv : validateFrameTransaction fork tx with
    | error err => simp [hchain, Except.mapError, eq_comm]
    | ok v => simp [hchain, Except.mapError]
  · simp [hchain, bind, Except.bind, throw, throwThe, MonadExceptOf.throw, eq_comm]

/-- A frame transaction that passes its checks passes its static rules, with the same validation. -/
theorem validateFrameTransaction_of_check {fork : Fork} {validation : FrameValidation}
    {chainId : UInt64} {tx : FrameTransaction}
    (h : checkFrameTransaction fork chainId tx = .ok validation) :
    validateFrameTransaction fork tx = .ok validation :=
  (checkFrameTransaction_eq_ok_iff.mp h).2

/-- The static checks succeed exactly when the fields and frames pass and both gas caps hold. -/
theorem validateFrameTransaction_eq_ok_iff {fork : Fork} {tx : FrameTransaction}
    {v : FrameValidation} :
    -- The static checks return this validation.
    validateFrameTransaction fork tx = .ok v ↔
      -- The list of nonce keys is empty.
      tx.nonceKeys = [] ∧
      -- The nonce leaves room for one increment.
      tx.nonce.toNat < State.MAX_NONCE.toNat ∧
      -- The fee budget fits in 128 bits.
      tx.fees.maxFee < 2 ^ 128 ∧
      -- The priority fee per gas also fits in 128 bits.
      tx.fees.maxPriorityFeePerGas < 2 ^ 128 ∧
      -- The number of blobs fits the transaction limit.
      tx.blobVersionedHashes.length ≤ MAX_BLOBS_PER_TRANSACTION ∧
      -- Each blob hash has the required version.
      checkBlobVersions tx.blobVersionedHashes 0 = .ok () ∧
      -- The frame count is between one and 64.
      (1 ≤ tx.frames.length ∧ tx.frames.length ≤ MAX_FRAMES) ∧
      -- The frames pass in order.
      validateFrames tx tx.frames 0 0 false = .ok () ∧
      -- Validation returns the signature hash.
      frameSignatureHash40 tx = .ok v.signatureHash40 ∧
      -- Validation returns the intrinsic gas and the floor.
      frameIntrinsicGas fork tx = .ok v.intrinsic ∧
      -- The execution limit fits the cap of EIP-7825.
      max (v.intrinsic.execution + executionLimits tx) v.intrinsic.calldataFloor ≤
        TX_MAX_GAS_LIMIT ∧
      -- The settlement budget counts all gas before applying the floor.
      v.standardGasLimit = v.intrinsic.execution + executionLimits tx + stateLimits tx ∧
      -- The inclusion budget adds state gas after applying the floor to execution alone.
      v.maxGas = max (v.intrinsic.execution + executionLimits tx) v.intrinsic.calldataFloor +
        stateLimits tx ∧
      -- The inclusion budget fits the cap of EIP-8037.
      v.maxGas ≤ TX_MAX_TOTAL_GAS_LIMIT := by
  unfold validateFrameTransaction
  simp only [bind_unit_ok_iff, ensure_ok_iff]
  constructor
  · rintro ⟨keys, nonce, fee, priority, count, blobs, length, frames, h⟩
    obtain ⟨_, hash, h⟩ := bind_ok_iff.mp h
    obtain ⟨_, gas, h⟩ := bind_ok_iff.mp h
    simp only [bind_unit_ok_iff, ensure_ok_iff] at h
    obtain ⟨execution, total, result⟩ := h
    cases result
    exact ⟨keys, nonce, fee, priority, count, blobs, length, frames, hash,
      mapError_ok_iff.mp gas, execution, rfl, rfl, total⟩
  · rintro ⟨keys, nonce, fee, priority, count, blobs, length, frames, hash, gas, execution,
      standard, maximum, total⟩
    refine ⟨keys, nonce, fee, priority, count, blobs, length, frames,
      bind_ok_iff.mpr ⟨_, hash,
        bind_ok_iff.mpr ⟨_, mapError_ok_iff.mpr gas, ?_⟩⟩⟩
    simp only [bind_unit_ok_iff, ensure_ok_iff]
    rw [maximum] at total
    refine ⟨execution, total, ?_⟩
    rw [← standard, ← maximum]
    rfl

/-- What a frame transaction that passes the static rules satisfies, and what they return. -/
theorem validateFrameTransaction_ok {fork : Fork} {tx : FrameTransaction} {v : FrameValidation}
    (h : validateFrameTransaction fork tx = .ok v) :
    -- One to 64 frames.
    1 ≤ tx.frames.length ∧ tx.frames.length ≤ MAX_FRAMES ∧
      -- No nonce key, and a nonce below `2^64 - 1`.
      tx.nonceKeys = [] ∧ tx.nonce.toNat < State.MAX_NONCE.toNat ∧
      -- Fees below `2^128`, and at most 6 blobs.
      tx.fees.maxFee < 2 ^ 128 ∧ tx.fees.maxPriorityFeePerGas < 2 ^ 128 ∧
      tx.blobVersionedHashes.length ≤ MAX_BLOBS_PER_TRANSACTION ∧
      -- The gas limits of the frames sum within the total gas cap.
      executionLimits tx + stateLimits tx ≤ TX_MAX_TOTAL_GAS_LIMIT ∧
      -- The 40-byte signature hash and the intrinsic gas of the transaction.
      frameSignatureHash40 tx = .ok v.signatureHash40 ∧
      frameIntrinsicGas fork tx = .ok v.intrinsic ∧
      -- The execution dimension is within the cap of EIP-7825.
      max (v.intrinsic.execution + executionLimits tx) v.intrinsic.calldataFloor ≤
        TX_MAX_GAS_LIMIT ∧
      -- The two anchors.
      v.standardGasLimit = v.intrinsic.execution + executionLimits tx + stateLimits tx ∧
      v.maxGas = max v.standardGasLimit (v.intrinsic.calldataFloor + stateLimits tx) := by
  obtain ⟨keys, nonce, fee, priority, count, -, length, -, hash, gas, execution, standard,
    maximum, total⟩ := validateFrameTransaction_eq_ok_iff.mp h
  -- The total gas cap also bounds the sum of the frame limits.
  refine ⟨length.1, length.2, keys, nonce, fee, priority, count, by omega,
    hash, gas, execution, standard, ?_⟩
  -- Adding the state limits to both choices gives the same maximum.
  omega

/-- The canonical signature hash of a valid frame transaction is the prefix of its 40-byte one. -/
theorem frameSignatureHash_of_validate {fork : Fork} {tx : FrameTransaction} {v : FrameValidation}
    (h : validateFrameTransaction fork tx = .ok v) :
    frameSignatureHash tx = .ok v.signatureHash := by
  rw [frameSignatureHash, (validateFrameTransaction_ok h).2.2.2.2.2.2.2.2.1]
  rfl

/-- The settlement anchor is at most the inclusion anchor. -/
theorem standardGasLimit_le_maxGas {fork : Fork} {tx : FrameTransaction} {v : FrameValidation}
    (h : validateFrameTransaction fork tx = .ok v) : v.standardGasLimit ≤ v.maxGas := by
  have := validateFrameTransaction_ok h
  omega

/-! ## The proof frames -/

/-- The shared check for static validation and signing accepts exactly the valid claims. -/
theorem validateProofClaim_ok_iff (index : Nat) (data : ByteArray) :
    validateProofClaim index data = .ok () ↔ validClaim data = true := by
  simp only [validateProofClaim, bind_unit_ok_iff, ensure_ok_iff, validClaim, Bool.and_eq_true,
    decide_eq_true_eq, and_assoc]

/-- A checked proof frame is the first frame or follows a proof frame, and meets its rules. -/
private theorem validateFrame_proofFrame {tx : FrameTransaction} {index : Nat} {frame : Frame}
    {seenExpiry flag : Bool}
    (checked : validateFrame tx index frame seenExpiry = .ok flag)
    (isProof : frame.mode = .proof) :
    (index = 0 ∨ (tx.frames[index - 1]?.map (·.mode)) = some .proof) ∧
      frame.value = 0 ∧
      frame.limits.state = 0 ∧
      frame.flags = FrameFlags.none ∧
      validClaim frame.data = true := by
  unfold validateFrame at checked
  dsimp only at checked
  obtain ⟨_, hValue, rest⟩ := bind_ok_iff.mp checked
  simp only [isProof, ↓reduceIte] at rest
  obtain ⟨_, hLead, rest⟩ := bind_ok_iff.mp rest
  obtain ⟨_, hFlags, rest⟩ := bind_ok_iff.mp rest
  obtain ⟨hClaim, rest⟩ := bind_unit_ok_iff.mp rest
  obtain ⟨_, hState, -⟩ := bind_ok_iff.mp rest
  -- A proof frame is not a sender frame, so it sends no value.
  have valueZero : frame.value = 0 := by
    rcases ensure_ok_iff.mp hValue with isSender | zero
    · rw [isProof] at isSender
      cases isSender
    · exact zero
  exact ⟨ensure_ok_iff.mp hLead, valueZero, ensure_ok_iff.mp hState, ensure_ok_iff.mp hFlags,
    (validateProofClaim_ok_iff index frame.data).mp hClaim⟩

/-- If the frames pass, each one passes its own check at the starting index plus its position. -/
private theorem validateFrames_each_ok (tx : FrameTransaction) :
    ∀ (frames : List Frame) (index total : Nat) (seenExpiry : Bool),
      validateFrames tx frames index total seenExpiry = .ok () →
      ∀ (k : Nat) (hk : k < frames.length),
        ∃ se flag, validateFrame tx (index + k) (frames[k]'hk) se = .ok flag
  | [], _, _, _, _, _, hk => by simp at hk
  | frame :: rest, index, total, seenExpiry, checked, k, hk => by
    unfold validateFrames at checked
    dsimp only at checked
    obtain ⟨_, -, afterTotal⟩ := bind_ok_iff.mp checked
    obtain ⟨se1, hFrame, hTail⟩ := bind_ok_iff.mp afterTotal
    cases k with
    | zero =>
      exact ⟨seenExpiry, se1, by simpa using hFrame⟩
    | succ k' =>
      have hk' : k' < rest.length := by simpa using hk
      obtain ⟨se, flag, hRec⟩ :=
        validateFrames_each_ok tx rest (index + 1) _ se1 hTail k' hk'
      have hIdx : index + 1 + k' = index + (k' + 1) := by omega
      rw [hIdx] at hRec
      exact ⟨se, flag, hRec⟩

/-- A frame transaction that passes the static rules passes the check of its frames. -/
private theorem validateFrameTransaction_frames_ok {fork : Fork} {tx : FrameTransaction}
    {v : FrameValidation} (h : validateFrameTransaction fork tx = .ok v) :
    validateFrames tx tx.frames 0 0 false = .ok () := by
  obtain ⟨-, -, -, -, -, -, -, frames, -⟩ := validateFrameTransaction_eq_ok_iff.mp h
  exact frames

/-- In a frame transaction that passes the static rules, the proof frames come first.

Each proof frame meets the rules of a proof frame. -/
theorem validateFrameTransaction_proofFrames {fork : Fork} {tx : FrameTransaction}
    {v : FrameValidation} (h : validateFrameTransaction fork tx = .ok v) :
    -- Every frame before a proof frame is a proof frame.
    (∀ (i j : Nat) (hi : i < tx.frames.length) (hj : j < i),
      tx.frames[i].mode = .proof →
        (tx.frames[j]'(Nat.lt_trans hj hi)).mode = .proof) ∧
    -- A proof frame sends no value, has no state gas and no flag, and starts with a claim.
    (∀ frame ∈ tx.frames, frame.mode = .proof →
      frame.value = 0 ∧
      frame.limits.state = 0 ∧
      frame.flags = FrameFlags.none ∧
      validClaim frame.data = true) := by
  have hFrames := validateFrameTransaction_frames_ok h
  have hEach : ∀ (k : Nat) (hk : k < tx.frames.length),
      ∃ se flag, validateFrame tx k (tx.frames[k]'hk) se = .ok flag := fun k hk => by
    simpa using validateFrames_each_ok tx tx.frames 0 0 false hFrames k hk
  constructor
  · intro i
    induction i with
    | zero =>
      intro j _ hj _
      omega
    | succ i' ih =>
      intro j hi hj isProof
      obtain ⟨_, _, hFrame⟩ := hEach (i' + 1) hi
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
    obtain ⟨_, _, hFrame⟩ := hEach k hk
    exact (validateFrame_proofFrame hFrame isProof).2

/-! ## The nonce -/

/-- In a frame transaction that passes the static rules, the nonce stays below `2^64 - 1`. -/
theorem validateFrameTransaction_nonce_lt {fork : Fork} {tx : FrameTransaction}
    {v : FrameValidation} (h : validateFrameTransaction fork tx = .ok v) :
    tx.nonce.toNat < State.MAX_NONCE.toNat :=
  (validateFrameTransaction_ok h).2.2.2.1

/-! ## The blob versioned hashes -/

/-- The blob version check passes exactly when each versioned hash has the KZG version byte. -/
theorem checkBlobVersions_eq_ok_iff (hashes : List Cryptography.Kzg.VersionedHash) (index : Nat) :
    checkBlobVersions hashes index = .ok () ↔
      ∀ hash ∈ hashes, hash.bytes[0] = Cryptography.Kzg.VERSIONED_HASH_VERSION_KZG := by
  induction hashes generalizing index with
  | nil => simp [checkBlobVersions]
  | cons hash rest ih =>
    unfold checkBlobVersions
    rw [bind_unit_ok_iff, ensure_ok_iff, ih]
    simp

/-- Passing the static rules makes each blob hash start with the KZG version byte. -/
theorem validateFrameTransaction_blobVersions {fork : Fork} {tx : FrameTransaction}
    {v : FrameValidation} (h : validateFrameTransaction fork tx = .ok v) :
    ∀ hash ∈ tx.blobVersionedHashes,
      hash.bytes[0] = Cryptography.Kzg.VERSIONED_HASH_VERSION_KZG := by
  obtain ⟨-, -, -, -, -, blobs, -⟩ := validateFrameTransaction_eq_ok_iff.mp h
  exact (checkBlobVersions_eq_ok_iff _ 0).mp blobs

/-! ## The expiry, batch and approval rules -/

/-- What a single checked frame satisfies beyond the rules of a proof frame. -/
private theorem validateFrame_rules {tx : FrameTransaction} {index : Nat} {frame : Frame}
    {seenExpiry seenExpiry1 : Bool}
    (checked : validateFrame tx index frame seenExpiry = .ok seenExpiry1) :
    (frame.flags.approveExecution = true →
        frame.target = none ∨ frame.target = some tx.sender) ∧
      (frame.flags.atomicBatch = true →
        ∃ hnext : index + 1 < tx.frames.length,
          frame.mode ≠ .verify ∧ tx.frames[index + 1].mode ≠ .verify) ∧
      (inAtomicBatch tx.frames index = true → frame.flags.hasApprovalScope = false) ∧
      ((frame.mode = .verify ∧ frame.target = some EXPIRY_VERIFIER) →
        seenExpiry = false ∧ frame.flags = FrameFlags.none ∧ frame.value = 0 ∧
        frame.limits.state = 0 ∧ frame.data.size = EXPIRY_DATA_LENGTH ∧
        seenExpiry1 = true) ∧
      (¬(frame.mode = .verify ∧ frame.target = some EXPIRY_VERIFIER) →
        seenExpiry1 = seenExpiry) := by
  unfold validateFrame at checked
  obtain ⟨_, -, rest⟩ := bind_ok_iff.mp checked
  -- Name the join points of the `if` blocks, so that no branch is copied.
  extract_lets jpBatch jpAfter at rest
  have afterProof : jpAfter () = .ok seenExpiry1 := by
    by_cases isProof : frame.mode = .proof
    · simp only [isProof, ↓reduceIte] at rest
      obtain ⟨_, -, rest⟩ := bind_ok_iff.mp rest
      obtain ⟨_, -, rest⟩ := bind_ok_iff.mp rest
      obtain ⟨_, -, rest⟩ := bind_ok_iff.mp rest
      obtain ⟨_, -, rest⟩ := bind_ok_iff.mp rest
      exact rest
    · simp only [isProof, ↓reduceIte] at rest
      exact rest
  dsimp only [jpAfter] at afterProof
  obtain ⟨_, hApprove, afterProof⟩ := bind_ok_iff.mp afterProof
  obtain ⟨hBatch, afterBatch⟩ : (frame.flags.atomicBatch = true →
      ∃ hnext : index + 1 < tx.frames.length,
        frame.mode ≠ .verify ∧ tx.frames[index + 1].mode ≠ .verify) ∧
      jpBatch () = .ok seenExpiry1 := by
    by_cases batched : frame.flags.atomicBatch = true
    · simp only [batched, ↓reduceIte] at afterProof
      obtain ⟨_, hnv, afterProof⟩ := bind_ok_iff.mp afterProof
      split at afterProof
      · obtain ⟨_, hThrow, -⟩ := bind_ok_iff.mp afterProof
        simp [throw, throwThe, MonadExceptOf.throw] at hThrow
      · rename_i next hnext
        obtain ⟨_, hnnv, afterProof⟩ := bind_ok_iff.mp afterProof
        obtain ⟨hlt, hget⟩ := List.getElem?_eq_some_iff.mp hnext
        exact
          ⟨fun _ => ⟨hlt, ensure_ok_iff.mp hnv, hget ▸ ensure_ok_iff.mp hnnv⟩, afterProof⟩
    · simp only [batched] at afterProof
      exact ⟨fun h => absurd h batched, afterProof⟩
  dsimp only [jpBatch] at afterBatch
  obtain ⟨_, hScope, afterScope⟩ := bind_ok_iff.mp afterBatch
  by_cases hexp : frame.mode = .verify ∧ frame.target = some EXPIRY_VERIFIER
  · rw [ite_eq_left_iff.mpr fun h => absurd hexp h] at afterScope
    obtain ⟨_, hse, afterScope⟩ := bind_ok_iff.mp afterScope
    obtain ⟨_, hfl, afterScope⟩ := bind_ok_iff.mp afterScope
    obtain ⟨_, hval, afterScope⟩ := bind_ok_iff.mp afterScope
    obtain ⟨_, hst, afterScope⟩ := bind_ok_iff.mp afterScope
    obtain ⟨_, hsz, afterScope⟩ := bind_ok_iff.mp afterScope
    simp only [pure, Except.pure, Except.ok.injEq] at afterScope
    have hseFalse : seenExpiry = false := by
      cases seenExpiry
      · rfl
      · exact absurd rfl (ensure_ok_iff.mp hse)
    exact ⟨ensure_ok_iff.mp hApprove, hBatch, ensure_ok_iff.mp hScope,
      fun _ => ⟨hseFalse, ensure_ok_iff.mp hfl, ensure_ok_iff.mp hval, ensure_ok_iff.mp hst,
        ensure_ok_iff.mp hsz, afterScope.symm⟩,
      fun hne => absurd hexp hne⟩
  · rw [ite_eq_right_iff.mpr fun h => absurd h hexp] at afterScope
    simp only [pure, Except.pure, Except.ok.injEq] at afterScope
    exact ⟨ensure_ok_iff.mp hApprove, hBatch, ensure_ok_iff.mp hScope, fun h => absurd h hexp,
      fun _ => afterScope.symm⟩

/-- A frame that passes its check returns the flag of an expiry verifier.

The flag says whether such a frame came before or is this frame. -/
theorem validateFrame_flags_of_ok {tx : FrameTransaction} {index : Nat} {frame : Frame}
    {seenExpiry flag : Bool}
    (checked : validateFrame tx index frame seenExpiry = .ok flag) :
    flag = (seenExpiry || (frame.mode == .verify && frame.target == some EXPIRY_VERIFIER)) := by
  obtain ⟨-, -, -, expires, otherwise⟩ := validateFrame_rules checked
  have verify : (frame.mode == .verify) = decide (frame.mode = .verify) := by
    cases frame.mode <;> rfl
  by_cases expiry : frame.mode = .verify ∧ frame.target = some EXPIRY_VERIFIER
  · obtain ⟨mode, target⟩ := expiry
    have result := (expires ⟨mode, target⟩).2.2.2.2.2
    rw [result, verify]
    simp [mode, target]
  · have test : (frame.mode == .verify && frame.target == some EXPIRY_VERIFIER) = false := by
      rw [verify]
      by_cases mode : frame.mode = .verify
      · have target : frame.target ≠ some EXPIRY_VERIFIER := fun h => expiry ⟨mode, h⟩
        simp [mode, target]
      · simp [mode]
    rw [otherwise expiry, test, Bool.or_false]

/-- A list of frames passes exactly when its gas limits fit and each frame passes its check.

Each frame is checked at its index, with the flag of the start and of the frames before it.

A nonempty list fits when its gas limits plus the starting total are below `2^64`. -/
theorem validateFrames_ok_iff_prefix {tx : FrameTransaction} :
    ∀ (frames : List Frame) (index total : Nat) (seenExpiry : Bool),
      validateFrames tx frames index total seenExpiry = .ok () ↔
        (frames ≠ [] → total + (frames.map fun g =>
          g.limits.execution.toNat + g.limits.state.toNat).sum < 2 ^ 64) ∧
        ∀ k f, frames[k]? = some f →
          ∃ r, validateFrame tx (index + k) f
            (seenExpiry || (frames.take k).any fun g =>
              g.mode == .verify && g.target == some EXPIRY_VERIFIER) = .ok r
  | [], index, total, seenExpiry => by
    unfold validateFrames
    simp
  | f :: rest, index, total, seenExpiry => by
    have ih := validateFrames_ok_iff_prefix (tx := tx) rest (index + 1)
      (total + f.limits.execution.toNat + f.limits.state.toNat)
      (seenExpiry || (f.mode == .verify && f.target == some EXPIRY_VERIFIER))
    unfold validateFrames
    rw [bind_unit_ok_iff, ensure_ok_iff]
    simp only [List.map_cons, List.sum_cons, ne_eq, reduceCtorEq, not_false_eq_true,
      forall_const]
    constructor
    · rintro ⟨fits, checked⟩
      obtain ⟨flags, first, later⟩ := bind_ok_iff.mp checked
      -- The check of the first frame returns the flags that the rest starts from.
      obtain rfl := validateFrame_flags_of_ok first
      obtain ⟨restFits, restChecked⟩ := ih.mp later
      refine ⟨?_, fun k g found => ?_⟩
      · by_cases empty : rest = []
        · subst empty
          simpa [Nat.add_assoc] using fits
        · have := restFits empty
          omega
      · cases k with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at found
          subst found
          exact ⟨_, by simpa using first⟩
        | succ k =>
          obtain ⟨r, checkedAt⟩ := restChecked k g (by simpa using found)
          exact ⟨r, by simpa [List.take_succ_cons, Bool.or_assoc, Nat.add_assoc,
            Nat.add_comm 1 k] using checkedAt⟩
    · rintro ⟨fits, each⟩
      obtain ⟨r, first⟩ := each 0 f rfl
      simp only [Nat.add_zero, List.take_zero, List.any_nil, Bool.or_false] at first
      -- The check of the first frame returns the flags that the rest starts from.
      obtain rfl := validateFrame_flags_of_ok first
      refine ⟨by omega, bind_ok_iff.mpr ⟨_, first, ih.mpr ⟨fun _ => by omega, ?_⟩⟩⟩
      intro k g found
      obtain ⟨r, checkedAt⟩ := each (k + 1) g (by simpa using found)
      exact ⟨r, by simpa [List.take_succ_cons, Bool.or_assoc, Nat.add_assoc, Nat.add_comm 1 k]
        using checkedAt⟩

/-- Propagate the expiry and batch rules across a list of checked frames. -/
private theorem validateFrames_rules (tx : FrameTransaction) :
    ∀ (frames : List Frame) (index total : Nat) (seenExpiry : Bool),
      validateFrames tx frames index total seenExpiry = .ok () →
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
            frames[i].mode ≠ .verify ∧ tx.frames[index + i + 1].mode ≠ .verify) ∧
        (inAtomicBatch tx.frames (index + i) = true →
          frames[i].flags.hasApprovalScope = false) ∧
        (frames[i].flags.approveExecution = true →
          frames[i].target = none ∨ frames[i].target = some tx.sender))
  | [], _, _, _, _ =>
    ⟨fun _ _ hk => absurd hk (Nat.not_lt_zero _),
      fun _ hi => absurd hi (Nat.not_lt_zero _),
      fun _ hi => absurd hi (Nat.not_lt_zero _)⟩
  | frame :: rest, index, total, seenExpiry, checked => by
    unfold validateFrames at checked
    dsimp only at checked
    obtain ⟨_, -, afterTotal⟩ := bind_ok_iff.mp checked
    obtain ⟨se1, hFrame, hTail⟩ := bind_ok_iff.mp afterTotal
    obtain ⟨hApprove, hBatch, hScope, hExpYes, hExpNo⟩ := validateFrame_rules hFrame
    obtain ⟨ihSeenE, ihExp, ihBatch⟩ := validateFrames_rules tx rest (index + 1) _ se1 hTail
    refine ⟨?_, ?_, ?_⟩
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
  (validateFrames_rules tx tx.frames 0 0 false (validateFrameTransaction_frames_ok h)).2.1

/-- In a frame transaction that passes the static rules, atomic batches and approvals are valid.

Each frame with the atomic-batch flag has a next frame, and neither is a verify frame.

No frame in an atomic batch sets an approval scope.

A frame that may approve execution has no target or targets the sender. -/
theorem validateFrameTransaction_batchesAndApprovals {fork : Fork} {tx : FrameTransaction}
    {v : FrameValidation} (h : validateFrameTransaction fork tx = .ok v) :
    ∀ (i : Nat) (hi : i < tx.frames.length),
      -- A batched frame has a next frame, and neither is a verify frame.
      (tx.frames[i].flags.atomicBatch = true →
        ∃ hnext : i + 1 < tx.frames.length,
          tx.frames[i].mode ≠ .verify ∧ tx.frames[i + 1].mode ≠ .verify) ∧
      -- A frame in an atomic batch sets no approval scope.
      (inAtomicBatch tx.frames i = true → tx.frames[i].flags.hasApprovalScope = false) ∧
      -- A frame that may approve execution has no target or targets the sender.
      (tx.frames[i].flags.approveExecution = true →
        tx.frames[i].target = none ∨ tx.frames[i].target = some tx.sender) := by
  intro i hi
  simpa using (validateFrames_rules tx tx.frames 0 0 false
    (validateFrameTransaction_frames_ok h)).2.2 i hi

end EthLib.Execution.Transactions
