module

public import EthLib.Base.Proofs.Except
public import EthLib.Base.Proofs.List
public import EthLib.Execution.Transactions.FrameValidity
import EthLib.Base.Proofs.MapM

/-!
# Proofs: the static rules of a frame transaction

A passing frame transaction has 1 to 64 frames, at most 16 increasing nonce keys, and KZG blobs.

The intrinsic gas and the floor never fall below the gas that their side pays for any bytes.

Proof frames come first, assertion frames come last, and at most one frame checks expiry.

No atomic batch holds a verify or assertion frame, and the chain check precedes the static rules.

Source: [EIP-8141, constraints][eip-8141] and [EIP-4844][eip-4844].

[eip-8141]: https://github.com/ethereum/EIPs/blob/2a8d5a46622e01fe04eb602965c33fdd1cc6d57f/EIPS/eip-8141.md#constraints
[eip-4844]: https://eips.ethereum.org/EIPS/eip-4844#parameters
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

/-- The floor gas that every frame transaction pays is at least the base price of EIP-8141. -/
theorem FRAME_TX_INTRINSIC_COST_le_floorBaseGas (tx : FrameTransaction) :
    FRAME_TX_INTRINSIC_COST ≤ floorBaseGas tx := by
  unfold floorBaseGas
  omega

/-- The intrinsic gas and the floor are each at least the gas that their side pays for any bytes.
-/
theorem frameBaseGas_le_frameIntrinsicGas {fork : Fork} {tx : FrameTransaction}
    {g : FrameIntrinsicGas} (h : frameIntrinsicGas fork tx = .ok g) :
    frameBaseGas tx ≤ g.execution ∧ floorBaseGas tx ≤ g.calldataFloor := by
  unfold frameIntrinsicGas at h
  cases hn : nonceCalldata fork tx with
  | error e => simp [hn, bind, Except.bind] at h
  | ok n =>
    cases hc : frameContentBytes tx.frames with
    | error e => simp [hn, hc, bind, Except.bind] at h
    | ok c =>
      simp only [hn, hc, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h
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

/-- Before the provisional fork, a frame transaction that passes the static rules has no nonce key.
-/
theorem validateFrameTransaction_nonceKeys_eq_nil {fork : Fork} {tx : FrameTransaction}
    {v : FrameValidation} (h : validateFrameTransaction fork tx = .ok v)
    (early : fork < .provisional) : tx.nonceKeys = [] := by
  unfold validateFrameTransaction at h
  rw [bind_unit_ok_iff, ensure_ok_iff] at h
  exact h.1.resolve_left (Nat.not_le_of_lt early)

/-- From Hegotá, a frame transaction that passes the static rules has a form that the fork has. -/
theorem validateFrameTransaction_fork_le {fork : Fork} {tx : FrameTransaction}
    {v : FrameValidation} (h : validateFrameTransaction fork tx = .ok v)
    (hegota : .hegota ≤ fork) : tx.fork ≤ fork := by
  unfold validateFrameTransaction at h
  rw [bind_unit_ok_iff, ensure_ok_iff, bind_unit_ok_iff, ensure_ok_iff] at h
  rcases h.2.1 with late | same
  · unfold FrameTransaction.fork
    split
    · exact late
    · exact hegota
  · rw [same]
    exact hegota

/-- The check of a frame transaction passes exactly when the chain and the static rules pass. -/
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

/-- The check of a frame transaction fails exactly when the chain or the static rules fail.

The chain check runs first, and a static failure wraps its frame error. -/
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
theorem validateFrameTransaction_of_check {fork : Fork} {chainId : UInt64} {tx : FrameTransaction}
    {validation : FrameValidation} (h : checkFrameTransaction fork chainId tx = .ok validation) :
    validateFrameTransaction fork tx = .ok validation :=
  (checkFrameTransaction_eq_ok_iff.mp h).2

/-- From Hegotá, a frame transaction that passes its checks has a form that the fork has. -/
theorem checkFrameTransaction_fork_le {fork : Fork} {chainId : UInt64} {tx : FrameTransaction}
    {v : FrameValidation} (h : checkFrameTransaction fork chainId tx = .ok v)
    (hegota : .hegota ≤ fork) : tx.fork ≤ fork :=
  validateFrameTransaction_fork_le (validateFrameTransaction_of_check h) hegota

/-- Before the provisional fork, a frame transaction that passes its checks has no nonce key. -/
theorem checkFrameTransaction_nonceKeys {fork : Fork} {chainId : UInt64} {tx : FrameTransaction}
    {v : FrameValidation} (h : checkFrameTransaction fork chainId tx = .ok v)
    (early : fork < .provisional) : tx.nonceKeys = [] :=
  validateFrameTransaction_nonceKeys_eq_nil (validateFrameTransaction_of_check h) early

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

/-- Keys whose first is below the second increase strictly when the keys after the first do. -/
private theorem pairwise_toNat_lt_cons {first second : U256} {rest : List U256}
    (ordered : first.toNat < second.toNat) :
    (first :: second :: rest).Pairwise (fun a b => a.toNat < b.toNat) ↔
      (second :: rest).Pairwise (fun a b => a.toNat < b.toNat) := by
  rw [List.pairwise_cons]
  refine ⟨And.right, fun tail => ⟨?_, tail⟩⟩
  intro key member
  cases member with
  | head => exact ordered
  | tail _ member => exact Nat.lt_trans ordered ((List.pairwise_cons.mp tail).1 key member)

/-- A list of nonce keys passes its order check exactly when the keys increase strictly. -/
private theorem checkKeysIncreasing_eq_ok_iff (keys : List U256) (index : Nat) :
    checkKeysIncreasing keys index = .ok () ↔ keys.Pairwise (fun a b => a.toNat < b.toNat) := by
  induction keys generalizing index with
  | nil => simp [checkKeysIncreasing]
  | cons a keys ih =>
    cases keys with
    | nil => simp [checkKeysIncreasing]
    | cons b rest =>
      unfold checkKeysIncreasing
      rw [bind_unit_ok_iff, ensure_ok_iff, ih]
      refine ⟨fun ⟨ordered, tail⟩ => (pairwise_toNat_lt_cons ordered).mpr tail,
        fun pairwise => ?_⟩
      exact ⟨(List.pairwise_cons.mp pairwise).1 b (by simp), (List.pairwise_cons.mp pairwise).2⟩

/-- A failed order check names the second key of the first pair out of order, from `index`. -/
private theorem checkKeysIncreasing_error_of_not_pairwise (keys : List U256) (index : Nat)
    (unordered : ¬keys.Pairwise (fun a b => a.toNat < b.toNat)) :
    ∃ (position : Nat) (inside : position + 1 < keys.length),
      checkKeysIncreasing keys index = .error (.nonceKeysNotIncreasing (index + position + 1)) ∧
        ¬keys[position].toNat < keys[position + 1].toNat ∧
        ∀ (earlier : Nat) (before : earlier < position),
          keys[earlier].toNat < keys[earlier + 1].toNat := by
  induction keys generalizing index with
  | nil => exact (unordered List.Pairwise.nil).elim
  | cons a keys ih =>
    cases keys with
    | nil => exact (unordered (List.pairwise_singleton _ _)).elim
    | cons b rest =>
      by_cases ordered : a.toNat < b.toNat
      · -- The first pair is in order, so the tail holds the first pair out of order.
        have tail : ¬(b :: rest).Pairwise (fun a b => a.toNat < b.toNat) :=
          fun pairwise => unordered ((pairwise_toNat_lt_cons ordered).mpr pairwise)
        obtain ⟨position, inside, failed, out, inOrder⟩ := ih (index + 1) tail
        refine ⟨position + 1, by simp only [List.length_cons] at inside ⊢; omega, ?_,
          by simpa using out, ?_⟩
        · simp only [checkKeysIncreasing, ensure, ordered, ↓reduceIte, bind, Except.bind, failed]
          congr 3
          omega
        · intro earlier before
          cases earlier with
          | zero => simpa using ordered
          | succ earlier => simpa using inOrder earlier (by omega)
      · -- The first pair is out of order, at position zero.
        refine ⟨0, by simp, ?_, by simpa using ordered,
          fun _ before => absurd before (Nat.not_lt_zero _)⟩
        simp [checkKeysIncreasing, ensure, ordered, bind, Except.bind]

/-- Nonce key validation passes exactly when at most 16 keys increase strictly. -/
theorem validateNonceKeys_eq_ok_iff (keys : List U256) :
    validateNonceKeys keys = .ok () ↔
      keys.length ≤ MAX_NONCE_KEYS ∧ keys.Pairwise (fun a b => a.toNat < b.toNat) := by
  simp only [validateNonceKeys, bind_unit_ok_iff, ensure_ok_iff, checkKeysIncreasing_eq_ok_iff]

/-- Nonce key validation reports more than 16 keys before it checks their order. -/
theorem validateNonceKeys_error_of_count {keys : List U256}
    (large : MAX_NONCE_KEYS < keys.length) :
    validateNonceKeys keys = .error (.nonceKeyCount keys.length) := by
  simp only [validateNonceKeys, ensure, Nat.not_le.mpr large, ↓reduceIte, bind, Except.bind]

/-- Of at most 16 keys out of order, validation names the first key not above the one before.

It is the second key of the first pair that does not increase, counted from zero. -/
theorem validateNonceKeys_error_of_not_pairwise {keys : List U256}
    (count : keys.length ≤ MAX_NONCE_KEYS)
    (unordered : ¬keys.Pairwise (fun a b => a.toNat < b.toNat)) :
    ∃ (position : Nat) (inside : position + 1 < keys.length),
      validateNonceKeys keys = .error (.nonceKeysNotIncreasing (position + 1)) ∧
        ¬keys[position].toNat < keys[position + 1].toNat ∧
        ∀ (earlier : Nat) (before : earlier < position),
          keys[earlier].toNat < keys[earlier + 1].toNat := by
  obtain ⟨position, inside, failed, out, inOrder⟩ :=
    checkKeysIncreasing_error_of_not_pairwise keys 0 unordered
  refine ⟨position, inside, ?_, out, inOrder⟩
  simp only [validateNonceKeys, ensure, count, ↓reduceIte, bind, Except.bind, failed,
    Nat.zero_add]

/-- In a frame transaction that passes the static rules, the nonce keys increase strictly.

With no nonce key, the nonce sequence stays below the single-use value. -/
theorem validateFrameTransaction_nonceKeys {fork : Fork} {tx : FrameTransaction}
    {v : FrameValidation} (h : validateFrameTransaction fork tx = .ok v) :
    ¬(tx.nonceKeys = [] ∧ tx.nonceSeq.toNat = MAX_NONCE_SEQ) ∧
      tx.nonceKeys.Pairwise (fun a b => a.toNat < b.toNat) := by
  unfold validateFrameTransaction at h
  obtain ⟨_, -, h⟩ := bind_ok_iff.mp h
  obtain ⟨_, -, h⟩ := bind_ok_iff.mp h
  obtain ⟨_, noOverflow, h⟩ := bind_ok_iff.mp h
  obtain ⟨_, keysOk, -⟩ := bind_ok_iff.mp h
  exact ⟨ensure_ok_iff.mp noOverflow, ((validateNonceKeys_eq_ok_iff _).mp keysOk).2⟩

/-! ## The blob versioned hashes -/

/-- The blob version check passes exactly when every versioned hash starts with the KZG byte. -/
theorem checkBlobVersions_eq_ok_iff (hashes : List Cryptography.Kzg.VersionedHash) (index : Nat) :
    checkBlobVersions hashes index = .ok () ↔
      ∀ hash ∈ hashes, hash.bytes[0] = Cryptography.Kzg.VERSIONED_HASH_VERSION_KZG := by
  induction hashes generalizing index with
  | nil => simp [checkBlobVersions]
  | cons hash rest ih =>
    unfold checkBlobVersions
    rw [bind_unit_ok_iff, ensure_ok_iff, ih]
    simp

/-- The blob version check fails exactly when some hash lacks the KZG version byte.

The error names the first such hash and its index, counted from the starting index. -/
theorem checkBlobVersions_eq_error_iff (hashes : List Cryptography.Kzg.VersionedHash)
    (index : Nat) (e : FrameError) :
    checkBlobVersions hashes index = .error e ↔
      ∃ (position : Nat) (inside : position < hashes.length),
        e = .invalidBlobVersionedHash (index + position) hashes[position] ∧
          hashes[position].bytes[0] ≠ Cryptography.Kzg.VERSIONED_HASH_VERSION_KZG ∧
          ∀ (earlier : Nat) (before : earlier < position),
            (hashes[earlier]'(Nat.lt_trans before inside)).bytes[0] =
              Cryptography.Kzg.VERSIONED_HASH_VERSION_KZG := by
  induction hashes generalizing index with
  | nil => simp [checkBlobVersions]
  | cons hash rest ih =>
    unfold checkBlobVersions
    by_cases hvalid : hash.bytes[0] = Cryptography.Kzg.VERSIONED_HASH_VERSION_KZG
    · simp only [ensure, hvalid, ↓reduceIte, bind, Except.bind, ih (index + 1)]
      constructor
      · rintro ⟨position, inside, herr, hbad, hearlier⟩
        refine ⟨position + 1, Nat.succ_lt_succ inside, ?_, hbad, ?_⟩
        · simpa [Nat.add_assoc, Nat.add_comm 1 position] using herr
        · intro earlier before
          cases earlier with
          | zero => exact hvalid
          | succ earlier => exact hearlier earlier (Nat.lt_of_succ_lt_succ before)
      · rintro ⟨position, inside, herr, hbad, hearlier⟩
        cases position with
        | zero => exact absurd hvalid hbad
        | succ position =>
          refine ⟨position, Nat.lt_of_succ_lt_succ inside, ?_, hbad, ?_⟩
          · simpa [Nat.add_assoc, Nat.add_comm 1 position] using herr
          · intro earlier before
            exact hearlier (earlier + 1) (Nat.succ_lt_succ before)
    · simp only [ensure, hvalid, ↓reduceIte, bind, Except.bind, Except.error.injEq]
      constructor
      · intro herr
        exact ⟨0, Nat.zero_lt_succ _, by simpa using herr.symm, hvalid,
          fun _ before => absurd before (Nat.not_lt_zero _)⟩
      · rintro ⟨position, inside, herr, hbad, hearlier⟩
        cases position with
        | zero => simpa using herr.symm
        | succ position => exact absurd (hearlier 0 (Nat.zero_lt_succ _)) hvalid

/-- In a frame transaction that passes the static rules, each blob hash starts with the KZG byte. -/
theorem validateFrameTransaction_blobVersions {fork : Fork} {tx : FrameTransaction}
    {v : FrameValidation} (h : validateFrameTransaction fork tx = .ok v) :
    ∀ hash ∈ tx.blobVersionedHashes,
      hash.bytes[0] = Cryptography.Kzg.VERSIONED_HASH_VERSION_KZG := by
  unfold validateFrameTransaction at h
  obtain ⟨_, -, h⟩ := bind_ok_iff.mp h
  obtain ⟨_, -, h⟩ := bind_ok_iff.mp h
  obtain ⟨_, -, h⟩ := bind_ok_iff.mp h
  obtain ⟨_, -, h⟩ := bind_ok_iff.mp h
  obtain ⟨_, -, h⟩ := bind_ok_iff.mp h
  obtain ⟨_, -, h⟩ := bind_ok_iff.mp h
  obtain ⟨_, -, h⟩ := bind_ok_iff.mp h
  obtain ⟨⟨⟩, hblobs, -⟩ := bind_ok_iff.mp h
  exact (checkBlobVersions_eq_ok_iff _ 0).mp hblobs

/-! ## The assertion, expiry, batch and approval rules -/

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
  obtain ⟨_, -, rest⟩ := bind_ok_iff.mp checked
  -- Name the join points of the `if` blocks, so that no branch is copied.
  extract_lets seenAssert' jpBatch jpAfter at rest
  have afterProof : jpAfter () = .ok (seenAssert1, seenExpiry1) := by
    by_cases isProof : frame.mode = .proof
    · simp only [isProof, ↓reduceIte] at rest
      obtain ⟨_, -, rest⟩ := bind_ok_iff.mp rest
      obtain ⟨_, -, rest⟩ := bind_ok_iff.mp rest
      obtain ⟨_, -, rest⟩ := bind_ok_iff.mp rest
      obtain ⟨_, -, rest⟩ := bind_ok_iff.mp rest
      obtain ⟨_, -, rest⟩ := bind_ok_iff.mp rest
      exact rest
    · simp only [isProof, ↓reduceIte] at rest
      exact rest
  dsimp only [jpAfter] at afterProof
  obtain ⟨_, hAssert, afterProof⟩ := bind_ok_iff.mp afterProof
  obtain ⟨_, hApprove, afterProof⟩ := bind_ok_iff.mp afterProof
  obtain ⟨hBatch, afterBatch⟩ : (frame.flags.atomicBatch = true →
      ∃ hnext : index + 1 < tx.frames.length,
        frame.mode ≠ .verify ∧ frame.mode ≠ .assert ∧
        tx.frames[index + 1].mode ≠ .verify ∧ tx.frames[index + 1].mode ≠ .assert) ∧
      jpBatch () = .ok (seenAssert1, seenExpiry1) := by
    by_cases batched : frame.flags.atomicBatch = true
    · simp only [batched, ↓reduceIte] at afterProof
      obtain ⟨_, hnv, afterProof⟩ := bind_ok_iff.mp afterProof
      obtain ⟨_, hna, afterProof⟩ := bind_ok_iff.mp afterProof
      split at afterProof
      · obtain ⟨_, hThrow, -⟩ := bind_ok_iff.mp afterProof
        simp [throw, throwThe, MonadExceptOf.throw] at hThrow
      · rename_i next hnext
        obtain ⟨_, hnnv, afterProof⟩ := bind_ok_iff.mp afterProof
        obtain ⟨_, hnna, afterProof⟩ := bind_ok_iff.mp afterProof
        obtain ⟨hlt, hget⟩ := List.getElem?_eq_some_iff.mp hnext
        exact ⟨fun _ => ⟨hlt, ensure_ok_iff.mp hnv, ensure_ok_iff.mp hna,
          hget ▸ ensure_ok_iff.mp hnnv, hget ▸ ensure_ok_iff.mp hnna⟩, afterProof⟩
    · simp only [batched] at afterProof
      exact ⟨fun h => absurd h batched, afterProof⟩
  dsimp only [jpBatch] at afterBatch
  obtain ⟨_, hScope, afterScope⟩ := bind_ok_iff.mp afterBatch
  dsimp only [seenAssert'] at afterScope
  by_cases hexp : frame.mode = .verify ∧ frame.target = some EXPIRY_VERIFIER
  · rw [ite_eq_left_iff.mpr fun h => absurd hexp h] at afterScope
    obtain ⟨_, hse, afterScope⟩ := bind_ok_iff.mp afterScope
    obtain ⟨_, hfl, afterScope⟩ := bind_ok_iff.mp afterScope
    obtain ⟨_, hval, afterScope⟩ := bind_ok_iff.mp afterScope
    obtain ⟨_, hst, afterScope⟩ := bind_ok_iff.mp afterScope
    obtain ⟨_, hsz, afterScope⟩ := bind_ok_iff.mp afterScope
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at afterScope
    obtain ⟨hsa, hse1⟩ := afterScope
    have hseFalse : seenExpiry = false := by
      cases seenExpiry
      · rfl
      · exact absurd rfl (ensure_ok_iff.mp hse)
    exact ⟨ensure_ok_iff.mp hAssert, hsa.symm, ensure_ok_iff.mp hApprove, hBatch,
      ensure_ok_iff.mp hScope,
      fun _ => ⟨hseFalse, ensure_ok_iff.mp hfl, ensure_ok_iff.mp hval, ensure_ok_iff.mp hst,
        ensure_ok_iff.mp hsz, hse1.symm⟩,
      fun hne => absurd hexp hne⟩
  · rw [ite_eq_right_iff.mpr fun h => absurd h hexp] at afterScope
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at afterScope
    obtain ⟨hsa, hse1⟩ := afterScope
    exact ⟨ensure_ok_iff.mp hAssert, hsa.symm, ensure_ok_iff.mp hApprove, hBatch,
      ensure_ok_iff.mp hScope, fun h => absurd h hexp, fun _ => hse1.symm⟩

/-- A frame that passes its check returns two flags, for an assertion frame and an expiry verifier.

Each flag says whether such a frame came before or is this frame. -/
theorem validateFrame_flags_of_ok {tx : FrameTransaction} {index : Nat} {frame : Frame}
    {seenAssert seenExpiry : Bool} {flags : Bool × Bool}
    (checked : validateFrame tx index frame seenAssert seenExpiry = .ok flags) :
    flags = (seenAssert || frame.mode == .assert,
      seenExpiry || (frame.mode == .verify && frame.target == some EXPIRY_VERIFIER)) := by
  obtain ⟨afterAssert, afterExpiry⟩ := flags
  obtain ⟨-, assertion, -, -, -, expires, otherwise⟩ := validateFrame_rules checked
  have verify : (frame.mode == .verify) = decide (frame.mode = .verify) := by
    cases frame.mode <;> rfl
  by_cases expiry : frame.mode = .verify ∧ frame.target = some EXPIRY_VERIFIER
  · obtain ⟨mode, target⟩ := expiry
    have result := (expires ⟨mode, target⟩).2.2.2.2.2
    rw [assertion, result, verify]
    simp [mode, target]
  · have test : (frame.mode == .verify && frame.target == some EXPIRY_VERIFIER) = false := by
      rw [verify]
      by_cases mode : frame.mode = .verify
      · have target : frame.target ≠ some EXPIRY_VERIFIER := fun h => expiry ⟨mode, h⟩
        simp [mode, target]
      · simp [mode]
    rw [assertion, otherwise expiry, test, Bool.or_false]

/-- A list of frames passes exactly when its gas limits fit and each frame passes its check.

Each frame is checked at its index, with the two flags of the start and of the frames before it.

A nonempty list fits when its gas limits plus the starting total are below `2^64`. -/
theorem validateFrames_ok_iff_prefix {tx : FrameTransaction} :
    ∀ (frames : List Frame) (index total : Nat) (seenAssert seenExpiry : Bool),
      validateFrames tx frames index total seenAssert seenExpiry = .ok () ↔
        (frames ≠ [] → total + (frames.map fun g =>
          g.limits.execution.toNat + g.limits.state.toNat).sum < 2 ^ 64) ∧
        ∀ k f, frames[k]? = some f →
          ∃ r, validateFrame tx (index + k) f
            (seenAssert || (frames.take k).any fun g => g.mode == .assert)
            (seenExpiry || (frames.take k).any fun g =>
              g.mode == .verify && g.target == some EXPIRY_VERIFIER) = .ok r
  | [], index, total, seenAssert, seenExpiry => by
    unfold validateFrames
    simp
  | f :: rest, index, total, seenAssert, seenExpiry => by
    have ih := validateFrames_ok_iff_prefix (tx := tx) rest (index + 1)
      (total + f.limits.execution.toNat + f.limits.state.toNat)
      (seenAssert || f.mode == .assert)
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

/-- In a frame transaction that passes the static rules, atomic batches and approvals are valid.

Each frame with the atomic-batch flag has a next frame, and neither is a verify or assertion frame.

No frame in an atomic batch sets an approval scope.

A frame that may approve execution has no target or targets the sender. -/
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
