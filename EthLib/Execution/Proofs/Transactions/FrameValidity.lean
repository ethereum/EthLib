module

public import EthLib.Base.Proofs.Except
public import EthLib.Execution.Transactions.FrameValidity

/-!
# Proofs: the static rules of a frame transaction

A frame transaction that passes the static rules has one to 64 frames and at most 16 nonce keys.

Its fees are below `2^256`, it has at most 6 blobs, and its execution gas fits the cap of EIP-7825.

Its gas limits sum below `2^64`, and each signature entry resolves to one signer.

The canonical signature hash commits to the length of the signature bytes over it, not to them.

The intrinsic gas and the floor never fall below the gas that every frame transaction pays.
-/

@[expose] public section

namespace EthLib.Execution.Transactions

open EthLib.Base
open EthLib.Execution.FrameTransactions
open EthLib.Execution.Evm.GasCosts

/-! ## The signature hash -/

/-- Entries over the canonical hash that differ only in bytes of one length agree once elided. -/
theorem elideSignature_eq {s s' : FrameSignature} (hm : s.message = none)
    (hs : { s with signature := s'.signature } = s')
    (hsize : s.signature.size = s'.signature.size) :
    elideSignature s = elideSignature s' := by
  rw [← hs]
  simp [elideSignature, hm, hsize]

/-- The canonical signature hash reads the entries only once elided. -/
theorem frameSignatureHash_congr {tx : FrameTransaction} {sigs : List FrameSignature}
    (h : sigs.map elideSignature = tx.signatures.map elideSignature) :
    frameSignatureHash { tx with signatures := sigs } = frameSignatureHash tx := by
  simp only [frameSignatureHash, h]
  rfl

/-! ## The signature checks -/

/-- An arbitrary entry that passes resolves to no signer. -/
theorem validateSignature_arbitrary {s : FrameSignature} {sender : Address} {h : Hash32}
    {signer : Option Address} (hs : s.scheme = .arbitrary)
    (hv : validateSignature s sender h = .ok signer) : signer = none := by
  unfold validateSignature at hv
  simp only [hs] at hv
  repeat' split at hv
  all_goals simp_all [bind, Except.bind, pure, Except.pure, throw, throwThe,
    MonadExceptOf.throw]

/-- The signer that an entry resolves to is the sender when it names none, else the one it names. -/
theorem resolved_aux {s : FrameSignature} {sender a : Address}
    (hc : (s.signer.size = 0 ∧ (⟨sender.toArray⟩ : ByteArray) = ⟨a.toArray⟩) ∨
      (s.signer.size ≠ 0 ∧ s.signer = ⟨a.toArray⟩)) :
    (s.signer.size = 0 → a = sender) ∧ (s.signer.size ≠ 0 → s.signer = ⟨a.toArray⟩) := by
  rcases hc with ⟨hz, he⟩ | ⟨hz, he⟩
  · refine ⟨fun _ => ?_, fun h => absurd hz h⟩
    have := congrArg ByteArray.data he
    simp only at this
    exact (Vector.toArray_inj.mp this).symm
  · exact ⟨fun h => absurd h hz, fun _ => he⟩

/-- A secp256k1 or P-256 entry that passes resolves to a signer.

It is the sender when the entry names none, and else the address that it names. -/
theorem validateSignature_checked {s : FrameSignature} {sender : Address} {h : Hash32}
    {signer : Option Address} (hs : s.scheme ≠ .arbitrary)
    (hv : validateSignature s sender h = .ok signer) :
    ∃ a, signer = some a ∧ (s.signer.size = 0 → a = sender) ∧
      (s.signer.size ≠ 0 → s.signer = ⟨a.toArray⟩) := by
  unfold validateSignature at hv
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at hv
  repeat' split at hv
  all_goals first
    | (simp at hv; done)
    | exact absurd ‹s.scheme = SignatureScheme.arbitrary› hs
    | (have hs' := Except.ok.inj hv
       subst hs'
       refine ⟨_, rfl, resolved_aux ?_⟩
       first
         | exact Or.inl ⟨by assumption, by assumption⟩
         | exact Or.inr ⟨by assumption, by assumption⟩)

/-- The entries that pass give one signer each. -/
theorem validateSignatures_length {sender : Address} {h : Hash32} :
    ∀ {sigs : List FrameSignature} {index : Nat} {signers : List (Option Address)},
      validateSignatures sender h sigs index = .ok signers → signers.length = sigs.length := by
  intro sigs
  induction sigs with
  | nil =>
    intro index signers hv
    simp only [validateSignatures, Except.ok.injEq] at hv
    subst hv
    rfl
  | cons s rest ih =>
    intro index signers hv
    simp only [validateSignatures, bind, Except.bind, pure, Except.pure] at hv
    split at hv
    · cases hv
    · split at hv
      · cases hv
      · rename_i hr
        have hs := Except.ok.inj hv
        subst hs
        simpa using ih hr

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
      -- One signer per entry, the canonical hash and the intrinsic gas of the transaction.
      v.resolvedSigners.length = tx.signatures.length ∧
      frameSignatureHash tx = .ok v.signatureHash ∧
      frameIntrinsicGas fork tx = .ok v.intrinsic ∧
      -- The execution dimension is within the cap of EIP-7825.
      max (v.intrinsic.execution + executionLimits tx) v.intrinsic.calldataFloor ≤
        TX_MAX_GAS_LIMIT ∧
      -- The two anchors.
      v.standardGasLimit = v.intrinsic.execution + executionLimits tx + stateLimits tx ∧
      v.maxGas = max v.standardGasLimit (v.intrinsic.calldataFloor + stateLimits tx) := by
  unfold validateFrameTransaction at h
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
  cases hsh : frameSignatureHash tx with
  | error e => rw [hsh] at h; cases h
  | ok sh =>
    simp only [hsh, Except.mapError, bind, Except.bind] at h
    cases hsg : validateSignatures tx.sender sh tx.signatures 0 with
    | error e => rw [hsg] at h; cases h
    | ok sg =>
      simp only [hsg] at h
      cases hvf : validateFrames tx tx.frames 0 0 false false with
      | error e => rw [hvf] at h; cases h
      | ok u =>
        simp only [hvf] at h
        cases hi : frameIntrinsicGas fork tx with
        | error e => rw [hi] at h; cases h
        | ok gi =>
          simp only [hi] at h
          split at h
          · cases h
          · rename_i hc
            have hcap := ensure_ok_iff.mp hc
            have hv := Except.ok.inj h
            subst hv
            have htot := validateFrames_total hvf (List.ne_nil_of_length_pos (by omega))
            have hlen := validateSignatures_length hsg
            refine ⟨hf.1, hf.2, hk.1, hmf, hpf, hb, ?_, hlen, rfl, rfl, hcap, rfl, rfl⟩
            have key : ∀ l : List Frame,
                (l.map fun f => f.limits.execution.toNat + f.limits.state.toNat).sum =
                  (l.map fun f => f.limits.execution.toNat).sum +
                    (l.map fun f => f.limits.state.toNat).sum := by
              intro l
              induction l with
              | nil => rfl
              | cons f l ihl =>
                simp only [List.map_cons, List.sum_cons]
                omega
            rw [key] at htot
            unfold executionLimits stateLimits
            omega

/-- The settlement anchor is at most the inclusion anchor. -/
theorem standardGasLimit_le_maxGas {fork : Fork} {tx : FrameTransaction} {v : FrameValidation}
    (h : validateFrameTransaction fork tx = .ok v) : v.standardGasLimit ≤ v.maxGas := by
  have := validateFrameTransaction_ok h
  omega

end EthLib.Execution.Transactions
