module

public import EthLib.Base.Except
public import EthLib.Base.Proofs.MapM
public import EthLib.Consensus.Gossip.Attestation
public import EthLib.Consensus.HonestAggregation
public import EthLib.Consensus.Proofs.Accessors
public import EthLib.Consensus.Proofs.Time
public import EthLib.Cryptography.Proofs.Bls.SignaturesCorrect
public import EthLib.Cryptography.Proofs.Xmss.Checks

/-!
# Proofs: the votes of an honest attester and their aggregates

It covers the attestation data of an attester and the aggregate of honest signatures.

It also covers the attesters and the faults of an aggregate.

It also covers the contribution of a sync subcommittee.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64 Cryptography.Bls Serialization.Ssz Cryptography.Xmss

variable {preset : Preset} {fork : Base.Fork} {config : Config}

/-! ## Attestation data -/

/-- The first slot of the epoch of a slot is that slot when the length of an epoch divides it. -/
theorem div_mul_eq_self_iff {slot length : UInt64} :
    slot / length * length = slot ↔ slot % length = 0 := by
  -- The product is at most the slot, so it does not wrap around.
  have product : (slot / length * length).toNat = slot.toNat / length.toNat * length.toNat := by
    rw [UInt64.toNat_mul, UInt64.toNat_div,
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_mul_le_self _ _) slot.toNat_lt)]
  rw [← UInt64.toNat_inj, product, ← UInt64.toNat_inj, UInt64.toNat_mod, UInt64.toNat_zero]
  constructor
  · intro whole
    have split := Nat.mod_add_div slot.toNat length.toNat
    rw [Nat.mul_comm, whole] at split
    omega
  · intro divides
    exact Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero divides)

/-- The root of the block at the start of the epoch.

At a slot that the length of an epoch divides, it is the root of the head block.

At any other slot, it is the root that the state records for the first slot of the epoch. -/
theorem getEpochBoundaryBlockRoot_eq_ok_iff {state : BeaconState preset fork}
    {headRoot root : Root} :
    getEpochBoundaryBlockRoot state headRoot = .ok root ↔
      (state.slot % preset.SLOTS_PER_EPOCH = 0 ∧ root = headRoot) ∨
        (state.slot % preset.SLOTS_PER_EPOCH ≠ 0 ∧
          getBlockRoot state (getCurrentEpoch state) = .ok root) := by
  unfold getEpochBoundaryBlockRoot
  dsimp only
  rw [getCurrentEpoch, computeStartSlotAtEpoch_computeEpochAtSlot]
  simp only [Except.mapError, bind, Except.bind, div_mul_eq_self_iff]
  by_cases first : state.slot % preset.SLOTS_PER_EPOCH = 0
  · simp [first, pure, Except.pure, eq_comm]
  · simp only [first, ↓reduceIte, false_and, false_or]
    cases getBlockRoot state (computeEpochAtSlot preset state.slot) <;> simp [first]

/-- The root of the block at the start of the epoch has a value.

The length of an epoch must be positive and at most the number of recorded roots.

The slot of the state plus the number of recorded roots must fit in 64 bits. -/
theorem getEpochBoundaryBlockRoot_ok {state : BeaconState preset fork} {headRoot : Root}
    (positive : 0 < preset.SLOTS_PER_EPOCH)
    (covered : preset.SLOTS_PER_EPOCH ≤ preset.SLOTS_PER_HISTORICAL_ROOT)
    (fits : state.slot.toNat + preset.SLOTS_PER_HISTORICAL_ROOT.toNat < 2 ^ 64) :
    ∃ root, getEpochBoundaryBlockRoot state headRoot = .ok root := by
  by_cases first : state.slot % preset.SLOTS_PER_EPOCH = 0
  · exact ⟨headRoot, getEpochBoundaryBlockRoot_eq_ok_iff.mpr (.inl ⟨first, rfl⟩)⟩
  -- The first slot of the epoch is before the slot of the state, by less than an epoch.
  have start := computeStartSlotAtEpoch_computeEpochAtSlot (preset := preset) state.slot
  obtain ⟨atMost, within⟩ := computeStartSlotAtEpoch_le_lt positive start
  have before : (state.slot / preset.SLOTS_PER_EPOCH * preset.SLOTS_PER_EPOCH).toNat <
      state.slot.toNat := by
    refine Nat.lt_of_le_of_ne atMost fun same => first ?_
    exact div_mul_eq_self_iff.mp (UInt64.toNat_inj.mp same)
  have covered := UInt64.le_iff_toNat_le.mp covered
  have nonzero : preset.SLOTS_PER_HISTORICAL_ROOT ≠ 0 := by
    intro zero
    have := UInt64.lt_iff_toNat_lt.mp positive
    simp [zero] at covered
    omega
  -- The first slot plus the number of recorded roots fits in 64 bits, and reaches the slot.
  have sum : (state.slot / preset.SLOTS_PER_EPOCH * preset.SLOTS_PER_EPOCH +
      preset.SLOTS_PER_HISTORICAL_ROOT).toNat =
        (state.slot / preset.SLOTS_PER_EPOCH * preset.SLOTS_PER_EPOCH).toNat +
          preset.SLOTS_PER_HISTORICAL_ROOT.toNat := by
    rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
  have lastOk := addChecked_ok_iff.mpr ⟨by omega, sum⟩
  have lower := UInt64.lt_iff_toNat_lt.mpr before
  have upper : state.slot ≤ state.slot / preset.SLOTS_PER_EPOCH * preset.SLOTS_PER_EPOCH +
      preset.SLOTS_PER_HISTORICAL_ROOT := UInt64.le_iff_toNat_le.mpr (by omega)
  obtain ⟨root, rooted⟩ : ∃ root, getBlockRoot state (getCurrentEpoch state) = .ok root := by
    unfold getBlockRoot getBlockRootAtSlot
    simp only [getCurrentEpoch, start, liftArith, Except.mapError, bind, Except.bind, lastOk,
      lower, upper, ↓reduceIte]
    simp [readCircular, nonzero]
  exact ⟨root, getEpochBoundaryBlockRoot_eq_ok_iff.mpr (.inr ⟨first, rooted⟩)⟩

/-- The index in attestation data before Electra is the index of the committee. -/
theorem attestationDataIndex_of_lt_pectra {slot headSlot : Slot}
    {committeeIndex : CommitteeIndex} {payloadStatus : PayloadStatus} (before : fork < .pectra) :
    attestationDataIndex fork slot headSlot committeeIndex payloadStatus = .ok committeeIndex := by
  have notElectra : ¬ .pectra ≤ fork := Nat.not_le_of_lt before
  have notGloas : ¬ .glamsterdam ≤ fork := fun gloas => notElectra (Nat.le_trans (by decide) gloas)
  simp [attestationDataIndex, notGloas, notElectra]

/-- The index in attestation data from Electra and before Gloas is zero. -/
theorem attestationDataIndex_of_pectra_of_lt_glamsterdam {slot headSlot : Slot}
    {committeeIndex : CommitteeIndex} {payloadStatus : PayloadStatus} (electra : .pectra ≤ fork)
    (before : fork < .glamsterdam) :
    attestationDataIndex fork slot headSlot committeeIndex payloadStatus = .ok 0 := by
  have notGloas : ¬ .glamsterdam ≤ fork := Nat.not_le_of_lt before
  simp [attestationDataIndex, notGloas, electra]

/-- From Gloas, the index in attestation data whose head block is of its slot is zero. -/
theorem attestationDataIndex_of_glamsterdam_of_eq {slot headSlot : Slot}
    {committeeIndex : CommitteeIndex} {payloadStatus : PayloadStatus} (gloas : .glamsterdam ≤ fork)
    (same : headSlot = slot) :
    attestationDataIndex fork slot headSlot committeeIndex payloadStatus = .ok 0 := by
  simp [attestationDataIndex, gloas, same]

/-- From Gloas, the index for a head block of an earlier slot is the status of its payload. -/
theorem attestationDataIndex_of_glamsterdam_of_ne {slot headSlot : Slot}
    -- The committee index `committeeIndex` and payload status `payloadStatus`, from Gloas.
    {committeeIndex : CommitteeIndex} {payloadStatus : PayloadStatus} (gloas : .glamsterdam ≤ fork)
    -- The head block is of another slot than the data.
    (earlier : headSlot ≠ slot) :
    -- The index of the data follows the status of the payload of the head block.
    attestationDataIndex fork slot headSlot committeeIndex payloadStatus =
      match payloadStatus with
      -- It is 0 for an empty payload.
      | .empty => .ok 0
      -- It is 1 for a full payload.
      | .full => .ok 1
      -- A pending status fails.
      | .pending => .error (.pendingPayloadStatus slot headSlot) := by
  cases payloadStatus <;> simp [attestationDataIndex, gloas, earlier]

/-- From Electra, the index in attestation data passes the check of the index of a vote. -/
theorem isValidDataIndex_of_attestationDataIndex {slot headSlot : Slot}
    {committeeIndex index : CommitteeIndex} {payloadStatus : PayloadStatus}
    (electra : .pectra ≤ fork)
    (indexed : attestationDataIndex fork slot headSlot committeeIndex payloadStatus = .ok index) :
    isValidDataIndex fork index = true := by
  unfold attestationDataIndex at indexed
  unfold isValidDataIndex
  by_cases gloas : Fork.glamsterdam ≤ fork
  · simp only [gloas, ↓reduceIte] at indexed ⊢
    split at indexed
    · cases indexed
      decide
    · split at indexed <;> cases indexed <;> decide
  · simp only [gloas, electra, ↓reduceIte, Except.ok.injEq] at indexed ⊢
    simp [← indexed]

/-- From Electra, the index in attestation data whose head block is of its slot is zero. -/
theorem eq_zero_of_attestationDataIndex_of_eq {slot headSlot : Slot}
    {committeeIndex index : CommitteeIndex} {payloadStatus : PayloadStatus}
    (electra : .pectra ≤ fork)
    (indexed : attestationDataIndex fork slot headSlot committeeIndex payloadStatus = .ok index)
    (same : headSlot = slot) : index = 0 := by
  subst same
  unfold attestationDataIndex at indexed
  by_cases gloas : Fork.glamsterdam ≤ fork <;>
    simp [gloas, electra] at indexed <;> exact indexed.symm

/-- The attestation data of an attester, from what it is built of. -/
theorem getAttestationData_eq_ok_iff {state : BeaconState preset fork} {headRoot : Root}
    -- The head slot `headSlot`, committee index `committeeIndex`, payload status `payloadStatus`.
    {headSlot : Slot} {committeeIndex : CommitteeIndex} {payloadStatus : PayloadStatus}
    -- The data `data`.
    {data : AttestationData} :
    -- The attester builds the data exactly when these facts hold.
    getAttestationData state headRoot headSlot committeeIndex payloadStatus = .ok data ↔
      -- The index of the data is the one that its rule gives.
      attestationDataIndex fork state.slot headSlot committeeIndex payloadStatus =
          .ok data.index ∧
        -- The root of the target is the root of the block at the epoch boundary.
        getEpochBoundaryBlockRoot state headRoot = .ok data.target.root ∧
        -- The slot of the data is the slot of the state.
        data.slot = state.slot ∧
        -- The data votes for the head block.
        data.beaconBlockRoot = headRoot ∧
        -- The source is the current justified checkpoint.
        data.source = state.currentJustifiedCheckpoint ∧
        -- The target epoch is the current epoch.
        data.target.epoch = getCurrentEpoch state := by
  unfold getAttestationData
  simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq]
  constructor
  · rintro ⟨index, indexed, root, rooted, rfl⟩
    exact ⟨indexed, rooted, rfl, rfl, rfl, rfl⟩
  · rintro ⟨indexed, rooted, slot, block, source, epoch⟩
    refine ⟨_, indexed, _, rooted, ?_⟩
    rcases data with ⟨_, _, _, _, ⟨_, _⟩⟩
    simp_all

/-- The target epoch of attestation data is the epoch of its slot, as processing checks. -/
theorem target_epoch_eq_of_getAttestationData {state : BeaconState preset fork}
    {headRoot : Root} {headSlot : Slot} {committeeIndex : CommitteeIndex}
    {payloadStatus : PayloadStatus} {data : AttestationData}
    (made : getAttestationData state headRoot headSlot committeeIndex payloadStatus = .ok data) :
    data.target.epoch = computeEpochAtSlot preset data.slot := by
  obtain ⟨-, -, slot, -, -, epoch⟩ := getAttestationData_eq_ok_iff.mp made
  rw [epoch, slot, getCurrentEpoch]

/-- The attestation data of an attester has a value, unless its index fails.

The index fails only from Gloas, for a head block of an earlier slot with a pending status.

The length of an epoch must be positive and at most the number of recorded roots.

The slot of the state plus the number of recorded roots must fit in 64 bits. -/
theorem exists_getAttestationData_eq_ok_iff {state : BeaconState preset fork} {headRoot : Root}
    {headSlot : Slot} {committeeIndex : CommitteeIndex} {payloadStatus : PayloadStatus}
    (positive : 0 < preset.SLOTS_PER_EPOCH)
    (covered : preset.SLOTS_PER_EPOCH ≤ preset.SLOTS_PER_HISTORICAL_ROOT)
    (fits : state.slot.toNat + preset.SLOTS_PER_HISTORICAL_ROOT.toNat < 2 ^ 64) :
    (∃ data, getAttestationData state headRoot headSlot committeeIndex payloadStatus = .ok data) ↔
      ¬ (.glamsterdam ≤ fork ∧ headSlot ≠ state.slot ∧ payloadStatus = .pending) := by
  obtain ⟨root, rooted⟩ := getEpochBoundaryBlockRoot_ok (headRoot := headRoot) positive covered fits
  simp only [getAttestationData, bind_ok_iff, rooted, pure, Except.pure, Except.ok.injEq]
  unfold attestationDataIndex
  split
  · rename_i gloas
    split
    · rename_i same
      simp [same]
    · rename_i earlier
      cases payloadStatus <;> simp [gloas, earlier]
  · rename_i notGloas
    split <;> simp [notGloas]

/-! ## Signatures -/

/-- The aggregate of signatures is some signature exactly when it is not the point at infinity. -/
theorem blsAggregateSignatures_eq_ok_some_iff {signatures : Array BLSSignature}
    {signature : BLSSignature} :
    blsAggregateSignatures signatures = .ok (some signature) ↔
      Signatures.aggregate signatures = .ok signature ∧
        signature ≠ Signatures.G2_POINT_AT_INFINITY := by
  unfold blsAggregateSignatures
  cases Signatures.aggregate signatures with
  | error error => simp [bind, Except.bind]
  | ok joint =>
    by_cases infinity : joint = Signatures.G2_POINT_AT_INFINITY
    · subst infinity
      simp only [bind, Except.bind, pure, Except.pure, ite_true, Except.ok.injEq,
        reduceCtorEq, false_iff, not_and, not_not]
      exact Eq.symm
    · simp only [bind, Except.bind, pure, Except.pure, infinity, ite_false, Except.ok.injEq,
        Option.some.injEq]
      exact ⟨fun same => ⟨same, same ▸ infinity⟩, And.left⟩

/-- The aggregate of signatures is none exactly when it is the point at infinity. -/
theorem blsAggregateSignatures_eq_ok_none_iff {signatures : Array BLSSignature} :
    blsAggregateSignatures signatures = .ok none ↔
      Signatures.aggregate signatures = .ok Signatures.G2_POINT_AT_INFINITY := by
  unfold blsAggregateSignatures
  cases Signatures.aggregate signatures with
  | error error => simp [bind, Except.bind]
  | ok joint =>
    by_cases infinity : joint = Signatures.G2_POINT_AT_INFINITY <;>
      simp [bind, Except.bind, pure, Except.pure, infinity]

/-- The aggregate of signatures fails exactly when the BLS aggregate fails, with its error. -/
theorem blsAggregateSignatures_eq_error_iff {signatures : Array BLSSignature} {error : BlsError} :
    blsAggregateSignatures signatures = .error error ↔
      Signatures.aggregate signatures = .error error := by
  unfold blsAggregateSignatures
  cases Signatures.aggregate signatures with
  | error other => simp [bind, Except.bind]
  | ok joint => simp [bind, Except.bind, pure, Except.pure]

/-- Keys that signed a message, one for each attestation, give the signatures of those.

This holds before PQ, while attestations carry a BLS signature. -/
theorem mapM_sign_eq_of_forall₂ {attestations : List (Attestation preset fork)}
    {keys : List Signatures.SecretKey} {message : ByteArray} (before : fork < .pq)
    (signed : List.Forall₂ (fun attestation key =>
      Signatures.sign key message = .ok (attestation.signature before)) attestations keys) :
    keys.mapM (fun key => Signatures.sign key message) =
      .ok (attestations.map (·.signature before)) :=
  List.mapM_eq_ok_iff_forall₂.mpr (List.forall₂_map_right_iff.mpr signed.flip)

/-- Honest signatures of attestations on one message aggregate to a signature that verifies. -/
theorem fastAggregateVerify_getAggregateSignature
    -- The attestations `attestations` and secret keys `keys`.
    {attestations : List (Attestation preset fork)} {keys : List Signatures.SecretKey}
    -- The message `message`.
    {message : ByteArray} (before : fork < .pq)
    -- Each attestation carries the signature of the message by its secret key, in order.
    (signed : List.Forall₂ (fun attestation key =>
      Signatures.sign key message = .ok (attestation.signature before)) attestations keys)
    -- There is a secret key.
    (nonempty : keys ≠ [])
    -- The signatures of the secret keys do not aggregate to the point at infinity.
    (apart : Signatures.Apart keys message) :
    -- The signatures of the attestations aggregate to some signature.
    ∃ signature, getAggregateSignature before attestations = .ok (some signature) ∧
      -- It verifies on the message under the public keys of the secret keys.
      Signatures.fastAggregateVerify (keys.map Signatures.skToPk).toArray message
        signature = true := by
  have keysSigned : List.Forall₂ (fun key signature =>
      Signatures.sign key message = .ok signature) keys
        (attestations.map (·.signature before)) :=
    List.forall₂_map_right_iff.mpr signed.flip
  -- Keys whose signatures are apart do not sum to zero.
  obtain ⟨signatures, signs, signature, aggregated, verifies⟩ :=
    Signatures.fastAggregateVerify_aggregate keys nonempty
      (Signatures.sum_ne_zero_of_apart nonempty apart) message
  -- Signing is a function, so the signatures of the keys are those of the attestations.
  rw [mapM_sign_eq_of_forall₂ before signed, Except.ok.injEq] at signs
  subst signs
  refine ⟨signature, ?_, verifies⟩
  rw [getAggregateSignature, blsAggregateSignatures_eq_ok_some_iff]
  exact ⟨aggregated, fun infinity => apart _ keysSigned (infinity ▸ aggregated)⟩

/-! ## Attesters -/

/-- The attesters of a committee have a value when the bits have the size of the committee. -/
theorem committeeAttesters_ok {bits : Array Bool} {committee : Array ValidatorIndex}
    (sized : bits.size = committee.size) :
    ∃ attesters, committeeAttesters bits 0 committee = .ok attesters := by
  unfold committeeAttesters
  rw [ite_eq_right_iff.mpr (fun h => absurd h (by omega))]
  exact ⟨_, rfl⟩

/-- Bits that test the member at each seat give the members that pass the test, in order. -/
theorem committeeAttesters_ofFn (committee : Array ValidatorIndex)
    (attests : ValidatorIndex → Bool) :
    committeeAttesters (Array.ofFn fun seat : Fin committee.size => attests committee[seat]) 0
      committee = .ok (committee.toList.filter attests) := by
  unfold committeeAttesters
  rw [ite_eq_right (by simp)]
  congr 1
  rw [List.filterMap_congr (g := (fun member => if attests member then some member else none) ∘
      Prod.fst) fun pair listed => by
    obtain ⟨inside, read⟩ := List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp listed)
    simp only [Array.length_toList] at inside
    simp [Array.getD_eq_getD_getElem?, inside, ← read]]
  rw [← List.filterMap_map, List.zipIdx_map_fst, ← List.filterMap_eq_filter]
  rfl

/-- A strictly increasing list whose only member is an index is that index alone. -/
theorem eq_singleton_of_pairwise_lt {indices : List ValidatorIndex} {only : ValidatorIndex}
    (increasing : indices.Pairwise (· < ·)) (members : ∀ index, index ∈ indices ↔ index = only) :
    indices = [only] := by
  match indices, increasing with
  | [], _ => exact absurd ((members only).mpr rfl) List.not_mem_nil
  | [first], _ => rw [(members first).mp List.mem_cons_self]
  | first :: second :: _, increasing =>
    have below := List.rel_of_pairwise_cons increasing List.mem_cons_self
    rw [(members first).mp List.mem_cons_self,
      (members second).mp (List.mem_cons_of_mem _ List.mem_cons_self)] at below
    exact absurd below (UInt64.lt_irrefl _)

/-- The member of an array at the first position of a value that it holds is that value. -/
theorem getElem_idxOf {committee : Array ValidatorIndex} {validatorIndex : ValidatorIndex}
    (inside : committee.idxOf validatorIndex < committee.size) :
    committee[committee.idxOf validatorIndex] = validatorIndex := by
  rcases committee with ⟨members⟩
  simp

/-! ## The attestation of a validator -/

/-- Before Electra, the attestation of a validator, from what it is built of. -/
theorem constructAttestation_spec {config : Config} {state : BeaconState preset fork}
    -- The fork is before Electra, with data `data` and validator index `validatorIndex`.
    {before : fork < .pectra} {data : AttestationData} {validatorIndex : ValidatorIndex}
    -- The secret key `key` and attestation `attestation`.
    {key : Signatures.SecretKey} {attestation : Attestation preset fork}
    -- The validator builds the attestation on the data.
    (built : constructAttestation config state before data validatorIndex key = .ok attestation) :
    -- The data names a committee of its slot.
    ∃ committee, getBeaconCommittee config state data.slot data.index = .ok committee ∧
      -- The committee holds the validator.
      committee.idxOf validatorIndex < committee.size ∧
      -- The bits of the attestation set only the first seat of the validator in the committee.
      attestation.aggregationBits.bits =
        Array.ofFn (fun seat : Fin committee.size =>
          decide (seat.val = committee.idxOf validatorIndex)) ∧
      -- The attestation holds the data.
      attestation.data = data ∧
      -- It holds the signature of the data under the secret key.
      getAttestationSignature config state data key =
        .ok (attestation.signature (Nat.lt_trans before (by decide))) := by
  unfold constructAttestation at built
  obtain ⟨committee, committeeOk, built⟩ := bind_ok_iff.mp built
  rw [mapError_ok_iff] at committeeOk
  dsimp only at built
  split at built
  · rename_i seated
    split at built
    · obtain ⟨signature, signed, built⟩ := bind_ok_iff.mp built
      simp only [pure, Except.pure, Except.ok.injEq] at built
      subst built
      exact ⟨committee, committeeOk, seated, rfl, rfl, signed⟩
    · simp [throw, throwThe, MonadExceptOf.throw] at built
  · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at built

/-- Before Electra, the attestation of a validator shows it as its only attester. -/
theorem getAttestingIndices_constructAttestation {config : Config}
    {state : BeaconState preset fork} {before : fork < .pectra} {data : AttestationData}
    {validatorIndex : ValidatorIndex} {key : Signatures.SecretKey}
    {attestation : Attestation preset fork}
    (built : constructAttestation config state before data validatorIndex key = .ok attestation) :
    getAttestingIndices config state attestation = .ok [validatorIndex] := by
  obtain ⟨committee, committeeOk, seated, bits, sameData, -⟩ := constructAttestation_spec built
  obtain ⟨attesters, attestersOk⟩ :=
    committeeAttesters_ok (bits := attestation.aggregationBits.bits) (committee := committee)
      (by simp [bits])
  rw [getAttestingIndices_of_lt_electra before]
  simp only [sameData, committeeOk, attestersOk, bind, Except.bind, pure, Except.pure]
  congr 1
  refine eq_singleton_of_pairwise_lt (sortedSet_sorted _) fun index => ?_
  rw [mem_sortedSet, mem_committeeAttesters_iff attestersOk, bits]
  constructor
  · rintro ⟨seat, inside, rfl, set⟩
    simp only [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, inside, ↓reduceDIte,
      Option.getD_some, decide_eq_true_eq, Nat.zero_add] at set
    subst set
    exact getElem_idxOf seated
  · rintro rfl
    exact ⟨_, seated, getElem_idxOf seated, by simp [seated]⟩

/-- Before Electra, the attestation of a validator on its attestation data. -/
theorem getAttestingIndices_constructAttestation_getAttestationData {config : Config}
    -- A state, a fork before Electra, and the head block.
    {state : BeaconState preset fork} {before : fork < .pectra} {headRoot : Root}
    -- The head slot `headSlot`, committee index `committeeIndex`, payload status `payloadStatus`.
    {headSlot : Slot} {committeeIndex : CommitteeIndex} {payloadStatus : PayloadStatus}
    -- The data `data`, validator index `validatorIndex` and secret key `key`.
    {data : AttestationData} {validatorIndex : ValidatorIndex} {key : Signatures.SecretKey}
    -- The attestation `attestation`.
    {attestation : Attestation preset fork}
    -- The data is built in the state, with the committee index given.
    (made : getAttestationData state headRoot headSlot committeeIndex payloadStatus = .ok data)
    -- The validator builds the attestation on the data.
    (built : constructAttestation config state before data validatorIndex key = .ok attestation) :
    -- The attestation holds the data.
    attestation.data = data ∧
      -- The committee of the slot of the state at the index given holds the validator.
      (∃ committee, getBeaconCommittee config state state.slot committeeIndex = .ok committee ∧
        validatorIndex ∈ committee) ∧
      -- The attestation shows that validator as its only attester.
      getAttestingIndices config state attestation = .ok [validatorIndex] := by
  obtain ⟨indexed, -, slot, -⟩ := getAttestationData_eq_ok_iff.mp made
  rw [attestationDataIndex_of_lt_pectra before, Except.ok.injEq] at indexed
  obtain ⟨committee, committeeOk, seated, -, sameData, -⟩ := constructAttestation_spec built
  refine ⟨sameData, ⟨committee, ?_, ?_⟩, getAttestingIndices_constructAttestation built⟩
  · rwa [slot, ← indexed] at committeeOk
  · rw [← getElem_idxOf seated]
    exact Array.getElem_mem seated

/-- Before Electra, the attesters of an attestation whose bits have the size of its committee. -/
theorem mem_getAttestingIndices_of_lt_electra {state : BeaconState preset fork}
    -- The fork is before Electra, and `attestation` is an attestation.
    (before : fork < .pectra) {attestation : Attestation preset fork}
    -- The committee `committee`.
    {committee : Array ValidatorIndex}
    -- The data of the attestation names the committee `committee`.
    (committeeOk :
      getBeaconCommittee config state attestation.data.slot attestation.data.index = .ok committee)
    -- The attestation has one bit for each member of the committee.
    (sized : attestation.aggregationBits.bits.size = committee.size) :
    -- The attestation has some attesters `indices`.
    ∃ indices, getAttestingIndices config state attestation = .ok indices ∧
      -- As a set, they are the members of the committee at a seat whose bit is set.
      ∀ validatorIndex, validatorIndex ∈ indices ↔ ∃ (seat : Nat) (inside : seat < committee.size),
        committee[seat] = validatorIndex ∧
          attestation.aggregationBits.bits.getD seat false = true := by
  obtain ⟨attesters, attestersOk⟩ := committeeAttesters_ok sized
  refine ⟨sortedSet attesters, ?_, fun validatorIndex => ?_⟩
  · rw [getAttestingIndices_of_lt_electra before]
    simp only [committeeOk, attestersOk, bind, Except.bind, pure, Except.pure]
  · rw [mem_sortedSet, mem_committeeAttesters_iff attestersOk]
    simp only [Nat.zero_add]

/-! ## The aggregate of attestations -/

/-- Before Electra, the aggregate of attestations, from what it is built of. -/
theorem constructAggregate_spec {state : BeaconState preset fork}
    -- The fork is before Electra.
    {before : fork < .pectra}
    -- The data `data` and attestations `attestations`.
    {data : AttestationData} {attestations : List (Attestation preset fork)}
    -- The aggregate `aggregate`.
    {aggregate : Attestation preset fork}
    -- The aggregate is built on the data from the attestations.
    (built : constructAggregate config state before data attestations = .ok aggregate) :
    -- The data names a committee of its slot.
    ∃ committee, getBeaconCommittee config state data.slot data.index = .ok committee ∧
      -- Some attestation has the data.
      attestations.filter (·.data = data) ≠ [] ∧
      -- Each attestation with the data has one bit for each member of the committee.
      (∀ attestation ∈ attestations.filter (·.data = data),
        attestation.aggregationBits.bits.size = committee.size) ∧
      -- A bit of the aggregate is set when the bit of some attestation with the data is.
      aggregate.aggregationBits.bits = Array.ofFn (fun seat : Fin committee.size =>
        (attestations.filter (·.data = data)).any (·.aggregationBits.bits.getD seat.val false)) ∧
      -- The aggregate holds the data.
      aggregate.data = data ∧
      getAggregateSignature (Nat.lt_trans before (by decide))
          -- It holds the aggregate of the signatures of the attestations with the data.
          (attestations.filter (·.data = data)) =
        .ok (some (aggregate.signature (Nat.lt_trans before (by decide)))) := by
  unfold constructAggregate at built
  split at built
  · simp [throw, throwThe, MonadExceptOf.throw] at built
  rename_i first rest joined
  obtain ⟨committee, committeeOk, built⟩ := bind_ok_iff.mp built
  rw [mapError_ok_iff] at committeeOk
  split at built
  · simp [throw, throwThe, MonadExceptOf.throw] at built
  rename_i found
  obtain ⟨signature, signed, built⟩ := bind_ok_iff.mp built
  -- At the point at infinity there is no aggregate.
  cases signature with
  | none => simp [throw, throwThe, MonadExceptOf.throw] at built
  | some signature =>
  simp only [pure, Except.pure, Except.ok.injEq] at built
  subst built
  rw [mapError_ok_iff] at signed
  refine ⟨committee, committeeOk, by simp [joined], fun attestation member => ?_, by simp [joined],
    rfl, by rw [joined]; exact signed⟩
  rw [joined] at member
  have sized := List.find?_eq_none.mp found attestation member
  simpa using sized

/-- Before Electra, the attesters of an aggregate are those of its attestations with the data. -/
theorem mem_getAttestingIndices_constructAggregate {state : BeaconState preset fork}
    -- The fork is before Electra, with data `data`.
    {before : fork < .pectra} {data : AttestationData}
    -- The attestations `attestations` and aggregate `aggregate`.
    {attestations : List (Attestation preset fork)} {aggregate : Attestation preset fork}
    -- The aggregate is built on the data from the attestations.
    (built : constructAggregate config state before data attestations = .ok aggregate) :
    -- The aggregate has some attesters `indices`.
    ∃ indices, getAttestingIndices config state aggregate = .ok indices ∧
      -- A validator is one of them exactly when it attests an attestation with the data.
      ∀ validatorIndex, validatorIndex ∈ indices ↔
        ∃ attestation ∈ attestations, attestation.data = data ∧
          -- That attestation has some attesters, and the validator is one of them.
          ∃ attesters, getAttestingIndices config state attestation = .ok attesters ∧
            validatorIndex ∈ attesters := by
  obtain ⟨committee, committeeOk, -, sized, bits, sameData, -⟩ := constructAggregate_spec built
  -- Every attestation with the data reads the committee of the aggregate.
  have read : ∀ attestation : Attestation preset fork, attestation.data = data →
      getBeaconCommittee config state attestation.data.slot attestation.data.index =
        .ok committee :=
    fun attestation same => same ▸ committeeOk
  obtain ⟨indices, indicesOk, members⟩ := mem_getAttestingIndices_of_lt_electra before
    (read aggregate sameData) (by simp [bits])
  refine ⟨indices, indicesOk, fun validatorIndex => ?_⟩
  rw [members]
  constructor
  · rintro ⟨seat, inside, rfl, set⟩
    simp only [bits, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, inside, ↓reduceDIte,
      Option.getD_some, List.any_eq_true, List.mem_filter, decide_eq_true_eq] at set
    obtain ⟨attestation, ⟨member, same⟩, setHere⟩ := set
    obtain ⟨attesters, attestersOk, attestersMembers⟩ := mem_getAttestingIndices_of_lt_electra
      before (read attestation same) (sized attestation (by simp [member, same]))
    exact ⟨attestation, member, same, attesters, attestersOk,
      (attestersMembers _).mpr ⟨seat, inside, rfl, by simpa using setHere⟩⟩
  · rintro ⟨attestation, member, same, attesters, attestersOk, attesting⟩
    obtain ⟨attesters', attestersOk', attestersMembers⟩ := mem_getAttestingIndices_of_lt_electra
      before (read attestation same) (sized attestation (by simp [member, same]))
    rw [attestersOk, Except.ok.injEq] at attestersOk'
    subst attestersOk'
    obtain ⟨seat, inside, rfl, setHere⟩ := (attestersMembers _).mp attesting
    refine ⟨seat, inside, rfl, ?_⟩
    simp only [bits, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, inside, ↓reduceDIte,
      Option.getD_some, List.any_eq_true, List.mem_filter, decide_eq_true_eq]
    exact ⟨attestation, ⟨member, same⟩, by simpa using setHere⟩

/-- Before Electra, constructing the aggregate fails exactly when one of three faults occurs. -/
theorem exists_constructAggregate_eq_error_iff {state : BeaconState preset fork}
    -- The fork is before Electra, with data `data`.
    {before : fork < .pectra} {data : AttestationData}
    -- The attestations `attestations`.
    {attestations : List (Attestation preset fork)} :
    -- Building the aggregate on the data from the attestations fails exactly in these cases.
    (∃ fault, constructAggregate config state before data attestations = .error fault) ↔
      -- The committee of the data has no value.
      (∃ error, getBeaconCommittee config state data.slot data.index = .error error) ∨
        -- Or the data names a committee, and one of the following holds.
        ∃ committee, getBeaconCommittee config state data.slot data.index = .ok committee ∧
          -- An attestation with the data has bits of another size than the committee.
          ((∃ attestation ∈ attestations.filter (·.data = data),
              attestation.aggregationBits.bits.size ≠ committee.size) ∨
            (∃ error, getAggregateSignature (Nat.lt_trans before (by decide))
              (attestations.filter (·.data = data)) = .error error) ∨
            getAggregateSignature (Nat.lt_trans before (by decide))
              -- Or it gives the point at infinity.
              (attestations.filter (·.data = data)) = .ok none) := by
  unfold constructAggregate
  -- Aggregating their signatures fails, as it does when no attestation has the data.
  generalize attestations.filter (·.data = data) = same
  cases committeeOk : getBeaconCommittee config state data.slot data.index with
  | error error =>
    refine iff_of_true ?_ (.inl ⟨error, rfl⟩)
    cases same <;> exact ⟨_, rfl⟩
  | ok committee =>
    simp only [reduceCtorEq, exists_false, Except.ok.injEq, exists_eq_left', false_or]
    cases same with
    | nil => exact iff_of_true ⟨_, rfl⟩ (.inr (.inl ⟨_, rfl⟩))
    | cons first rest =>
      dsimp only [Except.mapError, bind, Except.bind]
      split
      · rename_i other found
        exact iff_of_true ⟨_, rfl⟩ (.inl ⟨other, List.mem_of_find?_eq_some found,
          by simpa using List.find?_some found⟩)
      · rename_i found
        have sized : ¬ ∃ attestation ∈ first :: rest,
            attestation.aggregationBits.bits.size ≠ committee.size :=
          fun ⟨attestation, member, other⟩ => by
            simpa [other] using List.find?_eq_none.mp found attestation member
        simp only [sized, false_or]
        cases getAggregateSignature (Nat.lt_trans before (by decide)) (first :: rest) with
        | error error => simp
        | ok signature =>
          cases signature <;> simp [pure, Except.pure, throw, throwThe, MonadExceptOf.throw]

/-! ## The aggregate of single attestations -/

/-- Bits that are all unset mark no index, wherever their indices start. -/
theorem filterMap_zipIdx_eq_nil {bits : List Bool} (unset : ∀ bit ∈ bits, bit = false)
    (start : Nat) :
    (bits.zipIdx start).filterMap
      (fun (bit, index) => if bit then some index.toUInt64 else none) = [] := by
  induction bits generalizing start with
  | nil => rfl
  | cons bit rest ih =>
    rw [List.zipIdx_cons, List.filterMap_cons, unset bit List.mem_cons_self]
    exact ih (fun other member => unset other (List.mem_cons_of_mem _ member)) _

/-- Bits that set only one position mark the index of that position alone. -/
theorem filterMap_zipIdx_eq_singleton {bits : List Bool} {start position : Nat}
    (inside : position < bits.length)
    (only : ∀ (index : Nat) (below : index < bits.length), bits[index] = true ↔ index = position) :
    (bits.zipIdx start).filterMap
      (fun (bit, index) => if bit then some index.toUInt64 else none) =
        [(start + position).toUInt64] := by
  induction bits generalizing start position with
  | nil => simp at inside
  | cons bit rest ih =>
    rw [List.zipIdx_cons, List.filterMap_cons]
    cases position with
    | zero =>
      have head : bit = true := by
        have first := (only 0 (by simp)).mpr rfl
        rwa [List.getElem_cons_zero] at first
      subst head
      simp only [↓reduceIte, Nat.add_zero]
      rw [filterMap_zipIdx_eq_nil]
      intro other member
      obtain ⟨index, below, rfl⟩ := List.getElem_of_mem member
      have later := only (index + 1) (by simp; omega)
      rw [List.getElem_cons_succ] at later
      simpa using later
    | succ position =>
      have head : bit = false := by
        have first := only 0 (by simp)
        rw [List.getElem_cons_zero] at first
        simpa using first
      subst head
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [ih (by simpa using inside) fun index below => by
        have later := only (index + 1) (by simp; omega)
        rwa [List.getElem_cons_succ, Nat.add_right_cancel_iff] at later]
      congr 2
      omega

/-- The committee bits that mark only an index below their size name that index alone. -/
theorem getCommitteeIndices_ofFn {count committeeIndex : UInt64} (inside : committeeIndex < count) :
    getCommitteeIndices (⟨Vector.ofFn fun index : Fin count.toNat =>
      index.val.toUInt64 == committeeIndex⟩ : Bitvector count.toNat) = [committeeIndex] := by
  have below := UInt64.lt_iff_toNat_lt.mp inside
  unfold getCommitteeIndices
  rw [filterMap_zipIdx_eq_singleton (position := committeeIndex.toNat) (by simpa using below)]
  · simp
  · intro index within
    have small : index < 2 ^ 64 := Nat.lt_trans (by simpa using within) count.toNat_lt
    simp only [Vector.toList_ofFn, List.getElem_ofFn, beq_iff_eq]
    constructor
    · intro same
      have read := congrArg UInt64.toNat same
      simp only [UInt64.toNat_ofNat', Nat.mod_eq_of_lt small] at read
      exact read
    · rintro rfl
      simp

/-- From Electra, the aggregate of single attestations, from what it is built of. -/
theorem constructAggregateOfSingleAttestations_spec {state : BeaconState preset fork}
    -- The data `data`, committee index `committeeIndex` and singles `singles`.
    {data : AttestationData} {committeeIndex : CommitteeIndex}
    {singles : List (SingleAttestation fork)}
    -- The aggregate `aggregate`.
    {aggregate : Attestation preset fork}
    -- The aggregate is built on the data and the committee from the single attestations.
    (built : constructAggregateOfSingleAttestations config state data committeeIndex singles =
      .ok aggregate) :
    committeeIndex < maxCommitteesPerSlot preset fork ∧
    -- The index names a committee of the slot of the data.
    ∃ committee, getBeaconCommittee config state data.slot committeeIndex = .ok committee ∧
      (∀ single ∈ committeeSingles data committeeIndex singles,
        single.attesterIndex ∈ committee) ∧
      -- A bit of the aggregate is set at each seat whose member is the attester of one of them.
      aggregate.aggregationBits.bits = Array.ofFn (fun seat : Fin committee.size =>
        (committeeSingles data committeeIndex singles).any
            (·.attesterIndex = committee[seat])) ∧
      -- The aggregate holds the data.
      aggregate.data = data ∧
      -- Its committee bits mark the committee index alone.
      (∀ electra, aggregate.committeeBits electra =
        ⟨Vector.ofFn fun index : Fin (maxCommitteesPerSlot preset fork).toNat =>
          index.val.toUInt64 == committeeIndex⟩) ∧
      ∀ before : fork < .pq,
        -- Its signature is the aggregate of the signatures of those single attestations.
        Signatures.aggregate ((committeeSingles data committeeIndex singles).map
            (·.signature before)).toArray =
        .ok (aggregate.signature before) := by
  unfold constructAggregateOfSingleAttestations at built
  split at built
  · rename_i inside
    dsimp only at built
    split at built
    · simp [throw, throwThe, MonadExceptOf.throw] at built
    obtain ⟨committee, committeeOk, built⟩ := bind_ok_iff.mp built
    rw [mapError_ok_iff] at committeeOk
    split at built
    · simp [throw, throwThe, MonadExceptOf.throw] at built
    rename_i found
    have seated : ∀ single ∈ committeeSingles data committeeIndex singles,
        single.attesterIndex ∈ committee := fun single member => by
      simpa using List.find?_eq_none.mp found single member
    split at built
    · split at built
      · -- From PQ the aggregate has no signature.
        rename_i later
        simp only [pure, Except.pure, Except.ok.injEq] at built
        subst built
        exact ⟨inside, committee, committeeOk, seated, rfl, rfl, fun _ => rfl,
          fun before => absurd later (Nat.not_le_of_lt before)⟩
      rename_i later
      obtain ⟨signature, signed, built⟩ := bind_ok_iff.mp built
      -- At the point at infinity there is no aggregate.
      cases signature with
      | none => simp [throw, throwThe, MonadExceptOf.throw] at built
      | some signature =>
      simp only [pure, Except.pure, Except.ok.injEq] at built
      subst built
      rw [mapError_ok_iff, blsAggregateSignatures_eq_ok_some_iff] at signed
      exact ⟨inside, committee, committeeOk, seated, rfl, rfl, fun _ => rfl, fun _ => signed.1⟩
    · simp [throw, throwThe, MonadExceptOf.throw] at built
  · simp [throw, throwThe, MonadExceptOf.throw] at built

/-- From Electra, the committee bits of the aggregate of single attestations name its committee. -/
theorem getCommitteeIndices_constructAggregateOfSingleAttestations
    {state : BeaconState preset fork} {data : AttestationData} {committeeIndex : CommitteeIndex}
    {singles : List (SingleAttestation fork)} {aggregate : Attestation preset fork}
    (electra : .pectra ≤ fork)
    (built : constructAggregateOfSingleAttestations config state data committeeIndex singles =
      .ok aggregate) :
    getCommitteeIndices (aggregate.committeeBits electra) = [committeeIndex] := by
  obtain ⟨inside, -, -, -, -, -, committeeBits, -⟩ :=
    constructAggregateOfSingleAttestations_spec built
  rw [committeeBits electra]
  exact getCommitteeIndices_ofFn inside

/-- From Electra, the attesters of the aggregate of single attestations are their attesters. -/
theorem mem_getAttestingIndices_constructAggregateOfSingleAttestations
    -- The state `state`, data `data` and committee index `committeeIndex`.
    {state : BeaconState preset fork} {data : AttestationData} {committeeIndex : CommitteeIndex}
    -- The singles `singles` and aggregate `aggregate`.
    {singles : List (SingleAttestation fork)} {aggregate : Attestation preset fork}
    -- The fork is Electra or later.
    (electra : .pectra ≤ fork)
    -- The aggregate is built on the data and the committee from the single attestations.
    (built : constructAggregateOfSingleAttestations config state data committeeIndex singles =
      .ok aggregate) :
    -- The aggregate has some attesters `indices`.
    ∃ indices, getAttestingIndices config state aggregate = .ok indices ∧
      -- A validator is one of them exactly when it attests a single attestation.
      ∀ validatorIndex, validatorIndex ∈ indices ↔
        -- That single attestation has the data.
        ∃ single ∈ singles, single.data = data ∧
          -- It has the committee index.
          single.committeeIndex = committeeIndex ∧
          -- Its attester is the validator.
          single.attesterIndex = validatorIndex := by
  obtain ⟨-, committee, committeeOk, seated, bits, sameData, -, -⟩ :=
    constructAggregateOfSingleAttestations_spec built
  obtain ⟨attesters, attestersOk⟩ :=
    committeeAttesters_ok (bits := aggregate.aggregationBits.bits) (committee := committee)
      (by simp [bits])
  -- Some single attestation holds a seat, so the committee is nonempty and read the shuffle.
  have someSingle : singles.filter (fun single =>
      single.data = data ∧ single.committeeIndex = committeeIndex) ≠ [] := by
    intro empty
    have emptySame : committeeSingles data committeeIndex singles = [] := empty
    unfold constructAggregateOfSingleAttestations at built
    split at built <;> simp [emptySame] at built
  obtain ⟨single, singleMem⟩ := List.exists_mem_of_ne_nil _ someSingle
  have nonempty : 0 < committee.size := Array.size_pos_of_mem (seated single singleMem)
  refine ⟨sortedSet attesters, ?_, fun validatorIndex => ?_⟩
  · obtain ⟨active, shuffled, shuffleOk⟩ :=
      attesterShuffle_ok_of_getBeaconCommittee committeeOk nonempty
    rw [getAttestingIndices_of_attesterShuffle (by rw [sameData]; exact shuffleOk)]
    simp only [attestingIndicesOf, electra, ↓reduceDIte,
      getCommitteeIndices_constructAggregateOfSingleAttestations electra built, sameData,
      committeesAttestersOf_cons_of_attesterShuffle shuffleOk, committeeOk, attestersOk,
      committeesAttestersOf, bind, Except.bind, pure, Except.pure, List.append_nil]
  · rw [mem_sortedSet, mem_committeeAttesters_iff attestersOk]
    constructor
    · rintro ⟨seat, inside, rfl, set⟩
      simp only [bits, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, Nat.zero_add, inside,
        ↓reduceDIte, Option.getD_some, List.any_eq_true, committeeSingles, List.mem_filter,
        decide_eq_true_eq]
        at set
      obtain ⟨single, ⟨member, sameSingle, sameIndex⟩, attester⟩ := set
      exact ⟨single, member, sameSingle, sameIndex, attester⟩
    · rintro ⟨single, member, sameSingle, sameIndex, rfl⟩
      obtain ⟨seat, inside, found⟩ :=
        Array.mem_iff_getElem.mp (seated single
          (by simp [committeeSingles, member, sameSingle, sameIndex]))
      refine ⟨seat, inside, found, ?_⟩
      simp only [bits, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, Nat.zero_add, inside,
        ↓reduceDIte, Option.getD_some, List.any_eq_true, committeeSingles, List.mem_filter,
        decide_eq_true_eq]
      exact ⟨single, ⟨member, sameSingle, sameIndex⟩, found.symm⟩

/-- Building the aggregate of single attestations fails exactly when one of five faults occurs. -/
theorem exists_constructAggregateOfSingleAttestations_eq_error_iff
    -- The state `state`, data `data` and committee index `committeeIndex`.
    {state : BeaconState preset fork} {data : AttestationData} {committeeIndex : CommitteeIndex}
    -- The singles `singles`.
    {singles : List (SingleAttestation fork)} :
    -- Building the aggregate on the data and the committee fails exactly in these cases.
    (∃ fault, constructAggregateOfSingleAttestations config state data committeeIndex singles =
      .error fault) ↔
      maxCommitteesPerSlot preset fork ≤ committeeIndex ∨
        committeeSingles data committeeIndex singles = [] ∨
        -- The committee has no value.
        (∃ error, getBeaconCommittee config state data.slot committeeIndex = .error error) ∨
        -- Or the index names a committee, and one of the following holds.
        ∃ committee, getBeaconCommittee config state data.slot committeeIndex = .ok committee ∧
          -- A single attestation of the committee with the data has an attester outside it.
          ((∃ single ∈ committeeSingles data committeeIndex singles,
              single.attesterIndex ∉ committee) ∨
            -- The committee has more members than the limit of an attestation at the fork.
            maxAttesters preset fork < committee.size ∨
            (∃ before : fork < .pq, ∃ error,
              -- Or it gives the point at infinity.
              Signatures.aggregate ((committeeSingles data committeeIndex singles).map
                (·.signature before)).toArray = .error error) ∨
            ∃ before : fork < .pq,
              Signatures.aggregate ((committeeSingles data committeeIndex singles).map
                (·.signature before)).toArray = .ok Signatures.G2_POINT_AT_INFINITY) := by
  unfold constructAggregateOfSingleAttestations
  by_cases inside : committeeIndex < maxCommitteesPerSlot preset fork
  swap
  · rw [dite_eq_right inside]
    exact iff_of_true ⟨_, rfl⟩ (.inl (UInt64.not_lt.mp inside))
  rw [dite_eq_left inside]
  simp only [UInt64.not_le.mpr inside, false_or]
  generalize committeeSingles data committeeIndex singles = same
  by_cases empty : same = []
  · subst empty
    exact iff_of_true ⟨_, rfl⟩ (.inl rfl)
  simp only [empty, false_or]
  have notEmpty : same.isEmpty = false := by simpa using empty
  simp only [notEmpty, Bool.false_eq_true, ↓reduceIte]
  cases committeeOk : getBeaconCommittee config state data.slot committeeIndex with
  | error error =>
    exact iff_of_true ⟨_, rfl⟩ (.inl ⟨error, rfl⟩)
  | ok committee =>
    simp only [reduceCtorEq, exists_false, Except.ok.injEq, exists_eq_left', false_or]
    dsimp only [Except.mapError, bind, Except.bind]
    split
    · rename_i other found
      exact iff_of_true ⟨_, rfl⟩ (.inl ⟨other, List.mem_of_find?_eq_some found,
        by simpa using List.find?_some found⟩)
    · rename_i found
      have seated : ¬ ∃ single ∈ same, single.attesterIndex ∉ committee :=
        fun ⟨single, member, outside⟩ => by
          simpa [outside] using List.find?_eq_none.mp found single member
      simp only [seated, false_or]
      split
      · rename_i bound
        have fits : ¬ maxAttesters preset fork < committee.size :=
          fun above => Nat.not_le_of_lt above (by simpa using bound)
        simp only [fits, false_or]
        by_cases later : Fork.pq ≤ fork
        · -- From PQ the aggregate is built.
          rw [dite_eq_left later]
          have never : ∀ before : fork < .pq, False := fun before =>
            Nat.not_le_of_lt before later
          simp only [pure, Except.pure, reduceCtorEq, exists_false, false_iff, not_or,
            not_exists]
          exact ⟨fun before => (never before).elim, fun before => (never before).elim⟩
        have before : fork < .pq := Nat.lt_of_not_le later
        rw [dite_eq_right later]
        simp only [exists_prop_of_true before]
        unfold blsAggregateSignatures
        cases Signatures.aggregate (same.map (·.signature before)).toArray with
        | error error => simp [bind, Except.bind]
        | ok joint =>
          by_cases infinity : joint = Signatures.G2_POINT_AT_INFINITY <;>
            simp [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw,
              infinity]
      · rename_i unbounded
        have above : maxAttesters preset fork < committee.size :=
          Nat.lt_of_not_le fun within => unbounded (by simpa using within)
        exact iff_of_true ⟨_, rfl⟩ (.inl above)

/-! ## Sync committee contributions -/

/-- From Altair, the contribution of a subcommittee, from what it is built of. -/
theorem constructSyncCommitteeContribution_spec {state : BeaconState preset fork}
    -- The sync committee `committee`, root `blockRoot` and subcommittee index `subcommitteeIndex`.
    {committee : SyncCommittee preset} {blockRoot : Root} {subcommitteeIndex : UInt64}
    -- The messages `messages` and contribution `contribution`.
    {messages : List SyncCommitteeMessage} {contribution : SyncCommitteeContribution preset}
    -- The contribution is built from the messages for the root and the subcommittee.
    (built : constructSyncCommitteeContribution state committee blockRoot subcommitteeIndex
      messages = .ok contribution) :
    -- The subcommittee index is below the number of subnets.
    ∃ inRange : subcommitteeIndex < SYNC_COMMITTEE_SUBNET_COUNT,
      -- The contribution holds the slot of the state.
      contribution.slot = state.slot ∧
      -- It holds the root.
      contribution.beaconBlockRoot = blockRoot ∧
      -- It holds the subcommittee index.
      contribution.subcommitteeIndex = subcommitteeIndex ∧
      -- A bit is set at a seat exactly when some message of that slot and root matches it.
      ∀ seat : Fin (syncSubcommitteeSize preset),
        contribution.aggregationBits.bits[seat.val] = true ↔
        -- The message is of the slot of the state.
        ∃ message ∈ messages, message.slot = state.slot ∧
          -- The message is for the root.
          message.beaconBlockRoot = blockRoot ∧
          -- The registry holds the validator of the message, with the key at that seat.
          ∃ validator, getValidator state message.validatorIndex = .ok validator ∧
            validator.pubkey = syncSubcommitteeKey committee subcommitteeIndex inRange seat := by
  unfold constructSyncCommitteeContribution at built
  split at built
  · rename_i inRange
    dsimp only at built
    split at built
    · simp [throw, throwThe, MonadExceptOf.throw] at built
    obtain ⟨keyed, keyedOk, built⟩ := bind_ok_iff.mp built
    split at built
    · simp [throw, throwThe, MonadExceptOf.throw] at built
    obtain ⟨signature, -, built⟩ := bind_ok_iff.mp built
    -- At the point at infinity there is no contribution.
    cases signature with
    | none => simp [throw, throwThe, MonadExceptOf.throw] at built
    | some signature =>
    simp only [pure, Except.pure, Except.ok.injEq] at built
    subst built
    refine ⟨inRange, rfl, rfl, rfl, fun seat => ?_⟩
    simp only [Vector.getElem_ofFn, List.any_eq_true, decide_eq_true_eq, Prod.exists]
    constructor
    · rintro ⟨key, message, member, isSeat⟩
      obtain ⟨message', member', step⟩ := mapM_ok_mem keyedOk _ member
      obtain ⟨validator, validatorOk, step⟩ := bind_ok_iff.mp step
      simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at step
      obtain ⟨owned, rfl⟩ := step
      simp only [List.mem_filter, decide_eq_true_eq] at member'
      exact ⟨message', member'.1, member'.2.1, member'.2.2, validator,
        mapError_ok_iff.mp validatorOk, owned.trans isSeat⟩
    · rintro ⟨message, member, sameSlot, sameRoot, validator, validatorOk, owned⟩
      obtain ⟨entry, entryMember, step⟩ :=
        exists_mem_of_mapM_ok keyedOk (List.mem_filter.mpr ⟨member, by simp [sameSlot, sameRoot]⟩)
      simp only [validatorOk, Except.mapError, bind, Except.bind, pure, Except.pure,
        Except.ok.injEq] at step
      subst step
      exact ⟨validator.pubkey, message, entryMember, owned⟩
  · simp [throw, throwThe, MonadExceptOf.throw] at built

/-- An aggregate of single attestations has at least one of them, for its committee and data. -/
theorem committeeSingles_ne_nil_of_constructAggregateOfSingleAttestations
    {state : BeaconState preset fork} {data : AttestationData} {committeeIndex : CommitteeIndex}
    {singles : List (SingleAttestation fork)} {aggregate : Attestation preset fork}
    (built : constructAggregateOfSingleAttestations config state data committeeIndex singles =
      .ok aggregate) :
    committeeSingles data committeeIndex singles ≠ [] := by
  intro none
  unfold constructAggregateOfSingleAttestations at built
  split at built
  · simp [none, throw, throwThe, MonadExceptOf.throw] at built
  · simp [throw, throwThe, MonadExceptOf.throw] at built

/-! ## The STARK proof of an aggregator -/

/-- From PQ the STARK proof of an aggregator passes the check of the proof of its aggregate.

When the aggregate covers one committee, it has one statement.

The statement has a key.

The signatures must be one for each key of that statement, in order, that the checks accept.

The prover must prove the signatures it is given. -/
theorem verifyAggregates_getAggregateStark {checks : XMSSChecks} {prover : XMSSProver}
    {state : BeaconState preset fork} {aggregate : Attestation preset fork}
    {signatures : Array XMSSSignature} {statement : XMSSAggregateStatement}
    {proof : AttestationProof preset} (pq : .pq ≤ fork) (proves : prover.ProveCompleteOn checks)
    (one : getAttestationStatements config state pq aggregate = .ok #[statement])
    (keyed : statement.pubkeys ≠ #[])
    (signed : List.Forall₂
      (fun pubkey signature => checks.verify pubkey statement.message signature = true)
      statement.pubkeys.toList signatures.toList)
    (made : getAggregateStark config state pq prover aggregate signatures = .ok proof) :
    checks.verifyAggregates #[statement] ⟨proof.data⟩ = true := by
  unfold getAggregateStark at made
  rw [one, mapError_ok_bind] at made
  dsimp only at made
  split at made
  · simp only [pure, Except.pure, Except.ok.injEq] at made
    subst made
    exact proves #[statement] #[signatures] (by simp) (by simpa using keyed) (.cons signed .nil)
  · simp [throw, throwThe, MonadExceptOf.throw] at made

/-! ## Aggregators -/

/-- From PQ, a validator aggregates for a committee exactly when its aggregation committee has it.

The selection proof plays no part. -/
theorem isAggregatorOf_of_pq_le {state : BeaconState preset fork} {slot : Slot}
    {index : CommitteeIndex} {validatorIndex : ValidatorIndex}
    {slotSignature : Until .pq fork BLSSignature} (pq : .pq ≤ fork) :
    isAggregatorOf config state slot index validatorIndex slotSignature =
      (getAggregationCommittee state pq slot index).map (·.data.contains validatorIndex) := by
  simp only [isAggregatorOf, pq, ↓reduceDIte]
  cases getAggregationCommittee state pq slot index <;> rfl

/-- From PQ, an aggregator keeps its aggregate exactly when one received aggregate covers it.

That aggregate has the same data and committee bits, and sets every bit that the aggregate sets.

Each received aggregate is compared alone, never with the bits of the others. -/
theorem shouldBroadcastAggregate_eq_false_iff {pq : .pq ≤ fork}
    {aggregate : Attestation preset fork} {received : List (Attestation preset fork)} :
    shouldBroadcastAggregate pq aggregate received = false ↔
      ∃ other ∈ received, other.data = aggregate.data ∧
        other.committeeBits (Nat.le_trans (by decide) pq) =
          aggregate.committeeBits (Nat.le_trans (by decide) pq) ∧
        isNonStrictSuperset [other.aggregationBits.bits.toList]
          aggregate.aggregationBits.bits.toList = true := by
  simp only [shouldBroadcastAggregate, Bool.not_eq_false', isNonStrictSuperset, List.any_eq_true,
    List.mem_filterMap, List.any_cons, List.any_nil, Bool.or_false]
  constructor
  · rintro ⟨bits, ⟨other, mem, chosen⟩, covers⟩
    split at chosen
    · rename_i same
      simp only [Option.some.injEq] at chosen
      subst chosen
      exact ⟨other, mem, same.1, same.2, covers⟩
    · simp at chosen
  · rintro ⟨other, mem, data, bits, covers⟩
    exact ⟨_, ⟨other, mem, by simp [data, bits]⟩, covers⟩

end EthLib.Consensus
