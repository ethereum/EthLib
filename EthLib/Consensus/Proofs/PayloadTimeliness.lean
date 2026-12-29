module

public import EthLib.Base.Proofs.MapM
public import EthLib.Base.Proofs.Uint64
public import EthLib.Consensus.PayloadTimeliness
public import EthLib.Consensus.Proofs.Accessors
public import EthLib.Consensus.Proofs.Time
public import EthLib.Serialization.Proofs.Ssz.Typed.Rooted

/-!
# Proofs: the balance-weighted selection and the payload timeliness committee

The balance-weighted selection draws only its candidates.

The indexed form of a payload vote lists the attesters of its committee, sorted.

Other theorems say how the window of payload committees is initialized, read and moved.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64 Serialization.Ssz

variable {preset : Preset} {fork : Base.Fork}

/-- An unfinished search fails if its next position lacks a candidate or a balance. -/
theorem balanceWeightedSearch_eq_error_of_size_le
    -- The candidates, their balances, their order and the seed.
    {indices : Array ValidatorIndex} {balances : Array Gwei} {order : Nat → Nat} {seed : Bytes32}
    -- The selection so far and the next draw.
    {size : Nat} {selected : Array ValidatorIndex} {bound : selected.size ≤ size} {i : Nat}
    {random : { random // random = drawHash fork seed i }}
    -- The search still needs a member.
    (more : selected.size < size)
    -- The next position is outside at least one array.
    (outside : min indices.size balances.size ≤ order (i % indices.size)) :
    -- The error gives the position and the number of pairs, or an overflow at `2^64` or above.
    balanceWeightedSearch preset fork indices balances order seed size selected bound i random =
      .error (if order (i % indices.size) < 2 ^ 64 then
        .shuffle (.indexOutOfRange (order (i % indices.size)).toUInt64
          (min indices.size balances.size).toUInt64)
      else .arith .overflow) := by
  rw [balanceWeightedSearch]
  simp only [Nat.ne_of_lt more, Nat.not_lt.mpr outside, ↓reduceDIte]

/-- If the initial selection contains only candidates, so does every successful result. -/
theorem mem_of_balanceWeightedSearch {indices : Array ValidatorIndex} {balances : Array Gwei}
    {order : Nat → Nat} {seed : Bytes32} {size : Nat} :
    -- Take a search from the validators `selected`, at draw `i`, that returns `result`.
    ∀ {selected : Array ValidatorIndex} {bound : selected.size ≤ size} {i : Nat}
      {random : { random // random = drawHash fork seed i }}
      {result : Vector ValidatorIndex size},
      -- The validators that the search starts from are candidates.
      (∀ index ∈ selected, index ∈ indices) →
      -- The search succeeds with `result`.
      balanceWeightedSearch preset fork indices balances order seed size selected bound i random =
        .ok result →
      -- Each validator that it returns is a candidate.
      ∀ index ∈ result.toList, index ∈ indices := by
  intro selected bound i random result start found
  -- Each step either returns or moves closer to the end of the counter.
  obtain ⟨left, leftEq⟩ : ∃ left, left = 2 ^ 64 - i := ⟨_, rfl⟩
  induction left using Nat.strongRecOn generalizing selected i random with
  | _ left ih =>
    unfold balanceWeightedSearch at found
    split at found
    · cases found
      intro index member
      exact start index (by simpa using member)
    dsimp only at found
    split at found
    case isFalse => cases found
    rename_i inside
    simp only [bind, Except.bind] at found
    split at found
    · cases found
    rename_i accepted _
    split at found
    · refine ih (2 ^ 64 - (i + 1)) (by omega) ?_ found rfl
      split
      · intro index member
        rcases Array.mem_push.mp member with old | new
        · exact start index old
        · exact new ▸ Array.getElem_mem (Nat.lt_min.mp inside).1
      · exact start
    · simp [throw, throwThe, MonadExcept.throw, MonadExceptOf.throw] at found

/-- Each validator that a balance-weighted selection draws is one of its candidates. -/
theorem mem_of_computeBalanceWeightedSelection {state : BeaconState preset fork}
    {indices : Array ValidatorIndex} {seed : Bytes32} {size : UInt64} {shuffleIndices : Bool}
    {result : Vector ValidatorIndex size.toNat}
    (computed :
      computeBalanceWeightedSelection state indices seed size shuffleIndices = .ok result) :
    ∀ index ∈ result.toList, index ∈ indices := by
  unfold computeBalanceWeightedSelection at computed
  by_cases empty : indices.size = 0
  · simp [empty, bind, Except.bind, throw, throwThe, MonadExcept.throw,
      MonadExceptOf.throw] at computed
  by_cases fits : indices.size < 2 ^ 64
  · simp only [empty, fits, ↓reduceIte, bind, Except.bind, pure, Except.pure] at computed
    split at computed
    · cases computed
    split at computed
    · cases computed
    split at computed
    · cases computed
    exact mem_of_balanceWeightedSearch (by simp) computed
  · simp [empty, fits, bind, Except.bind, throw, throwThe, MonadExcept.throw,
      MonadExceptOf.throw] at computed

/-- Each member of the payload committee of a slot is on a beacon committee of the slot. -/
theorem mem_of_computePtc {state : BeaconState preset fork} {slot : Slot}
    {committee : PayloadTimelinessCommittee preset}
    (computed : computePtc state slot = .ok committee) :
    ∃ members, slotCommitteeMembers state slot = .ok members ∧
      ∀ index ∈ committee.toList, index ∈ members := by
  simp only [computePtc, computePtcOf, bind_ok_iff] at computed
  obtain ⟨_, _, ⟨active, shuffled⟩, shuffleOk, members, found, selected⟩ := computed
  refine ⟨members, ?_, mem_of_computeBalanceWeightedSelection selected⟩
  simp only [slotCommitteeMembers, shuffleOk, bind, Except.bind]
  exact found

/-- With the seed and shuffle of its epoch, the payload timeliness committee draws from one slice.

The slice runs from `L * (s mod P) / P` up to, not including, `L * (s mod P + 1) / P`.

Here `L` is the number of active validators, `s` the slot and `P` the number of slots of an epoch.
-/
theorem computePtc_eq_slice {state : BeaconState preset fork} {slot : Slot} {epochSeed : Bytes32}
    {active : Array ValidatorIndex} {shuffled : Array UInt64}
    -- The seed of the epoch of the slot for this duty is `epochSeed`.
    (seedOk : getSeed state (computeEpochAtSlot preset slot) DOMAIN_PTC_ATTESTER = .ok epochSeed)
    -- The shuffle of the epoch of the slot gives the active validators and their positions.
    (shuffleOk : attesterShuffle state (computeEpochAtSlot preset slot) = .ok (active, shuffled))
    -- The number of active validators times the count of committees of the epoch is below `2^64`.
    (fits : active.size * ((getCommitteeCountPerSlot state (computeEpochAtSlot preset slot)).toNat *
      preset.SLOTS_PER_EPOCH.toNat) < 2 ^ 64) :
    -- The committee is the weighted selection, without a shuffle, over the slice.
    computePtc state slot = computeBalanceWeightedSelection state
      ((((List.range active.size).map fun place =>
          active.getD (shuffled.getD place 0).toNat 0).drop
        (active.size * (slot.toNat % preset.SLOTS_PER_EPOCH.toNat) /
          preset.SLOTS_PER_EPOCH.toNat)).take
        (active.size * (slot.toNat % preset.SLOTS_PER_EPOCH.toNat + 1) /
            preset.SLOTS_PER_EPOCH.toNat -
          active.size * (slot.toNat % preset.SLOTS_PER_EPOCH.toNat) /
            preset.SLOTS_PER_EPOCH.toNat)).toArray
      (Cryptography.Hash.Sha256.hash32 ⟨epochSeed.toArray ++ (ByteOrder.toLE 8 slot.toNat).toArray⟩)
      preset.PTC_SIZE false := by
  have members := slotCommitteeMembers_eq_slice shuffleOk fits
  simp only [slotCommitteeMembers, shuffleOk, bind, Except.bind] at members
  simp only [computePtc, computePtcOf, seedOk, shuffleOk, members, bind, Except.bind]

/-- Each attester of a committee is a member of it. -/
theorem mem_of_ptcAttesters {committee : PayloadTimelinessCommittee preset}
    {bits : PayloadTimelinessCommitteeBits preset} {index : ValidatorIndex}
    (member : index ∈ ptcAttesters committee bits) : index ∈ committee.toList := by
  simp only [ptcAttesters, List.mem_filterMap] at member
  obtain ⟨⟨candidate, bit⟩, pair, chosen⟩ := member
  split at chosen
  · cases chosen
    exact (List.of_mem_zip pair).1
  · cases chosen

/-- The indexed form of a vote lists the members of its committee whose bit is set, sorted. -/
theorem getIndexedPayloadAttestation_spec {config : Config} {state : BeaconState preset fork}
    -- The fork is Gloas or later.
    {gloas : .glamsterdam ≤ fork}
    {attestation : PayloadAttestation preset}
    {indexed : IndexedPayloadAttestation preset}
    -- The indexed form of the vote is `indexed`.
    (computed : getIndexedPayloadAttestation config state gloas attestation = .ok indexed) :
    -- The window gives a committee for the slot of the vote.
    ∃ committee, getPtc config state gloas attestation.data.slot = .ok committee ∧
      -- The indices are its members whose bit is set, sorted, with a member twice if set twice.
      indexed.attestingIndices.data.toList =
        (ptcAttesters committee attestation.aggregationBits).mergeSort (· ≤ ·) ∧
      -- The vote stays.
      indexed.data = attestation.data ∧
      -- The signature stays.
      indexed.signature = attestation.signature := by
  simp only [getIndexedPayloadAttestation, bind_ok_iff, pure, Except.pure,
    Except.ok.injEq] at computed
  obtain ⟨committee, found, rfl⟩ := computed
  exact ⟨committee, found, by simp, rfl, rfl⟩

/-- The indices of the indexed form of a vote never decrease, and each is in the committee. -/
theorem getIndexedPayloadAttestation_sorted {config : Config} {state : BeaconState preset fork}
    {gloas : .glamsterdam ≤ fork} {attestation : PayloadAttestation preset}
    {indexed : IndexedPayloadAttestation preset}
    (computed : getIndexedPayloadAttestation config state gloas attestation = .ok indexed) :
    ∃ committee, getPtc config state gloas attestation.data.slot = .ok committee ∧
      indexed.attestingIndices.data.toList.Pairwise (· ≤ ·) ∧
      ∀ index ∈ indexed.attestingIndices.data.toList, index ∈ committee.toList := by
  obtain ⟨committee, found, indices, _, _⟩ := getIndexedPayloadAttestation_spec computed
  refine ⟨committee, found, indices ▸ mergeSort_sorted _, fun index member => ?_⟩
  rw [indices, List.mem_mergeSort] at member
  exact mem_of_ptcAttesters member

/-- A list of indices equals its sort exactly when each index is at most the next. -/
theorem eq_mergeSort_iff_pairwise {indices : List ValidatorIndex} :
    indices = indices.mergeSort (· ≤ ·) ↔ indices.Pairwise (· ≤ ·) := by
  constructor
  · intro sorted
    rw [sorted]
    exact mergeSort_sorted indices
  · intro sorted
    exact (List.mergeSort_of_pairwise (by simpa using sorted)).symm

/-- An indexed vote with no signers, or with signers out of order, is invalid in every state. -/
theorem isValidIndexedPayloadAttestation_eq_false {config : Config} {checks : SignatureChecks}
    {state : BeaconState preset fork} {attestation : IndexedPayloadAttestation preset}
    (malformed : attestation.attestingIndices.data.toList = [] ∨
      ¬attestation.attestingIndices.data.toList.Pairwise (· ≤ ·)) :
    isValidIndexedPayloadAttestation config checks state attestation = .ok false := by
  have guard := malformed.imp id fun unsorted same => unsorted (eq_mergeSort_iff_pairwise.mp same)
  simp only [isValidIndexedPayloadAttestation, ite_eq_left guard]
  rfl

/-- An indexed vote fails with the first of its indices past the registry. -/
theorem isValidIndexedPayloadAttestation_eq_error {config : Config} {checks : SignatureChecks}
    {state : BeaconState preset fork} {attestation : IndexedPayloadAttestation preset}
    {before after : List ValidatorIndex} {index : ValidatorIndex}
    -- The indices are sorted.
    (sorted : attestation.attestingIndices.data.toList.Pairwise (· ≤ ·))
    -- The indices are `before`, then `index`, then `after`.
    (split : attestation.attestingIndices.data.toList = before ++ index :: after)
    -- Each index of `before` names a validator of the registry.
    (named : ∀ earlier ∈ before, earlier.toNat < state.validators.data.size)
    -- The index `index` is past the registry.
    (outside : state.validators.data.size ≤ index.toNat) :
    -- The check fails with `index` out of range.
    isValidIndexedPayloadAttestation config checks state attestation =
      .error (.accessor (.indexOutOfRange index)) := by
  have guard : ¬(attestation.attestingIndices.data.toList = [] ∨
      attestation.attestingIndices.data.toList ≠
        attestation.attestingIndices.data.toList.mergeSort (· ≤ ·)) := by
    rintro (empty | unsorted)
    · simp [split] at empty
    · exact unsorted (eq_mergeSort_iff_pairwise.mpr sorted)
  simp only [isValidIndexedPayloadAttestation, ite_eq_right guard]
  rw [Array.mapM_eq_mapM_toList, List.toList_toArray, split, List.mapM_append]
  -- The keys of the indices before the first one past the registry are read.
  obtain ⟨keys, read⟩ := mapM_exists_ok (xs := before) (f := fun index =>
      liftAccessor (getValidator state index) >>= fun validator => pure validator.pubkey)
    fun earlier member => by
      simp [getValidator, Array.getElem?_eq_getElem (named earlier member), liftAccessor,
        Except.mapError, bind, Except.bind, pure, Except.pure]
  rw [read]
  simp [List.mapM_cons, getValidator, Array.getElem?_eq_none outside, liftAccessor,
    Except.mapError, bind, Except.bind, Functor.map, Except.map]

/-- The keys of a list of indices are read exactly when each index names a validator. -/
theorem mapM_getValidator_pubkey_eq_ok_iff {state : BeaconState preset fork}
    {indices : List ValidatorIndex} {keys : List Cryptography.Bls.BLSPubkey} :
    -- The public keys of the indices read as `keys`.
    indices.mapM (fun index =>
        liftAccessor (getValidator state index) >>= fun validator => pure validator.pubkey) =
        .ok keys ↔
      -- Each index names a validator of the registry.
      (∀ index ∈ indices, index.toNat < state.validators.data.size) ∧
        -- The keys are the public keys of those validators, in order.
        keys = indices.filterMap fun index =>
          (state.validators.data[index.toNat]?).map (·.pubkey) := by
  induction indices generalizing keys with
  | nil => simp [pure, Except.pure, eq_comm]
  | cons first rest ih =>
    rw [mapM_cons_ok]
    by_cases inside : first.toNat < state.validators.data.size
    · -- The first key is read, so the rest decides.
      have head : (liftAccessor (getValidator state first) >>= fun validator =>
          pure validator.pubkey : Except TransitionError _) =
          .ok state.validators.data[first.toNat].pubkey := by
        simp [getValidator, inside, liftAccessor, Except.mapError, bind, Except.bind, pure,
          Except.pure]
      simp only [head, Except.ok.injEq, ih, List.forall_mem_cons, inside, true_and,
        List.filterMap_cons, Array.getElem?_eq_getElem inside, Option.map_some]
      constructor
      · rintro ⟨_, _, rfl, ⟨all, rfl⟩, rfl⟩
        exact ⟨all, rfl⟩
      · rintro ⟨all, rfl⟩
        exact ⟨_, _, rfl, ⟨all, rfl⟩, rfl⟩
    · -- The first key is missing, so the read fails.
      have head : (liftAccessor (getValidator state first) >>= fun validator =>
          pure validator.pubkey : Except TransitionError _) =
          .error (.accessor (.indexOutOfRange first)) := by
        simp [getValidator, Array.getElem?_eq_none (Nat.le_of_not_lt inside), liftAccessor,
          Except.mapError, bind, Except.bind]
      simp [head, inside]

/-- An indexed vote is valid exactly when its sorted signers have keys that verify its signature. -/
theorem isValidIndexedPayloadAttestation_eq_ok_true_iff {config : Config}
    {checks : SignatureChecks} {state : BeaconState preset fork}
    {attestation : IndexedPayloadAttestation preset} :
    -- The check accepts the indexed vote.
    isValidIndexedPayloadAttestation config checks state attestation = .ok true ↔
      -- The indices are nonempty.
      attestation.attestingIndices.data.toList ≠ [] ∧
        -- The indices are sorted.
        attestation.attestingIndices.data.toList.Pairwise (· ≤ ·) ∧
        -- Each index names a validator of the registry.
        (∀ index ∈ attestation.attestingIndices.data.toList,
          index.toNat < state.validators.data.size) ∧
        -- The domain of the committee at the epoch of the vote is computed.
        ∃ domain root, getDomain config state DOMAIN_PTC_ATTESTER
            (some (computeEpochAtSlot preset attestation.data.slot)) = .ok domain ∧
          -- The signing root of the vote under that domain is computed.
          computeSigningRoot attestation.data domain = .ok root ∧
          -- The aggregate check accepts the indices' public keys in order, the root and signature.
          checks.fastAggregateVerify
            (attestation.attestingIndices.data.toList.filterMap fun index =>
              (state.validators.data[index.toNat]?).map (·.pubkey)).toArray
            (bytesOfVector root) attestation.signature = true := by
  by_cases guard : attestation.attestingIndices.data.toList = [] ∨
      attestation.attestingIndices.data.toList ≠
        attestation.attestingIndices.data.toList.mergeSort (· ≤ ·)
  · -- Indices that are empty or out of order give `false`.
    have malformed := guard.imp id fun unsorted sorted =>
      unsorted (eq_mergeSort_iff_pairwise.mpr sorted)
    rw [isValidIndexedPayloadAttestation_eq_false malformed]
    simp only [Except.ok.injEq, Bool.false_eq_true, false_iff]
    rintro ⟨nonempty, sorted, -⟩
    exact malformed.elim nonempty (· sorted)
  · have nonempty : attestation.attestingIndices.data.toList ≠ [] := fun empty =>
      guard (.inl empty)
    have sorted := eq_mergeSort_iff_pairwise.mp (Classical.not_not.mp fun unsorted =>
      guard (.inr unsorted))
    simp only [isValidIndexedPayloadAttestation, ite_eq_right guard]
    simp only [Array.mapM_eq_mapM_toList, ne_eq, nonempty, not_false_eq_true, sorted, true_and]
    cases read : attestation.attestingIndices.data.toList.mapM (fun index =>
        liftAccessor (getValidator state index) >>= fun validator => pure validator.pubkey) with
    | error error =>
      -- An index past the registry fails the read of the keys.
      simp only [Functor.map, Except.map, bind, Except.bind, reduceCtorEq, false_iff]
      rintro ⟨all, -⟩
      rw [(mapM_getValidator_pubkey_eq_ok_iff.mpr ⟨all, rfl⟩)] at read
      cases read
    | ok keys =>
      -- With every key read, the domain, the root and the aggregate check decide.
      obtain ⟨all, rfl⟩ := mapM_getValidator_pubkey_eq_ok_iff.mp read
      simp only [Functor.map, Except.map, bind_ok_iff, liftAccessor, liftSsz, mapError_ok_iff,
        pure, Except.pure, Except.ok.injEq]
      simp only [exists_eq_left']
      exact ⟨fun ⟨domain, found, root, rooted, verified⟩ =>
          ⟨all, domain, root, found, rooted, verified⟩,
        fun ⟨_, domain, root, found, rooted, verified⟩ => ⟨domain, found, root, rooted, verified⟩⟩

/-- An accepted indexed vote has the call that its check made. -/
theorem isValidIndexedPayloadAttestation_call {config : Config} {checks : SignatureChecks}
    {state : BeaconState preset fork} {attestation : IndexedPayloadAttestation preset}
    -- The check accepts the indexed vote.
    (valid : isValidIndexedPayloadAttestation config checks state attestation = .ok true) :
    -- The public keys of the signers of the vote read as the check reads them.
    ∃ keys domain root,
      (attestation.attestingIndices.data.toList.toArray.mapM fun index => do
          return (← liftAccessor (getValidator state index)).pubkey) = .ok keys ∧
        -- The domain of the committee at the epoch of the vote is computed.
        getDomain config state DOMAIN_PTC_ATTESTER
            (some (computeEpochAtSlot preset attestation.data.slot)) = .ok domain ∧
        -- The signing root of the vote under that domain is computed.
        computeSigningRoot attestation.data domain = .ok root ∧
        -- The aggregate check accepts those keys on that root and the signature.
        checks.fastAggregateVerify keys (bytesOfVector root) attestation.signature = true := by
  obtain ⟨-, -, inside, domain, root, domainOk, rootOk, verified⟩ :=
    isValidIndexedPayloadAttestation_eq_ok_true_iff.mp valid
  -- Each index names a validator, so the keys are read.
  refine ⟨_, domain, root, ?_, domainOk, rootOk, verified⟩
  rw [Array.mapM_eq_mapM_toList, List.toList_toArray,
    mapM_getValidator_pubkey_eq_ok_iff.mpr ⟨inside, rfl⟩]
  rfl

/-- A payload attestation changes nothing in the state. -/
theorem processPayloadAttestation_eq {config : Config} {checks : SignatureChecks}
    {state after : BeaconState preset fork} {gloas : .glamsterdam ≤ fork}
    {attestation : PayloadAttestation preset}
    (computed : processPayloadAttestation config checks state gloas attestation = .ok after) :
    after = state := by
  simp only [processPayloadAttestation, bind_ok_iff, pure, Except.pure,
    Except.ok.injEq] at computed
  obtain ⟨_, _, _, _, _, _, _, _, _, _, same⟩ := computed
  exact same.symm

/-- A slot computed at a position is in the first epoch plus the position over the epoch length.

The epoch length must be positive. -/
theorem computeEpochAtSlot_ptcWindowSlot_eq_add {epoch : Epoch} {position : Nat} {slot : Slot}
    (positive : 0 < preset.SLOTS_PER_EPOCH.toNat)
    (computed : ptcWindowSlot preset epoch position = .ok slot) :
    computeEpochAtSlot preset slot =
      epoch + (position / preset.SLOTS_PER_EPOCH.toNat).toUInt64 := by
  simp only [ptcWindowSlot, liftArith, mapError_ok_iff, bind_ok_iff, addChecked_ok_iff,
    computeStartSlotAtEpoch, mulChecked_ok_iff] at computed
  obtain ⟨later, ⟨fits, laterNat⟩, start, ⟨_, startNat⟩, _, slotNat⟩ := computed
  have rest := Nat.mod_lt position positive
  have smallRest : position % preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64 :=
    Nat.lt_trans rest preset.SLOTS_PER_EPOCH.toNat_lt
  rw [Nat.toUInt64_eq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt smallRest] at slotNat
  apply UInt64.toNat_inj.mp
  rw [computeEpochAtSlot, UInt64.toNat_div, slotNat, startNat, Nat.add_comm,
    Nat.add_mul_div_right _ _ positive, Nat.div_eq_of_lt rest, Nat.zero_add, laterNat,
    toNat_add_of_lt fits]

/-- A position of the window within its first epoch names a slot of that epoch. -/
theorem computeEpochAtSlot_ptcWindowSlot {epoch : Epoch} {position : Nat} {slot : Slot}
    (first : position < preset.SLOTS_PER_EPOCH.toNat)
    (computed : ptcWindowSlot preset epoch position = .ok slot) :
    computeEpochAtSlot preset slot = epoch := by
  rw [computeEpochAtSlot_ptcWindowSlot_eq_add (Nat.lt_of_le_of_lt (Nat.zero_le _) first)
    computed, Nat.div_eq_of_lt first]
  exact UInt64.add_zero epoch

/-- Moving the window computes each new committee as the committee of its slot. -/
theorem processPtcWindow_eq (state : BeaconState preset fork)
    -- The fork is Gloas or later.
    (gloas : .glamsterdam ≤ fork) :
    -- Moving the window gives the result or the error of these steps.
    processPtcWindow state gloas = (do
      -- The new epoch is the epoch after the seed lookahead, or the step fails on an overflow.
      let nextEpoch ← liftArith do
        let epoch ← addChecked (← addChecked (getCurrentEpoch state) preset.MIN_SEED_LOOKAHEAD) 1
        -- The slot after the last slot of that epoch must be a 64-bit slot too.
        let _ ← epochSlots preset epoch
        return epoch
      -- Each slot of the new epoch gets the committee of its slot.
      let fresh ← (Vector.range preset.SLOTS_PER_EPOCH.toNat).mapM fun offset => do
        computePtc state (← ptcWindowSlot preset nextEpoch offset)
      -- The window shifts by one epoch, with those committees at its end.
      return { state with
        ptcWindow := fun _ => (state.ptcWindow gloas).shift fresh
          (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)) }) := by
  unfold processPtcWindow
  simp only [bind, Except.bind]
  split
  · rfl
  rename_i nextEpoch _
  rw [vector_mapM_congr (g := fun offset => do
      computePtc state (← ptcWindowSlot preset nextEpoch offset))]
  · rfl
  intro offset inRange
  simp only [Vector.getElem_range, bind, Except.bind]
  split
  · rfl
  rename_i slot computed
  -- The slot is in the new epoch, so its committee reads the seeds and shuffle of that epoch.
  have epoch := computeEpochAtSlot_ptcWindowSlot (by omega) computed
  cases seedOk : getSeed state nextEpoch DOMAIN_PTC_ATTESTER <;>
    cases shuffleOk : attesterShuffle state nextEpoch <;>
    simp [computePtc, epoch, seedOk, shuffleOk, bind, Except.bind, pure, Except.pure]

/-- Moving the window shifts each committee back by one epoch and computes the new last epoch. -/
theorem processPtcWindow_spec {state after : BeaconState preset fork}
    -- The fork is Gloas or later.
    {gloas : .glamsterdam ≤ fork}
    -- Moving the window takes `state` to `after`.
    (computed : processPtcWindow state gloas = .ok after) :
    -- Each position before the last epoch holds what the old window held one epoch later.
    (∀ (position : Nat) (kept : position + preset.SLOTS_PER_EPOCH.toNat <
        (preset.MIN_SEED_LOOKAHEAD.toNat + 2) * preset.SLOTS_PER_EPOCH.toNat),
      (after.ptcWindow gloas)[position] =
        (state.ptcWindow gloas)[position + preset.SLOTS_PER_EPOCH.toNat]) ∧
    -- The epoch after the lookahead is `nextEpoch`.
    ∃ nextEpoch : Epoch,
      nextEpoch.toNat = (getCurrentEpoch state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat + 1 ∧
      -- Each position of the last epoch of the window holds the computed committee of its slot.
      ∀ (position : Nat) (inRange : position <
          (preset.MIN_SEED_LOOKAHEAD.toNat + 2) * preset.SLOTS_PER_EPOCH.toNat),
        (preset.MIN_SEED_LOOKAHEAD.toNat + 2) * preset.SLOTS_PER_EPOCH.toNat ≤
          position + preset.SLOTS_PER_EPOCH.toNat →
        ∃ slot, ptcWindowSlot preset nextEpoch (position + preset.SLOTS_PER_EPOCH.toNat -
            (preset.MIN_SEED_LOOKAHEAD.toNat + 2) * preset.SLOTS_PER_EPOCH.toNat) = .ok slot ∧
          computePtc state slot = .ok (after.ptcWindow gloas)[position] := by
  rw [processPtcWindow_eq] at computed
  simp only [bind_ok_iff, liftArith, mapError_ok_iff, addChecked_ok_iff,
    pure, Except.pure, Except.ok.injEq] at computed
  obtain ⟨nextEpoch, ⟨lookahead, ⟨_, first⟩, epoch, ⟨_, second⟩, _, _, epochEq⟩,
    fresh, freshOk, rfl⟩ := computed
  subst epoch
  have one : (1 : UInt64).toNat = 1 := rfl
  refine ⟨fun position kept => ?_, nextEpoch, by omega, fun position inRange last => ?_⟩
  · show (RootedVector.shift _ fresh _).elements[position] = _
    rw [RootedVector.elements_shift, RootedVector.getElem_shiftElements _ _ _ _ (by omega),
      dite_eq_left kept]
    rfl
  · have offsetLt : position + preset.SLOTS_PER_EPOCH.toNat -
        (preset.MIN_SEED_LOOKAHEAD.toNat + 2) * preset.SLOTS_PER_EPOCH.toNat <
        preset.SLOTS_PER_EPOCH.toNat := by
      have := Nat.le_mul_of_pos_left preset.SLOTS_PER_EPOCH.toNat
        (Nat.succ_pos (preset.MIN_SEED_LOOKAHEAD.toNat + 1))
      omega
    have entry := vector_mapM_ok_getElem freshOk _ offsetLt
    simp only [Vector.getElem_range, bind_ok_iff] at entry
    obtain ⟨slot, slotOk, ptc⟩ := entry
    refine ⟨slot, slotOk, ?_⟩
    show _ = Except.ok (RootedVector.shift _ fresh _).elements[position]
    rw [RootedVector.elements_shift, RootedVector.getElem_shiftElements _ _ _ _ inRange,
      dite_eq_right (by omega)]
    exact ptc

/-- Moving the window fails with an overflow when the slot after the drawn epoch reaches `2^64`. -/
theorem processPtcWindow_eq_overflow {state : BeaconState preset fork}
    {gloas : .glamsterdam ≤ fork}
    -- The slot after the epoch that the step draws is `2^64` or more.
    (endOverflows : 2 ^ 64 ≤ ((getCurrentEpoch state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat + 2) *
      preset.SLOTS_PER_EPOCH.toNat) :
    -- Then the step fails with an overflow, before it reads a seed.
    processPtcWindow state gloas = .error (.arith .overflow) := by
  have one : (1 : UInt64).toNat = 1 := rfl
  rw [processPtcWindow_eq]
  -- Each checked step of the drawn epoch and its slots fails with an overflow or passes on.
  by_cases first : (getCurrentEpoch state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat < 2 ^ 64
  · have firstNat := toNat_add_of_lt first
    by_cases second : (getCurrentEpoch state + preset.MIN_SEED_LOOKAHEAD).toNat +
        (1 : UInt64).toNat < 2 ^ 64
    · have secondNat := toNat_add_of_lt second
      by_cases start : (getCurrentEpoch state + preset.MIN_SEED_LOOKAHEAD + 1).toNat *
          preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64
      · have startNat : ((getCurrentEpoch state + preset.MIN_SEED_LOOKAHEAD + 1) *
            preset.SLOTS_PER_EPOCH).toNat = (getCurrentEpoch state + preset.MIN_SEED_LOOKAHEAD +
            1).toNat * preset.SLOTS_PER_EPOCH.toNat := by
          rw [UInt64.toNat_mul, Nat.mod_eq_of_lt start]
        -- The last check, of the slot after the epoch, fails.
        have last : ¬((getCurrentEpoch state + preset.MIN_SEED_LOOKAHEAD + 1) *
            preset.SLOTS_PER_EPOCH).toNat + preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64 := by
          rw [startNat, secondNat, firstNat, one]
          simp only [Nat.add_mul, Nat.one_mul] at endOverflows ⊢
          omega
        simp only [liftArith, epochSlots, computeStartSlotAtEpoch, addChecked_of_lt first,
          addChecked_of_lt second, mulChecked_of_lt start, bind, Except.bind]
        simp only [addChecked, last, ↓reduceIte, Except.mapError]
      · simp only [liftArith, epochSlots, computeStartSlotAtEpoch, addChecked_of_lt first,
          addChecked_of_lt second, bind, Except.bind]
        simp only [mulChecked, start, ↓reduceIte, Except.mapError]
    · simp only [liftArith, addChecked_of_lt first, bind, Except.bind]
      simp only [addChecked, second, ↓reduceIte, Except.mapError]
  · simp only [liftArith, addChecked, first, ↓reduceIte, bind, Except.bind, Except.mapError]

/-- The position in the window of a slot of the current epoch or of the lookahead. -/
theorem ptcWindowPosition_of_le {config : Config} {state : BeaconState preset fork}
    -- An epoch has a slot at least.
    {slot : Slot} (positive : 0 < preset.SLOTS_PER_EPOCH.toNat)
    -- The epoch of the slot is from the Gloas fork epoch on.
    (forkEpoch : config.GLOAS_FORK_EPOCH ≤ computeEpochAtSlot preset slot)
    -- The epoch of the slot is the current epoch or later.
    (current : getCurrentEpoch state ≤ computeEpochAtSlot preset slot)
    -- The epoch of the slot is at most the last epoch of the lookahead.
    (lookahead : (computeEpochAtSlot preset slot).toNat ≤
      (getCurrentEpoch state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat)
    -- The last epoch of the lookahead fits in 64 bits.
    (fits : (getCurrentEpoch state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat < 2 ^ 64)
    -- The length of the window fits in 64 bits.
    (windowFits :
      (preset.MIN_SEED_LOOKAHEAD.toNat + 2) * preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64) :
    -- The slot has a position in the window.
    ∃ position, ptcWindowPosition config state slot = .ok position ∧
      -- The position counts the slots from the previous epoch to that of the slot, plus its offset.
      position.toNat = ((computeEpochAtSlot preset slot).toNat - (getCurrentEpoch state).toNat
        + 1) * preset.SLOTS_PER_EPOCH.toNat + slot.toNat % preset.SLOTS_PER_EPOCH.toNat := by
  have currentNat := UInt64.le_iff_toNat_le.mp current
  have remainder : (slot % preset.SLOTS_PER_EPOCH).toNat < preset.SLOTS_PER_EPOCH.toNat := by
    rw [UInt64.toNat_mod]
    exact Nat.mod_lt _ positive
  have last : (getCurrentEpoch state + preset.MIN_SEED_LOOKAHEAD).toNat =
      (getCurrentEpoch state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat :=
    toNat_add_of_lt fits
  have difference : (computeEpochAtSlot preset slot - getCurrentEpoch state).toNat =
      (computeEpochAtSlot preset slot).toNat - (getCurrentEpoch state).toNat :=
    UInt64.toNat_sub_of_le _ _ current
  have spread : ((computeEpochAtSlot preset slot).toNat - (getCurrentEpoch state).toNat + 1) *
      preset.SLOTS_PER_EPOCH.toNat + preset.SLOTS_PER_EPOCH.toNat ≤
      (preset.MIN_SEED_LOOKAHEAD.toNat + 2) * preset.SLOTS_PER_EPOCH.toNat := by
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ (by omega)
  have mulFits : ((computeEpochAtSlot preset slot).toNat - (getCurrentEpoch state).toNat + 1) *
      preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64 := by omega
  have oneFits : (computeEpochAtSlot preset slot).toNat - (getCurrentEpoch state).toNat + 1 <
      2 ^ 64 := Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right _ positive) mulFits
  have oneOk :
      (computeEpochAtSlot preset slot - getCurrentEpoch state).toNat + (1 : UInt64).toNat <
        2 ^ 64 := by
    rw [difference, show (1 : UInt64).toNat = 1 from rfl]
    exact oneFits
  obtain ⟨plusOne, plusOneOk⟩ : ∃ value, addChecked
      (computeEpochAtSlot preset slot - getCurrentEpoch state) 1 = .ok value :=
    ⟨_, by simp only [addChecked, oneOk, ↓reduceIte]; rfl⟩
  have plusOneNat := (addChecked_ok_iff.mp plusOneOk).2
  rw [difference, show (1 : UInt64).toNat = 1 from rfl] at plusOneNat
  have offsetFits : plusOne.toNat * preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64 := by
    rw [plusOneNat]
    exact mulFits
  obtain ⟨offset, offsetOk⟩ : ∃ value, mulChecked plusOne preset.SLOTS_PER_EPOCH = .ok value :=
    ⟨_, by simp only [mulChecked, offsetFits, ↓reduceIte]; rfl⟩
  have offsetNat := (mulChecked_ok_iff.mp offsetOk).2
  rw [plusOneNat] at offsetNat
  have positionFits : offset.toNat + (slot % preset.SLOTS_PER_EPOCH).toNat < 2 ^ 64 := by
    rw [offsetNat]
    omega
  obtain ⟨position, positionOk⟩ : ∃ value,
      addChecked offset (slot % preset.SLOTS_PER_EPOCH) = .ok value :=
    ⟨_, by simp only [addChecked, positionFits, ↓reduceIte]; rfl⟩
  have positionNat := (addChecked_ok_iff.mp positionOk).2
  rw [offsetNat, UInt64.toNat_mod] at positionNat
  refine ⟨position, ?_, positionNat⟩
  have notBefore : ¬computeEpochAtSlot preset slot < getCurrentEpoch state :=
    fun before => absurd (UInt64.lt_iff_toNat_lt.mp before) (by omega)
  have within : computeEpochAtSlot preset slot ≤
      getCurrentEpoch state + preset.MIN_SEED_LOOKAHEAD := by
    rw [UInt64.le_iff_toNat_le, last]
    exact lookahead
  have lastOk : addChecked (getCurrentEpoch state) preset.MIN_SEED_LOOKAHEAD =
      .ok (getCurrentEpoch state + preset.MIN_SEED_LOOKAHEAD) :=
    addChecked_ok_iff.mpr ⟨fits, last⟩
  simp [ptcWindowPosition, forkEpoch, notBefore, liftArith, lastOk, within, plusOneOk,
    offsetOk, positionOk, bind, Except.bind, Except.mapError]

/-- The window has a position for a slot from the fork, from the epoch before the state's on. -/
theorem ptcWindowPosition_ok_of {config : Config} {state : BeaconState preset fork}
    -- An epoch has a slot at least.
    {slot : Slot} (positive : 0 < preset.SLOTS_PER_EPOCH.toNat)
    -- The last epoch of the seed lookahead fits in 64 bits.
    (fits : (getCurrentEpoch state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat < 2 ^ 64)
    -- The length of the window fits in 64 bits.
    (windowFits :
      (preset.MIN_SEED_LOOKAHEAD.toNat + 2) * preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64)
    -- The epoch of the slot is from the Gloas fork epoch on.
    (forkLe : config.GLOAS_FORK_EPOCH ≤ computeEpochAtSlot preset slot)
    -- The epoch of the slot is the epoch before the current one or later.
    (recent : (getCurrentEpoch state).toNat ≤ (computeEpochAtSlot preset slot).toNat + 1)
    -- The epoch of the slot is at most the last epoch of the lookahead.
    (lookahead : (computeEpochAtSlot preset slot).toNat ≤
      (getCurrentEpoch state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat) :
    -- The slot has a position in the window.
    ∃ position, ptcWindowPosition config state slot = .ok position ∧
      -- The position is inside the window.
      position.toNat < (preset.MIN_SEED_LOOKAHEAD.toNat + 2) * preset.SLOTS_PER_EPOCH.toNat := by
  have remainder := Nat.mod_lt slot.toNat positive
  by_cases lt : computeEpochAtSlot preset slot < getCurrentEpoch state
  · -- The epoch just before that of the state.
    have ltNat := UInt64.lt_iff_toNat_lt.mp lt
    have next : computeEpochAtSlot preset slot + 1 = getCurrentEpoch state := by
      apply UInt64.toNat_inj.mp
      rw [Uint64.toNat_add_of_lt (by simp; omega)]
      simp
      omega
    refine ⟨slot % preset.SLOTS_PER_EPOCH, ?_, ?_⟩
    · simp only [ptcWindowPosition, forkLe, lt, next]
      rfl
    · rw [UInt64.toNat_mod, Nat.succ_mul]
      omega
  · -- The epoch of the state or one of its lookahead.
    have current : getCurrentEpoch state ≤ computeEpochAtSlot preset slot := UInt64.not_lt.mp lt
    obtain ⟨position, positionOk, positionNat⟩ :=
      ptcWindowPosition_of_le (state := state) positive forkLe current lookahead fits windowFits
    refine ⟨position, positionOk, ?_⟩
    have currentNat := UInt64.le_iff_toNat_le.mp current
    have spread : ((computeEpochAtSlot preset slot).toNat - (getCurrentEpoch state).toNat + 1) *
        preset.SLOTS_PER_EPOCH.toNat + preset.SLOTS_PER_EPOCH.toNat ≤
        (preset.MIN_SEED_LOOKAHEAD.toNat + 2) * preset.SLOTS_PER_EPOCH.toNat := by
      rw [← Nat.succ_mul]
      exact Nat.mul_le_mul_right _ (by omega)
    omega

/-- The window holds a committee for each slot of an epoch that it covers. -/
theorem getPtc_exists {config : Config} {state : BeaconState preset fork}
    -- The fork is Gloas or later.
    (gloas : .glamsterdam ≤ fork)
    -- An epoch has a slot at least.
    {slot : Slot} (positive : 0 < preset.SLOTS_PER_EPOCH.toNat)
    -- The last epoch of the seed lookahead fits in 64 bits.
    (fits : (getCurrentEpoch state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat < 2 ^ 64)
    -- The length of the window fits in 64 bits.
    (windowFits :
      (preset.MIN_SEED_LOOKAHEAD.toNat + 2) * preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64)
    -- The epoch of the slot is from the Gloas fork epoch on.
    (forkLe : config.GLOAS_FORK_EPOCH ≤ computeEpochAtSlot preset slot)
    -- The epoch of the slot is the epoch before the current one or later.
    (recent : (getCurrentEpoch state).toNat ≤ (computeEpochAtSlot preset slot).toNat + 1)
    -- The epoch of the slot is at most the last epoch of the lookahead.
    (lookahead : (computeEpochAtSlot preset slot).toNat ≤
      (getCurrentEpoch state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat) :
    -- The window gives a committee for the slot.
    ∃ committee, getPtc config state gloas slot = .ok committee := by
  obtain ⟨position, positionOk, positionLt⟩ :=
    ptcWindowPosition_ok_of positive fits windowFits forkLe recent lookahead
  refine ⟨(state.ptcWindow gloas).elements[position.toNat], ?_⟩
  simp only [getPtc, positionOk, bind, Except.bind, Vector.getElem?_eq_getElem positionLt]
  rfl

/-- The position of a slot in the window, by the epoch of the slot. -/
theorem ptcWindowPosition_sound {config : Config} {state : BeaconState preset fork} {slot : Slot}
    -- The slot has the position `position` in the window.
    {position : UInt64} (computed : ptcWindowPosition config state slot = .ok position) :
    -- The epoch of the slot is from the Gloas fork epoch on.
    config.GLOAS_FORK_EPOCH ≤ computeEpochAtSlot preset slot ∧
      -- For the previous epoch, the position is the index of the slot in its epoch.
      ((computeEpochAtSlot preset slot).toNat + 1 = (getCurrentEpoch state).toNat ∧
          position.toNat = slot.toNat % preset.SLOTS_PER_EPOCH.toNat ∨
        -- Otherwise the epoch of the slot is the current one or later.
        (getCurrentEpoch state).toNat ≤ (computeEpochAtSlot preset slot).toNat ∧
          -- The epoch of the slot is then at most the last epoch of the lookahead.
          (computeEpochAtSlot preset slot).toNat ≤
            (getCurrentEpoch state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat ∧
          -- That last epoch of the lookahead fits in 64 bits.
          (getCurrentEpoch state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat < 2 ^ 64 ∧
          -- The position adds one epoch of slots for each epoch after the previous one.
          position.toNat = ((computeEpochAtSlot preset slot).toNat -
            (getCurrentEpoch state).toNat + 1) * preset.SLOTS_PER_EPOCH.toNat +
            slot.toNat % preset.SLOTS_PER_EPOCH.toNat) := by
  by_cases forkLe : config.GLOAS_FORK_EPOCH ≤ computeEpochAtSlot preset slot
  case neg =>
    simp [ptcWindowPosition, forkLe, throw, throwThe, MonadExceptOf.throw, bind,
      Except.bind] at computed
  refine ⟨forkLe, ?_⟩
  by_cases lt : computeEpochAtSlot preset slot < getCurrentEpoch state
  · have ltNat := UInt64.lt_iff_toNat_lt.mp lt
    by_cases next : computeEpochAtSlot preset slot + 1 = getCurrentEpoch state
    · simp [ptcWindowPosition, forkLe, lt, next, pure, Except.pure] at computed
      subst computed
      refine .inl ⟨?_, UInt64.toNat_mod _ _⟩
      have := (getCurrentEpoch state).toNat_lt
      rw [← next, Uint64.toNat_add_of_lt (by simp; omega)]
      rfl
    · simp [ptcWindowPosition, forkLe, lt, next, throw, throwThe, MonadExceptOf.throw, bind,
        Except.bind] at computed
  · have current := UInt64.le_iff_toNat_le.mp (UInt64.not_lt.mp lt)
    simp only [ptcWindowPosition, forkLe, lt, liftArith, ↓reduceIte] at computed
    obtain ⟨last, lastOk, computed⟩ := bind_ok_iff.mp computed
    rw [mapError_ok_iff] at lastOk
    split at computed
    case isFalse => simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at computed
    rename_i within
    obtain ⟨offset, offsetOk, computed⟩ := bind_ok_iff.mp computed
    rw [mapError_ok_iff, bind_ok_iff] at offsetOk
    obtain ⟨plusOne, plusOneOk, offsetOk⟩ := offsetOk
    rw [mapError_ok_iff] at computed
    obtain ⟨lastFits, lastNat⟩ := addChecked_ok_iff.mp lastOk
    have withinNat := UInt64.le_iff_toNat_le.mp within
    have plusOneNat := (addChecked_ok_iff.mp plusOneOk).2
    have offsetNat := (mulChecked_ok_iff.mp offsetOk).2
    have positionNat := (addChecked_ok_iff.mp computed).2
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.not_lt.mp lt)] at plusOneNat
    rw [plusOneNat] at offsetNat
    rw [offsetNat, UInt64.toNat_mod] at positionNat
    refine .inr ⟨current, by omega, lastFits, ?_⟩
    rw [positionNat]
    rfl

/-- Two states of one current epoch give a slot the same position in the window. -/
theorem ptcWindowPosition_ok_of_epoch {config : Config} {post : Base.Fork}
    {state : BeaconState preset fork}
    {other : BeaconState preset post} {slot : Slot} {position : UInt64}
    (same : getCurrentEpoch other = getCurrentEpoch state)
    (computed : ptcWindowPosition config other slot = .ok position) :
    ptcWindowPosition config state slot = .ok position := by
  unfold ptcWindowPosition at computed ⊢
  rw [same] at computed
  revert computed
  generalize AccessorError.ptcSlotOutOfRange slot other.slot = one
  generalize AccessorError.ptcSlotOutOfRange slot state.slot = two
  intro computed
  simp only [bind, Except.bind, throw, throwThe, MonadExceptOf.throw, pure, Except.pure]
    at computed ⊢
  split at computed
  case isFalse => cases computed
  rename_i forkLe
  simp only [forkLe, ↓reduceIte] at computed ⊢
  split at computed
  · rename_i lt
    simp only [lt, ↓reduceIte] at computed ⊢
    split at computed
    · rename_i next
      simpa only [next, ↓reduceIte] using computed
    · cases computed
  · rename_i lt
    simp only [lt, ↓reduceIte] at computed ⊢
    split at computed
    · cases computed
    split at computed
    · rename_i within
      simpa only [within, ↓reduceIte] using computed
    · cases computed

/-- A committee that the window gives a slot sits at the position of the slot in the window. -/
theorem getPtc_ok {config : Config} {state : BeaconState preset fork}
    -- The fork is Gloas or later.
    {gloas : .glamsterdam ≤ fork}
    {slot : Slot}
    {committee : PayloadTimelinessCommittee preset}
    -- The window gives the committee `committee` for the slot.
    (computed : getPtc config state gloas slot = .ok committee) :
    -- The slot has a position in the window.
    ∃ position, ptcWindowPosition config state slot = .ok position ∧
      -- The position is inside the window.
      ∃ inside : position.toNat <
          (preset.MIN_SEED_LOOKAHEAD.toNat + 2) * preset.SLOTS_PER_EPOCH.toNat,
        -- The window holds the committee at that position.
        (state.ptcWindow gloas).elements[position.toNat] = committee := by
  unfold getPtc at computed
  obtain ⟨position, positionOk, computed⟩ := bind_ok_iff.mp computed
  refine ⟨position, positionOk, ?_⟩
  split at computed
  · rename_i found
    obtain ⟨inside, found⟩ := Vector.getElem?_eq_some_iff.mp found
    cases computed
    exact ⟨inside, found⟩
  · cases computed

/-- Two states with one current epoch and one window give each slot the same committee. -/
theorem getPtc_ok_of_window {config : Config} {post : Base.Fork} {state : BeaconState preset fork}
    {other : BeaconState preset post} {gloas : .glamsterdam ≤ fork}
    {gloas' : .glamsterdam ≤ post} {slot : Slot} {committee : PayloadTimelinessCommittee preset}
    (same : getCurrentEpoch other = getCurrentEpoch state)
    (window : other.ptcWindow gloas' = state.ptcWindow gloas)
    (computed : getPtc config other gloas' slot = .ok committee) :
    getPtc config state gloas slot = .ok committee := by
  obtain ⟨position, positionOk, inside, found⟩ := getPtc_ok computed
  rw [window] at found
  simp only [getPtc, ptcWindowPosition_ok_of_epoch same positionOk, bind, Except.bind,
    Vector.getElem?_eq_getElem inside, found]
  rfl

/-- Across the shift of the window, a slot that both windows cover keeps its committee. -/
theorem getPtc_ok_of_processPtcWindow {config : Config} {post : Base.Fork}
    {state moved : BeaconState preset fork}
    {other : BeaconState preset post}
    -- The fork of `state` is Gloas or later.
    {gloas : .glamsterdam ≤ fork}
    -- The fork of `other` is Gloas or later.
    {gloas' : .glamsterdam ≤ post}
    {slot : Slot} {committee : PayloadTimelinessCommittee preset}
    -- Moving the window takes `state` to `moved`.
    (move : processPtcWindow state gloas = .ok moved)
    -- The state `other` has the shifted window.
    (window : other.ptcWindow gloas' = moved.ptcWindow gloas)
    -- The state `other` is one epoch after `state`.
    (next : (getCurrentEpoch other).toNat = (getCurrentEpoch state).toNat + 1)
    -- The epoch of the slot is at most the last epoch of the lookahead before the shift.
    (lookahead : (computeEpochAtSlot preset slot).toNat ≤
      (getCurrentEpoch state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat)
    -- That last epoch fits in 64 bits.
    (fits : (getCurrentEpoch state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat < 2 ^ 64)
    -- The length of the window fits in 64 bits.
    (windowFits :
      (preset.MIN_SEED_LOOKAHEAD.toNat + 2) * preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64)
    -- The window of `other` gives the committee `committee` for the slot.
    (computed : getPtc config other gloas' slot = .ok committee) :
    -- The window before the shift gives the same committee for the slot.
    getPtc config state gloas slot = .ok committee := by
  obtain ⟨position, positionOk, inside, found⟩ := getPtc_ok computed
  have positive : 0 < preset.SLOTS_PER_EPOCH.toNat :=
    Nat.pos_of_ne_zero fun zero => by simp [zero] at inside
  obtain ⟨forkLe, recent⟩ := ptcWindowPosition_sound positionOk
  -- In the window before the shift, the slot sits one epoch of slots later.
  have current : getCurrentEpoch state ≤ computeEpochAtSlot preset slot := by
    rw [UInt64.le_iff_toNat_le]
    omega
  obtain ⟨before, beforeOk, beforeNat⟩ :=
    ptcWindowPosition_of_le (state := state) positive forkLe current lookahead fits windowFits
  have shifted : before.toNat = position.toNat + preset.SLOTS_PER_EPOCH.toNat := by
    rcases recent with ⟨_, positionNat⟩ | ⟨_, _, _, positionNat⟩
    · rw [beforeNat, positionNat]
      have : (computeEpochAtSlot preset slot).toNat - (getCurrentEpoch state).toNat = 0 := by
        omega
      rw [this]
      omega
    · rw [beforeNat, positionNat]
      have : (computeEpochAtSlot preset slot).toNat - (getCurrentEpoch state).toNat =
          (computeEpochAtSlot preset slot).toNat - (getCurrentEpoch other).toNat + 1 := by
        omega
      rw [this, Nat.succ_mul]
      omega
  have kept : position.toNat + preset.SLOTS_PER_EPOCH.toNat <
      (preset.MIN_SEED_LOOKAHEAD.toNat + 2) * preset.SLOTS_PER_EPOCH.toNat := by
    rw [← shifted, beforeNat]
    have spread : ((computeEpochAtSlot preset slot).toNat - (getCurrentEpoch state).toNat + 1) *
        preset.SLOTS_PER_EPOCH.toNat + preset.SLOTS_PER_EPOCH.toNat ≤
        (preset.MIN_SEED_LOOKAHEAD.toNat + 2) * preset.SLOTS_PER_EPOCH.toNat := by
      rw [← Nat.succ_mul]
      exact Nat.mul_le_mul_right _ (by omega)
    have := Nat.mod_lt slot.toNat positive
    omega
  have moveSpec := (processPtcWindow_spec move).1 position.toNat kept
  rw [window] at found
  simp only [getPtc, beforeOk, bind, Except.bind]
  rw [Vector.getElem?_eq_getElem (by omega)]
  simp only [shifted]
  rw [← found]
  exact congrArg (fun c => Except.ok c) moveSpec.symm

/-- Across the shift of the window, every slot of a retained epoch reads the same committee. -/
theorem getPtc_eq_of_processPtcWindow {config : Config} {post : Base.Fork}
    {state moved : BeaconState preset fork}
    {other : BeaconState preset post}
    -- The fork of `state` is Gloas or later.
    {gloas : .glamsterdam ≤ fork}
    -- The fork of `other` is Gloas or later.
    {gloas' : .glamsterdam ≤ post}
    {slot : Slot}
    -- Moving the window takes `state` to `moved`.
    (move : processPtcWindow state gloas = .ok moved)
    -- The state `other` has the shifted window.
    (window : other.ptcWindow gloas' = moved.ptcWindow gloas)
    -- The state `other` is one epoch after `state`.
    (next : (getCurrentEpoch other).toNat = (getCurrentEpoch state).toNat + 1)
    -- An epoch has at least one slot.
    (positive : 0 < preset.SLOTS_PER_EPOCH.toNat)
    -- The last epoch of the lookahead before the shift fits in 64 bits.
    (fits : (getCurrentEpoch state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat < 2 ^ 64)
    -- The last epoch of the lookahead after the shift fits in 64 bits.
    (fitsNext : (getCurrentEpoch other).toNat + preset.MIN_SEED_LOOKAHEAD.toNat < 2 ^ 64)
    -- The length of the window fits in 64 bits.
    (windowFits :
      (preset.MIN_SEED_LOOKAHEAD.toNat + 2) * preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64)
    -- The slot is at or after the Gloas fork epoch.
    (forkLe : config.GLOAS_FORK_EPOCH ≤ computeEpochAtSlot preset slot)
    -- The slot is in the current epoch of `state` or later.
    (current : (getCurrentEpoch state).toNat ≤ (computeEpochAtSlot preset slot).toNat)
    -- The slot is at most the last epoch of the lookahead before the shift.
    (lookahead : (computeEpochAtSlot preset slot).toNat ≤
      (getCurrentEpoch state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat) :
    -- Both windows give the slot the same result.
    getPtc config other gloas' slot = getPtc config state gloas slot := by
  obtain ⟨committee, answered⟩ := getPtc_exists gloas' positive fitsNext windowFits
    forkLe (by omega) (by omega)
  rw [answered]
  exact (getPtc_ok_of_processPtcWindow move window next lookahead fits windowFits answered).symm

/-- Across the shift of the window, a slot of the fresh epoch reads its computed committee. -/
theorem getPtc_eq_computePtc_of_processPtcWindow {config : Config} {post : Base.Fork}
    {state moved : BeaconState preset fork}
    {other : BeaconState preset post}
    -- The fork of `state` is Gloas or later.
    {gloas : .glamsterdam ≤ fork}
    -- The fork of `other` is Gloas or later.
    {gloas' : .glamsterdam ≤ post}
    {slot : Slot}
    -- Moving the window takes `state` to `moved`.
    (move : processPtcWindow state gloas = .ok moved)
    -- The state `other` has the shifted window.
    (window : other.ptcWindow gloas' = moved.ptcWindow gloas)
    -- The state `other` is one epoch after `state`.
    (next : (getCurrentEpoch other).toNat = (getCurrentEpoch state).toNat + 1)
    -- An epoch has at least one slot.
    (positive : 0 < preset.SLOTS_PER_EPOCH.toNat)
    -- The last epoch of the lookahead after the shift fits in 64 bits.
    (fitsNext : (getCurrentEpoch other).toNat + preset.MIN_SEED_LOOKAHEAD.toNat < 2 ^ 64)
    -- The length of the window fits in 64 bits.
    (windowFits :
      (preset.MIN_SEED_LOOKAHEAD.toNat + 2) * preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64)
    -- The slot is at or after the Gloas fork epoch.
    (forkLe : config.GLOAS_FORK_EPOCH ≤ computeEpochAtSlot preset slot)
    -- The slot lies in the fresh epoch one past the lookahead before the shift.
    (freshEpoch : (computeEpochAtSlot preset slot).toNat =
      (getCurrentEpoch state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat + 1) :
    -- Reading the shifted window gives the committee computed from `state`.
    getPtc config other gloas' slot = computePtc state slot := by
  obtain ⟨position, positionOk, positionNat⟩ := ptcWindowPosition_of_le
    (state := other) positive forkLe (by rw [UInt64.le_iff_toNat_le]; omega)
    (by omega) fitsNext windowFits
  have spread : (computeEpochAtSlot preset slot).toNat -
      (getCurrentEpoch other).toNat + 1 = preset.MIN_SEED_LOOKAHEAD.toNat + 1 := by
    omega
  rw [spread] at positionNat
  have remainder := Nat.mod_lt slot.toNat positive
  have expand : (preset.MIN_SEED_LOOKAHEAD.toNat + 1) * preset.SLOTS_PER_EPOCH.toNat +
      preset.SLOTS_PER_EPOCH.toNat =
      (preset.MIN_SEED_LOOKAHEAD.toNat + 2) * preset.SLOTS_PER_EPOCH.toNat := by
    simp only [Nat.add_mul, Nat.one_mul]
    omega
  have inRange : position.toNat <
      (preset.MIN_SEED_LOOKAHEAD.toNat + 2) * preset.SLOTS_PER_EPOCH.toNat := by
    omega
  obtain ⟨-, nextEpoch, nextNat, freshSpec⟩ := processPtcWindow_spec move
  obtain ⟨slot', slot'Ok, computeOk⟩ := freshSpec position.toNat inRange (by omega)
  have offset : position.toNat + preset.SLOTS_PER_EPOCH.toNat -
      (preset.MIN_SEED_LOOKAHEAD.toNat + 2) * preset.SLOTS_PER_EPOCH.toNat =
      slot.toNat % preset.SLOTS_PER_EPOCH.toNat := by
    omega
  rw [offset] at slot'Ok
  have slot'Nat : slot'.toNat =
      nextEpoch.toNat * preset.SLOTS_PER_EPOCH.toNat +
        slot.toNat % preset.SLOTS_PER_EPOCH.toNat := by
    have extracted := slot'Ok
    simp only [ptcWindowSlot, liftArith, mapError_ok_iff, bind_ok_iff,
      addChecked_ok_iff, computeStartSlotAtEpoch, mulChecked_ok_iff] at extracted
    obtain ⟨epoch, ⟨-, epochNat⟩, start, ⟨-, startNat⟩, -, named⟩ := extracted
    have small : slot.toNat % preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64 :=
      Nat.lt_trans remainder preset.SLOTS_PER_EPOCH.toNat_lt
    rw [Nat.toUInt64_eq, UInt64.toNat_ofNat', Nat.mod_mod, Nat.mod_eq_of_lt small] at named
    have quotient : (slot.toNat % preset.SLOTS_PER_EPOCH.toNat) /
        preset.SLOTS_PER_EPOCH.toNat = 0 := Nat.div_eq_of_lt remainder
    rw [quotient] at epochNat
    simp only [Nat.toUInt64_eq, UInt64.toNat_ofNat'] at epochNat
    have prodEq : epoch.toNat * preset.SLOTS_PER_EPOCH.toNat =
        nextEpoch.toNat * preset.SLOTS_PER_EPOCH.toNat := by
      rw [epochNat]
      simp
    omega
  have sameSlot : slot' = slot := by
    apply UInt64.toNat_inj.mp
    have epochNat : (computeEpochAtSlot preset slot).toNat =
        slot.toNat / preset.SLOTS_PER_EPOCH.toNat := UInt64.toNat_div _ _
    have decomposed := Nat.div_add_mod' slot.toNat preset.SLOTS_PER_EPOCH.toNat
    have prodEq : nextEpoch.toNat * preset.SLOTS_PER_EPOCH.toNat =
        (computeEpochAtSlot preset slot).toNat * preset.SLOTS_PER_EPOCH.toNat := by
      rw [nextNat, freshEpoch]
    rw [epochNat] at prodEq
    omega
  subst sameSlot
  rw [computeOk]
  simp only [getPtc, positionOk, bind, Except.bind,
    Vector.getElem?_eq_getElem inRange, window]
  rfl

/-- Reading the window refuses any slot earlier than the previous epoch. -/
theorem getPtc_eq_error_of_lt_previousEpoch {config : Config}
    {state : BeaconState preset fork}
    -- The fork is Gloas or later.
    {gloas : .glamsterdam ≤ fork}
    {slot : Slot}
    -- The slot lies at least two epochs before the current epoch.
    (older : (computeEpochAtSlot preset slot).toNat + 1 < (getCurrentEpoch state).toNat) :
    -- Reading the window returns the out-of-range error.
    getPtc config state gloas slot = .error (.ptcSlotOutOfRange slot state.slot) := by
  by_cases forkLe : config.GLOAS_FORK_EPOCH ≤ computeEpochAtSlot preset slot
  · have before : computeEpochAtSlot preset slot < getCurrentEpoch state := by
      rw [UInt64.lt_iff_toNat_lt]
      omega
    have notPrevious : ¬ computeEpochAtSlot preset slot + 1 = getCurrentEpoch state := by
      intro same
      have natEq := congrArg UInt64.toNat same
      have one : (1 : UInt64).toNat = 1 := rfl
      rw [toNat_add_of_lt (by have := (getCurrentEpoch state).toNat_lt; omega)] at natEq
      omega
    simp [getPtc, ptcWindowPosition, forkLe, before, notPrevious, bind, Except.bind,
      throw, throwThe, MonadExceptOf.throw]
  · simp [getPtc, ptcWindowPosition, forkLe, bind, Except.bind,
      throw, throwThe, MonadExceptOf.throw]

/-- Across the shift of the window, a payload vote for a retained slot keeps its indexed form. -/
theorem getIndexedPayloadAttestation_eq_of_processPtcWindow {config : Config} {post : Base.Fork}
    {state moved : BeaconState preset fork}
    {other : BeaconState preset post}
    -- The fork of `state` is Gloas or later.
    {gloas : .glamsterdam ≤ fork}
    -- The fork of `other` is Gloas or later.
    {gloas' : .glamsterdam ≤ post}
    {attestation : PayloadAttestation preset}
    -- Moving the window takes `state` to `moved`.
    (move : processPtcWindow state gloas = .ok moved)
    -- The state `other` has the shifted window.
    (window : other.ptcWindow gloas' = moved.ptcWindow gloas)
    -- The state `other` is one epoch after `state`.
    (next : (getCurrentEpoch other).toNat = (getCurrentEpoch state).toNat + 1)
    -- An epoch has at least one slot.
    (positive : 0 < preset.SLOTS_PER_EPOCH.toNat)
    -- The last epoch of the lookahead before the shift fits in 64 bits.
    (fits : (getCurrentEpoch state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat < 2 ^ 64)
    -- The last epoch of the lookahead after the shift fits in 64 bits.
    (fitsNext : (getCurrentEpoch other).toNat + preset.MIN_SEED_LOOKAHEAD.toNat < 2 ^ 64)
    -- The length of the window fits in 64 bits.
    (windowFits :
      (preset.MIN_SEED_LOOKAHEAD.toNat + 2) * preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64)
    -- The voted slot is at or after the Gloas fork epoch.
    (forkLe : config.GLOAS_FORK_EPOCH ≤ computeEpochAtSlot preset attestation.data.slot)
    -- The voted slot is in the current epoch of `state` or later.
    (current : (getCurrentEpoch state).toNat ≤
      (computeEpochAtSlot preset attestation.data.slot).toNat)
    -- The voted slot is at most the last epoch of the lookahead before the shift.
    (lookahead : (computeEpochAtSlot preset attestation.data.slot).toNat ≤
      (getCurrentEpoch state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat) :
    -- Indexing the vote in `other` gives the same result as in `state`.
    getIndexedPayloadAttestation config other gloas' attestation =
      getIndexedPayloadAttestation config state gloas attestation := by
  simp only [getIndexedPayloadAttestation,
    getPtc_eq_of_processPtcWindow move window next positive fits fitsNext windowFits
      forkLe current lookahead]

/-- A payload vote indexed from the old window is accepted after the shift if it validates. -/
theorem processPayloadAttestation_of_processPtcWindow {config : Config} {post : Base.Fork}
    {checks : SignatureChecks}
    {state moved : BeaconState preset fork}
    {other : BeaconState preset post}
    -- The fork of `state` is Gloas or later.
    {gloas : .glamsterdam ≤ fork}
    -- The fork of `other` is Gloas or later.
    {gloas' : .glamsterdam ≤ post}
    {attestation : PayloadAttestation preset}
    {indexed : IndexedPayloadAttestation preset}
    -- Moving the window takes `state` to `moved`.
    (move : processPtcWindow state gloas = .ok moved)
    -- The state `other` has the shifted window.
    (window : other.ptcWindow gloas' = moved.ptcWindow gloas)
    -- The state `other` is one epoch after `state`.
    (next : (getCurrentEpoch other).toNat = (getCurrentEpoch state).toNat + 1)
    -- An epoch has at least one slot.
    (positive : 0 < preset.SLOTS_PER_EPOCH.toNat)
    -- The last epoch of the lookahead before the shift fits in 64 bits.
    (fits : (getCurrentEpoch state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat < 2 ^ 64)
    -- The last epoch of the lookahead after the shift fits in 64 bits.
    (fitsNext : (getCurrentEpoch other).toNat + preset.MIN_SEED_LOOKAHEAD.toNat < 2 ^ 64)
    -- The length of the window fits in 64 bits.
    (windowFits :
      (preset.MIN_SEED_LOOKAHEAD.toNat + 2) * preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64)
    -- The voted slot is at or after the Gloas fork epoch.
    (forkLe : config.GLOAS_FORK_EPOCH ≤ computeEpochAtSlot preset attestation.data.slot)
    -- The voted slot is in the current epoch of `state` or later.
    (current : (getCurrentEpoch state).toNat ≤
      (computeEpochAtSlot preset attestation.data.slot).toNat)
    -- The voted slot is at most the last epoch of the lookahead before the shift.
    (lookahead : (computeEpochAtSlot preset attestation.data.slot).toNat ≤
      (getCurrentEpoch state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat)
    -- The vote names the parent block root of `other`.
    (parent : attestation.data.beaconBlockRoot = other.latestBlockHeader.parentRoot)
    -- The vote is for the slot right before `other`.
    (slotNext : attestation.data.slot.toNat + 1 = other.slot.toNat)
    -- Indexing the vote in `state` yields `indexed`.
    (indexedOk : getIndexedPayloadAttestation config state gloas attestation = .ok indexed)
    -- The indexed vote passes validation in `other`.
    (valid : isValidIndexedPayloadAttestation config checks other indexed = .ok true) :
    -- Processing the vote in `other` succeeds and leaves `other` unchanged.
    processPayloadAttestation config checks other gloas' attestation = .ok other := by
  have indexedOther : getIndexedPayloadAttestation config other gloas' attestation =
      .ok indexed := by
    rw [getIndexedPayloadAttestation_eq_of_processPtcWindow move window next positive fits
      fitsNext windowFits forkLe current lookahead]
    exact indexedOk
  unfold processPayloadAttestation
  simp only [ensure, ite_eq_left parent, ite_eq_left slotNext, bind, Except.bind]
  rw [show liftAccessor (getIndexedPayloadAttestation config other gloas' attestation) =
      .ok indexed from by simp [liftAccessor, indexedOther, Except.mapError]]
  simp [valid, pure, Except.pure]

/-- Initializing the window computes each committee after the previous epoch as that of its slot.

The committees of an epoch share its two seeds, its shuffle and its count of committees per slot.

Sharing them changes no committee and no error. -/
theorem initializePtcWindow_eq (state : BeaconState preset fork) :
    initializePtcWindow state =
      (RootedVector.ofVector <$> (Vector.range _).mapM fun position => do
        let perEpoch := preset.SLOTS_PER_EPOCH.toNat
        if position < perEpoch then return Vector.replicate _ 0
        computePtc state
          (← ptcWindowSlot preset (getCurrentEpoch state) (position - perEpoch))) := by
  unfold initializePtcWindow
  refine congrArg (RootedVector.ofVector <$> ·) (vector_mapM_congr fun position inRange => ?_)
  simp only [Vector.getElem_range]
  by_cases before : position < preset.SLOTS_PER_EPOCH.toNat
  · simp only [before, ↓reduceIte]
  simp only [before, ↓reduceIte, bind, Except.bind]
  split
  · rfl
  rename_i slot computed
  have positive : 0 < preset.SLOTS_PER_EPOCH.toNat :=
    Nat.pos_of_ne_zero fun zero => by simp [zero] at inRange
  split
  · rename_i shared found
    obtain ⟨_, rfl⟩ := Array.getElem?_eq_some_iff.mp found
    -- The slot is in the epoch of those inputs, so its committee reads the same seeds and shuffle.
    have epoch := computeEpochAtSlot_ptcWindowSlot_eq_add positive computed
    simp only [Array.getElem_map, Array.getElem_range, computePtc, ← epoch]
    cases getSeed state (computeEpochAtSlot preset slot) DOMAIN_PTC_ATTESTER <;>
      cases attesterShuffle state (computeEpochAtSlot preset slot) <;> rfl
  -- The window ends with the last epoch of the lookahead, so every position finds its inputs.
  · rename_i found
    rw [Array.getElem?_eq_none_iff, Array.size_map, Array.size_range,
      ← Nat.not_lt, Nat.div_lt_iff_lt_mul positive] at found
    have sizes : (preset.MIN_SEED_LOOKAHEAD.toNat + 2) * preset.SLOTS_PER_EPOCH.toNat =
        (preset.MIN_SEED_LOOKAHEAD.toNat + 1) * preset.SLOTS_PER_EPOCH.toNat +
          preset.SLOTS_PER_EPOCH.toNat := by
      rw [Nat.add_mul, Nat.add_mul]
      omega
    omega

/-- After the window is initialized, the state reads the computed committee of a slot. -/
theorem getPtc_initializePtcWindow {config : Config} {state : BeaconState preset fork}
    -- The fork is Gloas or later.
    {gloas : .glamsterdam ≤ fork}
    {window : PayloadTimelinessCommitteeWindow preset}
    -- The initialized window is `window`.
    (initialized : initializePtcWindow state = .ok window) {slot : Slot}
    -- An epoch has a slot at least.
    (positive : 0 < preset.SLOTS_PER_EPOCH.toNat)
    -- The epoch of the slot is from the Gloas fork epoch on.
    (forkEpoch : config.GLOAS_FORK_EPOCH ≤ computeEpochAtSlot preset slot)
    -- The epoch of the slot is the current epoch or later.
    (current : getCurrentEpoch state ≤ computeEpochAtSlot preset slot)
    -- The epoch of the slot is at most the last epoch of the lookahead.
    (lookahead : (computeEpochAtSlot preset slot).toNat ≤
      (getCurrentEpoch state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat)
    -- The last epoch of the lookahead fits in 64 bits.
    (fits : (getCurrentEpoch state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat < 2 ^ 64)
    -- The length of the window fits in 64 bits.
    (windowFits :
      (preset.MIN_SEED_LOOKAHEAD.toNat + 2) * preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64) :
    -- The state with that window reads the computed committee of the slot.
    getPtc config { state with ptcWindow := fun _ => window } gloas slot =
      computePtc state slot := by
  -- The window is the vector of computed committees, with its tree.
  rw [initializePtcWindow_eq] at initialized
  obtain ⟨committees, mapped, rfl⟩ := map_ok_iff.mp initialized
  obtain ⟨position, positionOk, positionNat⟩ :=
    ptcWindowPosition_of_le (state := state) positive forkEpoch current lookahead fits windowFits
  -- The names of the epochs and of the slot as natural numbers.
  have epochNat : (computeEpochAtSlot preset slot).toNat =
      slot.toNat / preset.SLOTS_PER_EPOCH.toNat := UInt64.toNat_div _ _
  have currentNat := UInt64.le_iff_toNat_le.mp current
  have spread : ((computeEpochAtSlot preset slot).toNat - (getCurrentEpoch state).toNat + 1) *
      preset.SLOTS_PER_EPOCH.toNat + preset.SLOTS_PER_EPOCH.toNat ≤
      (preset.MIN_SEED_LOOKAHEAD.toNat + 2) * preset.SLOTS_PER_EPOCH.toNat := by
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ (by omega)
  have remainder := Nat.mod_lt slot.toNat positive
  have inRange : position.toNat <
      (preset.MIN_SEED_LOOKAHEAD.toNat + 2) * preset.SLOTS_PER_EPOCH.toNat := by omega
  -- The entry of the window at that position is the computed committee of some slot.
  have entry := vector_mapM_ok_getElem mapped position.toNat inRange
  simp only [Vector.getElem_range] at entry
  split at entry
  · rw [positionNat] at *
    rename_i before
    exact absurd before (by rw [Nat.succ_mul] at *; omega)
  simp only [bind_ok_iff] at entry
  obtain ⟨other, otherOk, computed⟩ := entry
  -- That slot is the slot itself.
  have offsetNat : position.toNat - preset.SLOTS_PER_EPOCH.toNat =
      ((computeEpochAtSlot preset slot).toNat - (getCurrentEpoch state).toNat) *
        preset.SLOTS_PER_EPOCH.toNat + slot.toNat % preset.SLOTS_PER_EPOCH.toNat := by
    rw [positionNat, Nat.succ_mul]
    omega
  have quotient : (position.toNat - preset.SLOTS_PER_EPOCH.toNat) /
      preset.SLOTS_PER_EPOCH.toNat =
      (computeEpochAtSlot preset slot).toNat - (getCurrentEpoch state).toNat := by
    rw [offsetNat, Nat.add_comm, Nat.add_mul_div_right _ _ positive,
      Nat.div_eq_of_lt remainder, Nat.zero_add]
  have rest : (position.toNat - preset.SLOTS_PER_EPOCH.toNat) %
      preset.SLOTS_PER_EPOCH.toNat = slot.toNat % preset.SLOTS_PER_EPOCH.toNat := by
    rw [offsetNat, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_mod]
  simp only [ptcWindowSlot, liftArith, mapError_ok_iff, bind_ok_iff, addChecked_ok_iff,
    computeStartSlotAtEpoch, mulChecked_ok_iff] at otherOk
  obtain ⟨epoch, ⟨_, epochSum⟩, start, ⟨_, startNat⟩, _, otherNat⟩ := otherOk
  have small : (position.toNat - preset.SLOTS_PER_EPOCH.toNat) %
      preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64 := Nat.lt_trans (Nat.mod_lt _ positive) (by
    have := preset.SLOTS_PER_EPOCH.toNat_lt
    omega)
  have smallQuotient : (position.toNat - preset.SLOTS_PER_EPOCH.toNat) /
      preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64 := by
    rw [quotient]
    have := (computeEpochAtSlot preset slot).toNat_lt
    omega
  rw [Nat.toUInt64_eq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt smallQuotient, quotient] at epochSum
  rw [Nat.toUInt64_eq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt small, rest] at otherNat
  have same : other = slot := by
    apply UInt64.toNat_inj.mp
    rw [otherNat, startNat, epochSum, Nat.add_sub_cancel' currentNat, epochNat]
    exact Nat.div_add_mod' _ _
  subst same
  rw [computed]
  have moved : ptcWindowPosition config
      { state with ptcWindow := fun _ => .ofVector committees } other =
      .ok position := positionOk
  simp [getPtc, moved, bind, Except.bind, pure, Except.pure, inRange]

/-- The validators that the search starts from are the first ones it returns. -/
private theorem prefix_of_balanceWeightedSearch {indices : Array ValidatorIndex}
    {balances : Array Gwei} {order : Nat → Nat} {seed : Bytes32} {size : Nat} :
    -- Take a search from the validators `selected`, at draw `i`.
    ∀ {selected : Array ValidatorIndex} {bound : selected.size ≤ size} {i : Nat}
      {random : { random // random = drawHash fork seed i }}
      {result : Vector ValidatorIndex size},
      -- The search returns `result`.
      balanceWeightedSearch preset fork indices balances order seed size selected bound i random =
        .ok result →
      -- The validators `selected` are a prefix of `result`.
      selected.toList <+: result.toList := by
  intro selected bound i random result found
  obtain ⟨left, leftEq⟩ : ∃ left, left = 2 ^ 64 - i := ⟨_, rfl⟩
  induction left using Nat.strongRecOn generalizing selected i random with
  | _ left ih =>
    unfold balanceWeightedSearch at found
    split at found
    · cases found
      exact List.prefix_refl _
    dsimp only at found
    split at found
    case isFalse => cases found
    simp only [bind, Except.bind] at found
    split at found
    · cases found
    split at found
    · refine List.IsPrefix.trans ?_ (ih (2 ^ 64 - (i + 1)) (by omega) found rfl)
      split
      · simp only [Array.toList_push]
        exact List.prefix_append _ _
      · exact List.prefix_refl _
    · simp [throw, throwThe, MonadExcept.throw, MonadExceptOf.throw] at found

/-- When a search for more validators succeeds, a search for fewer draws its first ones. -/
theorem balanceWeightedSearch_take {indices : Array ValidatorIndex} {balances : Array Gwei}
    -- The smaller size is at most the bigger one.
    {order : Nat → Nat} {seed : Bytes32} {small big : Nat} (le : small ≤ big) :
    -- The two searches start from the validators `selected` and the draw `i`.
    ∀ {selected : Array ValidatorIndex} (fewer : selected.size ≤ small)
      (more : selected.size ≤ big) {i : Nat} {random : { random // random = drawHash fork seed i }}
      {result : Vector ValidatorIndex big},
      -- The search for `big` validators returns `result`.
      balanceWeightedSearch preset fork indices balances order seed big selected more i random =
        .ok result →
      -- The search for `small` validators returns the first `small` of them.
      balanceWeightedSearch preset fork indices balances order seed small selected fewer i random =
        .ok ((result.take small).cast (Nat.min_eq_left le)) := by
  intro selected fewer more i random result found
  obtain ⟨left, leftEq⟩ : ∃ left, left = 2 ^ 64 - i := ⟨_, rfl⟩
  induction left using Nat.strongRecOn generalizing selected i random with
  | _ left ih =>
    by_cases full : selected.size = small
    · -- The small search stops here, and the big one returns its validators first.
      obtain ⟨rest, extended⟩ := prefix_of_balanceWeightedSearch found
      rw [balanceWeightedSearch]
      split
      · congr 1
        apply Vector.toList_inj.mp
        simp only [Vector.toList_cast, Vector.toList_take, ← extended, Vector.toList_mk]
        rw [List.take_left' (by simp [full])]
      · contradiction
    · -- Neither search is full, so both make the same draw.
      unfold balanceWeightedSearch at found
      rw [balanceWeightedSearch]
      split at found
      · omega
      split
      · contradiction
      dsimp only at found
      split at found
      case isFalse => cases found
      rename_i inside
      simp only [inside, ↓reduceDIte, bind, Except.bind] at found ⊢
      split at found
      · cases found
      rename_i accepted draw
      split at found
      · rename_i inRange
        simp only [draw, inRange, ↓reduceIte]
        -- The two searches take the same validators, under bounds of different types.
        cases accepted <;> simp only [Bool.false_eq_true, ↓reduceIte] at found ⊢ <;>
          exact ih (2 ^ 64 - (i + 1)) (by omega) _ _ found rfl
      · simp [throw, throwThe, MonadExcept.throw, MonadExceptOf.throw] at found

/-- When a selection of more validators succeeds, a selection of fewer draws its first ones. -/
theorem computeBalanceWeightedSelection_take {state : BeaconState preset fork}
    {indices : Array ValidatorIndex} {seed : Bytes32} {small big : UInt64} {shuffleIndices : Bool}
    (le : small.toNat ≤ big.toNat) {result : Vector ValidatorIndex big.toNat}
    (computed :
      computeBalanceWeightedSelection state indices seed big shuffleIndices = .ok result) :
    computeBalanceWeightedSelection state indices seed small shuffleIndices =
      .ok ((result.take small.toNat).cast (Nat.min_eq_left le)) := by
  unfold computeBalanceWeightedSelection at computed ⊢
  by_cases empty : indices.size = 0
  · simp [empty, bind, Except.bind, throw, throwThe, MonadExcept.throw,
      MonadExceptOf.throw] at computed
  by_cases fits : indices.size < 2 ^ 64
  · simp only [empty, fits, ↓reduceIte, bind, Except.bind, pure, Except.pure] at computed ⊢
    split at computed
    · cases computed
    split at computed
    · cases computed
    rename_i shuffleFree
    split at computed
    · cases computed
    rename_i roundsFree
    -- A shuffled selection that fails for fewer validators fails for more.
    split
    · rename_i guard
      obtain ⟨shuffled, nonzero, large⟩ := guard
      refine absurd ⟨shuffled, fun zero => nonzero ?_, large⟩ shuffleFree
      apply UInt64.toNat_inj.mp
      simp only [zero, UInt64.toNat_zero] at le ⊢
      omega
    split
    · rename_i guard
      obtain ⟨shuffled, nonzero, many⟩ := guard
      refine absurd ⟨shuffled, fun zero => nonzero ?_, many⟩ roundsFree
      apply UInt64.toNat_inj.mp
      simp only [zero, UInt64.toNat_zero] at le ⊢
      omega
    · exact balanceWeightedSearch_take le (Nat.zero_le _) (Nat.zero_le _) computed
  · simp [empty, fits, bind, Except.bind, throw, throwThe, MonadExcept.throw,
      MonadExceptOf.throw] at computed

/-- A search in an order equals the search in turn over its candidates and balances so reordered.

The search reads the order only at a draw number modulo the number of candidates. -/
theorem balanceWeightedSearch_reorder {indices permuted : Array ValidatorIndex}
    {balances weights : Array Gwei} {order : Nat → Nat} {seed : Bytes32} {size : Nat}
    -- There is at least one candidate.
    (nonempty : 0 < indices.size)
    -- The reordered candidates are as many as the candidates.
    (permutedSize : permuted.size = indices.size)
    -- The reordered balances are as many as the candidates.
    (weightsSize : weights.size = indices.size)
    -- At each place, the reordered candidate is the candidate at its position.
    (permutedAt : ∀ place < indices.size, permuted[place]? = indices[order place]?)
    -- At each place, the reordered balance is the balance at its position.
    (weightsAt : ∀ place < indices.size, weights[place]? = balances[order place]?) :
    -- From any selection and any draw, both searches return the same, errors included.
    ∀ {selected : Array ValidatorIndex} {bound : selected.size ≤ size} {i : Nat}
      {random : { random // random = drawHash fork seed i }},
      balanceWeightedSearch preset fork indices balances order seed size selected bound i random =
        balanceWeightedSearch preset fork permuted weights id seed size selected bound i
          random := by
  intro selected bound i random
  obtain ⟨left, leftEq⟩ : ∃ left, left = 2 ^ 64 - i := ⟨_, rfl⟩
  induction left using Nat.strongRecOn generalizing selected i with
  | _ left ih =>
    have place := Nat.mod_lt i nonempty
    -- The position of the place holds a candidate and a balance, as the reordered ones exist.
    have inIndices : order (i % indices.size) < indices.size := by
      have read := permutedAt _ place
      rw [Array.getElem?_eq_getElem (permutedSize ▸ place)] at read
      exact (Array.getElem?_eq_some_iff.mp read.symm).1
    have inBalances : order (i % indices.size) < balances.size := by
      have read := weightsAt _ place
      rw [Array.getElem?_eq_getElem (weightsSize ▸ place)] at read
      exact (Array.getElem?_eq_some_iff.mp read.symm).1
    have samePlace : i % permuted.size = i % indices.size := by rw [permutedSize]
    have candidate := (Array.getElem?_eq_some_iff.mp
      ((permutedAt _ place).trans (Array.getElem?_eq_getElem inIndices))).2
    have weight := (Array.getElem?_eq_some_iff.mp
      ((weightsAt _ place).trans (Array.getElem?_eq_getElem inBalances))).2
    rw [balanceWeightedSearch, balanceWeightedSearch]
    by_cases full : selected.size = size
    · simp only [full, ↓reduceDIte]
    have lhsIn : order (i % indices.size) < min indices.size balances.size :=
      Nat.lt_min.mpr ⟨inIndices, inBalances⟩
    have rhsIn : i % indices.size < min permuted.size weights.size := by
      simp only [permutedSize, weightsSize, Nat.min_self]
      exact place
    simp only [full, ↓reduceDIte, lhsIn, id, samePlace, rhsIn, candidate, weight]
    cases drawAccepts preset fork random.val i balances[order (i % indices.size)] with
    | error e => rfl
    | ok accepted =>
      simp only [bind, Except.bind]
      split
      · exact ih _ (by omega) rfl
      · rfl

/-- A shuffled weighted selection equals the selection in turn over the candidates shuffled once.

Draw `i` of the shuffled selection reads the candidate at the shuffled position of `i mod n`.

That is candidate `i mod n` of the shuffled list, and the random bytes of draw `i` are the same.

Each candidate must name a validator, since the two read the balances in different orders. -/
theorem computeBalanceWeightedSelection_eq_preshuffled {state : BeaconState preset fork}
    {indices : Array ValidatorIndex} {seed : Bytes32} {size : UInt64} {shuffled : Array UInt64}
    -- Each candidate names a validator.
    (valid : ∀ index ∈ indices, ∃ validator, getValidator state index = .ok validator)
    -- The shuffle of all the positions of the candidates with the seed is `shuffled`.
    (shuffleOk : computeShuffledPermutation preset indices.size.toUInt64 seed = .ok shuffled) :
    -- The shuffled selection equals the selection in turn over the candidates in shuffled order.
    computeBalanceWeightedSelection state indices seed size true =
      computeBalanceWeightedSelection state
        ((List.range indices.size).map fun place =>
          indices.getD (shuffled.getD place 0).toNat 0).toArray seed size false := by
  generalize permutedEq : ((List.range indices.size).map fun place =>
    indices.getD (shuffled.getD place 0).toNat 0).toArray = permuted
  have permutedSize : permuted.size = indices.size := by simp [← permutedEq]
  unfold computeBalanceWeightedSelection
  by_cases empty : indices.size = 0
  · simp [empty, permutedSize, bind, Except.bind, throw, throwThe, MonadExcept.throw,
      MonadExceptOf.throw]
  by_cases large : ¬ indices.size < 2 ^ 64
  · simp [empty, large, permutedSize, bind, Except.bind, throw, throwThe, MonadExcept.throw,
      MonadExceptOf.throw]
  have fits : indices.size < 2 ^ 64 := Classical.not_not.mp large
  have sizeEq : indices.size.toUInt64.toNat = indices.size := Base.Uint64.toNat_toUInt64 fits
  obtain ⟨small, rounds, shuffledEq⟩ := computeShuffledPermutation_ok shuffleOk
  rw [sizeEq] at small shuffledEq
  -- Each place of the shuffled list holds the candidate at the shuffled position of the place.
  have permutedAt : ∀ place < indices.size, permuted[place]? =
      indices[Shuffle.shuffledIndex preset.SHUFFLE_ROUND_COUNT.toNat seed indices.size place]? := by
    intro place lt
    have position := Shuffle.shuffledIndex_lt (rounds := preset.SHUFFLE_ROUND_COUNT.toNat)
      (seed := seed) lt
    rw [← permutedEq, shuffledEq]
    simp only [List.getElem?_toArray, List.getElem?_map, List.getElem?_range lt, Option.map_some,
      Array.getD_eq_getD_getElem?, Shuffle.shuffledPositions_getElem lt, Option.getD_some,
      UInt64.toNat_ofNat', Nat.mod_eq_of_lt (Nat.lt_trans position fits),
      Array.getElem?_eq_getElem position]
  -- Both read every balance, the shuffled one in the order of the candidates.
  obtain ⟨balances, balancesOk⟩ := array_mapM_exists_ok (xs := indices)
    (f := fun index => do return (← getValidator state index).effectiveBalance) fun index member =>
      by
        obtain ⟨validator, found⟩ := valid index member
        exact ⟨validator.effectiveBalance, by simp [found, bind, Except.bind, pure, Except.pure]⟩
  obtain ⟨weights, weightsOk⟩ := array_mapM_exists_ok (xs := permuted)
    (f := fun index => do return (← getValidator state index).effectiveBalance) fun index member =>
      by
        obtain ⟨place, lt, rfl⟩ := Array.getElem_of_mem member
        have listed := permutedAt place (permutedSize ▸ lt)
        rw [Array.getElem?_eq_getElem lt] at listed
        obtain ⟨validator, found⟩ := valid _ (Array.mem_of_getElem? listed.symm)
        exact ⟨validator.effectiveBalance, by simp [found, bind, Except.bind, pure, Except.pure]⟩
  obtain ⟨balancesSize, balanceAt⟩ := array_mapM_ok balancesOk
  obtain ⟨weightsSize, weightAt⟩ := array_mapM_ok weightsOk
  rw [permutedSize] at weightsSize
  -- At each place, the balance read in turn is the balance at the shuffled position.
  have weightsAt : ∀ place < indices.size, weights[place]? = balances[
      Shuffle.shuffledIndex preset.SHUFFLE_ROUND_COUNT.toNat seed indices.size place]? := by
    intro place lt
    have position := Shuffle.shuffledIndex_lt (rounds := preset.SHUFFLE_ROUND_COUNT.toNat)
      (seed := seed) lt
    have listed := permutedAt place lt
    rw [Array.getElem?_eq_getElem (permutedSize ▸ lt), Array.getElem?_eq_getElem position,
      Option.some.injEq] at listed
    have read := weightAt place (permutedSize ▸ lt) (weightsSize ▸ lt)
    rw [listed, balanceAt _ position (balancesSize ▸ position), Except.ok.injEq] at read
    rw [Array.getElem?_eq_getElem (weightsSize ▸ lt),
      Array.getElem?_eq_getElem (balancesSize ▸ position), read]
  simp only [empty, permutedSize, fits, ↓reduceIte]
  rw [balancesOk, weightsOk]
  have noLarge : ¬ (preset.SHUFFLE_ROUND_COUNT ≠ 0 ∧ 2 ^ 40 < indices.size) := fun ⟨nonzero, big⟩ =>
    small.elim nonzero fun le => Nat.lt_irrefl _ (Nat.lt_of_le_of_lt le big)
  have noMany : ¬ 256 < preset.SHUFFLE_ROUND_COUNT.toNat := by omega
  simp only [bind, Except.bind, noLarge, noMany, and_false, Bool.false_eq_true,
    ↓reduceIte]
  -- Draw `i` reads the candidate and balance at the shuffled position of `i mod n` on both sides.
  exact balanceWeightedSearch_reorder (Nat.pos_of_ne_zero empty) permutedSize weightsSize
    permutedAt weightsAt

end EthLib.Consensus
