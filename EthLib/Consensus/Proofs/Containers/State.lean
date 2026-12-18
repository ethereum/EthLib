module

public import EthLib.Consensus.Containers.State
public import EthLib.Consensus.Proofs.Containers.Block
public import EthLib.Serialization.Proofs.Ssz.Typed.RootedList
public import EthLib.Serialization.Proofs.Ssz.Typed.RootedValue

/-!
# Proofs: the beacon state is lawful at every fork

The state has distinct field names at every fork, and converts to and from its fields.

So its bytes decode back to it, at every fork.

At Altair the participation flags take the places of the pending attestations.

The field names at Fulu and at Gloas are those of the specification, in their order.

The vectors whose length comes from the preset need that length to be positive.

Each such length is positive in the mainnet and the minimal presets.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Serialization.Ssz

variable {preset : Preset} {fork : Fork}

/-- The field names of a state are distinct at every fork. -/
theorem BeaconState.names_nodup : (BeaconState.names fork).Nodup := by
  have all : (["genesis_time", "genesis_validators_root", "slot", "fork", "latest_block_header",
      "block_roots", "state_roots", "historical_roots", "eth1_data", "eth1_data_votes",
      "eth1_deposit_index", "validators", "balances", "randao_mixes", "slashings",
      "previous_epoch_attestations", "current_epoch_attestations",
      "previous_epoch_participation", "current_epoch_participation", "justification_bits",
      "previous_justified_checkpoint", "current_justified_checkpoint", "finalized_checkpoint",
      "inactivity_scores", "current_sync_committee", "next_sync_committee",
      "latest_execution_payload_header", "latest_block_hash", "next_withdrawal_index",
      "next_withdrawal_validator_index", "historical_summaries", "deposit_requests_start_index",
      "deposit_balance_to_consume", "exit_balance_to_consume", "earliest_exit_epoch",
      "consolidation_balance_to_consume", "earliest_consolidation_epoch", "pending_deposits",
      "pending_partial_withdrawals", "pending_consolidations", "proposer_lookahead",
      "builders", "next_withdrawal_builder_index", "execution_payload_availability",
      "builder_pending_payments", "builder_pending_withdrawals", "latest_execution_payload_bid",
      "payload_expected_withdrawals", "ptc_window", "validator_pq_registrations",
      "builder_pq_registrations", "aggregation_committee_window"] :
      List String).Nodup := by decide +kernel
  refine all.sublist ?_
  unfold BeaconState.names
  exact (((((((((((((((((List.Sublist.refl _).append (untilNames_sublist _)).append
    (List.Sublist.refl _)).append (untilNames_sublist _)).append (sinceNames_sublist _)).append
    (List.Sublist.refl _)).append (sinceNames_sublist _)).append (duringNames_sublist _)).append
    (duringNames_sublist _)).append (sinceNames_sublist _)).append (sinceNames_sublist _)).append
    (duringNames_sublist _)).append (sinceNames_sublist _)).append (sinceNames_sublist _)).append
    (sinceNames_sublist _)).append (duringNames_sublist _)).append (sinceNames_sublist _))

/-- At Fulu, the fields of a state are those of Electra and the proposer lookahead. -/
theorem BeaconState.names_fusaka :
    -- The names of the fields of a Fulu state, in their order.
    BeaconState.names .fusaka =
      -- The fields of Phase 0, with the participation flags of Altair in place of the attestations.
      ["genesis_time", "genesis_validators_root", "slot", "fork", "latest_block_header",
        "block_roots", "state_roots", "historical_roots", "eth1_data", "eth1_data_votes",
        "eth1_deposit_index", "validators", "balances", "randao_mixes", "slashings",
        "previous_epoch_participation", "current_epoch_participation", "justification_bits",
        "previous_justified_checkpoint", "current_justified_checkpoint", "finalized_checkpoint",
        -- Altair adds the inactivity scores and the two sync committees.
        "inactivity_scores", "current_sync_committee", "next_sync_committee",
        -- Bellatrix adds the header of the latest execution payload.
        "latest_execution_payload_header",
        -- Capella adds the two withdrawal indices and the historical summaries.
        "next_withdrawal_index", "next_withdrawal_validator_index", "historical_summaries",
        -- Electra adds the start of the deposit requests, the churn balances and the queues.
        "deposit_requests_start_index", "deposit_balance_to_consume", "exit_balance_to_consume",
        "earliest_exit_epoch", "consolidation_balance_to_consume", "earliest_consolidation_epoch",
        "pending_deposits", "pending_partial_withdrawals", "pending_consolidations",
        -- Fulu adds the proposer lookahead.
        "proposer_lookahead"] := by
  decide

/-- At Gloas, the state has forty-six fields, the latest block hash in place of the header. -/
theorem BeaconState.names_glamsterdam :
    -- The names of the fields of a Gloas state, in their order.
    BeaconState.names .glamsterdam =
      -- The fields of Phase 0, with the participation flags of Altair in place of the attestations.
      ["genesis_time", "genesis_validators_root", "slot", "fork", "latest_block_header",
        "block_roots", "state_roots", "historical_roots", "eth1_data", "eth1_data_votes",
        "eth1_deposit_index", "validators", "balances", "randao_mixes", "slashings",
        "previous_epoch_participation", "current_epoch_participation", "justification_bits",
        "previous_justified_checkpoint", "current_justified_checkpoint", "finalized_checkpoint",
        -- Altair adds the inactivity scores and the two sync committees.
        "inactivity_scores", "current_sync_committee", "next_sync_committee",
        -- The latest block hash takes the place of the header of the latest execution payload.
        "latest_block_hash",
        -- Capella adds the two withdrawal indices and the historical summaries.
        "next_withdrawal_index", "next_withdrawal_validator_index", "historical_summaries",
        -- Electra adds the start of the deposit requests, the churn balances and the queues.
        "deposit_requests_start_index", "deposit_balance_to_consume", "exit_balance_to_consume",
        "earliest_exit_epoch", "consolidation_balance_to_consume", "earliest_consolidation_epoch",
        "pending_deposits", "pending_partial_withdrawals", "pending_consolidations",
        -- Fulu adds the proposer lookahead.
        "proposer_lookahead",
        -- Gloas adds the builders, their next withdrawal index and the payload availability.
        "builders", "next_withdrawal_builder_index", "execution_payload_availability",
        -- Then the payments and withdrawals pending for builders, and the latest bid.
        "builder_pending_payments", "builder_pending_withdrawals", "latest_execution_payload_bid",
        -- Then the withdrawals that the latest payload must apply, and the PTC window.
        "payload_expected_withdrawals", "ptc_window"] := by
  decide

/-- At Heze, the deposit contract data, its votes and the two deposit indices leave the state.

The PQ data of validators and of builders joins it, after the fields of Gloas. -/
theorem BeaconState.names_hegota :
    -- The names of the fields of a Heze state, in their order.
    BeaconState.names .hegota =
      -- The fields of Phase 0 up to the historical roots.
      ["genesis_time", "genesis_validators_root", "slot", "fork", "latest_block_header",
        "block_roots", "state_roots", "historical_roots", "validators", "balances",
        "randao_mixes", "slashings", "previous_epoch_participation",
        -- The participation flags of Altair, then the checkpoints of Phase 0.
        "current_epoch_participation", "justification_bits", "previous_justified_checkpoint",
        "current_justified_checkpoint", "finalized_checkpoint", "inactivity_scores",
        -- Altair adds the inactivity scores and the two sync committees.
        "current_sync_committee", "next_sync_committee", "latest_block_hash",
        -- Capella adds the two withdrawal indices and the historical summaries.
        "next_withdrawal_index", "next_withdrawal_validator_index", "historical_summaries",
        -- The churn balances and the queues of Electra, without the start of the deposit requests.
        "deposit_balance_to_consume", "exit_balance_to_consume", "earliest_exit_epoch",
        "consolidation_balance_to_consume", "earliest_consolidation_epoch", "pending_deposits",
        "pending_partial_withdrawals", "pending_consolidations", "proposer_lookahead", "builders",
        -- Gloas adds the builders, their next withdrawal index and the payload availability.
        "next_withdrawal_builder_index", "execution_payload_availability",
        -- Then the payments and withdrawals pending for builders, and the latest bid.
        "builder_pending_payments", "builder_pending_withdrawals", "latest_execution_payload_bid",
        -- Then the withdrawals that the latest payload must apply, and the PTC window.
        "payload_expected_withdrawals", "ptc_window", "validator_pq_registrations",
        "builder_pq_registrations"] := by
  decide

/-- Every field of a state at Gloas that Heze keeps sits at the same place at Heze.

So a proof of one of these fields against a Gloas state root keeps its path at Heze. -/
theorem BeaconState.fieldPlace_hegota :
    ∀ name ∈ BeaconState.names .glamsterdam, name ∈ BeaconState.names .hegota →
      fieldPlace (BeaconState.activeFields .hegota) (BeaconState.names .hegota) name =
        fieldPlace (BeaconState.activeFields .glamsterdam) (BeaconState.names .glamsterdam)
          name := by
  decide

/-- Every field of a state at Gloas that Heze keeps has the same generalized index at Heze.

This holds at every preset. -/
theorem BeaconState.getGeneralizedIndex_hegota {name : String}
    (gloas : name ∈ BeaconState.names .glamsterdam) (kept : name ∈ BeaconState.names .hegota) :
    SszType.getGeneralizedIndex (BeaconState preset .hegota) [.field name] =
      SszType.getGeneralizedIndex (BeaconState preset .glamsterdam) [.field name] := by
  have placed : ∀ name ∈ BeaconState.names .hegota,
      (fieldPlace (BeaconState.activeFields .hegota) (BeaconState.names .hegota)
        name).isSome := by
    decide
  obtain ⟨place, found⟩ := Option.isSome_iff_exists.mp (placed name kept)
  unfold SszType.getGeneralizedIndex
  refine getGeneralizedIndex_eq_of_fieldPlace (leftActive := BeaconState.activeFields .hegota)
    (rightActive := BeaconState.activeFields .glamsterdam) ?_ ?_ found
    ((BeaconState.fieldPlace_hegota name gloas kept) ▸ found) <;> rfl

/-- At Gloas, the four fields that Heze removes sit at places 8, 9, 10 and 28.

Those places are the gaps of the Heze layout. -/
theorem BeaconState.fieldPlace_removed_hegota :
    ["eth1_data", "eth1_data_votes", "eth1_deposit_index", "deposit_requests_start_index"].map
        (fieldPlace (BeaconState.activeFields .glamsterdam) (BeaconState.names .glamsterdam)) =
      [some 8, some 9, some 10, some 28] ∧
      [8, 9, 10, 28].map ((BeaconState.activeFields .hegota)[·]?) =
        [some false, some false, some false, some false] := by
  decide

/-- At Heze, the PQ data of validators and of builders sits at places 46 and 47, of 48 places. -/
theorem BeaconState.fieldPlace_added_hegota :
    ["validator_pq_registrations", "builder_pq_registrations"].map
        (fieldPlace (BeaconState.activeFields .hegota) (BeaconState.names .hegota)) =
      [some 46, some 47] ∧ (BeaconState.activeFields .hegota).length = 48 := by
  decide

/-- At PQ, the window of aggregation committees sits at place 48, of 49 places.

The two places of the PQ data of Heze stay as gaps. -/
theorem BeaconState.fieldPlace_added_pq :
    ["aggregation_committee_window"].map
        (fieldPlace (BeaconState.activeFields .pq) (BeaconState.names .pq)) = [some 48] ∧
      [46, 47].map ((BeaconState.activeFields .pq)[·]?) = [some false, some false] ∧
      (BeaconState.activeFields .pq).length = 49 := by
  decide

/-- Before Gloas, the registry holds at most the number of validators that the preset allows. -/
theorem BeaconState.registryWithinLimit_of_lt (before : fork < .glamsterdam)
    (state : BeaconState preset fork) : state.RegistryWithinLimit :=
  state.validators.size_le before

instance : NeZero JUSTIFICATION_BITS_LENGTH.toNat := ⟨by decide⟩

-- The lengths that the state takes from the preset are positive in the mainnet preset.

instance : NeZero Preset.mainnet.BYTES_PER_LOGS_BLOOM.toNat := ⟨by decide⟩
instance : NeZero Preset.mainnet.SYNC_COMMITTEE_SIZE.toNat := ⟨by decide⟩
instance : NeZero Preset.mainnet.SLOTS_PER_HISTORICAL_ROOT.toNat := ⟨by decide⟩
instance : NeZero Preset.mainnet.EPOCHS_PER_HISTORICAL_VECTOR.toNat := ⟨by decide⟩
instance : NeZero Preset.mainnet.EPOCHS_PER_SLASHINGS_VECTOR.toNat := ⟨by decide⟩
instance : NeZero
    ((Preset.mainnet.MIN_SEED_LOOKAHEAD.toNat + 1) * Preset.mainnet.SLOTS_PER_EPOCH.toNat) :=
  ⟨by decide⟩
instance : NeZero Preset.mainnet.PTC_SIZE.toNat := ⟨by decide⟩
instance : NeZero Preset.mainnet.PTC_SIZE_PQ.toNat := ⟨by decide⟩
instance : NeZero (2 * Preset.mainnet.SLOTS_PER_EPOCH.toNat) := ⟨by decide⟩
instance : NeZero
    ((Preset.mainnet.MIN_SEED_LOOKAHEAD.toNat + 2) * Preset.mainnet.SLOTS_PER_EPOCH.toNat) :=
  ⟨by decide⟩

-- They are positive in the minimal preset too.

instance : NeZero Preset.minimal.BYTES_PER_LOGS_BLOOM.toNat := ⟨by decide⟩
instance : NeZero Preset.minimal.SYNC_COMMITTEE_SIZE.toNat := ⟨by decide⟩
instance : NeZero Preset.minimal.SLOTS_PER_HISTORICAL_ROOT.toNat := ⟨by decide⟩
instance : NeZero Preset.minimal.EPOCHS_PER_HISTORICAL_VECTOR.toNat := ⟨by decide⟩
instance : NeZero Preset.minimal.EPOCHS_PER_SLASHINGS_VECTOR.toNat := ⟨by decide⟩
instance : NeZero
    ((Preset.minimal.MIN_SEED_LOOKAHEAD.toNat + 1) * Preset.minimal.SLOTS_PER_EPOCH.toNat) :=
  ⟨by decide⟩
instance : NeZero Preset.minimal.PTC_SIZE.toNat := ⟨by decide⟩
instance : NeZero Preset.minimal.PTC_SIZE_PQ.toNat := ⟨by decide⟩
instance : NeZero (2 * Preset.minimal.SLOTS_PER_EPOCH.toNat) := ⟨by decide⟩
instance : NeZero
    ((Preset.minimal.MIN_SEED_LOOKAHEAD.toNat + 2) * Preset.minimal.SLOTS_PER_EPOCH.toNat) :=
  ⟨by decide⟩

/-- Before Gloas, a state is sized, since the preset bounds every count in it. -/
theorem BeaconState.sized_of_lt [LawfulSszProjection (BeaconState preset fork)]
    (before : fork < .glamsterdam) (state : BeaconState preset fork) : SszType.Sized state := by
  apply SszType.sized_of_countsBounded
  have bound : ∀ x : UInt64, x.toNat < 2 ^ 256 :=
    fun x => Nat.lt_of_lt_of_le (UInt64.toNat_lt x) (by decide)
  have product : ∀ x y : UInt64, x.toNat * y.toNat < 2 ^ 256 := fun x y =>
    Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_lt (UInt64.toNat_lt x) (UInt64.toNat_lt y))
      (by decide)
  have gloas : ¬Fork.glamsterdam ≤ fork := not_switch_of_lt before
  have heze : ¬Fork.hegota ≤ fork := fun later => gloas (Nat.le_trans (by decide) later)
  have beforeHeze : fork < .hegota := Nat.lt_of_not_le heze
  have beforePq : fork < .pq := Nat.lt_trans beforeHeze (by decide)
  have notPq : ¬Fork.pq ≤ fork := Nat.not_le_of_lt beforePq
  -- Before PQ the registry has the layout of Phase 0, which holds no list.
  have validator : (@SszType.desc Validator (Validator.sszAt fork)).countsBounded = true := by
    rw [show Validator.sszAt fork = Validator.sszPhase0 from ite_eq_right notPq]
    decide
  unfold SszType.desc BeaconState.instSszType SszType.forkContainer
  by_cases altair : Fork.altair ≤ fork <;> by_cases bellatrix : Fork.bellatrix ≤ fork <;>
    by_cases capella : Fork.shapella ≤ fork <;> by_cases electra : Fork.pectra ≤ fork <;>
    by_cases fulu : Fork.fusaka ≤ fork <;>
    simp [SszType.desc, SszType.container, SszFields.descs, Desc.countsBounded,
      Desc.allCountsBounded, altair, bellatrix, capella, electra, fulu, gloas, before, beforeHeze,
      heze, beforePq, notPq, bound, product, Desc.uint64, not_lt_of_switch, lt_of_not_switch]
  -- The blob gas fields of the header of the latest payload are integers.
  all_goals by_cases deneb : Fork.dencun ≤ fork <;>
    simp [deneb, validator, Desc.allCountsBounded, Desc.countsBounded, Desc.uint256]

variable [NeZero preset.BYTES_PER_LOGS_BLOOM.toNat] [NeZero preset.SYNC_COMMITTEE_SIZE.toNat]
  [NeZero preset.SLOTS_PER_HISTORICAL_ROOT.toNat]
  [NeZero preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat]
  [NeZero preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat]
  [NeZero ((preset.MIN_SEED_LOOKAHEAD.toNat + 1) * preset.SLOTS_PER_EPOCH.toNat)]
  [NeZero (ptcSize preset fork).toNat] [NeZero (2 * preset.SLOTS_PER_EPOCH.toNat)]
  [NeZero ((preset.MIN_SEED_LOOKAHEAD.toNat + 2) * preset.SLOTS_PER_EPOCH.toNat)]

-- The fields of every fork make a tuple of fifty-two, beyond the default size of the search.
--
-- Each layout of the registry omits some fields of a validator, so the state is only a projection.
set_option synthInstance.maxSize 512 in
instance : LawfulSszProjection (BeaconState preset fork) :=
  LawfulSszProjection.forkContainer
    (fun gloas => by
      have altair : Fork.altair ≤ fork := Nat.le_trans (by decide) gloas
      have capella : Fork.shapella ≤ fork := Nat.le_trans (by decide) gloas
      have electra : Fork.pectra ≤ fork := Nat.le_trans (by decide) gloas
      have fulu : Fork.fusaka ≤ fork := Nat.le_trans (by decide) gloas
      by_cases pq : Fork.pq ≤ fork
      · have heze : Fork.hegota ≤ fork := Nat.le_trans (by decide) pq
        exact ⟨by simp [BeaconState.activeFields, pq],
          by simp [BeaconState.activeFields, pq, maxActiveFields], by
          simp [BeaconState.activeFields, SszFields.descs, altair, capella, electra, fulu, gloas,
            heze, pq, not_lt_of_switch gloas, not_lt_of_switch altair, not_lt_of_switch heze,
            not_lt_of_switch pq]⟩
      by_cases heze : Fork.hegota ≤ fork
      · exact ⟨by simp [BeaconState.activeFields, heze, pq],
          by simp [BeaconState.activeFields, heze, pq, maxActiveFields], by
          simp [BeaconState.activeFields, SszFields.descs, altair, capella, electra, fulu, gloas,
            heze, pq, not_lt_of_switch gloas, not_lt_of_switch altair, not_lt_of_switch heze,
            lt_of_not_switch pq]⟩
      · exact ⟨by simp [BeaconState.activeFields, heze, pq],
          by simp [BeaconState.activeFields, heze, pq, maxActiveFields], by
          simp [BeaconState.activeFields, SszFields.descs, altair, capella, electra, fulu, gloas,
            heze, pq, not_lt_of_switch gloas, not_lt_of_switch altair, lt_of_not_switch heze,
            lt_of_not_switch pq]⟩)
    ⟨by
      -- One fork at a time, each presence condition is a closed fact.
      cases fork <;>
        simp (config := { decide := true }) [BeaconState.names, sinceNames, untilNames,
          duringNames, SszFields.descs],
     by simp [BeaconState.names],
     BeaconState.names_nodup⟩
    (fun _ => rfl)

-- The fields after the registry make a tuple beyond the default size of the search.
set_option synthInstance.maxSize 512 in
/-- A state reads back from its value when each validator and builder fits its layout.

Before PQ a builder fits it when its leanXMSS key is zero. -/
theorem BeaconState.ofValue_toValue_of_keys {state : BeaconState preset fork}
    (keys : ∀ validator ∈ state.validators.data, validator.KeysAt fork)
    (builderKeys : ∀ gloas : .glamsterdam ≤ fork, ∀ builder ∈ (state.builders gloas).data,
      builder.KeysAt fork) :
    SszType.ofValue (SszType.toValue state) = .ok state := by
  have registry : SszType.ofValue (SszType.toValue state.validators) = .ok state.validators :=
    RootedForkList.ofValue_toValue_of fun validator member =>
      Validator.ofValue_toValue_sszAt (keys validator member)
  refine SszType.forkContainer_ofValue_toValue ?_ rfl
  -- Each field reads back on its own: the two registries by their keys, the others by their laws.
  repeat first
    | exact LawfulSszFields.ofValues_toValues _
    | refine SszFields.ofValues_toValues_prod registry ?_
    | refine SszFields.ofValues_toValues_prod (LawfulSszType.ofValue_toValue _) ?_
    | refine ofValues_toValues_presentFieldsProd _
        (fun gloas => Builders.ofValue_toValue_of (builderKeys gloas)) ?_
    | refine ofValues_toValues_presentFieldsProd _ (fun _ => LawfulSszType.ofValue_toValue _) ?_

/-- The bytes of a state decode to it when each validator and builder fits its layout. -/
theorem BeaconState.deserialize_serialize_of_keys {state : BeaconState preset fork}
    (keys : ∀ validator ∈ state.validators.data, validator.KeysAt fork)
    (builderKeys : ∀ gloas : .glamsterdam ≤ fork, ∀ builder ∈ (state.builders gloas).data,
      builder.KeysAt fork) {data : ByteArray}
    (wrote : SszType.serialize state = .ok data) :
    SszType.deserialize (BeaconState preset fork) data = .ok state :=
  SszType.deserialize_serialize_of (BeaconState.ofValue_toValue_of_keys keys builderKeys) wrote

end EthLib.Consensus
