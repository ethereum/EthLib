module

public import EthLib.Consensus.Proofs.Transition.Invariants
public import EthLib.Consensus.Transition.Genesis

/-!
# Proofs: the genesis of the beacon chain

A candidate genesis state exists only at Phase 0.

It satisfies the invariant that each valid block keeps:

- Its registry and balances have one entry for each validator.
- Each of its validators may withdraw no earlier than it exits.
- Its finalized, previous justified and current justified epochs are in increasing order.
- Its current justified epoch is at most its previous epoch.
- Its effective balances are whole increments, when the largest values of the preset are.

The three checkpoints all have the genesis epoch, so the two parts on epochs hold.

A candidate state launches the chain exactly when it is late enough.

It must also have enough active validators.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64 Serialization.Ssz

variable {preset : Preset} {fork : Base.Fork} {config : Config} {checks : SignatureChecks}
  {state after : BeaconState preset fork}

/-- The empty state before the deposits satisfies the invariant. -/
theorem emptyGenesisState_invariant (before : fork < .altair) (genesisTime : UInt64)
    (eth1BlockHash : Hash32) (depositCount : UInt64) (bodyRoot : Root) :
    Invariant (emptyGenesisState (preset := preset) config before genesisTime eth1BlockHash
      depositCount bodyRoot) where
  balancesMatch := rfl
  exitsOrdered := fun _ member => by simp [emptyGenesisState] at member
  ordered := ⟨UInt64.le_refl _, UInt64.le_refl _⟩
  settled := UInt64.zero_le
  aligned _ _ member := by simp [emptyGenesisState] at member
  sweepStartInside capella := absurd before (Nat.not_lt_of_le (Nat.le_trans (by decide) capella))
  builderSweepStartInside gloas :=
    absurd before (Nat.not_lt_of_le (Nat.le_trans (by decide) gloas))
  partialWithdrawalsInside electra :=
    absurd before (Nat.not_lt_of_le (Nat.le_trans (by decide) electra))
  registryIndexable := by simp [BeaconState.RegistryIndexable, emptyGenesisState]
  keysOfFork _ member := by simp [emptyGenesisState] at member
  builderKeysOfFork gloas := absurd before (Nat.not_lt_of_le (Nat.le_trans (by decide) gloas))

theorem EpochFrameLaws.genesisDeposit
    {R : BeaconState preset fork → BeaconState preset fork → Prop} (laws : EpochFrameLaws R)
    (keep : ∀ {state after : BeaconState preset fork}, BlockFrame state after →
      after.validators = state.validators → R state after)
    {before : fork < .hegota} {leaves : Array DepositData} {entry : Deposit × Nat}
    (computed : Consensus.genesisDeposit config checks before leaves state entry = .ok after) :
    R state after := by
  simp only [Consensus.genesisDeposit, bind_ok_iff] at computed
  obtain ⟨depositRoot, _, deposited⟩ := computed
  exact laws.trans (keep
    (after := { state with eth1Data := fun _ => { state.eth1Data before with depositRoot } })
    (BlockFrame.of_validators ⟨rfl, rfl⟩) rfl) (laws.processDeposit keep deposited)

/-- Activation at genesis sets the effective balance of a validator and may activate it.

It reads the validator and its balance, needs a nonzero increment, and sets the new record. -/
theorem activateAtGenesis_ok_iff {index : Nat} :
    -- The step takes `state` to `after` exactly when the facts below hold.
    activateAtGenesis state index = .ok after ↔ ∃ validator balance,
      -- The validator at the index is `validator`, and its balance is `balance`.
      getValidatorAt state index = .ok validator ∧ getBalanceAt state index = .ok balance ∧
        -- The increment is not zero.
        preset.EFFECTIVE_BALANCE_INCREMENT ≠ 0 ∧
        -- The effective balance is the balance rounded down to an increment, up to the maximum.
        let effectiveBalance := min (balance - balance % preset.EFFECTIVE_BALANCE_INCREMENT)
          preset.MAX_EFFECTIVE_BALANCE
        state.setValidatorAt index
          (if effectiveBalance = preset.MAX_EFFECTIVE_BALANCE then
            -- At the maximum, the validator is eligible and active from the genesis epoch.
            { validator with
              effectiveBalance
              activationEligibilityEpoch := GENESIS_EPOCH, activationEpoch := GENESIS_EPOCH }
          -- Below it, only the effective balance changes.
          else { validator with effectiveBalance }) = .ok after := by
  simp only [activateAtGenesis, bind_ok_iff, liftAccessor_ok, liftArith, mapError_ok_iff,
    roundToIncrement_ok_iff, and_assoc, exists_eq_left', exists_and_left]

/-- A position outside a list gives an error other than a division by zero. -/
private theorem outside_eq_error {α : Type} (position : Nat) :
    ∃ fault, (do throw (.indexOutOfRange (← liftArith (ofNatChecked position))) :
      Except AccessorError α) = .error fault ∧ fault ≠ .arith .divisionByZero := by
  rcases converted : ofNatChecked position with fault | index
  · refine ⟨.arith fault, rfl, ?_⟩
    rw [(ofNatChecked_error_iff.mp converted).1]
    simp
  · exact ⟨.indexOutOfRange index, rfl, by simp⟩

/-- Activation at genesis divides by zero exactly on a zero increment, after both of its reads.

It reads the validator, then its balance, and a missing one gives another error. -/
theorem activateAtGenesis_eq_divisionByZero_iff {index : Nat} :
    activateAtGenesis state index = .error (.accessor (.arith .divisionByZero)) ↔
      index < state.validators.data.size ∧ index < state.balances.data.size ∧
        preset.EFFECTIVE_BALANCE_INCREMENT = 0 := by
  -- A missing validator gives its own error, before any other read.
  by_cases outside : state.validators.data.size ≤ index
  · obtain ⟨fault, missing, other⟩ := outside_eq_error (α := Validator) index
    have read : getValidatorAt state index = .error fault := by
      simpa only [getValidatorAt, Array.getElem?_eq_none outside] using missing
    simp [activateAtGenesis, read, other, Nat.not_lt.mpr outside, liftAccessor, Except.mapError,
      bind, Except.bind]
  have inside := Nat.lt_of_not_le outside
  have found := getValidatorAt_eq_ok_iff.mpr (Array.getElem?_eq_getElem inside)
  -- So does a missing balance, before the rounding.
  by_cases absent : state.balances.data.size ≤ index
  · obtain ⟨fault, missing, other⟩ := outside_eq_error (α := Gwei) index
    have read : getBalanceAt state index = .error fault := by
      simpa only [getBalanceAt, Array.getElem?_eq_none absent] using missing
    simp [activateAtGenesis, found, read, other, Nat.not_lt.mpr absent, liftAccessor,
      Except.mapError, bind, Except.bind]
  have present := Nat.lt_of_not_le absent
  have read := getBalanceAt_eq_ok_iff.mpr (Array.getElem?_eq_getElem present)
  by_cases zero : preset.EFFECTIVE_BALANCE_INCREMENT = 0 <;>
    simp [activateAtGenesis, found, read, zero, inside, present, roundToIncrement, modChecked,
      liftArith, liftAccessor, Except.mapError, bind, Except.bind, pure, Except.pure,
      BeaconState.setValidatorAt]

/-- Setting the effective balance and the activation at genesis keeps the key and the flag.

It changes no exit, and the effective balance is a whole number of increments. -/
theorem EpochFrameLaws.activateAtGenesis
    {R : BeaconState preset fork → BeaconState preset fork → Prop} (laws : EpochFrameLaws R)
    {index : Nat} (computed : Consensus.activateAtGenesis state index = .ok after) :
    R state after := by
  obtain ⟨validator, _, found, -, -, set⟩ := activateAtGenesis_ok_iff.mp computed
  refine laws.setValidatorAt set found ⟨by split <;> rfl, by split <;> exact id⟩
    (by split <;> rfl) (fun ordered => ?_)
    fun maxAligned _ => ?_
  · have le := ordered validator (mem_of_getValidatorAt found)
    split <;> exact le
  · split <;> exact min_sub_mod_mod_self _ maxAligned.1

theorem frame_genesisDeposit {before : fork < .hegota} {leaves : Array DepositData}
    {entry : Deposit × Nat}
    (computed : genesisDeposit config checks before leaves state entry = .ok after) :
    Frame state after :=
  (blockEpochFrameLaws.genesisDeposit (fun frame _ => frame) computed).toFrame

/-- Setting the effective balance and the activation at genesis changes no exit. -/
theorem frame_activateAtGenesis {index : Nat}
    (computed : activateAtGenesis state index = .ok after) : Frame state after :=
  (mutatorEpochFrameLaws.activateAtGenesis computed).toFrame

/-- A new genesis validators root keeps the invariant.

The invariant reads no such root. -/
private theorem Invariant.withGenesisValidatorsRoot {root : Root} (holds : Invariant state) :
    Invariant { state with genesisValidatorsRoot := root } :=
  ⟨holds.balancesMatch, holds.exitsOrdered, holds.ordered, holds.settled, holds.aligned,
    holds.sweepStartInside, holds.builderSweepStartInside, holds.partialWithdrawalsInside,
    holds.registryIndexable, holds.keysOfFork, holds.builderKeysOfFork⟩

/-- The genesis state built from deposits, one stage at a time. -/
theorem initializeBeaconStateFromEth1_ok {eth1BlockHash : Hash32} {eth1Timestamp : UInt64}
    {deposits : Array Deposit}
    -- The fork is Phase 0.
    {phase0 : fork = .phase0} {after : BeaconState preset fork}
    -- The genesis state `after` is built at Phase 0 from an eth1 block and deposits.
    (computed :
      initializeBeaconStateFromEth1 config checks eth1BlockHash eth1Timestamp deposits phase0 =
        .ok after) :
    -- Some genesis time, body root, deposited and activated states, and root exist.
    ∃ (genesisTime : UInt64) (bodyRoot : Root)
      (deposited activated : BeaconState preset fork) (root : Root),
      -- The deposits apply in turn to the empty state with the hash and count, giving `deposited`.
      deposits.toList.zipIdx.foldlM
          (genesisDeposit config checks (Nat.lt_trans (lt_altair_of_phase0 phase0) (by decide))
            (deposits.map (·.data)))
          (emptyGenesisState config (lt_altair_of_phase0 phase0) genesisTime eth1BlockHash
            deposits.size.toUInt64 bodyRoot) = .ok deposited ∧
        -- The genesis activation step then runs on each validator and gives `activated`.
        (List.range deposited.validators.data.size).foldlM activateAtGenesis deposited =
          .ok activated ∧
        -- The result then takes some genesis validators root.
        after = { activated with genesisValidatorsRoot := root } := by
  unfold initializeBeaconStateFromEth1 at computed
  simp only [bind_ok_iff, ensure_ok_iff, liftSsz_ok, pure, Except.pure,
    Except.ok.injEq] at computed
  obtain ⟨genesisTime, _, _, _, bodyRoot, _, deposited, depositedOk, activated, activatedOk, root,
    _, rfl⟩ := computed
  exact ⟨genesisTime, bodyRoot, deposited, activated, root, depositedOk, activatedOk, rfl⟩

/-- The genesis state built from deposits keeps the frame of the empty state that it starts from. -/
theorem initializeBeaconStateFromEth1_frame {eth1BlockHash : Hash32} {eth1Timestamp : UInt64}
    {deposits : Array Deposit}
    -- The fork is Phase 0.
    {phase0 : fork = .phase0} {after : BeaconState preset fork}
    -- The genesis state `after` is built at Phase 0 from an eth1 block and deposits.
    (computed :
      initializeBeaconStateFromEth1 config checks eth1BlockHash eth1Timestamp deposits phase0 =
        .ok after) :
    -- Some genesis time, body root, activated state and root exist.
    ∃ (genesisTime : UInt64) (bodyRoot : Root)
      (activated : BeaconState preset fork) (root : Root),
      -- The deposits and activations keep the frame of the empty state with the hash and count.
      Frame (emptyGenesisState config (lt_altair_of_phase0 phase0) genesisTime eth1BlockHash
          deposits.size.toUInt64 bodyRoot) activated ∧
        -- The result then takes some genesis validators root.
        after = { activated with genesisValidatorsRoot := root } := by
  obtain ⟨genesisTime, bodyRoot, _, activated, root, depositedOk, activatedOk, rfl⟩ :=
    initializeBeaconStateFromEth1_ok computed
  exact ⟨genesisTime, bodyRoot, activated, root,
    (Frame.foldlM (fun _ _ _ ok => frame_genesisDeposit ok) depositedOk).trans
      (Frame.foldlM (fun _ _ _ ok => frame_activateAtGenesis ok) activatedOk), rfl⟩

/-- The genesis state from deposits is at the genesis slot, with genesis justified checkpoints. -/
theorem initializeBeaconStateFromEth1_checkpoints {eth1BlockHash : Hash32}
    {eth1Timestamp : UInt64} {deposits : Array Deposit}
    -- The fork is Phase 0.
    {phase0 : fork = .phase0}
    {after : BeaconState preset fork}
    -- The genesis state `after` is built at Phase 0 from an eth1 block and deposits.
    (computed :
      initializeBeaconStateFromEth1 config checks eth1BlockHash eth1Timestamp deposits phase0 =
        .ok after) :
    -- The state is at the genesis slot.
    after.slot = GENESIS_SLOT ∧
      -- The previous justified checkpoint is the genesis epoch with the zero root.
      after.previousJustifiedCheckpoint =
          { epoch := GENESIS_EPOCH, root := Vector.replicate 32 0 } ∧
      -- The current justified checkpoint is the genesis epoch with the zero root.
      after.currentJustifiedCheckpoint =
          { epoch := GENESIS_EPOCH, root := Vector.replicate 32 0 } := by
  obtain ⟨_, _, _, _, frame, rfl⟩ := initializeBeaconStateFromEth1_frame computed
  exact ⟨frame.slot, frame.previousJustified, frame.currentJustified⟩

/-- The genesis state from deposits has clear justification bits, a genesis finalized checkpoint. -/
theorem initializeBeaconStateFromEth1_finality {eth1BlockHash : Hash32}
    {eth1Timestamp : UInt64} {deposits : Array Deposit}
    -- The fork is Phase 0.
    {phase0 : fork = .phase0}
    {after : BeaconState preset fork}
    -- The genesis state `after` is built at Phase 0 from an eth1 block and deposits.
    (computed :
      initializeBeaconStateFromEth1 config checks eth1BlockHash eth1Timestamp deposits phase0 =
        .ok after) :
    -- Every bit of justification is clear.
    after.justificationBits.bits = Vector.replicate _ false ∧
      -- The finalized checkpoint is the genesis epoch with the zero root.
      after.finalizedCheckpoint = { epoch := GENESIS_EPOCH, root := Vector.replicate 32 0 } := by
  obtain ⟨_, _, _, _, frame, rfl⟩ := initializeBeaconStateFromEth1_frame computed
  exact ⟨congrArg (·.bits) frame.justificationBits, frame.finalized⟩

/-- A candidate genesis state satisfies the invariant that each valid block keeps.

The theorems on the state transition then apply to its chain, up to the first upgrade. -/
theorem initializeBeaconStateFromEth1_invariant {eth1BlockHash : Hash32} {eth1Timestamp : UInt64}
    {deposits : Array Deposit} {phase0 : fork = .phase0}
    (computed :
      initializeBeaconStateFromEth1 config checks eth1BlockHash eth1Timestamp deposits phase0 =
        .ok after) :
    Invariant after := by
  obtain ⟨_, _, _, _, frame, rfl⟩ := initializeBeaconStateFromEth1_frame computed
  -- Its registry and balances have one entry for each validator.
  --
  -- Each of its validators may withdraw no earlier than it exits.
  --
  -- Its checkpoints all have the genesis epoch, so they are in order and settled.
  exact (frame.invariant (emptyGenesisState_invariant (lt_altair_of_phase0 phase0) _ _ _ _)
    ).withGenesisValidatorsRoot

/-- A candidate state launches the chain exactly when it is late enough.

It must also have enough validators active at the genesis epoch. -/
theorem isValidGenesisState_iff :
    isValidGenesisState config state = true ↔
      config.MIN_GENESIS_TIME ≤ state.genesisTime ∧
        config.MIN_GENESIS_ACTIVE_VALIDATOR_COUNT.toNat ≤
          (getActiveValidatorIndices state GENESIS_EPOCH).length := by
  simp [isValidGenesisState]

/-- A genesis state valid for launch has at least the minimum count of active validators.

Its current epoch is the genesis epoch, where the launch check counts them. -/
theorem initializeBeaconStateFromEth1_active_of_isValidGenesisState {eth1BlockHash : Hash32}
    {eth1Timestamp : UInt64} {deposits : Array Deposit}
    -- The fork is Phase 0.
    {phase0 : fork = .phase0}
    -- The genesis state `after` is built at Phase 0 from an eth1 block and deposits.
    (computed :
      initializeBeaconStateFromEth1 config checks eth1BlockHash eth1Timestamp deposits phase0 =
        .ok after)
    -- The candidate genesis state passes the launch check.
    (valid : isValidGenesisState config after = true) :
    -- The active validators at the current epoch meet the minimum launch count.
    config.MIN_GENESIS_ACTIVE_VALIDATOR_COUNT.toNat ≤
      (getActiveValidatorIndices after (getCurrentEpoch after)).length := by
  have atSlot : after.slot = GENESIS_SLOT :=
    (initializeBeaconStateFromEth1_checkpoints computed).1
  have atEpoch : getCurrentEpoch after = GENESIS_EPOCH := by
    simp [getCurrentEpoch, computeEpochAtSlot, atSlot, GENESIS_SLOT, GENESIS_EPOCH]
  rw [atEpoch]
  exact (isValidGenesisState_iff.mp valid).2

end EthLib.Consensus
