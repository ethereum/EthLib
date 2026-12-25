module

public import EthLib.Consensus.Proofs.Transition.BuilderRequests
public import EthLib.Consensus.Proofs.Transition.Invariants
public import EthLib.Consensus.Proofs.Transition.TargetFlags
public import EthLib.Consensus.Transition.ForkBoundary
public import EthLib.Consensus.Transition.Upgrade

/-!
# Proofs: the upgrades of the state

Each upgrade keeps the slot, the three checkpoints and the block roots.

Each upgrade keeps the invariant that each valid block keeps, and the finalized checkpoint.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64 Cryptography.Bls Serialization.Ssz

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-! ## Upgrade frames -/

/-- A step that keeps each byte of flags or zeroes it adds no target flag. -/
theorem TargetFlagAt.of_flagsKeptOrZero {fork : Fork} {state after : BeaconState preset fork}
    {altair : .altair ≤ fork} {current : Bool} {position : Nat}
    (kept : FlagsKeptOrZero state after)
    (flagged : TargetFlagAt (recentParticipation after altair current) position) :
    TargetFlagAt (recentParticipation state altair current) position := by
  obtain ⟨flags, found, set⟩ := flagged
  have kept := kept altair position flags
  cases current
  · rcases kept.1 found with old | ⟨rfl, -⟩
    · exact ⟨flags, old, set⟩
    · exact absurd set (by decide)
  · rcases kept.2 found with old | ⟨rfl, -⟩
    · exact ⟨flags, old, set⟩
    · exact absurd set (by decide)

/-- An upgrade to a fork no earlier than the fork before. -/
structure UpgradeFrame (config : Config) {fork post : Fork} (pre : BeaconState preset fork)
    (after : BeaconState preset post) : Prop where
  forward : fork ≤ post
  -- It keeps the slot, the three checkpoints, the bits of justification and the block roots.
  slot : after.slot = pre.slot
  finalized : after.finalizedCheckpoint = pre.finalizedCheckpoint
  previousJustified : after.previousJustifiedCheckpoint = pre.previousJustifiedCheckpoint
  currentJustified : after.currentJustifiedCheckpoint = pre.currentJustifiedCheckpoint
  justificationBits : after.justificationBits = pre.justificationBits
  blockRoots : after.blockRoots = pre.blockRoots
  -- It also keeps the genesis validators root.
  genesisValidatorsRoot : after.genesisValidatorsRoot = pre.genesisValidatorsRoot
  -- The current fork version becomes the previous one.
  previousVersion : after.forkVersions.previousVersion = pre.forkVersions.currentVersion
  -- The new current version is that of the fork after.
  currentVersion : after.forkVersions.currentVersion = config.forkVersion post
  -- It never shrinks the registry.
  registryGrows : pre.validators.data.size ≤ after.validators.data.size
  -- Before PQ, the public keys of the validators before it are a prefix of the keys after it.
  --
  -- The upgrade to PQ writes the request form of a leanXMSS key in the key field of each validator.
  pubkeysPrefix : post < .pq → validatorKeys pre <+: validatorKeys after
  -- Before PQ, when no two validators share a key before it, none share a key after it.
  pubkeysDistinct : post < .pq → PubkeysDistinct pre → PubkeysDistinct after
  -- When each validator has one balance before it, each has one after it.
  balancesMatch : BalancesMatch pre → BalancesMatch after
  -- When each validator may withdraw no earlier than it exits before it, the same holds after it.
  exitsOrdered : ExitsOrdered pre → ExitsOrdered after
  -- Let the largest effective balances of the preset be whole numbers of increments.
  --
  -- When each effective balance is a whole number of increments before it, the same holds after it.
  aligned : MaxEffectiveBalancesAligned preset → EffectiveBalancesAligned pre →
    EffectiveBalancesAligned after
  -- From Altair, a target flag after it was a target flag at its position before.
  flags : ∀ (altair : .altair ≤ fork) (current : Bool) (position : Nat),
    TargetFlagAt (recentParticipation after (Nat.le_trans altair forward) current) position →
      TargetFlagAt (recentParticipation pre altair current) position
  -- It keeps the slashed flag at each position of the registry.
  slashed : ∀ position, slashedFlagAt after position = slashedFlagAt pre position
  -- When the next sweep of withdrawals starts inside the registry before it, it does after it.
  sweepStartInside : SweepStartInside pre → SweepStartInside after
  -- So does the next sweep of builders, inside the registry of builders.
  builderSweepStartInside : BuilderSweepStartInside pre → BuilderSweepStartInside after
  -- When each queued partial withdrawal names a validator before it, each does after it.
  partialWithdrawalsInside : PartialWithdrawalsInside pre → PartialWithdrawalsInside after
  -- When each position of the registry fits a 64-bit index before it, each does after it.
  registryIndexable : pre.RegistryIndexable → after.RegistryIndexable
  -- When each validator holds zero in the keys its layout omits before it, each does after it.
  keysOfFork : KeysOfFork pre → KeysOfFork after
  -- When each builder fits the layout of its fork before it, each does after it.
  builderKeysOfFork : BuilderKeysOfFork pre → BuilderKeysOfFork after

/-- An upgrade that carries the registry and both lists of flags as the same sequences. -/
theorem UpgradeFrame.of_carried
    -- The forks before and after, and the states before and after the upgrade.
    {fork post : Fork} {pre : BeaconState preset fork}
    {after : BeaconState preset post}
    -- The fork after is no earlier than the fork before.
    (forward : fork ≤ post) (beforePq : post < .pq)
    -- The slot stays.
    (slot : after.slot = pre.slot)
    -- The finalized checkpoint stays.
    (finalized : after.finalizedCheckpoint = pre.finalizedCheckpoint)
    -- The previous justified checkpoint stays.
    (previousJustified : after.previousJustifiedCheckpoint = pre.previousJustifiedCheckpoint)
    -- The current justified checkpoint stays.
    (currentJustified : after.currentJustifiedCheckpoint = pre.currentJustifiedCheckpoint)
    -- The justification bits stay.
    (justificationBits : after.justificationBits = pre.justificationBits)
    -- The roots of the recent blocks stay.
    (blockRoots : after.blockRoots = pre.blockRoots)
    -- The root of the genesis validators stays.
    (genesisValidatorsRoot : after.genesisValidatorsRoot = pre.genesisValidatorsRoot)
    -- The new previous version is the current version before.
    (previousVersion : after.forkVersions.previousVersion = pre.forkVersions.currentVersion)
    -- The new current version is that of the fork after.
    (currentVersion : after.forkVersions.currentVersion = config.forkVersion post)
    -- The registry stays as the same sequence.
    (validators : after.validators.data = pre.validators.data)
    -- The number of balances stays.
    (balances : after.balances.data.size = pre.balances.data.size)
    -- From Altair, both lists of flags stay as the same sequences.
    (participation : ∀ (altair : .altair ≤ fork) (current : Bool),
      (recentParticipation after (Nat.le_trans altair forward) current).data =
        (recentParticipation pre altair current).data)
    -- From Capella it carries the start of the sweep, or sets zero when the fork before is earlier.
    (sweepStart : ∀ capella : .shapella ≤ post, after.nextWithdrawalValidatorIndex capella =
      if early : .shapella ≤ fork then pre.nextWithdrawalValidatorIndex early else 0)
    -- From Gloas the sweep of builders starts at zero, or keeps its start in a registry no shorter.
    (builderSweepStart : ∀ gloas : .glamsterdam ≤ post,
      after.nextWithdrawalBuilderIndex gloas = 0 ∨ ∃ early : .glamsterdam ≤ fork,
        after.nextWithdrawalBuilderIndex gloas = pre.nextWithdrawalBuilderIndex early ∧
          (pre.builders early).data.size ≤ (after.builders gloas).data.size)
    -- From Electra it carries the queue, or sets an empty one when the fork before is earlier.
    (partialWithdrawals : ∀ electra : .pectra ≤ post,
      (after.pendingPartialWithdrawals electra).data =
        if early : .pectra ≤ fork then (pre.pendingPartialWithdrawals early).data else #[])
    -- Each builder after it fits the layout when each one before it does.
    (builderKeys : BuilderKeysOfFork pre → BuilderKeysOfFork after) :
    -- The step from `pre` to `after` keeps the frame of an upgrade.
    UpgradeFrame config pre after where
  forward := forward
  slot := slot
  finalized := finalized
  previousJustified := previousJustified
  currentJustified := currentJustified
  justificationBits := justificationBits
  blockRoots := blockRoots
  genesisValidatorsRoot := genesisValidatorsRoot
  previousVersion := previousVersion
  currentVersion := currentVersion
  registryGrows := by rw [validators]; exact Nat.le_refl _
  pubkeysPrefix _ := by unfold validatorKeys; rw [validators]; exact List.prefix_refl _
  pubkeysDistinct _ := by unfold PubkeysDistinct validatorKeys; rw [validators]; exact id
  balancesMatch holds := by
    unfold BalancesMatch at holds ⊢
    rw [balances, validators]
    exact holds
  exitsOrdered holds := by
    unfold ExitsOrdered at holds ⊢
    rw [validators]
    exact holds
  aligned _ holds := by
    unfold EffectiveBalancesAligned at holds ⊢
    rw [validators]
    exact holds
  flags altair current position flagged := by
    obtain ⟨flags, found, set⟩ := flagged
    exact ⟨flags, by rw [← participation altair current]; exact found, set⟩
  slashed _ := by unfold slashedFlagAt; rw [validators]
  sweepStartInside holds capella := by
    rw [sweepStart capella, validators]
    split
    · exact holds _
    · exact .inr rfl
  builderSweepStartInside holds gloas := by
    rcases builderSweepStart gloas with zero | ⟨early, start, grows⟩
    · exact .inr zero
    · rw [start]
      exact (holds early).imp (fun inside => Nat.lt_of_lt_of_le inside grows) id
  partialWithdrawalsInside holds electra entry member := by
    rw [partialWithdrawals electra] at member
    rw [validators]
    split at member
    · exact holds _ entry member
    · simp at member
  registryIndexable holds := by
    unfold BeaconState.RegistryIndexable at holds ⊢
    rw [validators]
    exact holds
  -- Both forks are before PQ, so both layouts omit the same keys.
  keysOfFork holds validator member := by
    rw [validators] at member
    have fits := holds validator member
    have notPq : ¬ Fork.pq ≤ post := Nat.not_le_of_lt beforePq
    have notPq' : ¬ Fork.pq ≤ fork := fun pq => notPq (Nat.le_trans pq forward)
    simp only [Validator.KeysAt, notPq, notPq', ↓reduceIte] at fits ⊢
    exact fits
  builderKeysOfFork := builderKeys

/-- An upgrade frame followed by a block frame of the new fork is an upgrade frame.

It needs the steps after the upgrade to keep every slashed flag, since a block frame may slash. -/
theorem UpgradeFrame.trans_blockFrame {fork post : Fork} {pre : BeaconState preset fork}
    {middle after : BeaconState preset post} (one : UpgradeFrame config pre middle)
    (two : BlockFrame middle after)
    (slashed : ∀ position, slashedFlagAt after position = slashedFlagAt middle position) :
    UpgradeFrame config pre after where
  forward := one.forward
  slot := two.slot.trans one.slot
  finalized := two.finalized.trans one.finalized
  previousJustified := two.previousJustified.trans one.previousJustified
  currentJustified := two.currentJustified.trans one.currentJustified
  justificationBits := two.justificationBits.trans one.justificationBits
  blockRoots := two.blockRoots.trans one.blockRoots
  genesisValidatorsRoot := two.genesisValidatorsRoot.trans one.genesisValidatorsRoot
  previousVersion := by rw [two.forkVersions]; exact one.previousVersion
  currentVersion := by rw [two.forkVersions]; exact one.currentVersion
  registryGrows := Nat.le_trans one.registryGrows two.registryGrows
  pubkeysPrefix early := (one.pubkeysPrefix early).trans two.pubkeysPrefix
  pubkeysDistinct early := two.pubkeysDistinct ∘ one.pubkeysDistinct early
  balancesMatch := two.balancesMatch ∘ one.balancesMatch
  exitsOrdered := two.exitsOrdered ∘ one.exitsOrdered
  aligned maxAligned := two.aligned maxAligned ∘ one.aligned maxAligned
  flags altair current position flagged :=
    one.flags altair current position (flagged.of_flagsKeptOrZero two.flags)
  slashed position := (slashed position).trans (one.slashed position)
  sweepStartInside := two.sweepStartInside ∘ one.sweepStartInside
  builderSweepStartInside := two.builderSweepStartInside ∘ one.builderSweepStartInside
  partialWithdrawalsInside := two.partialWithdrawalsInside ∘ one.partialWithdrawalsInside
  registryIndexable := two.registryIndexable ∘ one.registryIndexable
  keysOfFork := two.keysOfFork ∘ one.keysOfFork
  builderKeysOfFork := two.builderKeysOfFork ∘ one.builderKeysOfFork

/-- An upgrade frame carries the invariant from the state before to the state after. -/
theorem UpgradeFrame.invariant {fork post : Fork} {pre : BeaconState preset fork}
    {after : BeaconState preset post} (frame : UpgradeFrame config pre after)
    (holds : Invariant pre) : Invariant after where
  balancesMatch := frame.balancesMatch holds.balancesMatch
  exitsOrdered := frame.exitsOrdered holds.exitsOrdered
  ordered := by
    have := holds.ordered
    unfold CheckpointsOrdered at this ⊢
    rw [frame.finalized, frame.previousJustified, frame.currentJustified]
    exact this
  settled := by
    have := holds.settled
    unfold JustifiedSettled getPreviousEpoch getCurrentEpoch at this ⊢
    rw [frame.currentJustified, frame.slot]
    exact this
  aligned maxAligned := frame.aligned maxAligned (holds.aligned maxAligned)
  sweepStartInside := frame.sweepStartInside holds.sweepStartInside
  builderSweepStartInside := frame.builderSweepStartInside holds.builderSweepStartInside
  partialWithdrawalsInside := frame.partialWithdrawalsInside holds.partialWithdrawalsInside
  registryIndexable := frame.registryIndexable holds.registryIndexable
  keysOfFork := frame.keysOfFork holds.keysOfFork
  builderKeysOfFork := frame.builderKeysOfFork holds.builderKeysOfFork

/-! ## The upgrades -/

/-- An upgrade before Gloas carries the registry, the balances, the slot and the checkpoints. -/
theorem carryFields_spec
    -- The forks before and after, and the state before.
    {fork post : Fork} (pre : BeaconState preset fork)
    -- The fork after is later than the fork before.
    (upgrade : fork < post)
    -- The fork after is before Gloas.
    (before : post < .glamsterdam) :
    -- The registry stays.
    (carryFields config post pre upgrade before).validators.data = pre.validators.data ∧
      -- The balances stay.
      (carryFields config post pre upgrade before).balances.data = pre.balances.data ∧
      -- The slot stays.
      (carryFields config post pre upgrade before).slot = pre.slot ∧
      -- The finalized checkpoint stays.
      (carryFields config post pre upgrade before).finalizedCheckpoint =
        pre.finalizedCheckpoint ∧
      -- The current justified checkpoint stays.
      (carryFields config post pre upgrade before).currentJustifiedCheckpoint =
        pre.currentJustifiedCheckpoint ∧
      -- The fork version moves to that of the later fork at the current epoch.
      (carryFields config post pre upgrade before).forkVersions =
        { previousVersion := pre.forkVersions.currentVersion
          currentVersion := config.forkVersion post
          epoch := getCurrentEpoch pre } :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- An upgrade from Phase 0 gives each validator zero flags and a zero inactivity score. -/
theorem carryFields_of_lt_altair
    -- The forks before and after, and the state before.
    {fork post : Fork} (pre : BeaconState preset fork)
    -- The fork after is later than the fork before.
    (upgrade : fork < post)
    -- The fork after is before Gloas.
    (before : post < .glamsterdam)
    -- The fork before is Phase 0.
    (phase0 : fork < .altair)
    -- The fork after is Altair or later.
    (altair : .altair ≤ post) :
    -- Each validator has zero flags in the previous epoch.
    ((carryFields config post pre upgrade before).previousEpochParticipation altair).data =
        Array.replicate pre.validators.data.size 0 ∧
      -- Each validator has zero flags in the current epoch.
      ((carryFields config post pre upgrade before).currentEpochParticipation altair).data =
        Array.replicate pre.validators.data.size 0 ∧
      -- Each validator has a zero inactivity score.
      ((carryFields config post pre upgrade before).inactivityScores altair).data =
        Array.replicate pre.validators.data.size 0 := by
  have early : ¬Fork.altair ≤ fork := Nat.not_le_of_lt phase0
  simp [carryFields, early, zeroPerValidator]

/-- One translated attestation changes only the flags of the previous epoch, and keeps their count.
-/
theorem translateAttestation_spec {fork : Fork} {state after : BeaconState preset fork}
    {altair : .altair ≤ fork} {attestation : PendingAttestation preset}
    (computed : translateAttestation config state altair attestation = .ok after) :
    ∃ participation : EpochParticipation preset fork,
      after = { state with previousEpochParticipation := fun _ => participation } ∧
        participation.data.size = (state.previousEpochParticipation altair).data.size := by
  simp only [translateAttestation, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
  obtain ⟨_, -, _, -, participation, folded, rfl⟩ := computed
  refine ⟨participation, rfl, ?_⟩
  refine foldlM_ok_invariant
    (fun (list : EpochParticipation preset fork) =>
      list.data.size = (state.previousEpochParticipation altair).data.size)
    (fun list index list' same step => ?_) rfl folded
  split at step
  · cases step
    simpa using same
  · cases step

/-- A fold of translated attestations keeps every field but the flags of the previous epoch.

Those flags keep their count. -/
theorem foldlM_translateAttestation {fork : Fork} {altair : .altair ≤ fork}
    {attestations : List (PendingAttestation preset)} {state after : BeaconState preset fork}
    (computed : attestations.foldlM (fun state attestation =>
      translateAttestation config state altair attestation) state = .ok after) :
    ∃ participation : EpochParticipation preset fork,
      after = { state with previousEpochParticipation := fun _ => participation } ∧
        participation.data.size = (state.previousEpochParticipation altair).data.size := by
  refine foldlM_ok_invariant
    (fun (middle : BeaconState preset fork) => ∃ participation : EpochParticipation preset fork,
      middle = { state with previousEpochParticipation := fun _ => participation } ∧
        participation.data.size = (state.previousEpochParticipation altair).data.size)
    (fun middle attestation next holds step => ?_) ⟨_, rfl, rfl⟩ computed
  obtain ⟨participation, rfl, same⟩ := holds
  obtain ⟨participation', rfl, same'⟩ := translateAttestation_spec step
  exact ⟨participation', rfl, same'.trans same⟩

/-- The upgrade to Altair translates the pending attestations, from the carried fields.

It then sets both sync committees to one committee. -/
theorem upgradeToAltair_ok {pre : BeaconState preset .phase0}
    {after : BeaconState preset .altair} (computed : upgradeToAltair config pre = .ok after) :
    ∃ middle, (pre.previousEpochAttestations (by decide)).data.toList.foldlM
        (fun state attestation => translateAttestation config state (by decide) attestation)
        (carryFields config .altair pre (by decide) (by decide)) = .ok middle ∧
      ∃ committee, after = { middle with
        currentSyncCommittee := fun _ => committee, nextSyncCommittee := fun _ => committee } := by
  simp only [upgradeToAltair, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
  obtain ⟨middle, folded, _, -, rfl⟩ := computed
  rw [← Array.foldlM_toList] at folded
  exact ⟨middle, folded, _, rfl⟩

private theorem upgradeToAltair_frame_spec
    -- The Phase 0 state before and the Altair state after.
    {pre : BeaconState preset .phase0} {after : BeaconState preset .altair}
    -- The upgrade to Altair takes `pre` to `after`.
    (computed : upgradeToAltair config pre = .ok after) :
    -- The upgrade keeps the frame of an upgrade.
    UpgradeFrame config pre after ∧
      -- The registry stays.
      after.validators.data = pre.validators.data ∧
      -- The balances stay.
      after.balances.data = pre.balances.data ∧
      -- Each list of flags has one entry for each validator.
      (after.previousEpochParticipation (by decide)).data.size = pre.validators.data.size ∧
      (after.currentEpochParticipation (by decide)).data.size = pre.validators.data.size ∧
      -- The inactivity scores have one entry for each validator.
      (after.inactivityScores (by decide)).data.size = pre.validators.data.size ∧
      -- Both sync committees are the same committee.
      after.currentSyncCommittee (by decide) = after.nextSyncCommittee (by decide) ∧
      -- The fork version moves to Altair at the current epoch.
      after.forkVersions =
        { previousVersion := pre.forkVersions.currentVersion
          currentVersion := config.ALTAIR_FORK_VERSION
          epoch := getCurrentEpoch pre } := by
  obtain ⟨_, folded, _, rfl⟩ := upgradeToAltair_ok computed
  obtain ⟨participation, rfl, same⟩ := foldlM_translateAttestation folded
  obtain ⟨previous, current, scores⟩ := carryFields_of_lt_altair (config := config)
    (post := .altair) pre (by decide) (by decide) (by decide) (by decide)
  refine ⟨?_, rfl, rfl, ?_, ?_, ?_, rfl, rfl⟩
  · exact UpgradeFrame.of_carried (by decide) (by decide) rfl rfl rfl rfl rfl rfl rfl rfl rfl
      rfl rfl
      (fun altair => absurd altair (by decide)) (fun capella => absurd capella (by decide))
      (fun gloas => absurd gloas (by decide)) (fun electra => absurd electra (by decide))
      fun _ gloas => absurd gloas (by decide)
  · show participation.data.size = _
    rw [same, previous, Array.size_replicate]
  · show (_ : EpochParticipation preset .altair).data.size = _
    rw [current, Array.size_replicate]
  · show (_ : InactivityScores preset .altair).data.size = _
    rw [scores, Array.size_replicate]

/-- The upgrade to Altair keeps the registry and the balances. -/
theorem upgradeToAltair_spec
    -- The Phase 0 state before and the Altair state after.
    {pre : BeaconState preset .phase0} {after : BeaconState preset .altair}
    -- The upgrade to Altair takes `pre` to `after`.
    (computed : upgradeToAltair config pre = .ok after) :
    -- The registry stays.
    after.validators.data = pre.validators.data ∧
      -- The balances stay.
      after.balances.data = pre.balances.data ∧
      -- Each list of flags has one entry for each validator.
      (after.previousEpochParticipation (by decide)).data.size = pre.validators.data.size ∧
      (after.currentEpochParticipation (by decide)).data.size = pre.validators.data.size ∧
      -- The inactivity scores have one entry for each validator.
      (after.inactivityScores (by decide)).data.size = pre.validators.data.size ∧
      -- Both sync committees are the same committee.
      after.currentSyncCommittee (by decide) = after.nextSyncCommittee (by decide) ∧
      -- The fork version moves to Altair at the current epoch.
      after.forkVersions =
        { previousVersion := pre.forkVersions.currentVersion
          currentVersion := config.ALTAIR_FORK_VERSION
          epoch := getCurrentEpoch pre } :=
  (upgradeToAltair_frame_spec computed).2

/-- What each step of the Electra upgrade keeps.

It keeps the number of validators and of balances, the fork versions and the deposit start index.

It also keeps the slashed flag at each position of the registry.
-/
def ElectraKept {fork : Fork} (state after : BeaconState preset fork) : Prop :=
  SameSizes state after ∧ after.forkVersions = state.forkVersions ∧
    after.depositRequestsStartIndex = state.depositRequestsStartIndex ∧
    ∀ position, slashedFlagAt after position = slashedFlagAt state position

theorem ElectraKept.trans {fork : Fork} {first second third : BeaconState preset fork}
    (one : ElectraKept first second) (two : ElectraKept second third) :
    ElectraKept first third :=
  ⟨one.1.trans two.1, two.2.1.trans one.2.1, two.2.2.1.trans one.2.2.1,
    fun position => (two.2.2.2 position).trans (one.2.2.2 position)⟩

/-- From Electra: the steps of queueing a validator that is not yet active.

It reads the validator and its balance, and queues its balance as a deposit.

It then sets the balance and the effective balance to 0.

Its eligibility epoch becomes `FAR_FUTURE_EPOCH`, and the queue is stored. -/
theorem queuePreActivation_steps {fork : Fork} {state after : BeaconState preset fork}
    -- From Electra, the index of a validator.
    {electra : .pectra ≤ fork} {index : ValidatorIndex}
    -- Queueing the validator at `index` takes `state` to `after`.
    (computed : queuePreActivation state electra index = .ok after) :
    -- The validator at `index` is `validator`, and its balance is `balance`.
    ∃ validator balance pending inside mid,
      getValidator state index = .ok validator ∧ getBalance state index = .ok balance ∧
      -- The deposit of that balance joins the queue, which gives `pending`.
      appendWithinLimit (state.pendingDeposits electra)
          { pubkey := validator.pubkey
            withdrawalCredentials := validator.withdrawalCredentials
            amount := balance
            signature := Cryptography.Bls.Signatures.G2_POINT_AT_INFINITY
            slot := GENESIS_SLOT } = .ok pending ∧
      -- With the balance at 0, the effective balance is 0 and eligibility `FAR_FUTURE_EPOCH`.
      (state.putBalance index.toNat inside 0).setValidator index
          { validator with effectiveBalance := 0, activationEligibilityEpoch := FAR_FUTURE_EPOCH } =
        .ok mid ∧
      -- The result is that state with the queue `pending`.
      after = { mid with pendingDeposits := fun _ => pending } := by
  simp only [queuePreActivation, bind_ok_iff, liftAccessor_ok, pure, Except.pure,
    Except.ok.injEq] at computed
  obtain ⟨_, found, _, read, _, appended, _, set₁, _, set₂, rfl⟩ := computed
  obtain ⟨inside, rfl⟩ := setBalance_ok set₁
  exact ⟨_, _, _, inside, _, found, read, appended, set₂, rfl⟩

/-- From Electra: queueing a validator that is not yet active writes only three fields.

They are the registry, the balances and the pending deposits. -/
theorem queuePreActivation_writes {fork : Fork} {state after : BeaconState preset fork}
    {electra : .pectra ≤ fork} {index : ValidatorIndex}
    (computed : queuePreActivation state electra index = .ok after) :
    ∃ (validators : Validators preset fork) (balances : Balances preset fork)
      (pendingDeposits : Since .pectra fork (PendingDeposits preset fork)),
      after = { state with validators, balances, pendingDeposits } := by
  obtain ⟨_, _, _, _, _, -, -, -, set₂, rfl⟩ := queuePreActivation_steps computed
  obtain ⟨_, rfl⟩ := setValidator_ok set₂
  exact ⟨_, _, _, rfl⟩

theorem electraKept_queuePreActivation {fork : Fork} {state after : BeaconState preset fork}
    {electra : .pectra ≤ fork} {index : ValidatorIndex}
    (computed : queuePreActivation state electra index = .ok after) : ElectraKept state after := by
  obtain ⟨validator, _, _, inside, _, found, -, -, set₂, rfl⟩ :=
    queuePreActivation_steps computed
  have sizes₁ := sameSizes_putBalance state inside 0
  have sizes₂ := sameSizes_setValidator set₂
  rw [getValidator_eq_getValidatorAt] at found
  rw [setValidator_eq_setValidatorAt] at set₂
  -- The balance write keeps the registry, so the read of the validator holds after it.
  have flags := slashedFlagAt_setValidatorAt (old := validator) (by exact found) set₂ rfl
  obtain ⟨_, rfl⟩ := setValidatorAt_ok set₂
  exact ⟨sizes₁.trans (sizes₂.trans ⟨rfl, rfl⟩), rfl, rfl, flags⟩

/-- A successful queueing of a compounding excess takes one of two paths. -/
theorem queueCompoundingExcess_cases
    -- A fork, and the states before and after.
    {fork : Fork} {state after : BeaconState preset fork}
    -- From Electra, a position of the registry.
    {electra : .pectra ≤ fork} {index : Nat}
    -- Queueing the compounding excess at `index` takes `state` to `after`.
    (computed : queueCompoundingExcess state electra index = .ok after) :
    -- The state is kept.
    after = state ∨
      -- Or the index names a validator.
      ∃ validator, state.validators.data[index]? = some validator ∧
        -- That validator has compounding credentials.
        hasCompoundingWithdrawalCredential validator = true ∧
        -- And its excess balance is queued.
        queueExcessActiveBalance state electra index.toUInt64 = .ok after := by
  unfold queueCompoundingExcess at computed
  split at computed
  · rename_i validator found
    split at computed
    · exact .inr ⟨validator, found, by assumption, liftAccessor_ok.mp computed⟩
    · cases computed
      exact .inl rfl
  · cases computed
    exact .inl rfl

theorem electraKept_queueCompoundingExcess {fork : Fork} {state after : BeaconState preset fork}
    {electra : .pectra ≤ fork} {index : Nat}
    (computed : queueCompoundingExcess state electra index = .ok after) :
    ElectraKept state after := by
  rcases queueCompoundingExcess_cases computed with rfl | ⟨_, -, -, queued⟩
  · exact ⟨SameSizes.refl _, rfl, rfl, fun _ => rfl⟩
  · refine ⟨sameSizes_queueExcessActiveBalance queued, ?_⟩
    obtain ⟨_, rfl⟩ := queueExcessActiveBalance_writes queued
    exact ⟨rfl, rfl, fun _ => rfl⟩

/-- Queueing a validator that is not yet active keeps its key and its flag.

It changes no exit epoch. -/
theorem EpochFrameLaws.queuePreActivation {fork : Fork}
    {R : BeaconState preset fork → BeaconState preset fork → Prop} (laws : EpochFrameLaws R)
    (keep : ∀ {state after : BeaconState preset fork}, BlockFrame state after →
      after.validators = state.validators → R state after)
    {state after : BeaconState preset fork} {electra : .pectra ≤ fork} {index : ValidatorIndex}
    (computed : Consensus.queuePreActivation state electra index = .ok after) : R state after := by
  obtain ⟨validator, _, _, inside, _, found, -, -, set₂, rfl⟩ := queuePreActivation_steps computed
  have sizes := sameSizes_putBalance state inside 0
  exact laws.trans (keep (BlockFrame.of_validators sizes) rfl) <|
    laws.trans (laws.setValidator (old := validator) set₂ found rfl rfl
      (fun ordered => ordered validator (mem_of_getValidator found)) fun _ _ => UInt64.zero_mod)
      (keep (BlockFrame.of_validators ⟨rfl, rfl⟩) rfl)

theorem EpochFrameLaws.queueCompoundingExcess {fork : Fork}
    {R : BeaconState preset fork → BeaconState preset fork → Prop} (laws : EpochFrameLaws R)
    (keep : ∀ {state after : BeaconState preset fork}, BlockFrame state after →
      after.validators = state.validators → R state after)
    {state after : BeaconState preset fork} {electra : .pectra ≤ fork} {index : Nat}
    (computed : Consensus.queueCompoundingExcess state electra index = .ok after) :
    R state after := by
  rcases queueCompoundingExcess_cases computed with rfl | ⟨_, -, -, queued⟩
  · exact laws.refl _
  · exact laws.queueExcessActiveBalance keep queued

/-- Queueing a validator that is not yet active changes no exit epoch.

It keeps the block roots, and keeps each byte of flags or zeroes it. -/
theorem frame_queuePreActivation {fork : Fork} {state after : BeaconState preset fork}
    {electra : .pectra ≤ fork} {index : ValidatorIndex}
    (computed : queuePreActivation state electra index = .ok after) :
    BlockFrame state after :=
  blockEpochFrameLaws.queuePreActivation (fun frame _ => frame) computed

/-- Queueing the excess balance of a validator with compounding credentials keeps the frame.

It keeps the block roots, and keeps each byte of flags or zeroes it. -/
theorem frame_queueCompoundingExcess {fork : Fork} {state after : BeaconState preset fork}
    {electra : .pectra ≤ fork} {index : Nat}
    (computed : queueCompoundingExcess state electra index = .ok after) :
    BlockFrame state after :=
  blockEpochFrameLaws.queueCompoundingExcess (fun frame _ => frame) computed

private theorem upgradeToElectra_frame_spec
    -- The Deneb state before and the Electra state after.
    {pre : BeaconState preset .dencun} {after : BeaconState preset .pectra}
    -- The upgrade to Electra takes `pre` to `after`.
    (computed : upgradeToElectra config pre = .ok after) :
    -- The upgrade keeps the frame of an upgrade.
    UpgradeFrame config pre after ∧
      -- The number of validators stays.
      after.validators.data.size = pre.validators.data.size ∧
      -- The number of balances stays.
      after.balances.data.size = pre.balances.data.size ∧
      -- The start index of the deposit requests is unset.
      after.depositRequestsStartIndex (by decide) = UNSET_DEPOSIT_REQUESTS_START_INDEX ∧
      -- The fork version moves to Electra at the current epoch.
      after.forkVersions =
        { previousVersion := pre.forkVersions.currentVersion
          currentVersion := config.ELECTRA_FORK_VERSION
          epoch := getCurrentEpoch pre } := by
  simp only [upgradeToElectra, bind_ok_iff] at computed
  obtain ⟨_, -, _, -, _, -, _, -, middle, queued, compounded⟩ := computed
  have first := foldlM_ok_rel ElectraKept (fun s => ⟨SameSizes.refl s, rfl, rfl, fun _ => rfl⟩)
    ElectraKept.trans (fun _ _ _ step => electraKept_queuePreActivation step) queued
  have kept := foldlM_ok_invariant (ElectraKept _)
    (fun _ _ _ before step => before.trans (electraKept_queueCompoundingExcess step))
    first compounded
  obtain ⟨⟨validators, balances⟩, versions, start, flags⟩ := kept
  -- The two folds form one block frame, and they keep every slashed flag of the carried state.
  have frame : UpgradeFrame config pre after := by
    refine UpgradeFrame.trans_blockFrame ?_
      ((BlockFrame.foldlM (fun _ _ _ ok => frame_queuePreActivation ok) queued).trans
        (BlockFrame.foldlM (fun _ _ _ ok => frame_queueCompoundingExcess ok) compounded)) flags
    have altair : Fork.altair ≤ Fork.dencun := by decide
    exact UpgradeFrame.of_carried (by decide) (by decide) rfl rfl rfl rfl rfl rfl rfl rfl rfl
      rfl rfl
      (fun _ current => by cases current <;>
        simp [recentParticipation, carryFields, carryList, altair]) (fun _ => rfl)
      (fun gloas => absurd gloas (by decide)) (fun _ => rfl) fun _ gloas => absurd gloas (by decide)
  exact ⟨frame, validators, balances, congrFun start _, versions⟩

/-- The upgrade to Electra keeps the number of validators and of balances.

The index of the first deposit request starts unset, and the fork version moves to Electra. -/
theorem upgradeToElectra_spec
    -- The Deneb state before and the Electra state after.
    {pre : BeaconState preset .dencun} {after : BeaconState preset .pectra}
    -- The upgrade to Electra takes `pre` to `after`.
    (computed : upgradeToElectra config pre = .ok after) :
    -- The number of validators stays.
    after.validators.data.size = pre.validators.data.size ∧
      -- The number of balances stays.
      after.balances.data.size = pre.balances.data.size ∧
      -- The start index of the deposit requests is unset.
      after.depositRequestsStartIndex (by decide) = UNSET_DEPOSIT_REQUESTS_START_INDEX ∧
      -- The fork version moves to Electra at the current epoch.
      after.forkVersions =
        { previousVersion := pre.forkVersions.currentVersion
          currentVersion := config.ELECTRA_FORK_VERSION
          epoch := getCurrentEpoch pre } :=
  (upgradeToElectra_frame_spec computed).2

private theorem upgradeToFulu_frame_spec
    -- The Electra state before and the Fulu state after.
    {pre : BeaconState preset .pectra} {after : BeaconState preset .fusaka}
    -- The upgrade to Fulu takes `pre` to `after`.
    (computed : upgradeToFulu config pre = .ok after) :
    -- The upgrade keeps the frame of an upgrade.
    UpgradeFrame config pre after ∧
      -- The registry stays.
      after.validators.data = pre.validators.data ∧
      -- The balances stay.
      after.balances.data = pre.balances.data ∧
      -- The fork version moves to Fulu at the current epoch.
      after.forkVersions =
        { previousVersion := pre.forkVersions.currentVersion
          currentVersion := config.FULU_FORK_VERSION
          epoch := getCurrentEpoch pre } := by
  simp only [upgradeToFulu, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
  obtain ⟨_, -, rfl⟩ := computed
  have altair : Fork.altair ≤ Fork.pectra := by decide
  refine ⟨?_, rfl, rfl, rfl⟩
  exact UpgradeFrame.of_carried (by decide) (by decide) rfl rfl rfl rfl rfl rfl rfl rfl rfl
      rfl rfl
    (fun _ current => by
      cases current <;> simp [recentParticipation, carryFields, carryList, altair]) (fun _ => rfl)
    (fun gloas => absurd gloas (by decide)) (fun _ => rfl) fun _ gloas => absurd gloas (by decide)

/-- The upgrade to Fulu keeps the registry and the balances.

The fork version moves to Fulu. -/
theorem upgradeToFulu_spec {pre : BeaconState preset .pectra}
    {after : BeaconState preset .fusaka} (computed : upgradeToFulu config pre = .ok after) :
    after.validators.data = pre.validators.data ∧ after.balances.data = pre.balances.data ∧
      after.forkVersions =
        { previousVersion := pre.forkVersions.currentVersion
          currentVersion := config.FULU_FORK_VERSION
          epoch := getCurrentEpoch pre } :=
  (upgradeToFulu_frame_spec computed).2

/-- The upgrade carries the registry, the balances and the queues as the same sequences. -/
theorem upgradeGloasFields_lists
    -- The Fulu state before, and the root of the execution requests.
    (pre : BeaconState preset .fusaka) (requestsRoot : Root) :
    -- The registry stays.
    (upgradeGloasFields config pre requestsRoot).validators.data = pre.validators.data ∧
      -- The balances stay.
      (upgradeGloasFields config pre requestsRoot).balances.data = pre.balances.data ∧
      -- The queue of pending deposits stays.
      ((upgradeGloasFields config pre requestsRoot).pendingDeposits (by decide)).data =
        (pre.pendingDeposits (by decide)).data ∧
      -- The queue of pending partial withdrawals stays.
      ((upgradeGloasFields config pre requestsRoot).pendingPartialWithdrawals (by decide)).data =
        (pre.pendingPartialWithdrawals (by decide)).data ∧
      -- The queue of pending consolidations stays.
      ((upgradeGloasFields config pre requestsRoot).pendingConsolidations (by decide)).data =
        (pre.pendingConsolidations (by decide)).data ∧
      -- The lookahead of proposers stays.
      (upgradeGloasFields config pre requestsRoot).proposerLookahead (by decide) =
        pre.proposerLookahead (by decide) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The latest block hash and the latest bid's block hash are the latest payload's hash. -/
theorem upgradeGloasFields_payload
    -- The Fulu state before, and the root of the execution requests.
    (pre : BeaconState preset .fusaka) (requestsRoot : Root) :
    -- The latest block hash is that of the latest payload.
    (upgradeGloasFields config pre requestsRoot).latestBlockHash (by decide) =
        (pre.latestExecutionPayloadHeader (by decide)).blockHash ∧
      -- The block hash of the latest bid is that of the latest payload.
      ((upgradeGloasFields config pre requestsRoot).latestExecutionPayloadBid
        (by decide)).blockHash =
        (pre.latestExecutionPayloadHeader (by decide)).blockHash ∧
      -- The version moves to Gloas at the current epoch, and the Fulu version becomes previous.
      (upgradeGloasFields config pre requestsRoot).forkVersions =
        { previousVersion := pre.forkVersions.currentVersion
          currentVersion := config.GLOAS_FORK_VERSION
          epoch := getCurrentEpoch pre } :=
  ⟨rfl, rfl, rfl⟩

/-- One pending deposit stays in the queue, funds a builder with its amount, or is dropped. -/
theorem onboardDeposit_cases
    -- The keys of the validators.
    {validatorKeys : List BLSPubkey}
    -- The Gloas states before and after, the deposits kept before and after, and a deposit.
    {state after : BeaconState preset .glamsterdam} {kept kept' : Array PendingDeposit}
    {deposit : PendingDeposit}
    -- The onboarding of the deposit takes `(state, kept)` to `(after, kept')`.
    (computed : onboardDeposit config checks validatorKeys (state, kept) deposit =
      .ok (after, kept')) :
    -- The state stays, and the deposit stays in the queue.
    (after = state ∧ kept' = kept.push deposit) ∨
      -- Or the deposit leaves the queue, and the builder balances rise by its amount.
      (kept' = kept ∧ builderBalanceSum after (by decide) =
        builderBalanceSum state (by decide) + deposit.amount.toNat ∧
        -- Every field of the state but the builders stays.
        ∃ builders, after = { state with builders := builders }) ∨
      -- Or the state stays and the deposit is dropped.
      (after = state ∧ kept' = kept ∧
        -- It is dropped only when it has builder credentials.
        isBuilderWithdrawalCredential deposit.withdrawalCredentials = true ∧
        -- And an invalid signature.
        isValidDepositSignature config checks deposit.pubkey deposit.withdrawalCredentials
          deposit.amount deposit.signature = .ok false) := by
  dsimp only [onboardDeposit] at computed
  split at computed
  · cases computed
    exact .inl ⟨rfl, rfl⟩
  rename_i credential
  split at computed
  · -- A known builder adds the amount to its balance.
    rename_i index _
    obtain ⟨_, _, computed⟩ := bind_ok_iff.mp computed
    obtain ⟨balance, summed, rest⟩ := bind_ok_iff.mp computed
    rw [liftAccessor_ok, liftArith, mapError_ok_iff, addChecked_ok_iff] at summed
    cases rest
    refine .inr (.inl ⟨rfl, ?_, _, rfl⟩)
    have := builderBalanceSum_putBuilder (state := state) (gloas := by decide)
      (builder := { (state.builders (by decide)).data[index] with balance }) index.isLt
    simp only [Fin.getElem_fin] at summed this ⊢
    omega
  obtain ⟨valid, checked, rest⟩ := bind_ok_iff.mp computed
  split at rest
  · -- A new key with a valid signature becomes a builder.
    obtain ⟨_, added, rest⟩ := bind_ok_iff.mp rest
    cases rest
    refine .inr (.inl ⟨rfl, builderBalanceSum_addBuilderToRegistry added, ?_⟩)
    simp only [addBuilderToRegistry, bind_ok_iff] at added
    obtain ⟨_, _, added⟩ := added
    split at added
    · cases added
      exact ⟨_, rfl⟩
    · cases added
      exact ⟨_, rfl⟩
  rename_i invalid
  split at rest
  · cases rest
    exact .inl ⟨rfl, rfl⟩
  obtain ⟨pending, -, rest⟩ := bind_ok_iff.mp rest
  split at rest
  · cases rest
    exact .inl ⟨rfl, rfl⟩
  · cases rest
    simp only [Bool.not_eq_true] at invalid
    subst invalid
    refine .inr (.inr ⟨rfl, rfl, ?_, checked⟩)
    simpa using credential

/-- A pending deposit without builder credentials stays in the queue, whatever its key. -/
theorem onboardDeposit_of_not_builder_credential {validatorKeys : List BLSPubkey}
    {state : BeaconState preset .glamsterdam} {kept : Array PendingDeposit}
    {deposit : PendingDeposit}
    (plain : isBuilderWithdrawalCredential deposit.withdrawalCredentials = false) :
    onboardDeposit config checks validatorKeys (state, kept) deposit =
      .ok (state, kept.push deposit) := by
  simp [onboardDeposit, plain, pure, Except.pure]

/-- A fold of the onboarding over some pending deposits changes only the builders of the state. -/
theorem foldlM_onboardDeposit
    -- The keys of the validators.
    {validatorKeys : List BLSPubkey} :
    -- For some deposits, the Gloas states before and after, and the deposits kept.
    ∀ {deposits : List PendingDeposit} {state after : BeaconState preset .glamsterdam}
      {kept kept' : Array PendingDeposit},
      -- The onboarding of the deposits takes `(state, kept)` to `(after, kept')`.
      deposits.foldlM (onboardDeposit config checks validatorKeys) (state, kept) =
          .ok (after, kept') →
      -- Every field of the state but the builders stays.
      (∃ builders, after = { state with builders := builders }) ∧
        -- The builder balances and the kept deposits rise by at most the deposits folded.
        builderBalanceSum after (by decide) + pendingAmount kept'.toList ≤
          builderBalanceSum state (by decide) + pendingAmount kept.toList +
            pendingAmount deposits := by
  intro deposits
  induction deposits with
  | nil =>
    intro state after kept kept' folded
    cases folded
    exact ⟨⟨_, rfl⟩, by simp [pendingAmount]⟩
  | cons deposit rest ih =>
    intro state after kept kept' folded
    rw [List.foldlM_cons] at folded
    obtain ⟨⟨middle, middleKept⟩, step, folded⟩ := bind_ok_iff.mp folded
    obtain ⟨⟨builders, rfl⟩, bound⟩ := ih folded
    have amounts : pendingAmount (deposit :: rest) =
        deposit.amount.toNat + pendingAmount rest := by simp [pendingAmount]
    rcases onboardDeposit_cases step with ⟨rfl, rfl⟩ | ⟨rfl, funded, builders', rfl⟩ |
        ⟨rfl, rfl, -⟩
    · refine ⟨⟨_, rfl⟩, ?_⟩
      have pushed : pendingAmount (kept.push deposit).toList =
          pendingAmount kept.toList + deposit.amount.toNat := by simp [pendingAmount]
      simp only [builderBalanceSum] at bound ⊢
      omega
    · refine ⟨⟨_, rfl⟩, ?_⟩
      simp only [builderBalanceSum] at bound funded ⊢
      omega
    · refine ⟨⟨_, rfl⟩, ?_⟩
      simp only [builderBalanceSum] at bound ⊢
      omega

/-- One step of the onboarding keeps every builder fitting the layout of Gloas. -/
theorem onboardDeposit_builderKeys {validatorKeys : List BLSPubkey}
    {state after : BeaconState preset .glamsterdam} {kept kept' : Array PendingDeposit}
    {deposit : PendingDeposit}
    (computed : onboardDeposit config checks validatorKeys (state, kept) deposit =
      .ok (after, kept'))
    (keys : BuilderKeysOfFork state) : BuilderKeysOfFork after := by
  dsimp only [onboardDeposit] at computed
  split at computed
  · cases computed
    exact keys
  split at computed
  · -- A known builder keeps its keys, with a new balance.
    obtain ⟨_, _, computed⟩ := bind_ok_iff.mp computed
    obtain ⟨_, _, rest⟩ := bind_ok_iff.mp computed
    cases rest
    exact keys.putBuilder _ (keys.getElem (by decide) _)
  obtain ⟨_, _, rest⟩ := bind_ok_iff.mp computed
  split at rest
  · -- Before PQ a new builder gets the zero leanXMSS key.
    obtain ⟨_, added, rest⟩ := bind_ok_iff.mp rest
    cases rest
    exact addBuilderToRegistry_builderKeys added (fun pq => absurd pq (by decide)) keys
  split at rest
  · cases rest
    exact keys
  obtain ⟨_, -, rest⟩ := bind_ok_iff.mp rest
  split at rest
  all_goals
    cases rest
    exact keys

/-- A fold of the onboarding keeps every builder fitting the layout of Gloas. -/
theorem foldlM_onboardDeposit_builderKeys {validatorKeys : List BLSPubkey} :
    ∀ {deposits : List PendingDeposit} {state after : BeaconState preset .glamsterdam}
      {kept kept' : Array PendingDeposit},
      deposits.foldlM (onboardDeposit config checks validatorKeys) (state, kept) =
          .ok (after, kept') →
      BuilderKeysOfFork state → BuilderKeysOfFork after := by
  intro deposits
  induction deposits with
  | nil =>
    intro state after kept kept' folded keys
    cases folded
    exact keys
  | cons deposit rest ih =>
    intro state after kept kept' folded keys
    rw [List.foldlM_cons] at folded
    obtain ⟨⟨middle, middleKept⟩, step, folded⟩ := bind_ok_iff.mp folded
    exact ih folded (onboardDeposit_builderKeys step keys)

/-- The onboarding keeps every builder fitting the layout of Gloas. -/
theorem onboardBuildersFromPendingDeposits_builderKeys
    {state after : BeaconState preset .glamsterdam}
    (computed : onboardBuildersFromPendingDeposits config checks state = .ok after)
    (keys : BuilderKeysOfFork state) : BuilderKeysOfFork after := by
  unfold onboardBuildersFromPendingDeposits at computed
  obtain ⟨⟨folded, kept⟩, foldedOk, rest⟩ := bind_ok_iff.mp computed
  cases rest
  rw [← Array.foldlM_toList] at foldedOk
  have folded := foldlM_onboardDeposit_builderKeys foldedOk keys
  exact folded

/-- One pending deposit adds at most one entry to the builders and the queue together.

It stays in the queue, tops up a builder, makes a builder, or is dropped. -/
theorem onboardDeposit_builders_le {validatorKeys : List BLSPubkey}
    {state after : BeaconState preset .glamsterdam} {kept kept' : Array PendingDeposit}
    {deposit : PendingDeposit}
    (computed : onboardDeposit config checks validatorKeys (state, kept) deposit =
      .ok (after, kept')) :
    (after.builders (by decide)).data.size + kept'.size ≤
      (state.builders (by decide)).data.size + kept.size + 1 := by
  dsimp only [onboardDeposit] at computed
  split at computed
  · cases computed
    simp only [Array.size_push]
    omega
  split at computed
  · -- A top-up changes a builder in place.
    obtain ⟨_, _, computed⟩ := bind_ok_iff.mp computed
    obtain ⟨_, _, rest⟩ := bind_ok_iff.mp computed
    cases rest
    simp [BeaconState.putBuilder]
  obtain ⟨_, _, rest⟩ := bind_ok_iff.mp computed
  split at rest
  · obtain ⟨_, added, rest⟩ := bind_ok_iff.mp rest
    cases rest
    have := (builders_size_addBuilderToRegistry added).2
    omega
  split at rest
  · cases rest
    simp only [Array.size_push]
    omega
  obtain ⟨_, -, rest⟩ := bind_ok_iff.mp rest
  split at rest
  · cases rest
    simp only [Array.size_push]
    omega
  · cases rest
    omega

/-- A fold of the onboarding adds at most one entry to the builders and the queue per deposit. -/
theorem foldlM_onboardDeposit_builders_le {validatorKeys : List BLSPubkey} :
    ∀ {deposits : List PendingDeposit} {state after : BeaconState preset .glamsterdam}
      {kept kept' : Array PendingDeposit},
      deposits.foldlM (onboardDeposit config checks validatorKeys) (state, kept) =
          .ok (after, kept') →
      (after.builders (by decide)).data.size + kept'.size ≤
        (state.builders (by decide)).data.size + kept.size + deposits.length := by
  intro deposits
  induction deposits with
  | nil =>
    intro state after kept kept' folded
    cases folded
    simp
  | cons deposit rest ih =>
    intro state after kept kept' folded
    rw [List.foldlM_cons] at folded
    obtain ⟨⟨middle, middleKept⟩, step, folded⟩ := bind_ok_iff.mp folded
    have := onboardDeposit_builders_le step
    have := ih folded
    simp only [List.length_cons]
    omega

/-- A fold of the onboarding keeps the queue it starts with, then a sublist of the deposits. -/
theorem foldlM_onboardDeposit_sublist {validatorKeys : List BLSPubkey} :
    ∀ {deposits : List PendingDeposit} {state after : BeaconState preset .glamsterdam}
      {kept kept' : Array PendingDeposit},
      deposits.foldlM (onboardDeposit config checks validatorKeys) (state, kept) =
          .ok (after, kept') →
      ∃ stayed, kept'.toList = kept.toList ++ stayed ∧ List.Sublist stayed deposits := by
  intro deposits
  induction deposits with
  | nil =>
    intro state after kept kept' folded
    cases folded
    exact ⟨[], by simp, List.Sublist.slnil⟩
  | cons deposit rest ih =>
    intro state after kept kept' folded
    rw [List.foldlM_cons] at folded
    obtain ⟨⟨middle, middleKept⟩, step, folded⟩ := bind_ok_iff.mp folded
    obtain ⟨stayed, eq, sub⟩ := ih folded
    -- A deposit either stays at the end of the queue or leaves it.
    rcases onboardDeposit_cases step with ⟨-, rfl⟩ | ⟨rfl, -⟩ | ⟨-, rfl, -⟩
    · exact ⟨deposit :: stayed, by simpa using eq, sub.cons_cons deposit⟩
    all_goals exact ⟨stayed, eq, sub.cons deposit⟩

/-- The onboarding keeps a sublist of the pending deposits, in their order. -/
theorem onboardBuildersFromPendingDeposits_sublist {state after : BeaconState preset .glamsterdam}
    (computed : onboardBuildersFromPendingDeposits config checks state = .ok after) :
    List.Sublist (after.pendingDeposits (by decide)).data.toList
      (state.pendingDeposits (by decide)).data.toList := by
  unfold onboardBuildersFromPendingDeposits at computed
  obtain ⟨⟨folded, kept⟩, foldedOk, rest⟩ := bind_ok_iff.mp computed
  cases rest
  rw [← Array.foldlM_toList] at foldedOk
  obtain ⟨stayed, eq, sub⟩ := foldlM_onboardDeposit_sublist foldedOk
  simpa [eq] using sub

/-- The onboarding changes only the builders and the queue of pending deposits. -/
theorem onboardBuildersFromPendingDeposits_spec
    -- The Gloas states before and after.
    {state after : BeaconState preset .glamsterdam}
    -- The onboarding of the builders takes `state` to `after`.
    (computed : onboardBuildersFromPendingDeposits config checks state = .ok after) :
    -- Every field but the builders and the queue of pending deposits stays.
    (∃ builders pendingDeposits,
        after = { state with builders := builders, pendingDeposits := pendingDeposits }) ∧
      -- The builder balances and the queue together hold at most what they held before.
      builderBalanceSum after (by decide) +
          pendingAmount ((after.pendingDeposits (by decide)).data.toList) ≤
        builderBalanceSum state (by decide) +
          pendingAmount ((state.pendingDeposits (by decide)).data.toList) := by
  unfold onboardBuildersFromPendingDeposits at computed
  obtain ⟨⟨folded, kept⟩, foldedOk, rest⟩ := bind_ok_iff.mp computed
  cases rest
  rw [← Array.foldlM_toList] at foldedOk
  obtain ⟨⟨builders, rfl⟩, bound⟩ := foldlM_onboardDeposit foldedOk
  refine ⟨⟨builders, _, rfl⟩, ?_⟩
  simp only [builderBalanceSum, pendingAmount] at bound ⊢
  simpa using bound

/-- The upgrade to Gloas carries the fields, sets the window, and then onboards the builders.

The builder balances and the queue after the upgrade hold at most the pending deposits before it. -/
theorem upgradeToGloas_steps
    -- The Fulu state before and the Gloas state after.
    {pre : BeaconState preset .fusaka} {after : BeaconState preset .glamsterdam}
    -- The upgrade to Gloas takes `pre` to `after`.
    (computed : upgradeToGloas config checks pre = .ok after) :
    -- There is a root, a window, builders and a queue of pending deposits.
    ∃ root window builders pending,
      -- The upgrade carries the fields with that root and window, and those builders and queue.
      after = { upgradeGloasFields config pre root with
        ptcWindow := fun _ => window, builders := builders, pendingDeposits := pending } ∧
      -- The builder balances and the queue hold at most the pending deposits of `pre`.
      builderBalanceSum after (by decide) +
          pendingAmount ((after.pendingDeposits (by decide)).data.toList) ≤
        pendingAmount ((pre.pendingDeposits (by decide)).data.toList) := by
  unfold upgradeToGloas at computed
  obtain ⟨root, -, rest⟩ := bind_ok_iff.mp computed
  obtain ⟨window, -, onboarded⟩ := bind_ok_iff.mp rest
  obtain ⟨⟨builders, pending, rfl⟩, funded⟩ := onboardBuildersFromPendingDeposits_spec onboarded
  -- The upgrade starts with no builder.
  have empty : builderBalanceSum { upgradeGloasFields config pre root with
      ptcWindow := fun _ => window } (by decide) = 0 := rfl
  rw [empty, Nat.zero_add] at funded
  exact ⟨root, window, builders, pending, rfl, funded⟩

private theorem upgradeToGloas_frame_spec
    -- The Fulu state before and the Gloas state after.
    {pre : BeaconState preset .fusaka}
    {after : BeaconState preset .glamsterdam}
    -- The upgrade to Gloas takes `pre` to `after`.
    (computed : upgradeToGloas config checks pre = .ok after) :
    -- The upgrade keeps the frame of an upgrade.
    UpgradeFrame config pre after ∧
      -- The registry stays.
      after.validators.data = pre.validators.data ∧
      -- The balances stay.
      after.balances.data = pre.balances.data ∧
      -- The latest block hash is the hash of the latest payload.
      after.latestBlockHash (by decide) =
        (pre.latestExecutionPayloadHeader (by decide)).blockHash ∧
      -- The block hash of the latest bid is the hash of the latest payload.
      (after.latestExecutionPayloadBid (by decide)).blockHash =
        (pre.latestExecutionPayloadHeader (by decide)).blockHash ∧
      -- The fork version moves to Gloas at the current epoch.
      after.forkVersions =
        { previousVersion := pre.forkVersions.currentVersion
          currentVersion := config.GLOAS_FORK_VERSION
          epoch := getCurrentEpoch pre } := by
  unfold upgradeToGloas at computed
  obtain ⟨root, -, rest⟩ := bind_ok_iff.mp computed
  obtain ⟨window, -, onboarded⟩ := bind_ok_iff.mp rest
  -- The onboarding starts from no builder, and each builder it adds fits the layout of Gloas.
  have keys := onboardBuildersFromPendingDeposits_builderKeys onboarded fun _ _ member => by
    simp [upgradeGloasFields] at member
  obtain ⟨⟨builders, pending, rfl⟩, -⟩ := onboardBuildersFromPendingDeposits_spec onboarded
  refine ⟨?_, rfl, rfl, rfl, rfl, rfl⟩
  exact UpgradeFrame.of_carried (by decide) (by decide) rfl rfl rfl rfl rfl rfl rfl rfl rfl
      rfl rfl
    (fun _ current => by cases current <;> rfl) (fun _ => rfl) (fun _ => .inl rfl) (fun _ => rfl)
    fun _ => keys

/-- The upgrade of a Fulu state keeps its registry and balances, and the hash of its payload. -/
theorem upgradeToGloas_spec
    -- The Fulu state before and the Gloas state after.
    {pre : BeaconState preset .fusaka}
    {after : BeaconState preset .glamsterdam}
    -- The upgrade to Gloas takes `pre` to `after`.
    (computed : upgradeToGloas config checks pre = .ok after) :
    -- The registry stays.
    after.validators.data = pre.validators.data ∧
      -- The balances stay.
      after.balances.data = pre.balances.data ∧
      -- The latest block hash is the hash of the latest payload.
      after.latestBlockHash (by decide) =
        (pre.latestExecutionPayloadHeader (by decide)).blockHash ∧
      -- The block hash of the latest bid is the hash of the latest payload.
      (after.latestExecutionPayloadBid (by decide)).blockHash =
        (pre.latestExecutionPayloadHeader (by decide)).blockHash ∧
      -- The fork version moves to Gloas at the current epoch.
      after.forkVersions =
        { previousVersion := pre.forkVersions.currentVersion
          currentVersion := config.GLOAS_FORK_VERSION
          epoch := getCurrentEpoch pre } :=
  (upgradeToGloas_frame_spec computed).2

/-- The upgrade of a Fulu state keeps its slot, its queue of consolidations and its deposit carry.

Onboarding the builders changes only the builders and the queue of pending deposits. -/
theorem upgradeToGloas_kept {pre : BeaconState preset .fusaka}
    {after : BeaconState preset .glamsterdam}
    (computed : upgradeToGloas config checks pre = .ok after) :
    after.slot = pre.slot ∧
      (after.pendingConsolidations (by decide)).data =
        (pre.pendingConsolidations (by decide)).data ∧
      after.depositBalanceToConsume (by decide) = pre.depositBalanceToConsume (by decide) := by
  obtain ⟨root, window, builders, pending, rfl, -⟩ := upgradeToGloas_steps computed
  exact ⟨rfl, rfl, rfl⟩

/-- The upgrade of a Fulu state keeps its lookahead of proposers. -/
theorem upgradeToGloas_proposerLookahead {pre : BeaconState preset .fusaka}
    {after : BeaconState preset .glamsterdam}
    (computed : upgradeToGloas config checks pre = .ok after) :
    after.proposerLookahead (by decide) = pre.proposerLookahead (by decide) := by
  obtain ⟨root, window, builders, pending, rfl, -⟩ := upgradeToGloas_steps computed
  rfl

/-- The upgrade of a Fulu state keeps its queue of partial withdrawals. -/
theorem upgradeToGloas_pendingPartialWithdrawals {pre : BeaconState preset .fusaka}
    {after : BeaconState preset .glamsterdam}
    (computed : upgradeToGloas config checks pre = .ok after) :
    (after.pendingPartialWithdrawals (by decide)).data =
      (pre.pendingPartialWithdrawals (by decide)).data := by
  obtain ⟨root, window, builders, pending, rfl, -⟩ := upgradeToGloas_steps computed
  rfl

/-- The upgrade of a Fulu state keeps a sublist of its pending deposits, in their order.

The deposits that leave the queue fund a builder, top one up, or are dropped. -/
theorem upgradeToGloas_pendingDeposits_sublist {pre : BeaconState preset .fusaka}
    {after : BeaconState preset .glamsterdam}
    (computed : upgradeToGloas config checks pre = .ok after) :
    List.Sublist (after.pendingDeposits (by decide)).data.toList
      (pre.pendingDeposits (by decide)).data.toList := by
  unfold upgradeToGloas at computed
  obtain ⟨root, -, rest⟩ := bind_ok_iff.mp computed
  obtain ⟨window, -, onboarded⟩ := bind_ok_iff.mp rest
  exact onboardBuildersFromPendingDeposits_sublist onboarded

/-- The upgrade of a Fulu state makes at most one builder for each pending deposit that leaves.

The builders and the pending deposits after it number at most the pending deposits before it. -/
theorem upgradeToGloas_builders_le {pre : BeaconState preset .fusaka}
    {after : BeaconState preset .glamsterdam}
    (computed : upgradeToGloas config checks pre = .ok after) :
    (after.builders (by decide)).data.size + (after.pendingDeposits (by decide)).data.size ≤
      (pre.pendingDeposits (by decide)).data.size := by
  unfold upgradeToGloas at computed
  obtain ⟨root, -, rest⟩ := bind_ok_iff.mp computed
  obtain ⟨window, -, onboarded⟩ := bind_ok_iff.mp rest
  unfold onboardBuildersFromPendingDeposits at onboarded
  obtain ⟨⟨folded, kept⟩, foldedOk, rest⟩ := bind_ok_iff.mp onboarded
  cases rest
  rw [← Array.foldlM_toList] at foldedOk
  have := foldlM_onboardDeposit_builders_le foldedOk
  simpa only [ge_iff_le, upgradeGloasFields, toGloasList, UInt64.toNat_mod, List.size_toArray,
    List.length_nil, Nat.add_zero, Array.length_toList, Nat.zero_add] using this

/-- The upgrade to Gloas starts with no pending payment and no pending withdrawal of a builder.

The latest bid of the upgraded state has no value. -/
theorem upgradeToGloas_builderFields {pre : BeaconState preset .fusaka}
    {after : BeaconState preset .glamsterdam}
    (computed : upgradeToGloas config checks pre = .ok after) :
    (after.builderPendingPayments (by decide)).elements = Vector.replicate _ .empty ∧
      (after.builderPendingWithdrawals (by decide)).data = #[] ∧
      (after.latestExecutionPayloadBid (by decide)).value = 0 := by
  obtain ⟨root, window, builders, pending, rfl, -⟩ := upgradeToGloas_steps computed
  exact ⟨rfl, rfl, rfl⟩

/-- After the upgrade to Gloas, the payload of a recent slot counts as available.

The one exception is the fork slot: its bit is the only one that is clear. -/
theorem upgradeToGloas_executionPayloadAvailability {pre : BeaconState preset .fusaka}
    {after : BeaconState preset .glamsterdam}
    (computed : upgradeToGloas config checks pre = .ok after)
    (i : Fin preset.SLOTS_PER_HISTORICAL_ROOT.toNat) :
    (after.executionPayloadAvailability (by decide)).bits[i] = true ↔
      i.val ≠ (pre.slot % preset.SLOTS_PER_HISTORICAL_ROOT).toNat := by
  obtain ⟨root, window, builders, pending, rfl, -⟩ := upgradeToGloas_steps computed
  simp [upgradeGloasFields]

/-- The upgraded bid keeps every field of the Gloas bid. -/
theorem upgradeBidToHeze_spec
    -- A Gloas bid.
    (bid : ExecutionPayloadBid preset .glamsterdam) :
    -- The hash and the root of the parent block stay.
    (upgradeBidToHeze bid).parentBlockHash = bid.parentBlockHash ∧
      (upgradeBidToHeze bid).parentBlockRoot = bid.parentBlockRoot ∧
      -- The block hash stays.
      (upgradeBidToHeze bid).blockHash = bid.blockHash ∧
      -- The RANDAO mix, the fee recipient and the gas limit stay.
      (upgradeBidToHeze bid).prevRandao = bid.prevRandao ∧
      (upgradeBidToHeze bid).feeRecipient = bid.feeRecipient ∧
      (upgradeBidToHeze bid).gasLimit = bid.gasLimit ∧
      -- The builder and the slot stay.
      (upgradeBidToHeze bid).builderIndex = bid.builderIndex ∧
      (upgradeBidToHeze bid).slot = bid.slot ∧
      -- The value and the execution payment stay.
      (upgradeBidToHeze bid).value = bid.value ∧
      (upgradeBidToHeze bid).executionPayment = bid.executionPayment ∧
      -- The blob commitments stay as the same sequence.
      (upgradeBidToHeze bid).blobKzgCommitments.data = bid.blobKzgCommitments.data ∧
      -- The root of the execution requests stays.
      (upgradeBidToHeze bid).executionRequestsRoot = bid.executionRequestsRoot :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Two Gloas bids with the same upgraded bid are equal. -/
theorem upgradeBidToHeze_injective :
    Function.Injective (upgradeBidToHeze (preset := preset)) := by
  rintro ⟨_, _, _, _, _, _, _, _, _, _, ⟨data, bound⟩, _⟩
    ⟨_, _, _, _, _, _, _, _, _, _, ⟨data', bound'⟩, _⟩ same
  simp only [upgradeBidToHeze, carryBid] at same
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := same
  rfl

/-- The upgrade to Heze carries the registry, the balances, the scores and the queues. -/
theorem upgradeHezeFields_lists
    -- The Gloas state before.
    (pre : BeaconState preset .glamsterdam) :
    -- Each list keeps its elements, in order: first the registry.
    (upgradeHezeFields config pre).validators.data = pre.validators.data ∧
      -- The balances.
      (upgradeHezeFields config pre).balances.data = pre.balances.data ∧
      -- Both lists of flags.
      ((upgradeHezeFields config pre).previousEpochParticipation (by decide)).data =
        (pre.previousEpochParticipation (by decide)).data ∧
      ((upgradeHezeFields config pre).currentEpochParticipation (by decide)).data =
        (pre.currentEpochParticipation (by decide)).data ∧
      -- The inactivity scores.
      ((upgradeHezeFields config pre).inactivityScores (by decide)).data =
        (pre.inactivityScores (by decide)).data ∧
      -- The queue of pending deposits.
      ((upgradeHezeFields config pre).pendingDeposits (by decide)).data =
        (pre.pendingDeposits (by decide)).data ∧
      -- The queue of pending partial withdrawals.
      ((upgradeHezeFields config pre).pendingPartialWithdrawals (by decide)).data =
        (pre.pendingPartialWithdrawals (by decide)).data ∧
      -- The queue of pending consolidations.
      ((upgradeHezeFields config pre).pendingConsolidations (by decide)).data =
        (pre.pendingConsolidations (by decide)).data ∧
      -- The withdrawals that the payload of the latest block must apply.
      ((upgradeHezeFields config pre).payloadExpectedWithdrawals (by decide)).data =
        (pre.payloadExpectedWithdrawals (by decide)).data :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The upgrade to Heze keeps every field of a Gloas state whose type does not change. -/
theorem upgradeHezeFields_kept
    -- The Gloas state before.
    (pre : BeaconState preset .glamsterdam) :
    -- The state `post` after the upgrade.
    let post := upgradeHezeFields config pre
    -- The genesis time and the root of the genesis validators stay.
    post.genesisTime = pre.genesisTime ∧
      post.genesisValidatorsRoot = pre.genesisValidatorsRoot ∧
      -- The slot stays.
      post.slot = pre.slot ∧
      -- The fork version moves to Heze at the current epoch, and Gloas becomes the previous one.
      post.forkVersions =
        { previousVersion := pre.forkVersions.currentVersion
          currentVersion := config.HEZE_FORK_VERSION
          epoch := getCurrentEpoch pre } ∧
      -- The latest block header, and the roots of the recent blocks and states, stay.
      post.latestBlockHeader = pre.latestBlockHeader ∧
      post.blockRoots = pre.blockRoots ∧
      post.stateRoots = pre.stateRoots ∧
      -- The historical roots, the mixes and the slashings stay.
      post.historicalRoots = pre.historicalRoots ∧
      post.randaoMixes = pre.randaoMixes ∧
      post.slashings = pre.slashings ∧
      -- The justification bits and the three checkpoints stay.
      post.justificationBits = pre.justificationBits ∧
      post.previousJustifiedCheckpoint = pre.previousJustifiedCheckpoint ∧
      post.currentJustifiedCheckpoint = pre.currentJustifiedCheckpoint ∧
      post.finalizedCheckpoint = pre.finalizedCheckpoint ∧
      -- Both sync committees stay.
      post.currentSyncCommittee (by decide) = pre.currentSyncCommittee (by decide) ∧
      post.nextSyncCommittee (by decide) = pre.nextSyncCommittee (by decide) ∧
      -- The latest block hash stays.
      post.latestBlockHash (by decide) = pre.latestBlockHash (by decide) ∧
      -- The next withdrawal index and the start of the sweep of validators stay.
      post.nextWithdrawalIndex (by decide) = pre.nextWithdrawalIndex (by decide) ∧
      post.nextWithdrawalValidatorIndex (by decide) =
        pre.nextWithdrawalValidatorIndex (by decide) ∧
      -- The historical summaries stay.
      post.historicalSummaries (by decide) = pre.historicalSummaries (by decide) ∧
      -- The balances left to consume by deposits and exits, and the earliest exit epoch, stay.
      post.depositBalanceToConsume (by decide) = pre.depositBalanceToConsume (by decide) ∧
      post.exitBalanceToConsume (by decide) = pre.exitBalanceToConsume (by decide) ∧
      post.earliestExitEpoch (by decide) = pre.earliestExitEpoch (by decide) ∧
      -- The balance left to consume by consolidations, and their earliest epoch, stay.
      post.consolidationBalanceToConsume (by decide) =
        pre.consolidationBalanceToConsume (by decide) ∧
      post.earliestConsolidationEpoch (by decide) = pre.earliestConsolidationEpoch (by decide) ∧
      -- The lookahead of proposers stays.
      post.proposerLookahead (by decide) = pre.proposerLookahead (by decide) ∧
      -- The builders and the start of their sweep stay.
      post.builders (by decide) = pre.builders (by decide) ∧
      post.nextWithdrawalBuilderIndex (by decide) = pre.nextWithdrawalBuilderIndex (by decide) ∧
      -- The availability of the payloads stays.
      post.executionPayloadAvailability (by decide) =
        pre.executionPayloadAvailability (by decide) ∧
      -- The pending payments and withdrawals of builders stay.
      post.builderPendingPayments (by decide) = pre.builderPendingPayments (by decide) ∧
      post.builderPendingWithdrawals (by decide) = pre.builderPendingWithdrawals (by decide) ∧
      -- The latest bid is the upgraded Gloas bid.
      post.latestExecutionPayloadBid (by decide) =
        upgradeBidToHeze (pre.latestExecutionPayloadBid (by decide)) ∧
      -- The window of payload timeliness committees stays.
      post.ptcWindow (by decide) = pre.ptcWindow (by decide) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The upgrade to Heze always succeeds, with the carried fields. -/
theorem upgradeToHeze_ok_iff {pre : BeaconState preset .glamsterdam}
    {post : BeaconState preset .hegota} :
    upgradeToHeze config pre = .ok post ↔ post = upgradeHezeFields config pre := by
  simp only [upgradeToHeze, pure, Except.pure, Except.ok.injEq, eq_comm]

/-! ## Each upgrade is an upgrade frame -/

/-- An upgrade that carries the fields before Gloas is an upgrade frame. -/
theorem upgradeFrame_carryFields {fork post : Fork} (pre : BeaconState preset fork)
    (upgrade : fork < post) (before : post < .glamsterdam) :
    UpgradeFrame config pre (carryFields config post pre upgrade before) :=
  UpgradeFrame.of_carried (Nat.le_of_lt upgrade) (Nat.lt_trans before (by decide)) rfl rfl rfl rfl
    rfl rfl rfl rfl rfl rfl rfl
    (fun altair current => by
      cases current <;> simp [recentParticipation, carryFields, altair, carryList]) (fun _ => rfl)
    (fun gloas => absurd gloas (Nat.not_le_of_lt before)) (fun _ => by
      simp only [carryFields]
      split <;> rfl) fun _ gloas => absurd gloas (Nat.not_le_of_lt before)

/-- The upgrade to Altair is an upgrade frame, with no flags before it to keep. -/
theorem upgradeFrame_upgradeToAltair {pre : BeaconState preset .phase0}
    {after : BeaconState preset .altair} (computed : upgradeToAltair config pre = .ok after) :
    UpgradeFrame config pre after :=
  (upgradeToAltair_frame_spec computed).1

/-- The upgrade to Electra is an upgrade frame. -/
theorem upgradeFrame_upgradeToElectra {pre : BeaconState preset .dencun}
    {after : BeaconState preset .pectra} (computed : upgradeToElectra config pre = .ok after) :
    UpgradeFrame config pre after :=
  (upgradeToElectra_frame_spec computed).1

/-- The upgrade to Fulu is an upgrade frame. -/
theorem upgradeFrame_upgradeToFulu {pre : BeaconState preset .pectra}
    {after : BeaconState preset .fusaka} (computed : upgradeToFulu config pre = .ok after) :
    UpgradeFrame config pre after :=
  (upgradeToFulu_frame_spec computed).1

/-- The upgrade to Gloas is an upgrade frame. -/
theorem upgradeFrame_upgradeToGloas {pre : BeaconState preset .fusaka}
    {after : BeaconState preset .glamsterdam}
    (computed : upgradeToGloas config checks pre = .ok after) : UpgradeFrame config pre after :=
  (upgradeToGloas_frame_spec computed).1

/-- The upgrade to Heze is an upgrade frame. -/
theorem upgradeFrame_upgradeToHeze {pre : BeaconState preset .glamsterdam}
    {after : BeaconState preset .hegota} (computed : upgradeToHeze config pre = .ok after) :
    UpgradeFrame config pre after := by
  obtain rfl := upgradeToHeze_ok_iff.mp computed
  exact UpgradeFrame.of_carried (by decide) (by decide) rfl rfl rfl rfl rfl rfl rfl rfl rfl
      rfl rfl
    (fun _ current => by cases current <;> rfl) (fun _ => rfl)
    (fun _ => .inr ⟨by decide, rfl, Nat.le_refl _⟩) (fun _ => rfl)
    -- Both forks are before PQ, so a carried builder fits the Heze layout as it did the Gloas one.
    fun keys gloas builder member =>
      (Builder.keysAt_iff_of_lt_pq (by decide) (by decide)).mp (keys (by decide) builder member)

/-! ## The invariant across an upgrade -/

/-- A carry-over upgrade before Gloas keeps the invariant and the finalized checkpoint. -/
theorem carryFields_invariant {fork post : Fork} {pre : BeaconState preset fork}
    (upgrade : fork < post) (before : post < .glamsterdam) (holds : Invariant pre) :
    Invariant (carryFields config post pre upgrade before) ∧
      (carryFields config post pre upgrade before).finalizedCheckpoint = pre.finalizedCheckpoint :=
  have frame := upgradeFrame_carryFields (config := config) pre upgrade before
  ⟨frame.invariant holds, frame.finalized⟩

/-- The upgrade to Altair keeps the invariant and the finalized checkpoint. -/
theorem upgradeToAltair_invariant {pre : BeaconState preset .phase0}
    {after : BeaconState preset .altair} (holds : Invariant pre)
    (computed : upgradeToAltair config pre = .ok after) :
    Invariant after ∧ after.finalizedCheckpoint = pre.finalizedCheckpoint := by
  have frame := upgradeFrame_upgradeToAltair computed
  exact ⟨frame.invariant holds, frame.finalized⟩

/-- The upgrade to Electra keeps the invariant and the finalized checkpoint.

It moves no exit epoch, and keeps one balance for each validator. -/
theorem upgradeToElectra_invariant {pre : BeaconState preset .dencun}
    {after : BeaconState preset .pectra} (holds : Invariant pre)
    (computed : upgradeToElectra config pre = .ok after) :
    Invariant after ∧ after.finalizedCheckpoint = pre.finalizedCheckpoint := by
  have frame := upgradeFrame_upgradeToElectra computed
  exact ⟨frame.invariant holds, frame.finalized⟩

/-- The upgrade to Fulu keeps the invariant and the finalized checkpoint. -/
theorem upgradeToFulu_invariant {pre : BeaconState preset .pectra}
    {after : BeaconState preset .fusaka} (holds : Invariant pre)
    (computed : upgradeToFulu config pre = .ok after) :
    Invariant after ∧ after.finalizedCheckpoint = pre.finalizedCheckpoint := by
  have frame := upgradeFrame_upgradeToFulu computed
  exact ⟨frame.invariant holds, frame.finalized⟩

/-- The upgrade to Gloas keeps the invariant and the finalized checkpoint.

The onboarding of builders changes only the builders and the queue of pending deposits. -/
theorem upgradeToGloas_invariant {pre : BeaconState preset .fusaka}
    {after : BeaconState preset .glamsterdam} (holds : Invariant pre)
    (computed : upgradeToGloas config checks pre = .ok after) :
    Invariant after ∧ after.finalizedCheckpoint = pre.finalizedCheckpoint := by
  have frame := upgradeFrame_upgradeToGloas computed
  exact ⟨frame.invariant holds, frame.finalized⟩

/-- The upgrade to Heze keeps the invariant and the finalized checkpoint. -/
theorem upgradeToHeze_invariant {pre : BeaconState preset .glamsterdam}
    {after : BeaconState preset .hegota} (holds : Invariant pre)
    (computed : upgradeToHeze config pre = .ok after) :
    Invariant after ∧ after.finalizedCheckpoint = pre.finalizedCheckpoint := by
  have frame := upgradeFrame_upgradeToHeze computed
  exact ⟨frame.invariant holds, frame.finalized⟩

/-! ## Hysteresis across an upgrade -/

end EthLib.Consensus
