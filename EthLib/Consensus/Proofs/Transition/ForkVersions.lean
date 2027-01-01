module

public import EthLib.Consensus.Proofs.ForkSchedule
public import EthLib.Consensus.Proofs.Transition.Chain
public import EthLib.Consensus.Proofs.Transition.ForkBoundary
public import EthLib.Consensus.Proofs.Transition.Genesis
import EthLib.Consensus.Proofs.Transition.TargetSlots

/-!
# Proofs: the fork versions and the genesis validators root along a chain

A slot and a block keep the fork versions and the genesis validators root of a state.

An upgrade moves the current version to the previous one, and writes the version of its fork.

So a property of the fork and of the fork versions holds along a chain when each upgrade keeps it.

The genesis state that deposits build holds the genesis version twice, the version of Phase 0.

So along a chain from it, a state reads the version of its fork or of the consensus fork before.
-/

@[expose] public section

namespace EthLib.Consensus

open Base

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-- Advancing a state by any number of slots keeps its fork versions. -/
theorem advanceSlots_forkVersions {fork : Fork} :
    ∀ {count : Nat} {state after : BeaconState preset fork},
      advanceSlots config checks count state = .ok after →
        after.forkVersions = state.forkVersions :=
  relation_of_advanceSlots (fun s t => t.forkVersions = s.forkVersions) (fun _ => rfl)
    (fun one two => two.trans one) (fun ok => (advanceSlot_kept ok).1)

/-- The transition of a block keeps the fork versions. -/
theorem stateTransition_forkVersions {fork : Fork} {engine : ExecutionEngine preset fork}
    {state after : BeaconState preset fork} {signed : SignedBeaconBlock preset fork}
    {validateResult : Bool}
    (computed : stateTransition config checks engine state signed validateResult = .ok after) :
    after.forkVersions = state.forkVersions := by
  obtain ⟨run, rfl⟩ := stateTransition_steps computed
  exact (frame_processBlock run.block.processedOk).forkVersions.trans
    (advanceSlots_forkVersions (processSlots_ok_iff.mp run.advancedOk).2)

/-- One step of a chain keeps a property of the fork and of the fork versions. -/
theorem chainStep_forkVersions {property : Fork → ForkVersions → Prop}
    -- Each upgrade that is due keeps the property, from the fork before it to the fork after it.
    (upgrade : ∀ {pre : ForkedBeaconState preset}
      {post : {post : ForkedBeaconState preset // pre.fork < post.fork}},
      upgradeNext config checks pre = .ok post → upgradeDue config pre = true →
      property pre.fork pre.state.forkVersions →
      property post.val.fork post.val.state.forkVersions)
    {forked after : ForkedBeaconState preset}
    -- One step of a chain goes from `forked` to `after`.
    (step : ChainStep config checks forked after)
    -- The state before the step meets the property.
    (holds : property forked.fork forked.state.forkVersions) :
    -- The state after the step meets it.
    property after.fork after.state.forkVersions := by
  cases step with
  | slot computed =>
    -- One slot keeps the fork versions, and the upgrades due at the slot it reaches follow.
    obtain ⟨advanced, advancedOk, upgraded⟩ := bind_ok_iff.mp computed
    refine processUpgrades_induction_due
      (property := fun forked => property forked.fork forked.state.forkVersions)
      (fun due holds stepOk => upgrade stepOk due holds) ?_ upgraded
    show property forked.fork advanced.forkVersions
    rw [(advanceSlot_kept advancedOk).1]
    exact holds
  | @block blockFork blockState blockAfter engine signed _ computed =>
    obtain ⟨blockRun, rfl⟩ := applySignedBlock_steps computed
    have blockOk := blockRun.processedOk
    show property blockFork blockRun.result.forkVersions
    rw [(frame_processBlock blockOk).forkVersions]
    exact holds

/-- Along a run of steps of a chain, a property of the fork and of the fork versions holds. -/
theorem chainSteps_forkVersions {property : Fork → ForkVersions → Prop}
    -- Each upgrade that is due keeps the property, from the fork before it to the fork after it.
    (upgrade : ∀ {pre : ForkedBeaconState preset}
      {post : {post : ForkedBeaconState preset // pre.fork < post.fork}},
      upgradeNext config checks pre = .ok post → upgradeDue config pre = true →
      property pre.fork pre.state.forkVersions →
      property post.val.fork post.val.state.forkVersions)
    {first last : ForkedBeaconState preset}
    -- Steps of a chain lead from `first` to `last`.
    (steps : Relation.ReflTransGen (ChainStep config checks) first last)
    -- The first state meets the property.
    (holds : property first.fork first.state.forkVersions) :
    -- The last state meets it.
    property last.fork last.state.forkVersions := by
  induction steps with
  | refl => exact holds
  | tail _ step more => exact chainStep_forkVersions upgrade step more

/-- The genesis state that deposits build holds the genesis version twice, from epoch 0. -/
theorem initializeBeaconStateFromEth1_forkVersions {fork : Fork} {eth1BlockHash : Hash32}
    {eth1Timestamp : UInt64} {deposits : Array Deposit} {state : BeaconState preset fork}
    -- The genesis fork is Phase 0.
    {phase0 : fork = .phase0}
    -- The genesis state is built at Phase 0 from an eth1 block and deposits.
    (computed :
      initializeBeaconStateFromEth1 config checks eth1BlockHash eth1Timestamp deposits phase0 =
        .ok state) :
    -- The versions of the genesis state are the genesis version twice, from the genesis epoch.
    state.forkVersions =
      { previousVersion := config.GENESIS_FORK_VERSION
        currentVersion := config.GENESIS_FORK_VERSION
        epoch := GENESIS_EPOCH } := by
  obtain ⟨_, _, activated, _, frame, rfl⟩ := initializeBeaconStateFromEth1_frame computed
  exact frame.forkVersions

/-- An upgrade writes the current version before it as the previous version of the state.

It writes the version of its fork as the current version, and the current epoch as its epoch. -/
theorem upgradeNext_forkVersions {pre : ForkedBeaconState preset}
    {post : {post : ForkedBeaconState preset // pre.fork < post.fork}}
    (computed : upgradeNext config checks pre = .ok post) :
    post.val.state.forkVersions =
      { previousVersion := pre.state.forkVersions.currentVersion
        currentVersion := config.forkVersion post.val.fork
        epoch := getCurrentEpoch pre.state } := by
  obtain ⟨fork, state⟩ := pre
  cases fork
  case phase0 =>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨_, upgraded, rfl⟩ := computed
    exact (upgradeToAltair_spec upgraded).2.2.2.2.2.2
  case altair | bellatrix | shapella =>
    simp only [upgradeNext, pure, Except.pure, Except.ok.injEq] at computed
    subst computed
    rfl
  case dencun =>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨_, upgraded, rfl⟩ := computed
    exact (upgradeToElectra_spec upgraded).2.2.2
  case pectra =>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨_, upgraded, rfl⟩ := computed
    exact (upgradeToFulu_spec upgraded).2.2
  case fusaka =>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨_, upgraded, rfl⟩ := computed
    exact (upgradeToGloas_spec upgraded).2.2.2.2
  case glamsterdam =>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨_, upgraded, rfl⟩ := computed
    obtain rfl := upgradeToHeze_ok_iff.mp upgraded
    rfl
  all_goals
    simp only [upgradeNext] at computed
    cases computed

/-- A fork before Altair has the genesis fork version. -/
theorem forkVersion_of_lt_altair {fork : Fork} (before : fork < .altair) :
    config.forkVersion fork = config.GENESIS_FORK_VERSION := by
  cases fork <;> first | rfl | exact absurd before (by decide)

/-- The versions that a chain from a genesis of deposits holds at a fork.

At Phase 0 it is the genesis version twice, from epoch 0.

At a later fork the previous version is that of the fork before it, and the current one its own.

The epoch is the one of the config at which the fork is due. -/
private def ForkEntry (config : Config) (fork : Fork) (versions : ForkVersions) : Prop :=
  (fork = .phase0 ∧
      versions =
        { previousVersion := config.GENESIS_FORK_VERSION
          currentVersion := config.GENESIS_FORK_VERSION
          epoch := GENESIS_EPOCH }) ∨
    ∃ previous epoch, config.nextConsensusFork previous = some (fork, epoch) ∧
      versions =
        { previousVersion := config.forkVersion previous
          currentVersion := config.forkVersion fork
          epoch }

/-- A fork follows at most one fork in the fork schedule, at one epoch. -/
private theorem nextConsensusFork_unique {previous other fork : Fork} {epoch later : Epoch}
    (one : config.nextConsensusFork previous = some (fork, epoch))
    (two : config.nextConsensusFork other = some (fork, later)) :
    previous = other ∧ epoch = later := by
  cases previous <;>
    simp only [Config.nextConsensusFork, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at one <;>
    obtain ⟨rfl, rfl⟩ := one <;>
    cases other <;> simp_all [Config.nextConsensusFork]

/-- A fork that follows another in the fork schedule is Altair or later. -/
private theorem altair_le_of_nextConsensusFork {previous fork : Fork} {epoch : Epoch}
    (next : config.nextConsensusFork previous = some (fork, epoch)) : .altair ≤ fork := by
  cases previous <;>
    simp only [Config.nextConsensusFork, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at next <;>
    obtain ⟨rfl, -⟩ := next <;> decide

/-- An upgrade that is due keeps the versions equal to the entry of the fork. -/
private theorem forkEntry_upgrade {pre : ForkedBeaconState preset}
    {post : {post : ForkedBeaconState preset // pre.fork < post.fork}}
    (computed : upgradeNext config checks pre = .ok post) (due : upgradeDue config pre = true)
    (holds : ForkEntry config pre.fork pre.state.forkVersions) :
    ForkEntry config post.val.fork post.val.state.forkVersions := by
  have versions := upgradeNext_forkVersions computed
  have fork := upgradeNext_fork computed
  -- The upgrade is due at the epoch of the next fork.
  have next : config.nextConsensusFork pre.fork = some
    (post.val.fork, getCurrentEpoch pre.state) := by
    cases found : config.nextConsensusFork pre.fork with
    | none => simp [found] at fork
    | some entry =>
      obtain ⟨nextConsensusFork, epoch⟩ := entry
      rw [found] at fork
      simp only [Option.map_some, Option.some.injEq] at fork
      simp only [upgradeDue, found, Bool.and_eq_true, Option.any_some, beq_iff_eq] at due
      simp [fork, getCurrentEpoch, due.2]
  refine .inr ⟨pre.fork, getCurrentEpoch pre.state, next, ?_⟩
  rw [versions]
  rcases holds with ⟨early, same⟩ | ⟨previous, epoch, -, same⟩
  · -- A fork before Altair has the genesis version.
    rw [same, forkVersion_of_lt_altair (lt_altair_of_phase0 early)]
  · rw [same]

/-- Along a chain from the genesis state of deposits, each state holds the entry of its fork. -/
private theorem forkEntry_of_genesis_chainSteps {fork : Fork} {eth1BlockHash : Hash32}
    {eth1Timestamp : UInt64} {deposits : Array Deposit} {genesis : BeaconState preset fork}
    {last : ForkedBeaconState preset}
    -- The genesis fork is Phase 0.
    {phase0 : fork = .phase0}
    -- The genesis state is built at Phase 0 from an eth1 block and deposits.
    (initialized :
      initializeBeaconStateFromEth1 config checks eth1BlockHash eth1Timestamp deposits phase0 =
        .ok genesis)
    -- Steps of a chain lead from genesis to `last`.
    (steps : Relation.ReflTransGen (ChainStep config checks) ⟨fork, genesis⟩ last) :
    -- The last state holds the versions of the entry of its fork.
    ForkEntry config last.fork last.state.forkVersions :=
  chainSteps_forkVersions (property := ForkEntry config)
    (fun computed due holds => forkEntry_upgrade computed due holds) steps
    (.inl ⟨phase0, initializeBeaconStateFromEth1_forkVersions initialized⟩)

/-- After the upgrades due at genesis, each state of a chain holds the entry of its fork. -/
private theorem forkEntry_of_launched_chainSteps {fork : Fork} {eth1BlockHash : Hash32}
    {eth1Timestamp : UInt64} {deposits : Array Deposit} {genesis : BeaconState preset fork}
    {launched last : ForkedBeaconState preset}
    -- The genesis fork is Phase 0.
    {phase0 : fork = .phase0}
    -- The genesis state is built at Phase 0 from an eth1 block and deposits.
    (initialized :
      initializeBeaconStateFromEth1 config checks eth1BlockHash eth1Timestamp deposits phase0 =
        .ok genesis)
    -- The upgrades due at the slot of genesis take it to `launched`.
    (upgraded : processUpgrades config checks ⟨fork, genesis⟩ = .ok launched)
    -- Steps of a chain lead from `launched` to `last`.
    (steps : Relation.ReflTransGen (ChainStep config checks) launched last) :
    -- The last state holds the versions of the entry of its fork.
    ForkEntry config last.fork last.state.forkVersions :=
  chainSteps_forkVersions (property := ForkEntry config)
    (fun computed due holds => forkEntry_upgrade computed due holds) steps
    (processUpgrades_induction_due
      (property := fun forked => ForkEntry config forked.fork forked.state.forkVersions)
      (fun due holds computed => forkEntry_upgrade computed due holds)
      (.inl ⟨phase0, initializeBeaconStateFromEth1_forkVersions initialized⟩)
      upgraded)

/-- A fork has one entry. -/
private theorem ForkEntry.unique {fork : Fork} {one two : ForkVersions}
    (entryA : ForkEntry config fork one) (entryB : ForkEntry config fork two) : one = two := by
  rcases entryA with ⟨earlyA, sameA⟩ | ⟨previous, epoch, nextA, sameA⟩ <;>
    rcases entryB with ⟨earlyB, sameB⟩ | ⟨other, later, nextB, sameB⟩
  · rw [sameA, sameB]
  · exact absurd (altair_le_of_nextConsensusFork nextB)
      (Nat.not_le_of_lt (lt_altair_of_phase0 earlyA))
  · exact absurd (altair_le_of_nextConsensusFork nextA)
      (Nat.not_le_of_lt (lt_altair_of_phase0 earlyB))
  · obtain ⟨rfl, rfl⟩ := nextConsensusFork_unique nextA nextB
    rw [sameA, sameB]

/-- After the upgrades due at genesis, a state holds the version of its fork as current. -/
theorem currentVersion_of_launched_chainSteps {fork : Fork} {eth1BlockHash : Hash32}
    {eth1Timestamp : UInt64} {deposits : Array Deposit} {genesis : BeaconState preset fork}
    {launched last : ForkedBeaconState preset}
    -- The genesis fork is Phase 0.
    {phase0 : fork = .phase0}
    -- The genesis state is built at Phase 0 from an eth1 block and deposits.
    (initialized :
      initializeBeaconStateFromEth1 config checks eth1BlockHash eth1Timestamp deposits phase0 =
        .ok genesis)
    -- The upgrades due at the slot of genesis take it to `launched`.
    (upgraded : processUpgrades config checks ⟨fork, genesis⟩ = .ok launched)
    -- Steps of a chain lead from `launched` to `last`.
    (steps : Relation.ReflTransGen (ChainStep config checks) launched last) :
    -- The current version of the last state is that of its fork.
    last.state.forkVersions.currentVersion = config.forkVersion last.fork := by
  rcases forkEntry_of_launched_chainSteps initialized upgraded steps with
    ⟨early, same⟩ | ⟨previous, epoch, next, same⟩
  · rw [same, early]
    rfl
  · rw [same]

/-- After the upgrades due at genesis, a state records the first epoch of its fork. -/
theorem activationEpoch_of_launched_chainSteps {fork : Fork} {eth1BlockHash : Hash32}
    {eth1Timestamp : UInt64} {deposits : Array Deposit} {genesis : BeaconState preset fork}
    {launched last : ForkedBeaconState preset}
    -- The genesis fork is Phase 0.
    {phase0 : fork = .phase0}
    -- The genesis state is built at Phase 0 from an eth1 block and deposits.
    (initialized :
      initializeBeaconStateFromEth1 config checks eth1BlockHash eth1Timestamp deposits phase0 =
        .ok genesis)
    -- The upgrades due at the slot of genesis take it to `launched`.
    (upgraded : processUpgrades config checks ⟨fork, genesis⟩ = .ok launched)
    -- Steps of a chain lead from `launched` to `last`.
    (steps : Relation.ReflTransGen (ChainStep config checks) launched last) :
    -- The epoch that the last state records is the first epoch of its fork in the config.
    config.activationEpoch last.fork = some last.state.forkVersions.epoch := by
  rcases forkEntry_of_launched_chainSteps initialized upgraded steps with
    ⟨early, same⟩ | ⟨previous, epoch, next, same⟩
  · rw [same, early]
    rfl
  · rw [same]
    exact (Config.nextConsensusFork_activationEpoch next).2

/-- Two states at one fork hold the same versions, on chains from one launched genesis. -/
theorem forkVersions_eq_of_fork_of_launched {fork0 : Fork} {eth1BlockHash : Hash32}
    {eth1Timestamp : UInt64} {deposits : Array Deposit} {genesis : BeaconState preset fork0}
    {launched a b : ForkedBeaconState preset}
    -- The genesis fork is Phase 0.
    {phase0 : fork0 = .phase0}
    -- The genesis state is built at Phase 0 from an eth1 block and deposits.
    (initialized :
      initializeBeaconStateFromEth1 config checks eth1BlockHash eth1Timestamp deposits phase0 =
        .ok genesis)
    -- The upgrades due at the slot of genesis take it to `launched`.
    (upgraded : processUpgrades config checks ⟨fork0, genesis⟩ = .ok launched)
    -- Steps of a chain lead from `launched` to `a`.
    (toA : Relation.ReflTransGen (ChainStep config checks) launched a)
    -- Steps of a chain lead from `launched` to `b`.
    (toB : Relation.ReflTransGen (ChainStep config checks) launched b)
    -- The two states are at the same fork.
    (same : a.fork = b.fork) :
    -- The states `a` and `b` hold the same versions.
    a.state.forkVersions = b.state.forkVersions :=
  (same ▸ forkEntry_of_launched_chainSteps initialized upgraded toA :
    ForkEntry config b.fork a.state.forkVersions).unique
      (forkEntry_of_launched_chainSteps initialized upgraded toB)

/-- Two states that chains from one genesis of deposits reach at one fork hold the same versions. -/
theorem forkVersions_eq_of_fork {fork0 : Fork} {eth1BlockHash : Hash32} {eth1Timestamp : UInt64}
    {deposits : Array Deposit} {genesis : BeaconState preset fork0}
    {a b : ForkedBeaconState preset}
    -- The genesis fork is Phase 0.
    {phase0 : fork0 = .phase0}
    -- The genesis state is built at Phase 0 from an eth1 block and deposits.
    (initialized :
      initializeBeaconStateFromEth1 config checks eth1BlockHash eth1Timestamp deposits phase0 =
        .ok genesis)
    -- Steps of a chain lead from genesis to `a`.
    (toA : Relation.ReflTransGen (ChainStep config checks) ⟨fork0, genesis⟩ a)
    -- Steps of a chain lead from genesis to `b`.
    (toB : Relation.ReflTransGen (ChainStep config checks) ⟨fork0, genesis⟩ b)
    -- The two states are at the same fork.
    (same : a.fork = b.fork) :
    -- The states `a` and `b` hold the same versions.
    a.state.forkVersions = b.state.forkVersions :=
  (same ▸ forkEntry_of_genesis_chainSteps initialized toA :
    ForkEntry config b.fork a.state.forkVersions).unique
      (forkEntry_of_genesis_chainSteps initialized toB)

/-- A state one fork later reads the version that a state of the fork before reads at an epoch.

The epoch is before the upgrade, and not before the start of the earlier fork. -/
theorem versionAt_eq_of_nextConsensusFork {fork0 : Fork} {eth1BlockHash : Hash32}
    {eth1Timestamp : UInt64} {deposits : Array Deposit} {genesis : BeaconState preset fork0}
    {earlier later : ForkedBeaconState preset} {upgrade epoch : Epoch}
    -- The genesis fork is Phase 0.
    {phase0 : fork0 = .phase0}
    -- The genesis state is built at Phase 0 from an eth1 block and deposits.
    (initialized :
      initializeBeaconStateFromEth1 config checks eth1BlockHash eth1Timestamp deposits phase0 =
        .ok genesis)
    -- Steps of a chain lead from genesis to `earlier`.
    (toEarlier : Relation.ReflTransGen (ChainStep config checks) ⟨fork0, genesis⟩ earlier)
    -- Steps of a chain lead from genesis to `later`.
    (toLater : Relation.ReflTransGen (ChainStep config checks) ⟨fork0, genesis⟩ later)
    -- The fork of `later` follows that of `earlier`, from the epoch `upgrade`.
    (next : config.nextConsensusFork earlier.fork = some (later.fork, upgrade))
    -- The epoch is before the upgrade.
    (before : epoch < upgrade)
    -- The epoch is not before the epoch that `earlier` records for its own fork.
    (started : earlier.state.forkVersions.epoch ≤ epoch) :
    -- Both states read the same version at the epoch.
    later.state.forkVersions.versionAt epoch = earlier.state.forkVersions.versionAt epoch := by
  rcases forkEntry_of_genesis_chainSteps initialized toLater with
    ⟨early, -⟩ | ⟨previous, first, nextLater, versionsLater⟩
  · exact absurd (altair_le_of_nextConsensusFork next)
      (Nat.not_le_of_lt (lt_altair_of_phase0 early))
  · -- The fork before that of `later` is that of `earlier`, and `later` reads it before `upgrade`.
    obtain ⟨rfl, rfl⟩ := nextConsensusFork_unique nextLater next
    have readLater :
        later.state.forkVersions.versionAt epoch = config.forkVersion earlier.fork := by
      simp [ForkVersions.versionAt, versionsLater, before]
    rw [readLater]
    -- From the start of its fork, `earlier` reads the version of that fork.
    rcases forkEntry_of_genesis_chainSteps initialized toEarlier with
      ⟨early, versionsEarlier⟩ | ⟨_, _, _, versionsEarlier⟩
    · rw [forkVersion_of_lt_altair (lt_altair_of_phase0 early)]
      simp [ForkVersions.versionAt, versionsEarlier]
    · have notBefore : ¬epoch < earlier.state.forkVersions.epoch := UInt64.not_lt.mpr started
      rw [versionsEarlier] at notBefore
      simp [ForkVersions.versionAt, notBefore, versionsEarlier]

/-- The fork version of an epoch is one of the two stored versions. -/
theorem ForkVersions.versionAt_eq_or_eq (versions : ForkVersions) (epoch : Epoch) :
    versions.versionAt epoch = versions.previousVersion ∨
      versions.versionAt epoch = versions.currentVersion := by
  unfold ForkVersions.versionAt
  split
  · exact .inl rfl
  · exact .inr rfl

/-- Both fork versions are versions of forks of the config. -/
def ForkVersions.OfConfig (config : Config) (versions : ForkVersions) : Prop :=
  (∃ previous : Fork, versions.previousVersion = config.forkVersion previous) ∧
    ∃ current : Fork, versions.currentVersion = config.forkVersion current

/-- Fork versions of the config give a version of the config at every epoch. -/
theorem ForkVersions.OfConfig.versionAt {versions : ForkVersions}
    (ofConfig : versions.OfConfig config) (epoch : Epoch) :
    ∃ read : Fork, versions.versionAt epoch = config.forkVersion read := by
  rcases versions.versionAt_eq_or_eq epoch with read | read <;> rw [read]
  · exact ofConfig.1
  · exact ofConfig.2

/-- Along a chain from the genesis state of deposits, each state holds versions of the config. -/
theorem forkVersions_ofConfig_of_genesis_chainSteps {fork : Fork} {eth1BlockHash : Hash32}
    {eth1Timestamp : UInt64} {deposits : Array Deposit} {genesis : BeaconState preset fork}
    {last : ForkedBeaconState preset}
    -- The genesis fork is Phase 0.
    {phase0 : fork = .phase0}
    -- The genesis state is built at Phase 0 from an eth1 block and deposits.
    (initialized :
      initializeBeaconStateFromEth1 config checks eth1BlockHash eth1Timestamp deposits phase0 =
        .ok genesis)
    -- Steps of a chain lead from genesis to `last`.
    (steps : Relation.ReflTransGen (ChainStep config checks) ⟨fork, genesis⟩ last) :
    -- The two versions of the last state are versions of forks of the config.
    last.state.forkVersions.OfConfig config := by
  rcases forkEntry_of_genesis_chainSteps initialized steps with
    ⟨-, same⟩ | ⟨previous, _, -, same⟩
  · -- Before Altair both versions are the genesis version, which is that of Phase 0.
    rw [same]
    exact ⟨⟨.phase0, rfl⟩, ⟨.phase0, rfl⟩⟩
  · rw [same]
    exact ⟨⟨previous, rfl⟩, ⟨last.fork, rfl⟩⟩

/-- Along a chain from the genesis state of deposits, each state reads one of two versions. -/
theorem versionAt_of_genesis_chainSteps {fork : Fork} {eth1BlockHash : Hash32}
    {eth1Timestamp : UInt64} {deposits : Array Deposit} {genesis : BeaconState preset fork}
    {last : ForkedBeaconState preset}
    -- The genesis fork is Phase 0.
    {phase0 : fork = .phase0}
    -- The genesis state is built at Phase 0 from an eth1 block and deposits.
    (initialized :
      initializeBeaconStateFromEth1 config checks eth1BlockHash eth1Timestamp deposits phase0 =
        .ok genesis)
    -- Steps of a chain lead from genesis to `last`.
    (steps : Relation.ReflTransGen (ChainStep config checks) ⟨fork, genesis⟩ last)
    -- The epoch `epoch` is arbitrary.
    (epoch : Epoch) :
    -- At the epoch, the last state reads the version of its own fork.
    last.state.forkVersions.versionAt epoch = config.forkVersion last.fork ∨
      -- Or a consensus fork `previous` comes just before the fork of the last state.
      ∃ previous first, config.nextConsensusFork previous = some (last.fork, first) ∧
        -- At the epoch, the last state reads the version of `previous`.
        last.state.forkVersions.versionAt epoch = config.forkVersion previous := by
  rcases forkEntry_of_genesis_chainSteps initialized steps with
    ⟨early, same⟩ | ⟨previous, first, next, same⟩
  · -- Before Altair both stored versions are the genesis version, which is that of the fork.
    left
    rw [forkVersion_of_lt_altair (lt_altair_of_phase0 early)]
    rcases last.state.forkVersions.versionAt_eq_or_eq epoch with read | read <;> rw [read, same]
  · -- From Altair the stored versions are that of the fork before, and that of the fork.
    rcases last.state.forkVersions.versionAt_eq_or_eq epoch with read | read
    · exact .inr ⟨previous, first, next, by rw [read, same]⟩
    · exact .inl (by rw [read, same])

/-- Along a chain from the genesis state of deposits, a state reads no third version. -/
theorem versionAt_ne_of_genesis_chainSteps {fork : Fork} {eth1BlockHash : Hash32}
    {eth1Timestamp : UInt64} {deposits : Array Deposit} {genesis : BeaconState preset fork}
    {last : ForkedBeaconState preset}
    -- The genesis fork is Phase 0.
    {phase0 : fork = .phase0}
    -- The genesis state is built at Phase 0 from an eth1 block and deposits.
    (initialized :
      initializeBeaconStateFromEth1 config checks eth1BlockHash eth1Timestamp deposits phase0 =
        .ok genesis)
    -- Steps of a chain lead from genesis to `last`.
    (steps : Relation.ReflTransGen (ChainStep config checks) ⟨fork, genesis⟩ last)
    {version : Version}
    -- Assume the version is not that of the fork of the state.
    (current : version ≠ config.forkVersion last.fork)
    -- Assume it is not that of the consensus fork that the fork of the state follows.
    (before : ∀ previous first, config.nextConsensusFork previous = some (last.fork, first) →
      version ≠ config.forkVersion previous)
    (epoch : Epoch) :
    -- The last state does not read that version at the epoch, whichever epoch it is.
    last.state.forkVersions.versionAt epoch ≠ version := by
  rintro rfl
  rcases versionAt_of_genesis_chainSteps initialized steps epoch with
    read | ⟨previous, first, next, read⟩
  · exact current read
  · exact before previous first next read

/-- A step of a chain keeps the genesis validators root.

A slot keeps it, each upgrade that the slot reaches keeps it, and a block keeps it. -/
theorem genesisValidatorsRoot_chainStep {x y : ForkedBeaconState preset}
    (step : ChainStep config checks x y) :
    y.state.genesisValidatorsRoot = x.state.genesisValidatorsRoot := by
  cases step with
  | slot computed =>
    obtain ⟨advanced, advancedOk, upgraded⟩ := bind_ok_iff.mp computed
    refine processUpgrades_induction_due
      (property := fun forked => forked.state.genesisValidatorsRoot =
        x.state.genesisValidatorsRoot)
      (fun _ holds stepOk => (upgradeFrame_upgradeNext stepOk).genesisValidatorsRoot.trans holds)
      ?_ upgraded
    exact (advanceSlot_kept advancedOk).2.1
  | block engine signed _ computed =>
    obtain ⟨run, rfl⟩ := applySignedBlock_steps computed
    have blockOk := run.processedOk
    exact (frame_processBlock blockOk).genesisValidatorsRoot

/-- Steps of a chain keep the genesis validators root of their first state. -/
theorem genesisValidatorsRoot_chainSteps {x y : ForkedBeaconState preset}
    (steps : Relation.ReflTransGen (ChainStep config checks) x y) :
    y.state.genesisValidatorsRoot = x.state.genesisValidatorsRoot := by
  induction steps with
  | refl => rfl
  | tail _ step ih => exact (genesisValidatorsRoot_chainStep step).trans ih

end EthLib.Consensus
