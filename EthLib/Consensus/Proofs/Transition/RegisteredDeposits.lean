module

public import EthLib.Consensus.Proofs.Transition.Chain
public import EthLib.Consensus.Proofs.Transition.Genesis
import EthLib.Consensus.Proofs.Transition.EpochUpdates
import EthLib.Consensus.Proofs.Transition.RegistryLifecycle
import EthLib.Consensus.Proofs.Transition.Requests

/-!
# Proofs: every validator key entered after a checked deposit signature

A chain from a genesis of deposits admits a new key only after `isValidDepositSignature` accepts it.

No other step of a block, an epoch or an upgrade adds a validator or changes any key.

So every key in the registry of every reachable state carries an accepted deposit signature.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Cryptography.Bls Serialization.Ssz

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}

/-- A deposit message carries a signature that `checks` accepts under the deposit domain. -/
def CheckedDeposit (config : Config) (checks : SignatureChecks) (pubkey : BLSPubkey) : Prop :=
  ∃ (credentials : Bytes32) (amount : Gwei) (signature : BLSSignature),
    isValidDepositSignature config checks pubkey credentials amount signature = .ok true

/-- Every validator in the registry holds a key with an accepted deposit signature. -/
def DepositsChecked (config : Config) (checks : SignatureChecks)
    (state : BeaconState preset fork) : Prop :=
  ∀ key ∈ validatorKeys state, CheckedDeposit config checks key

/-- A checked deposit is a deposit message whose root under `DOMAIN_DEPOSIT` passes `checks`. -/
theorem checkedDeposit_iff {pubkey : BLSPubkey} :
    CheckedDeposit config checks pubkey ↔
      ∃ (credentials : Bytes32) (amount : Gwei) (signature : BLSSignature)
        (domain : Domain) (signingRoot : Root),
        computeDomain config DOMAIN_DEPOSIT = .ok domain ∧
          computeSigningRoot (DepositMessage.mk pubkey credentials amount) domain =
            .ok signingRoot ∧
          checks.verify pubkey (packBytes signingRoot) signature = true := by
  unfold CheckedDeposit isValidDepositSignature isValidDepositMessageSignature
  simp only [bind_ok_iff, liftSsz_ok, pure, Except.pure, Except.ok.injEq]
  constructor
  · rintro ⟨credentials, amount, signature, domain, domainOk, root, rootOk, verified⟩
    exact ⟨credentials, amount, signature, domain, root, domainOk, rootOk, verified⟩
  · rintro ⟨credentials, amount, signature, domain, root, domainOk, rootOk, verified⟩
    exact ⟨credentials, amount, signature, domain, domainOk, root, rootOk, verified⟩

/-- A prefix of a registry whose keys are checked also has only checked keys. -/
theorem DepositsChecked.of_prefix {post : Fork} {state : BeaconState preset fork}
    {after : BeaconState preset post} (pref : validatorKeys state <+: validatorKeys after)
    (checked : DepositsChecked config checks after) : DepositsChecked config checks state :=
  fun key member => checked key (pref.subset member)

/-- Every key of `after` was either already in `state` or carries a checked deposit signature. -/
private def DepositsKept (config : Config) (checks : SignatureChecks) {f g : Fork}
    (state : BeaconState preset f) (after : BeaconState preset g) : Prop :=
  ∀ key ∈ validatorKeys after, key ∈ validatorKeys state ∨ CheckedDeposit config checks key

private theorem DepositsKept.refl (state : BeaconState preset fork) :
    DepositsKept config checks state state :=
  fun _ member => .inl member

private theorem DepositsKept.trans {f g h : Fork} {first : BeaconState preset f}
    {second : BeaconState preset g} {third : BeaconState preset h}
    (one : DepositsKept config checks first second)
    (two : DepositsKept config checks second third) :
    DepositsKept config checks first third :=
  fun key member => (two key member).elim (one key) .inr

private theorem DepositsKept.of_keys_eq {f g : Fork} {state : BeaconState preset f}
    {after : BeaconState preset g} (same : validatorKeys after = validatorKeys state) :
    DepositsKept config checks state after :=
  fun _ member => .inl (same ▸ member)

private theorem DepositsKept.of_validators {state after : BeaconState preset fork}
    (same : after.validators = state.validators) :
    DepositsKept config checks state after :=
  .of_keys_eq (by unfold validatorKeys; rw [same])

private theorem DepositsKept.of_data {f g : Fork} {state : BeaconState preset f}
    {after : BeaconState preset g} (same : after.validators.data = state.validators.data) :
    DepositsKept config checks state after :=
  .of_keys_eq (by unfold validatorKeys; rw [same])

/-- A prefix of the same registry size keeps the exact same public keys. -/
theorem validatorKeys_eq_of_prefix_size {f g : Fork} {state : BeaconState preset f}
    {after : BeaconState preset g} (pref : validatorKeys state <+: validatorKeys after)
    (size : after.validators.data.size = state.validators.data.size) :
    validatorKeys after = validatorKeys state :=
  (pref.eq_of_length (by simp [validatorKeys, size])).symm

private theorem DepositsKept.of_prefix_size {f g : Fork} {state : BeaconState preset f}
    {after : BeaconState preset g} (pref : validatorKeys state <+: validatorKeys after)
    (size : after.validators.data.size = state.validators.data.size) :
    DepositsKept config checks state after :=
  .of_keys_eq (validatorKeys_eq_of_prefix_size pref size)

private theorem DepositsKept.carry {f g : Fork} {state : BeaconState preset f}
    {after : BeaconState preset g} (kept : DepositsKept config checks state after)
    (checked : DepositsChecked config checks state) : DepositsChecked config checks after :=
  fun key member => (kept key member).elim (checked key) id

private theorem DepositsKept.addValidator {state after : BeaconState preset fork}
    {pubkey : BLSPubkey} {credentials : Bytes32} {amount : Gwei}
    (added : addValidatorToRegistry state pubkey credentials amount = .ok after)
    (verified : CheckedDeposit config checks pubkey) :
    DepositsKept config checks state after := by
  intro key member
  rw [validatorKeys, addValidatorToRegistry_validators_eq_push added, Array.toList_push,
    List.map_append, List.map_singleton, List.mem_append, List.mem_singleton] at member
  rcases member with old | rfl
  · exact .inl old
  · exact .inr verified

/-- Applying a pending deposit admits a new key only after `isValidDepositSignature` accepts it. -/
private theorem DepositsKept.applyPendingDeposit {state after : BeaconState preset fork}
    {deposit : PendingDeposit}
    (computed : Consensus.applyPendingDeposit config checks state deposit = .ok after) :
    DepositsKept config checks state after := by
  unfold Consensus.applyPendingDeposit at computed
  cases found : state.validators.data.findIdx? (·.pubkey == deposit.pubkey) with
  | none =>
    simp only [found] at computed
    split at computed
    · simp only [pure, Except.pure, Except.ok.injEq] at computed
      exact computed ▸ .refl _
    · simp only [bind_ok_iff] at computed
      obtain ⟨verdict, verdictOk, rest⟩ := computed
      cases verdict with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at rest
        exact rest ▸ .refl _
      | true =>
        simp only [↓reduceIte] at rest
        exact .addValidator rest ⟨deposit.withdrawalCredentials, deposit.amount,
          deposit.signature, verdictOk⟩
  | some position =>
    simp only [found, liftAccessor_ok, bind_ok_iff] at computed
    obtain ⟨_, _, raised⟩ := computed
    obtain ⟨_, _, rfl⟩ := increaseBalance_eq_ok_iff.mp raised
    exact .refl _

/-- Applying a deposit admits a new key only after `isValidDepositSignature` accepts it. -/
private theorem DepositsKept.applyDeposit {state after : BeaconState preset fork}
    {pubkey : BLSPubkey} {credentials : Bytes32} {amount : Gwei} {signature : BLSSignature}
    (computed : Consensus.applyDeposit config checks state pubkey credentials amount signature =
      .ok after) :
    DepositsKept config checks state after := by
  unfold Consensus.applyDeposit at computed
  split at computed
  · unfold applyDepositElectra at computed
    cases found : state.validators.data.findIdx? (·.pubkey == pubkey) with
    | none =>
      simp only [found, bind_ok_iff] at computed
      obtain ⟨verdict, verdictOk, rest⟩ := computed
      cases verdict with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at rest
        exact rest ▸ .refl _
      | true =>
        simp only [↓reduceIte, bind_ok_iff, liftAccessor_ok] at rest
        obtain ⟨middle, added, queued⟩ := rest
        obtain ⟨_, rfl⟩ := addPendingDeposit_eq queued
        exact (DepositsKept.addValidator added ⟨credentials, amount, signature, verdictOk⟩).trans
          (.of_validators rfl)
    | some _ =>
      simp only [found, liftAccessor_ok] at computed
      obtain ⟨_, rfl⟩ := addPendingDeposit_eq computed
      exact .of_validators rfl
  · exact .applyPendingDeposit computed

private theorem DepositsKept.processDeposit {before : fork < .hegota} {deposit : Deposit}
    {state after : BeaconState preset fork}
    (computed : Consensus.processDeposit config checks before state deposit = .ok after) :
    DepositsKept config checks state after := by
  obtain ⟨_, _, next, _, applied⟩ := processDeposit_ok computed
  exact (DepositsKept.of_validators
    (after := { state with eth1DepositIndex := fun _ => next }) rfl).trans
    (.applyDeposit applied)

private theorem DepositsKept.processPendingDeposits {electra : .pectra ≤ fork}
    {state after : BeaconState preset fork}
    (computed : Consensus.processPendingDeposits config checks state electra = .ok after) :
    DepositsKept config checks state after := by
  obtain ⟨run, rfl⟩ := processPendingDeposits_applied computed
  have applied := foldlM_ok_invariant (DepositsKept config checks state)
    (fun _ _ _ prior ok => prior.trans (.applyPendingDeposit ok)) (.refl _) run.applies
  exact applied.trans (.of_validators rfl)

/-- Every stage of an epoch keeps all keys checked, admitting new ones only via checked deposits. -/
private theorem DepositsKept.processEpoch {state after : BeaconState preset fork}
    (computed : Consensus.processEpoch config checks state = .ok after) :
    DepositsKept config checks state after := by
  refine (processEpoch_trace computed).transport (DepositsKept config checks) .refl
    (fun one two => one.trans two) fun stage _ _ _ ok => ?_
  have edge := EpochStage.action_cases.mp ok
  cases stage
  case registry =>
    exact .of_prefix_size (frame_processRegistryUpdates edge).toFrame.pubkeysPrefix
      (sameSizes_processRegistryUpdates edge).1
  case pendingDeposits =>
    simp only [EpochStage.Edge] at edge
    split at edge
    · exact .processPendingDeposits edge
    · exact edge ▸ .refl _
  case effectiveBalances =>
    exact .of_prefix_size (frame_processEffectiveBalanceUpdates edge).toFrame.pubkeysPrefix
      (sameSizes_processEffectiveBalanceUpdates edge).1
  all_goals exact .of_validators (edge.validators_eq ⟨nofun, nofun, nofun⟩)

/-- The steps of a block before its operations keep the exact same validator keys. -/
theorem OperationsInput.validatorKeys_eq {engine : ExecutionEngine preset fork}
    {state input : BeaconState preset fork} {block : BeaconBlock preset fork}
    (started : OperationsInput config checks engine state block input) :
    validatorKeys input = validatorKeys state :=
  started.step_of (fun a b => validatorKeys b = validatorKeys a) (fun _ => rfl)
    (fun one two => two.trans one)
    (fun _ paid =>
      processParentExecutionPayload_step_of (fun a b => validatorKeys b = validatorKeys a)
        (fun _ => rfl) (fun one two => two.trans one)
        (fun _ same => by unfold validatorKeys; rw [same])
        (fun ok => validatorKeys_eq_of_prefix_size (frame_processWithdrawalRequest ok).pubkeysPrefix
          (sameSizes_processWithdrawalRequest ok).1)
        (fun ok => validatorKeys_eq_of_prefix_size
          (frame_processConsolidationRequest ok).pubkeysPrefix
          (sameSizes_processConsolidationRequest ok).1)
        paid)
    (fun headed => by
      obtain ⟨_, _, rfl⟩ := processBlockHeader_eq headed
      rfl)
    (fun _ executed => by
      unfold validatorKeys
      rw [processBlockExecution_validators executed])
    (fun revealed => by
      obtain ⟨_, rfl⟩ := processRandao_eq revealed
      rfl)
    (fun _ voted => by
      obtain ⟨_, _, rest⟩ := processEth1Data_eq voted
      unfold validatorKeys
      rw [← rest])

/-- The operations of a block admit new validator keys only through checked deposits. -/
private theorem DepositsKept.processOperations {body : BeaconBlockBody preset fork}
    {parentSlot : Slot} {state after : BeaconState preset fork}
    (computed : Consensus.processOperations config checks state body parentSlot = .ok after) :
    DepositsKept config checks state after := by
  obtain ⟨_, _, attested, proposersOk, slashingsOk, attestedOk, rest⟩ :=
    processOperations_folds_of (DepositsKept config checks) .refl (fun one two => one.trans two)
      .processDeposit
      (fun ok => .of_prefix_size (frame_processVoluntaryExit ok).pubkeysPrefix
        (sameSizes_processVoluntaryExit ok).1)
      (fun ok => .of_prefix_size (frame_processBlsToExecutionChange ok).pubkeysPrefix
        (sameSizes_processBlsToExecutionChange ok).1)
      (fun ok => .of_prefix_size (frame_processExecutionRequests ok).pubkeysPrefix
        (sameSizes_processExecutionRequests ok).1)
      (fun ok => by rw [processPayloadAttestation_eq ok]; exact .refl _) computed
  have before :=
    (foldlM_ok_rel (DepositsKept config checks) .refl (fun one two => one.trans two)
      (fun _ _ _ ok => .of_prefix_size (frame_processProposerSlashing ok).pubkeysPrefix
        (sameSizes_processProposerSlashing ok).1) proposersOk).trans <|
    (foldlM_ok_rel (DepositsKept config checks) .refl (fun one two => one.trans two)
      (fun _ _ _ ok => .of_prefix_size (frame_processAttesterSlashing ok).pubkeysPrefix
        (sameSizes_processAttesterSlashing ok).1) slashingsOk).trans <|
    foldlM_ok_rel (DepositsKept config checks) .refl (fun one two => one.trans two)
      (fun _ _ _ ok => .of_prefix_size (frame_processAttestation ok).pubkeysPrefix
        (sameSizes_processAttestation ok).1) attestedOk
  exact before.trans rest

/-- A block admits new validator keys only through checked deposits. -/
private theorem DepositsKept.processBlock {engine : ExecutionEngine preset fork}
    {block : BeaconBlock preset fork} {state after : BeaconState preset fork}
    (computed : Consensus.processBlock config checks engine state block = .ok after) :
    DepositsKept config checks state after := by
  obtain ⟨input, last, started, operated, -, synced⟩ := processBlock_operationsInput computed
  have head : DepositsKept config checks state last :=
    (DepositsKept.of_keys_eq started.validatorKeys_eq).trans (.processOperations operated)
  split at synced
  · obtain ⟨_, rfl⟩ := processSyncAggregate_eq synced
    exact head.trans (.of_validators rfl)
  · cases synced
    exact head

/-- Every fork upgrade keeps the exact same validator keys. -/
theorem upgradeNext_validatorKeys_eq {forked : ForkedBeaconState preset}
    {next : {post : ForkedBeaconState preset // forked.fork < post.fork}}
    (computed : upgradeNext config checks forked = .ok next) :
    validatorKeys next.val.state = validatorKeys forked.state := by
  obtain ⟨fork, state⟩ := forked
  cases fork <;>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq, throw,
      throwThe, MonadExceptOf.throw, reduceCtorEq] at computed
  · obtain ⟨_, upgraded, rfl⟩ := computed
    obtain ⟨validators, -⟩ := upgradeToAltair_spec upgraded
    unfold validatorKeys
    rw [validators]
  · subst computed
    rfl
  · subst computed
    rfl
  · subst computed
    rfl
  · obtain ⟨_, upgraded, rfl⟩ := computed
    exact validatorKeys_eq_of_prefix_size (upgradeFrame_upgradeToElectra upgraded).pubkeysPrefix
      (upgradeToElectra_spec upgraded).1
  · obtain ⟨_, upgraded, rfl⟩ := computed
    obtain ⟨validators, -⟩ := upgradeToFulu_spec upgraded
    unfold validatorKeys
    rw [validators]
  · obtain ⟨_, upgraded, rfl⟩ := computed
    obtain ⟨validators, -⟩ := upgradeToGloas_spec upgraded
    unfold validatorKeys
    rw [validators]
  · obtain ⟨_, upgraded, rfl⟩ := computed
    obtain rfl := upgradeToHeze_ok_iff.mp upgraded
    obtain ⟨validators, -⟩ := upgradeHezeFields_lists (config := config) state
    unfold validatorKeys
    rw [validators]

private theorem DepositsKept.advanceSlot {state after : BeaconState preset fork}
    (computed : Consensus.advanceSlot config checks state = .ok after) :
    DepositsKept config checks state after := by
  obtain ⟨_, cached, epoched, _, cachedOk, epochedOk, rfl⟩ := advanceSlot_ok computed
  have first : DepositsKept config checks state cached := by
    obtain ⟨_, rfl⟩ := processSlot_ok cachedOk
    exact .refl _
  have second : DepositsKept config checks cached epoched := by
    obtain ⟨_, epochedOk⟩ | ⟨_, rfl⟩ := epochIfLast_cases epochedOk
    · exact .processEpoch epochedOk
    · exact .refl _
  exact first.trans (second.trans (.of_validators rfl))

private theorem DepositsKept.chainStep {forked after : ForkedBeaconState preset}
    (step : ChainStep config checks forked after) :
    DepositsKept config checks forked.state after.state := by
  cases step with
  | slot computed =>
    obtain ⟨advanced, advancedOk, upgraded⟩ := bind_ok_iff.mp computed
    have upgrades := processUpgrades_induction
      (property := fun u => DepositsKept config checks advanced u.state)
      (fun held stepOk => held.trans (.of_keys_eq (upgradeNext_validatorKeys_eq stepOk)))
      (.refl _) upgraded
    exact (DepositsKept.advanceSlot advancedOk).trans upgrades
  | block _ _ _ computed =>
    obtain ⟨-, blockOk, -⟩ := applySignedBlock_ok computed
    exact .processBlock blockOk

/-- One chain step keeps every validator key backed by an accepted deposit signature. -/
theorem depositsChecked_of_chainSteps {first last : ForkedBeaconState preset}
    (steps : Relation.ReflTransGen (ChainStep config checks) first last)
    (checked : DepositsChecked config checks first.state) :
    DepositsChecked config checks last.state := by
  induction steps with
  | refl => exact checked
  | tail _ step ih => exact (DepositsKept.chainStep step).carry ih

private theorem DepositsKept.genesisDeposit {before : fork < .hegota} {leaves : Array DepositData}
    {entry : Deposit × Nat} {state after : BeaconState preset fork}
    (computed : Consensus.genesisDeposit config checks before leaves state entry = .ok after) :
    DepositsKept config checks state after := by
  simp only [Consensus.genesisDeposit, bind_ok_iff] at computed
  obtain ⟨depositRoot, _, deposited⟩ := computed
  exact (DepositsKept.of_validators
    (after := { state with eth1Data := fun _ => { state.eth1Data before with depositRoot } })
    rfl).trans (.processDeposit deposited)

private theorem DepositsKept.activateAtGenesis {index : Nat}
    {state after : BeaconState preset fork}
    (computed : Consensus.activateAtGenesis state index = .ok after) :
    DepositsKept config checks state after := by
  have frame := frame_activateAtGenesis computed
  simp only [Consensus.activateAtGenesis, bind_ok_iff, liftAccessor_ok] at computed
  obtain ⟨_, _, _, _, set⟩ := computed
  exact .of_prefix_size frame.pubkeysPrefix (sameSizes_setValidatorAt set).1

/-- A genesis state built from deposits has only validator keys with checked deposit signatures. -/
theorem depositsChecked_initializeBeaconStateFromEth1
    {eth1BlockHash : Hash32} {eth1Timestamp : UInt64} {deposits : Array Deposit}
    {phase0 : fork = .phase0} {genesis : BeaconState preset fork}
    (initialized :
      initializeBeaconStateFromEth1 config checks eth1BlockHash eth1Timestamp deposits phase0 =
        .ok genesis) :
    DepositsChecked config checks genesis := by
  obtain ⟨genesisTime, bodyRoot, deposited, activated, root, depositedOk, activatedOk, rfl⟩ :=
    initializeBeaconStateFromEth1_ok initialized
  have empty : DepositsChecked config checks
      (emptyGenesisState (preset := preset) config (lt_altair_of_phase0 phase0) genesisTime
        eth1BlockHash deposits.size.toUInt64 bodyRoot) := by
    simp [DepositsChecked, validatorKeys, emptyGenesisState]
  have keptDeposits := foldlM_ok_rel (DepositsKept config checks) .refl
    (fun one two => one.trans two) (fun _ _ _ ok => .genesisDeposit ok) depositedOk
  have keptActivate := foldlM_ok_rel (DepositsKept config checks) .refl
    (fun one two => one.trans two) (fun _ _ _ ok => .activateAtGenesis ok) activatedOk
  exact (keptDeposits.trans (keptActivate.trans (.of_validators rfl))).carry empty

/-- Along any chain from genesis, every validator key entered after a checked deposit signature.

This holds across every fork from Phase 0 through Hegotá. -/
theorem depositsChecked_of_genesis_chainSteps
    {eth1BlockHash : Hash32} {eth1Timestamp : UInt64} {deposits : Array Deposit}
    {genesis : BeaconState preset fork} {last : ForkedBeaconState preset}
    {phase0 : fork = .phase0}
    (initialized :
      initializeBeaconStateFromEth1 config checks eth1BlockHash eth1Timestamp deposits phase0 =
        .ok genesis)
    (steps : Relation.ReflTransGen (ChainStep config checks) ⟨fork, genesis⟩ last) :
    DepositsChecked config checks last.state :=
  depositsChecked_of_chainSteps steps (depositsChecked_initializeBeaconStateFromEth1 initialized)

end EthLib.Consensus
