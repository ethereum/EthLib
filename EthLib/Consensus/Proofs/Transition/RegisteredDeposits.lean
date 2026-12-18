module

public import EthLib.Consensus.Proofs.Transition.DepositKeys
public import EthLib.Consensus.Proofs.Transition.Operations
public import EthLib.Consensus.Proofs.Transition.Trace
import EthLib.Consensus.Proofs.Transition.EpochUpdates
import EthLib.Consensus.Proofs.Transition.Genesis
import EthLib.Consensus.Proofs.Transition.RegistryLifecycle
import EthLib.Consensus.Proofs.Transition.Requests
import EthLib.Consensus.Proofs.Transition.Totality.RegistryLoadBlock

/-!
# Proofs: every validator key comes from a deposit that the chain took in

Take a run from a Phase 0 genesis built from deposits.

Each key of its registry is the key of a deposit of the run.

The deposit check accepts that deposit, with the signature that the deposit carries.

From Electra each queued deposit is such a deposit, or it is for a key of the registry.

With the BLS checks, each key of the registry therefore passes key validation.

The same holds at a state that a slot reaches from a state of the run.

It holds too at a state that stages of an epoch reach, once the roots of the slot are cached.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Cryptography.Bls Serialization.Ssz

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}

/-- The deposit data of a deposit request: its key, credentials, amount and signature. -/
def DepositRequest.depositData (request : DepositRequest) : DepositData :=
  ⟨request.pubkey, request.withdrawalCredentials, request.amount, request.signature⟩

/-- The deposit data of a pending deposit, without the slot at which it joined the queue. -/
def PendingDeposit.depositData (deposit : PendingDeposit) : DepositData :=
  ⟨deposit.pubkey, deposit.withdrawalCredentials, deposit.amount, deposit.signature⟩

/-- The deposits that a block body carries. -/
def BlockDeposit (body : BeaconBlockBody preset fork) (data : DepositData) : Prop :=
  -- Before Heze, a deposit of the deposit contract.
  (∃ (before : fork < .hegota), ∃ deposit ∈ (body.deposits before).data, deposit.data = data) ∨
  -- From Electra, before Gloas, a deposit request of the block.
  (∃ (electra : .pectra ≤ fork ∧ fork < .glamsterdam),
    ∃ request ∈ (body.executionRequests electra).deposits.data, request.depositData = data) ∨
  -- From Gloas, a deposit request of the payload of the parent block.
  (∃ (gloas : .glamsterdam ≤ fork),
    ∃ request ∈ (body.parentExecutionRequests gloas).deposits.data, request.depositData = data)

/-- The deposits that a step of a run takes in: those of its block, if it applies one. -/
def Step.Deposit : {x y : ForkedBeaconState preset} → Step config checks x y → DepositData → Prop
  | _, _, .slot _, _ => False
  | _, _, .block _ signed _ _, data => BlockDeposit signed.message.body data

/-- The deposits that a run takes in, through the blocks that it applies. -/
def Run.Deposit {first : ForkedBeaconState preset} :
    {last : ForkedBeaconState preset} → Run config checks first last → DepositData → Prop
  | _, .nil, _ => False
  | _, .snoc pre step, data => pre.Deposit data ∨ step.Deposit data

/-- A run that is two runs one after the other takes in the deposits of both. -/
theorem Run.deposit_append {first middle last : ForkedBeaconState preset}
    (pre : Run config checks first middle) (tail : Run config checks middle last)
    {data : DepositData} :
    (pre.append tail).Deposit data ↔ pre.Deposit data ∨ tail.Deposit data := by
  induction tail with
  | nil => simp [Run.append, Run.Deposit]
  | snoc tail step ih =>
    simp only [Run.append, Run.Deposit, ih, or_assoc]

/-- Each key of the registry is the key of a deposit among the inputs.

Each queued deposit is one of them or is for a key of the registry. -/
structure DepositsWitnessed (config : Config) (checks : SignatureChecks)
    (inputs : DepositData → Prop) (state : BeaconState preset fork) : Prop where
  -- Each key of the registry is the key of a deposit among the inputs.
  --
  -- The deposit check accepts that deposit.
  keys : ∀ key ∈ validatorKeys state, ∃ data, inputs data ∧ data.pubkey = key ∧
    isValidDepositSignature config checks data.pubkey data.withdrawalCredentials data.amount
      data.signature = .ok true
  -- From Electra each queued deposit is a deposit among the inputs, or for a key of the registry.
  queued : ∀ (electra : .pectra ≤ fork), ∀ deposit ∈ (state.pendingDeposits electra).data,
    inputs deposit.depositData ∨ deposit.pubkey ∈ validatorKeys state

/-- The property holds for any larger set of inputs. -/
theorem DepositsWitnessed.mono {inputs larger : DepositData → Prop}
    {state : BeaconState preset fork} (held : DepositsWitnessed config checks inputs state)
    (sub : ∀ data, inputs data → larger data) : DepositsWitnessed config checks larger state where
  keys key member :=
    let ⟨data, input, key, accepted⟩ := held.keys key member
    ⟨data, sub data input, key, accepted⟩
  queued electra deposit member := (held.queued electra deposit member).imp (sub _) id

/-! ## The relation that a step keeps -/

/-- The keys stay from one state to the next, and the witnesses of the first carry over. -/
private def Kept (config : Config) (checks : SignatureChecks) (inputs : DepositData → Prop)
    {f g : Fork} (state : BeaconState preset f) (after : BeaconState preset g) : Prop :=
  (∀ key ∈ validatorKeys state, key ∈ validatorKeys after) ∧
    (DepositsWitnessed config checks inputs state → DepositsWitnessed config checks inputs after)

variable {inputs : DepositData → Prop}

private theorem Kept.refl {f : Fork} (state : BeaconState preset f) :
    Kept config checks inputs state state :=
  ⟨fun _ member => member, id⟩

private theorem Kept.trans {f g h : Fork} {first : BeaconState preset f}
    {second : BeaconState preset g} {third : BeaconState preset h}
    (one : Kept config checks inputs first second) (two : Kept config checks inputs second third) :
    Kept config checks inputs first third :=
  ⟨fun key member => two.1 key (one.1 key member), fun held => two.2 (one.2 held)⟩

/-- A step that keeps the keys, and whose queue holds only old entries and keys of the registry. -/
private theorem Kept.of_queue {f g : Fork} {state : BeaconState preset f}
    {after : BeaconState preset g} (keys : validatorKeys after = validatorKeys state)
    (queue : ∀ (electra : .pectra ≤ g), ∀ deposit ∈ (after.pendingDeposits electra).data,
      (∃ early : .pectra ≤ f, deposit ∈ (state.pendingDeposits early).data) ∨
        deposit.pubkey ∈ validatorKeys after) :
    Kept config checks inputs state after := by
  refine ⟨fun key member => keys ▸ member, fun held => ⟨fun key member => ?_, ?_⟩⟩
  · exact held.keys key (keys ▸ member)
  · intro electra deposit member
    rcases queue electra deposit member with ⟨early, old⟩ | registered
    · exact (held.queued early deposit old).imp_right fun inside => keys ▸ inside
    · exact .inr registered

/-- A step of one fork that keeps the keys and the queue. -/
private theorem Kept.of_same {state after : BeaconState preset fork}
    (keys : validatorKeys after = validatorKeys state)
    (queue : after.pendingDeposits = state.pendingDeposits) :
    Kept config checks inputs state after :=
  .of_queue keys fun electra _ member => .inl ⟨electra, queue ▸ member⟩

/-- A step that keeps the registry and the queue. -/
private theorem Kept.of_validators {state after : BeaconState preset fork}
    (validators : after.validators = state.validators := by rfl)
    (queue : after.pendingDeposits = state.pendingDeposits := by rfl) :
    Kept config checks inputs state after :=
  .of_same (by unfold validatorKeys; rw [validators]) queue

/-- A step that carries the registry, and the queue when both forks have one. -/
private theorem Kept.of_carried {f g : Fork} {state : BeaconState preset f}
    {after : BeaconState preset g} (validators : after.validators.data = state.validators.data)
    (queue : ∀ electra : .pectra ≤ g, ∃ early : .pectra ≤ f,
      (after.pendingDeposits electra).data = (state.pendingDeposits early).data) :
    Kept config checks inputs state after :=
  .of_queue (by unfold validatorKeys; rw [validators]) fun electra deposit member =>
    let ⟨early, same⟩ := queue electra
    .inl ⟨early, same ▸ member⟩

/-- A step in a frame that keeps the size of the registry and the queue. -/
private theorem Kept.of_frame {state after : BeaconState preset fork}
    (kept : Frame state after ∧ LoadKept state after) : Kept config checks inputs state after :=
  .of_same (validatorKeys_eq_of_prefix_size kept.1.pubkeysPrefix kept.2.1) kept.2.2

/-- The steps of an epoch and of a block that keep the registry and the queue, in a frame. -/
private theorem keptLaws :
    EpochStepLaws (fun state after : BeaconState preset fork =>
      BlockFrame state after ∧ LoadKept state after) :=
  blockEpochFrameLaws.toEpochStepLaws.and loadKeptLaws

/-- A new validator with the key of a deposit among the inputs, which the deposit check accepts. -/
private theorem Kept.addValidator {state after : BeaconState preset fork} {pubkey : BLSPubkey}
    {credentials : Bytes32} {amount : Gwei} (early : fork < .pq)
    {extras : DepositExtras}
    (added : addValidatorToRegistry state pubkey credentials amount extras = .ok after)
    (witness : ∃ data, inputs data ∧ data.pubkey = pubkey ∧
      isValidDepositSignature config checks data.pubkey data.withdrawalCredentials data.amount
        data.signature = .ok true) :
    Kept config checks inputs state after := by
  have keys : validatorKeys after = validatorKeys state ++ [pubkey] := by
    simp [validatorKeys, addValidatorToRegistry_validators_eq_push added, getValidatorFromDeposit,
      depositRegistryKey_of_lt_pq early]
  have queue := addValidatorToRegistry_pendingDeposits added
  refine ⟨fun key member => by rw [keys]; exact List.mem_append_left _ member,
    fun held => ⟨fun key member => ?_, fun electra deposit member => ?_⟩⟩
  · rw [keys, List.mem_append, List.mem_singleton] at member
    rcases member with old | rfl
    · exact held.keys key old
    · exact witness
  · rw [queue] at member
    rw [keys]
    exact (held.queued electra deposit member).imp_right (List.mem_append_left _)

/-- A step that keeps the keys and puts one deposit at the end of the queue.

The deposit is among the inputs, or it is for a key of the registry. -/
private theorem Kept.push {state after : BeaconState preset fork} {deposit : PendingDeposit}
    (keys : validatorKeys after = validatorKeys state) (electra : .pectra ≤ fork)
    (pushed : (after.pendingDeposits electra).data =
      (state.pendingDeposits electra).data.push deposit)
    (source : inputs deposit.depositData ∨ deposit.pubkey ∈ validatorKeys state) :
    Kept config checks inputs state after := by
  refine ⟨fun key member => keys ▸ member, fun held => ⟨fun key member => ?_, ?_⟩⟩
  · exact held.keys key (keys ▸ member)
  · intro early queued member
    rw [pushed, Array.mem_push] at member
    rw [keys]
    rcases member with old | rfl
    · exact held.queued early queued old
    · exact source

/-! ## Deposits -/

/-- A pending deposit among the inputs, or for a key of the registry. -/
private theorem Kept.applyPendingDeposit {state after : BeaconState preset fork}
    {deposit : PendingDeposit} (early : fork < .pq)
    (computed : Consensus.applyPendingDeposit config checks state deposit = .ok after)
    (source : inputs deposit.depositData ∨ deposit.pubkey ∈ validatorKeys state) :
    Kept config checks inputs state after := by
  rcases applyPendingDeposit_cases computed with rfl | ⟨_, raised⟩ | ⟨⟨fresh, accepted⟩, added⟩
  · exact .refl _
  · exact .of_validators (increaseBalance_validators raised) (loadKeptLaws.increaseBalance raised).2
  · rcases source with input | registered
    · rw [depositSignatureAccepted_of_lt_pq early] at accepted
      exact .addValidator early added ⟨deposit.depositData, input, rfl, accepted⟩
    · rw [depositRegistryKey_of_lt_pq early] at fresh
      exact absurd registered fresh

/-- A deposit among the inputs. -/
private theorem Kept.applyDeposit {state after : BeaconState preset fork} {pubkey : BLSPubkey}
    {credentials : Bytes32} {amount : Gwei} {signature : BLSSignature} (early : fork < .pq)
    (computed : Consensus.applyDeposit config checks state pubkey credentials amount signature =
      .ok after)
    (source : inputs { pubkey, withdrawalCredentials := credentials, amount, signature }) :
    Kept config checks inputs state after := by
  rcases applyDeposit_cases computed with rfl | ⟨electra, middle, pending, added, pushed, rfl⟩ |
    ⟨before, applied⟩
  · exact .refl _
  · have first : Kept config checks inputs state middle := by
      rcases added with rfl | ⟨accepted, added⟩
      · exact .refl _
      · exact .addValidator early added ⟨_, source, rfl, accepted⟩
    exact first.trans (.push rfl electra pushed (.inl source))
  · exact .applyPendingDeposit (Nat.lt_trans before (by decide)) applied (.inl source)

/-- A deposit of a block, when its data is among the inputs. -/
private theorem Kept.processDeposit {before : fork < .hegota} {deposit : Deposit}
    {state after : BeaconState preset fork}
    (computed : Consensus.processDeposit config checks before state deposit = .ok after)
    (source : inputs deposit.data) : Kept config checks inputs state after := by
  obtain ⟨_, _, next, _, applied⟩ := processDeposit_ok computed
  exact (Kept.of_validators (after := { state with eth1DepositIndex := fun _ => next })).trans
    (.applyDeposit (Nat.lt_trans before (by decide)) applied source)

/-- A deposit request among the inputs. -/
private theorem Kept.processDepositRequest {electra : .pectra ≤ fork} {request : DepositRequest}
    {state after : BeaconState preset fork}
    (computed : Consensus.processDepositRequest state electra request = .ok after)
    (source : inputs request.depositData) : Kept config checks inputs state after := by
  obtain ⟨run, shape⟩ := processDepositRequest_ok computed
  -- The deposit joins the queue.
  have pushed : (after.pendingDeposits electra).data = (state.pendingDeposits electra).data.push
      ⟨request.pubkey, request.withdrawalCredentials, request.amount, request.signature,
        state.slot⟩ := by
    subst shape
    exact run.pendingOk
  have validators : after.validators = state.validators := by rw [shape]
  exact .push (by unfold validatorKeys; rw [validators]) electra pushed (.inl source)

/-- The excess balance of a validator waits as a deposit for its key. -/
private theorem Kept.queueExcessActiveBalance {electra : .pectra ≤ fork} {index : ValidatorIndex}
    {state after : BeaconState preset fork}
    (computed : queueExcessActiveBalance state electra index = .ok after) :
    Kept config checks inputs state after := by
  obtain ⟨run, rfl⟩ := queueExcessActiveBalance_steps computed
  -- The registry stays, so the keys stay.
  have keys : validatorKeys run.result = validatorKeys state := by
    unfold validatorKeys
    rw [run.result_writes]
  by_cases above : preset.MIN_ACTIVATION_BALANCE < run.balance
  -- With an excess, the deposit that the run appends carries the key of a registered validator.
  · apply Kept.push keys electra
    · rw [run.pendingDeposits_result, ite_eq_left above]
      exact appendWithinLimit_data (run.pendingOk above)
    · exact .inr (List.mem_map.mpr ⟨run.validator,
        Array.mem_toList_iff.mpr (mem_of_getValidator (run.validatorOk above)), rfl⟩)
  -- Without an excess the queue stays.
  · exact .of_same keys (funext fun _ => by rw [run.pendingDeposits_result, ite_eq_right above])

/-- A switch to compounding credentials keeps the keys and queues the excess for its key. -/
private theorem Kept.switchToCompoundingValidator {electra : .pectra ≤ fork}
    {index : ValidatorIndex} {state after : BeaconState preset fork}
    (computed : switchToCompoundingValidator state electra index = .ok after) :
    Kept config checks inputs state after := by
  obtain ⟨run, rfl⟩ := switchToCompoundingValidator_steps computed
  have queue : run.switched.pendingDeposits = state.pendingDeposits := by
    obtain ⟨_, switched⟩ := setValidator_ok run.switchedOk
    rw [switched]
    rfl
  exact (Kept.of_same (validatorKeys_setValidator run.switchedOk run.validatorOk rfl) queue).trans
    (.queueExcessActiveBalance run.queuedOk)

/-- A consolidation request keeps the keys, and may queue an excess for a key of the registry. -/
private theorem Kept.processConsolidationRequest {electra : .pectra ≤ fork}
    {request : ConsolidationRequest} {state after : BeaconState preset fork}
    (computed : Consensus.processConsolidationRequest config state electra request = .ok after) :
    Kept config checks inputs state after := by
  rcases consolidationRequest_cases computed with
    rfl | ⟨_, _, _, switched⟩ | ⟨_, _, _, _, accepted, queued⟩
  · exact .refl _
  · exact .switchToCompoundingValidator switched
  · exact .of_frame ⟨(frame_queueConsolidation accepted.sourceAt queued).toFrame,
      loadKept_queueConsolidation queued⟩

/-- A withdrawal request keeps the registry keys and the queue. -/
private theorem Kept.processWithdrawalRequest {electra : .pectra ≤ fork}
    {request : WithdrawalRequest} {state after : BeaconState preset fork}
    (computed : Consensus.processWithdrawalRequest config state electra request = .ok after) :
    Kept config checks inputs state after :=
  .of_frame ⟨(frame_processWithdrawalRequest computed).toFrame,
    loadKept_processWithdrawalRequest computed⟩

/-- From PQ, a voluntary exit request keeps the relation. -/
private theorem Kept.processVoluntaryExitRequest {pq : .pq ≤ fork}
    {request : VoluntaryExitRequest} {state after : BeaconState preset fork}
    (computed : Consensus.processVoluntaryExitRequest config state pq request = .ok after) :
    Kept config checks inputs state after :=
  .of_frame ⟨(frame_processVoluntaryExitRequest computed).toFrame,
    loadKeptLaws.processVoluntaryExitRequest computed⟩

/-- A fold whose each step keeps the relation, given that its item is in the list. -/
private theorem Kept.foldlM {α : Type}
    {step : BeaconState preset fork → α → Except TransitionError _}
    {items : List α} (each : ∀ s x t, x ∈ items → step s x = .ok t → Kept config checks inputs s t)
    {state after : BeaconState preset fork} (computed : items.foldlM step state = .ok after) :
    Kept config checks inputs state after :=
  foldlM_ok_invariant_of_mem (Kept config checks inputs state)
    (fun _ x _ member prior ok => prior.trans (each _ x _ member ok)) (.refl _) computed

/-- From Electra through Fulu, the requests of a block whose deposit requests are among the inputs.
-/
private theorem Kept.processExecutionRequests {body : BeaconBlockBody preset fork}
    {electra : .pectra ≤ fork ∧ fork < .glamsterdam} {state after : BeaconState preset fork}
    (computed : Consensus.processExecutionRequests config state body electra = .ok after)
    (sub : ∀ data, BlockDeposit body data → inputs data) :
    Kept config checks inputs state after := by
  simp only [Consensus.processExecutionRequests, bind_ok_iff, ← Array.foldlM_toList] at computed
  obtain ⟨_, depositsOk, _, withdrawalsOk, consolidationsOk⟩ := computed
  exact (Kept.foldlM (fun _ request _ member ok => .processDepositRequest ok
      (sub _ (.inr (.inl ⟨electra, request, Array.mem_toList_iff.mp member, rfl⟩))))
      depositsOk).trans <|
    (Kept.foldlM (fun _ _ _ _ ok => .processWithdrawalRequest ok) withdrawalsOk).trans
      (Kept.foldlM (fun _ _ _ _ ok => .processConsolidationRequest ok) consolidationsOk)

/-- From Gloas, the payload of the parent block, whose deposit requests are among the inputs. -/
private theorem Kept.processParentExecutionPayload {gloas : .glamsterdam ≤ fork}
    {body : BeaconBlockBody preset fork} {state after : BeaconState preset fork}
    (computed : Consensus.processParentExecutionPayload config checks state gloas body = .ok after)
    (sub : ∀ data, BlockDeposit body data → inputs data) :
    Kept config checks inputs state after := by
  rcases processParentExecutionPayload_ok computed with ⟨-, -, rfl⟩ |
    ⟨-, settled, _, _, _, _, exited, validatorRegistrations, builderRegistrations, _, _, settledOk,
      depositsOk, withdrawalsOk, consolidationsOk, buildersOk, exitsOk, -, requestedOk, -, final⟩
  · exact .refl _
  have zero : Kept config checks inputs state settled := by
    rw [settleParentPayment_eq settledOk]
    exact .of_validators
  have one := Kept.foldlM (inputs := inputs) (config := config) (checks := checks)
    (fun _ request _ member ok => .processDepositRequest ok
      (sub _ (.inr (.inr ⟨gloas, request, Array.mem_toList_iff.mp member, rfl⟩)))) depositsOk
  have two := Kept.foldlM (inputs := inputs) (config := config) (checks := checks)
    (fun _ _ _ _ ok => .processWithdrawalRequest ok) withdrawalsOk
  have three := Kept.foldlM (inputs := inputs) (config := config) (checks := checks)
    (fun _ _ _ _ ok => .processConsolidationRequest ok) consolidationsOk
  have four := Kept.foldlM (inputs := inputs) (config := config) (checks := checks)
    (fun _ _ _ _ ok => by
      obtain ⟨_, rfl⟩ := processBuilderDepositRequest_builders ok
      exact .of_validators) buildersOk
  have five := Kept.foldlM (inputs := inputs) (config := config) (checks := checks)
    (fun _ _ _ _ ok => by
      obtain ⟨_, _, rfl⟩ := processBuilderExitRequest_builders ok
      exact .of_validators) exitsOk
  -- From PQ the voluntary exits of validators follow the PQ registrations.
  have six : Kept config checks inputs exited after := by
    rw [final]
    refine (Kept.of_validators (after := { exited with
      validatorPqRegistrations := validatorRegistrations
      builderPqRegistrations := builderRegistrations })).trans
      ((processParentVoluntaryExits_rel (Kept config checks inputs) Kept.refl
        (fun one two => one.trans two) Kept.processVoluntaryExitRequest requestedOk).trans ?_)
    exact .of_validators
  exact zero.trans (one.trans (two.trans (three.trans (four.trans (five.trans six)))))

/-! ## Blocks -/

/-- A block whose deposits are among the inputs. -/
private theorem Kept.processBlock {engine : ExecutionEngine preset fork}
    {block : BeaconBlock preset fork} {state after : BeaconState preset fork}
    (computed : Consensus.processBlock config checks engine state block = .ok after)
    (sub : ∀ data, BlockDeposit block.body data → inputs data) :
    Kept config checks inputs state after := by
  obtain ⟨run, rfl⟩ := processBlock_ok computed
  -- The steps before the operations: the parent payload from Gloas, then the header and the rest.
  have head : Kept config checks inputs state run.input.result :=
    (OperationsInput.of_run run.input).step_of (Kept config checks inputs) Kept.refl Kept.trans
      (fun _ paid => .processParentExecutionPayload paid sub)
      (fun headed => by
        obtain ⟨_, _, rfl⟩ := processBlockHeader_eq headed
        exact .of_validators)
      (fun _ executed => .of_frame ⟨(frame_processBlockExecution executed).toFrame,
        loadKept_processBlockExecution executed⟩)
      (fun revealed => by
        obtain ⟨_, rfl⟩ := processRandao_eq revealed
        exact .of_validators)
      (fun _ voted => by
        obtain ⟨_, _, rest⟩ := processEth1Data_eq voted
        rw [← rest]
        exact .of_validators)
  -- The operations keep the relation, apart from the deposits and the requests.
  have operations : Kept config checks inputs run.input.result run.operated := by
    have proposer {s t : BeaconState preset fork} {slashing : ProposerSlashing _}
        (ok : processProposerSlashing config checks s slashing = .ok t) :
        Frame s t ∧ LoadKept s t :=
      ⟨(frame_processProposerSlashing ok).toFrame, loadKept_processProposerSlashing ok⟩
    rcases processOperations_cut_of (fun s t => Frame s t ∧ LoadKept s t)
        (fun s => ⟨Frame.refl s, LoadKept.refl s⟩)
        (fun one two => ⟨one.1.trans two.1, one.2.trans two.2⟩) proposer
        (fun ok => ⟨(frame_processAttesterSlashing ok).toFrame,
          loadKept_processAttesterSlashing ok⟩)
        (fun ok => ⟨frame_processAttestation ok, loadKept_processAttestation ok⟩)
        (fun ok => ⟨(frame_processVoluntaryExit ok).toFrame, loadKeptLaws.processVoluntaryExit ok⟩)
        (fun ok => ⟨(frame_processBlsToExecutionChange ok).toFrame,
          loadKeptLaws.processBlsToExecutionChange ok⟩) run.operatedOk with
      ⟨_, same⟩ | ⟨_, attested, deposited, changed, before, depositedOk, changes, requestsOk⟩
    · exact .of_frame same
    have deposits : Kept config checks inputs attested deposited :=
      Kept.foldlM (fun _ deposit _ member ok => .processDeposit ok
        (sub _ (.inl ⟨_, deposit, Array.mem_toList_iff.mp member, rfl⟩))) depositedOk
    have requests : Kept config checks inputs changed run.operated := by
      split at requestsOk
      · exact .processExecutionRequests requestsOk sub
      · simp only [pure, Except.pure, Except.ok.injEq] at requestsOk
        exact requestsOk ▸ .refl _
    exact (Kept.of_frame before).trans (deposits.trans ((Kept.of_frame changes).trans requests))
  -- From Altair to Heze the sync aggregate changes only balances.
  have sync : Kept config checks inputs run.operated run.result :=
    run.syncedStep_of (Kept config checks inputs) Kept.refl fun _ synced => by
      obtain ⟨_, rfl⟩ := processSyncAggregate_eq synced
      exact .of_validators
  exact head.trans (operations.trans sync)

/-! ## Epochs -/

/-- The pending deposits of an epoch apply deposits of the queue, and keep the others queued. -/
private theorem Kept.processPendingDeposits {electra : .pectra ≤ fork} (early : fork < .pq)
    {state after : BeaconState preset fork}
    (computed : Consensus.processPendingDeposits config checks state electra = .ok after) :
    Kept config checks inputs state after := by
  obtain ⟨run, rfl⟩ := processPendingDeposits_applied computed
  -- Each applied deposit was in the queue at the start of the epoch.
  have queued : ∀ deposit ∈ run.applied, deposit ∈ (state.pendingDeposits electra).data := by
    intro deposit member
    have read := run.appliedSublist.subset member
    rw [← Array.mem_toList_iff, run.split]
    exact List.mem_append_left _ read
  -- The new queue holds the rest of the queue and the postponed deposits, all from the queue.
  have kept : ∀ deposit ∈ run.pending.data, deposit ∈ (state.pendingDeposits electra).data := by
    intro deposit member
    rw [← Array.mem_toList_iff, run.pushed, List.mem_append] at member
    rw [← Array.mem_toList_iff, run.split, List.mem_append]
    rcases member with rest | postponed
    · exact .inr rest
    · exact .inl (run.postponedSublist.subset postponed)
  -- The keys grow along the applied deposits.
  have grows : ∀ key ∈ validatorKeys state, key ∈ validatorKeys run.next := by
    have := foldlM_ok_invariant
      (fun s : BeaconState preset fork => ∀ key ∈ validatorKeys state, key ∈ validatorKeys s)
      (fun s _ t prior ok key member => by
        obtain ⟨validator, inside, rfl⟩ := List.mem_map.mp (prior key member)
        exact List.mem_map.mpr ⟨validator, Array.mem_toList_iff.mpr
          ((applyPendingDeposit_validators_size_le_and_mem ok).2 _
            (Array.mem_toList_iff.mp inside)), rfl⟩)
      (fun _ member => member) run.applies
    exact this
  refine ⟨grows, fun held => ?_⟩
  -- Along the applied deposits, each deposit is among the inputs or for a key already there.
  have applied : Kept config checks inputs state run.next :=
    foldlM_ok_invariant_of_mem (Kept config checks inputs state)
      (fun _ deposit _ member prior ok => prior.trans (.applyPendingDeposit early ok
        ((held.queued electra deposit (queued deposit member)).imp_right (prior.1 _))))
      (.refl _) run.applies
  have next := applied.2 held
  refine ⟨next.keys, fun early deposit member => ?_⟩
  exact (held.queued electra deposit (kept deposit member)).imp_right (grows _)

/-- Each stage of an epoch keeps the relation. -/
private theorem Kept.epochStage {stage : EpochStage} {state after : BeaconState preset fork}
    (early : fork < .pq) (ok : EpochStage.action config checks stage state = .ok after) :
    Kept config checks inputs state after := by
  have edge := EpochStage.action_cases.mp ok
  cases stage
  case justification =>
    simp only [EpochStage.Edge] at edge
    obtain rfl | ⟨_, _, _, weighed⟩ := processJustificationAndFinalization_ok edge
    · exact .refl _
    · have rest := weighJustificationAndFinalization_frame weighed
      exact .of_validators (by rw [← rest]) (by rw [← rest])
  case pendingDeposits =>
    simp only [EpochStage.Edge] at edge
    split at edge
    · exact .processPendingDeposits early edge
    · exact edge ▸ .refl _
  case payments =>
    simp only [EpochStage.Edge] at edge
    split at edge
    · rw [processBuilderPendingPayments_eq edge]
      exact .of_validators
    · exact edge ▸ .refl _
  case participation =>
    simp only [EpochStage.Edge] at edge
    split at edge
    · exact edge ▸ .of_validators
    · have kept := keptLaws.processParticipationRecordUpdates edge
      exact .of_frame ⟨kept.1.toFrame, kept.2⟩
  all_goals
    have kept := keptLaws.epochEdge (by simp) ok
    exact .of_frame ⟨kept.1.toFrame, kept.2⟩

/-- An epoch keeps the relation. -/
private theorem Kept.processEpoch {state after : BeaconState preset fork} (early : fork < .pq)
    (computed : Consensus.processEpoch config checks state = .ok after) :
    Kept config checks inputs state after :=
  (processEpoch_trace computed).transport (Kept config checks inputs) Kept.refl
    (fun one two => one.trans two) fun _ _ _ _ ok => .epochStage early ok

/-- A slot keeps the relation. -/
private theorem Kept.advanceSlot {state after : BeaconState preset fork} (early : fork < .pq)
    (computed : Consensus.advanceSlot config checks state = .ok after) :
    Kept config checks inputs state after := by
  obtain ⟨run, rfl⟩ := advanceSlot_steps computed
  have first : Kept config checks inputs state run.cached := by
    obtain ⟨_, cachedEq⟩ := processSlot_ok run.cachedOk
    rw [cachedEq]
    exact .of_validators
  have second : Kept config checks inputs run.cached run.epoched := by
    obtain ⟨_, epochedOk⟩ | ⟨_, same⟩ := processEpochIfLastSlot_cases run.epochedOk
    · exact .processEpoch early epochedOk
    · rw [same]
      exact .refl _
  exact first.trans (second.trans .of_validators)

/-! ## Upgrades -/

/-- A validator not yet active waits as a deposit for its key. -/
private theorem Kept.queuePreActivation {electra : .pectra ≤ fork} {index : ValidatorIndex}
    {state after : BeaconState preset fork}
    (computed : Consensus.queuePreActivation state electra index = .ok after) :
    Kept config checks inputs state after := by
  simp only [Consensus.queuePreActivation, bind_ok_iff, liftAccessor_ok, pure, Except.pure,
    Except.ok.injEq] at computed
  obtain ⟨validator, found, _, -, _, appended, _, balanced, _, set, rfl⟩ := computed
  obtain ⟨_, rfl⟩ := setBalance_ok balanced
  have keys := validatorKeys_setValidator (old := validator) set found rfl
  exact .push keys electra (appendWithinLimit_data appended)
    (.inr (List.mem_map.mpr ⟨validator, Array.mem_toList_iff.mpr (mem_of_getValidator found),
      rfl⟩))

/-- A validator with compounding credentials waits with its excess as a deposit for its key. -/
private theorem Kept.queueCompoundingExcess {electra : .pectra ≤ fork} {index : Nat}
    {state after : BeaconState preset fork}
    (computed : Consensus.queueCompoundingExcess state electra index = .ok after) :
    Kept config checks inputs state after := by
  rcases queueCompoundingExcess_cases computed with rfl | ⟨_, -, -, queued⟩
  · exact .refl _
  · exact .queueExcessActiveBalance queued

/-- The Electra upgrade queues deposits only for keys of the registry. -/
private theorem Kept.upgradeToElectra {pre : BeaconState preset .dencun}
    {post : BeaconState preset .pectra} (computed : upgradeToElectra config pre = .ok post) :
    Kept config checks inputs pre post := by
  simp only [Consensus.upgradeToElectra, bind_ok_iff] at computed
  obtain ⟨_, -, _, -, _, -, _, -, middle, queued, compounded⟩ := computed
  have one := Kept.foldlM (config := config) (checks := checks) (inputs := inputs)
    (fun _ _ _ _ ok => .queuePreActivation ok) queued
  have two := Kept.foldlM (config := config) (checks := checks) (inputs := inputs)
    (fun _ _ _ _ ok => .queueCompoundingExcess ok) compounded
  refine (Kept.trans ?_ one).trans two
  -- The carried state has the keys of the registry and an empty queue.
  exact .of_queue rfl fun _ deposit member => absurd member
    (by simp [carryFields, show ¬Fork.pectra ≤ .dencun by decide])

/-- The Gloas onboarding of builders keeps the registry and adds nothing to the queue. -/
private theorem onboardBuildersFromPendingDeposits_kept
    {state after : BeaconState preset .glamsterdam}
    (computed : onboardBuildersFromPendingDeposits config checks state = .ok after) :
    after.validators = state.validators ∧
      ∀ deposit ∈ (after.pendingDeposits (by decide)).data,
        deposit ∈ (state.pendingDeposits (by decide)).data := by
  refine ⟨by
    obtain ⟨⟨_, _, rfl⟩, -⟩ := onboardBuildersFromPendingDeposits_spec computed
    rfl, fun deposit member => Array.mem_toList_iff.mp ?_⟩
  unfold onboardBuildersFromPendingDeposits at computed
  obtain ⟨⟨folded, kept⟩, foldedOk, rest⟩ := bind_ok_iff.mp computed
  cases rest
  rw [← Array.foldlM_toList] at foldedOk
  -- Each deposit that the fold keeps is one of the queue.
  refine foldlM_ok_invariant_of_mem
    (fun pair => ∀ d ∈ pair.2, d ∈ (state.pendingDeposits (by decide)).data.toList)
    (fun _ _ _ inside prior ok d member => by
      rcases onboardDeposit_cases ok with ⟨-, pushed⟩ | ⟨same, -⟩ | ⟨-, same, -⟩
      · rw [pushed] at member
        rcases Array.mem_push.mp member with old | rfl
        · exact prior d old
        · exact inside
      all_goals exact prior d (same ▸ member))
    (fun _ empty => absurd empty (by simp)) foldedOk deposit member

/-- Each upgrade before PQ keeps the relation; the upgrade to PQ rewrites every key. -/
private theorem Kept.upgradeNext {forked : ForkedBeaconState preset}
    {next : {post : ForkedBeaconState preset // forked.fork < post.fork}}
    (computed : upgradeNext config checks forked = .ok next) (early : next.val.fork < .pq) :
    Kept config checks inputs forked.state next.val.state := by
  obtain ⟨fork, state⟩ := forked
  cases fork <;>
    simp only [Consensus.upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq, throw,
      throwThe, MonadExceptOf.throw, reduceCtorEq] at computed
  · obtain ⟨_, upgraded, rfl⟩ := computed
    exact .of_carried (upgradeToAltair_spec upgraded).1 fun electra =>
      absurd electra (by decide : ¬Fork.pectra ≤ .altair)
  · subst computed
    exact .of_carried rfl fun electra => absurd electra (by decide : ¬Fork.pectra ≤ .bellatrix)
  · subst computed
    exact .of_carried rfl fun electra => absurd electra (by decide : ¬Fork.pectra ≤ .shapella)
  · subst computed
    exact .of_carried rfl fun electra => absurd electra (by decide : ¬Fork.pectra ≤ .dencun)
  · obtain ⟨_, upgraded, rfl⟩ := computed
    exact .upgradeToElectra upgraded
  · obtain ⟨_, upgraded, rfl⟩ := computed
    have validators := (upgradeToFulu_spec upgraded).1
    simp only [upgradeToFulu, bind_ok_iff, liftAccessor_ok, pure, Except.pure,
      Except.ok.injEq] at upgraded
    obtain ⟨_, _, rfl⟩ := upgraded
    exact .of_carried validators fun _ => ⟨(by decide : Fork.pectra ≤ .pectra), rfl⟩
  · obtain ⟨_, upgraded, rfl⟩ := computed
    simp only [upgradeToGloas, bind_ok_iff, liftAccessor_ok] at upgraded
    obtain ⟨_, -, _, -, onboarded⟩ := upgraded
    obtain ⟨validators, queue⟩ := onboardBuildersFromPendingDeposits_kept onboarded
    refine .of_queue (by unfold validatorKeys; rw [validators]; rfl) fun _ deposit member => ?_
    exact .inl ⟨(by decide : Fork.pectra ≤ .fusaka), queue deposit member⟩
  · obtain ⟨_, upgraded, rfl⟩ := computed
    obtain rfl := upgradeToHeze_ok_iff.mp upgraded
    obtain ⟨validators, -, -, -, -, queue, -⟩ := upgradeHezeFields_lists (config := config) state
    exact .of_carried validators fun _ => ⟨(by decide : Fork.pectra ≤ .glamsterdam), queue⟩
  · obtain ⟨_, -, rfl⟩ := computed
    exact absurd early (Nat.lt_irrefl _)

/-! ## Runs -/

/-- A step of a run whose deposits are among the inputs. -/
private theorem Kept.step {x y : ForkedBeaconState preset} (step : Step config checks x y)
    (early : y.fork < .pq) (sub : ∀ data, step.Deposit data → inputs data) :
    Kept config checks inputs x.state y.state := by
  have started := Nat.lt_of_le_of_lt step.chainStep.fork_le early
  cases step with
  | slot computed =>
    obtain ⟨advanced, advancedOk, upgraded⟩ := bind_ok_iff.mp computed
    exact (Kept.advanceSlot started advancedOk).trans <| processUpgrades_induction_within
      (property := fun u => Kept config checks inputs advanced u.state)
      (fun held stepOk later => held.trans (.upgradeNext stepOk later)) (.refl _) upgraded
      (.inl early)
  | block _ signed _ computed =>
    obtain ⟨blockRun, rfl⟩ := applySignedBlock_steps computed
    have blockOk := blockRun.processedOk
    exact .processBlock blockOk sub

/-- A run that ends before PQ, whose deposits are among the inputs. -/
private theorem Kept.run {x y : ForkedBeaconState preset} (run : Run config checks x y)
    (early : y.fork < .pq) (sub : ∀ data, run.Deposit data → inputs data) :
    Kept config checks inputs x.state y.state := by
  induction run with
  | nil => exact .refl _
  | snoc pre step ih =>
    -- The step does not move the fork back, so it starts before PQ.
    have before := Nat.lt_of_le_of_lt step.chainStep.fork_le early
    exact (ih before fun data input => sub data (.inl input)).trans
      (.step step early fun data input => sub data (.inr input))

/-- A deposit of the genesis, when its data is among the inputs. -/
private theorem Kept.genesisDeposit {before : fork < .hegota} {leaves : Array DepositData}
    {entry : Consensus.Deposit × Nat} {state after : BeaconState preset fork}
    (computed : Consensus.genesisDeposit config checks before leaves state entry = .ok after)
    (source : inputs entry.1.data) : Kept config checks inputs state after := by
  simp only [Consensus.genesisDeposit, bind_ok_iff] at computed
  obtain ⟨depositRoot, _, deposited⟩ := computed
  exact (Kept.of_validators
    (after := { state with eth1Data := fun _ => { state.eth1Data before with depositRoot } })).trans
    (.processDeposit deposited source)

/-- The activation of a validator at genesis keeps the keys and the queue. -/
private theorem Kept.activateAtGenesis {index : Nat} {state after : BeaconState preset fork}
    (computed : Consensus.activateAtGenesis state index = .ok after) :
    Kept config checks inputs state after := by
  have frame := frame_activateAtGenesis computed
  simp only [Consensus.activateAtGenesis, bind_ok_iff, liftAccessor_ok] at computed
  obtain ⟨_, _, _, _, set⟩ := computed
  have keys := validatorKeys_eq_of_prefix_size frame.pubkeysPrefix (sameSizes_setValidatorAt set).1
  obtain ⟨_, rfl⟩ := setValidatorAt_ok set
  exact .of_same keys rfl

/-- A genesis built from deposits has only keys of those deposits, which the deposit check accepts.
-/
private theorem depositsWitnessed_genesis {eth1BlockHash : Hash32} {eth1Timestamp : UInt64}
    {deposits : Array Deposit} {phase0 : fork = .phase0} {genesis : BeaconState preset fork}
    (initialized :
      initializeBeaconStateFromEth1 config checks eth1BlockHash eth1Timestamp deposits phase0 =
        .ok genesis) :
    DepositsWitnessed config checks (fun data => ∃ deposit ∈ deposits, deposit.data = data)
      genesis := by
  obtain ⟨genesisTime, bodyRoot, deposited, activated, root, depositedOk, activatedOk, rfl⟩ :=
    initializeBeaconStateFromEth1_ok initialized
  -- The empty state has no validator and, at Phase 0, no queue.
  have empty :
      DepositsWitnessed config checks (fun data => ∃ deposit ∈ deposits, deposit.data = data)
      (emptyGenesisState (preset := preset) config (lt_altair_of_phase0 phase0) genesisTime
        eth1BlockHash deposits.size.toUInt64 bodyRoot) :=
    ⟨by simp [validatorKeys, emptyGenesisState], fun electra => by
      subst phase0
      exact absurd electra (by decide)⟩
  have one := Kept.foldlM (config := config) (checks := checks)
    (inputs := fun data => ∃ deposit ∈ deposits, deposit.data = data)
    (fun _ entry _ member ok => .genesisDeposit ok
      ⟨entry.1, Array.mem_toList_iff.mp (List.fst_mem_of_mem_zipIdx member), rfl⟩) depositedOk
  have two := Kept.foldlM (config := config) (checks := checks)
    (inputs := fun data => ∃ deposit ∈ deposits, deposit.data = data)
    (fun _ _ _ _ ok => .activateAtGenesis ok) activatedOk
  exact (one.trans (two.trans .of_validators)).2 empty

/-- Each key of a run from a Phase 0 genesis of deposits is the key of a deposit the run took in. -/
theorem Run.depositsWitnessed {g last : ForkedBeaconState preset}
    -- The genesis takes an Eth1 block hash, a timestamp and a list of deposits.
    {eth1BlockHash : Hash32}
    {eth1Timestamp : UInt64} {deposits : Array Consensus.Deposit}
    -- The fork of the genesis state `g` is Phase 0.
    {phase0 : g.fork = .phase0}
    -- The genesis state `g` is built from those deposits.
    (initialized :
      initializeBeaconStateFromEth1 config checks eth1BlockHash eth1Timestamp deposits phase0 =
        .ok g.state)
    -- A run goes from `g` to `last`.
    (run : Run config checks g last) (early : last.fork < .pq) :
    -- Keys come from accepted inputs; from Electra queued deposits are inputs or for registry keys.
    DepositsWitnessed config checks
      -- The deposits are those of the genesis and those that the blocks of the run carry.
      (fun data => (∃ deposit ∈ deposits, deposit.data = data) ∨ run.Deposit data) last.state :=
  (Kept.run run early fun _ => .inr).2
    ((depositsWitnessed_genesis initialized).mono fun _ => .inl)

/-! ## Valid keys -/

/-- With the BLS checks, each key of a state whose keys are witnessed passes validation. -/
theorem DepositsWitnessed.keysValid {state : BeaconState preset fork}
    (held : DepositsWitnessed config .bls inputs state) : KeysValid state := by
  intro validator member
  obtain ⟨_, -, key, accepted⟩ := held.keys validator.pubkey
    (List.mem_map_of_mem (Array.mem_toList_iff.mpr member))
  rw [← key]
  exact keyValidatePoint_of_isValidDepositSignature accepted

/-- With the BLS checks, each key of a state kept from the last state of a run passes validation. -/
private theorem Run.keysValid_of_kept {g x : ForkedBeaconState preset}
    -- The genesis takes an Eth1 block hash, a timestamp and a list of deposits.
    {eth1BlockHash : Hash32}
    {eth1Timestamp : UInt64} {deposits : Array Consensus.Deposit}
    -- The fork of the genesis state `g` is Phase 0.
    {phase0 : g.fork = .phase0}
    -- With the BLS checks, the genesis state `g` is built from those deposits.
    (initialized :
      initializeBeaconStateFromEth1 config .bls eth1BlockHash eth1Timestamp deposits phase0 =
        .ok g.state)
    -- A run with the BLS checks goes from `g` to `x`, and `after` is a state of any fork.
    (run : Run config .bls g x) (early : x.fork < .pq) {f : Fork} {after : BeaconState preset f}
    -- The step from `x` to `after` keeps the keys and carries the deposit witnesses of the run.
    (step : Kept config .bls
      (fun data => (∃ deposit ∈ deposits, deposit.data = data) ∨ run.Deposit data) x.state after) :
    -- Every key of `after` passes validation.
    KeysValid after :=
  -- The run's state has its keys witnessed, and the step carries the witnesses over.
  (step.2 (run.depositsWitnessed initialized early)).keysValid

/-- With the BLS checks, each key of the state that a run reaches passes validation.

The run starts from a Phase 0 genesis of deposits, and ends before PQ. -/
theorem Run.keysValid {g last : ForkedBeaconState preset} {eth1BlockHash : Hash32}
    {eth1Timestamp : UInt64} {deposits : Array Consensus.Deposit} {phase0 : g.fork = .phase0}
    (initialized :
      initializeBeaconStateFromEth1 config .bls eth1BlockHash eth1Timestamp deposits phase0 =
        .ok g.state)
    (run : Run config .bls g last) (early : last.fork < .pq) : KeysValid last.state :=
  run.keysValid_of_kept initialized early (.refl _)

/-- With the BLS checks, each key of a state that stages of an epoch reach passes validation. -/
theorem Run.keysValid_of_epochTrace {g x : ForkedBeaconState preset}
    -- The genesis takes an Eth1 block hash, a timestamp and a list of deposits.
    {eth1BlockHash : Hash32}
    {eth1Timestamp : UInt64} {deposits : Array Consensus.Deposit}
    -- The fork of the genesis state `g` is Phase 0.
    {phase0 : g.fork = .phase0}
    -- With the BLS checks, the genesis state `g` is built from those deposits.
    (initialized :
      initializeBeaconStateFromEth1 config .bls eth1BlockHash eth1Timestamp deposits phase0 =
        .ok g.state)
    -- A run with the BLS checks goes from `g` to `x`.
    (run : Run config .bls g x) (early : x.fork < .pq) {cached : BeaconState preset x.fork}
    -- The roots of the slot of `x` are cached first, which gives `cached`.
    (cachedOk : processSlot x.state = .ok cached) {stages : List EpochStage}
    {reached : BeaconState preset x.fork}
    -- The stages take `cached` to `reached`.
    (trace : EpochTrace (EpochStage.action config .bls) stages cached reached) :
    -- Every key of `reached` passes validation.
    KeysValid reached := by
  let inputs := fun data => (∃ deposit ∈ deposits, deposit.data = data) ∨ run.Deposit data
  -- Caching the roots of the slot keeps the registry and the queue.
  have first : Kept config .bls inputs x.state cached := by
    obtain ⟨_, cachedEq⟩ := processSlot_ok cachedOk
    rw [cachedEq]
    exact .of_validators
  have second : Kept config .bls inputs cached reached :=
    trace.transport (Kept config .bls inputs) Kept.refl (fun one two => one.trans two)
      fun _ _ _ _ ok => .epochStage early ok
  exact run.keysValid_of_kept initialized early (first.trans second)

/-- With the BLS checks, each key of a state that a slot reaches passes validation.

The slot starts from the last state of a run.

The run starts from a Phase 0 genesis of deposits, and ends before PQ. -/
theorem Run.keysValid_of_advanceSlot {g x : ForkedBeaconState preset} {eth1BlockHash : Hash32}
    {eth1Timestamp : UInt64} {deposits : Array Consensus.Deposit} {phase0 : g.fork = .phase0}
    (initialized :
      initializeBeaconStateFromEth1 config .bls eth1BlockHash eth1Timestamp deposits phase0 =
        .ok g.state)
    (tail : Run config .bls g x) (early : x.fork < .pq) {advanced : BeaconState preset x.fork}
    (advancedOk : advanceSlot config .bls x.state = .ok advanced) : KeysValid advanced :=
  tail.keysValid_of_kept initialized early (.advanceSlot early advancedOk)

end EthLib.Consensus
