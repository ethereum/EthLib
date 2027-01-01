module

public import EthLib.Consensus.Proofs.Transition.EffectiveKept
public import EthLib.Consensus.Proofs.Transition.Totality.Bound
public import EthLib.Consensus.Proofs.Transition.Totality.Rewards
public import EthLib.Consensus.Transition.StateTransition
import EthLib.Consensus.Proofs.Accessors
import EthLib.Consensus.Proofs.Mutators
import EthLib.Consensus.Proofs.Transition.Block
import EthLib.Consensus.Proofs.Transition.BuilderRequests
import EthLib.Consensus.Proofs.Transition.Committees
import EthLib.Consensus.Proofs.Transition.EpochPending
import EthLib.Consensus.Proofs.Transition.Invariants
import EthLib.Consensus.Proofs.Transition.Operations
import EthLib.Consensus.Proofs.Transition.ParentPayload
import EthLib.Consensus.Proofs.Transition.RegistryLifecycle
import EthLib.Consensus.Proofs.Transition.SlashedPersistence
import EthLib.Consensus.Proofs.Transition.Requests
import EthLib.Consensus.Proofs.Transition.Withdrawals

/-!
# Proofs: a block raises the slashed balances by at most the balances not yet slashed

The slashed balances plus the effective balances not yet slashed do not grow in a block.

The slashed balances then rise by at most the effective balances not yet slashed before it.

They also rise by at most the largest cap for each validator that the slashings of a block name.

A block that sets no new slashed flag keeps the slashed balances.
-/

@[expose] public section

namespace EthLib.Consensus

open Base

variable {preset : Preset} {config : Config} {checks : SignatureChecks} {fork : Fork}

/-- The sum of the effective balances of the validators not slashed, below a position. -/
def unslashedBalanceSum (state : BeaconState preset fork) (count : Nat) : Nat :=
  ((List.range count).map fun j =>
    ((state.validators.data[j]?).map fun validator =>
      if validator.slashed then 0 else validator.effectiveBalance.toNat).getD 0).sum

/-! ## Steps that keep the slashed balances -/

section Same

private theorem same_setValidatorAt {s t : BeaconState preset fork} {i : Nat} {v : Validator}
    (ok : s.setValidatorAt i v = .ok t) : t.slashings = s.slashings := by
  obtain ⟨_, rfl⟩ := setValidatorAt_ok ok
  rfl

private theorem same_setValidator {s t : BeaconState preset fork}
    {i : ValidatorIndex} {v : Validator}
    (ok : s.setValidator i v = .ok t) : t.slashings = s.slashings :=
  same_setValidatorAt (by rwa [← setValidator_eq_setValidatorAt])

private theorem same_setBalance {s t : BeaconState preset fork} {i : ValidatorIndex} {b : Gwei}
    (ok : s.setBalance i b = .ok t) : t.slashings = s.slashings := by
  obtain ⟨_, rfl⟩ := setBalance_ok ok
  rfl

private theorem same_increase {s t : BeaconState preset fork} {i : ValidatorIndex} {amount : Gwei}
    (ok : increaseBalance s i amount = .ok t) : t.slashings = s.slashings :=
  same_setBalance (increaseBalance_ok ok).choose_spec

private theorem same_decrease {s t : BeaconState preset fork} {i : ValidatorIndex} {amount : Gwei}
    (ok : decreaseBalance s i amount = .ok t) : t.slashings = s.slashings :=
  same_setBalance (decreaseBalance_ok ok).choose_spec

private theorem same_exitChurn {s t : BeaconState preset fork}
    {electra : .pectra ≤ fork} {balance : Gwei} {epoch : Epoch}
    (ok : computeExitEpochAndUpdateChurn config s electra balance = .ok (t, epoch)) :
    t.slashings = s.slashings := by
  -- The result is a pair, so the equation is taken apart by its components.
  obtain ⟨_, ⟨⟩⟩ := computeExitEpochAndUpdateChurn_steps ok
  rfl

private theorem same_consolidationChurn {s t : BeaconState preset fork}
    {electra : .pectra ≤ fork} {balance : Gwei} {epoch : Epoch}
    (ok : computeConsolidationEpochAndUpdateChurn config s electra balance = .ok (t, epoch)) :
    t.slashings = s.slashings := by
  obtain ⟨_, ⟨⟩⟩ := computeConsolidationEpochAndUpdateChurn_steps ok
  rfl

private theorem same_partialWithdrawal {s t : BeaconState preset fork}
    {electra : .pectra ≤ fork} {index : ValidatorIndex}
    {validator : Validator} {amount owed : Gwei}
    (ok : requestPartialWithdrawal config s electra index validator amount owed = .ok t) :
    t.slashings = s.slashings := by
  rcases requestPartialWithdrawal_steps ok with rfl | ⟨_, _, _, _, _, churned, -, -, rfl⟩
  · rfl
  · have kept := same_exitChurn churned
    exact kept

private theorem same_withdrawalRequest {s t : BeaconState preset fork}
    {electra : .pectra ≤ fork} {request : WithdrawalRequest}
    (ok : processWithdrawalRequest config s electra request = .ok t) :
    t.slashings = s.slashings := by
  rcases withdrawalRequest_cases ok with rfl | ⟨_, _, _, exited⟩ | ⟨_, _, _, _, withdrawn⟩
  · rfl
  · exact slashings_initiateValidatorExit exited
  · exact same_partialWithdrawal withdrawn

private theorem same_depositRequest {s t : BeaconState preset fork}
    {electra : .pectra ≤ fork} {request : DepositRequest}
    (ok : processDepositRequest s electra request = .ok t) : t.slashings = s.slashings := by
  obtain ⟨_, rfl⟩ := processDepositRequest_ok ok
  rfl

private theorem same_excess {s t : BeaconState preset fork}
    {electra : .pectra ≤ fork} {index : ValidatorIndex}
    (ok : queueExcessActiveBalance s electra index = .ok t) : t.slashings = s.slashings := by
  obtain ⟨_, rfl⟩ := queueExcessActiveBalance_writes ok
  rfl

private theorem same_compounding {s t : BeaconState preset fork}
    {electra : .pectra ≤ fork} {index : ValidatorIndex}
    (ok : switchToCompoundingValidator s electra index = .ok t) : t.slashings = s.slashings := by
  obtain ⟨run, rfl⟩ := switchToCompoundingValidator_steps ok
  exact (same_excess run.queuedOk).trans (same_setValidator run.switchedOk)

private theorem same_queueConsolidation {s t : BeaconState preset fork} {electra : .pectra ≤ fork}
    {sourceIndex targetIndex : ValidatorIndex} {source : Validator}
    (ok : queueConsolidation config s electra sourceIndex source targetIndex = .ok t) :
    t.slashings = s.slashings := by
  obtain ⟨run, rfl⟩ := queueConsolidation_steps ok
  exact (same_setValidator run.writtenOk).trans (same_consolidationChurn run.churned)

private theorem same_consolidationRequest {s t : BeaconState preset fork} {electra : .pectra ≤ fork}
    {request : ConsolidationRequest}
    (ok : processConsolidationRequest config s electra request = .ok t) :
    t.slashings = s.slashings := by
  rcases consolidationRequest_cases ok with rfl | ⟨_, _, _, switched⟩ | ⟨_, _, _, _, _, queued⟩
  · rfl
  · exact same_compounding switched
  · exact same_queueConsolidation queued

private theorem same_withdrawals {s t : BeaconState preset fork} {capella : .shapella ≤ fork}
    {payload : Until .glamsterdam fork (ExecutionPayload preset fork)}
    (ok : processWithdrawals s capella payload = .ok t) : t.slashings = s.slashings := by
  have expected {a b : BeaconState preset fork} {expected : ExpectedWithdrawals}
      (applied : applyExpectedWithdrawals a capella expected = .ok b) :
      b.slashings = a.slashings := by
    apply applyExpectedWithdrawals_of_setters (fun a b => b.slashings = a.slashings)
      (fun _ => rfl) (fun one two => two.trans one)
      (fun withdrawn => by rw [applyWithdrawal_eq withdrawn]) _ _ _ _ _ _ applied
    all_goals exact fun _ _ => rfl
  exact processWithdrawals_of (fun a b => b.slashings = a.slashings) rfl (fun _ => expected) ok

private theorem same_blockExecution {s t : BeaconState preset fork}
    {engine : ExecutionEngine preset fork} {body : BeaconBlockBody preset fork}
    {bellatrix : .bellatrix ≤ fork}
    (ok : processBlockExecution config checks engine s body bellatrix = .ok t) :
    t.slashings = s.slashings :=
  processBlockExecution_of_writes (fun a b => b.slashings = a.slashings) rfl
    (fun one two => two.trans one) same_withdrawals (fun _ _ => rfl) ok

/-- A fold whose every step keeps the slashed balances keeps them. -/
private theorem same_foldlM {α ε : Type} {step : BeaconState preset fork → α → Except ε _}
    (each : ∀ a x b, step a x = .ok b → b.slashings = a.slashings) {items : List α}
    {a b : BeaconState preset fork} (computed : items.foldlM step a = .ok b) :
    b.slashings = a.slashings :=
  foldlM_ok_invariant (fun c => c.slashings = a.slashings)
    (fun _ _ _ before ok => (each _ _ _ ok).trans before) rfl computed

private theorem same_parentPayload {s t : BeaconState preset fork}
    {gloas : .glamsterdam ≤ fork} {body : BeaconBlockBody preset fork}
    (ok : processParentExecutionPayload config checks s gloas body = .ok t) :
    t.slashings = s.slashings := by
  rcases processParentExecutionPayload_ok ok with ⟨-, -, rfl⟩ |
    ⟨-, settled, _, _, _, _, _, _, _, _, settledOk, depositsOk, withdrawalsOk, consolidationsOk,
      buildersOk, exitsOk, -, -, rfl⟩
  · rfl
  have settledSame : settled.slashings = s.slashings := by
    rw [settleParentPayment_eq settledOk]
  have builders := same_foldlM (fun _ _ _ ok => by
    obtain ⟨_, rfl⟩ := processBuilderDepositRequest_builders ok
    rfl) buildersOk
  have exits := same_foldlM (fun _ _ _ ok => by
    obtain ⟨_, rfl⟩ := processBuilderExitRequest_builders ok
    rfl) exitsOk
  exact exits.trans <| builders.trans <|
    (same_foldlM (fun _ _ _ => same_consolidationRequest) consolidationsOk).trans <|
    (same_foldlM (fun _ _ _ => same_withdrawalRequest) withdrawalsOk).trans <|
    (same_foldlM (fun _ _ _ => same_depositRequest) depositsOk).trans settledSame

private theorem same_add {s t : BeaconState preset fork} {key : Cryptography.Bls.BLSPubkey}
    {credentials : Bytes32} {amount : Gwei}
    (ok : addValidatorToRegistry s key credentials amount = .ok t) :
    t.slashings = s.slashings := by
  obtain ⟨_, rfl⟩ := addValidatorToRegistry_ok ok
  rfl

private theorem same_deposit {s t : BeaconState preset fork} {before : fork < .heze}
    {deposit : Deposit} (ok : processDeposit config checks before s deposit = .ok t) :
    t.slashings = s.slashings := by
  obtain ⟨_, _, next, _, applied⟩ := processDeposit_ok ok
  rcases applyDeposit_cases applied with rfl | ⟨_, _, _, rfl | ⟨-, added⟩, -, rfl⟩ | ⟨_, pending⟩
  · rfl
  · rfl
  · have kept := same_add added
    exact kept
  · rcases applyPendingDeposit_cases pending with rfl | ⟨_, raised⟩ | ⟨_, added⟩
    · rfl
    · have kept := same_increase raised
      exact kept
    · have kept := same_add added
      exact kept

private theorem same_attestation {s t : BeaconState preset fork}
    {attestation : Attestation preset fork} {parentSlot : Slot}
    (ok : processAttestation config checks s parentSlot attestation = .ok t) :
    t.slashings = s.slashings := by
  by_cases altair : Fork.altair ≤ fork
  · rw [processAttestation_of_altair altair] at ok
    obtain ⟨run, rfl⟩ := processAttestationAltair_steps ok
    have flagged : (setEpochParticipation s
        (attestation.data.target.epoch == getCurrentEpoch s) run.updated).slashings =
          s.slashings := by
      rw [setEpochParticipation_eq]
    have raised := (same_increase run.raisedOk).trans flagged
    rw [run.result_writes]
    exact raised
  · obtain ⟨_, _, _, _, _, recorded, _⟩ := processAttestation_records (Nat.lt_of_not_le altair) ok
    have kept := recordPendingAttestation_ok recorded
    split at kept
    all_goals
      obtain ⟨_, rest⟩ := kept
      rw [← rest]

end Same

/-! ## The slashed balances plus the effective balances not slashed -/

section Potential

/-- The effective balance at a position if its validator is not slashed, and zero otherwise. -/
private def unslashedAt (state : BeaconState preset fork) (j : Nat) : Nat :=
  ((state.validators.data[j]?).map fun validator =>
    if validator.slashed then 0 else validator.effectiveBalance.toNat).getD 0

private theorem unslashedBalanceSum_eq (state : BeaconState preset fork) (count : Nat) :
    unslashedBalanceSum state count = ((List.range count).map (unslashedAt state)).sum := rfl

/-- The slashed balances plus the effective balances not slashed, below a position. -/
private def potential (count : Nat) (state : BeaconState preset fork) : Nat :=
  slashedBalanceSum state + unslashedBalanceSum state count

/-- A step keeps the slashed balances, each earlier effective balance and each slashed flag. -/
private def Kept (a b : BeaconState preset fork) : Prop :=
  b.slashings = a.slashings ∧ EffectiveKept a b ∧ Frame a b

private theorem Kept.refl (a : BeaconState preset fork) : Kept a a :=
  ⟨rfl, EffectiveKept.refl a, Frame.refl a⟩

private theorem Kept.trans {a b c : BeaconState preset fork} (one : Kept a b) (two : Kept b c) :
    Kept a c :=
  ⟨two.1.trans one.1, EffectiveKept.trans one.2.1 two.2.1 one.2.2.registryGrows,
    one.2.2.trans two.2.2⟩

/-- A position of the earlier registry holds no more unslashed balance after a kept step. -/
private theorem unslashedAt_le {a b : BeaconState preset fork} (kept : EffectiveKept a b)
    (frame : Frame a b) {j : Nat} (inside : j < a.validators.data.size) :
    unslashedAt b j ≤ unslashedAt a j := by
  have inside' := Nat.lt_of_lt_of_le inside frame.registryGrows
  have same := kept j inside
  simp only [effectiveAt, Array.getElem?_eq_getElem inside, Array.getElem?_eq_getElem inside',
    Option.map_some, Option.getD_some] at same
  have flag := frame.slashed j _ _ (Array.getElem?_eq_getElem inside)
    (Array.getElem?_eq_getElem inside')
  simp only [unslashedAt, Array.getElem?_eq_getElem inside, Array.getElem?_eq_getElem inside',
    Option.map_some, Option.getD_some, same]
  split <;> split <;> simp_all

/-- A kept step does not raise the slashed balances plus the effective balances not slashed.

The registry must cover the positions. -/
private theorem potential_le_of_kept {count : Nat} {a b : BeaconState preset fork}
    (covers : count ≤ a.validators.data.size) (kept : Kept a b) :
    potential count b ≤ potential count a := by
  unfold potential slashedBalanceSum
  rw [kept.1, unslashedBalanceSum_eq, unslashedBalanceSum_eq]
  refine Nat.add_le_add_left (sum_map_le_sum_map fun j member => ?_) _
  exact unslashedAt_le kept.2.1 kept.2.2 (Nat.lt_of_lt_of_le (List.mem_range.mp member) covers)

/-- Slashing a validator raises the slashed balances by at most its effective balance. -/
private theorem slashedBalanceSum_slash {a b : BeaconState preset fork} {i : ValidatorIndex}
    {whistleblower : Option ValidatorIndex} (ok : slashValidator config a i whistleblower = .ok b) :
    slashedBalanceSum b ≤ slashedBalanceSum a + effectiveAt ⟨fork, a⟩ i.toNat := by
  have kept := effectiveKept_slash ok
  obtain ⟨run, done⟩ := slashValidator_ok ok
  -- The last steps change only the balances and the builder payments.
  have tail : b.validators = run.marked.validators ∧ b.slashings = run.slashings := by
    have lowerValidators := decreaseBalance_validators run.loweredOk
    have lowerSlashings := same_decrease run.loweredOk
    have validators : run.whistleblowerPaid.validators = run.marked.validators :=
      (increaseBalance_validators run.whistleblowerPaidOk).trans
        ((increaseBalance_validators run.raisedOk).trans lowerValidators)
    have written : run.whistleblowerPaid.slashings = run.slashings :=
      (same_increase run.whistleblowerPaidOk).trans
        ((same_increase run.raisedOk).trans lowerSlashings)
    rw [done, run.result_writes]
    exact ⟨validators, written⟩
  have earlier : run.marked.slashings = a.slashings :=
    (same_setValidator run.markedOk).trans (slashings_initiateValidatorExit run.exitedOk)
  -- The slashed balances rise by the effective balance of the validator.
  have readOk := run.slashedOk
  have writeOk := run.slashingsOk
  have nonzero : preset.EPOCHS_PER_SLASHINGS_VECTOR ≠ 0 := by
    intro zero
    simp [readCircular, zero] at readOk
  simp only [readCircular, nonzero, ↓reduceDIte, Except.ok.injEq] at readOk
  simp only [writeCircularRooted, nonzero, ↓reduceDIte, Except.ok.injEq] at writeOk
  obtain ⟨_, totalNat⟩ := Base.Uint64.addChecked_ok_iff.mp run.totalOk
  have summed : slashedBalanceSum b + run.slashed.toNat =
      slashedBalanceSum a + run.total.toNat := by
    unfold slashedBalanceSum
    rw [tail.2, ← writeOk, ← readOk, ← earlier]
    simp only [Serialization.Ssz.RootedVector.elements_set, Vector.toList_set, List.map_set]
    have moved := sum_set_add (l := run.marked.slashings.elements.toList.map (·.toNat))
      (i := (getCurrentEpoch a % preset.EPOCHS_PER_SLASHINGS_VECTOR).toNat)
      (by simp only [List.length_map, Vector.length_toList]; exact toNat_mod_lt nonzero)
      run.total.toNat
    simpa using moved
  -- The validator keeps its effective balance.
  obtain ⟨_, found, -⟩ := initiateValidatorExit_ok run.exitedOk
  rw [getValidator_eq_getValidatorAt, getValidatorAt_eq_ok_iff] at found
  have inside := (Array.getElem?_eq_some_iff.mp found).1
  obtain ⟨insideExited, marked⟩ := setValidator_ok run.markedOk
  have marks : b.validators.data[i.toNat]? = some { run.validator with
      slashed := true
      withdrawableEpoch := run.validator.withdrawableEpoch ⊔ run.withdrawable } := by
    rw [tail.1, marked]
    simp [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set]
  have same := kept i.toNat inside
  simp only [effectiveAt, marks, Option.map_some, Option.getD_some] at same
  unfold effectiveAt
  rw [← same]
  omega

/-- Slashing a validator not yet slashed moves its effective balance to the slashed balances.

The registry keeps its size.

Over the registry, the slashed balances plus the effective balances not slashed do not grow. -/
private theorem potential_slash {a b : BeaconState preset fork} {i : ValidatorIndex}
    {whistleblower : Option ValidatorIndex} {v : Validator} (found : getValidator a i = .ok v)
    (fresh : v.slashed = false) (ok : slashValidator config a i whistleblower = .ok b) :
    b.validators.data.size = a.validators.data.size ∧
      potential a.validators.data.size b ≤ potential a.validators.data.size a := by
  have sized := (sameSizes_slashValidator ok).1
  have kept := effectiveKept_slash ok
  have frame := (frame_slashValidator ok).toFrame
  have raised := slashedBalanceSum_slash ok
  have flagged := (slashValidator_slashedFlag ok).1
  refine ⟨sized, ?_⟩
  -- The validator is now slashed.
  simp only [slashedFlag, getValidator_eq_getValidatorAt, Except.map] at flagged
  rw [getValidator_eq_getValidatorAt, getValidatorAt_eq_ok_iff] at found
  have inside := (Array.getElem?_eq_some_iff.mp found).1
  have dropped : unslashedBalanceSum b a.validators.data.size + v.effectiveBalance.toNat ≤
      unslashedBalanceSum a a.validators.data.size := by
    rw [unslashedBalanceSum_eq, unslashedBalanceSum_eq]
    -- The slashed position loses its effective balance, and no other position rises.
    refine (Nat.add_comm _ _).trans_le (Nat.le_trans (add_sum_map_range_le (c := 0) inside ?_
      fun j below _ => unslashedAt_le kept frame below) (Nat.le_of_eq (Nat.zero_add _)))
    rw [Nat.zero_add, Nat.add_comm]
    split at flagged <;> simp_all [unslashedAt, effectiveAt, getValidatorAt_eq_ok_iff]
  simp only [effectiveAt, found, Option.map_some, Option.getD_some] at raised
  unfold potential
  omega

/-- A fold whose every step is kept is kept. -/
private theorem Kept.foldlM {α ε : Type} {step : BeaconState preset fork → α → Except ε _}
    (each : ∀ a x b, step a x = .ok b → Kept a b) {items : List α}
    {a b : BeaconState preset fork} (computed : items.foldlM step a = .ok b) : Kept a b :=
  foldlM_ok_invariant (Kept a) (fun _ _ _ before ok => before.trans (each _ _ _ ok))
    (Kept.refl a) computed

/-- A step that keeps the registry and the slashed balances, in a frame, is kept. -/
private theorem Kept.of_validators {a b : BeaconState preset fork}
    (validators : b.validators = a.validators) (slashings : b.slashings = a.slashings)
    (frame : Frame a b) : Kept a b :=
  ⟨slashings, effectiveKept_data (congrArg (·.data) validators), frame⟩

private theorem Kept.executionRequests {a b : BeaconState preset fork}
    {body : BeaconBlockBody preset fork} {electra : .pectra ≤ fork ∧ fork < .glamsterdam}
    (ok : processExecutionRequests config a body electra = .ok b) : Kept a b := by
  have requests := ok
  simp only [processExecutionRequests, bind_ok_iff, ← Array.foldlM_toList] at requests
  obtain ⟨_, deposits, _, withdrawals, consolidations⟩ := requests
  exact (Kept.foldlM (fun _ _ _ ok => ⟨same_depositRequest ok, effectiveKept_depositRequest ok,
      (frame_processDepositRequest ok).toFrame⟩) deposits).trans <|
    (Kept.foldlM (fun _ _ _ ok => ⟨same_withdrawalRequest ok,
      effectiveKept_withdrawalRequest ok, (frame_processWithdrawalRequest ok).toFrame⟩)
      withdrawals).trans
    (Kept.foldlM (fun _ _ _ ok => ⟨same_consolidationRequest ok,
      effectiveKept_consolidationRequest ok, (frame_processConsolidationRequest ok).toFrame⟩)
      consolidations)

/-- The steps of a block before its operations are kept, and keep the size of the registry. -/
private theorem Kept.operationsInput {engine : ExecutionEngine preset fork}
    {a input : BeaconState preset fork} {block : BeaconBlock preset fork}
    (started : OperationsInput config checks engine a block input) :
    Kept a input ∧ input.validators.data.size = a.validators.data.size := by
  refine ⟨started.step_of Kept Kept.refl Kept.trans (fun _ paid => ?_) (fun headed => ?_)
    (fun _ executed => ?_) (fun revealed => ?_) (fun _ voted => ?_), started.validators_size_eq⟩
  · -- The payload of the parent exits and consolidates validators, but adds none.
    exact ⟨same_parentPayload paid, (effectiveKept_parentPayload paid).1,
      (frame_processParentExecutionPayload paid).toFrame⟩
  · have frame := (frame_processBlockHeader headed).toFrame
    obtain ⟨_, _, rfl⟩ := processBlockHeader_eq headed
    exact Kept.of_validators rfl rfl frame
  · exact Kept.of_validators (processBlockExecution_validators executed)
      (same_blockExecution executed) (frame_processBlockExecution executed).toFrame
  · have frame := (frame_processRandao revealed).toFrame
    obtain ⟨_, rfl⟩ := processRandao_eq revealed
    exact Kept.of_validators rfl rfl frame
  · have frame := (frame_processEth1Data voted).toFrame
    obtain ⟨_, _, rest⟩ := processEth1Data_eq voted
    exact Kept.of_validators (by rw [← rest]) (by rw [← rest]) frame

/-- Within a registry of a fixed size, a step keeps that size.

It does not raise the slashed balances plus the effective balances not slashed. -/
private def Lowers (count : Nat) (a b : BeaconState preset fork) : Prop :=
  a.validators.data.size = count →
    b.validators.data.size = count ∧ potential count b ≤ potential count a

private theorem Lowers.refl (count : Nat) (a : BeaconState preset fork) : Lowers count a a :=
  fun sized => ⟨sized, Nat.le_refl _⟩

private theorem Lowers.trans {count : Nat} {a b c : BeaconState preset fork}
    (one : Lowers count a b) (two : Lowers count b c) : Lowers count a c := fun sized =>
  ⟨(two (one sized).1).1, Nat.le_trans (two (one sized).1).2 (one sized).2⟩

/-- Slashing a slashable validator does not raise the slashed plus the unslashed balances. -/
private theorem Lowers.slash {count : Nat} {a b : BeaconState preset fork} {i : ValidatorIndex}
    {whistleblower : Option ValidatorIndex} {v : Validator} (found : getValidator a i = .ok v)
    (slashable : isSlashableValidator v (getCurrentEpoch a) = true)
    (ok : slashValidator config a i whistleblower = .ok b) : Lowers count a b := by
  intro sized
  subst sized
  have fresh : v.slashed = false := by
    simp only [isSlashableValidator, Bool.and_eq_true, Bool.not_eq_true'] at slashable
    exact slashable.1.1
  exact potential_slash found fresh ok

private theorem Lowers.proposerSlashing {count : Nat} {a b : BeaconState preset fork}
    {slashing : ProposerSlashing}
    (ok : processProposerSlashing config checks a slashing = .ok b) : Lowers count a b := by
  obtain ⟨run, -⟩ := processProposerSlashing_steps ok
  exact Lowers.slash run.proposerOk run.slashable (slashValidator_of_processProposerSlashing ok)

private theorem Lowers.attesterSlashing {count : Nat} {a b : BeaconState preset fork}
    {slashing : AttesterSlashing preset fork}
    (ok : processAttesterSlashing config checks a slashing = .ok b) : Lowers count a b := by
  have folded := foldlM_slashIfSlashable_of_processAttesterSlashing ok
  exact foldlM_slashIfSlashable_rel (Lowers count) (Lowers.refl count) .trans
    (fun found slashable slashed => Lowers.slash found slashable slashed) folded

/-- The proposer slashings of a body, then attester slashings, keep the size of the registry.

They do not raise the slashed balances plus the effective balances not slashed. -/
private theorem lowers_slashings {count : Nat} {body : BeaconBlockBody preset fork}
    {attesters : List (AttesterSlashing preset fork)} {a proposed b : BeaconState preset fork}
    (proposersOk : body.proposerSlashings.data.toList.foldlM
      (processProposerSlashing config checks) a = .ok proposed)
    (attestersOk : attesters.foldlM (processAttesterSlashing config checks) proposed = .ok b) :
    Lowers count a b :=
  Lowers.trans
    (foldlM_ok_rel (Lowers count) (Lowers.refl _) Lowers.trans
      (fun _ _ _ ok => Lowers.proposerSlashing ok) proposersOk)
    (foldlM_ok_rel (Lowers count) (Lowers.refl _) Lowers.trans
      (fun _ _ _ ok => Lowers.attesterSlashing ok) attestersOk)

end Potential

/-- A block runs its two folds of slashings between steps that keep the slashed balances. -/
private theorem processBlock_slashings
    -- An execution engine, the states before and after the block, and the block.
    {engine : ExecutionEngine preset fork}
    {state after : BeaconState preset fork} {block : BeaconBlock preset fork}
    -- The block takes `state` to `after`.
    (computed : processBlock config checks engine state block = .ok after) :
    -- Three states: before the folds, after the proposer slashings, after the attester ones.
    ∃ input proposersDone slashingsDone,
      -- The steps before the folds keep the slashed balances, effective balances and flags.
      Kept state input ∧
      -- The steps before the folds keep the size of the registry.
      input.validators.data.size = state.validators.data.size ∧
      -- The proposer slashings take `input` to `proposersDone`.
      block.body.proposerSlashings.data.toList.foldlM (processProposerSlashing config checks)
        input = .ok proposersDone ∧
      -- The attester slashings take `proposersDone` to `slashingsDone`.
      block.body.attesterSlashings.data.toList.foldlM (processAttesterSlashing config checks)
        proposersDone = .ok slashingsDone ∧
      -- The steps after the folds keep the slashed balances, effective balances and flags.
      Kept slashingsDone after := by
  obtain ⟨run, rfl⟩ := processBlock_ok computed
  have head := Kept.operationsInput (.of_run run.input)
  obtain ⟨_, slashingsDone, _, proposersOk, slashingsOk, attestedOk, rest⟩ :=
    processOperations_folds_of Kept Kept.refl Kept.trans
      (fun deposited => ⟨same_deposit deposited, effectiveKept_processDeposit deposited,
        (frame_processDeposit deposited).toFrame⟩)
      (fun exited => ⟨slashings_initiateValidatorExit (processVoluntaryExit_initiates exited),
        effectiveKept_voluntaryExit exited, (frame_processVoluntaryExit exited).toFrame⟩)
      (fun changed => by
        obtain ⟨changeRun, rfl⟩ := processBlsToExecutionChange_ok changed
        have set := changeRun.nextOk
        exact ⟨same_setValidator set, effectiveKept_blsChange changed,
          (frame_processBlsToExecutionChange changed).toFrame⟩)
      (fun requested => Kept.executionRequests requested) run.operatedOk
  have tail : Kept run.operated run.result := run.syncedStep_of Kept Kept.refl fun _ synced => by
    have frame := (frame_processSyncAggregate synced).toFrame
    obtain ⟨_, rfl⟩ := processSyncAggregate_eq synced
    exact ⟨rfl, effectiveKept_data rfl, frame⟩
  have later := (Kept.foldlM (fun _ _ _ ok => ⟨same_attestation ok,
      effectiveKept_data (congrArg (·.data) (processAttestation_registry ok).1),
      frame_processAttestation ok⟩) attestedOk).trans (rest.trans tail)
  exact ⟨_, _, slashingsDone, head.1, head.2, proposersOk, slashingsOk, later⟩

/-- A block does not raise the slashed balances plus the effective balances not yet slashed.

The sums of the balances not slashed read the positions of the registry before the block. -/
theorem processBlock_slashedBalanceSum_add_le {engine : ExecutionEngine preset fork}
    {state after : BeaconState preset fork} {block : BeaconBlock preset fork}
    (computed : processBlock config checks engine state block = .ok after) :
    slashedBalanceSum after + unslashedBalanceSum after state.validators.data.size ≤
      slashedBalanceSum state + unslashedBalanceSum state state.validators.data.size := by
  -- A slashing adds the effective balance of its validator to the slashed balances of its epoch.
  --
  -- Only a validator that is not yet slashed can be slashed.
  --
  -- It stays slashed.
  --
  -- A block keeps the effective balance of each validator that was there before it.
  obtain ⟨_, _, _, head, sized, proposersOk, slashingsOk, later⟩ := processBlock_slashings computed
  -- The slashings run on the registry of the block, which they keep.
  have slashed := lowers_slashings (count := state.validators.data.size) proposersOk slashingsOk
    sized
  exact Nat.le_trans (potential_le_of_kept (Nat.le_of_eq slashed.1.symm) later) <|
    Nat.le_trans slashed.2 (potential_le_of_kept (Nat.le_refl _) head)

/-- The effective balances not slashed are at most all the effective balances. -/
theorem unslashedBalanceSum_le_effectiveBalanceSum (state : BeaconState preset fork) :
    unslashedBalanceSum state state.validators.data.size ≤ effectiveBalanceSum state := by
  rw [unslashedBalanceSum_eq, effectiveBalanceSum_eq_sum_range]
  refine sum_map_le_sum_map fun j _ => ?_
  unfold unslashedAt
  cases state.validators.data[j]? with
  | none => exact Nat.le_refl _
  | some validator =>
    simp only [Option.map_some, Option.getD_some]
    split <;> omega

/-- A block raises the slashed balances by at most the effective balances not slashed before it. -/
theorem processBlock_slashedBalanceSum_le {engine : ExecutionEngine preset fork}
    {state after : BeaconState preset fork} {block : BeaconBlock preset fork}
    (computed : processBlock config checks engine state block = .ok after) :
    slashedBalanceSum after ≤
      slashedBalanceSum state + unslashedBalanceSum state state.validators.data.size :=
  (Nat.le_add_right _ _).trans (processBlock_slashedBalanceSum_add_le computed)

/-! ## A block that slashes no new validator -/

section Quiet

/-- A step keeps each slashed flag, and keeps the slashed balances unless it sets a new flag. -/
private def FlagsKept (a b : BeaconState preset fork) : Prop :=
  (∀ j, slashedFlagAt a j = some true → slashedFlagAt b j = some true) ∧
    (b.slashings = a.slashings ∨
      ∃ j, slashedFlagAt a j ≠ some true ∧ slashedFlagAt b j = some true)

private theorem FlagsKept.refl (a : BeaconState preset fork) : FlagsKept a a :=
  ⟨fun _ => id, .inl rfl⟩

private theorem FlagsKept.trans {a b c : BeaconState preset fork} (one : FlagsKept a b)
    (two : FlagsKept b c) : FlagsKept a c := by
  refine ⟨fun j => two.1 j ∘ one.1 j, ?_⟩
  rcases one.2 with same | ⟨j, clean, marked⟩
  · rcases two.2 with same' | ⟨j, clean, marked⟩
    · exact .inl (same'.trans same)
    · exact .inr ⟨j, fun set => clean (one.1 j set), marked⟩
  · exact .inr ⟨j, clean, two.1 j marked⟩

private theorem FlagsKept.slash {a b : BeaconState preset fork} {index : ValidatorIndex}
    {validator : Validator} (found : getValidator a index = .ok validator)
    (slashable : isSlashableValidator validator (getCurrentEpoch a) = true)
    (computed : slashValidator config a index = .ok b) : FlagsKept a b := by
  have clean : validator.slashed = false := by simp_all [isSlashableValidator]
  obtain ⟨marked, others⟩ := slashValidator_slashedFlag computed
  have markedAt : slashedFlagAt b index.toNat = some true := by
    unfold slashedFlag at marked
    unfold slashedFlagAt
    cases read : getValidator b index with
    | error => simp [read, Except.map] at marked
    | ok w => simp_all [Except.map, getValidator_eq_ok_iff]
  refine ⟨fun j set => ?_, .inr ⟨index.toNat, ?_, markedAt⟩⟩
  · by_cases same : j = index.toNat
    · exact same ▸ markedAt
    · exact (others j same).trans set
  · simp [slashedFlagAt, getValidator_eq_ok_iff.mp found, clean]

end Quiet

/-- A block that sets no new slashed flag keeps the slashed balances, at every fork. -/
theorem processBlock_slashings_eq_of_flags {engine : ExecutionEngine preset fork}
    {state after : BeaconState preset fork} {block : BeaconBlock preset fork}
    -- The block takes `state` to `after`.
    (computed : processBlock config checks engine state block = .ok after)
    -- Each flag set after the block was set before it.
    (noNewFlag : ∀ j, slashedFlagAt after j = some true → slashedFlagAt state j = some true) :
    after.slashings = state.slashings := by
  obtain ⟨input, proposed, done, head, -, proposersOk, attestersOk, tail⟩ :=
    processBlock_slashings computed
  have proposers : FlagsKept input proposed :=
    foldlM_ok_rel FlagsKept FlagsKept.refl FlagsKept.trans (fun _ _ _ ok => by
      obtain ⟨run, -⟩ := processProposerSlashing_steps ok
      exact .slash run.proposerOk run.slashable (slashValidator_of_processProposerSlashing ok))
      proposersOk
  have attesters : FlagsKept proposed done :=
    foldlM_ok_rel FlagsKept FlagsKept.refl FlagsKept.trans (fun _ _ _ ok =>
      foldlM_slashIfSlashable_rel FlagsKept FlagsKept.refl FlagsKept.trans
        (fun found slashable slashed => .slash found slashable slashed)
        (foldlM_slashIfSlashable_of_processAttesterSlashing ok)) attestersOk
  rcases (proposers.trans attesters).2 with same | ⟨j, clean, marked⟩
  · exact tail.1.trans (same.trans head.1)
  · -- A flag that the folds set stays to the end, so the block would set a new flag.
    exact absurd ((SlashedPersistence.of_frame head.2.2).slashedFlagAt_true
      (noNewFlag j ((SlashedPersistence.of_frame tail.2.2).slashedFlagAt_true marked))) clean

/-- The number of validators that the slashings of a block body name, once for each slashing.

Each proposer slashing names one validator.

Each attester slashing names the signers of its first attestation, which include all it slashes. -/
def blockSlashingCount (body : BeaconBlockBody preset fork) : Nat :=
  body.proposerSlashings.data.size +
    (body.attesterSlashings.data.toList.map fun slashing =>
      slashing.attestation1.attestingIndices.data.size).sum

/-- The slashings of a body name at most the proposer slashings and signers that its types allow.

That is the limit on proposer slashings, plus that on attester slashings times signers. -/
theorem blockSlashingCount_le (body : BeaconBlockBody preset fork) :
    blockSlashingCount body ≤ preset.MAX_PROPOSER_SLASHINGS.toNat +
      (parameters preset fork).MAX_ATTESTER_SLASHINGS.toNat * maxAttesters preset fork := by
  have proposers := body.proposerSlashings.size_le_limit
  have attesters := body.attesterSlashings.size_le_limit
  -- Each attester slashing names at most the limit of signers.
  have names : (body.attesterSlashings.data.toList.map fun slashing =>
      slashing.attestation1.attestingIndices.data.size).sum ≤
        body.attesterSlashings.data.size * maxAttesters preset fork := by
    have summed := List.sum_le_length_nsmul (body.attesterSlashings.data.toList.map fun slashing =>
      slashing.attestation1.attestingIndices.data.size) (maxAttesters preset fork) (by
        intro size member
        obtain ⟨slashing, -, rfl⟩ := List.mem_map.mp member
        exact slashing.attestation1.attestingIndices.size_le_limit)
    simpa using summed
  have total := names.trans (Nat.mul_le_mul_right _ attesters)
  unfold blockSlashingCount
  omega

/-! ## The slashed balances against a count of the validators named -/

section Counted

/-- Each effective balance is at most the largest cap. -/
private def Bounded (state : BeaconState preset fork) : Prop :=
  ∀ j, effectiveAt ⟨fork, state⟩ j ≤ preset.largestEffectiveBalance

private theorem Bounded.of_capped {state : BeaconState preset fork}
    (capped : EffectiveBalancesCapped state) : Bounded state := by
  intro j
  unfold effectiveAt
  cases read : state.validators.data[j]? with
  | none => simp
  | some validator =>
    simp only [Option.map_some, Option.getD_some]
    have within := capped validator (Array.mem_of_getElem? read)
    exact (UInt64.le_iff_toNat_le.mp within).trans
      (maxEffectiveBalanceAtFork_le_largestEffectiveBalance preset fork validator)

/-- A step that keeps the earlier effective balances and adds no validator keeps the bound. -/
private theorem Bounded.of_kept {a b : BeaconState preset fork} (bounded : Bounded a)
    (kept : EffectiveKept a b) (sized : b.validators.data.size ≤ a.validators.data.size) :
    Bounded b := by
  intro j
  by_cases inside : j < a.validators.data.size
  · rw [kept j inside]
    exact bounded j
  · simp [effectiveAt, Array.getElem?_eq_none (Nat.le_trans sized (Nat.le_of_not_lt inside))]

/-- A fold that keeps a predicate raises a measure by at most a count per item, times a unit. -/
private theorem foldlM_counted {α β ε : Type} {step : β → α → Except ε β} (P : β → Prop)
    (measure : β → Nat) (count : α → Nat) (unit : Nat)
    (each : ∀ a x b, step a x = .ok b → P a → P b ∧ measure b ≤ measure a + count x * unit) :
    ∀ {xs : List α} {a b : β}, xs.foldlM step a = .ok b → P a →
      P b ∧ measure b ≤ measure a + (xs.map count).sum * unit := by
  intro xs a b computed holds
  have raised := foldlM_ok_weighted
    (fun b c => P b ∧ measure b ≤ measure a + c * unit) count
    (fun b x b' c held ok => by
      obtain ⟨kept, rise⟩ := each b x b' ok held.1
      refine ⟨kept, ?_⟩
      rw [Nat.add_mul]
      omega) (c := 0) (by simpa using holds) computed
  simpa using raised

/-- Slashing a validator keeps the bound, and raises the slashed balances by at most the cap. -/
private theorem Bounded.slash {a b : BeaconState preset fork} {i : ValidatorIndex}
    {whistleblower : Option ValidatorIndex} (ok : slashValidator config a i whistleblower = .ok b)
    (bounded : Bounded a) :
    Bounded b ∧ slashedBalanceSum b ≤ slashedBalanceSum a + 1 * preset.largestEffectiveBalance :=
  ⟨bounded.of_kept (effectiveKept_slash ok) (Nat.le_of_eq (sameSizes_slashValidator ok).1),
    (slashedBalanceSum_slash ok).trans
      (Nat.add_le_add_left ((bounded _).trans (Nat.le_of_eq (Nat.one_mul _).symm)) _)⟩

private theorem Bounded.proposerSlashing {a b : BeaconState preset fork}
    {slashing : ProposerSlashing}
    (ok : processProposerSlashing config checks a slashing = .ok b) (bounded : Bounded a) :
    Bounded b ∧ slashedBalanceSum b ≤ slashedBalanceSum a + 1 * preset.largestEffectiveBalance := by
  have slashed := slashValidator_of_processProposerSlashing ok
  exact Bounded.slash slashed bounded

/-- An attester slashing raises the slashed balances by at most the largest cap per signer.

The signers are those of its first attestation.

It keeps the bound. -/
private theorem Bounded.attesterSlashing {a b : BeaconState preset fork}
    {slashing : AttesterSlashing preset fork}
    (ok : processAttesterSlashing config checks a slashing = .ok b) (bounded : Bounded a) :
    Bounded b ∧ slashedBalanceSum b ≤ slashedBalanceSum a +
      slashing.attestation1.attestingIndices.data.size * preset.largestEffectiveBalance := by
  have folded := foldlM_slashIfSlashable_of_processAttesterSlashing ok
  have counted := foldlM_counted (fun step : BeaconState preset fork × Bool => Bounded step.1)
    (fun step => slashedBalanceSum step.1) (fun _ => 1) preset.largestEffectiveBalance
    (fun step _ _ ok before => by
      obtain ⟨middle, slashedAny⟩ := step
      obtain ⟨run, rfl⟩ := slashIfSlashable_steps ok
      exact run.result_of slashedAny ⟨before, Nat.le_add_right _ _⟩ fun _ _ slashed =>
        Bounded.slash slashed before)
      folded bounded
  refine ⟨counted.1, counted.2.trans (Nat.add_le_add_left ?_ _)⟩
  simp only [List.map_const', List.sum_replicate, Nat.nsmul_eq_mul, Nat.mul_one]
  refine Nat.mul_le_mul_right _ ((length_sortedSet_le _).trans ?_)
  exact (List.length_filter_le _ _).trans (by simp)

/-- The proposer slashings of a body, then a list of attester slashings, keep the bound. -/
private theorem counted_slashings
    -- A block body, a list of attester slashings and three states.
    {body : BeaconBlockBody preset fork}
    {attesters : List (AttesterSlashing preset fork)} {a proposed b : BeaconState preset fork}
    -- The proposer slashings of the body take `a` to `proposed`.
    (proposersOk : body.proposerSlashings.data.toList.foldlM
      (processProposerSlashing config checks) a = .ok proposed)
    -- The attester slashings take `proposed` to `b`.
    (attestersOk : attesters.foldlM (processAttesterSlashing config checks) proposed = .ok b)
    -- Each effective balance of `a` is at most the largest cap.
    (bounded : Bounded a) :
    -- Each effective balance of `b` is at most the largest cap.
    Bounded b ∧
      -- The slashed balances rise by at most the largest cap for each name counted.
      slashedBalanceSum b ≤ slashedBalanceSum a +
      (body.proposerSlashings.data.size + (attesters.map fun slashing =>
        slashing.attestation1.attestingIndices.data.size).sum) *
        preset.largestEffectiveBalance := by
  obtain ⟨boundedProposed, proposed⟩ := foldlM_counted Bounded slashedBalanceSum
    (fun _ => 1) preset.largestEffectiveBalance
    (fun _ _ _ ok => Bounded.proposerSlashing ok) proposersOk bounded
  obtain ⟨boundedAttested, attested⟩ := foldlM_counted Bounded slashedBalanceSum
    (fun slashing => slashing.attestation1.attestingIndices.data.size)
    preset.largestEffectiveBalance
    (fun _ _ _ ok => Bounded.attesterSlashing ok) attestersOk boundedProposed
  simp only [List.map_const', List.sum_replicate, Nat.nsmul_eq_mul, Nat.mul_one,
    Array.length_toList] at proposed
  refine ⟨boundedAttested, ?_⟩
  rw [Nat.add_mul]
  omega

end Counted

/-- A block raises the slashed balances by at most the largest cap per validator its slashings name.

The effective balances before it must be within their caps. -/
theorem processBlock_slashedBalanceSum_le_count {engine : ExecutionEngine preset fork}
    {state after : BeaconState preset fork} {block : BeaconBlock preset fork}
    (capped : EffectiveBalancesCapped state)
    (computed : processBlock config checks engine state block = .ok after) :
    slashedBalanceSum after ≤
      slashedBalanceSum state + blockSlashingCount block.body * preset.largestEffectiveBalance := by
  obtain ⟨_, _, _, head, sized, proposersOk, slashingsOk, later⟩ := processBlock_slashings computed
  have bounded := (Bounded.of_capped capped).of_kept head.2.1 (Nat.le_of_eq sized)
  have attested := (counted_slashings proposersOk slashingsOk bounded).2
  have kept : slashedBalanceSum after = slashedBalanceSum _ := congrArg
    (fun slashings => (slashings.elements.toList.map (·.toNat)).sum) later.1
  have started : slashedBalanceSum _ = slashedBalanceSum state := congrArg
    (fun slashings => (slashings.elements.toList.map (·.toNat)).sum) head.1
  unfold blockSlashingCount
  omega

/-- At the turn of an attester slashing of a block, the slashed balances are bounded. -/
theorem slashingTurn_slashed_le
    -- An execution engine, the state before the block, the turn, the block and a position.
    {engine : ExecutionEngine preset fork}
    {state turn : BeaconState preset fork} {block : BeaconBlock preset fork} {j : Nat}
    -- The effective balances before the block are within their caps.
    (capped : EffectiveBalancesCapped state)
    -- The turn is the state that the steps before attester slashing `j` reach.
    (turned : SlashingTurn config checks engine state block j turn) :
    -- The registry keeps its size.
    turn.validators.data.size = state.validators.data.size ∧
      -- Each effective balance from before the block is kept.
      EffectiveKept state turn ∧
      -- The slashed balances rise by at most one largest cap per name before the turn.
      slashedBalanceSum turn ≤ slashedBalanceSum state +
        -- A proposer slashing counts one name.
        (block.body.proposerSlashings.data.size +
          -- An attester slashing counts each index of its first attestation, with repeats.
          ((block.body.attesterSlashings.data.toList.take j).map fun slashing =>
            slashing.attestation1.attestingIndices.data.size).sum) *
          preset.largestEffectiveBalance := by
  obtain ⟨input, proposed, started, proposersOk, attestersOk⟩ := turned
  rw [← Array.foldlM_toList] at proposersOk
  obtain ⟨head, sized⟩ := Kept.operationsInput started
  -- The slashings keep each earlier effective balance and grow the registry.
  let Grows (a b : BeaconState preset fork) : Prop :=
    EffectiveKept a b ∧ a.validators.data.size ≤ b.validators.data.size
  have refl (a : BeaconState preset fork) : Grows a a := ⟨EffectiveKept.refl a, Nat.le_refl _⟩
  have trans {a b c : BeaconState preset fork} (one : Grows a b) (two : Grows b c) : Grows a c :=
    ⟨EffectiveKept.trans one.1 two.1 one.2, one.2.trans two.2⟩
  have proposedGrows := foldlM_ok_rel Grows refl trans (fun _ _ _ ok =>
    ⟨effectiveKept_proposerSlashing ok, (frame_processProposerSlashing ok).registryGrows⟩)
    proposersOk
  have turnGrows := foldlM_ok_rel Grows refl trans (fun _ _ _ ok =>
    ⟨effectiveKept_attesterSlashing ok, (frame_processAttesterSlashing ok).registryGrows⟩)
    attestersOk
  -- They keep the size of the registry.
  have turnSize := (lowers_slashings (count := input.validators.data.size) proposersOk
    attestersOk rfl).1
  have bounded := (Bounded.of_capped capped).of_kept head.2.1 (Nat.le_of_eq sized)
  have counted := (counted_slashings proposersOk attestersOk bounded).2
  have started : slashedBalanceSum input = slashedBalanceSum state := congrArg
    (fun slashings => (slashings.elements.toList.map (·.toNat)).sum) head.1
  refine ⟨turnSize.trans sized, EffectiveKept.trans head.2.1
    (trans proposedGrows turnGrows).1 head.2.2.registryGrows, by omega⟩

end EthLib.Consensus
