module

public import EthLib.Consensus.Proofs.Transition.Trace
import EthLib.Consensus.Proofs.Transition.Committees
import EthLib.Consensus.Proofs.Transition.RegistryLifecycle
import EthLib.Consensus.Proofs.Transition.RegistryOutcomes
import EthLib.Consensus.Proofs.Transition.WithdrawalCredentials

/-!
# Proofs: why a validator starts to exit along a run from PQ

Along a run from PQ, a validator of the first state that starts to exit ends slashed.

Otherwise it was active at or below the ejection balance as a slot began, or a request named it.

From PQ a block carries no signed voluntary exits, since [EIP-8531] moves them to such requests.

The request is a full withdrawal or a consolidation from the validator's withdrawal address.

It may also be a voluntary exit request that names the validator's leanXMSS key.

[EIP-8531]: https://github.com/ethereum/EIPs/blob/caebdb20acad081f068a882f6b834838aa5fe421/EIPS/eip-8531.md#beacon-block-operations
-/

@[expose] public section

namespace EthLib.Consensus

open EthLib EthLib.Base EthLib.Consensus EthLib.Base.Uint64

variable {preset : Preset} {fork : Base.Fork} {config : Config} {checks : SignatureChecks}
  {engine : ExecutionEngine preset fork}
  {state after : BeaconState preset fork}

/-- A reason for an exit is read only through the key and the withdrawal address. -/
private def ReadsKeyAndAddress (P : Nat → Validator → Prop) : Prop :=
  ∀ i a b, a.pubkey = b.pubkey →
    credentialAddress a.withdrawalCredentials = credentialAddress b.withdrawalCredentials →
    P i a → P i b

/-- Each validator keeps its position, key and withdrawal address, and a slashed one stays slashed.

It starts to exit only if it ends slashed or has a reason. -/
private structure ExitsWithReason (P : Nat → Validator → Prop) {fork' : Base.Fork}
    (state : BeaconState preset fork) (after : BeaconState preset fork') : Prop where
  validators : ∀ (i : Nat) (v : Validator), state.validators.data[i]? = some v →
    ∃ w, after.validators.data[i]? = some w ∧ w.pubkey = v.pubkey ∧
      credentialAddress w.withdrawalCredentials = credentialAddress v.withdrawalCredentials ∧
      (v.slashed = true → w.slashed = true) ∧
      (v.exitEpoch = FAR_FUTURE_EPOCH → w.exitEpoch ≠ FAR_FUTURE_EPOCH → w.slashed = true ∨ P i v)

namespace ExitsWithReason

variable {P : Nat → Validator → Prop}

private theorem refl (state : BeaconState preset fork) : ExitsWithReason P state state :=
  ⟨fun _ v found => ⟨v, found, rfl, rfl, id, fun far exited => absurd far exited⟩⟩

/-- Two steps compose when a reason of the second step carries back to the first. -/
private theorem trans {Q : Nat → Validator → Prop}
    -- A reason of the second step carries back across the same key and address.
    (carry : ∀ i a b, a.pubkey = b.pubkey →
      credentialAddress a.withdrawalCredentials = credentialAddress b.withdrawalCredentials →
      Q i a → P i b)
    {fork' fork'' : Base.Fork} {first : BeaconState preset fork}
    {second : BeaconState preset fork'} {third : BeaconState preset fork''}
    -- The first step keeps the relation with its reasons.
    (one : ExitsWithReason P first second)
    -- The second step keeps the relation with its own reasons.
    (two : ExitsWithReason Q second third) :
    -- The two steps keep the relation with the reasons of the first.
    ExitsWithReason P first third where
  validators i v found := by
    obtain ⟨m, mFound, mKey, mAddr, mSlash, mExit⟩ := one.validators i v found
    obtain ⟨w, wFound, wKey, wAddr, wSlash, wExit⟩ := two.validators i m mFound
    refine ⟨w, wFound, wKey.trans mKey, wAddr.trans mAddr, wSlash ∘ mSlash, fun far exited => ?_⟩
    by_cases mFar : m.exitEpoch = FAR_FUTURE_EPOCH
    · rcases wExit mFar exited with s | r
      · exact .inl s
      · exact .inr (carry i m v mKey mAddr r)
    · rcases mExit far mFar with s | r
      · exact .inl (wSlash s)
      · exact .inr r

private theorem of_data {fork' : Base.Fork} {after : BeaconState preset fork'}
    (same : after.validators.data = state.validators.data) : ExitsWithReason P state after :=
  ⟨fun _ v found =>
    ⟨v, by rw [same]; exact found, rfl, rfl, id, fun far exited => absurd far exited⟩⟩

/-- A reason implies a weaker one for the validators of the first state. -/
private theorem mono {Q : Nat → Validator → Prop}
    {fork' : Base.Fork} {after : BeaconState preset fork'}
    (imp : ∀ i v, state.validators.data[i]? = some v → P i v → Q i v)
    (h : ExitsWithReason P state after) : ExitsWithReason Q state after :=
  ⟨fun i v found => by
    obtain ⟨w, a, b, c, d, e⟩ := h.validators i v found
    exact ⟨w, a, b, c, d, fun far exited => (e far exited).imp_right (imp i v found)⟩⟩

private theorem append {validator : Validator}
    (added : after.validators.data = state.validators.data.push validator) :
    ExitsWithReason P state after where
  validators index old found := by
    have inside := (Array.getElem?_eq_some_iff.mp found).1
    refine ⟨old, ?_, rfl, rfl, id, fun far exited => absurd far exited⟩
    simpa [added, Array.getElem?_push, Nat.ne_of_lt inside] using found

private theorem foldlM {α ε : Type} {step : BeaconState preset fork → α → Except ε _}
    (stable : ReadsKeyAndAddress P) {items : List α}
    (kept : ∀ s x s', x ∈ items → step s x = .ok s' → ExitsWithReason P s s')
    (computed : items.foldlM step state = .ok after) : ExitsWithReason P state after :=
  foldlM_ok_invariant_of_mem (ExitsWithReason P state)
    (fun _ _ _ mem before ok => before.trans stable (kept _ _ _ mem ok)) (.refl state) computed

/-- Writing a validator keeps the relation when it keeps its key, address and slashed flag. -/
private theorem putValidator {index : Nat} {validator : Validator}
    -- The updated index is in bounds.
    (inside : index < state.validators.data.size)
    -- The pubkey is unchanged.
    (key : validator.pubkey = state.validators.data[index].pubkey)
    -- The withdrawal address is unchanged.
    (addr : credentialAddress validator.withdrawalCredentials =
      credentialAddress state.validators.data[index].withdrawalCredentials)
    -- Slashing is monotone.
    (slash : state.validators.data[index].slashed = true → validator.slashed = true)
    -- Starting to exit requires slashing or a reason.
    (exit : state.validators.data[index].exitEpoch = FAR_FUTURE_EPOCH →
      validator.exitEpoch ≠ FAR_FUTURE_EPOCH →
      validator.slashed = true ∨ P index state.validators.data[index]) :
    -- The updated state satisfies the exit provenance relation.
    ExitsWithReason P state (state.putValidator index inside validator) where
  validators other old found := by
    simp only [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set,
      Array.getElem?_set]
    split
    · rename_i same
      subst same
      have equal : state.validators.data[index] = old := by
        rw [Array.getElem?_eq_getElem inside] at found
        exact Option.some.inj found
      subst equal
      exact ⟨validator, by simp, key, addr, slash, exit⟩
    · exact ⟨old, found, rfl, rfl, id, fun far exited => absurd far exited⟩

private theorem setValidator {index : ValidatorIndex} {old validator : Validator}
    -- The validator at `index` is `old`.
    (found : getValidator state index = .ok old)
    -- Writing `validator` at `index` succeeds with `after`.
    (set : state.setValidator index validator = .ok after)
    -- The pubkey is unchanged.
    (key : validator.pubkey = old.pubkey)
    -- The withdrawal address is unchanged.
    (addr : credentialAddress validator.withdrawalCredentials =
      credentialAddress old.withdrawalCredentials)
    -- Slashing is monotone.
    (slash : old.slashed = true → validator.slashed = true)
    -- Starting to exit requires slashing or a reason.
    (exit : old.exitEpoch = FAR_FUTURE_EPOCH → validator.exitEpoch ≠ FAR_FUTURE_EPOCH →
      validator.slashed = true ∨ P index.toNat old) :
    -- The updated state satisfies the exit provenance relation.
    ExitsWithReason P state after := by
  obtain ⟨inside, rfl⟩ := setValidator_ok set
  have read : state.validators.data[index.toNat]? = some old := getValidator_eq_ok_iff.mp found
  rw [Array.getElem?_eq_getElem inside] at read
  have equal := Option.some.inj read
  refine putValidator inside ?_ ?_ ?_ ?_ <;> rw [equal]
  · exact key
  · exact addr
  · exact slash
  · exact exit

private theorem increaseBalance {index : ValidatorIndex} {delta : Gwei}
    (computed : increaseBalance state index delta = .ok after) : ExitsWithReason P state after :=
  of_data (by rw [increaseBalance_validators computed])

private theorem setValidatorAt {position : Nat} {old validator : Validator}
    -- The validator at `position` is `old`.
    (found : getValidatorAt state position = .ok old)
    -- Writing `validator` at `position` succeeds with `after`.
    (set : state.setValidatorAt position validator = .ok after)
    -- The pubkey is unchanged.
    (key : validator.pubkey = old.pubkey)
    -- The withdrawal address is unchanged.
    (addr : credentialAddress validator.withdrawalCredentials =
      credentialAddress old.withdrawalCredentials)
    -- Slashing is monotone.
    (slash : old.slashed = true → validator.slashed = true)
    -- Starting to exit requires slashing or a reason.
    (exit : old.exitEpoch = FAR_FUTURE_EPOCH → validator.exitEpoch ≠ FAR_FUTURE_EPOCH →
      validator.slashed = true ∨ P position old) :
    -- The updated state satisfies the exit provenance relation.
    ExitsWithReason P state after := by
  obtain ⟨inside, rfl⟩ := setValidatorAt_ok set
  have oldEq : state.validators.data[position] = old := by
    simpa [getValidatorAt, inside] using found
  refine putValidator inside ?_ ?_ ?_ ?_ <;> rw [oldEq]
  · exact key
  · exact addr
  · exact slash
  · exact exit

private theorem congr_left {fork' fork'' : Base.Fork} {s : BeaconState preset fork}
    {s' : BeaconState preset fork'} {t : BeaconState preset fork''}
    (same : s'.validators.data = s.validators.data) (h : ExitsWithReason P s' t) :
    ExitsWithReason P s t :=
  ⟨fun i v found => h.validators i v (by rw [same]; exact found)⟩

end ExitsWithReason

/-- The validator at a position found by its key has that key. -/
private theorem pubkey_of_first {s : BeaconState preset fork}
    {key : Cryptography.Bls.BLSPubkey} {n : Nat}
    {v : Validator}
    (first : Option.map (fun (x : Fin s.validators.data.size) => (x : Nat))
      (findValidatorByPubkey s key) = some n)
    (found : s.validators.data[n]? = some v) : v.pubkey = key := by
  cases h : findValidatorByPubkey s key with
  | none => simp [h] at first
  | some p =>
    have pn : (p : Nat) = n := by simpa [h] using first
    clear first
    have keyed := (Array.findFinIdx?_eq_some_iff.mp h).1
    simp only [beq_iff_eq] at keyed
    subst pn
    rw [Array.getElem?_eq_getElem p.isLt] at found
    rw [← Option.some.inj found]
    exact keyed

/-- A validator starts to exit at a position whose validator has a reason. -/
private theorem exitsWithReason_initiateValidatorExit {P : Nat → Validator → Prop}
    (stable : ReadsKeyAndAddress P)
    {index : ValidatorIndex}
    (reason : ∀ v, state.validators.data[index.toNat]? = some v → P index.toNat v)
    (computed : initiateValidatorExit config state index = .ok after) :
    ExitsWithReason P state after := by
  obtain ⟨validator, found, ⟨_, rfl⟩ | ⟨far, queued, _, _, queue, _, set⟩⟩ :=
    initiateValidatorExit_ok computed
  · exact .refl _
  · have same := (exitQueue_validators_removed queue).1
    have read := getValidator_eq_ok_iff.mp found
    exact (ExitsWithReason.of_data (by rw [same])).trans stable <|
      .setValidator ((getValidator_of_validators_eq same index).trans found) set rfl rfl id
        fun _ _ => .inr (reason validator read)

/-- A reason that names the slashed position can be dropped, since its validator ends slashed. -/
private theorem ExitsWithReason.drop_slashed {P : Nat → Validator → Prop} {index : Nat}
    {fork' : Base.Fork} {after : BeaconState preset fork'}
    (h : ExitsWithReason (fun i v => P i v ∨ i = index) state after)
    (slashedAt : ∀ w, after.validators.data[index]? = some w → w.slashed = true) :
    ExitsWithReason P state after :=
  ⟨fun i v found => by
    obtain ⟨w, a, b, c, d, e⟩ := h.validators i v found
    refine ⟨w, a, b, c, d, fun far exited => ?_⟩
    rcases e far exited with s | r | r
    · exact .inl s
    · exact .inr r
    · subst r; exact .inl (slashedAt w a)⟩

private theorem stable_or {P : Nat → Validator → Prop} (stable : ReadsKeyAndAddress P)
    (index : Nat) :
    ReadsKeyAndAddress (fun i v => P i v ∨ i = index) :=
  fun i a b k c h => h.imp (stable i a b k c) id

/-- A slashing keeps the relation: its validator ends slashed. -/
private theorem exitsWithReason_slashValidator {P : Nat → Validator → Prop}
    (stable : ReadsKeyAndAddress P)
    {slashedIndex : ValidatorIndex} {whistleblowerIndex : Option ValidatorIndex}
    (computed : slashValidator config state slashedIndex whistleblowerIndex = .ok after) :
    ExitsWithReason P state after := by
  obtain ⟨run, done⟩ := slashValidator_ok computed
  have cancelled : after.validators = run.whistleblowerPaid.validators := by
    rw [done, run.validators_result]
  have st := stable_or stable slashedIndex.toNat
  have first : ExitsWithReason (fun i v => P i v ∨ i = slashedIndex.toNat) state run.exited :=
    exitsWithReason_initiateValidatorExit st (fun _ _ => .inr rfl) run.exitedOk
  have second : ExitsWithReason (fun i v => P i v ∨ i = slashedIndex.toNat) run.exited run.marked :=
    .setValidator run.validatorOk run.markedOk rfl rfl (fun _ => rfl) (fun _ _ => .inl rfl)
  have rest : run.whistleblowerPaid.validators = run.marked.validators := by
    rw [increaseBalance_validators run.whistleblowerPaidOk, increaseBalance_validators run.raisedOk,
      decreaseBalance_validators run.loweredOk]
  -- The marked validator ends slashed.
  have markedAt : ∀ w, run.marked.validators.data[slashedIndex.toNat]? = some w →
      w.slashed = true := by
    obtain ⟨inside, eq⟩ := setValidator_ok run.markedOk
    intro w found
    rw [eq] at found
    simp only [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set,
      Array.getElem?_set] at found
    simp only [↓reduceIte, Option.some.injEq] at found
    rw [← found]
  refine ExitsWithReason.drop_slashed
    (first.trans st (second.trans st (.of_data (by rw [cancelled, rest])))) ?_
  intro w found
  rw [cancelled, rest] at found
  exact markedAt w found

/-- A full exit request of the list names the validator and comes from its withdrawal address. -/
private def WithdrawalRequestReason (requests : List WithdrawalRequest) :
    Nat → Validator → Prop := fun _ v =>
  ∃ r ∈ requests, r.amount = FULL_EXIT_REQUEST_AMOUNT ∧ r.validatorPubkey = v.pubkey ∧
    r.sourceAddress = credentialAddress v.withdrawalCredentials

/-- A request of the list consolidates the validator into another key, from its address. -/
private def ConsolidationRequestReason (requests : List ConsolidationRequest) :
    Nat → Validator → Prop := fun _ v =>
  ∃ r ∈ requests, r.sourcePubkey ≠ r.targetPubkey ∧ r.sourcePubkey = v.pubkey ∧
    r.sourceAddress = credentialAddress v.withdrawalCredentials

/-- A voluntary exit request of the list names the leanXMSS key of the validator. -/
private def ExitRequestReason (requests : List VoluntaryExitRequest) :
    Nat → Validator → Prop := fun _ v =>
  ∃ r ∈ requests, requestPubkey r.pubkey = v.pubkey

private theorem exitsWithReason_withdrawalRequest {P : Nat → Validator → Prop}
    (stable : ReadsKeyAndAddress P) {requests : List WithdrawalRequest}
    (reason : ∀ i v, WithdrawalRequestReason requests i v → P i v)
    {electra : .pectra ≤ fork} {request : WithdrawalRequest} (mem : request ∈ requests)
    (computed : processWithdrawalRequest config state electra request = .ok after) :
    ExitsWithReason P state after := by
  rcases withdrawalRequest_cases_owed computed with
    rfl | ⟨_, accepted, full, acc, exited⟩ | ⟨_, _, _, -, -, -, withdrawn⟩
  · exact .refl _
  · refine exitsWithReason_initiateValidatorExit stable (fun v found => ?_) exited
    have same : accepted = v := Option.some.inj (acc.found.symm.trans found)
    subst same
    exact reason _ _
      ⟨request, mem, full, (pubkey_of_first acc.first acc.found).symm, acc.address.symm⟩
  · exact .of_data (by rw [(requestPartialWithdrawal_kept withdrawn).1])

private theorem exitsWithReason_voluntaryExitRequest {P : Nat → Validator → Prop}
    (stable : ReadsKeyAndAddress P) {requests : List VoluntaryExitRequest}
    (reason : ∀ i v, ExitRequestReason requests i v → P i v)
    {pq : .pq ≤ fork} {request : VoluntaryExitRequest} (mem : request ∈ requests)
    (computed : processVoluntaryExitRequest config state pq request = .ok after) :
    ExitsWithReason P state after := by
  rcases voluntaryExitRequest_cases computed with rfl | ⟨_, accepted, acc, exited⟩
  · exact .refl _
  · refine exitsWithReason_initiateValidatorExit stable (fun v found => ?_) exited
    have same : accepted = v := Option.some.inj (acc.found.symm.trans found)
    subst same
    exact reason _ _ ⟨request, mem, (pubkey_of_first acc.first acc.found).symm⟩

private theorem exitsWithReason_consolidationRequest {P : Nat → Validator → Prop}
    (stable : ReadsKeyAndAddress P) {requests : List ConsolidationRequest}
    (reason : ∀ i v, ConsolidationRequestReason requests i v → P i v)
    {electra : .pectra ≤ fork} {request : ConsolidationRequest} (mem : request ∈ requests)
    (computed : processConsolidationRequest config state electra request = .ok after) :
    ExitsWithReason P state after := by
  rcases consolidationRequest_cases computed with rfl | ⟨_, _, _, switched⟩ |
    ⟨_, source, _, _, acc, queued⟩
  · exact .refl _
  · obtain ⟨run, rfl⟩ := switchToCompoundingValidator_steps switched
    refine (ExitsWithReason.setValidator run.validatorOk run.switchedOk rfl
      (credentialAddress_set_zero _ _) id
      (fun far exited => absurd far exited)).trans stable ?_
    obtain ⟨_, eq⟩ := queueExcessActiveBalance_writes run.queuedOk
    exact .of_data (by show run.queued.validators.data = _; rw [eq])
  · obtain ⟨run, rfl⟩ := queueConsolidation_steps queued
    refine (ExitsWithReason.of_data
      (by rw [(computeConsolidationEpochAndUpdateChurn_earliest run.churned).2.1])).trans stable
      ((ExitsWithReason.setValidator (old := source)
      (by exact getValidator_eq_ok_iff.mpr acc.sourceAt) run.writtenOk rfl rfl id
      (fun _ _ => .inr ?_)).trans stable (.of_data rfl))
    exact reason _ _ ⟨request, mem, acc.different,
      (pubkey_of_first acc.sourceFirst acc.sourceAt).symm, acc.address.symm⟩

/-- From PQ, the parent payload starts an exit only by one of its requests. -/
private theorem exitsWithReason_processParentExecutionPayload {P : Nat → Validator → Prop}
    -- The exit reason is stable across key and withdrawal address.
    (stable : ReadsKeyAndAddress P)
    -- The fork is at least PQ.
    {gloas : .glamsterdam ≤ fork} (pq : .pq ≤ fork) {body : BeaconBlockBody preset fork}
    -- Withdrawal requests entail `P`.
    (withdrawals : ∀ i v, WithdrawalRequestReason
      (body.parentExecutionRequests gloas).withdrawals.data.toList i v → P i v)
    -- Consolidation requests entail `P`.
    (consolidations : ∀ i v, ConsolidationRequestReason
      (body.parentExecutionRequests gloas).consolidations.data.toList i v → P i v)
    -- Voluntary exit requests entail `P`.
    (exits : ∀ i v, ExitRequestReason
      ((body.parentExecutionRequests gloas).voluntaryExits pq).data.toList i v → P i v)
    -- Processing the parent execution payload succeeds.
    (computed : processParentExecutionPayload config checks state gloas body = .ok after) :
    -- The resulting state satisfies the exit provenance relation.
    ExitsWithReason P state after := by
  rcases processParentExecutionPayload_ok computed with ⟨-, -, rfl⟩ |
    ⟨-, settled, _, _, _, _, exited, validatorRegistrations, builderRegistrations,
      requested, bits, settledOk, depositsOk, withdrawalsOk,
      consolidationsOk, buildersOk, exitsOk, -, requestedOk, -, rfl⟩
  · exact .refl _
  · have settledR : ExitsWithReason P state settled :=
      .of_data (by rw [settleParentPayment_eq settledOk])
    have depositsR := ExitsWithReason.foldlM (P := P) stable (fun _ _ _ _ ok => by
      obtain ⟨_, rfl⟩ := processDepositRequest_ok ok
      exact .of_data rfl) depositsOk
    have withdrawalsR := ExitsWithReason.foldlM (P := P) stable (fun _ _ _ mem ok =>
      exitsWithReason_withdrawalRequest stable withdrawals mem ok) withdrawalsOk
    have consolidationsR := ExitsWithReason.foldlM (P := P) stable (fun _ _ _ mem ok =>
      exitsWithReason_consolidationRequest stable consolidations mem ok) consolidationsOk
    have buildersR := ExitsWithReason.foldlM (P := P) stable (fun _ _ _ _ ok => by
      obtain ⟨_, _, rfl⟩ := processBuilderDepositRequest_builders ok
      exact .of_data rfl) buildersOk
    have exitsR := ExitsWithReason.foldlM (P := P) stable (fun _ _ _ _ ok => by
      obtain ⟨_, _, rfl⟩ := processBuilderExitRequest_builders ok
      exact .of_data rfl) exitsOk
    have requestedR : ExitsWithReason P { exited with
        validatorPqRegistrations := validatorRegistrations
        builderPqRegistrations := builderRegistrations } requested := by
      have ok := requestedOk
      unfold processParentVoluntaryExits at ok
      rw [dite_eq_left pq, ← Array.foldlM_toList] at ok
      exact ExitsWithReason.foldlM stable
        (fun _ _ _ mem ok => exitsWithReason_voluntaryExitRequest stable exits mem ok) ok
    have regR : ExitsWithReason P exited { exited with
        validatorPqRegistrations := validatorRegistrations
        builderPqRegistrations := builderRegistrations } := .of_data rfl
    have lastR : ExitsWithReason P requested { requested with
        executionPayloadAvailability := fun _ => ⟨bits⟩
        latestBlockHash := fun _ => (state.latestExecutionPayloadBid gloas).blockHash } :=
      .of_data rfl
    exact settledR.trans stable <| depositsR.trans stable <|
      withdrawalsR.trans stable <| consolidationsR.trans stable <| buildersR.trans stable <|
      exitsR.trans stable <| regR.trans stable <|
      requestedR.trans stable lastR

private theorem exitsWithReason_processAttesterSlashing {P : Nat → Validator → Prop}
    (stable : ReadsKeyAndAddress P)
    {slashing : AttesterSlashing preset fork}
    (computed : processAttesterSlashing config checks state slashing = .ok after) :
    ExitsWithReason P state after :=
  foldlM_slashIfSlashable_rel (ExitsWithReason P) .refl (fun one two => one.trans stable two)
    (fun _ _ ok => exitsWithReason_slashValidator stable ok)
    (foldlM_slashIfSlashable_of_processAttesterSlashing computed)

/-- From PQ the operations of a block start an exit only by a slashing. -/
private theorem exitsWithReason_processOperations {P : Nat → Validator → Prop}
    (stable : ReadsKeyAndAddress P)
    (pq : .pq ≤ fork) {body : BeaconBlockBody preset fork} {parentSlot : Consensus.Slot}
    (computed : processOperations config checks state body parentSlot = .ok after) :
    ExitsWithReason P state after := by
  have gloas : .glamsterdam ≤ fork := Nat.le_trans (by decide) pq
  have notPq : ¬ fork < .pq := Nat.not_lt.mpr pq
  -- From PQ a block carries no voluntary exits, credential changes or payload votes.
  have noExits : body.exits = #[] := by simp [BeaconBlockBody.exits, notPq]
  have noChanges : body.credentialChanges = #[] := by
    simp [BeaconBlockBody.credentialChanges, notPq]
  have noVotes : body.payloadVotes = #[] := by simp [BeaconBlockBody.payloadVotes, notPq]
  unfold processOperations at computed
  rw [dite_eq_left gloas] at computed
  obtain ⟨run, rfl⟩ := processOperationsGloas_steps computed
  have exited := run.exitedOk
  have changed := run.changedOk
  have voted := run.payloadAttestedOk
  rw [noExits] at exited
  rw [noChanges] at changed
  rw [noVotes] at voted
  simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at exited changed voted
  have resultEq : run.result = run.attested := by
    show run.payloadAttested = _
    rw [← voted, ← changed, ← exited]
  rw [resultEq]
  have proposersOk := run.proposerSlashedOk
  have slashingsOk := run.attesterSlashedOk
  have attestedOk := run.attestedOk
  have proposersR := ExitsWithReason.foldlM stable (fun _ _ _ _ ok =>
    exitsWithReason_slashValidator stable (slashValidator_of_processProposerSlashing ok))
    proposersOk
  have slashingsR := ExitsWithReason.foldlM stable (fun _ _ _ _ ok =>
    exitsWithReason_processAttesterSlashing stable ok) slashingsOk
  have attestedR := ExitsWithReason.foldlM (P := P) stable (fun _ _ _ _ ok =>
    .of_data (congrArg (·.data) (processAttestation_registry ok).1)) attestedOk
  exact proposersR.trans stable <| slashingsR.trans stable attestedR

/-- A step that names no reason composes after any. -/
private theorem stable_none {P : Nat → Validator → Prop} (i : Nat) (a b : Validator)
    (_ : a.pubkey = b.pubkey)
    (_ : credentialAddress a.withdrawalCredentials = credentialAddress b.withdrawalCredentials)
    (none : False) : P i b :=
  none.elim

private theorem exitsWithReason_applyPendingDeposit {P : Nat → Validator → Prop}
    {deposit : PendingDeposit}
    (computed : applyPendingDeposit config checks state deposit = .ok after) :
    ExitsWithReason P state after := by
  rcases applyPendingDeposit_cases computed with rfl | ⟨_, raised⟩ | ⟨_, added⟩
  · exact .refl _
  · exact .increaseBalance raised
  · exact .append (addValidatorToRegistry_validators_eq_push added)

/-- An epoch stage other than the registry updates starts no exit. -/
private theorem exitsWithReason_otherStage {k : EpochStage}
    (edge : EpochStage.Edge config checks k state after)
    (other : k ≠ .registry) : ExitsWithReason (fun _ _ => False) state after := by
  cases k
  case registry => exact absurd rfl other
  case pendingDeposits =>
    simp only [EpochStage.Edge] at edge
    split at edge
    · exact processPendingDeposits_of (ExitsWithReason (fun _ _ => False)) .refl
        (fun a b => a.trans stable_none b) (fun ok => exitsWithReason_applyPendingDeposit ok)
        (fun _ _ _ => .of_data rfl) edge
    · exact edge ▸ .refl _
  case effectiveBalances =>
    refine processEffectiveBalanceUpdates_induction (ExitsWithReason (fun _ _ => False) state)
      (fun _ _ _ before ok => before.trans stable_none ?_) (.refl state) edge
    simp only [updateEffectiveBalance, bind_ok_iff, liftAccessor_ok] at ok
    obtain ⟨validator, found, _, _, _, _, set⟩ := ok
    exact .setValidatorAt found set rfl rfl id (fun far exited => absurd far exited)
  all_goals exact .of_data (congrArg (·.data) (edge.validators_eq ⟨nofun, nofun, nofun⟩))

/-- The ejection reason: active at the epoch, with an effective balance at most the ejection one. -/
private def EjectionReason (config : Config) (epoch : Epoch) : Nat → Validator → Prop := fun _ v =>
  isActiveValidator v epoch = true ∧ v.effectiveBalance ≤ config.EJECTION_BALANCE

/-- From Electra, the registry updates start an exit only by an ejection, read at their start. -/
private theorem exitsWithReason_processRegistryUpdates (electra : .pectra ≤ fork)
    (computed : processRegistryUpdates config state = .ok after) :
    ExitsWithReason (EjectionReason config (getCurrentEpoch state)) state after where
  validators i v found := by
    obtain ⟨_, -, outcomes⟩ := processRegistryUpdates_cases_of_electra electra computed
    obtain ⟨w, wFound, outcome⟩ := outcomes i v found
    refine ⟨w, wFound, ?_⟩
    -- Only an ejection sets the exit epoch, and no outcome changes the key or the credentials.
    rcases outcome with ⟨-, -, -, rfl⟩ | ⟨-, -, -, -, rfl⟩ | ⟨-, active, low, -, -, -, rfl, -⟩ |
      ⟨-, -, -, rfl⟩ | ⟨-, -, -, rfl⟩
    · exact ⟨rfl, rfl, id, fun far exited => absurd far exited⟩
    · exact ⟨rfl, rfl, id, fun far exited => absurd far exited⟩
    · exact ⟨rfl, rfl, id, fun _ _ => .inr ⟨active, low⟩⟩
    · exact ⟨rfl, rfl, id, fun far exited => absurd far exited⟩
    · exact ⟨rfl, rfl, id, fun far exited => absurd far exited⟩

/-- Two states with the same validators and slot. -/
private def SameValidatorsAndSlot (a b : BeaconState preset fork) : Prop :=
  b.validators = a.validators ∧ b.slot = a.slot

/-- From Electra, an epoch transition starts an exit only by a slash or an ejection. -/
private theorem exitsWithReason_processEpoch (electra : .pectra ≤ fork)
    (computed : processEpoch config checks state = .ok after) :
    ExitsWithReason (EjectionReason config (getCurrentEpoch state)) state after := by
  obtain ⟨before, next, head, regOk, tail⟩ := processEpoch_cut .registry computed
  -- The stages before the registry updates keep the validators and the slot.
  have same : SameValidatorsAndSlot state before :=
    head.transport SameValidatorsAndSlot (fun _ => ⟨rfl, rfl⟩)
      (fun {_ _ _} one two => ⟨two.1.trans one.1, two.2.trans one.2⟩) fun _ member _ _ ok =>
        ⟨(EpochStage.action_cases.mp ok).validators_eq
          ⟨ne_of_mem_of_not_mem member (by decide), ne_of_mem_of_not_mem member (by decide),
            ne_of_mem_of_not_mem member (by decide)⟩,
          (EpochStage.action_cases.mp ok).slot_eq⟩
  have epochEq : getCurrentEpoch before = getCurrentEpoch state := by
    simp only [getCurrentEpoch, same.2]
  have reg := exitsWithReason_processRegistryUpdates electra (EpochStage.action_cases.mp regOk)
  rw [epochEq] at reg
  have rest : ExitsWithReason (fun _ _ => False) next after :=
    tail.transport (ExitsWithReason (fun _ _ => False)) .refl (fun a b => a.trans stable_none b)
      fun _ member _ _ ok => exitsWithReason_otherStage (EpochStage.action_cases.mp ok)
        (ne_of_mem_of_not_mem member (by decide))
  exact (ExitsWithReason.congr_left (congrArg (·.data) same.1) reg).trans stable_none rest

/-- The reasons a block from PQ gives: one of its parent-payload requests. -/
private def BlockReason {f : Base.Fork} (gloas : .glamsterdam ≤ f) (pq : .pq ≤ f)
    (body : BeaconBlockBody preset f) : Nat → Validator → Prop := fun i v =>
  WithdrawalRequestReason (body.parentExecutionRequests gloas).withdrawals.data.toList i v ∨
    ConsolidationRequestReason
      (body.parentExecutionRequests gloas).consolidations.data.toList i v ∨
    ExitRequestReason ((body.parentExecutionRequests gloas).voluntaryExits pq).data.toList i v

private theorem stable_block {f : Base.Fork} (gloas : .glamsterdam ≤ f) (pq : .pq ≤ f)
    (body : BeaconBlockBody preset f) : ReadsKeyAndAddress (BlockReason gloas pq body) := by
  intro i a b key addr h
  rcases h with ⟨r, mem, full, k, ad⟩ | ⟨r, mem, other, k, ad⟩ | ⟨r, mem, k⟩
  · exact .inl ⟨r, mem, full, k.trans key, ad.trans addr⟩
  · exact .inr (.inl ⟨r, mem, other, k.trans key, ad.trans addr⟩)
  · exact .inr (.inr ⟨r, mem, k.trans key⟩)

/-- A block from PQ starts an exit only by a slash or one of its parent-payload requests. -/
private theorem exitsWithReason_processBlock (pq : .pq ≤ fork) {block : BeaconBlock preset fork}
    (computed : processBlock config checks engine state block = .ok after) :
    ExitsWithReason (BlockReason (Nat.le_trans (by decide) pq) pq block.body) state after := by
  have gloas : .glamsterdam ≤ fork := Nat.le_trans (by decide) pq
  have hegota : .hegota ≤ fork := Nat.le_trans (by decide) pq
  have stable := stable_block gloas pq block.body
  obtain ⟨input, last, started, operatedOk, -, synced⟩ := processBlock_operationsInput computed
  have notAltair : ¬ (.altair ≤ fork ∧ fork < .pq) := fun h => absurd h.2 (Nat.not_lt.mpr pq)
  simp only [notAltair, ↓reduceDIte, pure, Except.pure, Except.ok.injEq] at synced
  subst synced
  -- The steps before the operations start an exit only by a parent-payload request.
  have inputR : ExitsWithReason (BlockReason gloas pq block.body) state input :=
    OperationsInput.step_of _ .refl (fun one two => one.trans stable two)
      (fun _ ok => exitsWithReason_processParentExecutionPayload stable pq (fun _ _ h => .inl h)
        (fun _ _ h => .inr (.inl h)) (fun _ _ h => .inr (.inr h)) ok)
      (fun ok => by
        obtain ⟨_, _, eq⟩ := processBlockHeader_eq ok
        rw [eq]
        exact .of_data rfl)
      (fun _ ok => .of_data (congrArg (·.data) (processBlockExecution_validators ok)))
      (fun ok => by
        obtain ⟨_, eq⟩ := processRandao_eq ok
        rw [eq]
        exact .of_data rfl)
      (fun before _ => absurd before (Nat.not_lt.mpr hegota)) started
  exact inputR.trans stable (exitsWithReason_processOperations stable pq operatedOk)

/-- From PQ a slot step is a plain slot: no upgrade follows it. -/
private theorem slotAcross_pq {m a : ForkedBeaconState preset} (pq : .pq ≤ m.fork)
    (ok : advanceSlotAcross config checks m = .ok a) :
    ∃ s, advanceSlot config checks m.state = .ok s ∧ a = ⟨m.fork, s⟩ := by
  obtain ⟨s, sOk, upgraded⟩ := bind_ok_iff.mp ok
  exact ⟨s, sOk, processUpgrades_eq_of_pq_le upgraded pq⟩

/-- A slot from Electra starts an exit only by a slash or an ejection, read at its start. -/
private theorem exitsWithReason_advanceSlot (electra : .pectra ≤ fork)
    (computed : advanceSlot config checks state = .ok after) :
    ExitsWithReason (EjectionReason config (getCurrentEpoch state)) state after := by
  obtain ⟨run, rfl⟩ := advanceSlot_steps computed
  obtain ⟨w, cachedEq⟩ := processSlot_ok run.cachedOk
  have cachedSame : run.cached.validators = state.validators := by rw [cachedEq]
  rcases processEpochIfLastSlot_cases run.epochedOk with ⟨_, epochOk⟩ | ⟨_, same⟩
  · -- Caching the slot keeps the slot, so the epoch of the ejection is that of the start.
    have epochEq : getCurrentEpoch run.cached = getCurrentEpoch state := by
      rw [cachedEq]
      rfl
    have epoched := exitsWithReason_processEpoch electra epochOk
    rw [epochEq] at epoched
    exact ExitsWithReason.congr_left (congrArg (·.data) cachedSame)
      (epoched.trans stable_none (.of_data rfl))
  · exact .of_data (by show run.epoched.validators.data = _; rw [same, cachedSame])

variable {x : ForkedBeaconState preset}

/-- Reasons a PQ run can start an exit: a parent-payload request or a slot ejection. -/
private def RunReason {y : ForkedBeaconState preset} (path : Run config checks x y) :
    Nat → Validator → Prop :=
  fun i v =>
    (∃ (f : Base.Fork) (hf : Fork.pq ≤ f) (b a : BeaconState preset f)
      (eng : ExecutionEngine preset f) (signed : SignedBeaconBlock preset f)
      (due : upgradeDue config ⟨f, b⟩ = false)
      (ok : applySignedBlock config checks eng b signed true = .ok a),
      path.Contains (Step.block (config := config) (checks := checks) eng signed due ok) ∧
        BlockReason (Nat.le_trans (by decide) hf) hf signed.message.body i v) ∨
    (∃ (m a : ForkedBeaconState preset) (ok : advanceSlotAcross config checks m = .ok a)
      (u : Validator), path.Contains (Step.slot (config := config) (checks := checks) ok) ∧
        m.state.validators.data[i]? = some u ∧
        isActiveValidator u (getCurrentEpoch m.state) = true ∧
        u.effectiveBalance ≤ config.EJECTION_BALANCE)

private theorem stable_run {y : ForkedBeaconState preset} (path : Run config checks x y) :
    ReadsKeyAndAddress (RunReason path) := by
  intro i a b key addr h
  rcases h with ⟨f, hf, b', a', eng, signed, due, ok, c, r⟩ | h
  · exact .inl ⟨f, hf, b', a', eng, signed, due, ok, c,
      stable_block _ hf signed.message.body i a b key addr r⟩
  · exact .inr h

private theorem RunReason.snoc {m y : ForkedBeaconState preset} {pre : Run config checks x m}
    (step : Step config checks m y) {i : Nat} {v : Validator} (h : RunReason pre i v) :
    RunReason (.snoc pre step) i v := by
  rcases h with ⟨f, hf, b, a, eng, signed, due, ok, c, r⟩ | ⟨m', a', ok, u, c, found, low⟩
  · exact .inl ⟨f, hf, b, a, eng, signed, due, ok, .earlier c step, r⟩
  · exact .inr ⟨m', a', ok, u, .earlier c step, found, low⟩

private theorem exitsWithReason_run (pq : .pq ≤ x.fork) :
    ∀ {y : ForkedBeaconState preset} (path : Run config checks x y),
      ExitsWithReason (RunReason path) x.state y.state
  | _, .nil => .refl _
  | _, .snoc pre step => by
    have ih := (exitsWithReason_run pq pre).mono fun _ _ _ h => RunReason.snoc step h
    have pqM := Nat.le_trans pq (fork_le_of_chainSteps pre.chainSteps)
    refine ih.trans (stable_run _) ?_
    cases step with
    | slot ok =>
      obtain ⟨s, sOk, rfl⟩ := slotAcross_pq pqM ok
      refine (exitsWithReason_advanceSlot (Nat.le_trans (by decide) pqM) sOk).mono
        fun i v found low => ?_
      exact .inr ⟨_, _, ok, v, .last pre _, found, low⟩
    | @block f b a eng signed due ok =>
      obtain ⟨br, rfl⟩ := applySignedBlock_steps ok
      refine (exitsWithReason_processBlock pqM br.processedOk).mono fun i v _ r => ?_
      exact .inl ⟨f, pqM, b, br.processed, eng, signed, due, ok, .last pre _, r⟩

/-- Along a run from PQ, a validator of the first state that starts to exit ends slashed.

Otherwise it was active at or below the ejection balance as a slot of the run began.

Or the parent payload of a block of the run carries a request for its exit.

It is a full withdrawal, a consolidation into another key or a voluntary exit request. -/
theorem Run.pq_exit_provenance {x y : ForkedBeaconState preset}
    -- The run starts at or after the PQ fork.
    (pq : Fork.pq ≤ x.fork)
    -- A chain run from `x` to `y`.
    (run : Run config checks x y)
    -- The validator index and its records at the start and end of the run.
    (index : Nat) (before after : Validator)
    -- The validator is present at the start of the run.
    (beforeFound : x.state.validators.data[index]? = some before)
    -- The validator has not yet started to exit at the start of the run.
    (far : before.exitEpoch = FAR_FUTURE_EPOCH)
    -- The validator is present at the end of the run.
    (afterFound : y.state.validators.data[index]? = some after)
    -- The validator has an assigned exit epoch at the end of the run.
    (exited : after.exitEpoch ≠ FAR_FUTURE_EPOCH) :
    -- Either the validator is slashed at the end of the run,
    after.slashed = true ∨
    -- Or a block of the run carries a request of the execution layer for its exit,
    (∃ (f : Fork) (hf : Fork.pq ≤ f) (b a : BeaconState preset f)
      (eng : ExecutionEngine preset f) (signed : SignedBeaconBlock preset f)
      (due : upgradeDue config ⟨f, b⟩ = false)
      (ok : applySignedBlock config checks eng b signed true = .ok a),
      run.Contains (Step.block (config := config) (checks := checks) eng signed due ok) ∧
      ((∃ r ∈ (signed.message.body.parentExecutionRequests
            (Nat.le_trans (by decide) hf)).withdrawals.data.toList,
          -- A full withdrawal from the withdrawal address of the validator,
          r.amount = FULL_EXIT_REQUEST_AMOUNT ∧ r.validatorPubkey = before.pubkey ∧
            r.sourceAddress = credentialAddress before.withdrawalCredentials) ∨
        (∃ r ∈ (signed.message.body.parentExecutionRequests
            (Nat.le_trans (by decide) hf)).consolidations.data.toList,
          -- Or a consolidation into another key, from that address,
          r.sourcePubkey ≠ r.targetPubkey ∧ r.sourcePubkey = before.pubkey ∧
            r.sourceAddress = credentialAddress before.withdrawalCredentials) ∨
        (∃ r ∈ ((signed.message.body.parentExecutionRequests
            (Nat.le_trans (by decide) hf)).voluntaryExits hf).data.toList,
          -- Or a voluntary exit request that names its leanXMSS key.
          requestPubkey r.pubkey = before.pubkey))) ∨
    -- Or at the start of a slot of the run, it is active with an effective balance at most the
    -- ejection balance.
    (∃ (m a : ForkedBeaconState preset) (ok : advanceSlotAcross config checks m = .ok a)
      (u : Validator), run.Contains (Step.slot (config := config) (checks := checks) ok) ∧
        m.state.validators.data[index]? = some u ∧
        isActiveValidator u (getCurrentEpoch m.state) = true ∧
        u.effectiveBalance ≤ config.EJECTION_BALANCE) := by
  obtain ⟨after', afterFound', -, -, -, reason⟩ :=
    (exitsWithReason_run pq run).validators index before beforeFound
  obtain rfl : after' = after := Option.some.inj (afterFound'.symm.trans afterFound)
  rcases reason far exited with slashed | other
  · exact .inl slashed
  · exact .inr other

end EthLib.Consensus
