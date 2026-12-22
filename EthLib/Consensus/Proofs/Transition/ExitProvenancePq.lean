module

public import EthLib.Consensus.Proofs.Transition.Trace
import EthLib.Consensus.Proofs.Transition.Committees
import EthLib.Consensus.Proofs.Transition.PayloadInputs
import EthLib.Consensus.Proofs.Transition.RegistryLifecycle

/-!
# Proofs: exit provenance along beacon-chain runs from PQ

From PQ (EIP-8530), a validator starts to exit only by a slash, ejection, or EL request.

Every voluntary path from PQ comes from a parent-payload execution request.
-/

@[expose] public section

namespace EthLib.Consensus

open EthLib EthLib.Base EthLib.Consensus EthLib.Base.Uint64


variable {preset : Preset} {fork : Base.Fork} {config : Config} {checks : SignatureChecks}
  {engine : ExecutionEngine preset fork}
  {state after : BeaconState preset fork}

/-- A reason for an exit is read only through the key and the withdrawal address. -/
private def Stable (P : Nat → Validator → Prop) : Prop :=
  ∀ i a b, a.pubkey = b.pubkey →
    credentialAddress a.withdrawalCredentials = credentialAddress b.withdrawalCredentials →
    P i a → P i b

/-- Each validator keeps its position, key, withdrawal address, and slash status.

It starts to exit only if it is slashed or has a recorded reason. -/
private structure ExitR (P : Nat → Validator → Prop) {fork' : Base.Fork}
    (state : BeaconState preset fork) (after : BeaconState preset fork') : Prop where
  validators : ∀ (i : Nat) (v : Validator), state.validators.data[i]? = some v →
    ∃ w, after.validators.data[i]? = some w ∧ w.pubkey = v.pubkey ∧
      credentialAddress w.withdrawalCredentials = credentialAddress v.withdrawalCredentials ∧
      (v.slashed = true → w.slashed = true) ∧
      (v.exitEpoch = FAR_FUTURE_EPOCH → w.exitEpoch ≠ FAR_FUTURE_EPOCH → w.slashed = true ∨ P i v)

namespace ExitR

variable {P : Nat → Validator → Prop}

private theorem refl (state : BeaconState preset fork) : ExitR P state state :=
  ⟨fun _ v found => ⟨v, found, rfl, rfl, id, fun far exited => absurd far exited⟩⟩

private theorem trans (stable : Stable P) {fork' fork'' : Base.Fork}
    {first : BeaconState preset fork}
    {second : BeaconState preset fork'} {third : BeaconState preset fork''}
    (one : ExitR P first second) (two : ExitR P second third) : ExitR P first third where
  validators i v found := by
    obtain ⟨m, mFound, mKey, mAddr, mSlash, mExit⟩ := one.validators i v found
    obtain ⟨w, wFound, wKey, wAddr, wSlash, wExit⟩ := two.validators i m mFound
    refine ⟨w, wFound, wKey.trans mKey, wAddr.trans mAddr, wSlash ∘ mSlash, fun far exited => ?_⟩
    by_cases mFar : m.exitEpoch = FAR_FUTURE_EPOCH
    · rcases wExit mFar exited with s | r
      · exact .inl s
      · exact .inr (stable i m v mKey mAddr r)
    · rcases mExit far mFar with s | r
      · exact .inl (wSlash s)
      · exact .inr r

private theorem of_data {fork' : Base.Fork} {after : BeaconState preset fork'}
    (same : after.validators.data = state.validators.data) : ExitR P state after :=
  ⟨fun _ v found =>
    ⟨v, by rw [same]; exact found, rfl, rfl, id, fun far exited => absurd far exited⟩⟩

private theorem mono {Q : Nat → Validator → Prop} (imp : ∀ i v, P i v → Q i v)
    {fork' : Base.Fork} {after : BeaconState preset fork'} (h : ExitR P state after) :
    ExitR Q state after :=
  ⟨fun i v found => by
    obtain ⟨w, a, b, c, d, e⟩ := h.validators i v found
    exact ⟨w, a, b, c, d, fun far exited => (e far exited).imp_right (imp i v)⟩⟩

private theorem append {validator : Validator}
    (added : after.validators.data = state.validators.data.push validator) :
    ExitR P state after where
  validators index old found := by
    have inside := (Array.getElem?_eq_some_iff.mp found).1
    refine ⟨old, ?_, rfl, rfl, id, fun far exited => absurd far exited⟩
    simpa [added, Array.getElem?_push, Nat.ne_of_lt inside] using found

private theorem foldlM {α ε : Type} {step : BeaconState preset fork → α → Except ε _}
    (stable : Stable P) {items : List α}
    (kept : ∀ s x s', x ∈ items → step s x = .ok s' → ExitR P s s')
    (computed : items.foldlM step state = .ok after) : ExitR P state after := by
  induction items generalizing state with
  | nil =>
    simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at computed
    subst computed
    exact .refl _
  | cons x rest ih =>
    simp only [List.foldlM_cons, bind_ok_iff] at computed
    obtain ⟨mid, first, more⟩ := computed
    exact (kept _ _ _ (List.mem_cons_self) first).trans stable
      (ih (fun s y s' mem ok => kept s y s' (List.mem_cons_of_mem _ mem) ok) more)

/-- Writing a validator preserves exit provenance when it keeps key, address, and slash. -/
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
    ExitR P state (state.putValidator index inside validator) where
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
    ExitR P state after := by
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
    (computed : increaseBalance state index delta = .ok after) : ExitR P state after :=
  of_data (by rw [increaseBalance_validators computed])

private theorem decreaseBalance {index : ValidatorIndex} {delta : Gwei}
    (computed : decreaseBalance state index delta = .ok after) : ExitR P state after :=
  of_data (by rw [decreaseBalance_validators computed])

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
    ExitR P state after := by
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
    (same : s'.validators.data = s.validators.data) (h : ExitR P s' t) : ExitR P s t :=
  ⟨fun i v found => h.validators i v (by rw [same]; exact found)⟩

/-- A relation that never names a reason composes with any. -/
private theorem trans_none {fork' fork'' : Base.Fork} {first : BeaconState preset fork}
    {second : BeaconState preset fork'} {third : BeaconState preset fork''}
    (one : ExitR P first second) (two : ExitR (fun _ _ => False) second third) :
    ExitR P first third where
  validators i v found := by
    obtain ⟨m, mFound, mKey, mAddr, mSlash, mExit⟩ := one.validators i v found
    obtain ⟨w, wFound, wKey, wAddr, wSlash, wExit⟩ := two.validators i m mFound
    refine ⟨w, wFound, wKey.trans mKey, wAddr.trans mAddr, wSlash ∘ mSlash, fun far exited => ?_⟩
    by_cases mFar : m.exitEpoch = FAR_FUTURE_EPOCH
    · rcases wExit mFar exited with s | r
      · exact .inl s
      · exact r.elim
    · rcases mExit far mFar with s | r
      · exact .inl (wSlash s)
      · exact .inr r

private theorem mono' {Q : Nat → Validator → Prop}
    {fork' : Base.Fork} {after : BeaconState preset fork'}
    (imp : ∀ i v, state.validators.data[i]? = some v → P i v → Q i v) (h : ExitR P state after) :
    ExitR Q state after :=
  ⟨fun i v found => by
    obtain ⟨w, a, b, c, d, e⟩ := h.validators i v found
    exact ⟨w, a, b, c, d, fun far exited => (e far exited).imp_right (imp i v found)⟩⟩

end ExitR

/-- Each validator keeps its effective balance. -/
private structure EbKept {fork' : Base.Fork} (state : BeaconState preset fork)
    (after : BeaconState preset fork') : Prop where
  validators : ∀ (i : Nat) (v : Validator), state.validators.data[i]? = some v →
    ∃ w, after.validators.data[i]? = some w ∧ w.effectiveBalance = v.effectiveBalance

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
private theorem exitR_initiateValidatorExit {P : Nat → Validator → Prop} (stable : Stable P)
    {index : ValidatorIndex}
    (reason : ∀ v, state.validators.data[index.toNat]? = some v → P index.toNat v)
    (computed : initiateValidatorExit config state index = .ok after) :
    ExitR P state after := by
  obtain ⟨validator, found, ⟨_, rfl⟩ | ⟨far, queued, _, _, queue, _, set⟩⟩ :=
    initiateValidatorExit_ok computed
  · exact .refl _
  · have same := (exitQueue_validators_removed queue).1
    have read := getValidator_eq_ok_iff.mp found
    exact (ExitR.of_data (by rw [same])).trans stable <|
      .setValidator ((getValidator_of_validators_eq same index).trans found) set rfl rfl id
        fun _ _ => .inr (reason validator read)


/-- Removing the reason of the slashed position, whose validator ends slashed. -/
private theorem ExitR.drop_slashed {P : Nat → Validator → Prop} {index : Nat}
    {fork' : Base.Fork} {after : BeaconState preset fork'}
    (h : ExitR (fun i v => P i v ∨ i = index) state after)
    (slashedAt : ∀ w, after.validators.data[index]? = some w → w.slashed = true) :
    ExitR P state after :=
  ⟨fun i v found => by
    obtain ⟨w, a, b, c, d, e⟩ := h.validators i v found
    refine ⟨w, a, b, c, d, fun far exited => ?_⟩
    rcases e far exited with s | r | r
    · exact .inl s
    · exact .inr r
    · subst r; exact .inl (slashedAt w a)⟩

private theorem stable_or {P : Nat → Validator → Prop} (stable : Stable P) (index : Nat) :
    Stable (fun i v => P i v ∨ i = index) :=
  fun i a b k c h => h.imp (stable i a b k c) id

/-- A slashing keeps the relation: its validator ends slashed. -/
private theorem exitR_slashValidator {P : Nat → Validator → Prop} (stable : Stable P)
    {slashedIndex : ValidatorIndex} {whistleblowerIndex : Option ValidatorIndex}
    (computed : slashValidator config state slashedIndex whistleblowerIndex = .ok after) :
    ExitR P state after := by
  obtain ⟨run, done⟩ := slashValidator_ok computed
  have cancelled : after.validators = run.whistleblowerPaid.validators := by
    rw [done, run.validators_result]
  have st := stable_or stable slashedIndex.toNat
  have first : ExitR (fun i v => P i v ∨ i = slashedIndex.toNat) state run.exited :=
    exitR_initiateValidatorExit st (fun _ _ => .inr rfl) run.exitedOk
  have second : ExitR (fun i v => P i v ∨ i = slashedIndex.toNat) run.exited run.marked :=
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
  refine ExitR.drop_slashed
    (first.trans st (second.trans st (.of_data (by rw [cancelled, rest])))) ?_
  intro w found
  rw [cancelled, rest] at found
  exact markedAt w found


/-- A withdrawal request of the list names the validator and comes from its withdrawal address. -/
private def WdReason (L : List WithdrawalRequest) : Nat → Validator → Prop := fun _ v =>
  ∃ r ∈ L, r.validatorPubkey = v.pubkey ∧
    r.sourceAddress = credentialAddress v.withdrawalCredentials

/-- A consolidation request of the list names the validator as source, from its address. -/
private def CsReason (L : List ConsolidationRequest) : Nat → Validator → Prop := fun _ v =>
  ∃ r ∈ L, r.sourcePubkey = v.pubkey ∧ r.sourceAddress = credentialAddress v.withdrawalCredentials

/-- A voluntary exit request of the list names the leanXMSS key of the validator. -/
private def ExReason (L : List VoluntaryExitRequest) : Nat → Validator → Prop := fun _ v =>
  ∃ r ∈ L, requestPubkey r.pubkey = v.pubkey

private theorem exitR_requestPartialWithdrawal {P : Nat → Validator → Prop} (_stable : Stable P)
    {electra : .pectra ≤ fork}
    {index : ValidatorIndex} {validator : Validator} {amount owed : Gwei}
    (computed : requestPartialWithdrawal config state electra index validator amount owed =
      .ok after) :
    ExitR P state after := by
  simp only [requestPartialWithdrawal, bind_ok_iff, liftAccessor_ok, pure, Except.pure] at computed
  obtain ⟨_, _, _, _, computed⟩ := computed
  split at computed
  · simp only [bind_ok_iff, liftAccessor_ok, Except.ok.injEq] at computed
    obtain ⟨⟨_, _⟩, churned, _, _, _, _, rfl⟩ := computed
    obtain ⟨_, ⟨⟩⟩ := computeExitEpochAndUpdateChurn_steps churned
    exact .of_data rfl
  · cases computed
    exact .refl _

private theorem exitR_withdrawalRequest {P : Nat → Validator → Prop} (stable : Stable P)
    {L : List WithdrawalRequest} (reason : ∀ i v, WdReason L i v → P i v)
    {electra : .pectra ≤ fork} {request : WithdrawalRequest} (mem : request ∈ L)
    (computed : processWithdrawalRequest config state electra request = .ok after) :
    ExitR P state after := by
  rcases withdrawalRequest_cases computed with
    rfl | ⟨idx, va, acc, exited⟩ | ⟨_, _, _, _, withdrawn⟩
  · exact .refl _
  · refine exitR_initiateValidatorExit stable (fun v found => ?_) exited
    have same : va = v := Option.some.inj (acc.found.symm.trans found)
    subst same
    exact reason _ _ ⟨request, mem, (pubkey_of_first acc.first acc.found).symm, acc.address.symm⟩
  · exact exitR_requestPartialWithdrawal stable withdrawn

private theorem exitR_voluntaryExitRequest {P : Nat → Validator → Prop} (stable : Stable P)
    {L : List VoluntaryExitRequest} (reason : ∀ i v, ExReason L i v → P i v)
    {pq : .pq ≤ fork} {request : VoluntaryExitRequest} (mem : request ∈ L)
    (computed : processVoluntaryExitRequest config state pq request = .ok after) :
    ExitR P state after := by
  rcases voluntaryExitRequest_cases computed with rfl | ⟨idx, va, acc, exited⟩
  · exact .refl _
  · refine exitR_initiateValidatorExit stable (fun v found => ?_) exited
    have same : va = v := Option.some.inj (acc.found.symm.trans found)
    subst same
    exact reason _ _ ⟨request, mem, (pubkey_of_first acc.first acc.found).symm⟩

private theorem credentialAddress_set (c : Bytes32) (b : UInt8) {h : 0 < 32} :
    credentialAddress (c.set 0 b h) = credentialAddress c := by
  unfold credentialAddress
  ext i hi
  simp only [Vector.getElem_ofFn]
  rw [Vector.getElem_set_ne]
  omega

private theorem consolidationChurn_validators {electra : .pectra ≤ fork} {balance : Gwei}
    {t : BeaconState preset fork} {epoch : Epoch}
    (computed : computeConsolidationEpochAndUpdateChurn config state electra balance =
      .ok (t, epoch)) :
    t.validators = state.validators := by
  obtain ⟨_, ⟨⟩⟩ := computeConsolidationEpochAndUpdateChurn_steps computed
  rfl

private theorem exitR_consolidationRequest {P : Nat → Validator → Prop} (stable : Stable P)
    {L : List ConsolidationRequest} (reason : ∀ i v, CsReason L i v → P i v)
    {electra : .pectra ≤ fork} {request : ConsolidationRequest} (mem : request ∈ L)
    (computed : processConsolidationRequest config state electra request = .ok after) :
    ExitR P state after := by
  rcases consolidationRequest_cases computed with rfl | ⟨_, _, _, switched⟩ |
    ⟨sIdx, source, _, _, acc, queued⟩
  · exact .refl _
  · obtain ⟨run, rfl⟩ := switchToCompoundingValidator_steps switched
    refine (ExitR.setValidator run.validatorOk run.switchedOk rfl
      (credentialAddress_set (h := by decide) _ _) id
      (fun far exited => absurd far exited)).trans stable ?_
    obtain ⟨_, eq⟩ := queueExcessActiveBalance_writes run.queuedOk
    exact .of_data (by show run.queued.validators.data = _; rw [eq])
  · obtain ⟨run, rfl⟩ := queueConsolidation_steps queued
    refine (ExitR.of_data (by rw [consolidationChurn_validators run.churned])).trans stable
      ((ExitR.setValidator (old := source)
      (by exact getValidator_eq_ok_iff.mpr acc.sourceAt) run.writtenOk rfl rfl id
      (fun _ _ => .inr ?_)).trans stable (.of_data rfl))
    exact reason _ _ ⟨request, mem, (pubkey_of_first acc.sourceFirst acc.sourceAt).symm,
      acc.address.symm⟩


/-- From PQ, processing the parent payload starts an exit only via a payload request. -/
private theorem exitR_processParentExecutionPayload {P : Nat → Validator → Prop}
    -- The exit reason is stable across key and withdrawal address.
    (stable : Stable P)
    -- The fork is at least PQ.
    {gloas : .glamsterdam ≤ fork} (pq : .pq ≤ fork) {body : BeaconBlockBody preset fork}
    -- Withdrawal requests entail `P`.
    (wd : ∀ i v, WdReason (body.parentExecutionRequests gloas).withdrawals.data.toList i v → P i v)
    -- Consolidation requests entail `P`.
    (cs : ∀ i v, CsReason (body.parentExecutionRequests gloas).consolidations.data.toList i v →
      P i v)
    -- Voluntary exit requests entail `P`.
    (ex : ∀ i v, ExReason ((body.parentExecutionRequests gloas).voluntaryExits pq).data.toList i v →
      P i v)
    -- Processing the parent execution payload succeeds.
    (computed : processParentExecutionPayload config checks state gloas body = .ok after) :
    -- The resulting state satisfies the exit provenance relation.
    ExitR P state after := by
  rcases processParentExecutionPayload_ok computed with ⟨-, -, rfl⟩ |
    ⟨-, settled, _, _, _, _, exited, validatorRegistrations, builderRegistrations,
      requested, bits, settledOk, depositsOk, withdrawalsOk,
      consolidationsOk, buildersOk, exitsOk, -, requestedOk, -, rfl⟩
  · exact .refl _
  · have settledR : ExitR P state settled := .of_data (by rw [settleParentPayment_eq settledOk])
    have depositsR := ExitR.foldlM (P := P) stable (fun _ _ _ _ ok => by
      obtain ⟨_, rfl⟩ := processDepositRequest_ok ok
      exact .of_data rfl) depositsOk
    have withdrawalsR := ExitR.foldlM (P := P) stable (fun _ _ _ mem ok =>
      exitR_withdrawalRequest stable wd mem ok) withdrawalsOk
    have consolidationsR := ExitR.foldlM (P := P) stable (fun _ _ _ mem ok =>
      exitR_consolidationRequest stable cs mem ok) consolidationsOk
    have buildersR := ExitR.foldlM (P := P) stable (fun _ _ _ _ ok => by
      obtain ⟨_, _, rfl⟩ := processBuilderDepositRequest_builders ok
      exact .of_data rfl) buildersOk
    have exitsR := ExitR.foldlM (P := P) stable (fun _ _ _ _ ok => by
      obtain ⟨_, _, rfl⟩ := processBuilderExitRequest_builders ok
      exact .of_data rfl) exitsOk
    have requestedR : ExitR P { exited with
        validatorPqRegistrations := validatorRegistrations
        builderPqRegistrations := builderRegistrations } requested := by
      have ok := requestedOk
      unfold processParentVoluntaryExits at ok
      rw [dite_eq_left pq, ← Array.foldlM_toList] at ok
      exact ExitR.foldlM stable (fun _ _ _ mem ok => exitR_voluntaryExitRequest stable ex mem ok) ok
    have regR : ExitR P exited { exited with
        validatorPqRegistrations := validatorRegistrations
        builderPqRegistrations := builderRegistrations } := .of_data rfl
    have lastR : ExitR P requested { requested with
        executionPayloadAvailability := fun _ => ⟨bits⟩
        latestBlockHash := fun _ => (state.latestExecutionPayloadBid gloas).blockHash } :=
      .of_data rfl
    exact settledR.trans stable <| depositsR.trans stable <|
      withdrawalsR.trans stable <| consolidationsR.trans stable <| buildersR.trans stable <|
      exitsR.trans stable <| regR.trans stable <|
      requestedR.trans stable lastR


private theorem exitR_processAttesterSlashing {P : Nat → Validator → Prop} (stable : Stable P)
    {slashing : AttesterSlashing preset fork}
    (computed : processAttesterSlashing config checks state slashing = .ok after) :
    ExitR P state after :=
  foldlM_slashIfSlashable_rel (ExitR P) .refl (fun one two => one.trans stable two)
    (fun _ _ ok => exitR_slashValidator stable ok)
    (foldlM_slashIfSlashable_of_processAttesterSlashing computed)

/-- From PQ the operations of a block start an exit only by a slashing. -/
private theorem exitR_processOperations {P : Nat → Validator → Prop} (stable : Stable P)
    (pq : .pq ≤ fork) {body : BeaconBlockBody preset fork} {parentSlot : Consensus.Slot}
    (computed : processOperations config checks state body parentSlot = .ok after) :
    ExitR P state after := by
  have gloas : .glamsterdam ≤ fork := Nat.le_trans (by decide) pq
  have notPq : ¬ fork < .pq := Nat.not_lt.mpr pq
  have ex : body.exits = #[] := by simp [BeaconBlockBody.exits, notPq]
  have cc : body.credentialChanges = #[] := by
    simp [BeaconBlockBody.credentialChanges, notPq]
  have pv : body.payloadVotes = #[] := by simp [BeaconBlockBody.payloadVotes, notPq]
  unfold processOperations at computed
  rw [dite_eq_left gloas] at computed
  obtain ⟨run, rfl⟩ := processOperationsGloas_steps computed
  have e1 := run.exitedOk
  have e2 := run.changedOk
  have e3 := run.payloadAttestedOk
  rw [ex] at e1
  rw [cc] at e2
  rw [pv] at e3
  simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at e1 e2 e3
  have resultEq : run.result = run.attested := by
    show run.payloadAttested = _
    rw [← e3, ← e2, ← e1]
  rw [resultEq]
  have proposersOk := run.proposerSlashedOk
  have slashingsOk := run.attesterSlashedOk
  have attestedOk := run.attestedOk
  exact (ExitR.foldlM stable (fun _ _ _ _ ok =>
      exitR_slashValidator stable (slashValidator_of_processProposerSlashing ok)) proposersOk).trans
    stable <| (ExitR.foldlM stable (fun _ _ _ _ ok => exitR_processAttesterSlashing stable ok)
      slashingsOk).trans stable <|
    ExitR.foldlM stable (fun _ _ _ _ ok => .of_data (congrArg (·.data)
      (processAttestation_registry ok).1)) attestedOk


private theorem stable_none : Stable (fun _ _ => False) := fun _ _ _ _ _ h => h.elim

private theorem exitR_applyPendingDeposit {P : Nat → Validator → Prop} {deposit : PendingDeposit}
    (computed : applyPendingDeposit config checks state deposit = .ok after) :
    ExitR P state after := by
  rcases applyPendingDeposit_cases computed with rfl | ⟨_, raised⟩ | ⟨_, added⟩
  · exact .refl _
  · exact .increaseBalance raised
  · exact .append (addValidatorToRegistry_validators_eq_push added)

/-- An epoch stage other than the registry updates starts no exit. -/
private theorem exitR_otherStage {k : EpochStage}
    (edge : EpochStage.Edge config checks k state after)
    (other : k ≠ .registry) : ExitR (fun _ _ => False) state after := by
  cases k
  case registry => exact absurd rfl other
  case pendingDeposits =>
    simp only [EpochStage.Edge] at edge
    split at edge
    · exact processPendingDeposits_of (ExitR (fun _ _ => False)) .refl
        (fun a b => a.trans stable_none b) (fun ok => exitR_applyPendingDeposit ok)
        (fun _ _ _ => .of_data rfl) edge
    · exact edge ▸ .refl _
  case effectiveBalances =>
    refine processEffectiveBalanceUpdates_induction (ExitR (fun _ _ => False) state)
      (fun _ _ _ before ok => before.trans stable_none ?_) (.refl state) edge
    simp only [updateEffectiveBalance, bind_ok_iff, liftAccessor_ok] at ok
    obtain ⟨validator, found, _, _, _, _, set⟩ := ok
    exact .setValidatorAt found set rfl rfl id (fun far exited => absurd far exited)
  all_goals exact .of_data (congrArg (·.data) (edge.validators_eq ⟨nofun, nofun, nofun⟩))


/-- The ejection reason: an effective balance at or below the ejection balance. -/
private def EjReason (config : Config) : Nat → Validator → Prop := fun _ v =>
  v.effectiveBalance ≤ config.EJECTION_BALANCE

private theorem RR_trans {s m t : BeaconState preset fork}
    (one : ExitR (EjReason config) s m ∧ EbKept s m)
    (two : ExitR (EjReason config) m t ∧ EbKept m t) :
    ExitR (EjReason config) s t ∧ EbKept s t := by
  refine ⟨⟨fun i v found => ?_⟩, ⟨fun i v found => ?_⟩⟩
  · obtain ⟨m', mFound, mKey, mAddr, mSlash, mExit⟩ := one.1.validators i v found
    obtain ⟨w, wFound, wKey, wAddr, wSlash, wExit⟩ := two.1.validators i m' mFound
    obtain ⟨m'', mFound', mEb⟩ := one.2.validators i v found
    obtain rfl : m'' = m' := Option.some.inj (mFound'.symm.trans mFound)
    refine ⟨w, wFound, wKey.trans mKey, wAddr.trans mAddr, wSlash ∘ mSlash, fun far exited => ?_⟩
    by_cases mFar : m''.exitEpoch = FAR_FUTURE_EPOCH
    · rcases wExit mFar exited with s | r
      · exact .inl s
      · exact .inr (show v.effectiveBalance ≤ _ from mEb ▸ r)
    · rcases mExit far mFar with s | r
      · exact .inl (wSlash s)
      · exact .inr r
  · obtain ⟨m', mFound, mEb⟩ := one.2.validators i v found
    obtain ⟨w, wFound, wEb⟩ := two.2.validators i m' mFound
    exact ⟨w, wFound, wEb.trans mEb⟩

private theorem ebKept_setValidatorAt {position : Nat} {old validator : Validator}
    (found : getValidatorAt state position = .ok old)
    (set : state.setValidatorAt position validator = .ok after)
    (eb : validator.effectiveBalance = old.effectiveBalance) : EbKept state after := by
  obtain ⟨inside, rfl⟩ := setValidatorAt_ok set
  have oldEq : state.validators.data[position] = old := by
    simpa [getValidatorAt, inside] using found
  refine ⟨fun i v f => ?_⟩
  simp only [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set,
    Array.getElem?_set]
  split
  · rename_i same
    subst same
    rw [Array.getElem?_eq_getElem inside, oldEq] at f
    exact ⟨validator, by simp, (Option.some.inj f) ▸ eb⟩
  · exact ⟨v, f, rfl⟩

private theorem ebKept_put {index : Nat} {validator : Validator}
    (inside : index < state.validators.data.size)
    (eb : validator.effectiveBalance = state.validators.data[index].effectiveBalance) :
    EbKept state (state.putValidator index inside validator) where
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
      exact ⟨validator, by simp, eb⟩
    · exact ⟨old, found, rfl⟩

/-- An ejection keeps the relation: its validator is at or below the ejection balance. -/
private theorem RR_initiate {index : ValidatorIndex}
    (reason : ∀ v, state.validators.data[index.toNat]? = some v →
      v.effectiveBalance ≤ config.EJECTION_BALANCE)
    (computed : initiateValidatorExit config state index = .ok after) :
    ExitR (EjReason config) state after ∧ EbKept state after := by
  obtain ⟨validator, found, ⟨_, rfl⟩ | ⟨far, queued, _, _, queue, _, set⟩⟩ :=
    initiateValidatorExit_ok computed
  · exact ⟨.refl _, ⟨fun _ v f => ⟨v, f, rfl⟩⟩⟩
  · have same := (exitQueue_validators_removed queue).1
    have read := getValidator_eq_ok_iff.mp found
    have found' := (getValidator_of_validators_eq same index).trans found
    obtain ⟨inside, rfl⟩ := setValidator_ok set
    have qread : queued.validators.data[index.toNat]? = some validator := by
      rw [same]; exact read
    rw [Array.getElem?_eq_getElem inside] at qread
    have equal := Option.some.inj qread
    refine ⟨ExitR.congr_left (congrArg (·.data) same) ?_, ?_⟩
    · refine ExitR.putValidator inside ?_ ?_ ?_ ?_ <;> rw [equal]
      · exact id
      · exact fun _ _ => .inr (reason validator read)
    · refine ⟨fun i v f => (ebKept_put inside ?_).validators i v (by rw [same]; exact f)⟩
      rw [equal]


private theorem RR_update {activationEpoch : Epoch} {index : Nat}
    (computed : updateRegistryEntryElectra config activationEpoch state index = .ok after) :
    ExitR (EjReason config) state after ∧ EbKept state after := by
  simp only [updateRegistryEntryElectra, bind_ok_iff, liftAccessor_ok] at computed
  obtain ⟨validator, found, ok⟩ := computed
  have read : state.validators.data[index]? = some validator := getValidatorAt_eq_ok_iff.mp found
  split at ok
  · simp only [bind_ok_iff, liftAccessor_ok] at ok
    obtain ⟨_, _, set⟩ := ok
    exact ⟨.setValidatorAt found set rfl rfl id (fun far ex => absurd far ex),
      ebKept_setValidatorAt found set rfl⟩
  split at ok
  · rename_i cond
    simp only [bind_ok_iff, liftAccessor_ok] at ok
    obtain ⟨vi, viOk, exited⟩ := ok
    have value := (ofNatChecked_ok_iff.mp (mapError_ok_iff.mp viOk)).2
    refine RR_initiate (fun v f => ?_) exited
    rw [value] at f
    obtain rfl : validator = v := Option.some.inj (read.symm.trans f)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at cond
    exact cond.2
  split at ok
  · rw [liftAccessor_ok] at ok
    exact ⟨.setValidatorAt found ok rfl rfl id (fun far ex => absurd far ex),
      ebKept_setValidatorAt found ok rfl⟩
  · simp only [pure, Except.pure, Except.ok.injEq] at ok
    subst ok
    exact ⟨.refl _, ⟨fun _ v f => ⟨v, f, rfl⟩⟩⟩

private theorem RR_processRegistryUpdates (electra : .pectra ≤ fork)
    (computed : processRegistryUpdates config state = .ok after) :
    ExitR (EjReason config) state after ∧ EbKept state after :=
  processRegistryUpdates_invariant_of_electra electra
    (fun cur => ExitR (EjReason config) state cur ∧ EbKept state cur)
    (fun _ _ _ _ _ before ok => RR_trans before (RR_update ok))
    ⟨.refl _, ⟨fun _ v f => ⟨v, f, rfl⟩⟩⟩ computed

/-- Two states with the same validators. -/
private def SameVals (a b : BeaconState preset fork) : Prop := b.validators = a.validators

/-- From Electra, an epoch transition starts an exit only by a slash or an ejection. -/
private theorem exitR_processEpoch (electra : .pectra ≤ fork)
    (computed : processEpoch config checks state = .ok after) :
    ExitR (EjReason config) state after := by
  obtain ⟨before, next, head, regOk, tail⟩ := processEpoch_cut .registry computed
  have same : before.validators = state.validators :=
    head.transport SameVals (fun _ => rfl)
      (fun {_ _ _} one two => Eq.trans two one) fun _ member _ _ ok =>
        (EpochStage.action_cases.mp ok).validators_eq
          ⟨ne_of_mem_of_not_mem member (by decide), ne_of_mem_of_not_mem member (by decide),
            ne_of_mem_of_not_mem member (by decide)⟩
  have reg := RR_processRegistryUpdates electra (EpochStage.action_cases.mp regOk)
  have rest : ExitR (fun _ _ => False) next after :=
    tail.transport (ExitR (fun _ _ => False)) .refl (fun a b => a.trans stable_none b)
      fun _ member _ _ ok => exitR_otherStage (EpochStage.action_cases.mp ok)
        (ne_of_mem_of_not_mem member (by decide))
  exact (ExitR.congr_left (congrArg (·.data) same) reg.1).trans_none rest


/-- The reasons a block from PQ gives: one of its parent-payload requests. -/
private def BlockReason {f : Base.Fork} (gloas : .glamsterdam ≤ f) (pq : .pq ≤ f)
    (body : BeaconBlockBody preset f) : Nat → Validator → Prop := fun i v =>
  WdReason (body.parentExecutionRequests gloas).withdrawals.data.toList i v ∨
    CsReason (body.parentExecutionRequests gloas).consolidations.data.toList i v ∨
    ExReason ((body.parentExecutionRequests gloas).voluntaryExits pq).data.toList i v

private theorem stable_block {f : Base.Fork} (gloas : .glamsterdam ≤ f) (pq : .pq ≤ f)
    (body : BeaconBlockBody preset f) : Stable (BlockReason gloas pq body) := by
  intro i a b key addr h
  rcases h with ⟨r, mem, k, ad⟩ | ⟨r, mem, k, ad⟩ | ⟨r, mem, k⟩
  · exact .inl ⟨r, mem, k.trans key, ad.trans addr⟩
  · exact .inr (.inl ⟨r, mem, k.trans key, ad.trans addr⟩)
  · exact .inr (.inr ⟨r, mem, k.trans key⟩)

/-- A block from PQ starts an exit only by a slash or one of its parent-payload requests. -/
private theorem exitR_processBlock (pq : .pq ≤ fork) {block : BeaconBlock preset fork}
    (computed : processBlock config checks engine state block = .ok after) :
    ExitR (BlockReason (Nat.le_trans (by decide) pq) pq block.body) state after := by
  have gloas : .glamsterdam ≤ fork := Nat.le_trans (by decide) pq
  have heze : .hegota ≤ fork := Nat.le_trans (by decide) pq
  have bellatrix : .bellatrix ≤ fork := Nat.le_trans (by decide) pq
  have stable := stable_block gloas pq block.body
  obtain ⟨_, last, started, operatedOk, -, synced⟩ := processBlock_operationsInput computed
  have notAltair : ¬ (.altair ≤ fork ∧ fork < .pq) := fun h => absurd h.2 (Nat.not_lt.mpr pq)
  simp only [notAltair, ↓reduceDIte, pure, Except.pure, Except.ok.injEq] at synced
  subst synced
  obtain ⟨run, rfl⟩ := started.exists_run
  have parentR : ExitR (BlockReason gloas pq block.body) state run.parented :=
    exitR_processParentExecutionPayload stable pq (fun _ _ h => .inl h)
      (fun _ _ h => .inr (.inl h)) (fun _ _ h => .inr (.inr h)) (run.parentedOk gloas)
  have headerR : ExitR (BlockReason gloas pq block.body) run.parented run.headed := by
    obtain ⟨_, _, eq⟩ := processBlockHeader_eq run.headedOk
    rw [eq]; exact .of_data rfl
  have execR : ExitR (BlockReason gloas pq block.body) run.headed run.executed :=
    .of_data (congrArg (·.data) (processBlockExecution_validators (run.executedOk bellatrix)))
  have randaoR : ExitR (BlockReason gloas pq block.body) run.executed run.revealed := by
    obtain ⟨_, eq⟩ := processRandao_eq run.revealedOk
    rw [eq]; exact .of_data rfl
  have votedEq : run.voted = run.revealed := run.votedSkipped heze
  have opsR : ExitR (BlockReason gloas pq block.body) run.voted last :=
    exitR_processOperations stable pq operatedOk
  rw [votedEq] at opsR
  exact parentR.trans stable <| headerR.trans stable <| execR.trans stable <|
    randaoR.trans stable opsR

/-- From PQ a slot step is a plain slot: no upgrade follows it. -/
private theorem slotAcross_pq {m a : ForkedBeaconState preset} (pq : .pq ≤ m.fork)
    (ok : advanceSlotAcross config checks m = .ok a) :
    ∃ s, advanceSlot config checks m.state = .ok s ∧ a = ⟨m.fork, s⟩ := by
  obtain ⟨s, sOk, upgraded⟩ := bind_ok_iff.mp ok
  refine ⟨s, sOk, ?_⟩
  exact processUpgrades_eq_of_pq_le upgraded pq

/-- A slot from Electra starts an exit only by a slash or an ejection, read at its start. -/
private theorem exitR_advanceSlot (electra : .pectra ≤ fork)
    (computed : advanceSlot config checks state = .ok after) :
    ExitR (EjReason config) state after := by
  obtain ⟨run, rfl⟩ := advanceSlot_steps computed
  obtain ⟨w, cachedEq⟩ := processSlot_ok run.cachedOk
  have cachedSame : run.cached.validators = state.validators := by rw [cachedEq]
  rcases processEpochIfLastSlot_cases run.epochedOk with ⟨_, epochOk⟩ | ⟨_, same⟩
  · exact ExitR.congr_left (congrArg (·.data) cachedSame)
      ((exitR_processEpoch electra epochOk).trans_none (.of_data rfl))
  · exact .of_data (by show run.epoched.validators.data = _; rw [same, cachedSame])


variable {x : ForkedBeaconState preset}

/-- Reasons a PQ run can start an exit: a parent-payload request or a slot ejection. -/
private def RunReason {y : ForkedBeaconState preset} (A : Run config checks x y) :
    Nat → Validator → Prop :=
  fun i v =>
    (∃ (f : Base.Fork) (hf : Fork.pq ≤ f) (b a : BeaconState preset f)
      (eng : ExecutionEngine preset f) (signed : SignedBeaconBlock preset f)
      (due : upgradeDue config ⟨f, b⟩ = false)
      (ok : applySignedBlock config checks eng b signed true = .ok a),
      A.Contains (Step.block (config := config) (checks := checks) eng signed due ok) ∧
        BlockReason (Nat.le_trans (by decide) hf) hf signed.message.body i v) ∨
    (∃ (m a : ForkedBeaconState preset) (ok : advanceSlotAcross config checks m = .ok a)
      (u : Validator), A.Contains (Step.slot (config := config) (checks := checks) ok) ∧
        m.state.validators.data[i]? = some u ∧ u.effectiveBalance ≤ config.EJECTION_BALANCE)

private theorem stable_run {y : ForkedBeaconState preset} (A : Run config checks x y) :
    Stable (RunReason A) := by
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

private theorem run_exitR (pq : .pq ≤ x.fork) :
    ∀ {y : ForkedBeaconState preset} (A : Run config checks x y),
      ExitR (RunReason A) x.state y.state
  | _, .nil => .refl _
  | _, .snoc pre step => by
    have ih := (run_exitR pq pre).mono fun _ _ h => RunReason.snoc step h
    have pqM := Nat.le_trans pq (fork_le_of_chainSteps pre.chainSteps)
    refine ih.trans (stable_run _) ?_
    cases step with
    | slot ok =>
      obtain ⟨s, sOk, rfl⟩ := slotAcross_pq pqM ok
      refine (exitR_advanceSlot (Nat.le_trans (by decide) pqM) sOk).mono' fun i v found low => ?_
      exact .inr ⟨_, _, ok, v, .last pre _, found, low⟩
    | @block f b a eng signed due ok =>
      obtain ⟨br, rfl⟩ := applySignedBlock_steps ok
      refine (exitR_processBlock pqM br.processedOk).mono' fun i v _ r => ?_
      exact .inl ⟨f, pqM, b, br.processed, eng, signed, due, ok, .last pre _, r⟩


/-- From PQ, a validator starts to exit along a chain run only by a slash, ejection, or EL request.

Each voluntary exit path from PQ is an execution-layer request in a block's parent payload.

That request is a withdrawal, consolidation, or voluntary exit request. -/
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
    -- Or a block step carries an EL withdrawal, consolidation, or voluntary exit request,
    (∃ (f : Fork) (hf : Fork.pq ≤ f) (b a : BeaconState preset f)
      (eng : ExecutionEngine preset f) (signed : SignedBeaconBlock preset f)
      (due : upgradeDue config ⟨f, b⟩ = false)
      (ok : applySignedBlock config checks eng b signed true = .ok a),
      run.Contains (Step.block (config := config) (checks := checks) eng signed due ok) ∧
      ((∃ r ∈ (signed.message.body.parentExecutionRequests
            (Nat.le_trans (by decide) hf)).withdrawals.data.toList,
          r.validatorPubkey = before.pubkey ∧
            r.sourceAddress = credentialAddress before.withdrawalCredentials) ∨
        (∃ r ∈ (signed.message.body.parentExecutionRequests
            (Nat.le_trans (by decide) hf)).consolidations.data.toList,
          r.sourcePubkey = before.pubkey ∧
            r.sourceAddress = credentialAddress before.withdrawalCredentials) ∨
        (∃ r ∈ ((signed.message.body.parentExecutionRequests
            (Nat.le_trans (by decide) hf)).voluntaryExits hf).data.toList,
          requestPubkey r.pubkey = before.pubkey))) ∨
    -- Or a slot step starts at a state where its effective balance is at most ejection.
    (∃ (m a : ForkedBeaconState preset) (ok : advanceSlotAcross config checks m = .ok a)
      (u : Validator), run.Contains (Step.slot (config := config) (checks := checks) ok) ∧
        m.state.validators.data[index]? = some u ∧
        u.effectiveBalance ≤ config.EJECTION_BALANCE) := by
  obtain ⟨after', afterFound', -, -, -, reason⟩ := (run_exitR pq run).validators index before
    beforeFound
  obtain rfl : after' = after := Option.some.inj (afterFound'.symm.trans afterFound)
  rcases reason far exited with slashed | other
  · exact .inl slashed
  · exact .inr other

end EthLib.Consensus
