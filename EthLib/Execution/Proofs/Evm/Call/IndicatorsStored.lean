module

public import EthLib.Execution.Proofs.Evm.Call.StorageInvariant
public import EthLib.Execution.Proofs.Evm.Call.Delegation
public import EthLib.Execution.Proofs.State.CodeAvailability

/-!
# Proofs: every message keeps each code under the hash of an indicator an indicator

From Hegotá, the code stored under the hash of an indicator of EIP-7851 must be that indicator.

Otherwise an account that holds the hash of an indicator would run other code.

A message stores code in two ways:

- SETSELFDELEGATE stores an indicator under its own hash;
- a creation deposits the output of its init code under the hash of that output.

So every call and every creation keeps the property, when no frame outputs a code that collides.

That is an assumption on Keccak-256: it fails only for an explicit collision.

[EIP-7851][eip7851] makes a disabled key final.

[eip7851]: https://github.com/ethereum/EIPs/blob/870c91f28b184b0d2202b796a16a3b32ec56d355/EIPS/eip-7851.md#specification
-/

@[expose] public section

namespace EthLib.Execution.Evm

open EthLib.Base (Address Fork)
open EthLib.Execution.State (TransactionState)
open EthLib.Execution.Transactions (IndicatorsStored)
open EthLib.Cryptography.Hash.Keccak (keccak256)
open EthLib.Execution.State (EMPTY_CODE_HASH)

variable {fork : Fork} {Meter : Type} [GasMeter Meter]

/-- No frame that a run from `start` reaches outputs a code that collides with an indicator.

It is an assumption on Keccak-256: it fails only for an explicit collision.

Each code that a creation deposits is the output of such a frame. -/
def OutputsApart (start : BurnStart fork Meter) : Prop :=
  ReachesAll (fun reached => IndicatorsApartFrom reached.output) start

/-! ## The writes of a step -/

/-- A state with the codes of another keeps its codes under the hashes of indicators. -/
private theorem indicatorsStored_of_getCode {tx tx' : TransactionState}
    (h : ∀ hash, tx'.getCode hash = tx.getCode hash) (stored : IndicatorsStored tx) :
    IndicatorsStored tx' :=
  fun delegate code hc => stored delegate code ((h _).symm.trans hc)

/-- A move of ether keeps every code. -/
private theorem getCode_moveEther {tx tx' : TransactionState} {sender recipient : Address}
    {amount : Base.U256} (h : tx.moveEther fork sender recipient amount = .ok tx') (hash) :
    tx'.getCode hash = tx.getCode hash := by
  unfold TransactionState.moveEther at h
  obtain ⟨mid, h1, h2⟩ := Base.bind_ok_iff.mp h
  rw [TransactionState.getCode_modifyState h2, TransactionState.getCode_modifyState h1]

/-- A successful move of the balance of a destroyed account keeps every code. -/
private theorem getCode_selfdestructTransfer {tx tx' : TransactionState}
    {originator beneficiary : Address}
    (h : selfdestructTransfer fork tx originator beneficiary = .ok tx') (hash) :
    tx'.getCode hash = tx.getCode hash := by
  unfold selfdestructTransfer at h
  split at h
  · obtain ⟨mid, h1, h⟩ := Base.bind_ok_iff.mp h
    split at h
    · rw [TransactionState.getCode_modifyState h, getCode_moveEther h1]
    · cases h
      exact getCode_moveEther h1 hash
  · obtain ⟨mid, h1, h⟩ := Base.bind_ok_iff.mp h
    rw [TransactionState.getCode_modifyState h, TransactionState.getCode_modifyState h1]

/-- The record of an indicator keeps each code under the hash of an indicator an indicator. -/
private theorem indicatorsStored_selfDelegate {tx : TransactionState}
    (authority delegate : Address) (h : IndicatorsStored tx) :
    IndicatorsStored (selfDelegateState tx authority delegate) := by
  intro other code hc
  rcases getCode_selfDelegateState tx authority delegate
      (keccak256 (ecdsaDisabledIndicator other)) with e | ⟨-, -, e⟩
  · rw [e] at hc
    exact h other code hc
  · rw [e] at hc
    cases hc
    exact isEcdsaDisabledDelegation_ecdsaDisabledIndicator delegate

/-- Each write of a step keeps each code under the hash of an indicator an indicator. -/
private theorem stepRules_indicatorsStored :
    StepRules fork (fun a b : Evm fork Meter => IndicatorsStored a.state →
      IndicatorsStored b.state) where
  trans hab hbc s := hbc (hab s)
  static h := indicatorsStored_of_getCode h.tracker.getCode
  sstore _ _ _ _ h _ := indicatorsStored_of_getCode (TransactionState.getCode_setStorage h)
  tstore _ _ _ := id
  vouch _ _ _ := id
  log _ hs _ _ _ := by rw [hs]; exact id
  selfdestruct _ _ h := by
    obtain ⟨⟨-, st, hst⟩, rfl⟩ := finishSelfdestruct_steps h
    exact indicatorsStored_of_getCode (getCode_selfdestructTransfer hst)
  incrementNonce _ _ _ h := indicatorsStored_of_getCode
    (fun _ => by rw [TransactionState.getCode_modifyState h])
  selfDelegate _ evm delegate _ _ _ _ := indicatorsStored_selfDelegate _ delegate
  incorporate h := by rw [state_incorporateChild]; exact h

/-- A successful APPROVE keeps each code under the hash of an indicator an indicator. -/
private theorem indicatorsStored_approveStep {evm after : Evm fork Meter}
    (h : approveStep evm = .ok after) (stored : IndicatorsStored evm.state) :
    IndicatorsStored after.state :=
  rel_approveStep (P := fun a b => IndicatorsStored a → IndicatorsStored b) (fun _ => id)
    (fun hab hbc s => hbc (hab s))
    (fun h => indicatorsStored_of_getCode (fun _ => by rw [TransactionState.getCode_modifyState h]))
    (fun h => indicatorsStored_of_getCode (fun _ => by rw [TransactionState.getCode_modifyState h]))
    h stored

/-- The state that a message enters keeps every code. -/
private theorem getCode_entered {message : Message fork} {state entry : TransactionState}
    {substate entrySubstate : Substate}
    (h : Entered fork message state substate entry entrySubstate) (hash) :
    entry.getCode hash = state.getCode hash := by
  have start : (startState fork message state).getCode hash = state.getCode hash := by
    unfold startState
    split
    · exact TransactionState.getCode_touchAccount state _ hash
    · rfl
  rcases h with ⟨-, rfl, -⟩ | ⟨-, moved, -⟩
  · exact start
  · rw [getCode_moveEther moved, start]

/-- The preparation of a creation keeps every code. -/
private theorem getCode_prepareCreation {state prepared : TransactionState} {target : Address}
    (h : prepareCreation fork state target = .ok prepared) (hash) :
    prepared.getCode hash = state.getCode hash := by
  unfold prepareCreation at h
  split at h
  · rw [TransactionState.getCode_modifyState (Base.mapError_ok_iff.mp h)]
    rfl
  · cases h
    rfl

/-! ## Frames and messages -/

/-- What a call keeps: its message, the block, a certificate, and the codes of indicators.

It keeps the codes only when no frame of its run outputs a code that collides. -/
private def CallStored (message : Message fork) (state : TransactionState)
    (substate : Substate) (meter : Meter) (ended : Evm fork Meter) : Prop :=
  ended.message = message ∧ ended.state.blockState = state.blockState ∧
    (∃ log, RunBurns fork Meter (.call message state substate meter) ended log) ∧
    (OutputsApart (.call message state substate meter) → IndicatorsStored state →
      IndicatorsStored ended.state)

/-- What a creation keeps: the block, a certificate, and the codes of indicators.

It keeps the codes only when it runs the code of no account and no frame output collides. -/
private def CreateStored (message : Message fork) (state : TransactionState)
    (substate : Substate) (meter : Meter) (ended : Evm fork Meter) : Prop :=
  ended.state.blockState = state.blockState ∧
    (∃ log, RunBurns fork Meter (.create message state substate meter) ended log) ∧
    (OutputsApart (.create message state substate meter) → message.codeAddress = none →
      IndicatorsStored state → IndicatorsStored ended.state)


variable [LawfulGasMeter Meter]

omit [LawfulGasMeter Meter] in
/-- A message that a runner ends as those relations say has a certificate. -/
private theorem runBurns_of_childStored {caller child : Evm fork Meter}
    {message : Message fork}
    (hc : ChildRelByKind CallStored CreateStored caller message child) :
    ∃ log, RunBurns fork Meter (BurnStart.child caller message) child log := by
  unfold ChildRelByKind ChildRel at hc
  unfold BurnStart.child
  split at hc <;> rename_i htarget <;> simp only [htarget]
  · exact hc.2.2.1
  · exact hc.2.1

/-- A run of a frame keeps each code under the hash of an indicator an indicator.

Its runner must keep them over each message that it runs.

No frame that the run reaches may output a code that collides with an indicator. -/
private theorem indicatorsStored_runFrame {bound : Nat}
    {runChild : MessageRunner fork Meter bound}
    (runs : RunnerEnsures (ChildRelByKind CallStored CreateStored) runChild)
    {evm after : Evm fork Meter} {within : GasMeter.gasHeld evm.gas ≤ bound}
    (stored : IndicatorsStored evm.state) (apart : OutputsApart (.frame evm))
    (h : runFrame (step fork) (step_decreases fork) bound runChild evm within = .ok after) :
    IndicatorsStored after.state := by
  let T := stepRules_indicatorsStored (fork := fork) (Meter := Meter)
  have steps := fun {e : Evm fork Meter} {result} (hstep : step fork e = .ok result) =>
    T.step_of_approve (fun _ ha => indicatorsStored_approveStep ha) hstep
  revert stored apart h
  refine runFrame_induct
    (motive := fun evm _ r => IndicatorsStored evm.state → OutputsApart (.frame evm) →
      r = .ok after → IndicatorsStored after.state)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ evm within
  · intro _ _ _ _ _ _ _ _ h
    cases h
  · intro e _ _ error _ _ stored _ h
    cases h
    exact T.static (staticStep_exceptionalHalt e error) stored
  · intro e _ running next hstep _ ih stored apart h
    exact ih (steps hstep stored) (fun r hr => apart r (.next running hstep hr)) h
  · intro _ _ _ _ _ _ _ _ _ _ _ _ h
    cases h
  · intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h
    cases h
  · intro e _ _ _ _ _ _ _ _ _ _ error _ _ stored _ h
    cases h
    exact T.static (staticStep_exceptionalHalt e error) stored
  · intro e _ running caller message resume hstep _ child _ hran after resumed _ ih stored apart h
    have scaller : IndicatorsStored caller.state := (steps hstep).1 stored
    have hc := runs caller message _ _ hran
    have childApart : OutputsApart (BurnStart.child caller message) :=
      fun r hr => apart r (.childRun running hstep hr)
    obtain ⟨middle, run⟩ := runBurns_of_childStored hc
    have same := sameContext_of_step_eq_child hstep resumed
    have hstate : after.state = child.state := by rw [same.state, state_incorporateChild]
    refine ih ?_ (fun r hr => apart r (.childTail running hstep run resumed hr)) h
    rw [hstate]
    unfold ChildRelByKind ChildRel at hc
    unfold BurnStart.child at childApart
    split at hc <;> rename_i htarget <;> simp only [htarget] at childApart
    · exact hc.2.2.2 childApart scaller
    · exact hc.2.2 childApart (step_eq_child_codeAddress hstep htarget) scaller
  · intro _ _ _ stored _ h
    cases h
    exact stored

omit [LawfulGasMeter Meter] in
/-- A deposit keeps each code under the hash of an indicator an indicator.

The init code runs the code of no account, and no frame of its run outputs a colliding code.

So the code that it deposits is an indicator, or has the hash of none. -/
private theorem indicatorsStored_depositCode {message : Message fork}
    {state prepared : TransactionState} {substate : Substate} {meter : Meter}
    {evm after : Evm fork Meter} {log : BurnLog}
    -- The init code runs from the prepared state and ends in the frame `evm`.
    (run : RunBurns fork Meter (.call message prepared substate meter) evm log)
    -- The frame keeps the block state of the state before the creation.
    (hparent : evm.state.blockState = state.blockState)
    -- No frame of the run outputs a code that collides with an indicator.
    (apart : OutputsApart (.call message prepared substate meter))
    -- The init code runs the code of no account.
    (hcode : message.codeAddress = none)
    -- Before the creation, each code under the hash of an indicator is an indicator.
    (stored : IndicatorsStored state)
    -- So it is in the state of the frame.
    (hstored : IndicatorsStored evm.state)
    -- The deposit of the code of the frame gives `after`.
    (hd : depositCode fork state evm = .ok after) :
    -- After the deposit, each code under the hash of an indicator is still an indicator.
    IndicatorsStored after.state := by
  have rolled : IndicatorsStored (evm.state.restoreTxState state) :=
    indicatorsStored_of_getCode (TransactionState.getCode_restoreTxState hparent) stored
  by_cases herr : evm.error = none
  · rcases (depositCode_cases hd).2.2 with hs | hs | hs | ⟨codeHash, -, hs⟩
    · rw [hs]
      exact rolled
    · rw [hs]
      exact hstored
    · have selected : precompileAddress fork message = none := by
        simp [precompileAddress, hcode]
      have plain : message.codeAddress.filter (isProtocolVerifier fork) = none := by
        simp [hcode]
      have hout := apart evm (run.reaches_of_call selected plain herr)
      intro delegate code hc
      by_cases hk : keccak256 (ecdsaDisabledIndicator delegate) = keccak256 evm.output
      · by_cases he : keccak256 evm.output = EMPTY_CODE_HASH
        · -- The hash of the empty code always reads the empty code.
          have e1 : after.state.getCode EMPTY_CODE_HASH = evm.state.getCode EMPTY_CODE_HASH := by
            simp [TransactionState.getCode]
          rw [hk, he, e1, ← he, ← hk] at hc
          exact hstored delegate code hc
        · rw [hk, TransactionState.getCode_setCode_self hs he] at hc
          cases hc
          have hsame : ecdsaDisabledIndicator delegate = evm.output :=
            Classical.byContradiction fun hne => hout delegate ⟨hne, hk⟩
          rw [← hsame]
          exact isEcdsaDisabledDelegation_ecdsaDisabledIndicator delegate
      · rw [TransactionState.getCode_setCode_of_ne hs hk] at hc
        exact hstored delegate code hc
    -- The deposit of an indicator stores no code.
    · rw [hs]
      intro delegate code hc
      exact hstored delegate code
        ((EthLib.Execution.Transactions.getCode_adoptCode _ _ _ _).symm.trans hc)
  · have hs : after.state = evm.state.restoreTxState state := by
      unfold depositCode at hd
      have hsome : evm.error.isSome = true := Option.isSome_iff_ne_none.mpr herr
      simp only [hsome, ↓reduceIte] at hd
      cases hd
      rfl
    rw [hs]
    exact rolled

/-- Every call and creation keeps each code under the hash of an indicator an indicator.

No frame of the run may output a code that collides with an indicator. -/
private theorem indicatorsStored_induction (n : Nat) :
    (∀ (message : Message fork) (state : TransactionState) (substate : Substate) (meter : Meter)
      (held : GasMeter.gasHeld meter ≤ message.gas), message.gas = n →
      ∀ ended, processMessage fork message state substate meter held = .ok ended →
        CallStored message state substate meter ended.val) ∧
    (∀ (message : Message fork) (state : TransactionState) (substate : Substate) (meter : Meter)
      (held : GasMeter.gasHeld meter ≤ message.gas), message.gas = n →
      ∀ ended, processCreateMessage fork message state substate meter held = .ok ended →
        CreateStored message state substate meter ended.val) := by
  -- A frame keeps its message and the block, has a certificate, and keeps the codes.
  let F : Evm fork Meter → Evm fork Meter → Prop := fun evm after =>
    after.message = evm.message ∧ after.state.blockState = evm.state.blockState ∧
      (∃ log, RunBurns fork Meter (.body evm) after log) ∧
      ((precompileAddress fork evm.message = none → OutputsApart (.frame evm)) →
        IndicatorsStored evm.state → IndicatorsStored after.state)
  have kept : ∀ {a b : Evm fork Meter}, StaticStep a b →
      (∃ log, RunBurns fork Meter (.body a) b log) → F a b := fun h burns =>
    ⟨h.message, h.blockState, burns, fun _ s => indicatorsStored_of_getCode h.tracker.getCode s⟩
  refine processMessage_frame_byKind (F := F) (Mcall := CallStored) (Mcreate := CreateStored)
    (fun {bound runChild evm after within} runs hpre hplain h => ?_)
    (fun evm selected plain skipped => kept (.of_sameContext ⟨rfl, rfl, rfl, rfl⟩)
      ⟨_, .skipPrecompile evm _ selected plain skipped⟩)
    (fun selected plain enabled h => kept (staticStep_runPrecompile h)
      ⟨_, .precompile selected plain enabled h⟩)
    (fun evm selected skipped => kept (.of_sameContext ⟨rfl, rfl, rfl, rfl⟩)
      ⟨_, .verifierSkip evm selected skipped⟩)
    (fun evm selected enabled => kept (staticStep_exceptionalHalt evm _)
      ⟨_, .verifierHalt evm selected enabled⟩)
    (fun {message state entry substate entrySubstate meter ended} hentry hrun => ?_)
    (fun {message state prepared substate meter evm after} hp hm hd => ?_) n
  · have parents : KeepsBlockState runChild := by
      intro caller message lt ended hran
      have hc := runs caller message lt ended hran
      unfold ChildRelByKind ChildRel at hc
      split at hc
      · exact hc.2.1
      · exact hc.1
    obtain ⟨log, run⟩ := runBurns_runFrame
      (fun caller message lt ended hran =>
        runBurns_of_childStored (runs caller message lt ended hran)) h
    exact ⟨message_runFrame h, blockState_runFrame parents h, ⟨log, .bodyFrame hpre hplain run⟩,
      fun apart stored => indicatorsStored_runFrame runs stored (apart hpre) h⟩
  · -- A call ends in its frame, or in the state it is sent from after a failure.
    obtain ⟨hmessage, hp, ⟨log, run⟩, hstored⟩ := hrun
    have hparent : ended.state.blockState = state.blockState := hp.trans (blockState_entered hentry)
    refine ⟨(message_rollbackOnError state ended).trans hmessage,
      (blockState_rollbackOnError state ended).trans hparent, ⟨_, .call hentry run hparent⟩,
      fun apart stored => ?_⟩
    unfold rollbackOnError
    split
    · exact indicatorsStored_of_getCode (TransactionState.getCode_restoreTxState hparent) stored
    · exact hstored (fun hpre r hr => apart r (.call hentry (.body hpre hr)))
        (indicatorsStored_of_getCode (getCode_entered hentry) stored)
  · -- A creation prepares the account, runs its init code, then deposits the code.
    obtain ⟨-, hp', ⟨log, run⟩, hstored⟩ := hm
    have hparent : evm.state.blockState = state.blockState :=
      hp'.trans (blockState_prepareCreation hp)
    refine ⟨(blockState_depositCode hd).trans hparent, ?_, fun apart hcode stored => ?_⟩
    · rcases (depositCode_cases hd).2.2 with rolled | kept | coded | ⟨codeHash, -, adopted⟩
      · exact ⟨_, .createRollback hp run hd rolled hparent⟩
      · exact ⟨_, .createKeep hp run hd (.inl kept)⟩
      · exact ⟨_, .createKeep hp run hd (.inr (.inl coded))⟩
      · exact ⟨_, .createKeep hp run hd (.inr (.inr ⟨codeHash, adopted⟩))⟩
    have runApart : OutputsApart (.call message prepared substate meter) :=
      fun r hr => apart r (.create hp hr)
    exact indicatorsStored_depositCode run hparent runApart hcode stored
      (hstored runApart (indicatorsStored_of_getCode (getCode_prepareCreation hp) stored)) hd

/-- A call keeps each code under the hash of an indicator an indicator.

It holds whether or not the call ends with an error.

No frame of its run may output a code that collides with an indicator. -/
theorem indicatorsStored_processMessage {message : Message fork} {state : TransactionState}
    {substate : Substate} {meter : Meter} {held : GasMeter.gasHeld meter ≤ message.gas} {ended}
    (h : processMessage fork message state substate meter held = .ok ended)
    (apart : OutputsApart (.call message state substate meter))
    (stored : IndicatorsStored state) : IndicatorsStored ended.val.state :=
  ((indicatorsStored_induction message.gas).1 message state substate meter held rfl ended
    h).2.2.2 apart stored

/-- A creation keeps each code under the hash of an indicator an indicator.

It holds whether or not the creation ends with an error.

It must run the code of no account, as every creation does.

No frame of its run may output a code that collides with an indicator. -/
theorem indicatorsStored_processCreateMessage {message : Message fork}
    {state : TransactionState} {substate : Substate} {meter : Meter}
    {held : GasMeter.gasHeld meter ≤ message.gas} {ended}
    (h : processCreateMessage fork message state substate meter held = .ok ended)
    (apart : OutputsApart (.create message state substate meter))
    (hcode : message.codeAddress = none)
    (stored : IndicatorsStored state) : IndicatorsStored ended.val.state :=
  ((indicatorsStored_induction message.gas).2 message state substate meter held rfl ended
    h).2.2 apart hcode stored

end EthLib.Execution.Evm
