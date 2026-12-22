module

public import EthLib.Execution.Proofs.Evm.Call.PendingRead
public import EthLib.Execution.Proofs.Evm.Call.StorageInvariant

/-!
# Proofs: no message records a pending code hash at an account that holds other code

From Hegotá, SETSELFDELEGATE records a pending code hash for the account of its frame.

It does so only when that account holds a delegation indicator.

Take an account whose code is no indicator and not empty, with no pending code hash.

Every call, and every creation elsewhere, keeps the account, its code and no pending hash.

That holds for the frames that run at the account too.

No frame of the run may output a code that collides with the code of the account.

From Hegotá, no indicator of EIP-7851 may collide with it either.

The instruction follows [EIP-7851][eip7851].

[eip7851]: https://github.com/ethereum/EIPs/blob/870c91f28b184b0d2202b796a16a3b32ec56d355/EIPS/eip-7851.md#setselfdelegate
-/

@[expose] public section

namespace EthLib.Execution.Evm

open EthLib.Base (Address Bytes32 Fork U256)
open EthLib.Execution.State (TransactionState)
open EthLib.Execution.State.TransactionState

variable {fork : Fork} {Meter : Type} [GasMeter Meter] {address : Address} {code : ByteArray}

variable (address code) in
/-- The account at `address` holds `code`, and no code hash is pending there. -/
def NoPendingAt (tx : TransactionState) : Prop :=
  HoldsCode address code tx ∧ tx.pendingCode[address]? = none

/-! ## The writes of a step -/

/-- A change that keeps the code of the account and the pending code hashes keeps the property. -/
theorem NoPendingAt.of_holds {tx tx' : TransactionState} (h : NoPendingAt address code tx)
    (hold : HoldsCode address code tx → HoldsCode address code tx')
    (hp : tx'.pendingCode = tx.pendingCode) : NoPendingAt address code tx' :=
  ⟨hold h.1, by rw [hp]; exact h.2⟩

/-- A change that keeps the account and the pending code hashes keeps the property. -/
theorem NoPendingAt.of_keepsAt {tx tx' : TransactionState} (h : NoPendingAt address code tx)
    (k : KeepsAt address code tx tx') (hp : tx'.pendingCode = tx.pendingCode) :
    NoPendingAt address code tx' :=
  h.of_holds (fun hold => (k hold).1) hp

/-- A write of storage, at any address, keeps the code of the account. -/
theorem HoldsCode.of_setStorage {tx tx' : TransactionState} {other : Address} {key : Bytes32}
    {value : U256} (h : tx.setStorage other key value = .ok tx')
    (hold : HoldsCode address code tx) : HoldsCode address code tx' :=
  ⟨by simpa only [getAccount, getAccountOptional_setStorage h] using hold.1,
    (getCode_setStorage h _).trans hold.2⟩

/-- A pending code hash at another address leaves none at `address`. -/
private theorem getElem?_insert_eq_none {pending : Std.ExtTreeMap Address Base.Hash32}
    {other : Address} {codeHash : Base.Hash32} (hne : other ≠ address)
    (h : pending[address]? = none) : (pending.insert other codeHash)[address]? = none := by
  rw [Std.ExtTreeMap.getElem?_insert]
  split
  · exact absurd (Std.LawfulEqCmp.compare_eq_iff_eq.mp ‹_›) hne
  · exact h

/-- Each write of a step keeps the account at `address`, its code, and no pending code hash.

The account of the frame may be `address`: SETSELFDELEGATE refuses its code, no indicator.

From Hegotá, no indicator of EIP-7851 may collide with `code`. -/
theorem stepRules_noPendingAt (hyp : CodeHyp code)
    (indicators : .hegota ≤ fork → IndicatorsApartFrom code) :
    StepRules fork (fun a b : Evm fork Meter => NoPendingAt address code a.state →
      NoPendingAt address code b.state) where
  trans hab hbc s := hbc (hab s)
  static h s := s.of_keepsAt (keepsAt_staticStep h)
    ((congrArg TransactionState.pendingCode h.tracker.rest).trans rfl)
  sstore _ _ _ _ h _ s := s.of_holds (HoldsCode.of_setStorage h) (pendingCode_setStorage h)
  tstore _ _ _ s := s.of_keepsAt (.of_eq rfl (fun _ => rfl) rfl) rfl
  vouch _ _ _ s := s.of_keepsAt (.of_eq rfl (fun _ => rfl) rfl) rfl
  log _ hs _ _ _ := by rw [hs]; exact id
  selfdestruct _ _ h s := s.of_keepsAt (by
    obtain ⟨⟨-, st, hst⟩, rfl⟩ := finishSelfdestruct_steps h
    exact keepsAt_selfdestructTransfer hyp hst) (pendingCode_finishSelfdestruct h)
  incrementNonce _ _ _ h s :=
    s.of_keepsAt (keepsAt_incrementNonce hyp h) (pendingCode_modifyState h)
  selfDelegate hf evm delegate c hc hd _ s := by
    by_cases hat : evm.message.currentTarget = address
    · -- The account at `address` holds `code`, which is no indicator and is not empty.
      exfalso
      rw [hat, s.1.1, s.1.2] at hc
      cases hc
      have hnone := hyp.noDelegate fork
      simp only [delegatedAddress] at hnone
      rcases hd with ⟨-, hempty⟩ | hd
      · apply hyp.hash_ne
        obtain ⟨data⟩ := code
        have hsize : data.size = 0 := by simpa [ByteArray.isEmpty, ByteArray.size] using hempty
        rw [Array.size_eq_zero_iff] at hsize
        subst hsize
        rfl
      · simp [hd] at hnone
    · refine ⟨(keepsAt_selfDelegateState hyp _ delegate (indicators hf delegate) s.1).1, ?_⟩
      rw [pendingCode_selfDelegateState]
      exact getElem?_insert_eq_none hat s.2
  incorporate h s := by
    rw [state_incorporateChild]
    exact h s

/-- A successful APPROVE keeps the account at `address`, its code, and no pending code hash. -/
theorem NoPendingAt.of_approveStep (hyp : CodeHyp code) {evm after : Evm fork Meter}
    (h : approveStep evm = .ok after) (s : NoPendingAt address code evm.state) :
    NoPendingAt address code after.state :=
  rel_approveStep (P := fun a b => NoPendingAt address code a → NoPendingAt address code b)
    (fun _ => id) (fun hab hbc s => hbc (hab s))
    (fun h s => s.of_keepsAt (keepsAt_incrementNonce hyp h) (pendingCode_modifyState h))
    (fun h s => s.of_keepsAt (keepsAt_setAccountBalance hyp h) (pendingCode_modifyState h)) h s

/-- A rollback to a snapshot of the same block gives back the property of the snapshot. -/
theorem NoPendingAt.restoreTxState {tx snapshot : TransactionState}
    (hparent : tx.blockState = snapshot.blockState) (s : NoPendingAt address code snapshot) :
    NoPendingAt address code (tx.restoreTxState snapshot) :=
  s.of_keepsAt (keepsAt_restoreTxState hparent) (pendingCode_restoreTxState tx snapshot)

/-! ## Frames and messages -/

variable (address code) in
/-- What a call keeps: its message, the block, a certificate, and the property at `address`.

It keeps the property only when no frame of its run outputs a code that collides with `code`. -/
private def CallNoPending (message : Message fork) (state : TransactionState)
    (substate : Substate) (meter : Meter) (ended : Evm fork Meter) : Prop :=
  ended.message = message ∧ ended.state.blockState = state.blockState ∧
    (∃ log, RunBurns fork Meter (.call message state substate meter) ended log) ∧
    (NoCollision code (.call message state substate meter) → NoPendingAt address code state →
      NoPendingAt address code ended.state)

variable (address code) in
/-- What a creation keeps: the block, a certificate, and the property at `address`.

It keeps the property only when it goes elsewhere and runs the code of no account.

No frame of its run may output a code that collides with `code`. -/
private def CreateNoPending (message : Message fork) (state : TransactionState)
    (substate : Substate) (meter : Meter) (ended : Evm fork Meter) : Prop :=
  ended.state.blockState = state.blockState ∧
    (∃ log, RunBurns fork Meter (.create message state substate meter) ended log) ∧
    (NoCollision code (.create message state substate meter) → message.codeAddress = none →
      message.currentTarget ≠ address → NoPendingAt address code state →
      NoPendingAt address code ended.state)

variable [LawfulGasMeter Meter]

omit [LawfulGasMeter Meter] in
/-- A message that a runner ends as those relations say has a certificate. -/
private theorem runBurns_of_childNoPending {caller child : Evm fork Meter}
    {message : Message fork}
    (hc : ChildRelByKind (CallNoPending address code) (CreateNoPending address code) caller
      message child) :
    ∃ log, RunBurns fork Meter (BurnStart.child caller message) child log := by
  unfold ChildRelByKind ChildRel at hc
  unfold BurnStart.child
  split at hc <;> rename_i htarget <;> simp only [htarget]
  · exact hc.2.2.1
  · exact hc.2.1

/-- A run of a frame keeps the account at `address`, its code, and no pending code hash.

Its runner must keep them over each message that it runs.

No frame that the run reaches may output a code that collides with `code`.

From Hegotá, no indicator of EIP-7851 may collide with `code`. -/
private theorem noPendingAt_runFrame (hyp : CodeHyp code)
    (indicators : .hegota ≤ fork → IndicatorsApartFrom code) {bound : Nat}
    {runChild : MessageRunner fork Meter bound}
    (runs : RunnerEnsures (ChildRelByKind (CallNoPending address code)
      (CreateNoPending address code)) runChild)
    {evm after : Evm fork Meter} {within : GasMeter.gasHeld evm.gas ≤ bound}
    (s : NoPendingAt address code evm.state) (apart : NoCollision code (.frame evm))
    (h : runFrame (step fork) (step_decreases fork) bound runChild evm within = .ok after) :
    NoPendingAt address code after.state := by
  let T := stepRules_noPendingAt (fork := fork) (Meter := Meter) (address := address) hyp
    indicators
  have steps := fun {e : Evm fork Meter} {result} (hstep : step fork e = .ok result) =>
    T.step_of_approve (fun _ ha => NoPendingAt.of_approveStep hyp ha) hstep
  revert s apart h
  refine runFrame_induct
    (motive := fun evm _ r => NoPendingAt address code evm.state → NoCollision code (.frame evm) →
      r = .ok after → NoPendingAt address code after.state)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ evm within
  · intro _ _ _ _ _ _ _ _ h
    cases h
  · intro e _ _ error _ _ s _ h
    cases h
    exact T.static (staticStep_exceptionalHalt e error) s
  · intro e _ running next hstep _ ih s apart h
    exact ih (steps hstep s) (fun r hr => apart r (.next running hstep hr)) h
  · intro _ _ _ _ _ _ _ _ _ _ _ _ h
    cases h
  · intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h
    cases h
  · intro e _ _ _ _ _ _ _ _ _ _ error _ _ s _ h
    cases h
    exact T.static (staticStep_exceptionalHalt e error) s
  · intro e _ running caller message resume hstep _ child _ hran after resumed _ ih s apart h
    have scaller : NoPendingAt address code caller.state := (steps hstep).1 s
    have hc := runs caller message _ _ hran
    have childApart : NoCollision code (BurnStart.child caller message) :=
      fun r hr => apart r (.childRun running hstep hr)
    obtain ⟨middle, run⟩ := runBurns_of_childNoPending hc
    have same := sameContext_of_step_eq_child hstep resumed
    have hstate : after.state = child.state := by rw [same.state, state_incorporateChild]
    refine ih ?_ (fun r hr => apart r (.childTail running hstep run resumed hr)) h
    rw [hstate]
    unfold ChildRelByKind ChildRel at hc
    unfold BurnStart.child at childApart
    split at hc <;> rename_i htarget <;> simp only [htarget] at childApart
    · exact hc.2.2.2 childApart scaller
    · -- A creation never goes to `address`, which holds code.
      refine hc.2.2 childApart (step_eq_child_codeAddress hstep htarget) (fun hat => ?_) scaller
      have hd := step_eq_child_deployable hstep htarget
      rw [hat, s.1.not_deployable hyp] at hd
      cases hd
  · intro _ _ _ s _ h
    cases h
    exact s

omit [LawfulGasMeter Meter] in
/-- A deposit of code at another address keeps the account at `address` and no pending hash.

The init code runs the code of no account, and no frame of its run outputs a code that collides.

So the code that it deposits is `code`, or has another hash. -/
private theorem noPendingAt_depositCode
    -- The hash of `code` is not that of the empty code, and `code` names no delegate.
    (hyp : CodeHyp code) {message : Message fork}
    {state prepared : TransactionState} {substate : Substate} {meter : Meter}
    {evm after : Evm fork Meter} {log : BurnLog}
    -- The init code runs from the prepared state and ends in the frame `evm`.
    (run : RunBurns fork Meter (.call message prepared substate meter) evm log)
    -- The frame keeps the message of the creation.
    (hmessage : evm.message = message)
    -- The frame keeps the block state of the state before the creation.
    (hparent : evm.state.blockState = state.blockState)
    -- No frame of the run outputs a code that collides with `code`.
    (apart : NoCollision code (.call message prepared substate meter))
    -- The init code runs the code of no account.
    (hcode : message.codeAddress = none)
    -- The creation goes to an address other than `address`.
    (hne : message.currentTarget ≠ address)
    -- Before the creation, the account at `address` holds `code`, with no pending hash.
    (s : NoPendingAt address code state)
    -- So it does in the state of the frame.
    (hs : NoPendingAt address code evm.state)
    -- The deposit of the code of the frame gives `after`.
    (hd : depositCode fork state evm = .ok after) :
    -- After the deposit, the account at `address` still holds `code`, with no pending hash.
    NoPendingAt address code after.state := by
  -- A deposit after an error rolls the state back.
  by_cases herr : evm.error = none
  · rcases (depositCode_cases hd).2.2 with e | e | e | ⟨codeHash, -, e⟩
    · rw [e]
      exact s.restoreTxState hparent
    · rw [e]
      exact hs
    · have selected : precompileAddress fork message = none := by
        simp [precompileAddress, hcode]
      have plain : message.codeAddress.filter (isProtocolVerifier fork) = none := by
        simp [hcode]
      have hout := apart evm (run.reaches_of_call selected plain herr)
      rw [hmessage] at e
      exact hs.of_keepsAt (keepsAt_setCode hyp e (Ne.symm hne) hout) (pendingCode_setCode e)
    -- An indicator goes to another address, whose pending code hash it clears.
    · rw [e, hmessage]
      refine ⟨(keepsAt_adoptCode (Ne.symm hne) hs.1).1, ?_⟩
      obtain ⟨-, -, -, -, -, -, -, -, hpc⟩ :=
        adoptCode_fields evm.state message.currentTarget codeHash
      show ((evm.state.adoptCode message.currentTarget codeHash).pendingCode.erase
        message.currentTarget)[address]? = none
      rw [Std.ExtTreeMap.getElem?_erase, hpc]
      split
      · rfl
      · exact hs.2
  · have e : after.state = evm.state.restoreTxState state := by
      unfold depositCode at hd
      have hsome : evm.error.isSome = true := Option.isSome_iff_ne_none.mpr herr
      simp only [hsome, ↓reduceIte] at hd
      cases hd
      rfl
    rw [e]
    exact s.restoreTxState hparent

/-- Every call and creation keeps the account at `address`, its code, and no pending code hash.

No frame of the run may output a code that collides with `code`.

From Hegotá, no indicator of EIP-7851 may collide with `code`. -/
private theorem noPendingAt_induction (hyp : CodeHyp code)
    (indicators : .hegota ≤ fork → IndicatorsApartFrom code) (n : Nat) :
    (∀ (message : Message fork) (state : TransactionState) (substate : Substate) (meter : Meter)
      (held : GasMeter.gasHeld meter ≤ message.gas), message.gas = n →
      ∀ ended, processMessage fork message state substate meter held = .ok ended →
        CallNoPending address code message state substate meter ended.val) ∧
    (∀ (message : Message fork) (state : TransactionState) (substate : Substate) (meter : Meter)
      (held : GasMeter.gasHeld meter ≤ message.gas), message.gas = n →
      ∀ ended, processCreateMessage fork message state substate meter held = .ok ended →
        CreateNoPending address code message state substate meter ended.val) := by
  -- A frame keeps its message and the block, has a certificate, and keeps the property.
  let F : Evm fork Meter → Evm fork Meter → Prop := fun evm after =>
    after.message = evm.message ∧ after.state.blockState = evm.state.blockState ∧
      (∃ log, RunBurns fork Meter (.body evm) after log) ∧
      ((precompileAddress fork evm.message = none → NoCollision code (.frame evm)) →
        NoPendingAt address code evm.state → NoPendingAt address code after.state)
  have kept : ∀ {a b : Evm fork Meter}, StaticStep a b →
      (∃ log, RunBurns fork Meter (.body a) b log) → F a b := fun h burns =>
    ⟨h.message, h.blockState, burns, fun _ s => s.of_keepsAt (keepsAt_staticStep h)
      ((congrArg TransactionState.pendingCode h.tracker.rest).trans rfl)⟩
  refine processMessage_frame_byKind (F := F) (Mcall := CallNoPending address code)
    (Mcreate := CreateNoPending address code)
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
        runBurns_of_childNoPending (runs caller message lt ended hran)) h
    exact ⟨message_runFrame h, blockState_runFrame parents h, ⟨log, .bodyFrame hpre hplain run⟩,
      fun apart s => noPendingAt_runFrame hyp indicators runs s (apart hpre) h⟩
  · -- A call ends in its frame, or in the state it is sent from after a failure.
    obtain ⟨hmessage, hp, ⟨log, run⟩, hs⟩ := hrun
    have hparent : ended.state.blockState = state.blockState := hp.trans (blockState_entered hentry)
    refine ⟨(message_rollbackOnError state ended).trans hmessage,
      (blockState_rollbackOnError state ended).trans hparent, ⟨_, .call hentry run hparent⟩,
      fun apart s => ?_⟩
    unfold rollbackOnError
    split
    · exact s.restoreTxState hparent
    · exact hs (fun hpre r hr => apart r (.call hentry (.body hpre hr)))
        (s.of_keepsAt (keepsAt_entered hyp hentry) (pendingCode_entered hentry))
  · -- A creation at another address prepares it, runs its init code, then deposits the code.
    obtain ⟨hmessage, hp', ⟨log, run⟩, hs⟩ := hm
    have hparent : evm.state.blockState = state.blockState :=
      hp'.trans (blockState_prepareCreation hp)
    refine ⟨(blockState_depositCode hd).trans hparent, ?_, fun apart hcode hne s => ?_⟩
    · rcases (depositCode_cases hd).2.2 with rolled | kept | coded | ⟨codeHash, -, adopted⟩
      · exact ⟨_, .createRollback hp run hd rolled hparent⟩
      · exact ⟨_, .createKeep hp run hd (.inl kept)⟩
      · exact ⟨_, .createKeep hp run hd (.inr (.inl coded))⟩
      · exact ⟨_, .createKeep hp run hd (.inr (.inr ⟨codeHash, adopted⟩))⟩
    have runApart : NoCollision code (.call message prepared substate meter) :=
      fun r hr => apart r (.create hp hr)
    exact noPendingAt_depositCode hyp run hmessage hparent runApart hcode hne s
      (hs runApart (s.of_keepsAt (keepsAt_prepareCreation hyp hp (Ne.symm hne))
        (pendingCode_prepareCreation hp))) hd

/-- A call keeps the account at `address`, its code, and no pending code hash.

It holds whether or not the call ends with an error, and when it runs at `address`.

No frame of its run may output a code that collides with `code`.

From Hegotá, no indicator of EIP-7851 may collide with `code`. -/
theorem noPendingAt_processMessage (hyp : CodeHyp code)
    (indicators : .hegota ≤ fork → IndicatorsApartFrom code) {message : Message fork}
    {state : TransactionState} {substate : Substate} {meter : Meter}
    {held : GasMeter.gasHeld meter ≤ message.gas} {ended}
    (h : processMessage fork message state substate meter held = .ok ended)
    (apart : NoCollision code (.call message state substate meter))
    (s : NoPendingAt address code state) : NoPendingAt address code ended.val.state :=
  ((noPendingAt_induction hyp indicators message.gas).1 message state substate meter held rfl
    ended h).2.2.2 apart s

/-- A creation elsewhere keeps the account at `address`, its code, and no pending code hash.

It holds whether or not the creation ends with an error.

It must run the code of no account, as every creation does.

No frame of its run may output a code that collides with `code`.

From Hegotá, no indicator of EIP-7851 may collide with `code`. -/
theorem noPendingAt_processCreateMessage (hyp : CodeHyp code)
    (indicators : .hegota ≤ fork → IndicatorsApartFrom code) {message : Message fork}
    {state : TransactionState} {substate : Substate} {meter : Meter}
    {held : GasMeter.gasHeld meter ≤ message.gas} {ended}
    (h : processCreateMessage fork message state substate meter held = .ok ended)
    (apart : NoCollision code (.create message state substate meter))
    (hcode : message.codeAddress = none) (hne : message.currentTarget ≠ address)
    (s : NoPendingAt address code state) : NoPendingAt address code ended.val.state :=
  ((noPendingAt_induction hyp indicators message.gas).2 message state substate meter held rfl
    ended h).2.2 apart hcode hne s

end EthLib.Execution.Evm
