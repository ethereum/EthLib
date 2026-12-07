module

public import EthLib.Execution.Proofs.Evm.Call.StaticMessage

/-!
# Proofs: a relation of frames that each write keeps holds for every step and every message

Many facts about a message are relations between two frames, such as a block that stays.

Most steps keep the state and the substate up to the records of their reads.

Only a few writes change more: storage, transient storage, a log, SELFDESTRUCT, nonces, code hashes.

A relation that holds of each of these holds of every step, every run and every message.
-/

@[expose] public section

namespace EthLib.Execution.Evm

open EthLib.Base (Address Bytes32 Fork U256 toAddressMasked)
open EthLib.Execution.State (TransactionState)

variable {fork : Fork} {Meter : Type} [GasMeter Meter]

/-- The rules for a relation `R` of two frames to hold of every step of one frame.

They leave out SELFDESTRUCT and the frame that a caller takes in after a message. -/
structure FrameStepRules (fork : Fork) (R : Evm fork Meter → Evm fork Meter → Prop) : Prop where
  /-- The relation is transitive. -/
  trans : ∀ {a b c}, R a b → R b c → R a c
  -- Steps that keep the state change other parts of a frame freely.
  --
  -- So the relation cannot see those parts.
  /-- A step that only adds reads and accesses keeps the relation.

  So the relation sees only the state up to its reads, the message, the code and the substate.

  Of the substate, it sees the touched accounts, the accounts to delete, the logs and the refund.

  It also sees the payer of the approval context.

  It cannot see the gas, the memory or the stack. -/
  static : ∀ {a b}, StaticStep a b → R a b
  /-- A write of storage that adds its refund to the refund counter keeps the relation.

  The word is in the storage of the account of the frame, the only storage that SSTORE writes.

  The refund comes from the original, the current and the new word of the slot.

  SSTORE has read the slot before it writes it, so the read is recorded. -/
  sstore : ∀ (evm : Evm fork Meter) (key : Bytes32) (value : U256) (state : TransactionState),
    evm.state.setStorage evm.message.currentTarget key value = .ok state →
    key ∈ evm.state.storageReads.getD evm.message.currentTarget ∅ →
    R evm (advance { evm with
      state, substate := { evm.substate with refundCounter := (evm.substate.refundCounter +
        sstoreRefund fork (evm.state.getStorageOriginal evm.message.currentTarget key)
          (evm.state.getStorage evm.message.currentTarget key) value) } })
  /-- A write of transient storage keeps the relation. -/
  tstore : ∀ (evm : Evm fork Meter) (address : Address) (key : Bytes32) (value : U256),
    R evm (advance { evm with state := evm.state.setTransientStorage address key value })
  /-- A step that appends a log keeps the relation.

  It must keep the message, the code and the state. -/
  log : ∀ {a b : Evm fork Meter} (log : Blocks.Log), b.state = a.state →
    b.substate = { a.substate with
      logs := a.substate.logs.push log
      simulatedLogs := a.substate.simulatedLogs.push log } → b.message = a.message →
    b.code = a.code → R a b
  /-- The rise of the nonce of the account of the frame keeps the relation.

  That nonce is not the greatest, and only CREATE and CREATE2 raise it. -/
  incrementNonce : ∀ (evm : Evm fork Meter) (state : TransactionState),
    (evm.state.getAccount evm.message.currentTarget).nonce ≠ MAX_NONCE →
    evm.state.incrementNonce fork evm.message.currentTarget = .ok state → R evm { evm with state }
  /-- Recording the code hash of a valid source as pending keeps the relation.

  The hash is pending for the account of the frame.

  From Hegotá, SETCODEFROM makes this write, and no earlier fork has it. -/
  setPendingCode : .hegota ≤ fork →
    ∀ (evm : Evm fork Meter) (source : Address),
    validSource evm source = .ok true → source ∈ evm.state.accountReads →
    R evm { evm with state := (evm.state.setPendingCode evm.message.currentTarget
      (evm.state.getAccount source).codeHash) }

/-- The rules for a relation `R` of two frames to hold of every step other than SELFDESTRUCT.

The relation also relates a caller to the frame that ends each message the caller sends. -/
structure OrdinaryStepRules (fork : Fork) (R : Evm fork Meter → Evm fork Meter → Prop) : Prop
    extends FrameStepRules fork R where
  /-- A caller that takes in a child related to it is related to its frame before.

  A caller takes in the frame that ends its child. -/
  incorporate : ∀ {caller child : Evm fork Meter}, R caller child →
    R caller (incorporateChild fork caller child)

/-- The rules for a relation `R` of two frames to hold of every step.

They are the rules for every step other than SELFDESTRUCT, and a rule for SELFDESTRUCT. -/
structure StepRules (fork : Fork) (R : Evm fork Meter → Evm fork Meter → Prop) : Prop
    extends OrdinaryStepRules fork R where
  /-- The end of a successful SELFDESTRUCT keeps the relation. -/
  selfdestruct : ∀ {evm after : Evm fork Meter} (beneficiary : Address) (refund : Nat),
    finishSelfdestruct fork beneficiary refund evm = .ok after → R evm after

/-- The opcode at the program counter of the frame is SELFDESTRUCT. -/
def RunsSelfdestruct (evm : Evm fork Meter) : Prop :=
  ∃ within : evm.pc < evm.code.size, Op.ofByte fork evm.code[evm.pc] = some .selfdestruct

instance instDecidableRunsSelfdestruct (evm : Evm fork Meter) :
    Decidable (RunsSelfdestruct evm) :=
  inferInstanceAs (Decidable (∃ _ : _, _))

/-- A refill of state gas keeps the message, the state, the substate and the code. -/
theorem sameContext_refillStateGas (evm : Evm fork Meter) (amount : Nat) :
    SameContext evm (refillStateGas evm amount) :=
  ⟨rfl, rfl, rfl, rfl⟩

omit [GasMeter Meter] in
/-- A new return data keeps the message, the state, the substate and the code. -/
theorem sameContext_returnData (evm : Evm fork Meter) (returnData : ByteArray) :
    SameContext evm { evm with returnData } :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Each write of a step keeps the message and the code. -/
theorem stepRules_messageCode :
    StepRules fork (fun a b : Evm fork Meter => b.message = a.message ∧ b.code = a.code) where
  trans hab hbc := ⟨hbc.1.trans hab.1, hbc.2.trans hab.2⟩
  static h := ⟨h.message, h.code⟩
  sstore _ _ _ _ _ _ := ⟨rfl, rfl⟩
  tstore _ _ _ _ := ⟨rfl, rfl⟩
  log _ _ _ hm hc := ⟨hm, hc⟩
  selfdestruct _ _ h := ⟨message_finishSelfdestruct h, code_finishSelfdestruct h⟩
  incrementNonce _ _ _ _ := ⟨rfl, rfl⟩
  setPendingCode _ _ _ _ _ := ⟨rfl, rfl⟩
  incorporate _ := ⟨message_incorporateChild _ _, code_incorporateChild _ _⟩

/-- APPROVE never succeeds in a frame of no frame transaction. -/
theorem approveStep_ne_ok_of_plain {evm after : Evm fork Meter}
    (plain : evm.message.txEnv.frame = none) (h : approveStep evm = .ok after) : False := by
  obtain ⟨-, -, -, -, view, hv⟩ := approveStep_eq_ok h
  rw [plain] at hv
  cases hv

namespace FrameStepRules

variable {R : Evm fork Meter → Evm fork Meter → Prop}

omit [GasMeter Meter] in
/-- A step that keeps the message, the state, the substate and the code keeps the relation. -/
theorem sameContext (rules : FrameStepRules fork R) {a b : Evm fork Meter}
    (h : SameContext a b) : R a b :=
  rules.static (.of_sameContext h)

omit [GasMeter Meter] in
/-- Every frame is related to itself. -/
theorem refl (rules : FrameStepRules fork R) (evm : Evm fork Meter) : R evm evm :=
  rules.static (.refl evm)

/-! ## The instructions that give the next frame -/

/-- A successful SSTORE keeps the relation. -/
theorem sstoreStep (rules : FrameStepRules fork R) {evm after : Evm fork Meter}
    (h : sstoreStep evm = .ok after) : R evm after := by
  unfold Evm.sstoreStep at h
  split at h
  · simp [bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
  obtain ⟨⟨k, e1⟩, h1, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨⟨n, e2⟩, h2, h⟩ := Base.bind_ok_iff.mp h
  have c2 : StaticStep evm e2 :=
    .of_sameContext ((popWord_sameContext h1).trans (popWord_sameContext h2))
  dsimp only at h
  split at h
  · simp [throw, throwThe, MonadExceptOf.throw] at h
  · have ha := (staticStep_accessStorageKey e2 e2.message.currentTarget (U256.toBeBytes k)).trans
      (staticStep_recordStorageRead _ e2.message.currentTarget (U256.toBeBytes k))
    rcases keepReads_eq_ok h with h | ⟨e, rfl⟩
    · obtain ⟨e4, h4, h⟩ := Base.bind_ok_iff.mp h
      obtain ⟨e5, h5, h⟩ := Base.bind_ok_iff.mp h
      have m5 : StaticStep e2 e5 :=
        ((ha.trans (staticStep_refillSlotStateGas _ _ _ _)).trans
          (.of_sameContext (chargeGas_sameContext h4))).trans (staticStep_chargeSlotStateGas h5)
      split at h
      · simp [throw, throwThe, MonadExceptOf.throw] at h
      · obtain ⟨st, hst, h⟩ := Base.bind_ok_iff.mp h
        cases h
        have hm : e2.message.currentTarget = e5.message.currentTarget := m5.message.symm ▸ rfl
        rw [hm] at hst
        -- The read of the slot comes before the write, and the steps between keep it.
        have mr : StaticStep (recordStorageRead (accessStorageKey e2 e2.message.currentTarget
            (U256.toBeBytes k)).2 e2.message.currentTarget (U256.toBeBytes k)) e5 :=
          ((staticStep_refillSlotStateGas _ _ _ _).trans
            (.of_sameContext (chargeGas_sameContext h4))).trans (staticStep_chargeSlotStateGas h5)
        have hread : U256.toBeBytes k ∈
            e5.state.storageReads.getD e5.message.currentTarget ∅ := by
          rw [← hm]
          refine mr.tracker.storageReads _ _ ?_
          simp [Evm.recordStorageRead, State.TransactionState.recordStorageRead]
        -- The steps between the read of the slot and the write add only reads.
        have hw := rules.sstore _ _ _ _ (Base.mapError_ok_iff.mp hst) hread
        rw [m5.tracker.getStorage, m5.tracker.getStorageOriginal, ← hm] at hw
        exact rules.trans (rules.static (c2.trans m5)) hw
    · exact rules.static ((c2.trans ha).trans (staticStep_exceptionalHalt _ _))

/-- A successful TSTORE keeps the relation. -/
theorem tstoreStep (rules : FrameStepRules fork R) {evm after : Evm fork Meter}
    (h : tstoreStep evm = .ok after) : R evm after := by
  obtain ⟨⟨_, e1⟩, h1, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨⟨_, e2⟩, h2, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨e3, h3, h⟩ := Base.bind_ok_iff.mp h
  split at h
  · simp [throw, throwThe, MonadExceptOf.throw] at h
  · cases h
    exact rules.trans (rules.sameContext ((popWord_sameContext h1).trans
      ((popWord_sameContext h2).trans (chargeGas_sameContext h3)))) (rules.tstore _ _ _ _)

/-- A successful SETCODEFROM, which exists from Hegotá, keeps the relation. -/
theorem setcodefromStep (rules : FrameStepRules fork R) {evm after : Evm fork Meter}
    (hfork : .hegota ≤ fork) (h : Evm.setcodefromStep fork evm = .ok after) : R evm after := by
  unfold Evm.setcodefromStep at h
  -- A static frame and the frame of a system contract halt.
  by_cases hs : evm.message.isStatic = true
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hs)] at h
    cases h
  rw [ite_eq_right_of_eq_false _ _ (eq_false hs)] at h
  by_cases hc : Blocks.isSystemContract fork evm.message.currentTarget = true
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hc)] at h
    cases h
  rw [ite_eq_right_of_eq_false _ _ (eq_false hc)] at h
  obtain ⟨⟨w, e1⟩, h1, h⟩ := Base.bind_ok_iff.mp h
  dsimp only at h
  obtain ⟨⟨own, e1'⟩, ho, h⟩ := Base.bind_ok_iff.mp h
  dsimp only at h
  -- The check of the own code adds at most the read of a delegate.
  have c1 : StaticStep e1 e1' := by
    rcases runsOwnCode_frame ho with rfl | ⟨d, rfl⟩
    · exact StaticStep.refl _
    · exact staticStep_recordAccountRead _ d
  -- A halt from here keeps the frame of the check, which adds only reads.
  rcases keepReads_eq_ok h with h | ⟨e, rfl⟩
  rotate_left
  · exact rules.static (((StaticStep.of_sameContext (popWord_sameContext h1)).trans c1).trans
      (staticStep_exceptionalHalt _ _))
  cases own
  · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
  simp only [↓reduceIte] at h
  obtain ⟨e3, h3, h⟩ := Base.bind_ok_iff.mp h
  -- The pop, the access, the charge and the read of the source add only reads.
  have c3 : StaticStep evm (recordAccountRead e3 (toAddressMasked w)) :=
    ((((StaticStep.of_sameContext (popWord_sameContext h1)).trans c1).trans
      (staticStep_accessAddress e1' _)).trans
      (StaticStep.of_sameContext (chargeGas_sameContext h3))).trans
      (staticStep_recordAccountRead _ _)
  rcases keepReads_eq_ok h with h | ⟨e, rfl⟩
  · obtain ⟨valid, hvalid, h⟩ := Base.bind_ok_iff.mp h
    split at h
    · -- An invalid source pushes 0 and changes nothing.
      obtain ⟨e4, h4, h⟩ := Base.bind_ok_iff.mp h
      cases h
      exact rules.static ((c3.trans (.of_sameContext (pushWord_sameContext h4))).advance)
    · have hv : validSource (recordAccountRead e3 (toAddressMasked w)) (toAddressMasked w) =
          .ok true := by
        cases valid <;> simp_all
      obtain ⟨e5, h5, h⟩ := Base.bind_ok_iff.mp h
      have c5 : StaticStep evm (recordAccountRead e5 e5.message.currentTarget) :=
        (c3.trans (.of_sameContext (chargeGas_sameContext h5))).trans
          (staticStep_recordAccountRead _ _)
      split at h
      · -- A new code hash is recorded once paid.
        obtain ⟨e8, h8, h⟩ := Base.bind_ok_iff.mp h
        obtain ⟨e7, h7, h⟩ := Base.bind_ok_iff.mp h
        cases h
        have c8 : StaticStep evm e8 := c5.trans (.of_sameContext (chargeGas_sameContext h8))
        -- The steps after the read of the source add only reads, so the source stays valid.
        have m8 : StaticStep (recordAccountRead e3 (toAddressMasked w)) e8 :=
          ((StaticStep.of_sameContext (chargeGas_sameContext h5)).trans
            (staticStep_recordAccountRead _ _)).trans
            (.of_sameContext (chargeGas_sameContext h8))
        have m58 : StaticStep (recordAccountRead e5 e5.message.currentTarget) e8 :=
          .of_sameContext (chargeGas_sameContext h8)
        have key := rules.setPendingCode hfork e8 (toAddressMasked w)
          (by rw [validSource_of_readsMore m8.tracker (by rw [m8.message])]; exact hv)
          (m8.tracker.accountReads _
            ((TransactionState.mem_accountReads_recordAccountRead _ _ _).mpr (.inl rfl)))
        have hX : ({ e8 with state := (e8.state.setPendingCode e8.message.currentTarget
            (e8.state.getAccount (toAddressMasked w)).codeHash) } : Evm fork Meter) =
            { e8 with state := (e8.state.setPendingCode e5.message.currentTarget
              ((recordAccountRead e5 e5.message.currentTarget).state.getAccount
                (toAddressMasked w)).codeHash) } := by
          rw [m58.message, m58.tracker.getAccount]
          rfl
        rw [hX] at key
        exact rules.trans (rules.static c8) (rules.trans key
          (rules.static (.advance (.of_sameContext (pushWord_sameContext h7)))))
      · obtain ⟨e9, h9, h⟩ := Base.bind_ok_iff.mp h
        cases h9
        obtain ⟨e7, h7, h⟩ := Base.bind_ok_iff.mp h
        cases h
        have m5 : StaticStep (recordAccountRead e3 (toAddressMasked w))
            (recordAccountRead e5 e5.message.currentTarget) :=
          (StaticStep.of_sameContext (chargeGas_sameContext h5)).trans
            (staticStep_recordAccountRead _ _)
        have key := rules.setPendingCode hfork (recordAccountRead e5 e5.message.currentTarget)
          (toAddressMasked w)
          (by rw [validSource_of_readsMore m5.tracker (by rw [m5.message])]; exact hv)
          (m5.tracker.accountReads _
            ((TransactionState.mem_accountReads_recordAccountRead _ _ _).mpr (.inl rfl)))
        exact rules.trans (rules.static c5) (rules.trans key
          (rules.static (.advance (.of_sameContext (pushWord_sameContext h7)))))
  · exact rules.static (c3.trans (staticStep_exceptionalHalt _ _))

/-- Each successful instruction that gives the next frame keeps the relation.

Its opcode must be one of the fork, and not SELFDESTRUCT.

A successful APPROVE from the frame must keep the relation: it writes the state, by EIP-8141.

APPROVE is an instruction from Hegotá on, so that case may assume the fork is Hegotá or later. -/
theorem instruction_of_approveSince (rules : FrameStepRules fork R) {op : Op}
    {run : Evm fork Meter → Except EvmError (Evm fork Meter)} {evm after : Evm fork Meter}
    (hsince : op.since ≤ fork) (ordinary : op ≠ .selfdestruct)
    (approve : .hegota ≤ fork → ∀ after, approveStep evm = .ok after → R evm after)
    (hrun : instruction fork op = some run) (h : run evm = .ok after) : R evm after := by
  unfold Evm.instruction at hrun
  rcases orElse_eq_some hrun with hf | hrun
  · exact rules.sameContext (stackOnlyStep_sameContext hf h)
  rcases orElse_eq_some hrun with hf | hrun
  · exact rules.sameContext (controlFlowStep_sameContext hf h)
  rcases orElse_eq_some hrun with hf | hrun
  · exact rules.sameContext (memoryDataStep_sameContext hf h)
  rcases orElse_eq_some hrun with hf | hrun
  · exact rules.static (staticStep_returnOpStep hf h)
  rcases orElse_eq_some hrun with hf | hrun
  · exact rules.sameContext (environmentStep_sameContext hf h)
  rcases orElse_eq_some hrun with hf | hrun
  · exact rules.static (staticStep_accountStep hf h)
  rcases orElse_eq_some hrun with hf | hrun
  · cases op <;> simp only [storageStep, Option.some.injEq, reduceCtorEq] at hf
    case sload => subst hf; exact rules.static (staticStep_sloadStep h)
    case sstore => subst hf; exact rules.sstoreStep h
  rcases orElse_eq_some hrun with hf | hrun
  · cases op <;> simp only [transientStorageStep, reduceCtorEq] at hf <;> split at hf <;>
      simp only [Option.some.injEq, reduceCtorEq] at hf <;> subst hf
    · exact rules.sameContext (tloadStep_sameContext h)
    · exact rules.tstoreStep h
  rcases orElse_eq_some hrun with hf | hrun
  · cases op <;> simp only [logOpStep, Option.some.injEq, reduceCtorEq] at hf
    subst hf
    obtain ⟨log, -, -, hm, hc, hs, hsub⟩ := logStep_eq_ok h
    exact rules.log log hs hsub hm hc
  rcases orElse_eq_some hrun with hf | hrun
  · cases op <;> simp only [selfdestructOpStep, Option.some.injEq, reduceCtorEq] at hf
    exact absurd rfl ordinary
  rcases orElse_eq_some hrun with hf | hf
  · by_cases hop : op = .approve
    · subst hop
      simp only [frameStep] at hf
      split at hf
      · rename_i hfork
        cases hf
        exact approve hfork _ h
      · cases hf
    · exact rules.sameContext (frameStep_sameContext hf hop h)
  · cases op <;> simp only [setcodefromOpStep, Option.some.injEq, reduceCtorEq] at hf
    subst hf
    exact rules.setcodefromStep hsince h

/-- Each successful instruction that gives the next frame keeps the relation.

Its opcode must be one of the fork, and not SELFDESTRUCT.

A successful APPROVE from the frame must keep the relation: it writes the state, by EIP-8141. -/
theorem instruction_of_approve (rules : FrameStepRules fork R) {op : Op}
    {run : Evm fork Meter → Except EvmError (Evm fork Meter)} {evm after : Evm fork Meter}
    (hsince : op.since ≤ fork) (ordinary : op ≠ .selfdestruct)
    (approve : ∀ after, approveStep evm = .ok after → R evm after)
    (hrun : instruction fork op = some run) (h : run evm = .ok after) : R evm after :=
  rules.instruction_of_approveSince hsince ordinary (fun _ => approve) hrun h

/-- Each successful instruction that gives the next frame keeps the relation.

Its opcode must be one of the fork, and not SELFDESTRUCT.

The transaction must not be a frame transaction, where APPROVE writes the state by EIP-8141. -/
theorem instruction (rules : FrameStepRules fork R) {op : Op}
    {run : Evm fork Meter → Except EvmError (Evm fork Meter)} {evm after : Evm fork Meter}
    (hsince : op.since ≤ fork) (ordinary : op ≠ .selfdestruct)
    (plain : evm.message.txEnv.frame = none)
    (hrun : instruction fork op = some run) (h : run evm = .ok after) : R evm after :=
  rules.instruction_of_approve hsince ordinary
    (fun _ ha => (approveStep_ne_ok_of_plain plain ha).elim) hrun h

/-! ## The calls and the creations -/

/-- A caller that resumes after a call is related to the caller.

The caller must be related to itself once it takes in the frame that ends the child. -/
theorem resumeCall (rules : FrameStepRules fork R) {caller child after : Evm fork Meter}
    {newAccount : Nat} {outputStart outputSize : U256}
    (h : resumeCall fork caller newAccount outputStart outputSize child = .ok after)
    (hc : R caller (incorporateChild fork caller child)) : R caller after := by
  obtain ⟨e, h1, h⟩ := Base.bind_ok_iff.mp h
  cases h
  refine rules.trans hc (rules.sameContext ?_)
  refine SameContext.trans ?_ ((pushWord_sameContext h1).trans ⟨rfl, rfl, rfl, rfl⟩)
  constructor <;> split <;> rfl

/-- A creator that resumes after a creation is related to the creator.

The creator must be related to itself once it takes in the frame that ends the child. -/
theorem resumeCreate (rules : FrameStepRules fork R) {caller child after : Evm fork Meter}
    {newAccount : Nat} {address : Address}
    (h : resumeCreate fork caller newAccount address child = .ok after)
    (hc : R caller (incorporateChild fork caller child)) : R caller after := by
  obtain ⟨e, h1, h⟩ := Base.bind_ok_iff.mp h
  cases h
  refine rules.trans hc (rules.sameContext ?_)
  refine SameContext.trans ?_ ((pushWord_sameContext h1).trans ⟨rfl, rfl, rfl, rfl⟩)
  constructor <;> split <;> rfl

omit [GasMeter Meter] in
/-- A result that keeps the relation from a frame keeps it from any frame related to that one. -/
theorem lift (rules : FrameStepRules fork R)
    {C : Evm fork Meter → Message fork → Evm fork Meter → Prop} {evm evm' : Evm fork Meter}
    {result : StepResult fork Meter} (h : R evm evm') (r : result.Keeps R C evm') :
    result.Keeps R C evm :=
  StepResult.Keeps.lift (R := R) (C := C) rules.trans h r

/-- A successful send of a message keeps the relation. -/
theorem genericCall (rules : FrameStepRules fork R)
    {C : Evm fork Meter → Message fork → Evm fork Meter → Prop}
    (inc : ∀ {caller message child}, C caller message child →
      R caller (incorporateChild fork caller child)) {evm : Evm fork Meter}
    {message : Message fork} {newAccount : Nat} {outputStart outputSize : U256}
    {result : StepResult fork Meter}
    (h : genericCall evm message newAccount outputStart outputSize = .ok result) :
    result.Keeps R C evm := by
  unfold Evm.genericCall at h
  split at h
  · obtain ⟨after, hs, rfl⟩ := Base.map_ok_iff.mp h
    exact (rules.static ((StaticStep.of_sameContext (sameContext_refillStateGas _ newAccount)).trans
      (staticStep_skipCall hs)) :)
  · cases h
    have pre : R evm evm := rules.sameContext ⟨rfl, rfl, rfl, rfl⟩
    exact ⟨pre, fun _ _ hres p => rules.trans pre (rules.resumeCall hres (inc p))⟩

/-- The successful end of a call instruction keeps the relation. -/
theorem finishCall (rules : FrameStepRules fork R)
    {C : Evm fork Meter → Message fork → Evm fork Meter → Prop}
    (inc : ∀ {caller message child}, C caller message child →
      R caller (incorporateChild fork caller child)) {kind : CallKind} {call : CallOperands}
    {callee : Callee} {subCall newAccount expandBy : Nat} {evm : Evm fork Meter}
    {result : StepResult fork Meter}
    (h : finishCall kind call callee subCall newAccount expandBy evm = .ok result) :
    result.Keeps R C evm := by
  unfold Evm.finishCall finishCallUsing at h
  split at h
  · cases h
  dsimp only at h
  have pre : StaticStep evm (callerFrame evm expandBy) :=
    ⟨.recordAccountRead _ _, rfl, rfl, rfl, rfl, rfl, rfl, .refl _, rfl, rfl⟩
  split at h
  · obtain ⟨after, hs, rfl⟩ := Base.map_ok_iff.mp h
    exact (rules.static ((pre.trans (.of_sameContext (sameContext_refillStateGas _ _))).trans
      (staticStep_skipCall hs)) :)
  · exact rules.lift (rules.static pre) (rules.genericCall inc h)

/-- A successful step of a call instruction keeps the relation. -/
theorem callStep (rules : FrameStepRules fork R)
    {C : Evm fork Meter → Message fork → Evm fork Meter → Prop}
    (inc : ∀ {caller message child}, C caller message child →
      R caller (incorporateChild fork caller child)) {kind : CallKind} {evm : Evm fork Meter}
    {result : StepResult fork Meter} (h : callStep kind evm = .ok result) :
    result.Keeps R C evm := by
  rw [Evm.callStep_eq] at h
  obtain ⟨⟨call, e1⟩, h1, h⟩ := Base.bind_ok_iff.mp h
  have c1 := (staticStep_popCallOperands h1).1
  dsimp only at h
  split at h
  · simp only [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
    cases h
  split at h
  · simp only [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
    cases h
  have s3 := (c1.trans (staticStep_accessAddress e1 call.address)).trans
    (staticStep_recordAccountRead _ call.address)
  obtain ⟨_, -, h⟩ := Base.bind_ok_iff.mp h
  rcases keepReads_eq_ok h with h | ⟨e, rfl⟩
  · obtain ⟨⟨callee, e4⟩, h4, h⟩ := Base.bind_ok_iff.mp h
    have s4 : StaticStep evm e4 := s3.trans (staticStep_accessDelegation h4)
    dsimp only at h
    rcases keepReads_eq_ok h with h | ⟨e, rfl⟩
    · obtain ⟨⟨subCall, e5⟩, h5, h⟩ := Base.bind_ok_iff.mp h
      exact rules.lift (rules.static (s4.trans (staticStep_payCall h5))) (rules.finishCall inc h)
    · exact rules.static (s4.trans (staticStep_exceptionalHalt _ _))
  · exact rules.static (s3.trans (staticStep_exceptionalHalt _ _))

/-- A successful launch of a creation keeps the relation. -/
theorem launchCreate (rules : FrameStepRules fork R)
    {C : Evm fork Meter → Message fork → Evm fork Meter → Prop}
    (inc : ∀ {caller message child}, C caller message child →
      R caller (incorporateChild fork caller child)) {evm : Evm fork Meter} {value : U256}
    {initCode : ByteArray} {salt : Option U256} {result : StepResult fork Meter}
    (h : launchCreate evm value initCode salt = .ok result) :
    result.Keeps R C evm := by
  unfold Evm.launchCreate launchCreateUsing at h
  dsimp only at h
  have pre : StaticStep evm
      (recordAccountRead { evm with returnData := .empty } evm.message.currentTarget) :=
    (StaticStep.of_sameContext (sameContext_returnData evm .empty)).trans
      (staticStep_recordAccountRead _ _)
  split at h
  · obtain ⟨after, hs, rfl⟩ := Base.map_ok_iff.mp h
    exact (rules.static (pre.trans (staticStep_skipCall hs)) :)
  rename_i hcheck
  obtain ⟨address, -, h⟩ := Base.bind_ok_iff.mp h
  have c0 : StaticStep evm (recordAccountRead (accessAddress (recordAccountRead
      { evm with returnData := .empty } evm.message.currentTarget) address).2 address) :=
    (pre.trans (staticStep_accessAddress _ address)).trans (staticStep_recordAccountRead _ address)
  rcases keepReads_eq_ok h with hr | ⟨e, rfl⟩
  · obtain ⟨e1, h1, hr⟩ := Base.bind_ok_iff.mp hr
    obtain ⟨e2, h2, hr⟩ := Base.bind_ok_iff.mp hr
    obtain ⟨state, hst, hr⟩ := Base.bind_ok_iff.mp hr
    have c2 : StaticStep evm e2 := c0.trans (.of_sameContext
      ((chargeStateGas_sameContext h1).trans (chargeGas_sameContext h2)))
    have hn : (e2.state.getAccount evm.message.currentTarget).nonce ≠ MAX_NONCE := by
      intro heq
      refine hcheck (.inr (.inl ?_))
      rw [← heq]
      unfold TransactionState.getAccount
      rw [(pre.state _ List.not_mem_nil).1, (c2.state _ List.not_mem_nil).1]
    have ms : R evm { e2 with state } :=
      rules.trans (rules.static c2) (rules.incrementNonce _ _ (by rw [c2.message]; exact hn)
        (by rw [c2.message]; exact Base.mapError_ok_iff.mp hst))
    split at hr
    · cases hr
      have md : R evm { e2 with state, gas := GasMeter.drain e2.gas } :=
        rules.trans ms (rules.sameContext ⟨rfl, rfl, rfl, rfl⟩)
      exact ⟨md, fun _ _ hres p => rules.trans md (rules.resumeCreate hres (inc p))⟩
    · obtain ⟨e3, h3, hr⟩ := Base.bind_ok_iff.mp hr
      cases hr
      exact rules.trans ms
        (rules.sameContext ((sameContext_refillStateGas _ _).trans
          ((pushWord_sameContext h3).trans ⟨rfl, rfl, rfl, rfl⟩)))
  · exact rules.static (c0.trans (staticStep_exceptionalHalt _ _))

/-- A successful step of CREATE or CREATE2 keeps the relation. -/
theorem createStep (rules : FrameStepRules fork R)
    {C : Evm fork Meter → Message fork → Evm fork Meter → Prop}
    (inc : ∀ {caller message child}, C caller message child →
      R caller (incorporateChild fork caller child)) {create2 : Bool} {evm : Evm fork Meter}
    {result : StepResult fork Meter} (h : createStep create2 evm = .ok result) :
    result.Keeps R C evm := by
  obtain ⟨_, _, _, _, _, _, -, sc, -, -, -, launched⟩ := createStep_eq_ok h
  exact rules.lift (rules.sameContext sc) (rules.launchCreate inc launched)

/-- A successful instruction that may send a message keeps the relation. -/
theorem messageInstruction (rules : FrameStepRules fork R)
    {C : Evm fork Meter → Message fork → Evm fork Meter → Prop}
    (inc : ∀ {caller message child}, C caller message child →
      R caller (incorporateChild fork caller child)) {op : Op}
    {run : Evm fork Meter → Except EvmError (StepResult fork Meter)} {evm : Evm fork Meter}
    {result : StepResult fork Meter} (hrun : messageInstruction fork op = some run)
    (h : run evm = .ok result) : result.Keeps R C evm := by
  unfold Evm.messageInstruction at hrun
  cases hc : callInstruction (Meter := Meter) fork op with
  | some call =>
    simp only [hc, HOrElse.hOrElse, OrElse.orElse, Option.orElse, Option.some.injEq] at hrun
    subst hrun
    cases op <;> simp only [callInstruction, callInstructionFor,
      Option.some.injEq, reduceCtorEq] at hc
    all_goals first
      | (subst hc; exact rules.callStep inc h)
      | (split at hc
         · simp only [Option.some.injEq] at hc
           subst hc
           exact rules.callStep inc h
         · cases hc)
  | none =>
    simp only [hc, HOrElse.hOrElse, OrElse.orElse, Option.orElse] at hrun
    cases op <;> simp only [createInstruction, Option.some.injEq, reduceCtorEq] at hrun
    all_goals first
      | (subst hrun; exact rules.createStep inc h)
      | (split at hrun
         · simp only [Option.some.injEq] at hrun
           subst hrun
           exact rules.createStep inc h
         · cases hrun)

/-- Each successful step of a frame runs SELFDESTRUCT or keeps the relation.

A step that runs SELFDESTRUCT gives the next frame by the instruction of SELFDESTRUCT.

Any other step keeps the relation.

A successful APPROVE from the frame must keep the relation: it writes the state, by EIP-8141.

A message that it sends must end as `C` says.

What `C` says must relate the caller to itself once it takes in the frame that ends the message.

APPROVE is an instruction from Hegotá on, so that case may assume the fork is Hegotá or later. -/
theorem step_of_approveSince (rules : FrameStepRules fork R)
    {C : Evm fork Meter → Message fork → Evm fork Meter → Prop}
    (inc : ∀ {caller message child}, C caller message child →
      R caller (incorporateChild fork caller child)) {evm : Evm fork Meter}
    {result : StepResult fork Meter}
    (approve : .hegota ≤ fork → ∀ after, approveStep evm = .ok after → R evm after)
    (h : step fork evm = .ok result) :
    (RunsSelfdestruct evm ∧ ∃ after, result = .next after ∧ selfdestructStep fork evm = .ok after) ∨
      (¬RunsSelfdestruct evm ∧ result.Keeps R C evm) := by
  unfold Evm.step Evm.stepWith at h
  dsimp (config := { zeta := false }) only [id] at h
  split at h
  · rename_i within
    dsimp only at h
    split at h
    · cases h
    · rename_i op decoded
      split at h
      · cases h
      split at h
      · rename_i run hop
        cases hr : run evm with
        | error => simp [hr, Functor.map, Except.map] at h
        | ok after =>
          simp only [hr, Functor.map, Except.map, Except.ok.injEq] at h
          subst h
          by_cases hsd : op = .selfdestruct
          · subst hsd
            have hsel : Evm.instruction (Meter := Meter) fork .selfdestruct =
                some (selfdestructStep fork) := rfl
            rw [hsel, Option.some.injEq] at hop
            subst hop
            exact .inl ⟨⟨within, decoded⟩, after, rfl, hr⟩
          · refine .inr ⟨fun ⟨_, hd⟩ => hsd (Option.some.inj (decoded.symm.trans hd)), ?_⟩
            have hsince : op.since ≤ fork := by
              simp only [Op.ofByte, Option.filter_eq_some_iff] at decoded
              simpa using decoded.2
            exact rules.instruction_of_approveSince hsince hsd approve hop hr
      · rename_i hnone
        split at h
        · rename_i hcall
          refine .inr ⟨fun ⟨_, hd⟩ => ?_, rules.messageInstruction inc hcall h⟩
          cases Option.some.inj (decoded.symm.trans hd)
          have hsel : Evm.instruction (Meter := Meter) fork .selfdestruct =
              some (selfdestructStep fork) := rfl
          rw [hsel] at hnone
          cases hnone
        · cases h
  · rename_i outside
    simp only [stopStep, Functor.map, Except.map, Except.ok.injEq] at h
    subst h
    exact .inr ⟨fun ⟨within, _⟩ => outside within,
      rules.sameContext (controlFlowStep_sameContext (op := .stop) rfl rfl)⟩

/-- Each successful step of a frame runs SELFDESTRUCT or keeps the relation.

A step that runs SELFDESTRUCT gives the next frame by the instruction of SELFDESTRUCT.

Any other step keeps the relation.

A successful APPROVE from the frame must keep the relation: it writes the state, by EIP-8141.

A message that it sends must end as `C` says.

What `C` says must relate the caller to itself once it takes in the frame that ends the message. -/
theorem step_of_approve (rules : FrameStepRules fork R)
    {C : Evm fork Meter → Message fork → Evm fork Meter → Prop}
    (inc : ∀ {caller message child}, C caller message child →
      R caller (incorporateChild fork caller child)) {evm : Evm fork Meter}
    {result : StepResult fork Meter}
    (approve : ∀ after, approveStep evm = .ok after → R evm after)
    (h : step fork evm = .ok result) :
    (RunsSelfdestruct evm ∧ ∃ after, result = .next after ∧ selfdestructStep fork evm = .ok after) ∨
      (¬RunsSelfdestruct evm ∧ result.Keeps R C evm) :=
  rules.step_of_approveSince inc (fun _ => approve) h

/-- Each successful step of a frame of no frame transaction runs SELFDESTRUCT or keeps the relation.

A step that runs SELFDESTRUCT gives the next frame by the instruction of SELFDESTRUCT.

Any other step keeps the relation.

A message that it sends must end as `C` says.

What `C` says must relate the caller to itself once it takes in the frame that ends the message. -/
theorem step (rules : FrameStepRules fork R)
    {C : Evm fork Meter → Message fork → Evm fork Meter → Prop}
    (inc : ∀ {caller message child}, C caller message child →
      R caller (incorporateChild fork caller child)) {evm : Evm fork Meter}
    {result : StepResult fork Meter} (plain : evm.message.txEnv.frame = none)
    (h : step fork evm = .ok result) :
    (RunsSelfdestruct evm ∧ ∃ after, result = .next after ∧ selfdestructStep fork evm = .ok after) ∨
      (¬RunsSelfdestruct evm ∧ result.Keeps R C evm) :=
  rules.step_of_approve inc (fun _ ha => (approveStep_ne_ok_of_plain plain ha).elim) h

/-- A successful SELFDESTRUCT keeps the relation, when the end of each one does. -/
theorem selfdestructStep (rules : FrameStepRules fork R)
    (finish : ∀ {evm after : Evm fork Meter} (beneficiary : Address) (refund : Nat),
      finishSelfdestruct fork beneficiary refund evm = .ok after → R evm after)
    {evm after : Evm fork Meter} (h : selfdestructStep fork evm = .ok after) : R evm after := by
  obtain ⟨word, -, paid, -, hpaid, -, -, ⟨refund, finished⟩ | halted⟩ :=
    selfdestructStep_eq_ok h
  · exact rules.trans (rules.static hpaid) (finish _ refund finished)
  · obtain ⟨error, rfl⟩ := halted
    exact rules.static (hpaid.trans (staticStep_exceptionalHalt _ _))

end FrameStepRules

namespace OrdinaryStepRules

variable {R : Evm fork Meter → Evm fork Meter → Prop}

/-- A result that keeps the relation from a frame keeps it from any frame related to that one. -/
theorem lift (rules : OrdinaryStepRules fork R) {evm evm' : Evm fork Meter}
    {result : StepResult fork Meter} (h : R evm evm')
    (r : result.Keeps R (fun caller _ child => R caller child) evm') :
    result.Keeps R (fun caller _ child => R caller child) evm :=
  rules.toFrameStepRules.lift h r

/-- Each successful step of a frame runs SELFDESTRUCT or keeps the relation.

A successful APPROVE from the frame must keep the relation: it writes the state, by EIP-8141.

A message that it sends must end in a frame related to its caller. -/
theorem step_of_approve (rules : OrdinaryStepRules fork R) {evm : Evm fork Meter}
    {result : StepResult fork Meter}
    (approve : ∀ after, approveStep evm = .ok after → R evm after)
    (h : step fork evm = .ok result) :
    (RunsSelfdestruct evm ∧ ∃ after, result = .next after ∧ selfdestructStep fork evm = .ok after) ∨
      (¬RunsSelfdestruct evm ∧ result.Keeps R (fun caller _ child => R caller child) evm) :=
  rules.toFrameStepRules.step_of_approve (fun hc => rules.incorporate hc) approve h

/-- Each successful step of a frame of no frame transaction runs SELFDESTRUCT or keeps the relation.

A message that it sends must end in a frame related to its caller. -/
theorem step (rules : OrdinaryStepRules fork R) {evm : Evm fork Meter}
    {result : StepResult fork Meter} (plain : evm.message.txEnv.frame = none)
    (h : step fork evm = .ok result) :
    (RunsSelfdestruct evm ∧ ∃ after, result = .next after ∧ selfdestructStep fork evm = .ok after) ∨
      (¬RunsSelfdestruct evm ∧ result.Keeps R (fun caller _ child => R caller child) evm) :=
  rules.toFrameStepRules.step (fun hc => rules.incorporate hc) plain h

end OrdinaryStepRules

namespace StepRules

variable {R : Evm fork Meter → Evm fork Meter → Prop}

/-- Two relations that follow the rules follow them together. -/
theorem and {S : Evm fork Meter → Evm fork Meter → Prop} (r : StepRules fork R)
    (s : StepRules fork S) : StepRules fork (fun a b => R a b ∧ S a b) where
  trans hab hbc := ⟨r.trans hab.1 hbc.1, s.trans hab.2 hbc.2⟩
  static h := ⟨r.static h, s.static h⟩
  sstore evm key value state h hr :=
    ⟨r.sstore evm key value state h hr, s.sstore evm key value state h hr⟩
  tstore evm address key value := ⟨r.tstore evm address key value, s.tstore evm address key value⟩
  log log hs hsub hm hc := ⟨r.log log hs hsub hm hc, s.log log hs hsub hm hc⟩
  selfdestruct beneficiary refund h :=
    ⟨r.selfdestruct beneficiary refund h, s.selfdestruct beneficiary refund h⟩
  incrementNonce evm state hn h :=
    ⟨r.incrementNonce evm state hn h, s.incrementNonce evm state hn h⟩
  setPendingCode hf evm source hv hr :=
    ⟨r.setPendingCode hf evm source hv hr, s.setPendingCode hf evm source hv hr⟩
  incorporate h := ⟨r.incorporate h.1, s.incorporate h.2⟩

/-- A successful SELFDESTRUCT keeps the relation. -/
theorem selfdestructStep (rules : StepRules fork R) {evm after : Evm fork Meter}
    (h : selfdestructStep fork evm = .ok after) : R evm after :=
  rules.toFrameStepRules.selfdestructStep rules.selfdestruct h

/-- Every successful step of every frame keeps the relation.

A successful APPROVE from the frame must keep the relation: it writes the state, by EIP-8141.

APPROVE is an instruction from Hegotá on, so that case may assume the fork is Hegotá or later.

A message that the step sends must end in a frame related to its caller. -/
theorem step_of_approveSince (rules : StepRules fork R) {evm : Evm fork Meter}
    {result : StepResult fork Meter}
    (approve : .hegota ≤ fork → ∀ after, approveStep evm = .ok after → R evm after)
    (h : step fork evm = .ok result) :
    result.Keeps R (fun caller _ child => R caller child) evm := by
  rcases rules.toFrameStepRules.step_of_approveSince (fun hc => rules.incorporate hc) approve h
    with ⟨-, after, rfl, hsd⟩ | ⟨-, keeps⟩
  · exact rules.selfdestructStep hsd
  · exact keeps

/-- Every successful step of every frame keeps the relation.

A successful APPROVE from the frame must keep the relation: it writes the state, by EIP-8141.

A message that the step sends must end in a frame related to its caller. -/
theorem step_of_approve (rules : StepRules fork R) {evm : Evm fork Meter}
    {result : StepResult fork Meter}
    (approve : ∀ after, approveStep evm = .ok after → R evm after)
    (h : step fork evm = .ok result) :
    result.Keeps R (fun caller _ child => R caller child) evm :=
  rules.step_of_approveSince (fun _ => approve) h

/-- Every successful step of every frame of no frame transaction keeps the relation.

A message that the step sends must end in a frame related to its caller. -/
theorem step (rules : StepRules fork R) {evm : Evm fork Meter} {result : StepResult fork Meter}
    (plain : evm.message.txEnv.frame = none) (h : step fork evm = .ok result) :
    result.Keeps R (fun caller _ child => R caller child) evm :=
  rules.step_of_approve (fun _ ha => (approveStep_ne_ok_of_plain plain ha).elim) h

/-! ## A run of a frame and a message -/

omit [GasMeter Meter] in
/-- A result that keeps a relation and the message keeps the relation and the transaction. -/
theorem keeps_txEnv {C : Evm fork Meter → Message fork → Evm fork Meter → Prop}
    {evm : Evm fork Meter} {result : StepResult fork Meter} (r : result.Keeps R C evm)
    (m : result.Keeps (fun a b => b.message = a.message) (fun _ _ _ => True) evm) :
    result.Keeps (fun a b => R a b ∧ b.message.txEnv = a.message.txEnv) C evm := by
  cases result with
  | next after => exact ⟨r, by rw [show after.message = evm.message from m]⟩
  | child caller message resume =>
    refine ⟨⟨r.1, by rw [m.1]⟩, fun child after hres hc => ⟨r.2 child after hres hc, ?_⟩⟩
    rw [m.2 child after hres trivial]

/-- Every successful step of every frame keeps the message and the code.

APPROVE keeps them too. -/
theorem step_keepsMessageCode {evm : Evm fork Meter} {result : StepResult fork Meter}
    (h : Evm.step fork evm = .ok result) :
    result.Keeps (fun a b : Evm fork Meter => b.message = a.message ∧ b.code = a.code)
      (fun caller _ child => child.message = caller.message ∧ child.code = caller.code) evm :=
  stepRules_messageCode.step_of_approve
    (fun _ ha => ⟨(approveStep_eq_ok ha).2.1, (approveStep_eq_ok ha).2.2.1⟩) h

/-- Every successful step of every frame keeps the message. -/
theorem step_keepsMessage {evm : Evm fork Meter} {result : StepResult fork Meter}
    (h : Evm.step fork evm = .ok result) :
    result.Keeps (fun a b => b.message = a.message) (fun _ _ _ => True) evm := by
  have rules := stepRules_messageCode (fork := fork) (Meter := Meter)
  rcases rules.toFrameStepRules.step_of_approve (C := fun _ _ _ => True)
      (fun _ => ⟨message_incorporateChild _ _, code_incorporateChild _ _⟩)
      (fun _ ha => ⟨(approveStep_eq_ok ha).2.1, (approveStep_eq_ok ha).2.2.1⟩) h with
    ⟨-, after, rfl, hsd⟩ | ⟨-, keeps⟩
  · exact (rules.selfdestructStep hsd).1
  · cases result with
    | next after => exact keeps.1
    | child caller message resume =>
      exact ⟨keeps.1.1, fun child after hres t => (keeps.2 child after hres t).1⟩

/-- A successful run of a frame keeps the relation.

The runner must end each message that it runs in a frame related to the caller.

The frame of the transaction must satisfy `Q`, which no frame of the run changes.

A successful APPROVE from a frame under `Q` must keep the relation.

It writes the state, by EIP-8141.

APPROVE is an instruction from Hegotá on, so that case may assume the fork is Hegotá or later. -/
theorem runFrame_of_approveSinceOn [LawfulGasMeter Meter] (rules : StepRules fork R)
    {Q : Option FrameView → Prop}
    (approve : ∀ {evm after : Evm fork Meter}, .hegota ≤ fork → Q evm.message.txEnv.frame →
      approveStep evm = .ok after → R evm after)
    {bound : Nat} {runChild : MessageRunner fork Meter bound}
    (runs : RunnerEnsures (fun caller _ child => R caller child) runChild)
    {evm after : Evm fork Meter} {within : GasMeter.gasHeld evm.gas ≤ bound}
    (hq : Q evm.message.txEnv.frame)
    (h : Evm.runFrame (Evm.step fork) (step_decreases fork) bound runChild evm within = .ok after) :
    R evm after :=
  (rel_runFrame (R := fun a b => R a b ∧ b.message.txEnv = a.message.txEnv)
    (Inv := fun e => Q e.message.txEnv.frame)
    (fun e => ⟨rules.refl e, rfl⟩) (fun hab hbc => ⟨rules.trans hab.1 hbc.1, hbc.2.trans hab.2⟩)
    (fun ha hr => hr.2 ▸ ha)
    (fun _ _ _ => ⟨rules.static (staticStep_exceptionalHalt _ _), rfl⟩)
    (fun hinv _ h => keeps_txEnv
      (rules.step_of_approveSince (fun hfork _ ha => approve hfork hinv ha) h)
      (step_keepsMessage h))
    (fun _ _ _ _ _ => runs _ _ _ _) hq h).1

/-- A successful run of a frame keeps the relation.

The runner must end each message that it runs in a frame related to the caller.

The frame of the transaction must satisfy `Q`, which no frame of the run changes.

A successful APPROVE from a frame under `Q` must keep the relation.

It writes the state, by EIP-8141. -/
theorem runFrame_of_approveOn [LawfulGasMeter Meter] (rules : StepRules fork R)
    {Q : Option FrameView → Prop}
    (approve : ∀ {evm after : Evm fork Meter}, Q evm.message.txEnv.frame →
      approveStep evm = .ok after → R evm after)
    {bound : Nat} {runChild : MessageRunner fork Meter bound}
    (runs : RunnerEnsures (fun caller _ child => R caller child) runChild)
    {evm after : Evm fork Meter} {within : GasMeter.gasHeld evm.gas ≤ bound}
    (hq : Q evm.message.txEnv.frame)
    (h : Evm.runFrame (Evm.step fork) (step_decreases fork) bound runChild evm within = .ok after) :
    R evm after :=
  rules.runFrame_of_approveSinceOn (fun _ hq ha => approve hq ha) runs hq h

/-- A successful run of a frame keeps the relation.

The runner must end each message that it runs in a frame related to the caller.

A successful APPROVE must keep the relation: it writes the state, by EIP-8141. -/
theorem runFrame_of_approve [LawfulGasMeter Meter] (rules : StepRules fork R)
    (approve : ∀ {evm after : Evm fork Meter}, approveStep evm = .ok after → R evm after)
    {bound : Nat} {runChild : MessageRunner fork Meter bound}
    (runs : RunnerEnsures (fun caller _ child => R caller child) runChild)
    {evm after : Evm fork Meter} {within : GasMeter.gasHeld evm.gas ≤ bound}
    (h : Evm.runFrame (Evm.step fork) (step_decreases fork) bound runChild evm within = .ok after) :
    R evm after :=
  rules.runFrame_of_approveOn (Q := fun _ => True) (fun _ ha => approve ha) runs trivial h

/-- A successful run of a frame keeps the relation.

The runner must end each message that it runs in a frame related to the caller.

The transaction must not be a frame transaction, where APPROVE writes the state by EIP-8141. -/
theorem runFrame [LawfulGasMeter Meter] (rules : StepRules fork R) {bound : Nat}
    {runChild : MessageRunner fork Meter bound}
    (runs : RunnerEnsures (fun caller _ child => R caller child) runChild)
    {evm after : Evm fork Meter} {within : GasMeter.gasHeld evm.gas ≤ bound}
    (plain : evm.message.txEnv.frame = none)
    (h : Evm.runFrame (Evm.step fork) (step_decreases fork) bound runChild evm within = .ok after) :
    R evm after :=
  rules.runFrame_of_approveOn (Q := (· = none))
    (fun hq ha => (approveStep_ne_ok_of_plain hq ha).elim) runs plain h

end StepRules

/-! ## The messages that a step sends -/

/-- A call that names no delegate runs the code that its frame reads at the called address. -/
theorem accessDelegation_code {evm after : Evm fork Meter} {address : Address} {known : Nat}
    {callee : Callee} (h : accessDelegation evm address known = .ok (callee, after))
    {code : ByteArray} (hc : evm.state.getCode (evm.state.getAccount address).codeHash = .ok code)
    (hnone : (if fork ≥ .pectra then delegatedAddress code else none) = none) :
    callee.code = code := by
  unfold accessDelegation at h
  obtain ⟨read, hread, h⟩ := Base.bind_ok_iff.mp h
  have hsame : read = code := by
    unfold accountCode at hread
    rw [hc] at hread
    exact (Except.ok.inj hread).symm
  subst hsame
  dsimp only at h
  split at h
  · rename_i delegate hdelegate
    by_cases hv : fork ≥ .pectra ∧ (!isProtocolVerifier fork address) = true
    · simp only [hv] at hdelegate
      simp only [hv.1, ↓reduceIte] at hnone
      rw [hnone] at hdelegate
      cases hdelegate
    · simp only [hv, ↓reduceIte] at hdelegate
      cases hdelegate
  · cases h
    rfl

/-- The message runs the code that the state holds for its account.

It is asked only of a code that names no delegate at the fork. -/
def CallsCode (state : TransactionState) (message : Message fork) : Prop :=
  ∀ code, state.getCode (state.getAccount message.currentTarget).codeHash = .ok code →
    (if fork ≥ .pectra then delegatedAddress code else none) = none → message.code = code

omit [GasMeter Meter] in
/-- A message that runs the code of a frame after a static step runs that of the frame before. -/
theorem CallsCode.of_staticStep {a b : Evm fork Meter} (h : StaticStep a b)
    {message : Message fork} (r : CallsCode b.state message) : CallsCode a.state message := by
  intro code hcode hnone
  refine r code ?_ hnone
  rw [getAccount_of_staticStep h, h.tracker.rest]
  exact hcode

/-- What a result of a step from `evm` says of the message it sends, if it sends one. -/
private def Sends (evm : Evm fork Meter) : StepResult fork Meter → Prop
  | .next _ => True
  | .child caller message resume =>
    -- The caller resumes as a call or as a creation.
    ((∃ newAccount outputStart outputSize,
      resume = resumeCall fork caller newAccount outputStart outputSize) ∨
      ∃ newAccount address, resume = resumeCreate fork caller newAccount address) ∧
    -- A creation goes to an address where a contract may be deployed in the state of `evm`.
    (message.target = none → evm.state.accountDeployable message.currentTarget = true) ∧
    -- A call runs at the current target of `evm`, or runs code only at an account that holds code.
    (message.target ≠ none → message.currentTarget = evm.message.currentTarget ∨
      StaticCode evm.state message) ∧
    -- The state that the message starts from has read the account that the message runs at.
    message.currentTarget ∈ caller.state.accountReads ∧
    -- A call to another account runs its code, when that code names no delegate.
    (message.target ≠ none → message.currentTarget ≠ evm.message.currentTarget →
      CallsCode evm.state message) ∧
    -- The message has the block and the transaction of `evm`.
    message.blockEnv = evm.message.blockEnv ∧ message.txEnv = evm.message.txEnv ∧
    -- A creation runs the code of no account, so it selects no precompile.
    (message.target = none → message.codeAddress = none) ∧
    -- A message that moves value moves it from the account of `evm`.
    (message.shouldTransferValue = true → message.caller = evm.message.currentTarget)

/-- A result that says what it sends from a frame says it from a frame with the same accounts.

The two frames must also have the same current target. -/
private theorem Sends.lift {evm evm' : Evm fork Meter} {result : StepResult fork Meter}
    (h : StaticStep evm evm') (r : Sends evm' result) : Sends evm result := by
  cases result with
  | next _ => trivial
  | child caller message resume =>
    obtain ⟨r1, r2, r3, r4, r7, r5, r6, r8, r9⟩ := r
    have hd : ∀ a, evm'.state.accountDeployable a = evm.state.accountDeployable a := by
      intro a
      exact State.TransactionState.accountDeployable_congr (getAccount_of_staticStep h a)
    refine ⟨r1, fun c => ?_, fun c => ?_, r4, fun c hne => (r7 c (h.message ▸ hne)).of_staticStep h,
      h.message ▸ r5, h.message ▸ r6, r8, fun t => h.message ▸ r9 t⟩
    · rw [← hd]
      exact r2 c
    · rcases r3 c with hc | hc
      · exact .inl (by rw [← h.message]; exact hc)
      · refine .inr fun nonempty => ?_
        rw [← getAccount_of_staticStep h]
        exact hc nonempty

/-- The successful end of a call instruction says what it sends.

The callee comes from an access to the called address in a frame with the accounts of `evm`. -/
private theorem sends_finishCall {kind : CallKind} {call : CallOperands}
    {callee : Callee} {subCall newAccount expandBy : Nat} {evm : Evm fork Meter}
    {result : StepResult fork Meter}
    (hcallee : callee.code.size ≠ 0 →
      (evm.state.getAccount call.address).codeHash ≠ State.EMPTY_CODE_HASH)
    (hread : call.address ∈ evm.state.accountReads)
    (hcode : ∀ code, evm.state.getCode (evm.state.getAccount call.address).codeHash = .ok code →
      (if fork ≥ .pectra then delegatedAddress code else none) = none → callee.code = code)
    (h : finishCall kind call callee subCall newAccount expandBy evm = .ok result) :
    Sends evm result := by
  unfold Evm.finishCall finishCallUsing at h
  split at h
  · cases h
  dsimp only at h
  have pre : StaticStep evm (callerFrame evm expandBy) :=
    ⟨.recordAccountRead _ _, rfl, rfl, rfl, rfl, rfl, rfl, .refl _, rfl, rfl⟩
  split at h
  · obtain ⟨after, -, rfl⟩ := Base.map_ok_iff.mp h
    trivial
  · refine Sends.lift pre ?_
    unfold Evm.genericCall at h
    split at h
    · obtain ⟨after, -, rfl⟩ := Base.map_ok_iff.mp h
      trivial
    · cases h
      -- CALL, CALLCODE and STATICCALL move value from the current account; DELEGATECALL none.
      refine ⟨.inl ⟨_, _, _, rfl⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by
        intro t
        by_cases hk : kind = .delegatecall
        · simp [callMessage, hk] at t
        · simp [callMessage, hk, callerFrame]⟩
      rotate_right
      · intro c
        simp at c
      · intro c
        simp at c
      rotate_left
      · by_cases hk : kind = .call ∨ kind = .staticcall
        · simp only [currentTarget_callMessage, hk, ↓reduceIte]
          exact pre.tracker.accountReads _ hread
        · simp only [currentTarget_callMessage, hk, ↓reduceIte]
          exact Std.ExtTreeSet.mem_insert_self
      · -- CALL and STATICCALL run the code of the address they call.
        intro _ hne code hc hnone
        by_cases hk : kind = .call ∨ kind = .staticcall
        · simp only [code_callMessage, currentTarget_callMessage, hk, ↓reduceIte] at hc hne ⊢
          rw [getAccount_of_staticStep pre, pre.tracker.rest] at hc
          exact hcode code hc hnone
        · exact absurd (by simp [hk]) hne
      -- A call message copies the block and the transaction of its caller.
      · simp
      · simp
      intro _
      by_cases hk : kind = .call ∨ kind = .staticcall
      · refine .inr fun nonempty => ?_
        simp only [code_callMessage, currentTarget_callMessage, hk, ↓reduceIte] at nonempty ⊢
        rw [getAccount_of_staticStep pre]
        exact hcallee nonempty
      · exact .inl (by simp [hk])

/-- A successful step of a call instruction says what it sends. -/
private theorem sends_callStep {kind : CallKind} {evm : Evm fork Meter}
    {result : StepResult fork Meter} (h : callStep kind evm = .ok result) :
    Sends evm result := by
  rw [Evm.callStep_eq] at h
  obtain ⟨⟨call, e1⟩, h1, h⟩ := Base.bind_ok_iff.mp h
  have c1 := (staticStep_popCallOperands h1).1
  dsimp only at h
  split at h
  · simp only [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
    cases h
  split at h
  · simp only [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
    cases h
  have s3 := (c1.trans (staticStep_accessAddress e1 call.address)).trans
    (staticStep_recordAccountRead _ call.address)
  obtain ⟨_, -, h⟩ := Base.bind_ok_iff.mp h
  rcases keepReads_eq_ok h with h | ⟨e, rfl⟩
  · obtain ⟨⟨callee, e4⟩, h4, h⟩ := Base.bind_ok_iff.mp h
    have s4 : StaticStep evm e4 := s3.trans (staticStep_accessDelegation h4)
    dsimp only at h
    rcases keepReads_eq_ok h with h | ⟨e, rfl⟩
    · obtain ⟨⟨subCall, e5⟩, h5, h⟩ := Base.bind_ok_iff.mp h
      refine Sends.lift (s4.trans (staticStep_payCall h5)) (sends_finishCall ?_ ?_ ?_ h)
      rotate_left 2
      · -- The callee runs the code that the access to the address read.
        intro code hc hnone
        have p5 := (staticStep_accessDelegation h4).trans (staticStep_payCall h5)
        rw [getAccount_of_staticStep p5, p5.tracker.rest] at hc
        exact accessDelegation_code h4 hc hnone
      rotate_left
      · exact ((staticStep_accessDelegation h4).trans (staticStep_payCall h5)).tracker.accountReads
          _ Std.ExtTreeSet.mem_insert_self
      intro nonempty
      have := accessDelegation_codeHash_ne h4 nonempty
      rw [getAccount_of_staticStep (staticStep_payCall h5),
        getAccount_of_staticStep (staticStep_accessDelegation h4)]
      exact this
    · trivial
  · trivial

/-- A successful launch of a creation says what it sends. -/
private theorem sends_launchCreate {evm : Evm fork Meter} {value : U256}
    {initCode : ByteArray} {salt : Option U256} {result : StepResult fork Meter}
    (h : launchCreate evm value initCode salt = .ok result) : Sends evm result := by
  unfold Evm.launchCreate launchCreateUsing at h
  dsimp only at h
  split at h
  · obtain ⟨after, -, rfl⟩ := Base.map_ok_iff.mp h
    trivial
  obtain ⟨address, -, h⟩ := Base.bind_ok_iff.mp h
  have pre : StaticStep evm
      (recordAccountRead { evm with returnData := .empty } evm.message.currentTarget) :=
    (StaticStep.of_sameContext (sameContext_returnData evm .empty)).trans
      (staticStep_recordAccountRead _ _)
  have c0 : StaticStep evm (recordAccountRead (accessAddress (recordAccountRead
      { evm with returnData := .empty } evm.message.currentTarget) address).2 address) :=
    (pre.trans (staticStep_accessAddress _ address)).trans (staticStep_recordAccountRead _ address)
  rcases keepReads_eq_ok h with hr | ⟨e, rfl⟩
  · obtain ⟨e1, h1, hr⟩ := Base.bind_ok_iff.mp hr
    obtain ⟨e2, h2, hr⟩ := Base.bind_ok_iff.mp hr
    obtain ⟨state, hstate, hr⟩ := Base.bind_ok_iff.mp hr
    have cx : StaticStep (recordAccountRead (accessAddress (recordAccountRead
        { evm with returnData := .empty } evm.message.currentTarget) address).2 address) e2 :=
      .of_sameContext ((chargeStateGas_sameContext h1).trans (chargeGas_sameContext h2))
    have c2 : StaticStep evm e2 := c0.trans cx
    split at hr
    · rename_i hd
      cases hr
      refine ⟨.inr ⟨_, _, rfl⟩, fun _ => ?_, fun c => absurd rfl c, ?_, fun c => absurd rfl c, ?_,
        ?_, fun _ => rfl, fun _ => rfl⟩
      rotate_left
      · obtain ⟨_, -, hacc, -⟩ := State.TransactionState.reads_modifyState
          (Base.mapError_ok_iff.mp hstate)
        rw [hacc]
        exact Std.ExtTreeSet.mem_insert.mpr
          (.inr (cx.tracker.accountReads _ Std.ExtTreeSet.mem_insert_self))
      -- A creation message copies the block and the transaction of its caller.
      · exact (congrArg Message.blockEnv c2.message :)
      · exact (congrArg Message.txEnv c2.message :)
      rw [← State.TransactionState.accountDeployable_congr (getAccount_of_staticStep c2 _)]
      exact hd
    · obtain ⟨e3, -, hr⟩ := Base.bind_ok_iff.mp hr
      cases hr
      trivial
  · trivial

/-- A successful step of CREATE or CREATE2 says what it sends. -/
private theorem sends_createStep {create2 : Bool} {evm : Evm fork Meter}
    {result : StepResult fork Meter} (h : createStep create2 evm = .ok result) :
    Sends evm result := by
  obtain ⟨_, _, _, _, _, _, -, sc, -, -, -, launched⟩ := createStep_eq_ok h
  exact Sends.lift (.of_sameContext sc) (sends_launchCreate launched)

/-- A successful instruction that may send a message says what it sends. -/
private theorem sends_messageInstruction {op : Op}
    {run : Evm fork Meter → Except EvmError (StepResult fork Meter)} {evm : Evm fork Meter}
    {result : StepResult fork Meter} (hrun : messageInstruction fork op = some run)
    (h : run evm = .ok result) : Sends evm result := by
  unfold Evm.messageInstruction at hrun
  cases hc : callInstruction (Meter := Meter) fork op with
  | some call =>
    simp only [hc, HOrElse.hOrElse, OrElse.orElse, Option.orElse, Option.some.injEq] at hrun
    subst hrun
    cases op <;> simp only [callInstruction, callInstructionFor,
      Option.some.injEq, reduceCtorEq] at hc
    all_goals first
      | (subst hc; exact sends_callStep h)
      | (split at hc
         · simp only [Option.some.injEq] at hc
           subst hc
           exact sends_callStep h
         · cases hc)
  | none =>
    simp only [hc, HOrElse.hOrElse, OrElse.orElse, Option.orElse] at hrun
    cases op <;> simp only [createInstruction, Option.some.injEq, reduceCtorEq] at hrun
    all_goals first
      | (subst hrun; exact sends_createStep h)
      | (split at hrun
         · simp only [Option.some.injEq] at hrun
           subst hrun
           exact sends_createStep h
         · cases hrun)

/-- Every successful step says what it sends. -/
private theorem sends_step {evm : Evm fork Meter} {result : StepResult fork Meter}
    (h : step fork evm = .ok result) : Sends evm result := by
  unfold Evm.step Evm.stepWith at h
  dsimp (config := { zeta := false }) only [id] at h
  split at h
  · dsimp only at h
    split at h
    · cases h
    · split at h
      · cases h
      split at h
      · cases hr : ‹Evm fork Meter → Except EvmError (Evm fork Meter)› evm with
        | error => simp [hr, Functor.map, Except.map] at h
        | ok after =>
          simp only [hr, Functor.map, Except.map, Except.ok.injEq] at h
          subst h
          trivial
      · split at h
        · rename_i hcall
          exact sends_messageInstruction hcall h
        · cases h
  · simp only [stopStep, Functor.map, Except.map, Except.ok.injEq] at h
    subst h
    trivial

/-- Each message that a successful step sends resumes its caller as a call or as a creation. -/
theorem step_eq_child_resume {evm caller : Evm fork Meter} {message : Message fork}
    {resume : Evm fork Meter → Except EvmError (Evm fork Meter)}
    (h : step fork evm = .ok (.child caller message resume)) :
    (∃ newAccount outputStart outputSize,
      resume = resumeCall fork caller newAccount outputStart outputSize) ∨
    ∃ newAccount address, resume = resumeCreate fork caller newAccount address :=
  (sends_step h).1

/-- A step that sends a message runs a call instruction or a creation on its frame. -/
theorem step_eq_child_cases {evm caller : Evm fork Meter} {message : Message fork}
    {resume : Evm fork Meter → Except EvmError (Evm fork Meter)}
    (h : step fork evm = .ok (.child caller message resume)) :
    (∃ kind, callStep kind evm = .ok (.child caller message resume)) ∨
      ∃ create2, createStep create2 evm = .ok (.child caller message resume) := by
  unfold Evm.step Evm.stepWith at h
  dsimp (config := { zeta := false }) only [id] at h
  split at h
  · dsimp only at h
    split at h
    · cases h
    · split at h
      · cases h
      split at h
      · obtain ⟨_, -, hc⟩ := Base.map_ok_iff.mp h; cases hc
      · split at h
        · rename_i hrun
          unfold Evm.messageInstruction at hrun
          rcases orElse_eq_some hrun with hc | hc
          · cases ‹Op› <;> simp only [callInstruction, callInstructionFor,
            Option.some.injEq, reduceCtorEq] at hc
            all_goals (try split at hc) <;>
              (try simp only [Option.some.injEq, reduceCtorEq] at hc) <;> (try subst hc)
            all_goals first
              | cases hc
              | exact .inl ⟨_, h⟩
          · cases ‹Op› <;> simp only [createInstruction, Option.some.injEq, reduceCtorEq] at hc
            all_goals (try split at hc) <;>
              (try simp only [Option.some.injEq, reduceCtorEq] at hc) <;> (try subst hc)
            all_goals first
              | cases hc
              | exact .inr ⟨_, h⟩
        · cases h
  · obtain ⟨_, -, hc⟩ := Base.map_ok_iff.mp h; cases hc

/-- A successful step that sends a message keeps the relation.

APPROVE never sends a message, so this holds in a frame transaction too. -/
theorem FrameStepRules.step_child {R : Evm fork Meter → Evm fork Meter → Prop}
    (rules : FrameStepRules fork R)
    {C : Evm fork Meter → Message fork → Evm fork Meter → Prop}
    (inc : ∀ {caller message child}, C caller message child →
      R caller (incorporateChild fork caller child)) {evm caller : Evm fork Meter}
    {message : Message fork} {resume : Evm fork Meter → Except EvmError (Evm fork Meter)}
    (h : Evm.step fork evm = .ok (.child caller message resume)) :
    (StepResult.child caller message resume).Keeps R C evm := by
  rcases step_eq_child_cases h with ⟨_, h⟩ | ⟨_, h⟩
  · exact rules.callStep inc h
  · exact rules.createStep inc h

/-- A message that a step sends has the block and the transaction of the frame that sends it. -/
theorem env_of_step_eq_child {evm caller : Evm fork Meter} {message : Message fork}
    {resume : Evm fork Meter → Except EvmError (Evm fork Meter)}
    (h : step fork evm = .ok (.child caller message resume)) :
    message.blockEnv = evm.message.blockEnv ∧ message.txEnv = evm.message.txEnv :=
  ⟨(sends_step h).2.2.2.2.2.1, (sends_step h).2.2.2.2.2.2.1⟩

/-- A call that a successful step sends to another account runs the code of that account.

The code must name no delegate at the fork. -/
theorem step_eq_child_callsCode {evm caller : Evm fork Meter} {message : Message fork}
    {resume : Evm fork Meter → Except EvmError (Evm fork Meter)}
    (h : step fork evm = .ok (.child caller message resume)) (call : message.target ≠ none)
    (other : message.currentTarget ≠ evm.message.currentTarget) :
    CallsCode evm.state message :=
  (sends_step h).2.2.2.2.1 call other

/-- A creation that a successful step sends runs the code of no account. -/
theorem step_eq_child_codeAddress {evm caller : Evm fork Meter} {message : Message fork}
    {resume : Evm fork Meter → Except EvmError (Evm fork Meter)}
    (h : step fork evm = .ok (.child caller message resume)) (create : message.target = none) :
    message.codeAddress = none :=
  (sends_step h).2.2.2.2.2.2.2.1 create

/-- A message that a successful step sends moves value only from the account of the frame.

DELEGATECALL keeps the sender of its frame, but it moves no value. -/
theorem step_eq_child_caller {evm caller : Evm fork Meter} {message : Message fork}
    {resume : Evm fork Meter → Except EvmError (Evm fork Meter)}
    (h : step fork evm = .ok (.child caller message resume))
    (moves : message.shouldTransferValue = true) :
    message.caller = evm.message.currentTarget :=
  (sends_step h).2.2.2.2.2.2.2.2 moves

/-- A call instruction sends only messages with a target. -/
theorem callStep_target_ne {kind : CallKind} {evm caller : Evm fork Meter}
    {message : Message fork} {resume : Evm fork Meter → Except EvmError (Evm fork Meter)}
    (h : callStep kind evm = .ok (.child caller message resume)) : message.target ≠ none := by
  rw [Evm.callStep_eq] at h
  obtain ⟨⟨call, e1⟩, -, h⟩ := Base.bind_ok_iff.mp h
  dsimp only at h
  split at h
  · simp only [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h; cases h
  split at h
  · simp only [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h; cases h
  obtain ⟨_, -, h⟩ := Base.bind_ok_iff.mp h
  rcases keepReads_eq_ok h with h | ⟨_, hc⟩
  · obtain ⟨⟨callee, e4⟩, -, h⟩ := Base.bind_ok_iff.mp h
    dsimp only at h
    rcases keepReads_eq_ok h with h | ⟨_, hc⟩
    · obtain ⟨⟨subCall, e5⟩, -, h⟩ := Base.bind_ok_iff.mp h
      unfold Evm.finishCall finishCallUsing at h
      split at h
      · cases h
      dsimp only at h
      split at h
      · obtain ⟨_, -, hc⟩ := Base.map_ok_iff.mp h; cases hc
      · unfold Evm.genericCall at h
        split at h
        · obtain ⟨_, -, hc⟩ := Base.map_ok_iff.mp h; cases hc
        · cases h; simp
    · cases hc
  · cases hc

/-- Each creation that a successful step sends goes to an address where a contract may be deployed.

That holds in the state of the frame that takes the step, so the address has nonce 0. -/
theorem step_eq_child_deployable {evm caller : Evm fork Meter} {message : Message fork}
    {resume : Evm fork Meter → Except EvmError (Evm fork Meter)}
    (h : step fork evm = .ok (.child caller message resume)) (create : message.target = none) :
    evm.state.accountDeployable message.currentTarget = true :=
  (sends_step h).2.1 create

/-- Each call that a successful step sends runs at the current target of the frame that sends it.

Otherwise it runs code only at an account that holds code, in the state of that frame. -/
theorem step_eq_child_staticCode {evm caller : Evm fork Meter} {message : Message fork}
    {resume : Evm fork Meter → Except EvmError (Evm fork Meter)}
    (h : step fork evm = .ok (.child caller message resume)) (call : message.target ≠ none) :
    message.currentTarget = evm.message.currentTarget ∨ StaticCode evm.state message :=
  (sends_step h).2.2.1 call

/-- A message that a successful step sends starts from a state that has read the account it runs at.

CALL and STATICCALL read the address they call.

CALLCODE and DELEGATECALL read the current account.

A creation reads the new address. -/
theorem step_eq_child_currentRead {evm caller : Evm fork Meter} {message : Message fork}
    {resume : Evm fork Meter → Except EvmError (Evm fork Meter)}
    (h : step fork evm = .ok (.child caller message resume)) :
    message.currentTarget ∈ caller.state.accountReads :=
  (sends_step h).2.2.2.1

/-- A step that sends a message runs code. -/
theorem code_size_ne_zero_of_step_child {evm caller : Evm fork Meter} {message : Message fork}
    {resume : Evm fork Meter → Except EvmError (Evm fork Meter)}
    (h : step fork evm = .ok (.child caller message resume)) : evm.code.size ≠ 0 := by
  unfold Evm.step Evm.stepWith at h
  dsimp (config := { zeta := false }) only [id] at h
  split at h
  · omega
  · simp only [stopStep, Functor.map, Except.map, Except.ok.injEq] at h
    cases h

/-- The frame that resumes after a message has the context of the caller that takes in the child.

So it has the message, the state, the substate and the code of that caller. -/
theorem sameContext_of_step_eq_child {evm caller child after : Evm fork Meter}
    {message : Message fork} {resume : Evm fork Meter → Except EvmError (Evm fork Meter)}
    (h : step fork evm = .ok (.child caller message resume)) (resumed : resume child = .ok after) :
    SameContext (incorporateChild fork caller child) after := by
  rcases (sends_step h).1 with ⟨newAccount, outputStart, outputSize, rfl⟩ |
    ⟨newAccount, address, rfl⟩
  · obtain ⟨e, h1, h⟩ := Base.bind_ok_iff.mp resumed
    cases h
    refine SameContext.trans ?_ ((pushWord_sameContext h1).trans ⟨rfl, rfl, rfl, rfl⟩)
    constructor <;> split <;> rfl
  · obtain ⟨e, h1, h⟩ := Base.bind_ok_iff.mp resumed
    cases h
    refine SameContext.trans ?_ ((pushWord_sameContext h1).trans ⟨rfl, rfl, rfl, rfl⟩)
    constructor <;> split <;> rfl


namespace FrameStepRules

variable {R : Evm fork Meter → Evm fork Meter → Prop}

/-- Each successful call and creation satisfies a relation of messages.

The transaction must have a frame under `Q`.

The end of each successful SELFDESTRUCT must keep the relation.

The rules for steps do not cover the start of a call or the deposit of code.

So the relation `M` must handle both of them.

A successful APPROVE from a frame under `Q` must keep the relation.

It writes the state, by EIP-8141.

APPROVE is an instruction from Hegotá on, so that case may assume the fork is Hegotá or later. -/
theorem processMessage_of_incorporateSince [LawfulGasMeter Meter] (rules : FrameStepRules fork R)
    (selfdestruct : ∀ {evm after : Evm fork Meter} (beneficiary : Address) (refund : Nat),
      finishSelfdestruct fork beneficiary refund evm = .ok after → R evm after)
    {Q : Option FrameView → Prop}
    (approve : ∀ {evm after : Evm fork Meter}, .hegota ≤ fork → Q evm.message.txEnv.frame →
      approveStep evm = .ok after → R evm after)
    {M : Message fork → TransactionState → Substate → Meter → Evm fork Meter → Prop}
    -- A call must satisfy `M` after its rollback, when its frame ends related to its start frame.
    (call : ∀ {message : Message fork} {state entry : TransactionState}
      {substate entrySubstate : Substate} {meter : Meter} {ended : Evm fork Meter},
      -- That frame starts from the state and the substate that the message enters.
      Entered fork message state substate entry entrySubstate →
      R (startFrame message entry entrySubstate meter) ended →
      M message state substate meter (rollbackOnError state ended))
    -- A creation must satisfy `M` when the call of its init code does, after its deposit of code.
    (create : ∀ {message : Message fork} {state prepared : TransactionState}
      {substate : Substate} {meter : Meter} {evm after : Evm fork Meter},
      prepareCreation fork state message.currentTarget = .ok prepared →
      M message prepared substate meter evm → depositCode fork state evm = .ok after →
      M message state substate meter after)
    -- A caller must be related to itself once it takes in a frame that ends a message under `M`.
    (ends : ∀ {caller : Evm fork Meter} {message : Message fork} {ended : Evm fork Meter},
      ChildRel M caller message ended → R caller (incorporateChild fork caller ended))
    (n : Nat) :
    (∀ (message : Message fork) (state : TransactionState) (substate : Substate) (meter : Meter)
      (held : GasMeter.gasHeld meter ≤ message.gas), message.gas = n →
      ∀ ended, Evm.processMessage fork message state substate meter held = .ok ended →
        Q message.txEnv.frame → M message state substate meter ended.val) ∧
    (∀ (message : Message fork) (state : TransactionState) (substate : Substate) (meter : Meter)
      (held : GasMeter.gasHeld meter ≤ message.gas), message.gas = n →
      ∀ ended, processCreateMessage fork message state substate meter held = .ok ended →
        Q message.txEnv.frame → M message state substate meter ended.val) := by
  -- The relation of messages holds of each message whose transaction has a frame under `Q`.
  let M' : Message fork → TransactionState → Substate → Meter → Evm fork Meter → Prop :=
    fun message state substate meter ended =>
      Q message.txEnv.frame → M message state substate meter ended
  -- The proof instantiates the strong induction on the gas of the message.
  --
  -- That induction treats calls and creations together, and keeps the transaction of a frame.
  refine processMessage_rel (R := fun a b => R a b ∧ b.message.txEnv = a.message.txEnv)
    (Inv := fun e => Q e.message.txEnv.frame) (M := M')
    (fun e => ⟨rules.refl e, rfl⟩) (fun hab hbc => ⟨rules.trans hab.1 hbc.1, hbc.2.trans hab.2⟩)
    (fun ha hr => hr.2 ▸ ha)
    (fun _ _ _ => ⟨rules.static (staticStep_exceptionalHalt _ _), rfl⟩) ?_
    (fun _ _ => ⟨rules.sameContext ⟨rfl, rfl, rfl, rfl⟩, rfl⟩)
    (fun h _ => ⟨rules.static (staticStep_runPrecompile h),
      by rw [(staticStep_runPrecompile h).message]⟩)
    (fun hentry hrun hf => call hentry (hrun hf).1) (fun hp hm hd hf => create hp (hm hf) hd) n
  intro evm result hinv h
  -- A message that a step sends has the transaction of the frame, so its frame is under `Q`.
  have sends := sends_step h
  have r : result.Keeps R (ChildRel M') evm := by
    rcases rules.step_of_approveSince
        (C := fun caller message child => Q message.txEnv.frame ∧
          ChildRel M caller message child)
        (fun hc => ends hc.2) (fun hfork _ ha => approve hfork hinv ha) h with
      ⟨-, after, rfl, hsd⟩ | ⟨-, keeps⟩
    · exact rules.selfdestructStep selfdestruct hsd
    · cases result with
      | next after => exact keeps
      | child caller message resume =>
        have hframe : Q message.txEnv.frame := by
          rw [sends.2.2.2.2.2.2.1]
          exact hinv
        exact ⟨keeps.1, fun child after hres hc => keeps.2 child after hres ⟨hframe, hc hframe⟩⟩
  exact StepRules.keeps_txEnv r (StepRules.step_keepsMessage h)

/-- Each successful call and creation satisfies a relation of messages.

The transaction must have a frame under `Q`.

The end of each successful SELFDESTRUCT must keep the relation.

The rules for steps do not cover the start of a call or the deposit of code.

So the relation `M` must handle both of them.

A successful APPROVE from a frame under `Q` must keep the relation.

It writes the state, by EIP-8141. -/
theorem processMessage_of_incorporate [LawfulGasMeter Meter] (rules : FrameStepRules fork R)
    (selfdestruct : ∀ {evm after : Evm fork Meter} (beneficiary : Address) (refund : Nat),
      finishSelfdestruct fork beneficiary refund evm = .ok after → R evm after)
    {Q : Option FrameView → Prop}
    (approve : ∀ {evm after : Evm fork Meter}, Q evm.message.txEnv.frame →
      approveStep evm = .ok after → R evm after)
    {M : Message fork → TransactionState → Substate → Meter → Evm fork Meter → Prop}
    -- A call must satisfy `M` after its rollback, when its frame ends related to its start frame.
    (call : ∀ {message : Message fork} {state entry : TransactionState}
      {substate entrySubstate : Substate} {meter : Meter} {ended : Evm fork Meter},
      -- That frame starts from the state and the substate that the message enters.
      Entered fork message state substate entry entrySubstate →
      R (startFrame message entry entrySubstate meter) ended →
      M message state substate meter (rollbackOnError state ended))
    -- A creation must satisfy `M` when the call of its init code does, after its deposit of code.
    (create : ∀ {message : Message fork} {state prepared : TransactionState}
      {substate : Substate} {meter : Meter} {evm after : Evm fork Meter},
      prepareCreation fork state message.currentTarget = .ok prepared →
      M message prepared substate meter evm → depositCode fork state evm = .ok after →
      M message state substate meter after)
    -- A caller must be related to itself once it takes in a frame that ends a message under `M`.
    (ends : ∀ {caller : Evm fork Meter} {message : Message fork} {ended : Evm fork Meter},
      ChildRel M caller message ended → R caller (incorporateChild fork caller ended))
    (n : Nat) :
    (∀ (message : Message fork) (state : TransactionState) (substate : Substate) (meter : Meter)
      (held : GasMeter.gasHeld meter ≤ message.gas), message.gas = n →
      ∀ ended, Evm.processMessage fork message state substate meter held = .ok ended →
        Q message.txEnv.frame → M message state substate meter ended.val) ∧
    (∀ (message : Message fork) (state : TransactionState) (substate : Substate) (meter : Meter)
      (held : GasMeter.gasHeld meter ≤ message.gas), message.gas = n →
      ∀ ended, processCreateMessage fork message state substate meter held = .ok ended →
        Q message.txEnv.frame → M message state substate meter ended.val) :=
  rules.processMessage_of_incorporateSince selfdestruct (fun _ hq ha => approve hq ha) call create
    ends n

end FrameStepRules

namespace StepRules

variable {R : Evm fork Meter → Evm fork Meter → Prop}

/-- Each successful call and creation satisfies a relation of messages.

The transaction must have a frame under `Q`.

The rules for steps do not cover the start of a call or the deposit of code.

So the relation `M` must handle both of them.

A successful APPROVE from a frame under `Q` must keep the relation.

It writes the state, by EIP-8141.

APPROVE is an instruction from Hegotá on, so that case may assume the fork is Hegotá or later. -/
theorem processMessage_of_approveSinceOn [LawfulGasMeter Meter] (rules : StepRules fork R)
    {Q : Option FrameView → Prop}
    (approve : ∀ {evm after : Evm fork Meter}, .hegota ≤ fork → Q evm.message.txEnv.frame →
      approveStep evm = .ok after → R evm after)
    {M : Message fork → TransactionState → Substate → Meter → Evm fork Meter → Prop}
    -- A call must satisfy `M` after its rollback, when its frame ends related to its start frame.
    (call : ∀ {message : Message fork} {state entry : TransactionState}
      {substate entrySubstate : Substate} {meter : Meter} {ended : Evm fork Meter},
      -- That frame starts from the state and the substate that the message enters.
      Entered fork message state substate entry entrySubstate →
      R (startFrame message entry entrySubstate meter) ended →
      M message state substate meter (rollbackOnError state ended))
    -- A creation must satisfy `M` when the call of its init code does, after its deposit of code.
    (create : ∀ {message : Message fork} {state prepared : TransactionState}
      {substate : Substate} {meter : Meter} {evm after : Evm fork Meter},
      prepareCreation fork state message.currentTarget = .ok prepared →
      M message prepared substate meter evm → depositCode fork state evm = .ok after →
      M message state substate meter after)
    -- A message that satisfies `M` must end in a frame related to the frame that sends it.
    (ends : ∀ {caller : Evm fork Meter} {message : Message fork} {ended : Evm fork Meter},
      ChildRel M caller message ended → R caller ended)
    (n : Nat) :
    (∀ (message : Message fork) (state : TransactionState) (substate : Substate) (meter : Meter)
      (held : GasMeter.gasHeld meter ≤ message.gas), message.gas = n →
      ∀ ended, Evm.processMessage fork message state substate meter held = .ok ended →
        Q message.txEnv.frame → M message state substate meter ended.val) ∧
    (∀ (message : Message fork) (state : TransactionState) (substate : Substate) (meter : Meter)
      (held : GasMeter.gasHeld meter ≤ message.gas), message.gas = n →
      ∀ ended, processCreateMessage fork message state substate meter held = .ok ended →
        Q message.txEnv.frame → M message state substate meter ended.val) :=
  rules.toFrameStepRules.processMessage_of_incorporateSince rules.selfdestruct approve call create
    (fun hc => rules.incorporate (ends hc)) n

/-- Each successful call and creation satisfies a relation of messages.

The transaction must have a frame under `Q`.

The rules for steps do not cover the start of a call or the deposit of code.

So the relation `M` must handle both of them.

A successful APPROVE from a frame under `Q` must keep the relation.

It writes the state, by EIP-8141. -/
theorem processMessage_of_approveOn [LawfulGasMeter Meter] (rules : StepRules fork R)
    {Q : Option FrameView → Prop}
    (approve : ∀ {evm after : Evm fork Meter}, Q evm.message.txEnv.frame →
      approveStep evm = .ok after → R evm after)
    {M : Message fork → TransactionState → Substate → Meter → Evm fork Meter → Prop}
    -- A call must satisfy `M` after its rollback, when its frame ends related to its start frame.
    (call : ∀ {message : Message fork} {state entry : TransactionState}
      {substate entrySubstate : Substate} {meter : Meter} {ended : Evm fork Meter},
      -- That frame starts from the state and the substate that the message enters.
      Entered fork message state substate entry entrySubstate →
      R (startFrame message entry entrySubstate meter) ended →
      M message state substate meter (rollbackOnError state ended))
    -- A creation must satisfy `M` when the call of its init code does, after its deposit of code.
    (create : ∀ {message : Message fork} {state prepared : TransactionState}
      {substate : Substate} {meter : Meter} {evm after : Evm fork Meter},
      prepareCreation fork state message.currentTarget = .ok prepared →
      M message prepared substate meter evm → depositCode fork state evm = .ok after →
      M message state substate meter after)
    -- A message that satisfies `M` must end in a frame related to the frame that sends it.
    (ends : ∀ {caller : Evm fork Meter} {message : Message fork} {ended : Evm fork Meter},
      ChildRel M caller message ended → R caller ended)
    (n : Nat) :
    (∀ (message : Message fork) (state : TransactionState) (substate : Substate) (meter : Meter)
      (held : GasMeter.gasHeld meter ≤ message.gas), message.gas = n →
      ∀ ended, Evm.processMessage fork message state substate meter held = .ok ended →
        Q message.txEnv.frame → M message state substate meter ended.val) ∧
    (∀ (message : Message fork) (state : TransactionState) (substate : Substate) (meter : Meter)
      (held : GasMeter.gasHeld meter ≤ message.gas), message.gas = n →
      ∀ ended, processCreateMessage fork message state substate meter held = .ok ended →
        Q message.txEnv.frame → M message state substate meter ended.val) :=
  rules.processMessage_of_approveSinceOn (fun _ hq ha => approve hq ha) call create ends n

/-- Every successful call and creation satisfies a relation of messages.

The rules for steps do not cover the start of a call or the deposit of code.

So the relation `M` must handle both of them.

A successful APPROVE must keep the relation: it writes the state, by EIP-8141. -/
theorem processMessage_of_approve [LawfulGasMeter Meter] (rules : StepRules fork R)
    (approve : ∀ {evm after : Evm fork Meter}, approveStep evm = .ok after → R evm after)
    {M : Message fork → TransactionState → Substate → Meter → Evm fork Meter → Prop}
    -- A call must satisfy `M` after its rollback, when its frame ends related to its start frame.
    (call : ∀ {message : Message fork} {state entry : TransactionState}
      {substate entrySubstate : Substate} {meter : Meter} {ended : Evm fork Meter},
      -- That frame starts from the state and the substate that the message enters.
      Entered fork message state substate entry entrySubstate →
      R (startFrame message entry entrySubstate meter) ended →
      M message state substate meter (rollbackOnError state ended))
    -- A creation must satisfy `M` when the call of its init code does, after its deposit of code.
    (create : ∀ {message : Message fork} {state prepared : TransactionState}
      {substate : Substate} {meter : Meter} {evm after : Evm fork Meter},
      prepareCreation fork state message.currentTarget = .ok prepared →
      M message prepared substate meter evm → depositCode fork state evm = .ok after →
      M message state substate meter after)
    -- A message that satisfies `M` must end in a frame related to the frame that sends it.
    (ends : ∀ {caller : Evm fork Meter} {message : Message fork} {ended : Evm fork Meter},
      ChildRel M caller message ended → R caller ended)
    (n : Nat) :
    (∀ (message : Message fork) (state : TransactionState) (substate : Substate) (meter : Meter)
      (held : GasMeter.gasHeld meter ≤ message.gas), message.gas = n →
      ∀ ended, Evm.processMessage fork message state substate meter held = .ok ended →
        M message state substate meter ended.val) ∧
    (∀ (message : Message fork) (state : TransactionState) (substate : Substate) (meter : Meter)
      (held : GasMeter.gasHeld meter ≤ message.gas), message.gas = n →
      ∀ ended, processCreateMessage fork message state substate meter held = .ok ended →
        M message state substate meter ended.val) :=
  have both := rules.processMessage_of_approveOn (Q := fun _ => True) (fun _ ha => approve ha)
    call create ends n
  ⟨fun message state substate meter held hn ended h =>
      both.1 message state substate meter held hn ended h trivial,
    fun message state substate meter held hn ended h =>
      both.2 message state substate meter held hn ended h trivial⟩

/-- Each successful call and creation of no frame transaction satisfies a relation of messages.

The rules for steps do not cover the start of a call or the deposit of code.

So the relation `M` must handle both of them.

APPROVE writes the state in a frame transaction, by EIP-8141, so those are left out. -/
theorem processMessage [LawfulGasMeter Meter] (rules : StepRules fork R)
    {M : Message fork → TransactionState → Substate → Meter → Evm fork Meter → Prop}
    -- A call must satisfy `M` after its rollback, when its frame ends related to its start frame.
    (call : ∀ {message : Message fork} {state entry : TransactionState}
      {substate entrySubstate : Substate} {meter : Meter} {ended : Evm fork Meter},
      -- That frame starts from the state and the substate that the message enters.
      Entered fork message state substate entry entrySubstate →
      R (startFrame message entry entrySubstate meter) ended →
      M message state substate meter (rollbackOnError state ended))
    -- A creation must satisfy `M` when the call of its init code does, after its deposit of code.
    (create : ∀ {message : Message fork} {state prepared : TransactionState}
      {substate : Substate} {meter : Meter} {evm after : Evm fork Meter},
      prepareCreation fork state message.currentTarget = .ok prepared →
      M message prepared substate meter evm → depositCode fork state evm = .ok after →
      M message state substate meter after)
    -- A message that satisfies `M` must end in a frame related to the frame that sends it.
    (ends : ∀ {caller : Evm fork Meter} {message : Message fork} {ended : Evm fork Meter},
      ChildRel M caller message ended → R caller ended)
    (n : Nat) :
    (∀ (message : Message fork) (state : TransactionState) (substate : Substate) (meter : Meter)
      (held : GasMeter.gasHeld meter ≤ message.gas), message.gas = n →
      ∀ ended, Evm.processMessage fork message state substate meter held = .ok ended →
        message.txEnv.frame = none → M message state substate meter ended.val) ∧
    (∀ (message : Message fork) (state : TransactionState) (substate : Substate) (meter : Meter)
      (held : GasMeter.gasHeld meter ≤ message.gas), message.gas = n →
      ∀ ended, processCreateMessage fork message state substate meter held = .ok ended →
        message.txEnv.frame = none → M message state substate meter ended.val) :=
  rules.processMessage_of_approveOn (Q := (· = none))
    (fun hq ha => (approveStep_ne_ok_of_plain hq ha).elim) call create ends n

end StepRules

end EthLib.Execution.Evm
