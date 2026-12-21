module

public import EthLib.Execution.Proofs.Evm.Call.AccessesRun
public import EthLib.Execution.Proofs.Transactions.Refund

/-!
# Proofs: the refund counters of the live frames sum to at least zero after every step

A run of a message keeps a stack of frames: the frame that runs, and the callers that wait.

Each caller that waits holds every access of the start of the run.

From the first frame of a transaction, these counters sum to at least zero after every step.

Source: [EIP-2200][eip2200], the refunds of net gas metering.

Source: [EIP-3529][eip3529], the refund to clear a slot from London.

[eip2200]: https://eips.ethereum.org/EIPS/eip-2200#specification
[eip3529]: https://eips.ethereum.org/EIPS/eip-3529#specification
-/

@[expose] public section

namespace EthLib.Execution.Evm

open EthLib.Base (Address Fork)
open EthLib.Execution.State (Rebuildable TransactionState)

variable {fork : Fork} {Meter : Type} [GasMeter Meter]

/-- The frames that a run from `start` reaches, with the callers that wait for a message.

The callers come outermost first. -/
inductive RunStack (fork : Fork) (Meter : Type) [GasMeter Meter] :
    BurnStart fork Meter → List (Evm fork Meter) → Evm fork Meter → Prop
  -- A run of a frame reaches that frame, with no caller.
  | here (evm : Evm fork Meter) : RunStack fork Meter (.frame evm) [] evm
  -- A running frame reaches what the frame after its step reaches.
  | next {evm after reached : Evm fork Meter} {callers : List (Evm fork Meter)}
      (running : evm.running = true) (h : step fork evm = .ok (.next after))
      (tail : RunStack fork Meter (.frame after) callers reached) :
      RunStack fork Meter (.frame evm) callers reached
  -- A step that sends a message reaches what its run reaches, and the caller waits.
  | childRun {evm caller reached : Evm fork Meter} {message : Message fork}
      {resume : Evm fork Meter → Except EvmError (Evm fork Meter)}
      {callers : List (Evm fork Meter)} (running : evm.running = true)
      (h : step fork evm = .ok (.child caller message resume))
      (run : RunStack fork Meter (BurnStart.child caller message) callers reached) :
      RunStack fork Meter (.frame evm) (caller :: callers) reached
  -- A certified run of the message ends and the caller resumes: it reaches what the frame does.
  | childTail {evm caller child after reached : Evm fork Meter} {message : Message fork}
      {resume : Evm fork Meter → Except EvmError (Evm fork Meter)} {middle : BurnLog}
      {callers : List (Evm fork Meter)} (running : evm.running = true)
      (h : step fork evm = .ok (.child caller message resume))
      (run : RunBurns fork Meter (BurnStart.child caller message) child middle)
      (resumed : resume child = .ok after)
      (tail : RunStack fork Meter (.frame after) callers reached) :
      RunStack fork Meter (.frame evm) callers reached
  -- A message that selects no precompile reaches what its frame reaches.
  | body {evm reached : Evm fork Meter} {callers : List (Evm fork Meter)}
      (selected : precompileAddress fork evm.message = none)
      (run : RunStack fork Meter (.frame evm) callers reached) :
      RunStack fork Meter (.body evm) callers reached
  -- A call reaches what the frame of the state it enters reaches.
  | call {message : Message fork} {state entry : TransactionState}
      {substate entrySubstate : Substate} {meter : Meter} {reached : Evm fork Meter}
      {callers : List (Evm fork Meter)}
      (entered : Entered fork message state substate entry entrySubstate)
      (run : RunStack fork Meter (.body (startFrame message entry entrySubstate meter))
        callers reached) :
      RunStack fork Meter (.call message state substate meter) callers reached
  -- A creation reaches what the call of its init code reaches, after the account is prepared.
  | create {message : Message fork} {state prepared : TransactionState}
      {substate : Substate} {meter : Meter} {reached : Evm fork Meter}
      {callers : List (Evm fork Meter)}
      (preparation : prepareCreation fork state message.currentTarget = .ok prepared)
      (run : RunStack fork Meter (.call message prepared substate meter) callers reached) :
      RunStack fork Meter (.create message state substate meter) callers reached

/-- A frame that a run reaches with its callers is a frame that the run reaches. -/
theorem RunStack.runReaches {start : BurnStart fork Meter} {callers : List (Evm fork Meter)}
    {reached : Evm fork Meter} (h : RunStack fork Meter start callers reached) :
    RunReaches fork Meter start reached := by
  induction h with
  | here evm => exact .here evm
  | next running h _ ih => exact .next running h ih
  | childRun running h _ ih => exact .childRun running h ih
  | childTail running h run resumed _ ih => exact .childTail running h run resumed ih
  | body selected _ ih => exact .body selected ih
  | call entered _ ih => exact .call entered ih
  | create preparation _ ih => exact .create preparation ih

/-- Each caller that waits for a message in a run holds every access of the start of the run. -/
theorem RunStack.accessesLe_caller {start : BurnStart fork Meter}
    {callers : List (Evm fork Meter)} {reached : Evm fork Meter}
    (h : RunStack fork Meter start callers reached) :
    ∀ caller ∈ callers, start.substate.AccessesLe caller.substate := by
  induction h with
  | here => simp
  | next _ step _ ih =>
    exact fun caller mem => (accessesLe_step step).trans (ih caller mem)
  | childRun _ step _ ih =>
    -- The caller holds the accesses of the frame, and the message starts with the caller's.
    have le := (accessesLe_step step).1
    intro caller mem
    rcases List.mem_cons.mp mem with rfl | mem
    · exact le
    · exact le.trans ((BurnStart.accessesLe_child _ _).trans (ih caller mem))
  | childTail _ step run resumed _ ih =>
    have le := (accessesLe_step step).2 _ _ resumed
      ((BurnStart.accessesLe_child _ _).trans run.accessesLe)
    exact fun caller mem => le.trans (ih caller mem)
  | body _ _ ih => exact ih
  | call entered _ ih => exact fun caller mem => (accessesLe_entered entered).trans (ih caller mem)
  | create _ _ ih => exact ih

/-- A frame that a run reaches is reached with some list of callers. -/
theorem RunReaches.runStack {start : BurnStart fork Meter} {reached : Evm fork Meter}
    (h : RunReaches fork Meter start reached) :
    ∃ callers, RunStack fork Meter start callers reached := by
  induction h with
  | here evm => exact ⟨[], .here evm⟩
  | next running h _ ih => exact ih.imp fun _ => .next running h
  | childRun running h _ ih =>
    obtain ⟨callers, run⟩ := ih
    exact ⟨_, .childRun running h run⟩
  | childTail running h run resumed _ ih => exact ih.imp fun _ => .childTail running h run resumed
  | body selected _ ih => exact ih.imp fun _ => .body selected
  | call entered _ ih => exact ih.imp fun _ => .call entered
  | create preparation _ ih => exact ih.imp fun _ => .create preparation

/-! ## What a certified run ends with -/

/-- What a run from `start` ends with: `R` from a frame with `Inv`, or what its message ends with.

A call ends with `Mcall`, and a creation with `Mcreate`. -/
def BurnStart.Ends (Inv : Evm fork Meter → Prop) (R : Evm fork Meter → Evm fork Meter → Prop)
    (Mcall Mcreate : Message fork → TransactionState → Substate → Meter → Evm fork Meter → Prop) :
    BurnStart fork Meter → Evm fork Meter → Prop
  | .frame evm, ended | .body evm, ended => Inv evm → R evm ended
  | .call message state substate meter, ended => Mcall message state substate meter ended
  | .create message state substate meter, ended => Mcreate message state substate meter ended

/-- What the run of a message that a caller sends ends with relates the caller to the child. -/
theorem BurnStart.ends_child {Inv : Evm fork Meter → Prop}
    {R : Evm fork Meter → Evm fork Meter → Prop}
    {Mcall Mcreate : Message fork → TransactionState → Substate → Meter → Evm fork Meter → Prop}
    {caller child : Evm fork Meter} {message : Message fork}
    (h : (BurnStart.child caller message).Ends Inv R Mcall Mcreate child) :
    ChildRelByKind Mcall Mcreate caller message child := by
  unfold BurnStart.child at h
  unfold ChildRelByKind ChildRel
  split at h <;> rename_i ht <;> simp only [ht] <;> exact h

/-- A certified run ends, with no bound on gas, as the rules of its frames and messages give. -/
theorem RunBurns.ends_byKind {R : Evm fork Meter → Evm fork Meter → Prop}
    {Inv : Evm fork Meter → Prop}
    {Mcall Mcreate : Message fork → TransactionState → Substate → Meter → Evm fork Meter → Prop}
    -- The relation `R` of frames is reflexive.
    (refl : ∀ evm, R evm evm)
    -- It is transitive.
    (trans : ∀ {a b c}, R a b → R b c → R a c)
    -- It keeps the invariant `Inv`.
    (keeps : ∀ {a b}, Inv a → R a b → Inv b)
    -- It holds of each exceptional halt, from a frame with the invariant.
    (halt : ∀ evm error, Inv evm → R evm (exceptionalHalt evm error))
    -- Each step from a frame with `Inv` keeps `R`, given `Mcall` and `Mcreate` for its messages.
    (steps : ∀ {evm result}, Inv evm → step fork evm = .ok result →
      StepResult.Keeps R (ChildRelByKind Mcall Mcreate) evm result)
    -- It holds of each stop, from a frame with the invariant.
    (stop : ∀ evm : Evm fork Meter, Inv evm → R evm { evm with running := false })
    -- It holds of each precompile that runs, from a frame with the invariant.
    (precompile : ∀ {address : Nat} {evm after : Evm fork Meter},
      runPrecompile fork address evm = .ok (some after) → Inv evm → R evm after)
    -- A call whose frame ends related by `R` to a start with `Inv` meets `Mcall` after rollback.
    (call : ∀ {message : Message fork} {state entry : TransactionState}
      {substate entrySubstate : Substate} {meter : Meter} {ended : Evm fork Meter},
      -- The message enters at `entry` and `entrySubstate`, after the move of its value if any.
      Entered fork message state substate entry entrySubstate →
      (Inv (startFrame message entry entrySubstate meter) →
        R (startFrame message entry entrySubstate meter) ended) →
      Mcall message state substate meter (rollbackOnError state ended))
    -- When the init code run on the prepared state meets `Mcall`, the creation meets `Mcreate`.
    (create : ∀ {message : Message fork} {state prepared : TransactionState}
      {substate : Substate} {meter : Meter} {evm after : Evm fork Meter},
      prepareCreation fork state message.currentTarget = .ok prepared →
      Mcall message prepared substate meter evm → depositCode fork state evm = .ok after →
      Mcreate message state substate meter after)
    -- A certificate shows that the run from `start` ends in `ended`, with a log of its burns.
    {start : BurnStart fork Meter} {ended : Evm fork Meter} {log : BurnLog}
    -- It ends by `R` from a frame with `Inv`, by `Mcall` from a call, by `Mcreate` from a creation.
    (h : RunBurns fork Meter start ended log) : start.Ends Inv R Mcall Mcreate ended := by
  -- The certificate carries the induction, so the proof needs no bound on gas.
  induction h with
  | stopped evm _ => exact fun _ => refl evm
  | halt => exact fun hinv => halt _ _ hinv
  | next _ hstep _ ih =>
    refine fun hinv => ?_
    have r := steps hinv hstep
    exact trans r (ih (keeps hinv r))
  | child _ hstep _ resumed _ ihRun ihTail =>
    refine fun hinv => ?_
    -- The caller resumes related to the frame, as the run of its message ends as it should.
    have ra := (steps hinv hstep).2 _ _ resumed (BurnStart.ends_child ihRun)
    exact trans ra (ihTail (keeps hinv ra))
  | failedResume => exact fun hinv => halt _ _ hinv
  | bodyFrame _ _ _ ih => exact ih
  | skipPrecompile evm => exact fun hinv => stop evm hinv
  | verifierSkip evm => exact fun hinv => stop evm hinv
  | verifierHalt => exact fun hinv => halt _ _ hinv
  | precompile _ _ _ hrun => exact fun hinv => precompile hrun hinv
  | call entered _ _ ih => exact call entered ih
  | createRollback preparation _ deposit _ _ ih | createKeep preparation _ deposit _ ih =>
    exact create preparation ih deposit

/-- Where a run starts, it runs code only at an account that holds code or was created.

A creation always does: its preparation records its address as created. -/
def BurnStart.RunsAtCodeOrCreated : BurnStart fork Meter → Prop
  | .frame evm | .body evm => CodeAtCodeOrCreated evm
  | .call message state _ _ => message.code.size ≠ 0 → CodeOrCreated state message.currentTarget
  | .create _ _ _ _ => True

/-- From Spurious Dragon, a certified run ends with the refund relation of its frames.

A call and a creation pay for their clears.

From Hegotá, the start must run code only at an account that holds code or was created. -/
theorem RunBurns.refund (hfork : .spuriousDragon ≤ fork) {start : BurnStart fork Meter}
    {ended : Evm fork Meter} {log : BurnLog} (h : RunBurns fork Meter start ended log)
    (home : .hegota ≤ fork → start.RunsAtCodeOrCreated) :
    start.Ends CodeAtNonceOrCode RefundFrame CallRefund CreateRefund ended := by
  have e := h.ends_byKind
    (Inv := fun e => CodeAtNonceOrCode e ∧ (.hegota ≤ fork → CodeAtCodeOrCreated e))
    (Mcall := CallRefund) (Mcreate := CreateRefund)
    refundFrame_refl refundFrame_trans
    (fun ha hab => ⟨ha.1.keeps hab.1, fun hf => (ha.2 hf).of_refundFrame hf hab⟩)
    (fun evm error _ => refundFrame_of_staticStep (staticStep_exceptionalHalt evm error))
    (fun hinv h => refundFrame_step hinv.1 hinv.2 h)
    (fun _ _ => refundFrame_of_staticStep (.of_sameContext ⟨rfl, rfl, rfl, rfl⟩))
    (fun hrp _ => refundFrame_of_staticStep (staticStep_runPrecompile hrp))
    (fun hentry hrun => callRefund_rollbackOnError hentry fun hc ho => hrun ⟨hc, ho⟩)
    (fun hp hm hd => createRefund_depositCode hfork hp hm hd)
  cases start with
  | frame evm | body evm => exact fun hinv => e ⟨hinv, home⟩
  | call | create => exact e

/-- Before Istanbul, a certified run lowers no counter of a frame, nor of a message that succeeds.

A message that fails is left out. -/
theorem RunBurns.counter (hfork : fork < .istanbul) {start : BurnStart fork Meter}
    {ended : Evm fork Meter} {log : BurnLog} (h : RunBurns fork Meter start ended log) :
    start.Ends (fun _ => True) CounterLe CounterEnds CounterEnds ended :=
  RunBurns.ends_byKind (Inv := fun _ => True) (R := CounterLe) (Mcall := CounterEnds)
    (Mcreate := CounterEnds) (fun _ => Int.le_refl _) (fun hab hbc => Int.le_trans hab hbc)
    (fun _ _ => trivial) (fun _ _ _ => Int.le_of_eq (staticStep_exceptionalHalt _ _).refund.symm)
    (fun _ h => by rw [childRelByKind_self]; exact counterLe_step hfork h)
    (fun _ _ => Int.le_refl _)
    (fun hrp _ => Int.le_of_eq (staticStep_runPrecompile hrp).refund.symm)
    (fun hentry hrun => counterEnds_rollbackOnError hentry (hrun trivial))
    (fun _ hm hd => counterEnds_depositCode hm hd) h

/-! ## The stack of frames -/

/-- The sum of the refund counters of a list of frames. -/
abbrev counterSum (frames : List (Evm fork Meter)) : Int :=
  (frames.map fun frame => frame.substate.refundCounter).sum

/-- Where a run starts, it runs code only at an account with a nonce or code.

A creation must go to an address with no nonce or code.

Its preparation then gives that address a nonce. -/
def BurnStart.RunsAtNonceOrCode : BurnStart fork Meter → Prop
  | .frame evm | .body evm => CodeAtNonceOrCode evm
  | .call message state _ _ => message.code.size ≠ 0 → HasNonceOrCode state message.currentTarget
  | .create message state _ _ => ¬HasNonceOrCode state message.currentTarget

/-- A message that a step sends starts where it runs code only at an account with a nonce or code.

The step must run code only at an account with a nonce or code.

The caller must keep each nonce or code of the frame. -/
theorem runsAtNonceOrCode_child {evm caller : Evm fork Meter} {message : Message fork}
    {resume : Evm fork Meter → Except EvmError (Evm fork Meter)}
    (hinv : CodeAtNonceOrCode evm) (h : step fork evm = .ok (.child caller message resume))
    (hcaller : KeepsNonceOrCode evm.state caller.state) :
    (BurnStart.child caller message).RunsAtNonceOrCode := by
  have hk := childRelByKind_of_step (child := caller)
    (Mcall := fun message state _ _ _ =>
      message.code.size ≠ 0 → HasNonceOrCode state message.currentTarget)
    (Mcreate := fun message state _ _ _ => ¬HasNonceOrCode state message.currentTarget)
    hinv h hcaller (by unfold ChildRelByKind ChildRel; split <;> exact id)
  unfold ChildRelByKind ChildRel at hk
  unfold BurnStart.child
  split <;> rename_i ht <;> simp only [ht] at hk <;> exact hk

/-- A message that a step sends starts where it runs code only at an account with code or created.

The step must run code only at such an account.

The caller must create only fresh accounts from the frame. -/
theorem runsAtCodeOrCreated_child {evm caller : Evm fork Meter} {message : Message fork}
    {resume : Evm fork Meter → Except EvmError (Evm fork Meter)}
    (hinv : CodeAtCodeOrCreated evm) (h : step fork evm = .ok (.child caller message resume))
    (hcaller : CreatesFresh (fun _ => False) evm.state caller.state) :
    (BurnStart.child caller message).RunsAtCodeOrCreated := by
  unfold BurnStart.child
  split
  · rename_i ht
    exact codeOrCreated_of_step_child hinv h hcaller (by simp [ht])
  · trivial

/-- From Spurious Dragon, the stack keeps at least the refund surplus of the start of the run.

The surplus of the stack is the sum of the counters, less the refund that a write can fill.

From Hegotá, the start must run code only at an account that holds code or was created. -/
theorem RunStack.surplus_le (hfork : .spuriousDragon ≤ fork) {start : BurnStart fork Meter}
    {callers : List (Evm fork Meter)} {reached : Evm fork Meter}
    (h : RunStack fork Meter start callers reached) (hinv : start.RunsAtNonceOrCode)
    (home : .hegota ≤ fork → start.RunsAtCodeOrCreated) :
    start.substate.refundCounter - fillableRefund fork start.message.txEnv start.state ≤
      counterSum callers + refundSurplus reached := by
  induction h with
  | here evm =>
    simp [counterSum, BurnStart.substate, BurnStart.state, BurnStart.message, refundSurplus]
  | next _ hstep _ ih =>
    have r : RefundFrame _ _ := refundFrame_step hinv home hstep
    have hih := ih (hinv.keeps r.1) fun hf => (home hf).of_refundFrame hf r
    have := r.2.2 hinv home
    -- The step keeps the message.
    have hm := r.1.1.2.1
    simp only [refundSurplus, BurnStart.substate, BurnStart.state, BurnStart.message, hm] at *
    omega
  | @childRun evm caller reached message resume callers _ hstep _ ih =>
    obtain ⟨r, -⟩ := refundFrame_step hinv home hstep
    -- The message has the transaction of the frame, and starts from the caller.
    have hrun := ih (runsAtNonceOrCode_child hinv hstep r.1.1.1.1)
      fun hf => runsAtCodeOrCreated_child (home hf) hstep (r.2.1 hf (home hf))
    have hcaller := r.2.2 hinv home
    -- The message starts from the state of the caller, with a counter of zero.
    have hsub : (BurnStart.child caller message).substate.refundCounter = 0 := by
      unfold BurnStart.child
      split <;> rfl
    have henv : message.txEnv = caller.message.txEnv := by
      rw [(env_of_step_eq_child hstep).2, r.1.1.2.1]
    rw [BurnStart.state_child, BurnStart.message_child, hsub, henv] at hrun
    simp only [refundSurplus, counterSum, List.map_cons, List.sum_cons] at hrun hcaller ⊢
    simp only [BurnStart.substate, BurnStart.state, BurnStart.message] at hcaller ⊢
    omega
  | childTail _ hstep run resumed _ ih =>
    -- The caller resumes related to the frame, as the run of its message pays for its clears.
    obtain ⟨rc, rr⟩ := refundFrame_step hinv home hstep
    have ra : RefundFrame _ _ := rr _ _ resumed
      (BurnStart.ends_child (run.refund hfork fun hf =>
        runsAtCodeOrCreated_child (home hf) hstep (rc.2.1 hf (home hf))))
    have hih := ih (hinv.keeps ra.1) fun hf => (home hf).of_refundFrame hf ra
    have := ra.2.2 hinv home
    -- The caller resumes with the message of the frame.
    have hm := ra.1.1.2.1
    simp only [refundSurplus, BurnStart.substate, BurnStart.state, BurnStart.message, hm] at *
    omega
  | body _ _ ih => exact ih hinv home
  | @call message state entry substate entrySubstate meter _ _ entered _ ih =>
    -- The frame of the call starts with the counter of the call, and no more fillable refund.
    have kentry := keepsNonceOrCode_entered entered
    have := ih (fun hs => kentry.2 _ (hinv hs))
      fun hf hs => (home hf hs).of_createsFresh (createsFresh_entered entered) id
    have hsub := (refund_entered entered).2
    have hfill := fillableRefund_entered_le (txEnv := message.txEnv) entered
    simp only [BurnStart.substate, BurnStart.state, BurnStart.message, startFrame] at *
    omega
  | @create message state prepared substate meter _ _ preparation _ ih =>
    -- The account of a creation gets a nonce, and the preparation adds no fillable refund.
    --
    -- An address with no nonce or code has nonce 0, so it is below the greatest nonce.
    have guard : (state.getAccount message.currentTarget).nonce ≠ State.MAX_NONCE := by
      rw [(not_hasNonceOrCode_iff.mp hinv).1]
      decide
    have := ih (fun _ => .inl (nonce_prepareCreation hfork guard preparation))
      fun _ _ => .inr (mem_createdAccounts_prepareCreation preparation)
    have hfill := fillableRefund_prepareCreation_le (txEnv := message.txEnv) hinv preparation
    simp only [BurnStart.substate, BurnStart.state, BurnStart.message] at *
    omega

/-- Before Istanbul, the counters of the stack sum to at least the counter of the start. -/
theorem RunStack.counter_le (hfork : fork < .istanbul) {start : BurnStart fork Meter}
    {callers : List (Evm fork Meter)} {reached : Evm fork Meter}
    (h : RunStack fork Meter start callers reached) :
    start.substate.refundCounter ≤ counterSum callers + reached.substate.refundCounter := by
  induction h with
  | here evm => simp [counterSum, BurnStart.substate]
  | next _ hstep _ ih =>
    have r : CounterLe _ _ := counterLe_step hfork hstep
    simp only [BurnStart.substate] at *
    omega
  | @childRun evm caller reached message resume callers _ hstep _ ih =>
    obtain ⟨r, -⟩ := counterLe_step hfork hstep
    -- The message starts with a counter of zero.
    have hsub : (BurnStart.child caller message).substate.refundCounter = 0 := by
      unfold BurnStart.child
      split <;> rfl
    rw [hsub] at ih
    simp only [counterSum, List.map_cons, List.sum_cons] at ih ⊢
    simp only [BurnStart.substate] at r ⊢
    omega
  | childTail _ hstep run resumed _ ih =>
    have ra : CounterLe _ _ := (counterLe_step hfork hstep).2 _ _ resumed
      (by have := BurnStart.ends_child (run.counter hfork); rwa [childRelByKind_self] at this)
    simp only [BurnStart.substate] at *
    omega
  | body _ _ ih => exact ih
  | call entered _ ih =>
    obtain ⟨-, hsub⟩ := refund_entered entered
    simp only [BurnStart.substate, startFrame] at *
    omega
  | create _ _ ih => exact ih

end EthLib.Execution.Evm

namespace EthLib.Execution.Transactions

open EthLib.Base (Address Fork)
open EthLib.Execution.State (Rebuildable TransactionState)
open EthLib.Execution.Evm
open EthLib.Cryptography.Hash.Keccak (keccak256)

variable {fork : Fork} {Meter : Type} [GasMeter Meter]

/-- The counters of the live frames sum to at least 0 after each step of a transaction message. -/
theorem runStack_refundCounter_nonneg_of_wipesHideZeros [LawfulGasMeter Meter]
    {block : State.BlockState} {chainId : Nat} {message : Message fork}
    {state : TransactionState} {substate : Substate} {auths : List Authorization}
    {paid : Std.ExtTreeSet Address} {first : FirstFrame fork Meter}
    {callers : List (Evm fork Meter)} {reached : Evm fork Meter}
    (apart : .hegota ≤ fork → IndicatorsApart auths state)
    -- The state that the message starts from has the rebuild property on the block state.
    (valid : RebuildState fork block state)
    -- That state has written no word of storage.
    (hw : NoStorageWrite state)
    -- The caller has a positive nonce or holds code.
    (hcaller : HasNonceOrCode state message.caller)
    -- A call runs at its recipient.
    (htarget : ∀ target, message.target = some target → message.currentTarget = target)
    -- The substate starts with a counter of at least zero.
    (hsub : 0 ≤ substate.refundCounter)
    -- The preparation of the first frame succeeds with `first`.
    (h : prepareFirstFrame (Meter := Meter) chainId message state substate auths paid = .ok first)
    -- Each wipe in the state of the first frame hid only zero words of the block state.
    (hwipe : WipesHideZeros block first.state)
    -- The run of the message from `first` reaches the frame `reached`, with `callers` waiting.
    (reach : RunStack fork Meter
      (if message.target = none then .create first.message first.state first.substate first.meter
      else .call first.message first.state first.substate first.meter) callers reached) :
    -- The counters of the waiting callers and of the frame that runs sum to at least 0.
    0 ≤ counterSum callers + reached.substate.refundCounter := by
  have hsub' : 0 ≤ first.substate.refundCounter := by
    rw [refundCounter_prepareFirstFrame h]
    exact hsub
  -- The start of the run has the substate of the first frame.
  have hstart : (if message.target = none then
      BurnStart.create first.message first.state first.substate first.meter
      else .call first.message first.state first.substate first.meter).substate =
        first.substate := by
    split <;> rfl
  by_cases hfork : fork < .istanbul
  · -- Before Istanbul, no write lowers a counter.
    have := reach.counter_le hfork
    rw [hstart] at this
    exact hsub'.trans this
  -- From Istanbul, the first frame has no cleared slot, and the stack keeps its surplus.
  have hsd : .spuriousDragon ≤ fork := Nat.le_trans (by decide) (Nat.not_lt.mp hfork)
  obtain ⟨vfirst, -, hdep, hcode⟩ :=
    prepareFirstFrame_rebuildState apart valid hcaller htarget h
  -- For a transaction, the wipes are at empty authorities that an authorization to address 0 names.
  have hzero : fillableRefund fork first.message.txEnv first.state = 0 :=
    fillableRefund_eq_zero (nonceOrCodeClearedSlots_eq_empty vfirst hwipe (hw.prepareFirstFrame h))
  have hclear := fillableRefund_nonneg reached.message.txEnv reached.state
  have hinv : (if message.target = none then
      BurnStart.create first.message first.state first.substate first.meter
      else .call first.message first.state first.substate first.meter).RunsAtNonceOrCode := by
    split
    · -- A creation goes to an address with no nonce or code.
      rename_i hnone
      obtain ⟨hn, hc⟩ := TransactionState.accountDeployable_eq_true_iff.mp (hdep hnone)
      exact fun h => h.elim (fun h1 => absurd (hn ▸ h1) (by decide)) (fun h2 => h2 hc)
    · rename_i hne
      exact hcode hne
  have hstate : (if message.target = none then
      BurnStart.create first.message first.state first.substate first.meter
      else .call first.message first.state first.substate first.meter).state = first.state := by
    split <;> rfl
  have hmessage : (if message.target = none then
      BurnStart.create first.message first.state first.substate first.meter
      else .call first.message first.state first.substate first.meter).message = first.message := by
    split <;> rfl
  -- A call runs the code of its target, which holds that code, and a creation needs nothing.
  have home : .hegota ≤ fork → (if message.target = none then
      BurnStart.create first.message first.state first.substate first.meter
      else .call first.message first.state first.substate first.meter).RunsAtCodeOrCreated := by
    intro _
    split
    · trivial
    · rename_i hne
      obtain ⟨t, ht⟩ := Option.ne_none_iff_exists'.mp hne
      exact fun hs => .inl (codeHash_prepareFirstFrame (by rw [ht, htarget t ht]) h hs)
  have := reach.surplus_le hsd hinv home
  rw [hstart, hstate, hmessage, hzero] at this
  unfold refundSurplus at this
  omega

/-- The counters of the live frames sum to at least 0 after each step of a transaction message. -/
theorem runStack_refundCounter_nonneg [LawfulGasMeter Meter] {block : State.BlockState}
    {chainId : Nat} {message : Message fork} {state : TransactionState} {substate : Substate}
    {auths : List Authorization} {paid : Std.ExtTreeSet Address} {first : FirstFrame fork Meter}
    {callers : List (Evm fork Meter)} {reached : Evm fork Meter}
    (apart : .hegota ≤ fork → IndicatorsApart auths state)
    -- The state that the message starts from has the rebuild property on the block state.
    (valid : RebuildState fork block state)
    -- The block state can be rebuilt, which 28 mainnet accounts break.
    (empty : Rebuildable block)
    -- The state that the message starts from has written no word of storage.
    (hw : NoStorageWrite state)
    -- The caller has a positive nonce or holds code.
    (hcaller : HasNonceOrCode state message.caller)
    -- A call runs at its recipient.
    (htarget : ∀ target, message.target = some target → message.currentTarget = target)
    -- The substate starts with a counter of at least zero.
    (hsub : 0 ≤ substate.refundCounter)
    -- The preparation of the first frame succeeds with `first`.
    (h : prepareFirstFrame (Meter := Meter) chainId message state substate auths paid = .ok first)
    -- The run of the message from `first` reaches the frame `reached`, with `callers` waiting.
    (reach : RunStack fork Meter
      (if message.target = none then .create first.message first.state first.substate first.meter
      else .call first.message first.state first.substate first.meter) callers reached) :
    -- The counters of the waiting callers and of the frame that runs sum to at least 0.
    0 ≤ counterSum callers + reached.substate.refundCounter :=
  have vfirst := (prepareFirstFrame_rebuildState apart valid hcaller htarget h).1
  runStack_refundCounter_nonneg_of_wipesHideZeros apart valid hw hcaller htarget hsub h
    (vfirst.wipesHideZeros empty) reach

/-- The counters of the live frames sum to at least zero, after each step of a run's message. -/
theorem TransactionRun.runStack_refundCounter_nonneg [LawfulGasMeter Meter]
    {env : BlockEnvironment fork} {block : State.BlockState} {included : Included}
    {tx : Transaction} {out : TransactionOutput} {target : Address} {bought : TransactionState}
    {message : Message fork} {output : CallOutput} {settled : TransactionState}
    {first : FirstFrame fork Meter} {callers : List (Evm fork Meter)} {reached : Evm fork Meter}
    -- Each code read in its block state has its hash.
    (code : ∀ hash code, (TransactionState.ofBlock block).getCode hash = .ok code →
      keccak256 code = hash)
    -- That state holds no delegation indicator at an account with nonce 0.
    (delegations : DelegationsHaveNonce fork (.ofBlock block))
    -- From Hegotá, no code there collides with an indicator of the transaction.
    (apart : .hegota ≤ fork → IndicatorsApart tx.authorizations (.ofBlock block))
    -- No account with nonce 0, no code and balance 0 holds storage there, which mainnet meets.
    (empty : EmptyAccountsHoldNoStorage block)
    -- The nonce of the sender is not the greatest nonce of EIP-2681.
    (guard : ((TransactionState.ofBlock block).getAccount included.sender).nonce ≠ State.MAX_NONCE)
    -- The transaction runs on the block state, with the target, states, message and output named.
    (h : TransactionRun Meter env block included tx out target bought message output settled)
    -- The first frame from `bought`, with the start substate and the authorizations, is `first`.
    (hfirst : prepareFirstFrame (Meter := Meter) env.chainId.toNat
      { message with reservoir := (allocateGas fork tx included.intrinsicGas).reservoir } bought
      (startSubstate fork env.coinbase included.sender target tx) tx.authorizations
      (paidWrites included.sender target tx) = .ok first)
    -- The run of the message from `first` reaches the frame `reached`, with `callers` waiting.
    (reach : RunStack fork Meter
      (if message.target = none then .create first.message first.state first.substate first.meter
      else .call first.message first.state first.substate first.meter) callers reached) :
    -- The counters of the waiting callers and of the frame that runs sum to at least 0.
    0 ≤ counterSum callers + reached.substate.refundCounter := by
  obtain ⟨vb, hw, hcaller, htarget, hsub⟩ := h.refundReady code delegations guard
  exact runStack_refundCounter_nonneg_of_wipesHideZeros
    (message := { message with reservoir := (allocateGas fork tx included.intrinsicGas).reservoir })
    (fun hf => (apart hf).buyGas h.2.1) vb hw hcaller htarget (Int.le_of_eq hsub.symm) hfirst
    (h.wipesHideZeros code delegations apart empty guard hfirst) reach

end EthLib.Execution.Transactions
