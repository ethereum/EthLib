module

public import EthLib.Base.Proofs.MapM
public import EthLib.Execution.Proofs.Evm.Call.MessageCall
public import EthLib.Execution.Proofs.Evm.Call.Run
public import EthLib.Execution.Proofs.Evm.Call.StaticStep

/-!
# Proofs: a message in a frame that must not change the state

A message that is static and is a call changes no storage and no transient storage.

From Byzantium, [EIP-214][e214] adds STATICCALL, and a static call changes the state by touches.

Each touched address goes from no account to the empty account.

[EIP-161][e161] deletes the touched empty accounts.

The only change left is the deletion of accounts that were empty before.

From Paris, [EIP-7523][e7523] allows no empty account, so a call drops the touch.

Every address then stays as it was, up to the records of reads.

[e161]: https://eips.ethereum.org/EIPS/eip-161#specification
[e214]: https://eips.ethereum.org/EIPS/eip-214#specification
[e7523]: https://eips.ethereum.org/EIPS/eip-7523#specification
-/

@[expose] public section

namespace EthLib.Execution.Evm

open EthLib.Base (Address Bytes32 Fork U256 toAddressMasked)
open EthLib.Execution.State (Account EMPTY_ACCOUNT EMPTY_CODE_HASH TransactionState)

variable {fork : Fork} {Meter : Type} [GasMeter Meter]

/-- The check of the code of the account that signed is a static step. -/
theorem staticStep_checkSignerCode {signer : Address} {evm after : Evm fork Meter}
    (h : checkSignerCode signer evm = .ok after) : StaticStep evm after := by
  unfold checkSignerCode at h
  dsimp only at h
  split at h
  · cases h
    exact staticStep_exceptionalHalt _ _
  · rename_i paid hc
    obtain ⟨code, -, h⟩ := Base.bind_ok_iff.mp h
    have step := ((staticStep_accessAddress evm signer).trans
      (StaticStep.of_sameContext (chargeGas_sameContext hc))).trans
      (staticStep_recordAccountRead paid signer)
    split at h
    · cases h
      exact step
    · split at h <;> cases h
      · exact step
      · exact step.trans ⟨.refl _, rfl, rfl, rfl, rfl, rfl, rfl, .refl _, rfl, rfl⟩

/-- A precompile is a static step. -/
theorem staticStep_runPrecompile {address : Nat} {evm after : Evm fork Meter}
    (h : runPrecompile fork address evm = .ok (some after)) : StaticStep evm after := by
  rcases runPrecompile_eq_ok h with ⟨e, rfl⟩ | ⟨gas, output, -, rfl | ⟨signer, -, -, -, hk⟩⟩
  · exact staticStep_exceptionalHalt _ _
  · exact ⟨.refl _, rfl, rfl, rfl, rfl, rfl, rfl, .refl _, rfl, rfl⟩
  · exact (show StaticStep evm { evm with gas := gas, output := output, running := false } from
      ⟨.refl _, rfl, rfl, rfl, rfl, rfl, rfl, .refl _, rfl, rfl⟩).trans
        (staticStep_checkSignerCode hk)

omit [GasMeter Meter] in
/-- The frame that starts a static message is a static frame. -/
theorem StaticFrame.start {state : State.TransactionState} {message : Message fork}
    (h : StaticMessage state message) (substate : Substate) (meter : Meter) :
    StaticFrame (startFrame message state substate meter) :=
  ⟨h.1, rfl, h.2.2.1⟩

omit [GasMeter Meter] in
/-- A message that a state may send, from a state that differs from it only by reads. -/
theorem StaticMessage.of_sameOutside {state state' : State.TransactionState}
    {message : Message fork}
    (so : State.TransactionState.SameOutside [] state state') (h : StaticMessage state message) :
    StaticMessage state' message := by
  have acc : ∀ a, state'.getAccount a = state.getAccount a := fun a => by
    have := (so a (by simp)).1
    simp [State.TransactionState.getAccount, this]
  obtain ⟨m1, m2, m3, m4⟩ := h
  refine ⟨m1, m2, fun nonempty => ?_, fun t v => ?_⟩
  · rw [acc]; exact m3 nonempty
  · obtain ⟨c, hc⟩ := m4 t v
    exact ⟨c, by rw [acc]; exact hc⟩

/-- A change of the state by touches of absent accounts.

The storage and the transient storage of every address stay as they were.

Each touched address had no account, and holds the empty account after. -/
def TouchesOnly (touched : List Address) (before after : TransactionState) : Prop :=
  TransactionState.SameOutside touched before after ∧
    (∀ address key, after.getStorage address key = before.getStorage address key) ∧
    (∀ address key,
      after.getTransientStorage address key = before.getTransientStorage address key) ∧
    ∀ address ∈ touched,
      before.getAccountOptional address = none ∧
        after.getAccountOptional address = some EMPTY_ACCOUNT

omit [GasMeter Meter] in
/-- A state that stays as it was changes by no touch. -/
theorem TouchesOnly.refl (state : TransactionState) : TouchesOnly [] state state :=
  ⟨TransactionState.SameOutside.refl _ _, fun _ _ => rfl, fun _ _ => rfl, by simp⟩

omit [GasMeter Meter] in
/-- A state that differs only by reads changes by no touch. -/
theorem TouchesOnly.of_sameOutside {before after : TransactionState}
    (h : TransactionState.SameOutside [] before after) : TouchesOnly [] before after :=
  ⟨h, fun a k => (h a (by simp)).2.1 k, fun a k => (h a (by simp)).2.2 k, by simp⟩

omit [GasMeter Meter] in
/-- Two changes by touches make one, and a second touch of an address counts once. -/
theorem TouchesOnly.trans {first second : List Address} {a b c : TransactionState}
    (hab : TouchesOnly first a b) (hbc : TouchesOnly second b c) :
    TouchesOnly (first ++ second.filter fun addr => decide (addr ∉ first)) a c := by
  refine ⟨?_, fun addr k => (hbc.2.1 addr k).trans (hab.2.1 addr k),
    fun addr k => (hbc.2.2.1 addr k).trans (hab.2.2.1 addr k), fun addr hmem => ?_⟩
  · intro addr hnot
    have hn1 : addr ∉ first := fun h1 => hnot (List.mem_append_left _ h1)
    have hn2 : addr ∉ second := fun h2 =>
      hnot (List.mem_append_right _ (List.mem_filter.mpr ⟨h2, decide_eq_true hn1⟩))
    obtain ⟨a1, s1, t1⟩ := hab.1 addr hn1
    obtain ⟨a2, s2, t2⟩ := hbc.1 addr hn2
    exact ⟨a2.trans a1, fun k => (s2 k).trans (s1 k), fun k => (t2 k).trans (t1 k)⟩
  · rcases List.mem_append.mp hmem with h1 | hex
    · obtain ⟨hanone, hbsome⟩ := hab.2.2.2 addr h1
      by_cases h2 : addr ∈ second
      · obtain ⟨hbnone, -⟩ := hbc.2.2.2 addr h2
        simp [hbnone] at hbsome
      · exact ⟨hanone, (hbc.1 addr h2).1.trans hbsome⟩
    · obtain ⟨h2, hdec⟩ := List.mem_filter.mp hex
      have hn1 : addr ∉ first := of_decide_eq_true hdec
      obtain ⟨hbnone, hcsome⟩ := hbc.2.2.2 addr h2
      exact ⟨(hab.1 addr hn1).1.symm.trans hbnone, hcsome⟩

omit [GasMeter Meter] in
/-- A change by touches keeps every account, as the empty account is the absent one. -/
theorem TouchesOnly.getAccount_eq {touched : List Address} {before after : TransactionState}
    (h : TouchesOnly touched before after) (address : Address) :
    after.getAccount address = before.getAccount address := by
  by_cases hmem : address ∈ touched
  · obtain ⟨hnone, hsome⟩ := h.2.2.2 address hmem
    simp [TransactionState.getAccount, hnone, hsome]
  · simp [TransactionState.getAccount, (h.1 address hmem).1]

omit [GasMeter Meter] in
/-- A touch of an address changes the state only when the address had no account. -/
theorem touchesOnly_touchAccount (state : TransactionState) (address : Address) :
    TouchesOnly (if state.accountExists address then [] else [address]) state
      (state.touchAccount address) := by
  unfold TransactionState.touchAccount
  split
  · exact TouchesOnly.refl state
  · rename_i hnot
    have hnone : state.getAccountOptional address = none := by
      simpa [TransactionState.accountExists, Option.isSome_iff_ne_none] using hnot
    refine ⟨?_, ?_, fun _ _ => rfl, ?_⟩
    · intro other hmem
      have hne : other ≠ address := by simpa using hmem
      exact ⟨TransactionState.getAccountOptional_setAccount_of_ne _ _ hne,
        fun _ => by simp, fun _ => rfl⟩
    · intro _ _
      simp
    · intro other hmem
      simp only [List.mem_singleton] at hmem
      subst hmem
      exact ⟨hnone, TransactionState.getAccountOptional_setAccount_self _ _ _⟩

omit [GasMeter Meter] in
/-- The state at the start of a message changes by the touch of its target, before Paris.

From Paris, it changes by no touch. -/
theorem touchesOnly_startState (message : Message fork) (state : TransactionState) :
    ∃ touched, TouchesOnly touched state (startState fork message state) ∧
      (startState fork message state).blockState = state.blockState ∧
      ∀ address ∈ touched, fork < .paris ∧ address = message.currentTarget := by
  rcases startState_cases message state with ⟨hlt, hs⟩ | ⟨-, hs⟩ <;> rw [hs]
  · -- Before Paris, a call touches its target, which gives an absent target the empty account.
    refine ⟨_, touchesOnly_touchAccount state message.currentTarget,
      TransactionState.blockState_touchAccount state message.currentTarget, ?_⟩
    intro address hmem
    split at hmem
    · cases hmem
    · simp only [List.mem_singleton] at hmem
      exact ⟨hlt, hmem⟩
  · exact ⟨[], TouchesOnly.refl state, rfl, by simp⟩

omit [GasMeter Meter] in
/-- A message that a state may send, from a state that differs from it by touches. -/
theorem StaticMessage.of_touchesOnly {touched : List Address} {before after : TransactionState}
    {message : Message fork} (h : TouchesOnly touched before after)
    (hmsg : StaticMessage before message) : StaticMessage after message := by
  obtain ⟨m1, m2, m3, m4⟩ := hmsg
  refine ⟨m1, m2, fun nonempty => ?_, fun t v => ?_⟩
  · rw [h.getAccount_eq]
    exact m3 nonempty
  · obtain ⟨c, hc⟩ := m4 t v
    exact ⟨c, by rw [h.getAccount_eq]; exact hc⟩

/-! ## Touches of absent accounts -/

/-- The second set holds every address of the first. -/
def TouchedSubset (a b : Std.ExtTreeSet Address) : Prop :=
  ∀ address, address ∈ a → address ∈ b

omit [GasMeter Meter] in
/-- A set holds every address of itself. -/
theorem TouchedSubset.refl (s : Std.ExtTreeSet Address) : TouchedSubset s s :=
  fun _ h => h

omit [GasMeter Meter] in
/-- A subset of a subset is a subset. -/
theorem TouchedSubset.trans {a b c : Std.ExtTreeSet Address}
    (hab : TouchedSubset a b) (hbc : TouchedSubset b c) : TouchedSubset a c :=
  fun addr h => hbc addr (hab addr h)

/-- A step of a static frame that changes the state by touches.

The step keeps the message, the code and the block.

It keeps every touched account of the first frame.

From Spurious Dragon, it records each new touch. -/
structure StaticTouchStep (touched : List Address) (before after : Evm fork Meter) : Prop where
  /-- The state changes by the touches. -/
  state : TouchesOnly touched before.state after.state
  /-- The step keeps the message. -/
  message : after.message = before.message
  /-- The step keeps the code. -/
  code : after.code = before.code
  /-- The step keeps the block state. -/
  blockState : after.state.blockState = before.state.blockState
  /-- The step keeps the touched accounts of the first frame. -/
  substate : TouchedSubset before.substate.touchedAccounts after.substate.touchedAccounts
  /-- Each touch happens before Paris, and from Spurious Dragon it is recorded. -/
  recorded : ∀ address ∈ touched,
    fork < .paris ∧ (.spuriousDragon ≤ fork → address ∈ after.substate.touchedAccounts)

omit [GasMeter Meter] in
/-- A frame is a static touch step from itself, with no touch. -/
theorem StaticTouchStep.refl (evm : Evm fork Meter) : StaticTouchStep [] evm evm :=
  ⟨TouchesOnly.refl _, rfl, rfl, rfl, TouchedSubset.refl _, by simp⟩

omit [GasMeter Meter] in
/-- Two static touch steps make one, and a second touch of an address counts once. -/
theorem StaticTouchStep.trans {t1 t2 : List Address} {a b c : Evm fork Meter}
    (hab : StaticTouchStep t1 a b) (hbc : StaticTouchStep t2 b c) :
    StaticTouchStep (t1 ++ t2.filter fun addr => decide (addr ∉ t1)) a c := by
  refine ⟨TouchesOnly.trans hab.state hbc.state, hbc.message.trans hab.message,
    hbc.code.trans hab.code, hbc.blockState.trans hab.blockState,
    hab.substate.trans hbc.substate, fun addr hmem => ?_⟩
  rcases List.mem_append.mp hmem with h1 | hex
  · obtain ⟨hlt, hrec⟩ := hab.recorded addr h1
    exact ⟨hlt, fun hsd => hbc.substate addr (hrec hsd)⟩
  · exact hbc.recorded addr (List.mem_filter.mp hex).1

omit [GasMeter Meter] in
/-- A step that keeps the whole context is a static touch step, with no touch. -/
theorem StaticTouchStep.of_sameContext {a b : Evm fork Meter} (h : SameContext a b) :
    StaticTouchStep [] a b :=
  ⟨by rw [h.state]; exact TouchesOnly.refl _, h.message, h.code, by rw [h.state],
    fun addr ha => by rw [h.substate]; exact ha, by simp⟩

omit [GasMeter Meter] in
/-- A static step is a static touch step, with no touch. -/
theorem StaticTouchStep.of_staticStep {a b : Evm fork Meter} (h : StaticStep a b) :
    StaticTouchStep [] a b :=
  ⟨TouchesOnly.of_sameOutside h.state, h.message, h.code, h.blockState,
    fun addr ha => by rw [h.touched]; exact ha, by simp⟩

omit [GasMeter Meter] in
/-- A static step before a static touch step keeps its touches. -/
theorem StaticStep.trans_touchStep {touched : List Address} {a b c : Evm fork Meter}
    (hab : StaticStep a b) (hbc : StaticTouchStep touched b c) : StaticTouchStep touched a c := by
  have h := (StaticTouchStep.of_staticStep hab).trans hbc
  rwa [List.nil_append, List.filter_eq_self.mpr (by simp)] at h

omit [GasMeter Meter] in
/-- The touched accounts of a frame stay touched when a failed child ends. -/
theorem subset_touchedOnError (caller child : Evm fork Meter) :
    TouchedSubset caller.substate.touchedAccounts (touchedOnError fork caller child) := by
  intro address h
  unfold touchedOnError
  split
  · exact Std.ExtTreeSet.mem_insert.mpr (Or.inr h)
  · exact h

omit [GasMeter Meter] in
/-- The touched accounts after a child succeeds hold those of the caller and of the child.

From Spurious Dragon before Paris, they also hold the target of the child when that is empty. -/
theorem mem_touchedOnSuccess (caller child : Evm fork Meter) {address : Address}
    (h : address ∈ caller.substate.touchedAccounts ∨
      (.spuriousDragon ≤ fork ∧ fork < .paris ∧
        (address ∈ child.substate.touchedAccounts ∨
          (child.state.accountExistsAndIsEmpty child.message.currentTarget = true ∧
            address = child.message.currentTarget)))) :
    address ∈ touchedOnSuccess fork caller child := by
  unfold touchedOnSuccess
  split
  · rename_i hfork
    rcases h with hc | ⟨-, -, hchild | ⟨hempty, rfl⟩⟩
    · split
      · exact Std.ExtTreeSet.mem_insert.mpr
          (Or.inr (Std.ExtTreeSet.mem_insertMany_list.mpr (Or.inl hc)))
      · exact Std.ExtTreeSet.mem_insertMany_list.mpr (Or.inl hc)
    · have hm : child.substate.touchedAccounts.toList.contains address = true :=
        List.contains_iff_mem.mpr (Std.ExtTreeSet.mem_toList.mpr hchild)
      split
      · exact Std.ExtTreeSet.mem_insert.mpr
          (Or.inr (Std.ExtTreeSet.mem_insertMany_list.mpr (Or.inr hm)))
      · exact Std.ExtTreeSet.mem_insertMany_list.mpr (Or.inr hm)
    · simp [hempty, Std.ExtTreeSet.mem_insert]
  · rename_i hfork
    rcases h with hc | ⟨h1, h2, -⟩
    · exact hc
    · exact absurd ⟨h1, h2⟩ hfork

/-- The touched accounts of a caller stay touched after its child ends. -/
theorem subset_incorporateChild (caller child : Evm fork Meter) :
    TouchedSubset caller.substate.touchedAccounts
      (incorporateChild fork caller child).substate.touchedAccounts := by
  intro address h
  unfold incorporateChild
  split
  · exact mem_touchedOnSuccess caller child (Or.inl h)
  · exact subset_touchedOnError caller child address h

omit [GasMeter Meter] in
/-- An account exists and is empty if and only if its optional account is the empty account. -/
theorem accountExistsAndIsEmpty_iff_eq_some (state : TransactionState) (address : Address) :
    state.accountExistsAndIsEmpty address = true ↔
      state.getAccountOptional address = some EMPTY_ACCOUNT := by
  unfold TransactionState.accountExistsAndIsEmpty
  cases h : state.getAccountOptional address with
  | none => simp
  | some acc =>
    cases acc
    simp [EMPTY_ACCOUNT, Bool.and_eq_true, decide_eq_true_eq, and_assoc, and_comm]

/-- A caller that resumes after a static child changes by the touches of that child. -/
theorem staticTouchStep_resumeCall {caller child after : Evm fork Meter} {touched : List Address}
    -- The state gas of a new account, and the output range in memory of the caller.
    {newAccount : Nat} {outputStart outputSize : U256}
    -- The caller resumes after the child and gives the frame `after`.
    (h : resumeCall fork caller newAccount outputStart outputSize child = .ok after)
    -- The state of the child differs from that of the caller only by touches of `touched`.
    (kept : TouchesOnly touched caller.state child.state)
    -- The child keeps the block state of the caller.
    (sameBlockState : child.state.blockState = caller.state.blockState)
    -- For a touched address, the child ends without error and the fork is before Paris.
    (hrec : ∀ address ∈ touched, child.error = none ∧ fork < .paris ∧
      -- From Spurious Dragon the child records it as touched, or it is the account of the child.
      ((.spuriousDragon ≤ fork → address ∈ child.substate.touchedAccounts) ∨
        address = child.message.currentTarget)) :
    -- The caller and `after` are related by a static touch step of `touched`.
    StaticTouchStep touched caller after := by
  obtain ⟨e, h1, h⟩ := Base.bind_ok_iff.mp h
  cases h
  have hp := pushWord_sameContext h1
  have hs : e.state = child.state := by
    rw [hp.state]; split <;> simp [state_incorporateChild, refillStateGas]
  have hm : e.message = caller.message := by
    rw [hp.message]; split <;> simp [message_incorporateChild, refillStateGas]
  have hc : e.code = caller.code := by
    rw [hp.code]; split <;> simp [code_incorporateChild, refillStateGas]
  have htouch : e.substate.touchedAccounts =
      (incorporateChild fork caller child).substate.touchedAccounts := by
    rw [hp.substate]; split <;> rfl
  refine ⟨?_, hm, hc, ?_, ?_, ?_⟩
  · show TouchesOnly touched caller.state e.state
    rw [hs]; exact kept
  · show e.state.blockState = caller.state.blockState
    rw [hs]; exact sameBlockState
  · intro address ha
    show address ∈ e.substate.touchedAccounts
    rw [htouch]
    exact subset_incorporateChild caller child address ha
  · intro address ha
    obtain ⟨herr, hlt, hmem⟩ := hrec address ha
    refine ⟨hlt, fun hsd => ?_⟩
    show address ∈ e.substate.touchedAccounts
    rw [htouch, incorporateChild_eq]
    simp only [herr, Option.isNone_none, ↓reduceIte]
    refine mem_touchedOnSuccess caller child (Or.inr ⟨hsd, hlt, ?_⟩)
    rcases hmem with hsub | rfl
    · exact Or.inl (hsub hsd)
    · right
      exact ⟨(accountExistsAndIsEmpty_iff_eq_some child.state _).mpr (kept.2.2.2 _ ha).2, rfl⟩

omit [GasMeter Meter] in
/-- A static touch step from a static frame ends in a static frame. -/
theorem StaticFrame.of_touchStep {touched : List Address} {a b : Evm fork Meter}
    (h : StaticTouchStep touched a b) (f : StaticFrame a) : StaticFrame b := by
  obtain ⟨hs, hc, hh⟩ := f
  refine ⟨by rw [h.message]; exact hs, by rw [h.code, h.message]; exact hc, ?_⟩
  intro nonempty
  rw [h.message] at nonempty ⊢
  rw [h.state.getAccount_eq]
  exact hh nonempty

/-- The child of a step of a static frame, when calls may touch accounts.

The child runs in the transaction of the frame, so it sees the same frame transaction or none. -/
def StaticTouchChild (evm caller : Evm fork Meter) (message : Message fork)
    (resume : Evm fork Meter → Except EvmError (Evm fork Meter)) : Prop :=
  StaticStep evm caller ∧ StaticMessage caller.state message ∧
    message.txEnv.frame = evm.message.txEnv.frame ∧
    ∀ touched child after, resume child = .ok after → TouchesOnly touched caller.state child.state →
      child.state.blockState = caller.state.blockState →
      (∀ address ∈ touched, child.error = none ∧ fork < .paris ∧
        ((.spuriousDragon ≤ fork → address ∈ child.substate.touchedAccounts) ∨
          address = child.message.currentTarget)) →
      StaticTouchStep touched evm after

/-- What a step of a static frame gives when calls may touch accounts. -/
def StaticTouchResult (evm : Evm fork Meter) : StepResult fork Meter → Prop
  | .next after => StaticStep evm after
  | .child caller message resume => StaticTouchChild evm caller message resume

omit [GasMeter Meter] in
/-- A frame reached by a static step gives the same result. -/
theorem StaticTouchResult.lift {evm evm' : Evm fork Meter} {result : StepResult fork Meter}
    (h : StaticStep evm evm') (r : StaticTouchResult evm' result) :
    StaticTouchResult evm result := by
  cases result with
  | next after => exact h.trans r
  | child caller message resume =>
    obtain ⟨c, m, f, m4⟩ := r
    refine ⟨h.trans c, m, by rw [f, h.message],
      fun touched child after hres kept sameBlockState hrec =>
        h.trans_touchStep (m4 touched child after hres kept sameBlockState hrec)⟩

/-- A call that has paid gives a step that keeps state, or a static touch child. -/
theorem staticTouchResult_genericCall {evm : Evm fork Meter} {message : Message fork}
    {newAccount : Nat} {outputStart outputSize : U256} {result : StepResult fork Meter}
    (hmsg : StaticMessage evm.state message)
    (hframe : message.txEnv.frame = evm.message.txEnv.frame)
    (h : genericCall evm message newAccount outputStart outputSize = .ok result) :
    StaticTouchResult evm result := by
  unfold genericCall at h
  split at h
  · cases hs : skipCall (refillStateGas evm newAccount)
        message.gas message.reservoir with
    | error e => simp [hs, Functor.map, Except.map] at h
    | ok after =>
      simp only [hs, Functor.map, Except.map, Except.ok.injEq] at h
      subst h
      exact (⟨.refl _, rfl, rfl, rfl, rfl, rfl, rfl, .refl _, rfl, rfl⟩ : StaticStep evm
        (refillStateGas evm newAccount)).trans
        (staticStep_skipCall hs)
  · cases h
    refine ⟨⟨.refl _, rfl, rfl, rfl, rfl, rfl, rfl, .refl _, rfl, rfl⟩, hmsg, hframe, ?_⟩
    intro touched child after hres kept sameBlockState hrec
    have pre : StaticStep evm evm :=
      ⟨.refl _, rfl, rfl, rfl, rfl, rfl, rfl, .refl _, rfl, rfl⟩
    exact pre.trans_touchStep (staticTouchStep_resumeCall hres kept sameBlockState hrec)

/-- A paid call in a static frame gives a static step, or a static touch child. -/
theorem staticTouchResult_finishCall {kind : CallKind} {call : CallOperands} {callee : Callee}
    -- The gas granted, the state gas of a new account, the growth of memory, the frame, the result.
    {subCall newAccount expandBy : Nat} {evm : Evm fork Meter} {result : StepResult fork Meter}
    -- The frame is static.
    (static : evm.message.isStatic = true)
    -- A kind of call that sends no value has a value of 0.
    (hv : kind.sendsValue = false → call.value = 0)
    -- The frame holds code at its own account.
    (self : (evm.state.getAccount evm.message.currentTarget).codeHash ≠ EMPTY_CODE_HASH)
    -- When the callee has code, the account called holds code.
    (hcallee : callee.code.size ≠ 0 →
      (evm.state.getAccount call.address).codeHash ≠ EMPTY_CODE_HASH)
    -- The paid call finishes with the result `result`.
    (h : finishCall kind call callee subCall newAccount expandBy evm = .ok result) :
    -- The result is a static step, or a static touch child, of the frame.
    StaticTouchResult evm result := by
  unfold finishCall finishCallUsing at h
  split at h
  · cases h
  rename_i hnot
  dsimp only at h
  have pre : StaticStep evm (callerFrame evm expandBy) :=
    ⟨.recordAccountRead _ _, rfl, rfl, rfl, rfl, rfl, rfl, .refl _, rfl, rfl⟩
  split at h
  · cases hs : skipCall (refillStateGas (callerFrame evm expandBy) newAccount) subCall
        (GasMeter.reservoir evm.gas) with
    | error e => simp [hs, Functor.map, Except.map] at h
    | ok after =>
      simp only [hs, Functor.map, Except.map, Except.ok.injEq] at h
      subst h
      have refill : StaticStep (callerFrame evm expandBy)
          (refillStateGas (callerFrame evm expandBy) newAccount) :=
        ⟨.refl _, rfl, rfl, rfl, rfl, rfl, rfl, .refl _, rfl, rfl⟩
      exact (pre.trans refill).trans (staticStep_skipCall hs)
  · refine StaticTouchResult.lift pre (staticTouchResult_genericCall ?_ (by simp [callerFrame]) h)
    have hcall : kind = .call → call.value = 0 := by
      intro hk
      exact Decidable.byContradiction fun hne => hnot ⟨hk, static, hne⟩
    refine ⟨?_, rfl, ?_, ?_⟩
    · simp only [isStatic_callMessage, Bool.or_eq_true, beq_iff_eq]
      exact Or.inr static
    · intro nonempty
      cases kind
      · exact hcallee nonempty
      · exact self
      · exact self
      · exact hcallee nonempty
    · intro htransfer hvalue
      cases kind
      · exact absurd (hcall rfl) (by simpa using hvalue)
      · exact ⟨rfl, self⟩
      · simp at htransfer
      · exact absurd (hv rfl) (by simpa using hvalue)

/-- Each call in a static frame gives a step that keeps state, or a static touch child. -/
theorem staticTouchResult_callStep {kind : CallKind} {evm : Evm fork Meter}
    {result : StepResult fork Meter} (static : evm.message.isStatic = true)
    (self : (evm.state.getAccount evm.message.currentTarget).codeHash ≠ EMPTY_CODE_HASH)
    (h : callStep kind evm = .ok result) : StaticTouchResult evm result := by
  rw [callStep_eq] at h
  obtain ⟨⟨call, e1⟩, h1, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨c1, hv⟩ := staticStep_popCallOperands h1
  dsimp only at h
  split at h
  · simp only [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
    cases h
  -- A pure context fails a call to an impure callee.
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
      have s5 : StaticStep evm e5 := s4.trans (staticStep_payCall h5)
      refine StaticTouchResult.lift s5
        (staticTouchResult_finishCall (by rw [s5.message]; exact static) hv ?_ ?_ h)
      · rw [getAccount_of_staticStep s5, s5.message]
        exact self
      · intro nonempty
        have := accessDelegation_codeHash_ne h4 nonempty
        rw [getAccount_of_staticStep ((staticStep_accessDelegation h4).trans
          (staticStep_payCall h5)) call.address]
        exact this
    · exact s4.trans (staticStep_exceptionalHalt _ _)
  · exact s3.trans (staticStep_exceptionalHalt _ _)

/-- Each instruction that may send a message gives a static step or a static touch child. -/
theorem staticTouchResult_messageInstruction {op : Op}
    {run : Evm fork Meter → Except EvmError (StepResult fork Meter)} {evm : Evm fork Meter}
    {result : StepResult fork Meter} (hrun : messageInstruction fork op = some run)
    (static : evm.message.isStatic = true)
    (self : (evm.state.getAccount evm.message.currentTarget).codeHash ≠ EMPTY_CODE_HASH)
    (h : run evm = .ok result) : StaticTouchResult evm result := by
  rcases messageInstruction_eq_some hrun with ⟨_, rfl⟩ | ⟨_, rfl⟩
  · exact staticTouchResult_callStep static self h
  · exact absurd h (createStep_ne_ok_of_isStatic static)

/-- A step of a static frame gives a static step, or a static touch child. -/
theorem staticTouchResult_step {evm : Evm fork Meter} {result : StepResult fork Meter}
    (static : evm.message.isStatic = true) (hcode : evm.code = evm.message.code)
    (hhold : StaticCode evm.state evm.message)
    (hp : fork < .hegota ∨ NoPayment evm.message.txEnv)
    (h : step fork evm = .ok result) :
    StaticTouchResult evm result := by
  unfold step stepWith at h
  dsimp (config := { zeta := false }) only [id] at h
  split at h
  · rename_i hlt
    dsimp only at h
    split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · rename_i hop
          cases hr : ‹Evm fork Meter → Except EvmError (Evm fork Meter)› evm with
          | error => simp [hr, Functor.map, Except.map] at h
          | ok after =>
            simp only [hr, Functor.map, Except.map, Except.ok.injEq] at h
            subst h
            exact staticStep_instruction_of_isStatic hop static hp hr
        · split at h
          · rename_i hcall
            refine staticTouchResult_messageInstruction hcall static (hhold ?_) h
            rw [← hcode]
            omega
          · cases h
  · simp only [stopStep, Functor.map, Except.map, Except.ok.injEq] at h
    subst h
    exact StaticStep.of_sameContext (controlFlowStep_sameContext (op := .stop) rfl rfl)

section TouchLoop

variable {step : Evm fork Meter → Except EvmError (StepResult fork Meter)}
  {decreases : ∀ {evm result}, evm.running = true → step evm = .ok result →
    result.Decreases evm}
  {bound : Nat} {runChild : MessageRunner fork Meter bound}

/-- A whole run of a static frame is a static touch step.

The step must give static steps and static touch children from a static frame.

The runner must end each static child with a state that differs from its caller's by touches.

The frame of the transaction must satisfy `P`, which the run and its messages keep.

The step and the runner may assume it. -/
theorem staticTouchStep_runFrame [LawfulGasMeter Meter] {P : Option FrameView → Prop}
    -- From a static frame, a step that goes on in the frame must be a static step.
    (next : ∀ {evm after : Evm fork Meter}, StaticFrame evm →
      P evm.message.txEnv.frame →
      step evm = .ok (.next after) → StaticStep evm after)
    -- From a static frame, a step that sends a message must give a static touch child.
    (child : ∀ {evm caller : Evm fork Meter} {message : Message fork}
      {resume : Evm fork Meter → Except EvmError (Evm fork Meter)}, StaticFrame evm →
      P evm.message.txEnv.frame →
      step evm = .ok (.child caller message resume) →
      StaticTouchChild evm caller message resume)
    -- Each static message of a static caller that the runner ends in a frame `c` meets the rest.
    (runs : ∀ {caller : Evm fork Meter} {message : Message fork} {lt : message.gas < bound}
      {c : Evm fork Meter} {used : GasMeter.gasHeld c.gas ≤ message.gas},
      StaticMessage caller.state message → P message.txEnv.frame →
      runChild caller message lt = .ok ⟨c, used⟩ →
      -- The state of `c` must differ from that of the caller only by touches of `touched`.
      ∃ touched, TouchesOnly touched caller.state c.state ∧
        -- The frame `c` must keep the block state of the caller.
        c.state.blockState = caller.state.blockState ∧
        -- For a touched address, `c` must end without error and the fork must be before Paris.
        ∀ address ∈ touched, c.error = none ∧ fork < .paris ∧
          -- From Spurious Dragon `c` must record it as touched, or it must be the account of `c`.
          ((.spuriousDragon ≤ fork → address ∈ c.substate.touchedAccounts) ∨
            address = c.message.currentTarget))
    -- The frame, whose gas is within the bound of the runner, and the frame at the end of its run.
    {evm after : Evm fork Meter} {within : GasMeter.gasHeld evm.gas ≤ bound}
    -- The frame is a static frame.
    (hf : StaticFrame evm) (hp : P evm.message.txEnv.frame)
    -- The run of the frame ends in `after`.
    (h : runFrame step decreases bound runChild evm within = .ok after) :
    -- The frame and `after` are related by a static touch step of some list of addresses.
    ∃ touched, StaticTouchStep touched evm after := by
  refine rel_runFrame (R := fun a b => ∃ touched, StaticTouchStep touched a b)
    (C := fun caller message c => StaticMessage caller.state message →
      P message.txEnv.frame →
      ∃ touched, TouchesOnly touched caller.state c.state ∧
        c.state.blockState = caller.state.blockState ∧
        ∀ address ∈ touched, c.error = none ∧ fork < .paris ∧
          ((.spuriousDragon ≤ fork → address ∈ c.substate.touchedAccounts) ∨
            address = c.message.currentTarget))
    (Inv := fun e => StaticFrame e ∧ P e.message.txEnv.frame)
    (fun _ => ⟨[], StaticTouchStep.refl _⟩)
    (fun ⟨_, hab⟩ ⟨_, hbc⟩ => ⟨_, hab.trans hbc⟩)
    (fun hf ⟨_, hab⟩ => ⟨StaticFrame.of_touchStep hab hf.1, by rw [hab.message]; exact hf.2⟩)
    (fun _ _ _ => ⟨[], .of_staticStep (staticStep_exceptionalHalt _ _)⟩) ?_
    (fun _ _ _ _ _ hrun hmsg hp' => runs hmsg hp' hrun) ⟨hf, hp⟩ h
  intro evm' result hf' _ hstep
  cases result with
  | next after' => exact ⟨[], .of_staticStep (next hf'.1 hf'.2 hstep)⟩
  | child caller message resume =>
    obtain ⟨c0, hmsg, hframe, hres⟩ := child hf'.1 hf'.2 hstep
    refine ⟨⟨[], .of_staticStep c0⟩, fun c after' hresumed hc => ?_⟩
    obtain ⟨tc, kept, sameBlockState, hrec⟩ := hc hmsg (hframe ▸ hf'.2)
    exact ⟨_, hres tc c after' hresumed kept sameBlockState hrec⟩

end TouchLoop

/-- A static message changes the state by touches, and keeps the block state and the message.

It is the induction on the gas of the message behind the theorems below. -/
theorem processMessage_touchesOnly_static [LawfulGasMeter Meter] :
    -- A gas `n`, a message, a state, a substate, and a meter that holds at most the message gas.
    ∀ (n : Nat) (message : Message fork) (state : TransactionState) (substate : Substate)
      (meter : Meter) (held : GasMeter.gasHeld meter ≤ message.gas),
      -- The message has gas `n` and is a static message of the state.
      message.gas = n → StaticMessage state message → fork < .hegota ∨ NoPayment message.txEnv →
      -- The message runs to the frame `ended`.
      ∀ ended, processMessage fork message state substate meter held = .ok ended →
      -- The state of `ended` differs from the state only by touches of `touched`.
      ∃ touched, TouchesOnly touched state ended.val.state ∧
        -- The frame `ended` keeps the block state.
        ended.val.state.blockState = state.blockState ∧
        -- The frame `ended` keeps the message.
        ended.val.message = message ∧
        -- For a touched address, `ended` ends without error and the fork is before Paris.
        ∀ address ∈ touched, ended.val.error = none ∧ fork < .paris ∧
          -- From Spurious Dragon the frame records it as touched, or the message runs at it.
          ((.spuriousDragon ≤ fork → address ∈ ended.val.substate.touchedAccounts) ∨
            address = message.currentTarget) := by
  intro n
  -- Each statement holds whatever the code of the message does, however deep its calls.
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro message state substate meter held hn hmsg hp ended h
    rw [processMessage_unfold] at h
    obtain ⟨ended0, hdo, rolled⟩ := Base.map_ok_iff.mp h
    obtain ⟨t0, ht0, hpar0, hrec0⟩ := touchesOnly_startState message state
    have hmsg0 : StaticMessage (startState fork message state) message :=
      StaticMessage.of_touchesOnly ht0 hmsg
    have stepCore : ∀ {state1 : TransactionState} {substate1 : Substate} {t2 : List Address},
        TouchesOnly t0 state state1 → state1.blockState = state.blockState →
        StaticTouchStep t2 (startFrame message state1 substate1 meter) ended0.val →
        ∃ t, TouchesOnly t state ended0.val.state ∧ ended0.val.state.blockState = state.blockState ∧
          ended0.val.message = message ∧
          ∀ address ∈ t, fork < .paris ∧
            ((.spuriousDragon ≤ fork → address ∈ ended0.val.substate.touchedAccounts) ∨
              address = message.currentTarget) := by
      intro state1 substate1 t2 h1 hp1 ht2
      refine ⟨_, h1.trans ht2.state, ht2.blockState.trans hp1, ht2.message, ?_⟩
      intro address hmem
      rcases List.mem_append.mp hmem with hm0 | hm2
      · obtain ⟨hlt, htarget⟩ := hrec0 address hm0
        exact ⟨hlt, Or.inr htarget⟩
      · obtain ⟨hlt, hsub⟩ := ht2.recorded address (List.mem_filter.mp hm2).1
        exact ⟨hlt, Or.inl hsub⟩
    have core : ∃ t, TouchesOnly t state ended0.val.state ∧
        ended0.val.state.blockState = state.blockState ∧ ended0.val.message = message ∧
        ∀ address ∈ t, fork < .paris ∧
          ((.spuriousDragon ≤ fork → address ∈ ended0.val.substate.touchedAccounts) ∨
            address = message.currentTarget) := by
      dsimp only at hdo
      split at hdo
      all_goals obtain ⟨state1, hm, hdo⟩ := Base.bind_ok_iff.mp hdo
      all_goals
        have hS1 : TouchesOnly t0 state state1 ∧
            state1.blockState = state.blockState ∧ StaticMessage state1 message := by
          first
          | (have ht := ‹message.shouldTransferValue = true ∧ message.value ≠ 0›
             have hm' := Base.mapError_ok_iff.mp hm
             obtain ⟨hcaller, hcode⟩ := hmsg0.2.2.2 ht.1 ht.2
             rw [hcaller] at hm'
             have so := TransactionState.sameOutside_moveEther_self hcode hm'
             have kto := TouchesOnly.of_sameOutside so
             have comb := ht0.trans kto
             simp only [List.filter_nil, List.append_nil] at comb
             exact ⟨comb, (TransactionState.blockState_moveEther hm').trans hpar0,
               StaticMessage.of_sameOutside so hmsg0⟩)
          | (cases hm
             exact ⟨ht0, hpar0, hmsg0⟩)
      all_goals
        obtain ⟨h1, hp1, hmsg1⟩ := hS1
        -- A protocol verifier stops or halts the frame, which keeps the state.
        rcases hvf : message.codeAddress.filter (isProtocolVerifier fork) with _ | verifier
        rotate_left
        · simp only [hvf] at hdo
          split at hdo
          · cases hdo
            exact stepCore h1 hp1
              (.of_staticStep ⟨.refl _, rfl, rfl, rfl, rfl, rfl, rfl, .refl _, rfl, rfl⟩)
          · cases hdo
            exact stepCore h1 hp1 (.of_staticStep (staticStep_exceptionalHalt _ _))
        simp only [hvf] at hdo
        rcases hpa : precompileAddress fork message with _ | addr
        · simp only [hpa] at hdo
          split at hdo
          · cases hdo
          · rename_i after hrun
            cases hdo
            obtain ⟨t2, ht2⟩ := staticTouchStep_runFrame
              (P := fun frame => fork < .hegota ∨ NoPaymentFrame frame)
              (hf := StaticFrame.start hmsg1 _ _) (hp := hp) (h := hrun)
              (fun {evm' after'} hf' hp' hstep =>
                staticTouchResult_step hf'.1 hf'.2.1 hf'.2.2 hp' hstep)
              (fun {evm' caller' message' resume'} hf' hp' hstep =>
                staticTouchResult_step hf'.1 hf'.2.1 hf'.2.2 hp' hstep)
              (by
                intro caller' message' lt c used hm hp' hrun'
                split at hrun'
                · obtain ⟨tc, htc, hpc, hmc, hrecc⟩ :=
                    ih message'.gas (by omega) message' caller'.state _ _ _ rfl hm hp'
                      ⟨c, used⟩ hrun'
                  refine ⟨tc, htc, hpc, fun addr ha => ?_⟩
                  obtain ⟨herr, hlt, hmem⟩ := hrecc addr ha
                  exact ⟨herr, hlt, by rwa [hmc]⟩
                · have := hm.2.1
                  simp_all)
            exact stepCore h1 hp1 ht2
        · simp only [hpa] at hdo
          split at hdo
          · cases hdo
            exact stepCore h1 hp1
              (.of_staticStep ⟨.refl _, rfl, rfl, rfl, rfl, rfl, rfl, .refl _, rfl, rfl⟩)
          · split at hdo
            · rename_i after hrp
              cases hdo
              exact stepCore h1 hp1 (.of_staticStep (staticStep_runPrecompile hrp))
            · cases hdo
              exact stepCore h1 hp1
                (.of_staticStep
                  ⟨.refl _, rfl, rfl, rfl, rfl, rfl, rfl, .refl _, rfl, rfl⟩)
            · cases hdo
    have hval := congrArg Subtype.val rolled
    simp only at hval
    rw [← hval]
    obtain ⟨t, ht, hpar, hmeq, hrec⟩ := core
    -- A message that fails rolls back to its start, so the statements hold for it too.
    rcases rollbackOnError_cases state ended0.val with ⟨-, hr⟩ | ⟨herr, hr⟩ <;> rw [hr]
    · exact ⟨[], TouchesOnly.of_sameOutside (TransactionState.sameOutside_restoreTxState hpar),
        hpar, hmeq, by simp⟩
    · exact ⟨t, ht, hpar, hmeq, fun addr ha => ⟨herr, (hrec addr ha).1, (hrec addr ha).2⟩⟩

/-- A message in a static frame leaves the state as it was, up to the records of its reads.

It also keeps the block state.

It is the induction on the gas of the message that the theorem below states for one message. -/
theorem processMessage_static [LawfulGasMeter Meter] (hfork : .paris ≤ fork) :
    ∀ (n : Nat) (message : Message fork) (state : State.TransactionState) (substate : Substate)
      (meter : Meter) (held : GasMeter.gasHeld meter ≤ message.gas),
      message.gas = n → StaticMessage state message → fork < .hegota ∨ NoPayment message.txEnv →
      ∀ ended, processMessage fork message state substate meter held = .ok ended →
        State.TransactionState.SameOutside [] state ended.val.state ∧
          ended.val.state.blockState = state.blockState := by
  intro n message state substate meter held hn hmsg hp ended h
  obtain ⟨touched, hto, hpar, -, hrec⟩ :=
    processMessage_touchesOnly_static n message state substate meter held hn hmsg hp ended h
  exact ⟨fun address _ => hto.1 address fun ha => absurd (hrec address ha).2.1
    (Nat.not_lt.mpr hfork), hpar⟩

/-- A static message that is a call changes no address of the state, up to the records of reads. -/
theorem processMessage_sameOutside_static [LawfulGasMeter Meter]
    -- The fork is Paris or later: before Paris a call touches the account that it calls.
    (hfork : .paris ≤ fork)
    -- The message `message` starts from `state` and `substate`, with the meter `meter`.
    {message : Message fork} {state : State.TransactionState} {substate : Substate}
    {meter : Meter}
    -- The meter holds at most the gas of the message.
    {held : GasMeter.gasHeld meter ≤ message.gas}
    -- The message is a static message of the state.
    (hmsg : StaticMessage state message)
    -- From Hegotá, its frame may not approve payment: that writes the state even when static.
    (hp : fork < .hegota ∨ NoPayment message.txEnv) {ended}
    -- The message runs to the frame `ended`.
    (h : processMessage fork message state substate meter held = .ok ended) :
    -- From Paris, the account, storage and transient storage of every address read as before.
    State.TransactionState.SameOutside [] state ended.val.state :=
  -- That holds whatever its code does, however deep its calls.
  (processMessage_static hfork message.gas message state substate meter held rfl hmsg hp ended
    h).1

/-- From Byzantium, a static message changes the state by touches of absent accounts. -/
theorem processMessage_touches_static [LawfulGasMeter Meter]
    -- The fork is Byzantium or later.
    (hfork : .byzantium ≤ fork)
    -- The message `message` starts from `state` and `substate`, with the meter `meter`.
    {message : Message fork} {state : TransactionState} {substate : Substate}
    {meter : Meter}
    -- The meter holds at most the gas of the message.
    {held : GasMeter.gasHeld meter ≤ message.gas}
    -- The message is a static message of the state.
    (hmsg : StaticMessage state message)
    -- From Hegotá, its frame may not approve payment: that writes the state even when static.
    (hp : fork < .hegota ∨ NoPayment message.txEnv) {ended}
    -- The message runs to the frame `ended`.
    (h : processMessage fork message state substate meter held = .ok ended) :
    -- Only touches change the state, from no account to empty; storage and transient storage stay.
    ∃ touched, TouchesOnly touched state ended.val.state ∧
      -- The block stays as it was.
      ended.val.state.blockState = state.blockState ∧
      -- When the message fails, or from Paris, no address is touched.
      ∀ address ∈ touched, ended.val.error = none ∧ fork < .paris ∧
        -- Each touched address is in the touched accounts of the substate, or is the target.
        (address ∈ ended.val.substate.touchedAccounts ∨ address = message.currentTarget) := by
  obtain ⟨touched, hto, hpar, -, hrec⟩ :=
    processMessage_touchesOnly_static message.gas message state substate meter held rfl hmsg hp
      ended h
  have hsd : .spuriousDragon ≤ fork := Nat.le_trans (by decide) hfork
  refine ⟨touched, hto, hpar, fun address ha => ?_⟩
  obtain ⟨herr, hlt, hmem⟩ := hrec address ha
  exact ⟨herr, hlt, hmem.imp_left fun f => f hsd⟩

omit [GasMeter Meter] in
/-- From Spurious Dragon, the deletion removes each listed address that holds the empty account. -/
theorem destroyTouchedEmptyAccounts_at
    -- The fork is Spurious Dragon or later.
    (hfork : .spuriousDragon ≤ fork)
    -- The state, the list of addresses to delete, and the address looked at.
    (state : TransactionState) (toDelete : List Address) (address : Address) :
    -- In the first case, the address is listed and holds the empty account.
    (if address ∈ toDelete ∧ state.getAccountOptional address = some EMPTY_ACCOUNT then
      -- Then it has no account after the deletion.
      (state.destroyTouchedEmptyAccounts fork toDelete).getAccountOptional address = none ∧
        -- Its storage then reads 0 at every key.
        ∀ key, (state.destroyTouchedEmptyAccounts fork toDelete).getStorage address key = 0
    else
      -- Otherwise it keeps its account, or its absence.
      (state.destroyTouchedEmptyAccounts fork toDelete).getAccountOptional address =
        state.getAccountOptional address ∧
      -- Otherwise it keeps its storage.
      ∀ key, (state.destroyTouchedEmptyAccounts fork toDelete).getStorage address key =
        state.getStorage address key) ∧
    -- In both cases its transient storage stays.
    ∀ key, (state.destroyTouchedEmptyAccounts fork toDelete).getTransientStorage address key =
      state.getTransientStorage address key := by
  unfold TransactionState.destroyTouchedEmptyAccounts
  simp only [show ¬fork < Fork.spuriousDragon from Nat.not_lt.mpr hfork, ite_false]
  induction toDelete generalizing state with
  | nil => simp
  | cons head rest ih =>
    simp only [List.foldl_cons]
    by_cases hhead : address = head
    · subst hhead
      by_cases hempty : state.getAccountOptional address = some EMPTY_ACCOUNT
      · have he : state.accountExistsAndIsEmpty address = true :=
          (accountExistsAndIsEmpty_iff_eq_some state address).mpr hempty
        simp only [he, ↓reduceIte, List.mem_cons, true_or, hempty, and_self]
        obtain ⟨hrest, htrans⟩ := ih (state.destroyAccount address)
        have hnone : (state.destroyAccount address).getAccountOptional address = none := by
          simp [TransactionState.destroyAccount,
            TransactionState.getAccountOptional_setAccount_self]
        have hzero : ∀ key, (state.destroyAccount address).getStorage address key = 0 := by
          intro key; rw [TransactionState.getStorage_destroyAccount]; simp
        simp only [hnone, reduceCtorEq, and_false, ↓reduceIte] at hrest
        exact ⟨⟨hrest.1, fun key => (hrest.2 key).trans (hzero key)⟩, htrans⟩
      · have he : state.accountExistsAndIsEmpty address = false :=
          Bool.eq_false_iff.mpr (mt (accountExistsAndIsEmpty_iff_eq_some state address).mp hempty)
        simp only [he, Bool.false_eq_true, ↓reduceIte, hempty, and_false]
        obtain ⟨hrest, htrans⟩ := ih state
        simp only [hempty, and_false, ↓reduceIte] at hrest
        exact ⟨hrest, htrans⟩
    · simp only [List.mem_cons, hhead, false_or]
      by_cases he : state.accountExistsAndIsEmpty head = true
      · simp only [he, ↓reduceIte]
        obtain ⟨hrest, htrans⟩ := ih (state.destroyAccount head)
        have hacc := (TransactionState.sameOutside_destroyAccount state head address
          (by simpa using hhead)).1
        have hst := (TransactionState.sameOutside_destroyAccount state head address
          (by simpa using hhead)).2.1
        refine ⟨?_, htrans⟩
        by_cases hc : address ∈ rest ∧ state.getAccountOptional address = some EMPTY_ACCOUNT
        · have hc' : address ∈ rest ∧
              (state.destroyAccount head).getAccountOptional address = some EMPTY_ACCOUNT := by
            rwa [hacc]
          simp only [hc, hc', and_self, ↓reduceIte] at hrest ⊢
          exact hrest
        · have hc' : ¬(address ∈ rest ∧
              (state.destroyAccount head).getAccountOptional address = some EMPTY_ACCOUNT) := by
            rwa [hacc]
          simp only [hc, hc', ↓reduceIte] at hrest ⊢
          exact ⟨hrest.1.trans hacc, fun key => (hrest.2 key).trans (hst key)⟩
      · simp only [he, Bool.false_eq_true, ↓reduceIte]
        exact ih state

/-- From Byzantium, deleting touched empty accounts after a static message only deletes them. -/
theorem destroyTouchedEmptyAccounts_processMessage_static [LawfulGasMeter Meter]
    -- The fork is Byzantium or later, which brings STATICCALL of [EIP-214][e214].
    (hfork : .byzantium ≤ fork)
    -- The message `message` starts from `state` and `substate`, with the meter `meter`.
    {message : Message fork} {state : TransactionState}
    {substate : Substate} {meter : Meter}
    -- The meter holds at most the gas of the message.
    {held : GasMeter.gasHeld meter ≤ message.gas}
    -- The message is a static message of the state.
    (hmsg : StaticMessage state message)
    -- From Hegotá, its frame may not approve payment: that writes the state even when static.
    (hp : fork < .hegota ∨ NoPayment message.txEnv) {ended}
    -- The message runs to the frame `ended`.
    (h : processMessage fork message state substate meter held = .ok ended)
    -- `toDelete` lists the addresses whose empty accounts are deleted, by [EIP-161][e161].
    {toDelete : List Address}
    -- If the message succeeds before Paris, the list must hold the substate's touched accounts.
    (hcover : ended.val.error = none → fork < .paris →
      (∀ address ∈ ended.val.substate.touchedAccounts, address ∈ toDelete) ∧
        -- It must also hold the target when that account is empty.
        (ended.val.state.accountExistsAndIsEmpty message.currentTarget = true →
          message.currentTarget ∈ toDelete)) :
    -- Every address outside the list keeps its account, its storage and its transient storage.
    TransactionState.SameOutside toDelete state
      (ended.val.state.destroyTouchedEmptyAccounts fork toDelete) ∧
      -- The block stays as it was.
      (ended.val.state.destroyTouchedEmptyAccounts fork toDelete).blockState = state.blockState ∧
      -- All transient storage stays as it was.
      (∀ address key,
        (ended.val.state.destroyTouchedEmptyAccounts fork toDelete).getTransientStorage
          address key = state.getTransientStorage address key) ∧
      -- A listed address that held the empty account at the start loses it; others keep theirs.
      (∀ address,
        (ended.val.state.destroyTouchedEmptyAccounts fork toDelete).getAccountOptional address =
          if address ∈ toDelete ∧ state.getAccountOptional address = some EMPTY_ACCOUNT then none
          else state.getAccountOptional address) ∧
      -- A listed address empty when the message ends has storage 0; all other storage stays.
      ∀ address key,
        (ended.val.state.destroyTouchedEmptyAccounts fork toDelete).getStorage address key =
          if address ∈ toDelete ∧
              ended.val.state.getAccountOptional address = some EMPTY_ACCOUNT then 0
          else state.getStorage address key := by
  obtain ⟨touched, hto, hpar, hrec⟩ := processMessage_touches_static hfork hmsg hp h
  have hsd : .spuriousDragon ≤ fork := Nat.le_trans (by decide) hfork
  have hsub : ∀ address ∈ touched, address ∈ toDelete := by
    intro address ha
    obtain ⟨herr, hlt, hmem⟩ := hrec address ha
    obtain ⟨hsub0, htarget0⟩ := hcover herr hlt
    rcases hmem with hs | rfl
    · exact hsub0 address hs
    · exact htarget0 ((accountExistsAndIsEmpty_iff_eq_some _ _).mpr (hto.2.2.2 _ ha).2)
  refine ⟨?_, (TransactionState.blockState_destroyTouchedEmptyAccounts fork ended.val.state
    toDelete).trans hpar, ?_, ?_, ?_⟩
  · intro address hnot
    have hnot_t : address ∉ touched := fun ht => hnot (hsub address ht)
    obtain ⟨hacc1, hst1, htr1⟩ := hto.1 address hnot_t
    obtain ⟨hacc2, hst2, htr2⟩ :=
      TransactionState.sameOutside_destroyTouchedEmptyAccounts fork ended.val.state toDelete
        address hnot
    exact ⟨hacc2.trans hacc1, fun k => (hst2 k).trans (hst1 k),
      fun k => (htr2 k).trans (htr1 k)⟩
  · intro address key
    exact ((destroyTouchedEmptyAccounts_at hsd ended.val.state toDelete address).2 key).trans
      (hto.2.2.1 address key)
  · intro address
    obtain ⟨hd, -⟩ := destroyTouchedEmptyAccounts_at hsd ended.val.state toDelete address
    by_cases hpre : address ∈ toDelete ∧ state.getAccountOptional address = some EMPTY_ACCOUNT
    · obtain ⟨hmem_del, hsome⟩ := hpre
      have hnot_t : address ∉ touched := by
        intro ht
        have := (hto.2.2.2 address ht).1
        simp [hsome] at this
      have hend_some : ended.val.state.getAccountOptional address = some EMPTY_ACCOUNT :=
        (hto.1 address hnot_t).1.trans hsome
      simp only [hmem_del, hsome, hend_some, and_self, ↓reduceIte] at hd ⊢
      exact hd.1
    · simp only [hpre, ↓reduceIte]
      by_cases ht : address ∈ touched
      · have hmem_del : address ∈ toDelete := hsub address ht
        obtain ⟨hnone, hend_some⟩ := hto.2.2.2 address ht
        simp only [hmem_del, hend_some, and_self, ↓reduceIte] at hd
        exact hd.1.trans hnone.symm
      · have hend_eq : ended.val.state.getAccountOptional address =
            state.getAccountOptional address := (hto.1 address ht).1
        have hnot_end : ¬(address ∈ toDelete ∧
            ended.val.state.getAccountOptional address = some EMPTY_ACCOUNT) := by
          rwa [hend_eq]
        simp only [hnot_end, ↓reduceIte] at hd
        exact hd.1.trans hend_eq
  · intro address key
    obtain ⟨hd, -⟩ := destroyTouchedEmptyAccounts_at hsd ended.val.state toDelete address
    by_cases hend :
        address ∈ toDelete ∧ ended.val.state.getAccountOptional address = some EMPTY_ACCOUNT
    · simp only [hend, and_self, ↓reduceIte] at hd ⊢
      exact hd.2 key
    · simp only [hend, ↓reduceIte] at hd ⊢
      exact (hd.2 key).trans (hto.2.1 address key)

end EthLib.Execution.Evm
