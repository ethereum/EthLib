module

public import EthLib.Execution.Proofs.Evm.Call.ObserveMap
public import EthLib.Execution.Proofs.Evm.Call.StorageInvariant
import EthLib.Execution.Proofs.Evm.Call.PendingRead
import EthLib.Execution.Proofs.Evm.Call.Reads
import EthLib.Execution.Proofs.Evm.Call.BlockState
import EthLib.Execution.Proofs.Evm.Call.Nonce
import EthLib.Execution.Proofs.Evm.Instructions.SetSelfDelegate

/-!
# The last SETSELFDELEGATE that survives a call

Track one authority through calls, with a checkpoint for each child.

[EIP-7851][set] makes the last surviving update take effect at the end of the transaction.

[set]: https://github.com/ethereum/EIPs/blob/255a0b123e449404e1fa8c732cd14a5afda3ca2b/EIPS/eip-7851.md#setselfdelegate
-/

@[expose] public section

namespace EthLib.Execution.Evm

open EthLib.Base
open EthLib.Execution.State
open EthLib.Cryptography.Hash.Keccak (keccak256)

variable {fork : Fork} {Meter : Type} [GasMeter Meter]

/-- The last delegate in the current call and the one saved at each call boundary. -/
structure DelegateTrace where
  /-- The last successful update outside failed children, if any. -/
  last : Option Address := none
  /-- The most recent call comes first. -/
  saved : List (Option Address) := []

namespace DelegateTrace

/-- Read the operand of SETSELFDELEGATE only in the authority's execution context. -/
def update (authority : Address) (evm : Evm fork Meter) (last : Option Address) :
    Option Address :=
  if h : evm.pc < evm.code.size then
    if Op.ofByte fork evm.code[evm.pc] = some .setselfdelegate ∧
        evm.message.currentTarget = authority then
      -- SETSELFDELEGATE takes the low 160 bits of the word it pops.
      evm.stack.val.head?.map toAddressMasked
    else last
  else last

/-- Record successful steps and restore the caller's choice when a child fails.

Entering a child creation discards the trace. -/
def record (authority : Address) (event : RunEvent fork Meter) :
    Option DelegateTrace → Option DelegateTrace
  | none => none
  | some t =>
    match event with
    | .step evm (.ok (.next _)) => some { t with last := update authority evm t.last }
    -- A call saves the current choice even when it has no delegate yet.
    | .step _ (.ok (.child _ message _)) =>
      message.target.map fun _ => { t with saved := t.last :: t.saved }
    | .step _ (.error _) => some t
    | .ended child =>
      match t.saved with
      | [] => none
      | before :: saved => some { last := if child.error.isSome then before else t.last, saved }

/-- The bytes due at the end of a successful call. -/
def code (original : ByteArray) (last : Option Address) : ByteArray :=
  last.elim original ecdsaDisabledIndicator

variable {a b c : TransactionState} {authority : Address} {original : ByteArray}
  {last : Option Address} {evm after : Evm fork Meter}

/-- The pending hash names the observed delegate and the code table holds the chosen bytes. -/
private def Agrees (authority : Address) (original : ByteArray) (last : Option Address)
    (s : TransactionState) : Prop :=
  s.pendingCode[authority]? = last.map (fun d => keccak256 (ecdsaDisabledIndicator d)) ∧
    (s.getAccount authority).codeHash = keccak256 original ∧
    (keccak256 (code original last) ≠ EMPTY_CODE_HASH → IndicatorsApartFrom (code original last) →
      s.getCode (keccak256 (code original last)) = .ok (code original last))

/-- A step may change storage, balances and nonces without changing any code. -/
private structure Same (a b : TransactionState) : Prop where
  pending : b.pendingCode = a.pendingCode
  hash : ∀ x, (b.getAccount x).codeHash = (a.getAccount x).codeHash
  read : ∀ k, b.getCode k = a.getCode k

private theorem Same.refl (a : TransactionState) : Same a a := ⟨rfl, fun _ => rfl, fun _ => rfl⟩

private theorem Same.trans (h : Same a b) (g : Same b c) : Same a c :=
  ⟨g.pending.trans h.pending, fun x => (g.hash x).trans (h.hash x),
    fun k => (g.read k).trans (h.read k)⟩

private theorem Same.keeps (h : Same a b) (ha : Agrees authority original last a) :
    Agrees authority original last b := by
  unfold Agrees
  refine ⟨by rw [h.pending]; exact ha.1, (h.hash _).trans ha.2.1, fun ne apart => ?_⟩
  exact (h.read _).trans (ha.2.2 ne apart)

omit [GasMeter Meter] in
private theorem Same.static (h : StaticStep evm after) : Same evm.state after.state :=
  ⟨(congrArg TransactionState.pendingCode h.tracker.rest).trans rfl,
    fun x => by rw [getAccount_of_staticStep h], h.tracker.getCode⟩

private theorem Same.change {x : Address} {f : Account → Except StateError Account}
    (h : a.modifyState fork x f = .ok b)
    (kept : ∀ u v, f u = .ok v → v.codeHash = u.codeHash) : Same a b := by
  obtain ⟨u, hu, self, other⟩ := TransactionState.modifyState_eq_ok h
  refine ⟨TransactionState.pendingCode_modifyState h, fun y => ?_,
    fun k => congrFun (TransactionState.getCode_modifyState h) k⟩
  by_cases e : y = x
  · subst y
    rw [self, kept _ _ hu]
  · rw [other y e]

private theorem Same.move {x y : Address} {v : U256}
    (h : a.moveEther fork x y v = .ok b) : Same a b :=
  ⟨TransactionState.pendingCode_moveEther h,
    fun z => (TransactionState.moveEther_nonce_codeHash h z).2,
    fun k => congrFun (TransactionState.getCode_moveEther h) k⟩

private theorem Same.readAccount (a : TransactionState) (x : Address) :
    Same a (a.recordAccountRead x) := ⟨rfl, fun _ => rfl, fun _ => rfl⟩

private theorem sameInstruction {op : Op} {run : Evm fork Meter → Except EvmError (Evm fork Meter)}
    (sel : instruction fork op = some run) (other : op ≠ .setselfdelegate)
    (h : run evm = .ok after) : Same evm.state after.state := by
  apply instruction_cases sel <;> intro hf
  · rw [(stackOnlyStep_sameContext hf h).state]; exact .refl _
  · rw [(controlFlowStep_sameContext hf h).state]; exact .refl _
  · rw [(memoryDataStep_sameContext hf h).state]; exact .refl _
  · exact .static (staticStep_returnOpStep hf h)
  · rw [(environmentStep_sameContext hf h).state]; exact .refl _
  · exact .static (staticStep_accountStep hf h)
  · cases op <;> simp only [storageStep, Option.some.injEq, reduceCtorEq] at hf
    case sload => subst hf; exact .static (staticStep_sloadStep h)
    case sstore =>
      subst hf
      obtain ⟨-, k, _, _, e2, h1, h2, -, hs⟩ := sstoreStep_eq_ok h
      have ha := (staticStep_accessStorageKey e2 e2.message.currentTarget (U256.toBeBytes k)).trans
        (staticStep_recordStorageRead _ e2.message.currentTarget (U256.toBeBytes k))
      rw [← ((popWord_sameContext h1).trans (popWord_sameContext h2)).state]
      rcases hs with ⟨_, _, state, h4, h5, -, store, rfl⟩ | ⟨_, -, rfl⟩
      · have st := mapError_ok_iff.mp store
        exact (Same.static (((ha.trans (staticStep_refillSlotStateGas _ _ _ _)).trans
          (.of_sameContext (chargeGas_sameContext h4))).trans
          (staticStep_chargeSlotStateGas h5))).trans
          ⟨TransactionState.pendingCode_setStorage st, fun x => by
            change (state.getAccount x).codeHash = _
            simp only [TransactionState.getAccount,
              TransactionState.getAccountOptional_setStorage st],
            TransactionState.getCode_setStorage st⟩
      · exact .static (ha.trans (staticStep_exceptionalHalt _ _))
  · cases op <;> simp only [transientStorageStep, reduceCtorEq] at hf <;> split at hf <;> cases hf
    · rw [(tloadStep_sameContext h).state]; exact .refl _
    all_goals
      obtain ⟨⟨_, _⟩, h1, h⟩ := bind_ok_iff.mp h
      obtain ⟨⟨_, _⟩, h2, h⟩ := bind_ok_iff.mp h
      obtain ⟨_, h3, h⟩ := bind_ok_iff.mp h
      split at h <;> cases h
      rw [← (((popWord_sameContext h1).trans (popWord_sameContext h2)).trans
        (chargeGas_sameContext h3)).state]
      exact ⟨rfl, fun _ => rfl, fun _ => rfl⟩
  · cases op <;> simp only [logOpStep, Option.some.injEq, reduceCtorEq] at hf
    subst hf
    obtain ⟨_, -, -, -, -, hs, -⟩ := logStep_eq_ok h
    rw [hs]
    exact .refl _
  · cases op <;> simp only [selfdestructOpStep, Option.some.injEq, reduceCtorEq] at hf
    subst hf
    obtain ⟨_, _, _, -, pre, -, -, ⟨_, endStep⟩ | ⟨_, rfl⟩⟩ := selfdestructStep_eq_ok h
    · refine (Same.static pre).trans ?_
      obtain ⟨⟨_, _, ht⟩, rfl⟩ := finishSelfdestruct_steps endStep
      rcases selfdestructTransfer_eq_ok ht with ⟨-, _, hm, ⟨-, hb⟩ | ⟨-, rfl⟩⟩ | ⟨-, _, hc, hb⟩
      · exact (Same.move hm).trans (.change hb (fun _ _ h => by cases h; rfl))
      · exact .move hm
      · exact (Same.change hc (fun _ _ h => by rw [Account.credit_frame h])).trans
          (.change hb (fun _ _ h => by cases h; rfl))
    · exact .static (pre.trans (staticStep_exceptionalHalt _ _))
  · by_cases hop : op = .approve
    · subst hop
      simp only [frameStep] at hf
      split at hf <;> cases hf
      exact rel_approveStep Same.refl Same.trans
        (fun h => .change h (fun _ _ e => by cases e; rfl))
        (fun h => .change h (fun _ _ e => by cases e; rfl)) h
    · rw [(frameStep_sameContext hf hop h).state]; exact .refl _
  · cases op <;> simp only [setselfdelegateOpStep, reduceCtorEq] at hf
    exact absurd rfl other

private def beforeChild : StepResult fork Meter → TransactionState
  | .next e | .child e _ _ => e.state

private theorem sameMessage {op : Op}
    {run : Evm fork Meter → Except EvmError (StepResult fork Meter)}
    {result : StepResult fork Meter} (sel : messageInstruction fork op = some run)
    (h : run evm = .ok result) : Same evm.state (beforeChild result) := by
  rcases messageInstruction_eq_some sel with ⟨kind, rfl⟩ | ⟨_, rfl⟩
  · have full := h
    rw [callStep_eq] at h
    obtain ⟨⟨_, _⟩, pop, -⟩ := bind_ok_iff.mp h
    have read := state_callStep pop full
    cases result <;> dsimp only [beforeChild] at read ⊢
    · rcases read with ⟨-, -, eq, -⟩ | ⟨eq, -⟩ | eq <;> rw [eq]
      · exact .readAccount _ _
      all_goals split <;> exact ⟨rfl, fun _ => rfl, fun _ => rfl⟩
    · rw [read]
      split <;> exact ⟨rfl, fun _ => rfl, fun _ => rfl⟩
  · obtain ⟨launch, ok⟩ := createStepUsing_run h
    rw [← launch.sameContext.state]
    rcases state_launchCreate ok with ⟨-, _, rfl, eq⟩ | ⟨-, -, -, _, -, rest⟩
    · rw [beforeChild, eq]
      exact .readAccount _ _
    cases result <;> dsimp only [beforeChild] at rest ⊢
    · rcases rest with ⟨eq, -⟩ | ⟨-, inc⟩
      · rw [eq]
        exact ⟨rfl, fun _ => rfl, fun _ => rfl⟩
      exact (Same.trans (.readAccount _ _) (.readAccount _ _)).trans
        (.change inc (fun _ _ e => by cases e; rfl))
    · exact (Same.trans (.readAccount _ _) (.readAccount _ _)).trans
        (.change rest.2 (fun _ _ e => by cases e; rfl))

private theorem agreesSet (ha : Agrees authority original last evm.state)
    (h : setselfdelegateStep fork evm = .ok after) :
    Agrees authority original
      (if evm.message.currentTarget = authority then evm.stack.val.head?.map toAddressMasked
       else last) after.state := by
  obtain ⟨-, w, _, _, _, _, h1, h2, -, -, -, h3, rfl⟩ := setselfdelegateStep_eq_ok h
  -- The pop and both gas charges keep the state and the execution address.
  have ctx := (popWord_sameContext h1).trans
    ((chargeGas_sameContext h2).trans (chargeGas_sameContext h3))
  dsimp only
  rw [ctx.state, ctx.message, (popWord_eq_ok h1).1]
  simp only [List.head?_cons, Option.map_some]
  generalize toAddressMasked w = d
  generalize evm.message.currentTarget = x
  refine ⟨?_, by rw [getAccount_selfDelegateState]; exact ha.2.1, ?_⟩
  · rw [pendingCode_selfDelegateState]
    obtain ⟨k, hk⟩ : ∃ k : Hash32, keccak256 (ecdsaDisabledIndicator d) = k := ⟨_, rfl⟩
    rw [hk, Std.ExtTreeMap.getElem?_insert]
    split
    · rename_i eq
      rw [ite_eq_left (Std.LawfulEqCmp.compare_eq_iff_eq.mp eq)]
      exact congrArg some hk.symm
    · rename_i ne
      rw [ite_eq_right (mt Std.LawfulEqCmp.compare_eq_iff_eq.mpr ne)]
      exact ha.1
  · split
    · exact fun ne _ => getCode_selfDelegateState_self _ _ _ ne
    -- A different account can overwrite the bytes only under a shared hash.
    · intro ne apart
      rcases getCode_selfDelegateState evm.state x d (keccak256 (code original last)) with
        eq | ⟨eq, -, read⟩
      · exact eq.trans (ha.2.2 ne apart)
      · exact read.trans (congrArg Except.ok
          (Classical.byContradiction fun diff => apart d ⟨diff, eq.symm⟩))

private theorem agreesNext (ha : Agrees authority original last evm.state)
    (h : step fork evm = .ok (.next after)) :
    Agrees authority original (update authority evm last) after.state := by
  rcases step_eq_ok_iff.mp h with ⟨outside, eq⟩ |
    ⟨inside, op, dec, -, ⟨run, _, sel, ok, eq⟩ | ⟨_, no, call, ok⟩⟩
  · cases eq
    rw [update, dite_eq_right (Nat.not_lt.mpr outside)]
    exact ha
  · cases eq
    rw [update, dite_eq_left inside, dec]
    by_cases hop : op = .setselfdelegate
    · subst hop
      have pick : instruction (Meter := Meter) fork .setselfdelegate =
          some (setselfdelegateStep fork) := by
        unfold instruction frameStep
        split <;> rfl
      rw [pick, Option.some.injEq] at sel
      subst sel
      simp only [true_and]
      exact agreesSet ha ok
    · simp only [Option.some.injEq, hop, false_and, ↓reduceIte]
      exact (sameInstruction sel hop ok).keeps ha
  · have hop : op ≠ .setselfdelegate := by
      rintro rfl
      cases call
    simp only [update, inside, ↓reduceDIte, dec, Option.some.injEq, hop, false_and, ↓reduceIte]
    exact (sameMessage call ok).keeps ha

private theorem sameCaller {caller : Evm fork Meter} {message : Message fork} {resume}
    (h : step fork evm = .ok (.child caller message resume)) : Same evm.state caller.state := by
  rcases step_eq_ok_iff.mp h with ⟨_, eq⟩ | ⟨_, _, _, _, ⟨_, _, _, _, eq⟩ | ⟨_, _, sel, ok⟩⟩
  · cases eq
  · cases eq
  · exact sameMessage sel ok

variable [LawfulGasMeter Meter]

private abbrev Watch := StateT (Option DelegateTrace) (Except EvmError)

/-- No event can start a new record inside a creation. -/
private theorem outside {message : Message fork} {state : TransactionState} {sub : Substate}
    {meter : Meter} {held : GasMeter.gasHeld meter ≤ message.gas} {r}
    (h : processCreateMessageWith (M := Watch) fork (fun e => modify (record authority e))
      message state sub meter held none = .ok r) : r.2 = none := by
  have eq := processCreateMessageWith_map (fun _ => none) (record authority) (record authority)
    (fun _ _ => rfl) message state sub meter held none
  rw [h] at eq
  exact congrArg Prod.snd (Except.ok.inj eq).symm

private theorem sameFailed {message : Message fork} {state : TransactionState} {sub : Substate}
    {meter : Meter} {held : GasMeter.gasHeld meter ≤ message.gas} {r}
    (h : processMessage fork message state sub meter held = .ok r)
    (fail : r.val.error.isSome) : Same state r.val.state := by
  obtain ⟨accounts, codes⟩ := processMessage_reads_of_error h fail
  obtain ⟨s, restored⟩ := processMessage_state_of_error h fail
  exact ⟨by rw [restored]; rfl, fun x => by rw [accounts.getAccount_eq List.not_mem_nil], codes⟩

/-- The live trace agrees with the state and still has the checkpoints of its callers. -/
private def Valid (authority : Address) (original : ByteArray) (saved : List (Option Address))
    (state : TransactionState) (s : Option DelegateTrace) : Prop :=
  ∀ t, s = some t → t.saved = saved ∧ Agrees authority original t.last state

/-- A failed frame needs only its checkpoints, since its caller restores the state. -/
private def Ended (authority : Address) (original : ByteArray) (saved : List (Option Address))
    (e : Evm fork Meter) (s : Option DelegateTrace) : Prop :=
  ∀ t, s = some t → t.saved = saved ∧ (e.error = none → Agrees authority original t.last e.state)

variable {saved : List (Option Address)} {s : Option DelegateTrace}

private theorem Valid.same (v : Valid authority original saved a s) (h : Same a b) :
    Valid authority original saved b s := fun t eq =>
  ⟨(v t eq).1, h.keeps (v t eq).2⟩

omit [GasMeter Meter] [LawfulGasMeter Meter] in
private theorem Valid.endFrame (v : Valid authority original saved evm.state s) :
    Ended authority original saved evm s := fun t eq => ⟨(v t eq).1, fun _ => (v t eq).2⟩

omit [LawfulGasMeter Meter] in
private theorem Valid.next (v : Valid authority original saved evm.state s)
    (h : step fork evm = .ok (.next after)) :
    Valid authority original saved after.state (record authority (.step evm (.ok (.next after))) s)
    := by
  intro t eq
  cases s with
  | none => cases eq
  | some old =>
    cases eq
    exact ⟨(v old rfl).1, agreesNext (v old rfl).2 h⟩

omit [LawfulGasMeter Meter] in
/-- The child returns its own choice on success and the saved choice on failure. -/
private theorem endChild {caller child : Evm fork Meter} {msg : Message fork} {resume}
    {r : Option DelegateTrace}
    -- The step hands control to a child.
    (sent : step fork evm = .ok (.child caller msg resume))
    -- The record agrees with the state before the step.
    (start : Valid authority original saved evm.state s)
    -- The child preserves the checkpoints it received.
    (back : ∀ stack, Valid authority original stack caller.state
        (record authority (.step evm (.ok (.child caller msg resume))) s) →
      Ended authority original stack child r)
    -- A failed child restores the caller's code and pending writes.
    (failed : child.error.isSome → Same caller.state child.state) :
    -- Popping the checkpoint gives a record for the state the caller resumes with.
    Valid authority original saved child.state (record authority (.ended child) r) := by
  let stack := match s with
    | none => []
    | some t => t.last :: t.saved
  have pre : Valid authority original stack caller.state
      (record authority (.step evm (.ok (.child caller msg resume))) s) := by
    intro t eq
    cases s with
    | none => cases eq
    | some old =>
      cases ht : msg.target <;> simp only [record, ht, Option.map_none, Option.map_some] at eq
      · cases eq
      · cases eq
        exact ⟨rfl, (sameCaller sent).keeps (start old rfl).2⟩
  intro t eq
  cases r with
  | none => cases eq
  | some sub =>
    obtain ⟨stk, ok⟩ := back stack pre sub rfl
    simp only [record, stk, stack] at eq
    cases s with
    | none => cases eq
    | some old =>
      cases eq
      refine ⟨(start old rfl).1, ?_⟩
      dsimp only
      split
      · exact (failed ‹_›).keeps ((sameCaller sent).keeps (start old rfl).2)
      · exact ok (Option.not_isSome_iff_eq_none.mp ‹_›)

private theorem frame {bound : Nat} {runChild : MessageRunnerIn Watch fork Meter bound}
    -- Each child returns a record for its frame or leaves the scope of the trace.
    (children : ∀ caller msg lt s r, runChild caller msg lt s = .ok r →
      (msg.target = none → s = none) →
      (∀ stack, Valid authority original stack caller.state s →
        Ended authority original stack r.1.val r.2) ∧
      (r.1.val.error.isSome → Same caller.state r.1.val.state) ∨ r.2 = none)
    -- The frame starts within the gas budget that bounds its children.
    (e : Evm fork Meter) (within : GasMeter.gasHeld e.gas ≤ bound)
    -- Its record agrees with the state at entry.
    (start : Valid authority original saved e.state s)
    {r : { last : Evm fork Meter // GasMeter.gasHeld last.gas ≤ bound } × Option DelegateTrace}
    -- The observed instruction loop returns a frame and a record.
    (run : runFrameWith (fun event => modify (record authority event)) (step fork)
      (step_decreases fork) bound runChild e within s = .ok r) :
    -- The record preserves the checkpoints and names the pending delegate on success.
    Ended authority original saved r.1.val r.2 := by
  induction h : measure e using Nat.strongRecOn generalizing e s r with
  | _ n ih =>
  subst h
  generalize hm : runFrameWith (fun event => modify (record authority event)) (step fork)
    (step_decreases fork) bound runChild e within = m at run
  rw [runFrameWith] at hm
  by_cases running : e.running
  · simp only [running, dite_true] at hm
    split at hm <;> rename_i hs <;> subst hm
    · rename_i err
      by_cases aborts : err.aborts <;>
        simp [aborts, bind, StateT.bind, pure, StateT.pure, Except.bind, Except.pure, modify,
          modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, throw, throwThe,
          MonadExceptOf.throw, StateT.lift] at run
      subst run
      cases s <;> exact Valid.endFrame (evm := exceptionalHalt e err) start
    · simp only [bind, StateT.bind, modify, modifyGet, MonadStateOf.modifyGet,
        StateT.modifyGet, pure, Except.bind, Except.pure] at run
      exact ih _ (step_decreases fork running hs) _ _ (start.next hs) run rfl
    · rename_i caller msg resume
      simp only [bind, StateT.bind, modify, modifyGet, MonadStateOf.modifyGet,
        StateT.modifyGet, pure, Except.bind, Except.pure] at run
      generalize Nat.lt_of_lt_of_le (step_decreases fork running hs).1 within = lt at run
      cases hr : runChild caller msg lt
          (record authority (.step e (.ok (.child caller msg resume))) s)
      all_goals rw [hr] at run
      · cases run
      rename_i pair
      obtain ⟨⟨child, used⟩, endState⟩ := pair
      have back : Valid authority original saved child.state
          (record authority (.ended child) endState) := by
        have create : msg.target = none →
            record authority (.step e (.ok (.child caller msg resume))) s = none := by
          intro ht
          cases s <;> simp [record, ht]
        rcases children _ _ _ _ _ hr create with ⟨done, failed⟩ | absent
        · exact endChild hs start done failed
        · change endState = none at absent
          subst endState
          exact fun _ eq => nomatch eq
      dsimp only at run
      cases hres : resume child with
      | error err =>
        rw [runFrameWith_match_error hres] at run
        by_cases aborts : err.aborts <;>
          simp [aborts, pure, StateT.pure, throw, throwThe, MonadExceptOf.throw,
            StateT.lift, Except.pure, bind, Except.bind] at run
        subst run
        exact fun t eq => ⟨(back t eq).1, fun bad => nomatch bad⟩
      | ok after =>
        rw [runFrameWith_match_ok hres] at run
        have state := (sameContext_of_step_eq_child hs hres).state
        rw [state_incorporateChild] at state
        exact ih _ ((step_decreases fork running hs).2 child _ used hres) _ _
          (by rw [state]; exact back) run rfl
  · simp only [running] at hm
    subst hm
    cases run
    exact Valid.endFrame (evm := e) start

private theorem mapResult {α β : Type} {f : α → β} {x : Watch α} {r : β × Option DelegateTrace}
    (h : (f <$> x) s = .ok r) : ∃ y, x s = .ok y ∧ r = (f y.1, y.2) := by
  obtain ⟨y, ok, -⟩ := stateT_map_eq_ok h
  refine ⟨y, ok, ?_⟩
  simp only [Functor.map, StateT.map, ok, bind, Except.bind] at h
  cases h
  rfl

omit [LawfulGasMeter Meter] in
private theorem Ended.rollback {tx : TransactionState}
    (h : Ended authority original saved evm s) :
    Ended authority original saved (rollbackOnError tx evm) s := by
  unfold rollbackOnError
  split
  · exact fun t eq => ⟨(h t eq).1, fun fail => absurd fail
      (Option.isSome_iff_ne_none.mp ‹_›)⟩
  · exact h

omit [LawfulGasMeter Meter] in
private theorem precompile {n : Nat}
    {x : Except EvmError (Option (Evm fork Meter))}
    -- A precompile returns within the frame's gas budget.
    {used : ∀ e, x = .ok (some e) → GasMeter.gasHeld e.gas ≤ n}
    -- The idle frame has the same bound when no precompile runs.
    {idle : Evm fork Meter} {bound : GasMeter.gasHeld idle.gas ≤ n}
    {r : { e : Evm fork Meter // GasMeter.gasHeld e.gas ≤ n } × Option DelegateTrace}
    -- The dispatch either runs a precompile or returns the idle frame.
    (run : processMessageWith.match_1 fork
      (fun _ => Watch { e : Evm fork Meter // GasMeter.gasHeld e.gas ≤ n }) x
      (fun e h => StateT.pure ⟨e, used e h⟩) (fun _ => StateT.pure ⟨idle, bound⟩)
      (fun err _ => throw err) s = .ok r)
    -- The record agrees with the state before dispatch.
    (start : Valid authority original saved idle.state s)
    -- A precompile keeps the code table, code hashes and pending writes.
    (keeps : ∀ e, x = .ok (some e) → Same idle.state e.state) :
    -- Neither branch needs to update the trace.
    Ended authority original saved r.1.val r.2 := by
  rcases x with _ | _ | e <;> cases run
  · exact Valid.endFrame (evm := idle) start
  · exact Valid.endFrame (evm := e) (start.same (keeps e rfl))

private theorem message (hf : .hegota ≤ fork) (n : Nat) (msg : Message fork)
    (state : TransactionState) (sub : Substate) (meter : Meter) (held)
    (start : Valid authority original saved state s) {r}
    (run : processMessageWith (M := Watch) fork (fun e => modify (record authority e))
      msg state sub meter held s = .ok r) (gas : msg.gas = n) :
    Ended authority original saved r.1.val r.2 := by
  -- Each child call starts with less gas than the message that launched it.
  induction n using Nat.strongRecOn generalizing msg state sub meter s saved with
  | _ n ih =>
  have pre : Valid authority original saved (startState fork msg state) s := by
    have paris : Fork.paris ≤ fork := Nat.le_trans (show Fork.paris ≤ Fork.hegota by decide) hf
    rw [startState, ite_eq_right (Std.not_lt.mpr paris)]
    exact start
  rw [processMessageWith] at run
  obtain ⟨pair, inner, rfl⟩ := mapResult run
  apply Ended.rollback
  dsimp only at inner
  split at inner
  case' isTrue =>
    cases hmv : (startState fork msg state).moveEther fork msg.caller msg.currentTarget msg.value
    case' error =>
      simp [hmv, liftExcept, Except.mapError, bind, StateT.bind, throw, throwThe,
        MonadExceptOf.throw, StateT.lift, Except.bind] at inner
    simp only [hmv, liftExcept, Except.mapError, pure, bind, StateT.bind,
      StateT.pure, Except.bind, Except.pure] at inner
    replace pre := pre.same (.move hmv)
  case' isFalse =>
    simp only [pure, bind, StateT.bind, StateT.pure, Except.bind, Except.pure] at inner
  all_goals
    -- Neither native verification nor a precompile runs the instruction loop.
    cases hv : msg.codeAddress.filter (isProtocolVerifier fork) <;> simp only [hv] at inner
    case some => split at inner <;> cases inner <;> apply Valid.endFrame <;> exact pre
    cases hp : precompileAddress fork msg <;> simp only [hp] at inner
    case some =>
      split at inner
      · cases inner
        apply Valid.endFrame
        exact pre
      · refine precompile inner pre ?_
        intro e result
        have st := Same.static (staticStep_runPrecompile result)
        exact st
    · refine frame (bound := msg.gas) ?_ _ held pre inner
      intro caller child lt initial out observed noCreate
      cases ht : child.target <;> simp only [ht] at observed
      · right
        rw [noCreate ht] at observed
        exact outside observed
      · left
        have plain := processMessageWith_modify (record authority) child caller.state
          caller.substate.child (GasMeter.start child.gas child.reservoir : Meter)
          (Nat.le_of_eq (LawfulGasMeter.gasHeld_start _ _)) initial
        rw [observed] at plain
        exact ⟨fun _ ready => ih _ (gas ▸ lt) _ _ _ _ _ ready observed rfl,
          sameFailed plain.symm⟩

/-- On success the write commits the last observed delegate and leaves a positive nonce. -/
theorem write_of_observed (hf : .hegota ≤ fork)
    {msg : Message fork} {state : TransactionState} {sub : Substate} {meter : Meter} {held}
    {ended} {t : DelegateTrace}
    -- The observed call starts with an empty record.
    (run : processMessageWith (M := StateT (Option DelegateTrace) (Except EvmError)) fork
      (fun e => modify (record authority e)) msg state sub meter held (some {}) =
        .ok (ended, some t))
    -- The authority holds its original code and its nonce keeps the account alive.
    (raw : HoldsCode authority original state) (positive : 1 ≤ (state.getAccount authority).nonce)
    -- The call starts with no pending writes and returns successfully.
    (pending : state.pendingCode = ∅) (success : ended.val.error = none) :
    -- Apply the write used at the end of the top-level frame.
    let written := ended.val.state.writePendingCode fork
    -- The account still exists after the write.
    1 ≤ (written.getAccount authority).nonce ∧
      -- Its hash now names the observed code.
      (written.getAccount authority).codeHash = keccak256 (code original t.last) ∧
      -- Reading the bytes also needs the chosen hash to distinguish them.
      (keccak256 (code original t.last) ≠ EMPTY_CODE_HASH →
        IndicatorsApartFrom (code original t.last) →
        written.getCode (keccak256 (code original t.last)) = .ok (code original t.last)) := by
  have start : Valid authority original [] state (some {}) := by
    rintro _ eq
    cases eq
    exact ⟨rfl, by simp [pending]; rfl, raw.1, fun _ _ => raw.2⟩
  obtain ⟨entry, hash, read⟩ :=
    (message hf _ msg state sub meter held start run rfl t rfl).2 success
  have plain := processMessageWith_modify (record authority) msg state sub meter held (some {})
  rw [run] at plain
  -- The positive nonce rules out an absent account, which the write would skip.
  have nonce := Std.le_trans positive (nonce_le_processMessage
    (show processMessage fork msg state sub meter held = .ok ended from plain.symm) authority)
  obtain ⟨acc, present⟩ : ∃ acc, ended.val.state.getAccountOptional authority = some acc := by
    cases h : ended.val.state.getAccountOptional authority with
    | none => simp [TransactionState.getAccount, h, EMPTY_ACCOUNT] at nonce
    | some a => exact ⟨a, rfl⟩
  obtain ⟨hp, -, hw, -⟩ := TransactionState.writePendingCode_fields fork ended.val.state
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · rw [TransactionState.getAccount, getAccountOptional_writePendingCode _ hf, entry, present]
    rw [TransactionState.getAccount, present] at nonce
    cases t.last <;> exact nonce
  · rw [TransactionState.getAccount, getAccountOptional_writePendingCode _ hf, entry, present]
    rw [TransactionState.getAccount, present] at hash
    cases t.last
    · exact hash
    · rfl
  · simp only [TransactionState.getCode, hp, hw]
    exact read

end DelegateTrace

end EthLib.Execution.Evm
