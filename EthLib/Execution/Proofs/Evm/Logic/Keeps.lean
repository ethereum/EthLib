module

public import EthLib.Execution.Proofs.Evm.Logic.Route
public import EthLib.Execution.Proofs.State.Frame

/-!
# Proofs: an assumption on what the messages of a named set do to the state

A triple under an assumption says about a frame that ends a message only what the assumption says.

The assumption here says what the messages of a named set do to the state.

One set names the CALLs with no value that a code makes to an address.
-/

@[expose] public section

namespace EthLib.Execution.Evm.Logic

open EthLib.Base (Fork Address)
open State (TransactionState)

variable {fork : Fork} {Meter : Type} [GasMeter Meter]

/-! ## A state that reads as another, along a route -/

/-- Following a route keeps a state that reads as `S`. -/
theorem _root_.EthLib.Execution.State.TransactionState.ReadsAs.routeState
    {tx S : TransactionState} (h : TransactionState.ReadsAs tx S) (route : Route) :
    TransactionState.ReadsAs (Logic.routeState tx route) S := by
  rcases route with _ | ⟨d, _⟩
  · exact h
  · exact h.recordAccountRead d

/-- A state that reads as `S` gives each code the route that `S` gives it. -/
theorem Routes.of_readsAs {tx S : TransactionState} {c : ByteArray} {route : Route}
    (h : Routes fork S c route) (hreads : TransactionState.ReadsAs tx S) : Routes fork tx c route :=
  h.congr fun a => by
    rw [hreads.2, TransactionState.getAccount, TransactionState.getAccount,
      (hreads.1 a List.not_mem_nil).1]

/-! ## The calls that a code makes to an address -/

/-- `msg` is a CALL with no value to `to`, along the route that `S` gives, from the frame `caller`.

Its data, its gas and its reservoir may be any.

So may the frame `caller`, apart from its state. -/
def SentVia (message : Message fork) (S : TransactionState) (to : Address)
    (caller : Evm fork Meter) (msg : Message fork) : Prop :=
  -- The message runs the code that `to` holds in `S`, along its route.
  ∃ c route, S.getCode (S.getAccount to).codeHash = .ok c ∧ Routes fork S c route ∧
    -- The frame that sends it has a state that reads as `S`.
    TransactionState.ReadsAs caller.state S ∧
    -- The current account of `message` makes the call.
    msg.caller = message.currentTarget ∧ msg.currentTarget = to ∧ msg.target = some to ∧
    -- So the message runs the real code of the address, or its precompile, and not any code.
    msg.codeAddress = some (routeAddr to route) ∧ msg.code = routeCode c route ∧
    msg.disablePrecompiles = route.isSome ∧ msg.value = 0 ∧ msg.shouldTransferValue = true ∧
    -- It has the depth, the static flag, the block and the transaction of a call from `message`.
    msg.depth = message.depth + 1 ∧ msg.isStatic = message.isStatic ∧
    msg.blockEnv = message.blockEnv ∧ msg.txEnv = message.txEnv

/-- The message of a CALL with no value along a route is a call to its address. -/
theorem CallSends.sentVia {message : Message fork} {memory : ByteArray} {gas : Nat}
    -- The state and the substate before the call.
    {state : TransactionState} {substate : Substate}
    -- The operands of the call.
    {asked to inputStart inputSize outputStart outputSize : EthLib.Base.U256}
    -- The code of the callee, its route, the frame that the call leaves, and the message.
    {calleeCode : ByteArray} {route : Route} {caller : Evm fork Nat} {msg : Message fork}
    -- The state `state` holds the code `calleeCode` at the address that `to` names.
    (hcode : state.getCode (state.getAccount (EthLib.Base.toAddressMasked to)).codeHash =
      .ok calleeCode)
    -- In the state `state`, the route of that code is `route`.
    (hroute : Routes fork state calleeCode route)
    -- From `state`, the CALL sends `msg` along the route and leaves the frame `caller`.
    (h : CallSends .call message memory gas state substate asked to inputStart inputSize
      outputStart outputSize calleeCode route caller msg) :
    -- The message `msg` is sent via `state` to that address, from the frame `caller`.
    SentVia message state (EthLib.Base.toAddressMasked to) caller msg := by
  obtain ⟨hstate, -, -, -, m1, m2, m3, m4, m5, m6, -, m7, m8, m9, m10, m11, m12⟩ := h
  refine ⟨calleeCode, route, hcode, hroute, ?_, by simpa using m1, by simpa using m2,
    by simpa using m3, m4, m5, m6, by simpa using m7, by rw [m8]; rfl, m9, by rw [m10]; rfl,
    m11, m12⟩
  rw [hstate]
  exact (((TransactionState.ReadsAs.refl state).recordAccountRead _).routeState route)
    |>.recordAccountRead _

/-! ## What the messages of a set do to the state -/

/-- Each message of `S` that the runner ends with no error keeps the relation `R`.

`R` holds from the state of the frame that sends the message to the state of the frame that ends it.

It is an assumption on the runner, and so on the code that each message of `S` runs. -/
def KeepsOn {bound : Nat} (runChild : MessageRunner fork Meter bound)
    (S : Evm fork Meter → Message fork → Prop) (R : TransactionState → TransactionState → Prop) :
    Prop :=
  MeetsOk (fun caller message child => S caller message → child.error = none →
    R caller.state child.state) runChild

/-- A smaller set of messages and a weaker relation keep the assumption. -/
theorem KeepsOn.mono {bound : Nat} {runChild : MessageRunner fork Meter bound}
    {S S' : Evm fork Meter → Message fork → Prop}
    {R R' : TransactionState → TransactionState → Prop} (h : KeepsOn runChild S R)
    (smaller : ∀ caller message, S' caller message → S caller message)
    (weaker : ∀ tx tx', R tx tx' → R' tx tx') : KeepsOn runChild S' R' :=
  fun caller message lt ended ran hS halted =>
    weaker _ _ (h caller message lt ended ran (smaller caller message hS) halted)

/-- A runner that keeps the block state keeps it on every set of messages. -/
theorem _root_.EthLib.Execution.Evm.KeepsBlockState.keepsOn {bound : Nat}
    {runChild : MessageRunner fork Meter bound}
    (h : KeepsBlockState runChild) (S : Evm fork Meter → Message fork → Prop) :
    KeepsOn runChild S fun tx tx' => tx'.blockState = tx.blockState :=
  fun caller message lt ended ran _ _ => h caller message lt ended ran

end EthLib.Execution.Evm.Logic
