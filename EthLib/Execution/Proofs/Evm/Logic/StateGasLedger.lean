module

public import EthLib.Execution.Proofs.Evm.Call.ChargeSteps
public import EthLib.Execution.Proofs.Evm.Call.StaticMessage
public import EthLib.Execution.Proofs.Evm.Call.StateGasRestore
public import EthLib.Execution.Proofs.Evm.Call.ToDelete
public import EthLib.Execution.Proofs.Evm.Instructions.StorageStateGas
public import EthLib.Execution.Proofs.Evm.Logic.Code
public import EthLib.Execution.Proofs.Evm.Logic.MeterFrame
public import EthLib.Execution.Proofs.Evm.Logic.MeterRun
import EthLib.Execution.Proofs.Evm.Call.BlockState
import EthLib.Execution.Proofs.Evm.Call.Depth

/-!
# Proofs: the state gas that a run uses, step by step

Under the meter of [EIP-8037][eip8037], the state gas used less that of the fresh slots is a ledger.

From Glamsterdam, SSTORE keeps the ledger.

Each other instruction that is no call, creation or SELFDESTRUCT keeps the state gas and the slots.

A call that makes no new account adds the state gas that its child used to that of its caller.

A static message uses no state gas, so a run of code whose only call is STATICCALL keeps it.

A message whose only executed calls are DELEGATECALL or STATICCALL keeps it, even if it fails.

[eip8037]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-8037.md#specification
-/

@[expose] public section

namespace EthLib.Execution.Evm

open EthLib.Base (Address Bytes32 Fork U256 byteAtOrZero)
open EthLib.Execution.State (TransactionState)
open GasCosts

variable {fork : Fork}

/-- The state gas that a frame has used, less the state gas of a new slot per fresh slot. -/
def slotLedger (evm : Evm fork StateGasMeter) : Int :=
  -- A fresh slot holds a nonzero word that was zero before the transaction, over all accounts.
  evm.gas.stateGasUsed - STORAGE_SET_STATE_GAS * evm.state.freshSlots.card

/-- The frame `b` keeps the error, the state gas used and the fresh slots of the frame `a`. -/
def UsedKept (a b : Evm fork StateGasMeter) : Prop :=
  b.error = a.error ∧ b.gas.stateGasUsed = a.gas.stateGasUsed ∧
    b.state.freshSlots = a.state.freshSlots

/-- The frame `b` ends with no error only after a frame `a` with none, and keeps its ledger. -/
def LedgerKept (a b : Evm fork StateGasMeter) : Prop :=
  b.error = none → a.error = none ∧ slotLedger b = slotLedger a

/-! ## The relations -/

/-- A frame keeps its own ledger. -/
theorem LedgerKept.refl (evm : Evm fork StateGasMeter) : LedgerKept evm evm :=
  fun ok => ⟨ok, rfl⟩

/-- Two steps that keep the ledger keep it together. -/
theorem LedgerKept.trans {a b c : Evm fork StateGasMeter} (hab : LedgerKept a b)
    (hbc : LedgerKept b c) : LedgerKept a c := fun ok =>
  -- The middle frame has no error, so the first has none.
  let ⟨okb, hb⟩ := hbc ok
  let ⟨oka, ha⟩ := hab okb
  ⟨oka, hb.trans ha⟩

/-- A frame that keeps the state gas used and the fresh slots keeps the ledger. -/
theorem UsedKept.ledgerKept {a b : Evm fork StateGasMeter} (h : UsedKept a b) :
    LedgerKept a b := fun ok =>
  ⟨h.1 ▸ ok, by simp only [slotLedger, h.2.1, h.2.2]⟩

/-- An exceptional halt keeps the ledger of every frame: it ends with an error. -/
theorem ledgerKept_exceptionalHalt (a evm : Evm fork StateGasMeter) (e : EvmError) :
    LedgerKept a (exceptionalHalt evm e) := fun ok => by
  simp [exceptionalHalt] at ok

/-- A state with more reads has the same fresh slots. -/
theorem freshSlots_of_readsMore {tx tx' : TransactionState} (h : tx.ReadsMore tx') :
    tx'.freshSlots = tx.freshSlots := by
  -- The reads are the only fields that change.
  rw [h.rest]
  rfl

/-- Each part of an instruction that charges only execution gas keeps the state gas and slots. -/
theorem usedKept_chargeRules : ChargeRules (fork := fork) UsedKept where
  trans hab hbc := ⟨hbc.1.trans hab.1, hbc.2.1.trans hab.2.1, hbc.2.2.trans hab.2.2⟩
  static h gas error _ := ⟨error, by rw [gas], freshSlots_of_readsMore h.tracker⟩
  charge h := by
    -- A charge of execution gas lowers only the gas left.
    obtain ⟨-, rfl⟩ := StateGasMeter.charge_eq_ok_iff.mp h
    exact ⟨rfl, rfl, rfl⟩
  chargeMemory h := by
    -- So does the charge for memory, and the growth of memory leaves the state alone.
    obtain ⟨_, hm, rfl⟩ := chargeGasAndMemory_eq_ok_iff.mp h
    obtain ⟨-, rfl⟩ := StateGasMeter.charge_eq_ok_iff.mp hm
    exact ⟨rfl, rfl, rfl⟩
  -- Transient storage holds no slot.
  tstore _ _ _ _ := ⟨rfl, rfl, rfl⟩
  log _ _ := ⟨rfl, rfl, rfl⟩

/-! ## The instructions -/

/-- An instruction that is no SSTORE or SELFDESTRUCT keeps the state gas used and the slots.

It must end with no error, and calls and creations are no such instructions. -/
theorem usedKept_instruction {op : Op}
    {run : Evm fork StateGasMeter → Except EvmError (Evm fork StateGasMeter)}
    {evm after : Evm fork StateGasMeter} (sstore : op ≠ .sstore)
    (selfdestruct : op ≠ .selfdestruct) (hrun : instruction fork op = some run)
    (h : run evm = .ok after) (ok : after.error = none) : UsedKept evm after := by
  have rules := usedKept_chargeRules (fork := fork)
  apply instruction_cases hrun <;> intro hf
  -- These instructions charge only execution gas, write transient storage, or append a log.
  · exact rules.stackOnlyStep_keeps hf h
  · exact rules.controlFlowStep_keeps hf h
  · exact rules.memoryDataStep_keeps hf h
  -- REVERT ends with an error.
  · rcases rules.returnOpStep_keeps hf h with r | ⟨mid, -, -, rfl⟩
    · exact r
    · simp at ok
  · exact rules.environmentStep_keeps hf h
  · exact rules.accountStep_keeps hf h
  · cases op <;> simp only [storageStep, Option.some.injEq, reduceCtorEq] at hf <;> subst hf
    case sload => exact rules.sloadStep_keeps h
    case sstore => exact absurd rfl sstore
  · exact rules.transientStorageStep_keeps hf h
  · exact rules.logOpStep_keeps hf h
  · cases op <;> simp only [selfdestructOpStep, Option.some.injEq, reduceCtorEq] at hf
    exact absurd rfl selfdestruct

/-- SSTORE that ends with no error pops a key and a word, and writes the word at the key.

The write is to a state with more reads than the first frame. -/
private theorem sstoreStep_write {evm after : Evm fork StateGasMeter}
    -- SSTORE runs and ends with no error.
    (h : sstoreStep evm = .ok after) (ok : after.error = none) :
    -- It pops the key and then the word.
    ∃ word new e1 e2 tx, popWord evm = .ok (word, e1) ∧ popWord e1 = .ok (new, e2) ∧
      -- The write is to a state with more reads.
      evm.state.ReadsMore tx ∧
      -- The write at the key, in the current account, gives the state of the last frame.
      tx.setStorage evm.message.currentTarget (U256.toBeBytes word) new = .ok after.state ∧
      after.error = evm.error ∧
      -- The words of the slot before the transaction and now give the charge and the refill.
      after.gas.stateGasUsed = evm.gas.stateGasUsed +
        sstoreStateGas fork (tx.getStorageOriginal evm.message.currentTarget (U256.toBeBytes word))
          (tx.getStorage evm.message.currentTarget (U256.toBeBytes word)) new -
        sstoreStateRefill fork
          (tx.getStorageOriginal evm.message.currentTarget (U256.toBeBytes word))
          (tx.getStorage evm.message.currentTarget (U256.toBeBytes word)) new := by
  obtain ⟨-, word, e1, new, e2, h1, h2, -, h⟩ := sstoreStep_eq_ok h
  have rules := usedKept_chargeRules (fork := fork)
  have c2 := (popWord_sameContext h1).trans (popWord_sameContext h2)
  -- The pops, the access to the slot and the record of its read keep the state gas used.
  have pre := rules.trans (rules.trans (rules.popWord_keeps h1) (rules.popWord_keeps h2))
    (rules.trans (rules.accessStorageKey_keeps e2 e2.message.currentTarget (U256.toBeBytes word))
      (rules.recordStorageRead_keeps _ e2.message.currentTarget (U256.toBeBytes word)))
  obtain ⟨keys, hk⟩ := accessStorageKey_snd e2 e2.message.currentTarget (U256.toBeBytes word)
  dsimp only at h
  rw [hk] at h pre
  rcases h with ⟨e4, e5, st, h4, h5, -, hst, rfl⟩ | ⟨e, -, rfl⟩
  · -- The refill lowers the state gas used, the charge keeps it, and the state gas raises it.
    have g4 := (rules.chargeGas_keeps h4).2.1
    have err4 := (rules.chargeGas_keeps h4).1
    have s4 := (chargeGas_sameContext h4).state
    obtain ⟨gas5, hg5, h5⟩ := Base.bind_ok_iff.mp h5
    cases h5
    have g5 := StateGasMeter.stateGasUsed_chargeState hg5
    refine ⟨word, new, e1, e2, e2.state.recordStorageRead e2.message.currentTarget
      (U256.toBeBytes word), h1, h2, ?_, ?_, ?_, ?_⟩
    · rw [← c2.state]
      exact .recordStorageRead _ _ _
    · have hw := Base.mapError_ok_iff.mp hst
      rw [s4] at hw
      rw [← c2.message]
      exact hw
    · exact err4.trans pre.1
    · rw [← c2.message]
      simp only [advance] at g5 ⊢
      rw [g5, g4]
      have hr := StateGasMeter.stateGasUsed_refill e2.gas
        (sstoreStateRefill fork (e2.state.getStorageOriginal e2.message.currentTarget
          (U256.toBeBytes word)) (e2.state.getStorage e2.message.currentTarget
            (U256.toBeBytes word)) new)
      have hp := pre.2.1
      simp only [recordStorageRead] at hp
      simp only [refillStateGas, recordStorageRead, GasMeter.refill] at hr ⊢
      have hm := TransactionState.ReadsMore.recordStorageRead e2.state e2.message.currentTarget
        (U256.toBeBytes word)
      rw [hr, hp, hm.getStorage, hm.getStorageOriginal]
      omega
  · simp [exceptionalHalt] at ok

/-- SSTORE that ends with no error changes the state gas used by its charge less its refill.

The words of the slot are those of the first frame, at the key that SSTORE pops. -/
theorem stateGasUsed_sstoreStep {evm after : Evm fork StateGasMeter}
    -- SSTORE runs and ends with no error.
    (h : sstoreStep evm = .ok after) (ok : after.error = none) :
    -- It pops the key and then the word.
    ∃ word new e1 e2, popWord evm = .ok (word, e1) ∧ popWord e1 = .ok (new, e2) ∧
      -- The key and the account of the write.
      let key := U256.toBeBytes word
      let address := evm.message.currentTarget
      -- The words of the slot before the transaction and in the first frame.
      let original := evm.state.getStorageOriginal address key
      let current := evm.state.getStorage address key
      after.gas.stateGasUsed = evm.gas.stateGasUsed +
        sstoreStateGas fork original current new - sstoreStateRefill fork original current new := by
  obtain ⟨word, new, e1, e2, tx, h1, h2, more, -, -, hused⟩ := sstoreStep_write h ok
  refine ⟨word, new, e1, e2, h1, h2, ?_⟩
  -- The words read in the state with more reads are those of the first frame.
  simp only
  rw [hused, more.getStorage, more.getStorageOriginal]

/-- From Glamsterdam, SSTORE keeps the ledger. -/
theorem ledgerKept_sstoreStep (hfork : .glamsterdam ≤ fork) {evm after : Evm fork StateGasMeter}
    (h : sstoreStep evm = .ok after) : LedgerKept evm after := by
  intro ok
  obtain ⟨_, _, _, _, tx, -, -, more, hw, herr, hused⟩ := sstoreStep_write h ok
  refine ⟨herr ▸ ok, ?_⟩
  -- The charge less the refill pays for the fresh slots that the write adds.
  have hnet := sstoreStateGas_sub_sstoreStateRefill hfork hw
  have hfresh := freshSlots_of_readsMore more
  simp only [slotLedger, hused, ← hfresh]
  rw [Int.mul_sub] at hnet
  omega

/-- From Glamsterdam, each instruction that is no SELFDESTRUCT keeps the ledger.

Calls and creations are no such instructions. -/
theorem ledgerKept_instruction (hfork : .glamsterdam ≤ fork) {op : Op}
    {run : Evm fork StateGasMeter → Except EvmError (Evm fork StateGasMeter)}
    {evm after : Evm fork StateGasMeter} (selfdestruct : op ≠ .selfdestruct)
    (hrun : instruction fork op = some run) (h : run evm = .ok after) : LedgerKept evm after := by
  by_cases hs : op = .sstore
  · -- The instruction of SSTORE is its step.
    subst hs
    have : instruction (Meter := StateGasMeter) fork Op.sstore = some sstoreStep := rfl
    rw [this, Option.some.injEq] at hrun
    subst hrun
    exact ledgerKept_sstoreStep hfork h
  · exact fun ok => (usedKept_instruction hs selfdestruct hrun h ok).ledgerKept ok

/-! ## The calls -/

/-- What a step gives under the ledger: a frame that keeps it, or a child that adds its state gas.

The caller of the child has the state of the frame, with more reads.

A resume adds the state gas of a child that starts with the reservoir of the message.

The child must also have committed no state gas.

The resumed frame keeps the error of the frame, and has the state of the child. -/
def ResultLedger (evm : Evm fork StateGasMeter) : StepResult fork StateGasMeter → Prop
  | .next after => LedgerKept evm after
  | .child caller message resume => evm.state.ReadsMore caller.state ∧
      ∀ child after, resume child = .ok after → child.gas.grant = message.reservoir →
        child.gas.committed = 0 →
        after.error = evm.error ∧ after.state = child.state ∧
          after.gas.stateGasUsed = evm.gas.stateGasUsed + child.gas.stateGasUsed

/-- A payment of a call with no state gas for a new account keeps the state gas used. -/
private theorem usedKept_payCall {kind : CallKind} {call : CallOperands}
    {memoryCost extraGas subCall : Nat} {evm after : Evm fork StateGasMeter}
    (h : payCall kind call memoryCost extraGas 0 evm = .ok (subCall, after)) :
    UsedKept evm after := by
  have rules := usedKept_chargeRules (fork := fork)
  rcases payCall_steps h with ⟨-, e1, e2, h1, h2, h3, -⟩ | ⟨-, h1, -⟩
  · -- A charge of no state gas keeps the state gas used.
    have k2 : UsedKept e1 e2 := by
      obtain ⟨gas, hg, h2⟩ := Base.bind_ok_iff.mp h2
      cases h2
      exact ⟨rfl, by simpa using StateGasMeter.stateGasUsed_chargeState hg, rfl⟩
    exact rules.trans (rules.chargeGas_keeps h1) (rules.trans k2 (rules.chargeGas_keeps h3))
  · exact rules.chargeGas_keeps h1

/-- The calling frame of a call uses its reservoir as state gas, which its message takes. -/
private theorem stateGasUsed_callerFrame (evm : Evm fork StateGasMeter) (expandBy : Nat) :
    (callerFrame evm expandBy).gas.stateGasUsed = evm.gas.stateGasUsed + evm.gas.reservoir := by
  simp only [callerFrame, recordAccountRead, GasMeter.drain, StateGasMeter.drain,
    StateGasMeter.stateGasUsed]
  omega

/-- The end of a call with no state gas for a new account keeps the ledger, given its child.

The frame it ends from keeps the state gas used of `start`, and has its state with more reads. -/
private theorem resultLedger_finishCall {kind : CallKind} {call : CallOperands} {callee : Callee}
    {subCall expandBy : Nat} {start evm : Evm fork StateGasMeter}
    {result : StepResult fork StateGasMeter} (kept : UsedKept start evm)
    (more : start.state.ReadsMore evm.state)
    (h : finishCall kind call callee subCall 0 expandBy evm = .ok result) :
    ResultLedger start result := by
  have moreCaller : start.state.ReadsMore (callerFrame evm expandBy).state :=
    more.trans (staticStep_recordAccountRead _ _).tracker
  rcases finishCall_eq_ok h with ⟨-, ⟨after, rfl, -, hs⟩ | ⟨-, -, rfl⟩⟩
  · -- The frame gets back the reservoir, which it no longer uses as state gas.
    obtain ⟨stack, -, rfl⟩ := skipCall_eq_ok hs
    refine UsedKept.ledgerKept ⟨kept.1, ?_, freshSlots_of_readsMore moreCaller⟩
    have := kept.2.1
    simp only [advance, refillStateGas, callerFrame, recordAccountRead, GasMeter.refill,
      GasMeter.credit, GasMeter.drain, GasMeter.reservoir, StateGasMeter.cancel,
      StateGasMeter.start, StateGasMeter.refill, StateGasMeter.drain, StateGasMeter.stateGasUsed,
      Nat.zero_min] at this ⊢
    omega
  · refine ⟨moreCaller, fun child after hres hgrant hcommitted => ?_⟩
    obtain ⟨e, h1, h⟩ := Base.bind_ok_iff.mp hres
    cases h
    -- The caller takes back the child: its meter absorbs that of the child, and its state.
    have hgas : (incorporateChild fork (callerFrame evm expandBy) child).gas =
        StateGasMeter.absorb (callerFrame evm expandBy).gas child.gas child.error.isNone := by
      rw [incorporateChild_eq]
      rfl
    have herr : (incorporateChild fork (callerFrame evm expandBy) child).error = evm.error := by
      rw [incorporateChild_eq]
      rfl
    have hused := StateGasMeter.stateGasUsed_absorb_sub (callerFrame evm expandBy).gas child.gas
      child.error.isNone
    rw [hgrant, hcommitted, stateGasUsed_callerFrame, ← hgas] at hused
    have hres : GasMeter.reservoir evm.gas = evm.gas.reservoir := rfl
    simp only [callMessage, hres] at hused
    -- A failed child refills no state gas, as the call makes no new account.
    split at h1 <;>
      have c1 := pushWord_sameContext h1 <;>
      have k1 := (usedKept_chargeRules (fork := fork)).pushWord_keeps h1 <;>
      (try simp only [refillStateGas, GasMeter.refill, StateGasMeter.refill, Nat.zero_min]
        at c1 k1) <;>
      refine ⟨k1.1.trans (herr.trans kept.1), c1.state.trans (state_incorporateChild _ _), ?_⟩ <;>
      simp only [advance] <;> rw [k1.2.1] <;> have used := kept.2.1 <;>
      simp only [StateGasMeter.stateGasUsed] at hused used ⊢ <;> omega

/-- A call that makes no new account adds the state gas that its child used to its caller.

A static frame never makes one, since a CALL there with value fails. -/
theorem resultLedger_callStep {kind : CallKind} {evm : Evm fork StateGasMeter}
    {result : StepResult fork StateGasMeter}
    -- From a frame that is not static, the call pays no state gas for a new account.
    (hnew : ∀ call e1, popCallOperands kind evm = .ok (call, e1) → evm.message.isStatic = false →
      callNewAccountStateGas fork kind evm.state call = 0)
    -- The call gives the result `result`.
    (h : callStep kind evm = .ok result) :
    -- A frame that goes on keeps the ledger, and a resume adds the state gas of the child.
    ResultLedger evm result := by
  have rules := usedKept_chargeRules (fork := fork)
  rw [callStep_eq] at h
  obtain ⟨⟨call, e1⟩, h1, h⟩ := Base.bind_ok_iff.mp h
  dsimp only at h
  split at h
  · simp only [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
    cases h
  rename_i hnot
  obtain ⟨c1, -⟩ := staticStep_popCallOperands h1
  -- The pops, the access and the record of the read of the address keep the state gas used.
  have s3 := (c1.trans (staticStep_accessAddress e1 call.address)).trans
    (staticStep_recordAccountRead _ call.address)
  have hp : UsedKept evm e1 := by
    rw [popCallOperands_eq_ok h1]
    exact ⟨rfl, rfl, rfl⟩
  have k3 := rules.trans hp
    (rules.trans (rules.accessAddress_keeps e1 call.address)
      (rules.recordAccountRead_keeps _ call.address))
  obtain ⟨_, -, h⟩ := Base.bind_ok_iff.mp h
  rcases keepReads_eq_ok h with h | ⟨e, rfl⟩
  · obtain ⟨⟨callee, e4⟩, h4, h⟩ := Base.bind_ok_iff.mp h
    have s4 := s3.trans (staticStep_accessDelegation h4)
    have k4 : UsedKept evm e4 := rules.trans k3 (by
      rcases accessDelegation_steps h4 with ⟨-, rfl⟩ | ⟨-, rfl⟩
      · exact rules.refl _
      · exact rules.trans (rules.accessAddress_keeps _ _) (rules.recordAccountRead_keeps _ _))
    dsimp only at h
    rcases keepReads_eq_ok h with h | ⟨e, rfl⟩
    · obtain ⟨⟨subCall, e5⟩, h5, h⟩ := Base.bind_ok_iff.mp h
      -- The call makes no new account: CALL from a static frame sends no value here.
      have hnew : callNewAccountStateGas fork kind e4.state call = 0 := by
        cases hs : evm.message.isStatic
        · -- The steps before keep every account, so whether the target is alive.
          have alive : e4.state.isAccountAlive call.address =
              evm.state.isAccountAlive call.address := by
            simp only [TransactionState.isAccountAlive, (s4.state call.address (by simp)).1]
          have := hnew call e1 h1 hs
          unfold callNewAccountStateGas at this ⊢
          rw [alive]
          exact this
        · unfold callNewAccountStateGas
          split
          · rename_i hc
            obtain ⟨hfork, hk, hv, -⟩ := hc
            exact absurd ⟨hfork, hk, by rw [popCallOperands_eq_ok h1]; exact hs, hv⟩ hnot
          · rfl
      rw [hnew] at h5 h
      exact resultLedger_finishCall (rules.trans k4 (usedKept_payCall h5))
        (s4.trans (staticStep_payCall h5)).tracker h
    · exact ledgerKept_exceptionalHalt _ _ _
  · exact ledgerKept_exceptionalHalt _ _ _

/-! ## The steps -/

/-- The opcodes that the ledger follows: all but SELFDESTRUCT, the creations and most calls.

STATICCALL is the one call that the ledger follows, since its child is static.

The other calls send messages whose children may use state gas. -/
def ledgerOp : Op → Bool
  | .call | .callcode | .delegatecall | .create | .create2 | .selfdestruct => false
  | _ => true

/-- An opcode that the ledger follows and that may send a message runs STATICCALL. -/
theorem messageInstruction_of_ledgerOp {op : Op}
    {run : Evm fork StateGasMeter → Except EvmError (StepResult fork StateGasMeter)}
    (hop : ledgerOp op = true) (hrun : messageInstruction fork op = some run) :
    run = callStep .staticcall := by
  cases op <;> simp_all [ledgerOp, messageInstruction, callInstruction, callInstructionFor,
    createInstruction]

/-- A child that keeps the ledger: it uses the state gas of its change to the fresh slots.

It starts with the reservoir of its message, and commits no state gas. -/
def ChildLedger (caller : Evm fork StateGasMeter) (message : Message fork)
    (child : Evm fork StateGasMeter) : Prop :=
  child.gas.grant = message.reservoir ∧ child.gas.committed = 0 ∧
    child.gas.stateGasUsed =
      STORAGE_SET_STATE_GAS * ((child.state.freshSlots.card : Int) - caller.state.freshSlots.card)

/-- A resume from a child that keeps the ledger keeps the ledger of the frame. -/
theorem ResultLedger.resume {evm caller child after : Evm fork StateGasMeter}
    {message : Message fork}
    {resume : Evm fork StateGasMeter → Except EvmError (Evm fork StateGasMeter)}
    -- The step sends the message, and its child keeps the ledger.
    (h : ResultLedger evm (.child caller message resume))
    (hchild : ChildLedger caller message child)
    -- The frame resumes from the child.
    (hres : resume child = .ok after) : LedgerKept evm after := by
  obtain ⟨more, hr⟩ := h
  obtain ⟨err, st, used⟩ := hr child after hres hchild.1 hchild.2.1
  refine fun ok => ⟨err ▸ ok, ?_⟩
  -- The caller has the fresh slots of the frame, and the resumed frame those of the child.
  have hc := hchild.2.2
  have hfresh := freshSlots_of_readsMore more
  simp only [slotLedger, used, st]
  rw [hfresh, Int.mul_sub] at hc
  omega

/-- From Glamsterdam, a step keeps the ledger, given its child.

The frame is static, or the opcode at its counter is one that the ledger follows. -/
theorem resultLedger_step (hfork : .glamsterdam ≤ fork) {evm : Evm fork StateGasMeter}
    {result : StepResult fork StateGasMeter}
    -- The frame is static, or the opcode at its counter is one that the ledger follows.
    (allowed : evm.message.isStatic = true ∨ ∀ (inside : evm.pc < evm.code.size) (op : Op),
      Op.ofByte fork evm.code[evm.pc] = some op → ledgerOp op = true)
    -- The step gives the result `result`.
    (h : step fork evm = .ok result) :
    -- A frame that goes on keeps the ledger, and a resume adds the state gas of the child.
    ResultLedger evm result := by
  rcases step_eq_ok_iff.mp h with ⟨-, rfl⟩ |
    ⟨inside, op, decoded, ⟨run, after, hrun, hr, rfl⟩ | ⟨run, -, hcall, hr⟩⟩
  · -- Past the end of the code, the frame stops as STOP does.
    exact UsedKept.ledgerKept ⟨rfl, rfl, rfl⟩
  · -- From Glamsterdam, SELFDESTRUCT fails at once in a static frame.
    have hs : op ≠ .selfdestruct := by
      rintro rfl
      rcases allowed with static | follows
      · have : instruction (Meter := StateGasMeter) fork Op.selfdestruct =
            some (selfdestructStep fork) := rfl
        rw [this, Option.some.injEq] at hrun
        subst hrun
        rw [selfdestructStep_eq_error_of_isStatic _ hfork static] at hr
        cases hr
      · exact absurd (follows inside .selfdestruct decoded) (by decide)
    exact ledgerKept_instruction hfork hs hrun hr
  · rcases allowed with static | follows
    · -- A static frame makes no creation, and its calls make no new account.
      rcases messageInstruction_eq_some hcall with ⟨kind, rfl⟩ | ⟨kind, rfl⟩
      · exact resultLedger_callStep (fun _ _ _ hs => by rw [static] at hs; cases hs) hr
      · exact absurd hr (createStep_ne_ok_of_isStatic static)
    · -- STATICCALL makes no new account.
      rw [messageInstruction_of_ledgerOp (follows inside op decoded) hcall] at hr
      exact resultLedger_callStep (fun _ _ _ _ => by simp [callNewAccountStateGas]) hr

/-! ## Static messages -/

/-- The frame `b` keeps the created accounts of `a`, and its state gas used if it has no error. -/
private def StaticUsed (a b : Evm fork StateGasMeter) : Prop :=
  b.state.createdAccounts = a.state.createdAccounts ∧
    (b.error = none → a.error = none ∧ b.gas.stateGasUsed = a.gas.stateGasUsed)

/-- From Glamsterdam, a run of a static frame keeps its state gas used and created accounts.

Each static message that it sends must use no state gas and keep the state, up to reads. -/
private theorem staticUsed_runFrame (hfork : .glamsterdam ≤ fork) {bound : Nat}
    {runChild : MessageRunner fork StateGasMeter bound}
    -- A static message of a static caller ends in a frame that uses no state gas.
    (runs : ∀ {caller : Evm fork StateGasMeter} {message : Message fork}
      {lt : message.gas < bound} {c : Evm fork StateGasMeter}
      {used : GasMeter.gasHeld c.gas ≤ message.gas},
      StaticFrame caller → StaticMessage caller.state message →
      runChild caller message lt = .ok ⟨c, used⟩ →
      -- That frame starts with the reservoir of the message, and commits nothing.
      c.gas.grant = message.reservoir ∧ c.gas.committed = 0 ∧ c.gas.stateGasUsed = 0 ∧
        -- It keeps the created accounts, every account, and the block state.
        c.state.createdAccounts = caller.state.createdAccounts ∧
        TouchesOnly [] caller.state c.state ∧ c.state.blockState = caller.state.blockState)
    -- The frame is static, and its run ends in `after`.
    {evm after : Evm fork StateGasMeter} {within : GasMeter.gasHeld evm.gas ≤ bound}
    (hf : StaticFrame evm)
    -- The run ends in `after`.
    (h : runFrame (step fork) (step_decreases fork) bound runChild evm within = .ok after) :
    -- The run keeps the created accounts, and the state gas used when it ends with no error.
    StaticUsed evm after := by
  revert hf h
  refine runFrame_induct
    (motive := fun evm _ r => StaticFrame evm → r = .ok after → StaticUsed evm after)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ evm within
  · intro _ _ _ _ _ _ _ h
    cases h
  · -- An exceptional halt keeps the state, and ends with an error.
    intro e _ _ error _ _ _ h
    cases h
    exact ⟨rfl, fun ok => by simp [exceptionalHalt] at ok⟩
  · intro e _ _ next hstep _ ih hf h
    have r : StaticStep e next := staticTouchResult_step hf.1 hf.2.1 hf.2.2 hstep
    have l : LedgerKept e next := resultLedger_step hfork (.inl hf.1) hstep
    obtain ⟨c, u⟩ := ih (StaticFrame.of_staticStep r hf) h
    refine ⟨c.trans r.created, fun ok => ?_⟩
    obtain ⟨okn, hu⟩ := u ok
    obtain ⟨oke, hl⟩ := l okn
    -- A static step keeps the fresh slots, so the ledger gives the state gas used.
    refine ⟨oke, hu.trans ?_⟩
    simp only [slotLedger, freshSlots_of_readsMore r.tracker] at hl
    omega
  · intro _ _ _ _ _ _ _ _ _ _ _ h
    cases h
  · intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h
    cases h
  · intro e _ _ _ _ _ _ _ _ _ _ error _ _ _ h
    cases h
    exact ⟨rfl, fun ok => by simp [exceptionalHalt] at ok⟩
  · intro e _ _ caller message resume hstep _ child _ hran after' resumed _ ih hf h
    have t : StaticTouchChild e caller message resume :=
      staticTouchResult_step hf.1 hf.2.1 hf.2.2 hstep
    obtain ⟨c0, hmsg, touch⟩ := t
    obtain ⟨hg, hcm, hu0, hcr, hto, hbs⟩ := runs (StaticFrame.of_staticStep c0 hf) hmsg hran
    have ts := touch [] child after' resumed hto hbs (by simp)
    -- The resumed frame adds the state gas of the child, which is 0, and has its state.
    have rl : ResultLedger e (.child caller message resume) :=
      resultLedger_step hfork (.inl hf.1) hstep
    obtain ⟨err, st, used⟩ := rl.2 child after' resumed hg hcm
    obtain ⟨c, u⟩ := ih (StaticFrame.of_touchStep ts hf) h
    refine ⟨c.trans (by rw [st, hcr, c0.created]), fun ok => ?_⟩
    obtain ⟨oka, hu⟩ := u ok
    exact ⟨err ▸ oka, by rw [hu, used, hu0, Int.add_zero]⟩
  · intro _ _ _ _ h
    cases h
    exact ⟨rfl, fun ok => ⟨ok, rfl⟩⟩

/-- The meter that a message starts with has used no state gas. -/
theorem StateGasMeter.stateGasUsed_start (gas reservoir : Nat) :
    (StateGasMeter.start gas reservoir).stateGasUsed = 0 := by
  simp [StateGasMeter.stateGasUsed, StateGasMeter.start]

/-- A message that fails, from the meter it starts with, uses no state gas.

It reverts or halts, which rolls the state gas back to the start. -/
theorem stateGasUsed_processMessage_of_error {message : Message fork}
    {state : TransactionState} {substate : Substate}
    {held : GasMeter.gasHeld (GasMeter.start (Meter := StateGasMeter) message.gas
      message.reservoir) ≤ message.gas}
    {ended : { evm : Evm fork StateGasMeter // GasMeter.gasHeld evm.gas ≤ message.gas }}
    -- The message runs from the meter it starts with, to the frame `ended`.
    (h : processMessage fork message state substate
      (GasMeter.start message.gas message.reservoir) held = .ok ended)
    -- The frame has an error.
    (failed : ended.val.error ≠ none) :
    -- It has used no state gas.
    ended.val.gas.stateGasUsed = 0 := by
  obtain ⟨hspill, hres⟩ := StateGasMeter.processMessage_of_error h failed
  have hg := StateGasMeter.processMessage_grant h
  have hc := StateGasMeter.processMessage_committed h
  simp only [GasMeter.start, StateGasMeter.start] at hres hg hc
  simp only [StateGasMeter.stateGasUsed, hspill, hres, hg, hc]
  omega

/-- From Glamsterdam, a static message keeps the created accounts.

It uses no state gas if it ends with no error.

It is the induction on the gas of the message behind the theorem below. -/
private theorem processMessage_staticUsed (hfork : .glamsterdam ≤ fork) :
    -- A gas `n`, a message, a state, and a substate.
    ∀ (n : Nat) (message : Message fork) (state : TransactionState) (substate : Substate)
      (held : GasMeter.gasHeld (GasMeter.start (Meter := StateGasMeter) message.gas
        message.reservoir) ≤ message.gas),
      -- The message has gas `n` and is a static message of the state.
      message.gas = n → StaticMessage state message →
      -- It runs from the meter it starts with, to the frame `ended`.
      ∀ ended, processMessage fork message state substate
        (GasMeter.start message.gas message.reservoir) held = .ok ended →
      -- The frame keeps the created accounts, and uses no state gas if it has no error.
      ended.val.state.createdAccounts = state.createdAccounts ∧
        (ended.val.error = none → ended.val.gas.stateGasUsed = 0) := by
  have paris : .paris ≤ fork := Nat.le_trans (by decide) hfork
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro message state substate held hn hmsg ended h
    -- The child messages that the frame sends have less gas, so the induction covers them.
    have runs : ∀ {caller : Evm fork StateGasMeter} {message' : Message fork}
        {lt : message'.gas < message.gas} {c : Evm fork StateGasMeter}
        {used : GasMeter.gasHeld c.gas ≤ message'.gas},
        StaticFrame caller → StaticMessage caller.state message' →
        processRunner fork message.gas caller message' lt = .ok ⟨c, used⟩ →
        c.gas.grant = message'.reservoir ∧ c.gas.committed = 0 ∧ c.gas.stateGasUsed = 0 ∧
          c.state.createdAccounts = caller.state.createdAccounts ∧
          TouchesOnly [] caller.state c.state ∧ c.state.blockState = caller.state.blockState := by
      intro caller message' lt c used _ hm hrun
      dsimp only [processRunner] at hrun
      split at hrun
      · obtain ⟨hcr, hok⟩ := ih message'.gas (by omega) message' caller.state _ _ rfl hm _ hrun
        have hg := StateGasMeter.processMessage_grant hrun
        have hc := StateGasMeter.processMessage_committed hrun
        simp only [GasMeter.start, StateGasMeter.start] at hg hc
        obtain ⟨so, hbs⟩ := processMessage_static paris message'.gas message' caller.state _ _ _
          rfl hm _ hrun
        refine ⟨hg, hc, ?_, hcr, TouchesOnly.of_sameOutside so, hbs⟩
        by_cases herr : c.error = none
        · exact hok herr
        · exact stateGasUsed_processMessage_of_error hrun herr
      · -- A static message has a target, so it is no creation.
        have := hm.2.1
        simp_all
    rw [processMessage_unfold] at h
    obtain ⟨ended0, hdo, rolled⟩ := Base.map_ok_iff.mp h
    obtain ⟨t0, ht0, -, -⟩ := touchesOnly_startState message state
    have hmsg0 : StaticMessage (startState fork message state) message :=
      StaticMessage.of_touchesOnly ht0 hmsg
    -- The frame of the message keeps the created accounts, and uses no state gas.
    have core : ended0.val.state.createdAccounts = state.createdAccounts ∧
        (ended0.val.error = none → ended0.val.gas.stateGasUsed = 0) := by
      dsimp only at hdo
      split at hdo
      all_goals obtain ⟨state1, hm, hdo⟩ := Base.bind_ok_iff.mp hdo
      all_goals
        have hS1 : state1.createdAccounts = state.createdAccounts ∧
            StaticMessage state1 message := by
          first
          | (have ht := ‹message.shouldTransferValue = true ∧ message.value ≠ 0›
             have hm' := Base.mapError_ok_iff.mp hm
             obtain ⟨hcaller, hcode⟩ := hmsg0.2.2.2 ht.1 ht.2
             rw [hcaller] at hm'
             exact ⟨(TransactionState.createdAccounts_moveEther hm').trans
                 (createdAccounts_startState _ _),
               StaticMessage.of_sameOutside
                 (TransactionState.sameOutside_moveEther_self hcode hm') hmsg0⟩)
          | (cases hm
             exact ⟨createdAccounts_startState _ _, hmsg0⟩)
      all_goals
        obtain ⟨hc1, hmsg1⟩ := hS1
        rcases hpa : precompileAddress fork message with _ | addr
        · simp only [hpa] at hdo
          split at hdo
          · cases hdo
          · rename_i after hrun
            cases hdo
            obtain ⟨hc, hu⟩ := staticUsed_runFrame hfork
              (runChild := processRunner fork message.gas) (fun hf hm hr => runs hf hm hr)
              (StaticFrame.start hmsg1 _ _) hrun
            refine ⟨hc.trans hc1, fun ok => ?_⟩
            rw [(hu ok).2]
            exact StateGasMeter.stateGasUsed_start _ _
        · simp only [hpa] at hdo
          split at hdo
          · cases hdo
            exact ⟨hc1, fun _ => StateGasMeter.stateGasUsed_start _ _⟩
          · split at hdo
            · rename_i after hrp
              cases hdo
              -- A precompile charges only execution gas, or halts.
              refine ⟨(staticStep_runPrecompile hrp).created.trans hc1, fun ok => ?_⟩
              rcases runPrecompile_eq_some_iff.mp hrp with
                ⟨_, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ | ⟨_, gas, _, hg, rfl⟩
              · simp [exceptionalHalt] at ok
              · simp [exceptionalHalt] at ok
              · obtain ⟨-, rfl⟩ := StateGasMeter.charge_eq_ok_iff.mp hg
                exact StateGasMeter.stateGasUsed_start _ _
            · cases hdo
              exact ⟨hc1, fun _ => StateGasMeter.stateGasUsed_start _ _⟩
    have hval := congrArg Subtype.val rolled
    simp only at hval
    rw [← hval]
    -- A rollback keeps the created accounts and the error, and with no error the frame.
    refine ⟨(createdAccounts_rollbackOnError state ended0.val).1.trans core.1, fun ok => ?_⟩
    rcases rollbackOnError_cases state ended0.val with ⟨herr, hr⟩ | ⟨herr, hr⟩ <;>
      rw [hr] at ok ⊢
    · have : ended0.val.error = none := ok
      simp [this] at herr
    · exact core.2 herr

/-- Two states with the same words, now and before the transaction, have the same fresh slots. -/
theorem freshSlots_congr {tx tx' : TransactionState}
    (storage : ∀ address key, tx'.getStorage address key = tx.getStorage address key)
    (original : ∀ address key,
      tx'.getStorageOriginal address key = tx.getStorageOriginal address key) :
    tx'.freshSlots = tx.freshSlots := by
  ext ⟨address, key⟩
  simp only [TransactionState.mem_freshSlots, storage, original]

/-- From Glamsterdam, a static message uses no state gas, and keeps the fresh slots. -/
theorem processMessage_static_ledger (hfork : .glamsterdam ≤ fork) {message : Message fork}
    {state : TransactionState} {substate : Substate}
    {held : GasMeter.gasHeld (GasMeter.start (Meter := StateGasMeter) message.gas
      message.reservoir) ≤ message.gas}
    {ended : { evm : Evm fork StateGasMeter // GasMeter.gasHeld evm.gas ≤ message.gas }}
    -- The message is a static message of the state.
    (hmsg : StaticMessage state message)
    -- It runs from the meter it starts with, to the frame `ended`.
    (h : processMessage fork message state substate
      (GasMeter.start message.gas message.reservoir) held = .ok ended) :
    -- The frame has used no state gas, and has the fresh slots of the state.
    ended.val.gas.stateGasUsed = 0 ∧ ended.val.state.freshSlots = state.freshSlots := by
  obtain ⟨hcr, hok⟩ :=
    processMessage_staticUsed hfork message.gas message state substate held rfl hmsg ended h
  obtain ⟨so, hbs⟩ := processMessage_static (Nat.le_trans (by decide) hfork) message.gas message
    state substate _ held rfl hmsg ended h
  refine ⟨?_, freshSlots_congr (fun address key => (so address (by simp)).2.1 key) ?_⟩
  · by_cases herr : ended.val.error = none
    · exact hok herr
    · exact stateGasUsed_processMessage_of_error h herr
  · -- The words before the transaction depend on the created accounts and the block state.
    intro address key
    simp only [TransactionState.getStorageOriginal, hcr, hbs]

/-- From Glamsterdam, the runner of messages ends each static message in a child with a ledger. -/
theorem processRunner_childLedger (hfork : .glamsterdam ≤ fork) (bound : Nat) :
    RunnerEnsures (fun caller message child =>
        StaticMessage caller.state message → ChildLedger caller message child)
      (processRunner (Meter := StateGasMeter) fork bound) := by
  intro caller message _ ended hrun hmsg
  dsimp only [processRunner] at hrun
  split at hrun
  · obtain ⟨hu, hfresh⟩ := processMessage_static_ledger hfork hmsg hrun
    have hg := StateGasMeter.processMessage_grant hrun
    have hc := StateGasMeter.processMessage_committed hrun
    simp only [GasMeter.start, StateGasMeter.start] at hg hc
    exact ⟨hg, hc, by rw [hu, hfresh]; simp⟩
  · have := hmsg.2.1
    simp_all

/-- Neither STATICCALL nor DELEGATECALL transfers value to its child. -/
private theorem callStep_noTransfer {kind : CallKind} {evm caller : Evm fork StateGasMeter}
    {message : Message fork}
    {resume : Evm fork StateGasMeter → Except EvmError (Evm fork StateGasMeter)}
    -- The call takes no value operand.
    (noValue : kind.sendsValue = false)
    -- The call sends a child message.
    (h : callStep kind evm = .ok (.child caller message resume)) :
    -- The message is a call, not a creation.
    message.target ≠ none ∧
      -- It moves no value, even if it inherits a nonzero value.
      ¬ (message.shouldTransferValue = true ∧ message.value ≠ 0) ∧
      -- STATICCALL also guarantees a static child.
      (kind = .staticcall → StaticMessage caller.state message) := by
  rw [callStep_eq] at h
  obtain ⟨⟨call, e1⟩, h1, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨-, hv⟩ := staticStep_popCallOperands h1
  dsimp only at h
  split at h
  · simp only [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
    cases h
  obtain ⟨_, -, h⟩ := Base.bind_ok_iff.mp h
  rcases keepReads_eq_ok h with h | ⟨_, he⟩
  · obtain ⟨⟨callee, e4⟩, h4, h⟩ := Base.bind_ok_iff.mp h
    dsimp only at h
    rcases keepReads_eq_ok h with h | ⟨_, he⟩
    · obtain ⟨⟨subCall, e5⟩, h5, h⟩ := Base.bind_ok_iff.mp h
      rcases finishCall_eq_ok h with ⟨-, ⟨_, hr, -⟩ | ⟨-, -, hr⟩⟩
      · cases hr
      · cases hr
        refine ⟨by simp, ?_, ?_⟩
        · -- DELEGATECALL has no value operand (EIP-7, Specification).
          -- It keeps its caller's value (EIP-7, Notes on sender).
          by_cases hk : kind = .delegatecall <;> simp [hk, hv noValue]
        intro hk
        subst kind
        -- The calling frame keeps every account of the frame before the delegation.
        have s5 : ∀ n, StaticStep _ (callerFrame e5 n) := fun _ =>
          ((staticStep_accessDelegation h4).trans (staticStep_payCall h5)).trans
            ⟨.recordAccountRead _ _, rfl, rfl, rfl, rfl, rfl, rfl, .refl _, rfl⟩
        refine ⟨by simp, rfl, fun nonempty => ?_, fun _ hvalue => ?_⟩
        · simp only [code_callMessage] at nonempty
          simp only [currentTarget_callMessage, or_true, ite_true]
          rw [getAccount_of_staticStep (s5 _)]
          exact accessDelegation_codeHash_ne h4 nonempty
        · -- STATICCALL sends no value.
          simp [hv rfl] at hvalue
    · cases he
  · cases he

/-- STATICCALL sends a static message of the state of its calling frame. -/
theorem staticMessage_callStep_staticcall {evm caller : Evm fork StateGasMeter}
    {message : Message fork}
    {resume : Evm fork StateGasMeter → Except EvmError (Evm fork StateGasMeter)}
    (h : callStep .staticcall evm = .ok (.child caller message resume)) :
    StaticMessage caller.state message :=
  (callStep_noTransfer rfl h).2.2 rfl

/-- A step on an opcode that the ledger follows sends only a static message. -/
theorem staticMessage_of_step_child {evm caller : Evm fork StateGasMeter} {message : Message fork}
    {resume : Evm fork StateGasMeter → Except EvmError (Evm fork StateGasMeter)}
    -- The opcode at the counter is one that the ledger follows.
    (allowed : ∀ (inside : evm.pc < evm.code.size) (op : Op),
      Op.ofByte fork evm.code[evm.pc] = some op → ledgerOp op = true)
    -- The step sends a message.
    (h : step fork evm = .ok (.child caller message resume)) :
    -- The message is a static message of the state of its calling frame.
    StaticMessage caller.state message := by
  rcases step_eq_ok_iff.mp h with ⟨-, hr⟩ |
    ⟨inside, op, decoded, ⟨_, _, -, -, hr⟩ | ⟨run, -, hcall, hr⟩⟩
  · cases hr
  · cases hr
  · rw [messageInstruction_of_ledgerOp (allowed inside op decoded) hcall] at hr
    exact staticMessage_callStep_staticcall hr

/-- Each opcode of the code is one that the ledger follows. -/
def LedgerCode (code : ByteArray) : Bool :=
  (opcodePositions code).all fun pc => (Op.decode (byteAtOrZero code pc)).all ledgerOp

/-- A frame whose code the ledger follows, with the ledger `k` while it has no error. -/
def LedgerAt (k : Int) (evm : Evm fork StateGasMeter) : Prop :=
  LedgerCode evm.code = true ∧ (evm.error = none → slotLedger evm = k)

/-- A frame that covers another has its counter and its code. -/
private theorem pc_code_of_meterCovers {low : Evm fork Nat} {high : Evm fork StateGasMeter}
    (h : Logic.MeterCovers low high) : high.pc = low.pc ∧ high.code = low.code := by
  rcases h.2 with ⟨_, -, rfl⟩ | ⟨⟨_, _, same, -⟩, -⟩
  · exact ⟨rfl, rfl⟩
  · exact ⟨congrArg Evm.pc same, congrArg Evm.code same⟩

/-- From Glamsterdam, a step from a frame that covers a ready frame keeps the ledger.

Each child of a static message must keep the ledger. -/
theorem ledgerAt_stepBy (hfork : .glamsterdam ≤ fork)
    {calleeH : Evm fork StateGasMeter → Message fork → Evm fork StateGasMeter → Prop}
    -- A frame that ends a static message under the assumption keeps the ledger.
    (child : ∀ caller message child, calleeH caller message child →
      StaticMessage caller.state message → ChildLedger caller message child)
    -- The ledger, and a runner of messages that meets the assumption.
    (k : Int) {bound : Nat} {runChild : MessageRunner fork StateGasMeter bound}
    -- The runner meets the assumption.
    (meets : Logic.MeetsOk calleeH runChild)
    -- A running frame of checked code, and a frame that covers it.
    {low : Evm fork Nat} {a b : Evm fork StateGasMeter} (ready : Logic.MeterReady low)
    -- The ready frame runs, and the frame `a` covers it.
    (running : low.running = true) (covers : Logic.MeterCovers low a)
    -- That frame steps to `b`.
    (h : Logic.StepBy fork bound runChild a b) :
    -- The step keeps the code and the ledger.
    LedgerAt k a → LedgerAt k b := by
  rintro ⟨code, ledger⟩
  refine ⟨by rw [h.keepsCode.1]; exact code, ?_⟩
  obtain ⟨hpc, hcode⟩ := pc_code_of_meterCovers covers
  -- The opcode at the counter is at an opcode position, so the ledger follows it.
  have allowed : ∀ (inside : a.pc < a.code.size) (op : Op),
      Op.ofByte fork a.code[a.pc] = some op → ledgerOp op = true := by
    intro inside op decoded
    have boundary := (ready.2.2 running).resolve_left (by rw [← hpc, ← hcode]; omega)
    have hd := (Option.filter_eq_some_iff.mp decoded).1
    rw [← Base.byteAtOrZero_of_lt inside, hpc, hcode] at hd
    have hall := List.all_eq_true.mp code low.pc (by rw [hcode]; exact boundary)
    rw [hcode, hd] at hall
    simpa using hall
  cases h with
  | step hs =>
    cases hs with
    | next _ hstep =>
      intro ok
      obtain ⟨oka, hl⟩ := (resultLedger_step hfork (.inr allowed) hstep : LedgerKept a b) ok
      exact hl.trans (ledger oka)
    | halt => intro ok; simp [exceptionalHalt] at ok
  | child _ hstep lt hran hres =>
    -- The step runs STATICCALL, whose message is static.
    have rl := resultLedger_step hfork (.inr allowed) hstep
    intro ok
    obtain ⟨oka, hl⟩ := ResultLedger.resume rl
      (child _ _ _ (meets _ _ lt _ hran) (staticMessage_of_step_child allowed hstep)) hres ok
    exact hl.trans (ledger oka)
  | childHalt => intro ok; simp [exceptionalHalt] at ok

namespace Logic

/-- From Glamsterdam, a specification over code that the ledger follows carries with its ledger.

Under the state gas meter, a frame that stops with no error has the ledger of its start. -/
theorem SpecOn.coveredLedger (hfork : .glamsterdam ≤ fork)
    {callee : Evm fork Nat → Message fork → Evm fork Nat → Prop}
    -- Take the assumption on the frames that end messages under the state gas meter.
    {calleeH : Evm fork StateGasMeter → Message fork → Evm fork StateGasMeter → Prop}
    -- Take the messages on which the runner under one counter may fail.
    {S : Evm fork Nat → Message fork → Prop}
    -- Take the pre- and postcondition, and the specification under one counter.
    {P Q : Evm fork Nat → Prop} (h : SpecOn fork callee S P Q)
    -- Each frame of the precondition has checked code.
    (ready : ∀ low, P low → SupportedCode low.code = true ∧
      -- Its flags of jump destinations are those of the scan of its code.
      low.validJumpDestinations = validJumpDestinations low.code ∧
      -- Its counter is past the end of the code, or at an opcode position.
      (low.code.size ≤ low.pc ∨ low.pc ∈ opcodePositions low.code) ∧
      -- It has no error.
      low.error = none)
    -- The frames of the postcondition have no error, or a revert.
    (ends : ∀ low, Q low → Carried low.error)
    -- A frame that ends a covering message meets the assumption under one counter, gas capped.
    (compat : ∀ caller caller' message message' child, FollowsMeter caller caller' →
      MessageCovers message message' → message'.gas < 2 ^ 256 → calleeH caller' message' child →
      callee caller message (lowerMeter child message))
    -- A frame that ends a static message under the assumption keeps the ledger.
    (child : ∀ caller message child, calleeH caller message child →
      StaticMessage caller.state message → ChildLedger caller message child)
    -- The ledger at the start.
    (k : Int) :
    -- Frames covering `P` with code that the ledger follows and the ledger `k` stop with it.
    SpecOn (Meter := StateGasMeter) fork calleeH (CoversMessage S)
      (fun high => Covered P high ∧ LedgerAt k high) fun high => Covered Q high ∧ LedgerAt k high :=
  SpecOn.coveredWith h ready ends compat fun meets _ _ _ ready running covers step =>
    ledgerAt_stepBy hfork child k meets ready running covers step

/-- From Glamsterdam, a specification under an assumption carries with its ledger.

Its code must be one that the ledger follows. -/
theorem SpecUnder.coveredLedger (hfork : .glamsterdam ≤ fork)
    {callee : Evm fork Nat → Message fork → Evm fork Nat → Prop}
    -- Take the assumption on the frames that end messages under the state gas meter.
    {calleeH : Evm fork StateGasMeter → Message fork → Evm fork StateGasMeter → Prop}
    -- Take the pre- and postcondition, and the specification under one counter.
    {P Q : Evm fork Nat → Prop} (h : SpecUnder fork callee P Q)
    -- Each frame of the precondition has checked code.
    (ready : ∀ low, P low → SupportedCode low.code = true ∧
      -- Its flags of jump destinations are those of the scan of its code.
      low.validJumpDestinations = validJumpDestinations low.code ∧
      -- Its counter is past the end of the code, or at an opcode position.
      (low.code.size ≤ low.pc ∨ low.pc ∈ opcodePositions low.code) ∧
      -- It has no error.
      low.error = none)
    -- The frames of the postcondition have no error, or a revert.
    (ends : ∀ low, Q low → Carried low.error)
    -- A frame that ends a covering message meets the assumption under one counter, gas capped.
    (compat : ∀ caller caller' message message' child, FollowsMeter caller caller' →
      MessageCovers message message' → message'.gas < 2 ^ 256 → calleeH caller' message' child →
      callee caller message (lowerMeter child message))
    -- A frame that ends a static message under the assumption keeps the ledger.
    (child : ∀ caller message child, calleeH caller message child →
      StaticMessage caller.state message → ChildLedger caller message child)
    -- The ledger at the start.
    (k : Int) :
    -- Frames covering `P` with code that the ledger follows and the ledger `k` stop with it.
    SpecUnder (Meter := StateGasMeter) fork calleeH
      (fun high => Covered P high ∧ LedgerAt k high) fun high => Covered Q high ∧ LedgerAt k high :=
  SpecUnder.coveredWith h ready ends compat fun meets _ _ _ ready running covers step =>
    ledgerAt_stepBy hfork child k meets ready running covers step

end Logic

/-! ## Runs of any gas -/

/-- From Glamsterdam, a run of a frame of code that the ledger follows keeps its ledger.

The frame starts at an opcode position, with the jump destinations of its code.

Each static message that it sends must end in a child that keeps the ledger. -/
theorem ledgerKept_runFrame (hfork : .glamsterdam ≤ fork) {bound : Nat}
    {runChild : MessageRunner fork StateGasMeter bound}
    -- Each static message ends in a child that keeps the ledger.
    (runs : RunnerEnsures (fun caller message child =>
      StaticMessage caller.state message → ChildLedger caller message child) runChild)
    -- The frames before and after the run, and the gas bound that the first frame meets.
    {evm after : Evm fork StateGasMeter} {within : GasMeter.gasHeld evm.gas ≤ bound}
    -- The frame has code that the ledger follows.
    (code : LedgerCode evm.code = true)
    -- It has the jump destinations of that code.
    (flags : evm.validJumpDestinations = validJumpDestinations evm.code)
    -- Its counter is at an opcode position when it runs.
    (at_ : Logic.AtOpcode evm)
    -- The run of the frame ends in `after`.
    (h : runFrame (step fork) (step_decreases fork) bound runChild evm within = .ok after) :
    -- The frame `after` ends with no error only after a frame with none, and keeps its ledger.
    LedgerKept evm after := by
  -- The invariant: code that the ledger follows, its jump destinations, an opcode position.
  let Inv : Evm fork StateGasMeter → Prop := fun e => LedgerCode e.code = true ∧
    e.validJumpDestinations = validJumpDestinations e.code ∧ Logic.AtOpcode e
  -- At an opcode position, the ledger follows the opcode at the counter.
  have allowed : ∀ e, Inv e → e.running = true → ∀ (inside : e.pc < e.code.size) (op : Op),
      Op.ofByte fork e.code[e.pc] = some op → ledgerOp op = true := by
    rintro e ⟨code, -, at_⟩ running inside op decoded
    have pos := (at_ running).resolve_left (Nat.not_le_of_lt inside)
    have hd := (Option.filter_eq_some_iff.mp decoded).1
    rw [← Base.byteAtOrZero_of_lt inside] at hd
    have hall := List.all_eq_true.mp code e.pc pos
    rw [hd] at hall
    simpa using hall
  -- A step keeps the invariant, in the frame that goes on and in each frame that resumes.
  have steps : ∀ {e result}, Inv e → e.running = true → step fork e = .ok result →
      StepResult.Keeps (fun _ b => Inv b) (fun _ _ _ => True) e result := by
    intro e result inv running hs
    have kept := step_keepsCode hs
    have at' := Logic.step_atOpcode inv.2.1 inv.2.2 running hs
    cases result with
    | next b => exact ⟨by rw [kept.1]; exact inv.1, by rw [kept.1, kept.2]; exact inv.2.1, at'⟩
    | child caller message resume =>
      refine ⟨⟨by rw [kept.1]; exact inv.1, by rw [kept.1, kept.2.1]; exact inv.2.1, at'.1⟩,
        fun child b hres _ => ?_⟩
      obtain ⟨c, j⟩ := kept.2.2 child b hres
      exact ⟨by rw [c]; exact inv.1, by rw [c, j]; exact inv.2.1, at'.2 child b hres trivial⟩
  have start : Inv evm := ⟨code, flags, at_⟩
  revert h
  revert start
  refine runFrame_induct
    (motive := fun evm _ r => Inv evm → r = .ok after → LedgerKept evm after)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ evm within
  · intro _ _ _ _ _ _ _ h
    cases h
  · -- An exceptional halt ends with an error.
    intro e _ _ error _ _ _ h
    cases h
    exact ledgerKept_exceptionalHalt _ _ _
  · -- A step that goes on keeps the ledger, and so does the rest of the run.
    intro e _ running next hstep _ ih inv h
    exact (resultLedger_step hfork (.inr (allowed e inv running)) hstep : LedgerKept e next).trans
      (ih (steps inv running hstep) h)
  · intro _ _ _ _ _ _ _ _ _ _ _ h
    cases h
  · intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h
    cases h
  · intro e _ _ _ _ _ _ _ _ _ _ error _ _ _ h
    cases h
    exact ledgerKept_exceptionalHalt _ _ _
  · -- The step sends a static message, whose child keeps the ledger, then resumes.
    intro e _ running caller message resume hstep _ child _ hran after' resumed _ ih inv h
    have rl := resultLedger_step hfork (.inr (allowed e inv running)) hstep
    have hmsg := staticMessage_of_step_child (allowed e inv running) hstep
    exact (rl.resume (runs _ _ _ _ hran hmsg) resumed).trans
      (ih ((steps inv running hstep).2 _ _ resumed trivial) h)
  · intro _ _ _ _ h
    cases h
    exact LedgerKept.refl _

/-- A move of a value that is not 0, from an account with a nonce or code, keeps the fresh slots.
-/
theorem freshSlots_moveEther {tx tx' : TransactionState} {sender recipient : Address}
    {amount : U256} (h : tx.moveEther fork sender recipient amount = .ok tx') (hv : amount ≠ 0)
    -- The sender has a nonce that is not 0, or code.
    (hs : (tx.getAccount sender).nonce ≠ 0 ∨
      (tx.getAccount sender).codeHash ≠ State.EMPTY_CODE_HASH) :
    tx'.freshSlots = tx.freshSlots := by
  refine freshSlots_congr (State.TransactionState.getStorage_moveEther_of_nonceOrCode h hv hs)
    fun address key => ?_
  -- The words before the transaction depend on the created accounts and the block state.
  simp only [TransactionState.getStorageOriginal,
    State.TransactionState.createdAccounts_moveEther h,
    State.TransactionState.blockState_moveEther h]

/-- From Glamsterdam, a message of code that the ledger follows uses the state gas of its slots.

It starts from the meter of the message and ends with no error.

Its state gas used is that of a new slot per fresh slot, over the net change of its fresh slots.

A caller that sends a value must have a nonce that is not 0, or code, so the move keeps storage. -/
theorem stateGasUsed_processMessage_of_ledgerCode (hfork : .glamsterdam ≤ fork)
    {message : Message fork} {state : TransactionState} {substate : Substate}
    {held : GasMeter.gasHeld (GasMeter.start (Meter := StateGasMeter) message.gas
      message.reservoir) ≤ message.gas}
    {ended : { evm : Evm fork StateGasMeter // GasMeter.gasHeld evm.gas ≤ message.gas }}
    -- The code of the message is one that the ledger follows.
    (code : LedgerCode message.code = true)
    -- A caller that sends a value has a nonce that is not 0, or code.
    (caller : message.shouldTransferValue = true → message.value ≠ 0 →
      (state.getAccount message.caller).nonce ≠ 0 ∨
        (state.getAccount message.caller).codeHash ≠ State.EMPTY_CODE_HASH)
    -- The message runs from the meter it starts with, to the frame `ended`.
    (h : processMessage fork message state substate
      (GasMeter.start message.gas message.reservoir) held = .ok ended)
    -- The frame has no error.
    (ok : ended.val.error = none) :
    -- The state gas used is that of a new slot per fresh slot, over the net change.
    ended.val.gas.stateGasUsed = STORAGE_SET_STATE_GAS *
      ((ended.val.state.freshSlots.card : Int) - state.freshSlots.card) := by
  have paris : .paris ≤ fork := Nat.le_trans (by decide) hfork
  rw [processMessage_unfold] at h
  obtain ⟨ended0, hdo, rolled⟩ := Base.map_ok_iff.mp h
  -- With no error, the rollback keeps the frame.
  have hval := congrArg Subtype.val rolled
  simp only at hval
  rcases rollbackOnError_cases state ended0.val with ⟨herr, hr⟩ | ⟨herr, hr⟩
  · rw [← hval, hr] at ok
    simp only at ok
    simp [ok] at herr
  rw [← hval, hr]
  -- From Paris, the message starts from its state.
  have hstart : startState fork message state = state := by
    simp [startState, Std.not_lt.mpr paris]
  rw [hstart] at hdo
  dsimp only at hdo
  split at hdo
  all_goals obtain ⟨state1, hm, hdo⟩ := Base.bind_ok_iff.mp hdo
  -- The move of the value, if any, keeps the fresh slots.
  all_goals
    have fresh1 : state1.freshSlots = state.freshSlots := by
      first
      | (have ht := ‹message.shouldTransferValue = true ∧ message.value ≠ 0›
         exact freshSlots_moveEther (Base.mapError_ok_iff.mp hm) ht.2 (caller ht.1 ht.2))
      | (cases hm
         rfl)
  all_goals
    rcases hpa : precompileAddress fork message with _ | addr
    · simp only [hpa] at hdo
      split at hdo
      · cases hdo
      · rename_i after hrun
        cases hdo
        -- The frame keeps its ledger, which starts from no state gas used.
        obtain ⟨-, hl⟩ := ledgerKept_runFrame hfork (processRunner_childLedger hfork message.gas)
          code rfl (fun _ => Logic.zero_boundary _) hrun herr
        simp only [slotLedger, startFrame, GasMeter.start, StateGasMeter.stateGasUsed_start,
          fresh1] at hl
        simp only
        rw [Int.mul_sub]
        omega
    · simp only [hpa] at hdo
      split at hdo
      · cases hdo
        simp [startFrame, GasMeter.start, StateGasMeter.stateGasUsed_start, fresh1]
      · split at hdo
        · rename_i after hrp
          cases hdo
          -- A precompile charges only execution gas, or halts, and keeps the fresh slots.
          rw [freshSlots_of_readsMore (staticStep_runPrecompile hrp).tracker]
          simp only [startFrame, fresh1, Int.sub_self, Int.mul_zero]
          rcases runPrecompile_eq_some_iff.mp hrp with
            ⟨_, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ | ⟨_, gas, _, hg, rfl⟩
          · simp [exceptionalHalt] at herr
          · simp [exceptionalHalt] at herr
          · obtain ⟨-, rfl⟩ := StateGasMeter.charge_eq_ok_iff.mp hg
            exact StateGasMeter.stateGasUsed_start _ _
        · cases hdo
          simp [startFrame, GasMeter.start, StateGasMeter.stateGasUsed_start, fresh1]

/-! ## Messages with nested calls

The trace includes each step of each child, even when that child reverts.
-/

/-- Each opcode decoded at a recorded step is a ledger opcode or DELEGATECALL. -/
def LedgerTrace (trace : List (RunEvent fork StateGasMeter)) : Prop :=
  ∀ evm result, .step evm result ∈ trace → ∀ (inside : evm.pc < evm.code.size) (op : Op),
    Op.ofByte fork evm.code[evm.pc] = some op → ledgerOp op = true ∨ op = .delegatecall

private theorem LedgerTrace.of_cons {event : RunEvent fork StateGasMeter} {s}
    (h : LedgerTrace (event :: s)) : LedgerTrace s :=
  fun e r mem => h e r (List.mem_cons_of_mem _ mem)

-- No step changes the created accounts, on which the original word of a slot depends.
private theorem stepRules_sameCreated :
    StepRules fork (fun a b : Evm fork StateGasMeter =>
      b.state.createdAccounts = a.state.createdAccounts) where
  trans ab bc := bc.trans ab
  static h := h.created
  sstore _ _ _ _ h := TransactionState.createdAccounts_setStorage h
  tstore _ _ _ _ := rfl
  log _ hs _ _ _ := by rw [hs]
  selfdestruct _ _ h := createdAccounts_finishSelfdestruct h
  incrementNonce _ _ _ h := TransactionState.createdAccounts_modifyState h
  incorporate h := by rw [state_incorporateChild]; exact h

/-- A step keeps the ledger, and a message it sends is a call that moves no value. -/
private def TracedResult (evm : Evm fork StateGasMeter) : StepResult fork StateGasMeter → Prop
  | .next after => LedgerKept evm after
  | .child caller message resume =>
    ResultLedger evm (.child caller message resume) ∧ message.target ≠ none ∧
      ¬ (message.shouldTransferValue = true ∧ message.value ≠ 0)

-- Neither call moves value, so neither creates an account (EIP-8037, new accounts).
private theorem tracedResult_callStep {kind : CallKind} {evm : Evm fork StateGasMeter}
    {result : StepResult fork StateGasMeter} (noValue : kind.sendsValue = false)
    (h : callStep kind evm = .ok result) : TracedResult evm result := by
  have ledger := resultLedger_callStep (fun _ _ _ _ => by
    have ne : kind ≠ .call := by rintro rfl; cases noValue
    simp [callNewAccountStateGas, ne]) h
  cases result with
  | next => exact ledger
  | child =>
    obtain ⟨target, noMove, -⟩ := callStep_noTransfer noValue h
    exact ⟨ledger, target, noMove⟩

private theorem tracedResult_step (hfork : .glamsterdam ≤ fork)
    {evm : Evm fork StateGasMeter} {result : StepResult fork StateGasMeter} {s}
    (allowed : LedgerTrace (.step evm (.ok result) :: s))
    (h : step fork evm = .ok result) : TracedResult evm result := by
  rcases step_eq_ok_iff.mp h with ⟨-, rfl⟩ |
    ⟨inside, op, decoded, ⟨run, after, hrun, hr, rfl⟩ | ⟨run, -, hcall, hr⟩⟩
  · exact UsedKept.ledgerKept ⟨rfl, rfl, rfl⟩
  · apply ledgerKept_instruction hfork _ hrun hr
    rintro rfl
    exact absurd (allowed _ _ List.mem_cons_self inside _ decoded) (by decide)
  · rcases allowed _ _ List.mem_cons_self inside _ decoded with hop | rfl
    · rw [messageInstruction_of_ledgerOp hop hcall] at hr
      exact tracedResult_callStep rfl hr
    · rw [Logic.step_of_callKindOf inside decoded (kind := .delegatecall) rfl] at h
      exact tracedResult_callStep rfl h

private abbrev LedgerEvents (fork : Fork) := List (RunEvent fork StateGasMeter)

/-- Read the trace backwards to recover the opcode restriction at each step. -/
private theorem traced_frame (hfork : .glamsterdam ≤ fork) {bound : Nat}
    {runChild : MessageRunnerIn (StateT (LedgerEvents fork) (Except EvmError))
      fork StateGasMeter bound}
    -- Each child keeps the earlier events and accounts for its own writes.
    (children : ∀ caller message lt events ended, runChild caller message lt events = .ok ended →
      LedgerTrace ended.2 → LedgerTrace events ∧ (message.target ≠ none →
        ¬ (message.shouldTransferValue = true ∧ message.value ≠ 0) →
        ended.1.val.state.createdAccounts = caller.state.createdAccounts ∧
          ChildLedger caller message ended.1.val))
    -- The frame and its initial record.
    (evm : Evm fork StateGasMeter) (within : GasMeter.gasHeld evm.gas ≤ bound)
    {events : LedgerEvents fork}
    {ended : { after : Evm fork StateGasMeter // GasMeter.gasHeld after.gas ≤ bound } ×
      LedgerEvents fork}
    -- The observer records every step and every child that ends.
    (run : runFrameWith (fun event => modify (List.cons event)) (step fork)
      (step_decreases fork) bound runChild evm within events = .ok ended)
    -- Each recorded step runs an opcode that the ledger follows, or DELEGATECALL.
    (allowed : LedgerTrace ended.2) :
    -- The earlier events also pass the check.
    LedgerTrace events ∧
      -- No step creates an account, including in a frame that later reverts.
      ended.1.val.state.createdAccounts = evm.state.createdAccounts ∧
      -- A frame that ends without an error keeps the ledger.
      LedgerKept evm ended.1.val := by
  -- The check of each step comes from the final trace, so induct on the frame, not forward.
  induction h : measure evm using Nat.strongRecOn generalizing evm events ended with
  | _ n ih =>
  subst h
  generalize hm : runFrameWith (fun event => modify (List.cons event)) (step fork)
    (step_decreases fork) bound runChild evm within = m at run
  rw [runFrameWith] at hm
  by_cases running : evm.running
  · simp only [running, dite_true] at hm
    split at hm <;> rename_i hs <;> subst hm
    · rename_i e
      by_cases aborts : e.aborts <;> simp only [aborts, ↓reduceIte] at run <;> cases run
      exact ⟨allowed.of_cons, rfl, ledgerKept_exceptionalHalt _ _ _⟩
    · rename_i after
      obtain ⟨mid, created, kept⟩ := ih _ (step_decreases fork running hs) _ _ run allowed rfl
      have stepLedger : LedgerKept evm after := tracedResult_step hfork mid hs
      exact ⟨mid.of_cons, created.trans (stepRules_sameCreated.step hs), stepLedger.trans kept⟩
    · rename_i caller message resume
      obtain ⟨_, hobs, run⟩ := Base.stateT_bind_eq_ok run
      cases hobs
      obtain ⟨⟨⟨child, used⟩, s'⟩, hr, run⟩ := Base.stateT_bind_eq_ok run
      obtain ⟨_, hend, run⟩ := Base.stateT_bind_eq_ok run
      cases hend
      dsimp only at run
      cases hres : resume child with
      | error e =>
        rw [runFrameWith_match_error hres] at run
        by_cases aborts : e.aborts <;> simp only [aborts, ↓reduceIte] at run <;> cases run
        exact ⟨(children _ _ _ _ _ hr allowed.of_cons).1.of_cons, rfl,
          ledgerKept_exceptionalHalt _ _ _⟩
      | ok after =>
        rw [runFrameWith_match_ok hres] at run
        -- The rest of the caller's run leaves the child's entire trace in the record.
        obtain ⟨back, created, kept⟩ := ih _ ((step_decreases fork running hs).2 child _ used hres)
          _ _ run allowed rfl
        obtain ⟨mid, ends⟩ := children _ _ _ _ _ hr back.of_cons
        obtain ⟨ledger, target, noMove⟩ := tracedResult_step hfork mid hs
        -- The child has already rolled back if it failed.
        obtain ⟨same, paid⟩ := ends target noMove
        exact ⟨mid.of_cons, created.trans ((stepRules_sameCreated.step hs).2 _ _ hres same),
          (ResultLedger.resume ledger paid hres).trans kept⟩
  · simp only [running] at hm
    subst hm
    cases run
    exact ⟨allowed, rfl, .refl _⟩

-- A precompile charges only execution gas or halts the frame.
private theorem ledgerKept_runPrecompile {address : Nat} {evm after : Evm fork StateGasMeter}
    (h : runPrecompile fork address evm = some after) : LedgerKept evm after := by
  rcases runPrecompile_eq_some_iff.mp h with
    ⟨_, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ | ⟨_, gas, _, hg, rfl⟩
  · exact ledgerKept_exceptionalHalt _ _ _
  · exact ledgerKept_exceptionalHalt _ _ _
  · obtain ⟨-, rfl⟩ := StateGasMeter.charge_eq_ok_iff.mp hg
    exact UsedKept.ledgerKept ⟨rfl, rfl, rfl⟩

/-- A message accounts for the slots it leaves after rollback, even when it fails. -/
private theorem traced_message (hfork : .glamsterdam ≤ fork) (n : Nat) :
    -- Induct on the gas of the message, starting the meter anew at every depth.
    ∀ (message : Message fork), message.gas = n →
    ∀ (state : TransactionState) (substate : Substate) held events ended,
    -- A caller that sends a value has a nonce that is not 0, or code.
    (message.shouldTransferValue = true → message.value ≠ 0 →
      (state.getAccount message.caller).nonce ≠ 0 ∨
        (state.getAccount message.caller).codeHash ≠ State.EMPTY_CODE_HASH) →
    -- The observer starts with the history of the caller.
    processMessageWith (M := StateT (LedgerEvents fork) (Except EvmError)) fork
      (fun e => modify (List.cons e)) message state substate
      (GasMeter.start (Meter := StateGasMeter) message.gas message.reservoir) held events =
        .ok ended →
    -- Every step, including those of reverted frames, passes the check.
    LedgerTrace ended.2 →
    -- The set of created accounts stays the same, even on failure.
    ended.1.val.state.createdAccounts = state.createdAccounts ∧
      -- The grant still equals the initial reservoir.
      ended.1.val.gas.grant = message.reservoir ∧
      -- No state gas is committed.
      ended.1.val.gas.committed = 0 ∧
      -- The net charge pays for the change in the number of fresh slots.
      ended.1.val.gas.stateGasUsed = STORAGE_SET_STATE_GAS *
        ((ended.1.val.state.freshSlots.card : Int) - state.freshSlots.card) := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
  intro message gas state substate held events ended caller run allowed
  -- Dropping the events gives the same run, including its gas and restored state on error.
  have plain := processMessageWith_modify List.cons message state substate
    (GasMeter.start (Meter := StateGasMeter) message.gas message.reservoir) held events
  rw [run] at plain
  have unobserved : processMessage fork message state substate
      (GasMeter.start message.gas message.reservoir) held = .ok ended.1 := plain.symm
  have grant := StateGasMeter.processMessage_grant unobserved
  have committed := StateGasMeter.processMessage_committed unobserved
  rw [processMessageWith] at run
  obtain ⟨raw, body, rfl⟩ := Base.stateT_map_eq_ok_value run
  dsimp only at allowed unobserved ⊢
  -- The frame starts after the move of the value, if any.
  have core : ∃ (entry : TransactionState) (entrySubstate : Substate),
      entry.freshSlots = state.freshSlots ∧
        raw.1.val.state.createdAccounts = state.createdAccounts ∧
        LedgerKept (startFrame message entry entrySubstate
          (GasMeter.start message.gas message.reservoir)) raw.1.val := by
    have paris : .paris ≤ fork := Nat.le_trans (by decide) hfork
    have start : startState fork message state = state := by
      simp [startState, Std.not_lt.mpr paris]
    dsimp only at body
    by_cases moves : message.shouldTransferValue = true ∧ message.value ≠ 0
    case' pos =>
      have movesTrue := eq_true moves
      cases hmv : (startState fork message state).moveEther fork message.caller
        message.currentTarget message.value
      · -- A failed move ends the run in an error.
        simp only [movesTrue, hmv, ite_true, liftExcept, Except.mapError, bind, StateT.bind,
          Function.comp, throw, throwThe, MonadExceptOf.throw, StateT.lift, Except.bind] at body
        cases body
      rename_i entry
      simp only [movesTrue, hmv, ite_true, liftExcept, Except.mapError, pure, bind, StateT.bind,
        StateT.pure, Except.bind, Except.pure] at body
      rw [start] at hmv
      -- The move keeps the created accounts and, from a sender with a nonce or code, the slots.
      have created1 := TransactionState.createdAccounts_moveEther hmv
      have fresh1 := freshSlots_moveEther hmv moves.2 (caller moves.1 moves.2)
    case' neg =>
      simp only [moves, ite_false, pure, bind, StateT.bind, StateT.pure, Except.bind,
        Except.pure] at body
      have created1 := createdAccounts_startState message state
      have fresh1 : (startState fork message state).freshSlots = state.freshSlots := by
        rw [start]
    all_goals
      rcases hp : precompileAddress fork message with _ | address
      · simp only [hp] at body
        refine (fun h => ⟨_, _, fresh1, h.2.1.trans created1, h.2.2⟩)
          (traced_frame hfork (bound := message.gas) (fun caller child lt before _ hr ok => ?_) _
            held body allowed)
        -- A child cannot erase the recorded step that launched it.
        let inv := fun t : LedgerEvents fork => LedgerTrace t → LedgerTrace before
        cases ht : child.target <;> simp only [ht] at hr
        · have earlier := processCreateMessageWith_inv_of (fun _ => True) inv List.cons
            (fun _ _ _ _ _ prev h => prev h.of_cons) (fun _ _ prev h => prev h.of_cons)
            (fun _ _ _ _ _ _ _ _ => trivial) trivial _ _ _ _ (fun h => h) hr
          exact ⟨earlier ok, fun target => absurd rfl target⟩
        · have earlier := processMessageWith_inv_of (fun _ => True) inv List.cons
            (fun _ _ _ _ _ prev h => prev h.of_cons) (fun _ _ prev h => prev h.of_cons)
            (fun _ _ _ _ _ _ _ _ => trivial) trivial _ _ _ _ (fun h => h) hr
          refine ⟨earlier ok, fun _ noTransfer => ?_⟩
          -- The actual child runs with less gas, so its net charge follows by induction.
          exact ih _ (gas ▸ lt) child rfl _ _ _ _ _
            (fun transfers nonzero => absurd ⟨transfers, nonzero⟩ noTransfer) hr ok
      · simp only [hp] at body
        split at body
        · cases body
          exact ⟨_, substate, fresh1, created1, UsedKept.ledgerKept ⟨rfl, rfl, rfl⟩⟩
        · change StateT.run (m := Except EvmError) _ _ = Except.ok raw at body
          split at body <;> rename_i ran <;> cases body
          · exact ⟨_, _, fresh1, (staticStep_runPrecompile ran).created.trans created1,
              ledgerKept_runPrecompile ran⟩
          · exact ⟨_, substate, fresh1, created1, UsedKept.ledgerKept ⟨rfl, rfl, rfl⟩⟩
  obtain ⟨entry, entrySubstate, fresh1, created0, kept0⟩ := core
  have created := (createdAccounts_rollbackOnError state raw.1.val).1.trans created0
  refine ⟨created, grant, committed, ?_⟩
  -- EIP-8037, Gas accounting for halts and reverts, restores the entry reservoir on failure.
  rcases rollbackOnError_cases state raw.1.val with ⟨failed, rolled⟩ | ⟨ok, kept⟩
  · -- A failed message restores the current words and cancels even a negative state charge.
    have err : (rollbackOnError state raw.1.val).error.isSome = true := by
      rw [rolled]
      exact failed
    have same := processMessage_sameOutside_of_error unobserved err
    have fresh : (rollbackOnError state raw.1.val).state.freshSlots = state.freshSlots := by
      refine freshSlots_congr (fun a k => (same a (by simp)).2.1 k) ?_
      intro a k
      have block : (rollbackOnError state raw.1.val).state.blockState = state.blockState :=
        blockState_processMessage unobserved
      simp only [TransactionState.getStorageOriginal, created, block]
    rw [stateGasUsed_processMessage_of_error unobserved (Option.isSome_iff_ne_none.mp err), fresh]
    simp
  · -- With no error the frame's ledger starts at zero state gas and the entry slot count.
    rw [kept, Int.mul_sub]
    have ledger := (kept0 ok).2
    simp only [slotLedger, startFrame, GasMeter.start, StateGasMeter.stateGasUsed_start,
      fresh1] at ledger
    omega

/-- From Glamsterdam, the state gas of a traced message pays for its net fresh slots. -/
theorem stateGasUsed_processMessageWith_of_ledgerTrace
    -- The fork uses the state gas meter of EIP-8037.
    (hfork : .glamsterdam ≤ fork)
    {message : Message fork} {state : TransactionState} {substate : Substate}
    {held : GasMeter.gasHeld (GasMeter.start (Meter := StateGasMeter) message.gas
      message.reservoir) ≤ message.gas}
    {ended : { evm : Evm fork StateGasMeter // GasMeter.gasHeld evm.gas ≤ message.gas }}
    {trace : List (RunEvent fork StateGasMeter)}
    -- A caller that sends a value has a nonce that is not 0, or code.
    (caller : message.shouldTransferValue = true → message.value ≠ 0 →
      (state.getAccount message.caller).nonce ≠ 0 ∨
        (state.getAccount message.caller).codeHash ≠ State.EMPTY_CODE_HASH)
    -- The message starts with its own meter and records every event, newest first.
    (run : processMessageWith (M := StateT (List (RunEvent fork StateGasMeter)) (Except EvmError))
      fork (fun event => modify (List.cons event)) message state substate
      (GasMeter.start message.gas message.reservoir) held [] = .ok (ended, trace))
    -- No recorded step decodes CALL, CALLCODE, CREATE, CREATE2 or SELFDESTRUCT.
    (allowed : LedgerTrace trace) :
    -- The state gas used is that of a new slot per net fresh slot; a clear can make it negative.
    ended.val.gas.stateGasUsed = STORAGE_SET_STATE_GAS *
      ((ended.val.state.freshSlots.card : Int) - state.freshSlots.card) :=
  (traced_message hfork _ message rfl state substate held [] _ caller run allowed).2.2.2

end EthLib.Execution.Evm
