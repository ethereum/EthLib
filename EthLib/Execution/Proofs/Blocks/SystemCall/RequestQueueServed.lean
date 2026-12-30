module

public import EthLib.Execution.Proofs.Transactions.Replay
public import EthLib.Execution.Proofs.Transactions.StorageAt
public import EthLib.Execution.Proofs.Blocks.StorageInvariant
public import EthLib.Execution.Proofs.Blocks.Replay
public import EthLib.Execution.Proofs.Blocks.SystemCall.WithdrawalRequests
public import EthLib.Execution.Proofs.Blocks.SystemCall.ConsolidationRequests
import EthLib.Execution.Proofs.Evm.Call.LogsPaidSteps
import EthLib.Execution.Proofs.Evm.Call.TransferLog
import EthLib.Execution.Proofs.Blocks.IndicatorsKept
import EthLib.Execution.Proofs.Evm.CodeKept
import EthLib.Execution.Proofs.Evm.Logic.NatCode

/-!
# Proofs: queued EIP-7002 and EIP-7251 requests are served in order across blocks

From Pectra until before Hegota, no block can drop, change, or overtake a queued request.

The block at its queue position divided by the per-block cap returns it at its exact offset.
-/

namespace EthLib.Execution.Blocks.RequestQueue


open EthLib.Base
open EthLib.Execution.Evm
open EthLib.Execution.State
open EthLib.Execution.Transactions
open EthLib.Execution.Evm.Logic (NatCode.natByte NatCode.ofNat NatCode.size_ofNat
  NatCode.byteAtOrZero_ofNat NatCode.nextOpcode_ofNat NatCode.nextPc Holds holds_memoryWrite)
open EthLib.Execution.Blocks (Log)

variable {fork : Fork} {Meter : Type} [GasMeter Meter]

/-- A step runs an instruction, or may send a message, or stops at the end of the code. -/
private theorem step_shape {evm : Evm fork Meter} {result : StepResult fork Meter}
    (h : step fork evm = .ok result) :
    (∃ (within : evm.pc < evm.code.size) (op : Op), Op.ofByte fork evm.code[evm.pc] = some op ∧
      ((∃ run after, instruction (Meter := Meter) fork op = some run ∧ run evm = .ok after ∧
          result = .next after) ∨
        ∃ run, messageInstruction (Meter := Meter) fork op = some run ∧ run evm = .ok result)) ∨
      (evm.code.size ≤ evm.pc ∧ result = .next (advance { evm with running := false })) := by
  unfold EthLib.Execution.Evm.step EthLib.Execution.Evm.stepWith at h
  by_cases within : evm.pc < evm.code.size
  · rw [dite_eq_left within] at h
    refine .inl ⟨within, ?_⟩
    cases decoded : Op.ofByte fork evm.code[evm.pc] with
    | none => simp [decoded, throw, throwThe, MonadExceptOf.throw] at h
    | some op =>
      refine ⟨op, rfl, ?_⟩
      simp only [decoded, id] at h
      by_cases pure_ : (evm.message.txEnv.pure && !op.pureAdmitted) = true
      · simp [pure_, throw, throwThe, MonadExceptOf.throw] at h
      · simp only [pure_, Bool.false_eq_true, ↓reduceIte] at h
        cases hi : instruction (Meter := Meter) fork op with
        | some run =>
          simp only [hi] at h
          obtain ⟨after, hr, rfl⟩ := map_ok_iff.mp h
          exact .inl ⟨run, after, rfl, hr, rfl⟩
        | none =>
          simp only [hi] at h
          cases hm : messageInstruction (Meter := Meter) fork op with
          | none => simp [hm, throw, throwThe, MonadExceptOf.throw] at h
          | some run =>
            simp only [hm] at h
            exact .inr ⟨run, rfl, h⟩
  · rw [dite_eq_right within] at h
    obtain ⟨after, hr, rfl⟩ := map_ok_iff.mp h
    cases hr
    exact .inr ⟨Nat.le_of_not_lt within, rfl⟩

/-! ## What an instruction does to the counter and the stack -/
omit [GasMeter Meter] in

private theorem pop_ {a b : Evm fork Meter} {x : U256} (h : popWord a = .ok (x, b)) :
    a.stack.val = x :: b.stack.val ∧ b.pc = a.pc := by
  refine ⟨(popWord_eq_ok h).1, ?_⟩
  obtain ⟨_, -, h⟩ := bind_ok_iff.mp h
  cases h
  rfl

omit [GasMeter Meter] in
private theorem push_ {a b : Evm fork Meter} {x : U256} (h : pushWord a x = .ok b) :
    b.stack.val = x :: a.stack.val ∧ b.pc = a.pc := by
  obtain ⟨stack, h1, h⟩ := bind_ok_iff.mp h
  cases h
  unfold Stack.push at h1
  split at h1
  · cases h1
  · cases h1
    exact ⟨rfl, rfl⟩

omit [GasMeter Meter] in
private theorem staticPop {a b : Evm fork Meter} {x : U256} (h : popWord a = .ok (x, b)) :
    StaticStep a b := .of_sameContext (popWord_sameContext h)

/-- Two frames with the same stack at the same place. -/
private def Idle (a b : Evm fork Meter) : Prop := b.stack.val = a.stack.val ∧ b.pc = a.pc

omit [GasMeter Meter] in
private theorem Idle.trans {a b c : Evm fork Meter} (h : Idle a b) (k : Idle b c) : Idle a c :=
  ⟨k.1.trans h.1, k.2.trans h.2⟩

private theorem idle_chargeGas {a b : Evm fork Meter} {amount : Nat}
    (h : chargeGas a amount = .ok b) : Idle a b := by
  obtain ⟨_, -, h⟩ := bind_ok_iff.mp h
  cases h
  exact ⟨rfl, rfl⟩

private theorem idle_chargeStateGas {a b : Evm fork Meter} {amount : Nat}
    (h : chargeStateGas a amount = .ok b) : Idle a b := by
  obtain ⟨_, -, h⟩ := bind_ok_iff.mp h
  cases h
  exact ⟨rfl, rfl⟩

private theorem idle_chargeGasAndMemory {a b : Evm fork Meter} {cost : Nat}
    {ranges : List (U256 × U256)} (h : chargeGasAndMemory a cost ranges = .ok b) : Idle a b := by
  obtain ⟨_, h1, h⟩ := bind_ok_iff.mp h
  cases h
  have same := idle_chargeGas h1
  exact same

omit [GasMeter Meter] in
private theorem idle_accessAddress (evm : Evm fork Meter) (address : Address) :
    Idle evm (accessAddress evm address).2 := by
  unfold accessAddress
  split <;> exact ⟨rfl, rfl⟩

omit [GasMeter Meter] in
private theorem idle_accessStorageKey (evm : Evm fork Meter) (address : Address) (key : Bytes32) :
    Idle evm (accessStorageKey evm address key).2 := by
  unfold accessStorageKey
  split <;> exact ⟨rfl, rfl⟩

/-- The step moves on by one, takes `k` words off the stack and puts `new` on it. -/
private def Moves (k : Nat) (new : List U256) (a b : Evm fork Meter) : Prop :=
  b.pc = a.pc + 1 ∧ ∃ old rest, old.length = k ∧ a.stack.val = old ++ rest ∧
    b.stack.val = new ++ rest

private theorem moves_readFrame {cost : Nat} {value : Evm fork Meter → U256} {a b : Evm fork Meter}
    (h : readFrame cost value a = .ok b) : ∃ x, Moves 0 [x] a b := by
  obtain ⟨_, h1, h⟩ := bind_ok_iff.mp h
  obtain ⟨_, h2, h⟩ := bind_ok_iff.mp h
  cases h
  have p := idle_chargeGas h1
  have q := push_ h2
  exact ⟨_, congrArg (· + 1) (q.2.trans p.2), [], _, rfl, rfl, q.1.trans (by rw [p.1]; rfl)⟩

private theorem moves_unary {cost : Nat} {f : U256 → U256} {a b : Evm fork Meter}
    (h : unaryOp cost f a = .ok b) : b.pc = a.pc + 1 ∧ ∃ x rest,
      a.stack.val = x :: rest ∧ b.stack.val = f x :: rest := by
  obtain ⟨⟨x, _⟩, h1, h⟩ := bind_ok_iff.mp h
  obtain ⟨_, h2, h⟩ := bind_ok_iff.mp h
  obtain ⟨_, h3, h⟩ := bind_ok_iff.mp h
  cases h
  have p := pop_ h1
  have q := idle_chargeGas h2
  have r := push_ h3
  exact ⟨congrArg (· + 1) (r.2.trans (q.2.trans p.2)), x, _, p.1, r.1.trans (by rw [q.1])⟩

private theorem moves_binary {cost : Nat} {f : U256 → U256 → U256} {a b : Evm fork Meter}
    (h : binaryOp cost f a = .ok b) : b.pc = a.pc + 1 ∧ ∃ x y rest,
      a.stack.val = x :: y :: rest ∧ b.stack.val = f x y :: rest := by
  obtain ⟨⟨x, _⟩, h1, h⟩ := bind_ok_iff.mp h
  obtain ⟨⟨y, _⟩, h2, h⟩ := bind_ok_iff.mp h
  obtain ⟨_, h3, h⟩ := bind_ok_iff.mp h
  obtain ⟨_, h4, h⟩ := bind_ok_iff.mp h
  cases h
  have p := pop_ h1
  have p' := pop_ h2
  have q := idle_chargeGas h3
  have r := push_ h4
  exact ⟨congrArg (· + 1) (r.2.trans (q.2.trans (p'.2.trans p.2))), x, y, _,
    p.1.trans (by rw [p'.1]), r.1.trans (by rw [q.1])⟩

private theorem moves_of_unary {cost : Nat} {f : U256 → U256} {a b : Evm fork Meter}
    (h : unaryOp cost f a = .ok b) : ∃ x, Moves 1 [x] a b := by
  obtain ⟨pc, x, rest, s, t⟩ := moves_unary h
  exact ⟨_, pc, [x], rest, rfl, s, t⟩

private theorem moves_of_binary {cost : Nat} {f : U256 → U256 → U256} {a b : Evm fork Meter}
    (h : binaryOp cost f a = .ok b) : ∃ x, Moves 2 [x] a b := by
  obtain ⟨pc, x, y, rest, s, t⟩ := moves_binary h
  exact ⟨_, pc, [x, y], rest, rfl, s, t⟩

private theorem moves_exp {a b : Evm fork Meter} (h : expStep fork a = .ok b) :
    ∃ x, Moves 2 [x] a b := by
  obtain ⟨⟨x, _⟩, h1, h⟩ := bind_ok_iff.mp h
  obtain ⟨⟨y, _⟩, h2, h⟩ := bind_ok_iff.mp h
  obtain ⟨_, h3, h⟩ := bind_ok_iff.mp h
  obtain ⟨_, h4, h⟩ := bind_ok_iff.mp h
  cases h
  have p := pop_ h1
  have p' := pop_ h2
  have q := idle_chargeGas h3
  have r := push_ h4
  exact ⟨_, congrArg (· + 1) (r.2.trans (q.2.trans (p'.2.trans p.2))), [x, y], _, rfl,
    p.1.trans (by rw [p'.1]; rfl), r.1.trans (by rw [q.1]; rfl)⟩

private theorem moves_pop {a b : Evm fork Meter} (h : popStep a = .ok b) : Moves 1 [] a b := by
  obtain ⟨⟨x, _⟩, h1, h⟩ := bind_ok_iff.mp h
  obtain ⟨_, h2, h⟩ := bind_ok_iff.mp h
  cases h
  have p := pop_ h1
  have q := idle_chargeGas h2
  exact ⟨congrArg (· + 1) (q.2.trans p.2), [x], _, rfl, p.1, q.1⟩

private theorem moves_mload {a b : Evm fork Meter} (h : mloadStep a = .ok b) :
    ∃ x, Moves 1 [x] a b := by
  obtain ⟨⟨x, _⟩, h1, h⟩ := bind_ok_iff.mp h
  obtain ⟨_, h2, h⟩ := bind_ok_iff.mp h
  obtain ⟨_, h3, h⟩ := bind_ok_iff.mp h
  cases h
  have p := pop_ h1
  have q := idle_chargeGasAndMemory h2
  have r := push_ h3
  exact ⟨_, congrArg (· + 1) (r.2.trans (q.2.trans p.2)), [x], _, rfl, p.1,
    r.1.trans (by rw [q.1]; rfl)⟩

private theorem moves_jumpdest {a b : Evm fork Meter} (h : jumpdestStep a = .ok b) :
    Moves 0 [] a b := by
  obtain ⟨_, h1, h⟩ := bind_ok_iff.mp h
  cases h
  have p := idle_chargeGas h1
  exact ⟨congrArg (· + 1) p.2, [], _, rfl, rfl, p.1⟩

private theorem push_step {n : Fin 33} {a b : Evm fork Meter} (h : pushN n a = .ok b) :
    b.pc = a.pc + (n.val + 1) ∧ b.stack.val = pushData a.code a.pc n :: a.stack.val := by
  obtain ⟨m, h1, h⟩ := bind_ok_iff.mp h
  obtain ⟨_, h2, h⟩ := bind_ok_iff.mp h
  cases h
  have p := idle_chargeGas h1
  have q := push_ h2
  have same : m.code = a.code := by
    obtain ⟨_, -, h1⟩ := bind_ok_iff.mp h1
    cases h1
    rfl
  have at_ := q.2.trans p.2
  refine ⟨?_, q.1.trans (by rw [p.1, p.2, same])⟩
  simp only [advance]
  omega

private theorem dup_step {n : Fin 16} {a b : Evm fork Meter} (h : dupN n a = .ok b) :
    b.pc = a.pc + 1 ∧ ∃ x, a.stack.val[n.val]? = some x ∧ b.stack.val = x :: a.stack.val := by
  obtain ⟨mid, h1, h⟩ := bind_ok_iff.mp h
  have p := idle_chargeGas h1
  cases found : mid.stack.val[n.val]? with
  | none =>
    simp only [found] at h
    cases h
  | some x =>
    simp only [found] at h
    obtain ⟨_, h2, h⟩ := bind_ok_iff.mp h
    cases h
    have q := push_ h2
    rw [p.1] at found
    exact ⟨congrArg (· + 1) (q.2.trans p.2), x, found, q.1.trans (by rw [p.1])⟩

private theorem swap_step {n : Fin 16} {a b : Evm fork Meter} (h : swapN n a = .ok b) :
    b.pc = a.pc + 1 ∧ ∃ top rest x, a.stack.val = top :: rest ∧ rest[n.val]? = some x ∧
      b.stack.val = x :: rest.set n.val top := by
  obtain ⟨mid, h1, h⟩ := bind_ok_iff.mp h
  have p := idle_chargeGas h1
  have s := p.1
  generalize mid.stack = stack at h s
  obtain ⟨_ | ⟨top, rest⟩, bound⟩ := stack
  · cases h
  · dsimp only at h
    cases found : rest[n.val]? with
    | none =>
      simp only [found] at h
      cases h
    | some x =>
      simp only [found] at h
      cases h
      exact ⟨congrArg (· + 1) p.2, top, rest, x, s.symm, found, rfl⟩

private theorem sload_step {a b : Evm fork Meter} (h : sloadStep a = .ok b) :
    b.pc = a.pc + 1 ∧ ∃ word rest, a.stack.val = word :: rest ∧
      b.stack.val = a.state.getStorage a.message.currentTarget (U256.toBeBytes word) :: rest := by
  have static := staticStep_sloadStep h
  obtain ⟨⟨word, e1⟩, h1, h⟩ := bind_ok_iff.mp h
  dsimp only at h
  obtain ⟨e3, h2, h⟩ := bind_ok_iff.mp h
  obtain ⟨e4, h3, h⟩ := bind_ok_iff.mp h
  cases h
  have p := pop_ h1
  have m := (staticPop h1).message
  have q := (idle_accessStorageKey e1 e1.message.currentTarget (U256.toBeBytes word)).trans
    (idle_chargeGas h2)
  have r := push_ h3
  have value : (recordStorageRead e3 e1.message.currentTarget
      (U256.toBeBytes word)).state.getStorage = a.state.getStorage := by
    obtain ⟨_, -, h3⟩ := bind_ok_iff.mp h3
    cases h3
    exact static.tracker.getStorage
  refine ⟨congrArg (· + 1) (r.2.trans (q.2.trans p.2)), word, _, p.1, r.1.trans ?_⟩
  rw [value, m]
  exact congrArg _ q.1

/-- What SSTORE does when it does not halt. -/
private theorem sstore_step {a b : Evm fork Meter} (h : sstoreStep a = .ok b) :
    b.running = false ∧ StaticStep a b ∨ b.pc = a.pc + 1 ∧ ∃ word new mid,
      a.stack.val = word :: new :: b.stack.val ∧ StaticStep a mid ∧
        mid.state.setStorage a.message.currentTarget (U256.toBeBytes word) new = .ok b.state := by
  obtain ⟨-, word, e1, new, e2, h1, h2, -, ⟨e4, e5, state, h4, h5, -, h6, rfl⟩ | ⟨e, -, rfl⟩⟩ :=
    sstoreStep_eq_ok h
  · right
    have p := pop_ h1
    have p' := pop_ h2
    have s2 := (staticPop h1).trans (staticPop h2)
    have s4 := ((s2.trans (staticStep_accessStorageKey e2 e2.message.currentTarget
      (U256.toBeBytes word))).trans (staticStep_recordStorageRead _ e2.message.currentTarget
        (U256.toBeBytes word))).trans ((staticStep_refillSlotStateGas _ _ _ _).trans
          (.of_sameContext (chargeGas_sameContext h4)))
    have s5 := s4.trans (staticStep_chargeSlotStateGas h5)
    obtain ⟨_, _, paid, rfl⟩ := chargeSlotStateGas_eq_ok h5
    have q := idle_chargeStateGas paid
    have r := idle_chargeGas h4
    have t := idle_accessStorageKey e2 e2.message.currentTarget (U256.toBeBytes word)
    have refill : ∀ (e : Evm fork Meter) (x : Address) (k : Bytes32) (n : Nat),
        Idle e (refillSlotStateGas e x k n) := fun e x k n => by
      unfold refillSlotStateGas
      rcases e.message.txEnv.frame with _ | view
      · exact ⟨rfl, rfl⟩
      · dsimp only
        repeat' split
        all_goals exact ⟨rfl, rfl⟩
    have all := t.trans (((refill _ _ _ _).trans r).trans q)
    refine ⟨congrArg (· + 1) (all.2.trans (p'.2.trans p.2)), word, new, _,
      p.1.trans (by rw [p'.1]; exact congrArg _ (congrArg _ all.1.symm)), s5, ?_⟩
    rw [← s2.message]
    cases set : TransactionState.setStorage _ e2.message.currentTarget (U256.toBeBytes word)
      new with
    | error e =>
      rw [set] at h6
      cases h6
    | ok out =>
      rw [set] at h6
      cases h6
      rfl
  · left
    exact ⟨rfl, ((((staticPop h1).trans (staticPop h2)).trans
      (staticStep_accessStorageKey e2 _ _)).trans (staticStep_recordStorageRead _ _ _)).trans
        (staticStep_exceptionalHalt _ e)⟩

private theorem jump_step {a b : Evm fork Meter} (h : jumpStep a = .ok b) :
    ∃ dest, a.stack.val = dest :: b.stack.val ∧ b.pc = dest.toNat := by
  obtain ⟨⟨dest, _⟩, h1, h⟩ := bind_ok_iff.mp h
  obtain ⟨_, h2, h⟩ := bind_ok_iff.mp h
  split at h
  · cases h
    exact ⟨dest, (pop_ h1).1.trans (congrArg _ (idle_chargeGas h2).1.symm), rfl⟩
  · cases h

private theorem jumpi_step {a b : Evm fork Meter} (h : jumpiStep a = .ok b) :
    ∃ dest cond, a.stack.val = dest :: cond :: b.stack.val ∧
      (cond = 0 ∧ b.pc = a.pc + 1 ∨ cond ≠ 0 ∧ b.pc = dest.toNat) := by
  obtain ⟨⟨dest, _⟩, h1, h⟩ := bind_ok_iff.mp h
  obtain ⟨⟨cond, _⟩, h2, h⟩ := bind_ok_iff.mp h
  obtain ⟨_, h3, h⟩ := bind_ok_iff.mp h
  have p := pop_ h1
  have p' := pop_ h2
  have q := idle_chargeGas h3
  refine ⟨dest, cond, ?_⟩
  split at h
  · rename_i zero
    cases h
    exact ⟨p.1.trans (by rw [p'.1]; exact congrArg _ (congrArg _ q.1.symm)),
      .inl ⟨zero, congrArg (· + 1) (q.2.trans (p'.2.trans p.2))⟩⟩
  split at h
  · rename_i some_ _
    cases h
    exact ⟨p.1.trans (by rw [p'.1]; exact congrArg _ (congrArg _ q.1.symm)), .inr ⟨some_, rfl⟩⟩
  · cases h


private theorem moves_log {n : Nat} {a b : Evm fork Meter} (h : logStep n a = .ok b) :
    Moves (n + 2) [] a b := by
  have topics : ∀ {n : Nat} {a b : Evm fork Meter} {topics : List Hash32},
      popTopics a n = .ok (topics, b) →
      ∃ old, old.length = n ∧ a.stack.val = old ++ b.stack.val ∧ b.pc = a.pc := by
    intro n
    induction n with
    | zero =>
      intro a b topics h
      cases h
      exact ⟨[], rfl, rfl, rfl⟩
    | succ n ih =>
      intro a b topics h
      obtain ⟨⟨x, _⟩, h1, h⟩ := bind_ok_iff.mp h
      obtain ⟨⟨_, _⟩, h2, h⟩ := bind_ok_iff.mp h
      cases h
      have p := pop_ h1
      obtain ⟨old, size, was, pc⟩ := ih h2
      exact ⟨x :: old, congrArg (· + 1) size, p.1.trans (by rw [was]; rfl), pc.trans p.2⟩
  obtain ⟨⟨x, _⟩, h1, h⟩ := bind_ok_iff.mp h
  obtain ⟨⟨y, _⟩, h2, h⟩ := bind_ok_iff.mp h
  obtain ⟨⟨_, _⟩, h3, h⟩ := bind_ok_iff.mp h
  obtain ⟨_, h4, h⟩ := bind_ok_iff.mp h
  dsimp only at h
  split at h
  · cases h
  · cases h
    have p := pop_ h1
    have p' := pop_ h2
    obtain ⟨old, size, was, pc⟩ := topics h3
    have q := idle_chargeGasAndMemory h4
    exact ⟨congrArg (· + 1) (q.2.trans (pc.trans (p'.2.trans p.2))), x :: y :: old, _,
      congrArg (· + 2) size, p.1.trans (by rw [p'.1, was]; rfl), q.1⟩

private theorem readFrame_step {cost : Nat} {value : Evm fork Meter → U256} {a b : Evm fork Meter}
    (h : readFrame cost value a = .ok b) :
    b.pc = a.pc + 1 ∧ ∃ mid : Evm fork Meter, mid.message = a.message ∧
      b.stack.val = value mid :: a.stack.val := by
  obtain ⟨_, h1, h⟩ := bind_ok_iff.mp h
  obtain ⟨_, h2, h⟩ := bind_ok_iff.mp h
  cases h
  have p := idle_chargeGas h1
  have q := push_ h2
  exact ⟨congrArg (· + 1) (q.2.trans p.2), _, (chargeGas_sameContext h1).message,
    q.1.trans (by rw [p.1])⟩

section

variable {fork : Fork} {Meter : Type} [GasMeter Meter]

/-! ## The queue of a request contract -/

/-- The slot of word `k` of the record at an index. -/
private def cell (D i k : Nat) : Bytes32 := U256.toBeBytes (BitVec.ofNat 256 (4 + D * i + k))

/-- A storage, and how many records count from the start of the queue. -/
private abbrev Old := (Bytes32 → U256) × Nat

/-- The head is as in the old storage, and the records below the bound are too. -/
private def Queue (D : Nat) (old : Old) (S : Bytes32 → U256) : Prop :=
  S (U256.toBeBytes 2) = old.1 (U256.toBeBytes 2) ∧ old.2 ≤ (S (U256.toBeBytes 3)).toNat ∧
    ∀ i, i < old.2 → ∀ k, k < D → S (cell D i k) = old.1 (cell D i k)

/-! ## A reader that knows some words of the stack -/

/-- Abstract domain for stack words: constants, tail, caller, indices, or record slots. -/
private inductive Abs where
  | any
  | num (n : Nat)
  | who
  | tail
  | up
  | mul
  | slot (k : Nat)

private structure Spot where
  pc : Nat
  stack : List Abs

private def Abs.Means (D : Nat) (now : Nat × Address) (x : U256) : Abs → Prop
  | .any => True
  | .num n => x.toNat = n
  | .who => x = now.2.toU256
  | .tail => x.toNat = now.1
  | .up => x.toNat = now.1 + 1
  | .mul => x.toNat = D * now.1
  | .slot k => x.toNat = 4 + D * now.1 + k

private def Stacks (D : Nat) (who : Nat × Address) : List Abs → List U256 → Prop
  | [], [] => True
  | a :: as, x :: xs => a.Means D who x ∧ Stacks D who as xs
  | _, _ => False

private def Abs.le : Abs → Abs → Bool
  | _, .any => true
  | .num a, .num b => Nat.beq a b
  | .who, .who => true
  | .tail, .tail => true
  | .up, .up => true
  | .mul, .mul => true
  | .slot a, .slot b => Nat.beq a b
  | _, _ => false

private def leStack : List Abs → List Abs → Bool
  | [], [] => true
  | a :: as, b :: bs => a.le b && leStack as bs
  | _, _ => false

section

variable {D : Nat} {who : Nat × Address}

private theorem Abs.Means.le {x : U256} {a b : Abs} (h : a.Means D who x) (le : a.le b = true) :
    b.Means D who x := by
  cases b with
  | any => trivial
  | num n =>
    cases a <;> first | (solve | cases le) | (cases Nat.eq_of_beq_eq_true le; exact h)
  | slot n =>
    cases a <;> first | (solve | cases le) | (cases Nat.eq_of_beq_eq_true le; exact h)
  | _ => cases a <;> first | (solve | cases le) | exact h

private theorem Stacks.le : ∀ {as bs : List Abs} {xs : List U256},
    Stacks D who as xs → leStack as bs = true → Stacks D who bs xs
  | [], [], [], _, _ => trivial
  | [], [], _ :: _, h, _ => h.elim
  | [], _ :: _, _, _, le => by cases le
  | _ :: _, [], _, _, le => by cases le
  | _ :: _, _ :: _, [], h, _ => h.elim
  | a :: as, b :: bs, x :: xs, h, le => by
    simp only [leStack, Bool.and_eq_true] at le
    exact ⟨h.1.le le.1, h.2.le le.2⟩

private theorem Stacks.length : ∀ {as : List Abs} {xs : List U256},
    Stacks D who as xs → xs.length = as.length
  | [], [], _ => rfl
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim
  | _ :: _, _ :: _, h => congrArg (· + 1) h.2.length

private theorem Stacks.drop : ∀ {k : Nat} {as : List Abs} {old rest : List U256},
    Stacks D who as (old ++ rest) → old.length = k → Stacks D who (as.drop k) rest
  | 0, as, old, rest, h, e => by
    cases old with
    | nil => exact h
    | cons _ _ => cases e
  | k + 1, as, old, rest, h, e => by
    cases old with
    | nil => cases e
    | cons x old =>
      cases as with
      | nil => exact h.elim
      | cons a as => exact h.2.drop (Nat.succ.inj e)

private theorem Stacks.anys {as : List Abs} {rest : List U256} (h : Stacks D who as rest) :
    ∀ new : List U256, Stacks D who (List.replicate new.length .any ++ as) (new ++ rest)
  | [] => h
  | _ :: new => ⟨trivial, h.anys new⟩

private theorem Stacks.get : ∀ {as : List Abs} {xs : List U256} {i : Nat} {x : U256},
    Stacks D who as xs → xs[i]? = some x → ∃ a, as[i]? = some a ∧ a.Means D who x
  | [], [], _, _, _, e => by cases e
  | [], _ :: _, _, _, h, _ => h.elim
  | _ :: _, [], _, _, h, _ => h.elim
  | a :: as, x :: xs, 0, _, h, e => by
    cases e
    exact ⟨a, rfl, h.1⟩
  | a :: as, x :: xs, i + 1, _, h, e => h.2.get e

private theorem Stacks.set : ∀ {as : List Abs} {xs : List U256} {i : Nat} {a : Abs}
    {x : U256}, Stacks D who as xs → a.Means D who x → Stacks D who (as.set i a) (xs.set i x)
  | [], [], _, _, _, _, _ => trivial
  | [], _ :: _, _, _, _, h, _ => h.elim
  | _ :: _, [], _, _, _, h, _ => h.elim
  | _ :: _, _ :: _, 0, _, _, h, k => ⟨k, h.2⟩
  | _ :: _, _ :: _, _ + 1, _, _, h, k => ⟨h.1, h.2.set k⟩

end

/-! ## The reader takes one step -/

/-- The words that an opcode takes and leaves, for those of which the reader keeps nothing. -/
private def arity : Op → Option (Nat × Nat)
  | .sub | .div | .lt | .gt | .and | .shl | .shr => some (2, 1)
  | .iszero | .calldataload => some (1, 1)
  | .callvalue | .calldatasize => some (0, 1)
  | .pop => some (1, 0)
  | .mstore | .mstore8 => some (2, 0)
  | .calldatacopy => some (3, 0)
  | .jumpdest => some (0, 0)
  | .log n => match n.val with
    | 0 => some (2, 0)
    | _ => none
  | _ => none

private def mulAbs (D : Nat) : Abs → Abs → Abs
  | .num n, .tail => cond (Nat.beq n D) .mul .any
  | _, _ => .any

private def addAbs : Abs → Abs → Abs
  | .num n, .tail => cond (Nat.beq n 1) .up .any
  | .num n, .mul => cond (Nat.beq n 4) (.slot 0) .any
  | .num n, .slot k => cond (Nat.ble n 9 && Nat.ble k 9) (.slot (k + n)) .any
  | _, _ => .any

private def loadAbs : Abs → Abs
  | .num n => cond (Nat.beq n 3) .tail .any
  | _ => .any

/-- The caller is not the system address. -/
private def eqAbs : Abs → Abs → Abs
  | .num n, .who => cond (Nat.beq n 0xfffffffffffffffffffffffffffffffffffffffe) (.num 0) .any
  | _, _ => .any

/-- Allowed contract writes stay outside the old queue, raise the tail, or append at the tail. -/
private def writes (D : Nat) : Abs → Abs → Bool
  | .num 1, _ => true
  | .num 3, .up => true
  | .slot k, _ => Nat.blt k D
  | _, _ => false

/-- After the write of the tail the reader forgets the stack. -/
private def after (a : Abs) (l : List Abs) : List Abs :=
  match a with
  | .num 3 => List.replicate l.length .any
  | _ => l

private def next (D : Nat) (op : Op) (arg : Nat) (s : Spot) : Option (List Spot) :=
  match op with
  | .stop | .«return» | .revert => some []
  | .push n => some [⟨s.pc + (n.val + 1), .num arg :: s.stack⟩]
  | .dup n => match s.stack[n.val]? with
    | some a => some [⟨s.pc + 1, a :: s.stack⟩]
    | none => none
  | .swap n => match s.stack with
    | top :: rest => match rest[n.val]? with
      | some a => some [⟨s.pc + 1, a :: rest.set n.val top⟩]
      | none => none
    | [] => none
  | .add => match s.stack with
    | a :: b :: rest => some [⟨s.pc + 1, addAbs a b :: rest⟩]
    | _ => none
  | .mul => match s.stack with
    | a :: b :: rest => some [⟨s.pc + 1, mulAbs D a b :: rest⟩]
    | _ => none
  | .eq => match s.stack with
    | a :: b :: rest => some [⟨s.pc + 1, eqAbs a b :: rest⟩]
    | _ => none
  | .caller => some [⟨s.pc + 1, .who :: s.stack⟩]
  | .sload => match s.stack with
    | a :: rest => some [⟨s.pc + 1, loadAbs a :: rest⟩]
    | _ => none
  | .sstore => match s.stack with
    | a :: b :: rest => cond (writes D a b) (some [⟨s.pc + 1, after a rest⟩]) none
    | _ => none
  | .jump => match s.stack with
    | .num d :: rest => some [⟨d, rest⟩]
    | _ => none
  | .jumpi => match s.stack with
    | .num _ :: .num 0 :: rest => some [⟨s.pc + 1, rest⟩]
    | .num d :: _ :: rest => some [⟨s.pc + 1, rest⟩, ⟨d, rest⟩]
    | _ => none
  | op => match arity op with
    | some (k, n) =>
      cond (Nat.ble k s.stack.length)
        (some [⟨s.pc + 1, List.replicate n .any ++ s.stack.drop k⟩]) none
    | none => none

end

section

variable {fork : Fork} {Meter : Type} [GasMeter Meter]

variable {D : Nat} {who address : Address} {old : Old} {C : ByteArray}

private theorem moves_calldataload {a b : Evm fork Meter} (h : calldataloadStep a = .ok b) :
    ∃ x, Moves 1 [x] a b := by
  obtain ⟨⟨x, _⟩, h1, h⟩ := bind_ok_iff.mp h
  obtain ⟨_, h2, h⟩ := bind_ok_iff.mp h
  obtain ⟨_, h3, h⟩ := bind_ok_iff.mp h
  cases h
  have p := pop_ h1
  have q := idle_chargeGas h2
  have r := push_ h3
  exact ⟨_, congrArg (· + 1) (r.2.trans (q.2.trans p.2)), [x], _, rfl, p.1,
    r.1.trans (by rw [q.1]; rfl)⟩

private theorem moves_mstore {a b : Evm fork Meter} (h : mstoreStep a = .ok b) :
    Moves 2 [] a b := by
  obtain ⟨⟨x, _⟩, h1, h⟩ := bind_ok_iff.mp h
  obtain ⟨⟨y, _⟩, h2, h⟩ := bind_ok_iff.mp h
  obtain ⟨_, h3, h⟩ := bind_ok_iff.mp h
  cases h
  have p := pop_ h1
  have p' := pop_ h2
  have q := idle_chargeGasAndMemory h3
  exact ⟨congrArg (· + 1) (q.2.trans (p'.2.trans p.2)), [x, y], _, rfl,
    p.1.trans (by rw [p'.1]; rfl), q.1⟩

private theorem moves_mstore8 {a b : Evm fork Meter} (h : mstore8Step a = .ok b) :
    Moves 2 [] a b := by
  obtain ⟨⟨x, _⟩, h1, h⟩ := bind_ok_iff.mp h
  obtain ⟨⟨y, _⟩, h2, h⟩ := bind_ok_iff.mp h
  obtain ⟨_, h3, h⟩ := bind_ok_iff.mp h
  cases h
  have p := pop_ h1
  have p' := pop_ h2
  have q := idle_chargeGasAndMemory h3
  exact ⟨congrArg (· + 1) (q.2.trans (p'.2.trans p.2)), [x, y], _, rfl,
    p.1.trans (by rw [p'.1]; rfl), q.1⟩

private theorem moves_copy {base : Nat} {source : ByteArray} {a b : Evm fork Meter}
    (h : copyToMemory base source a = .ok b) : Moves 3 [] a b := by
  obtain ⟨⟨x, _⟩, h1, h⟩ := bind_ok_iff.mp h
  obtain ⟨⟨y, _⟩, h2, h⟩ := bind_ok_iff.mp h
  obtain ⟨⟨z, _⟩, h3, h⟩ := bind_ok_iff.mp h
  obtain ⟨_, h4, h⟩ := bind_ok_iff.mp h
  cases h
  have p := pop_ h1
  have p' := pop_ h2
  have p'' := pop_ h3
  have q := idle_chargeGasAndMemory h4
  exact ⟨congrArg (· + 1) (q.2.trans (p''.2.trans (p'.2.trans p.2))), [x, y, z], _, rfl,
    p.1.trans (by rw [p'.1, p''.1]; rfl), q.1⟩

/-- The opcodes with an arity do what it says. -/
private theorem moves_of_arity {op : Op} {k n : Nat} (ar : arity op = some (k, n))
    {run : Evm fork Meter → Except EvmError (Evm fork Meter)} {evm after : Evm fork Meter}
    (hrun : instruction (Meter := Meter) fork op = some run) (h : run evm = .ok after) :
    ∃ new : List U256, new.length = n ∧ Moves k new evm after := by
  have one : (∃ x, Moves k [x] evm after) → n = 1 →
      ∃ new : List U256, new.length = n ∧ Moves k new evm after :=
    fun ⟨x, h⟩ e => ⟨[x], e.symm, h⟩
  have zero : Moves k [] evm after → n = 0 →
      ∃ new : List U256, new.length = n ∧ Moves k new evm after := fun h e => ⟨[], e.symm, h⟩
  cases op with
  | iszero => cases ar; cases hrun; exact one (moves_of_unary h) rfl
  | sub | div | lt | gt | and | shl | shr =>
    cases ar; cases hrun; exact one (moves_of_binary h) rfl
  | pop => cases ar; cases hrun; exact zero (moves_pop h) rfl
  | jumpdest => cases ar; cases hrun; exact zero (moves_jumpdest h) rfl
  | calldataload => cases ar; cases hrun; exact one (moves_calldataload h) rfl
  | callvalue | calldatasize => cases ar; cases hrun; exact one (moves_readFrame h) rfl
  | mstore => cases ar; cases hrun; exact zero (moves_mstore h) rfl
  | mstore8 => cases ar; cases hrun; exact zero (moves_mstore8 h) rfl
  | calldatacopy => cases ar; cases hrun; exact zero (moves_copy h) rfl
  | log i =>
    cases hrun
    obtain ⟨i, small⟩ := i
    rcases i with _ | i
    · cases ar; exact zero (moves_log h) rfl
    · cases ar
  | _ => cases ar

/-- The opcodes that write no storage, no nonce and no code. -/
private def mild : Op → Bool
  | .sstore | .tstore | .tload | .vouch | .selfdestruct | .setselfdelegate => false
  | .approve | .txparam | .framedataload | .framedatacopy | .frameparam | .hasclaim => false
  | _ => true

/-- These opcodes keep the code and the storage of each contract. -/
private theorem keeps_mild {op : Op} (gentle : mild op = true)
    {run : Evm fork Meter → Except EvmError (Evm fork Meter)} {evm after : Evm fork Meter}
    (hrun : instruction (Meter := Meter) fork op = some run) (h : run evm = .ok after) :
    KeepsAt address C evm.state after.state := by
  refine instruction_cases hrun ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> intro hf
  · exact keepsAt_staticStep (.of_sameContext (stackOnlyStep_sameContext hf h))
  · exact keepsAt_staticStep (.of_sameContext (controlFlowStep_sameContext hf h))
  · exact keepsAt_staticStep (.of_sameContext (memoryDataStep_sameContext hf h))
  · exact keepsAt_staticStep (staticStep_returnOpStep hf h)
  · exact keepsAt_staticStep (.of_sameContext (environmentStep_sameContext hf h))
  · exact keepsAt_staticStep (staticStep_accountStep hf h)
  · cases op with
    | sload => cases hf; exact keepsAt_staticStep (staticStep_sloadStep h)
    | _ => first | (solve | cases gentle) | cases hf
  · cases op <;> first | (solve | cases gentle) | cases hf
  · cases op with
    | log n =>
      cases hf
      obtain ⟨_, -, -, -, -, same, -⟩ := logStep_eq_ok h
      rw [same]
      exact .refl _
    | _ => cases hf
  · cases op <;> first | (solve | cases gentle) | cases hf
  · unfold frameStep at hf
    by_cases late : .hegota ≤ fork
    · rw [ite_eq_left late] at hf
      cases op <;> first | (solve | cases gentle) | cases hf
    · rw [ite_eq_right late] at hf
      cases hf
  · cases op <;> first | (solve | cases gentle) | cases hf

private theorem holds_set {tx tx' : TransactionState} {other : Address}
    {key : Bytes32} {value : U256}
    (h : tx.setStorage other key value = .ok tx') (holds : HoldsCode address C tx) :
    HoldsCode address C tx' := by
  have account : tx'.getAccount address = tx.getAccount address := by
    simp only [TransactionState.getAccount, TransactionState.getAccountOptional_setStorage h]
  refine ⟨by rw [account]; exact holds.1, ?_⟩
  exact (TransactionState.getCode_setStorage h _).trans holds.2

private theorem next_of_arity {op : Op} {arg k n : Nat} {s : Spot} (ar : arity op = some (k, n)) :
    next D op arg s = cond (Nat.ble k s.stack.length)
      (some [⟨s.pc + 1, List.replicate n .any ++ s.stack.drop k⟩]) none := by
  cases op with
  | log i =>
    show (match arity (.log i) with | some (k, n) => _ | none => _) = _
    rw [ar]
  | _ => first | (cases ar; rfl) | cases ar

private theorem mild_of_arity {op : Op} {k n : Nat} (ar : arity op = some (k, n)) :
    mild op = true := by
  cases op <;> first | rfl | cases ar

/-! ### The words that the instructions give -/

private theorem means_mul {x y : U256} {a b : Abs} {now : Nat × Address} (few : D ≤ 4)
    (range : now.1 < 2 ^ 250) (hx : a.Means D now x)
    (hy : b.Means D now y) : (mulAbs D a b).Means D now (mul x y) := by
  cases a with
  | num n =>
    cases b with
    | tail =>
      show (cond (Nat.beq n D) Abs.mul .any).Means D now _
      cases same : Nat.beq n D with
      | false => trivial
      | true =>
        have e : x.toNat = D := Eq.trans hx (Nat.eq_of_beq_eq_true same)
        have small : y.toNat = now.1 := hy
        have le := Nat.mul_le_mul_right now.1 few
        show (mul x y).toNat = D * now.1
        rw [show mul x y = x * y from rfl, BitVec.toNat_mul, e, small]
        exact Nat.mod_eq_of_lt (by omega)
    | _ => trivial
  | _ => trivial

private theorem means_add {x y : U256} {a b : Abs} {now : Nat × Address} (few : D ≤ 4)
    (range : now.1 < 2 ^ 250) (hx : a.Means D now x)
    (hy : b.Means D now y) : (addAbs a b).Means D now (add x y) := by
  cases a with
  | num n =>
    have hx : x.toNat = n := hx
    cases b with
    | tail =>
      show (cond (Nat.beq n 1) Abs.up .any).Means D now _
      cases same : Nat.beq n 1 with
      | false => trivial
      | true =>
        have e := Nat.eq_of_beq_eq_true same
        have is_ : y.toNat = now.1 := hy
        show (add x y).toNat = now.1 + 1
        rw [show add x y = x + y from rfl, BitVec.toNat_add]
        omega
    | mul =>
      show (cond (Nat.beq n 4) (Abs.slot 0) .any).Means D now _
      cases same : Nat.beq n 4 with
      | false => trivial
      | true =>
        have e := Nat.eq_of_beq_eq_true same
        have is_ : y.toNat = D * now.1 := hy
        have le := Nat.mul_le_mul_right now.1 few
        show (add x y).toNat = 4 + D * now.1 + 0
        rw [show add x y = x + y from rfl, BitVec.toNat_add]
        generalize D * now.1 = p at *
        omega
    | slot k =>
      show (cond (Nat.ble n 9 && Nat.ble k 9) (Abs.slot (k + n)) .any).Means D now _
      cases both : Nat.ble n 9 && Nat.ble k 9 with
      | false => trivial
      | true =>
        obtain ⟨one, two⟩ := Bool.and_eq_true_iff.mp both
        have one := Nat.le_of_ble_eq_true one
        have two := Nat.le_of_ble_eq_true two
        have is_ : y.toNat = 4 + D * now.1 + k := hy
        have le := Nat.mul_le_mul_right now.1 few
        show (add x y).toNat = 4 + D * now.1 + (k + n)
        rw [show add x y = x + y from rfl, BitVec.toNat_add]
        generalize D * now.1 = p at *
        omega
    | _ => trivial
  | _ => trivial

private theorem means_eq {x y : U256} {a b : Abs} {now : Nat × Address}
    (never : now.2 ≠ SYSTEM_ADDRESS) (hx : a.Means D now x) (hy : b.Means D now y) :
    (eqAbs a b).Means D now (equal x y) := by
  cases a with
  | num n =>
    cases b with
    | who =>
      show (cond (Nat.beq n _) (Abs.num 0) .any).Means D now _
      cases same : Nat.beq n 0xfffffffffffffffffffffffffffffffffffffffe with
      | false => trivial
      | true =>
        have e : x.toNat = _ := Eq.trans hx (Nat.eq_of_beq_eq_true same)
        have w : y = now.2.toU256 := hy
        have s : x = SYSTEM_ADDRESS.toU256 := BitVec.eq_of_toNat_eq (e.trans (by decide +kernel))
        have ne : x ≠ y := fun h => never (by
          have h := congrArg toAddressMasked (w.symm.trans (h.symm.trans s))
          rwa [toAddressMasked_toU256, toAddressMasked_toU256] at h)
        show (equal x y).toNat = 0
        simp [equal, ne]
    | _ => trivial
  | _ => trivial

/-- The word that SLOAD gives. -/
private theorem means_load {x : U256} {a : Abs} {S : Bytes32 → U256} {now : Nat × Address}
    (tail : (S (U256.toBeBytes 3)).toNat = now.1) (hx : a.Means D now x) :
    (loadAbs a).Means D now (S (U256.toBeBytes x)) := by
  cases a with
  | num n =>
    show (cond (Nat.beq n 3) Abs.tail .any).Means D now _
    cases same : Nat.beq n 3 with
    | false => trivial
    | true =>
      have e : x.toNat = 3 := Eq.trans hx (Nat.eq_of_beq_eq_true same)
      rw [show x = 3 from BitVec.eq_of_toNat_eq e]
      exact tail
  | _ => trivial

/-- A write that the reader accepts keeps the head and the old records. -/
private theorem queue_set {S T : Bytes32 → U256} {a b : Abs} {word new : U256} {now : Nat × Address}
    (few : D ≤ 4) (range : now.1 < 2 ^ 250) (tail : (S (U256.toBeBytes 3)).toNat = now.1)
    (was : Queue D old S) (self : T (U256.toBeBytes word) = new)
    (rest : ∀ key, key ≠ word → T (U256.toBeBytes key) = S (U256.toBeBytes key))
    (hx : a.Means D now word) (hy : b.Means D now new) (ok : writes D a b = true) :
    Queue D old T ∧ (a ≠ .num 3 → (T (U256.toBeBytes 3)).toNat = now.1) := by
  obtain ⟨head, long, cells⟩ := was
  have low_ : old.2 ≤ now.1 := by rw [← tail]; exact long
  have low : ∀ i, i < old.2 → ∀ k, k < D →
      (BitVec.ofNat 256 (4 + D * i + k)).toNat = 4 + D * i + k ∧ D * i + D ≤ D * now.1 := by
    intro i hi k hk
    have one : D * (i + 1) ≤ D * now.1 := Nat.mul_le_mul_left D (by omega)
    have two := Nat.mul_le_mul_right now.1 few
    rw [Nat.mul_add, Nat.mul_one] at one
    refine ⟨?_, one⟩
    rw [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  have two : (2 : U256).toNat = 2 := by decide
  have three : (3 : U256).toNat = 3 := by decide
  -- A word that is neither the head nor a word of an old record.
  have calm : word.toNat ≠ 2 → (∀ i, i < old.2 → ∀ k, k < D → word.toNat ≠ 4 + D * i + k) →
      old.2 ≤ (T (U256.toBeBytes 3)).toNat → Queue D old T := by
    intro h2 hr ht
    refine ⟨(rest 2 fun e => h2 (by rw [← e]; exact two)).trans head, ht, fun i hi k hk => ?_⟩
    exact (rest _ fun e => hr i hi k hk (by rw [← e]; exact (low i hi k hk).1)).trans
      (cells i hi k hk)
  have keep : word.toNat ≠ 3 → (T (U256.toBeBytes 3)).toNat = now.1 := fun h => by
    rw [rest 3 fun e => h (by rw [← e]; exact three)]
    exact tail
  cases a with
  | num n =>
    have hx : word.toNat = n := hx
    obtain _ | _ | _ | _ | n := n
    · cases ok
    · have k3 := keep (by omega)
      exact ⟨calm (by omega) (fun i hi k hk => by omega)
        (by rw [k3, ← tail]; exact long), fun _ => k3⟩
    · cases ok
    · cases b with
      | up =>
        have new_ : new.toNat = now.1 + 1 := hy
        have long : old.2 ≤ now.1 := by rw [← tail]; exact long
        refine ⟨calm (by omega) (fun i hi k hk => by omega) ?_, fun no => absurd rfl no⟩
        rw [show (3 : U256) = word from BitVec.eq_of_toNat_eq (three.trans hx.symm), self]
        omega
      | _ => cases ok
    · cases ok
  | slot k =>
    have less : k < D := Nat.le_of_ble_eq_true ok
    have hx : word.toNat = 4 + D * now.1 + k := hx
    have k3 := keep (by omega)
    refine ⟨calm (by omega) (fun i hi j hj => ?_)
      (by rw [k3, ← tail]; exact long), fun _ => k3⟩
    have := (low i hi j hj).2
    omega
  | _ => cases ok

/-- The frame is at the spot. -/
private structure At (D : Nat) (evm : Evm fork Meter) (s : Spot) : Prop where
  pc : evm.pc = s.pc
  stack : Stacks D ((evm.state.getStorage evm.message.currentTarget (U256.toBeBytes 3)).toNat,
    evm.message.caller) s.stack evm.stack.val

private theorem stops_haltWithOutput {a b : Evm fork Meter} (h : haltWithOutput a = .ok b) :
    b.running = false := by
  obtain ⟨⟨_, _⟩, h1, h⟩ := bind_ok_iff.mp h
  obtain ⟨⟨_, _⟩, h2, h⟩ := bind_ok_iff.mp h
  obtain ⟨_, h3, h⟩ := bind_ok_iff.mp h
  cases h
  rfl

/-- An instruction that the reader accepts keeps the queue, and goes to a spot of the reader. -/
private theorem next_right {op : Op} {arg : Nat} {s : Spot} {l : List Spot} (few : D ≤ 4)
    -- The hypothesis holds.
    (known : next D op arg s = some l) {evm after : Evm fork Meter} (here : At D evm s)
    -- The hypothesis holds.
    (never : evm.message.caller ≠ SYSTEM_ADDRESS) (at_ : evm.message.currentTarget = address)
    -- The hypothesis holds.
    (range : (evm.state.getStorage address (U256.toBeBytes 3)).toNat < 2 ^ 250)
    -- The hypothesis holds.
    (good : GoodAt address C (Queue D old) evm.state)
    -- The hypothesis holds.
    (data : ∀ n, op = .push n → (pushData evm.code evm.pc n).toNat = arg)
    {run : Evm fork Meter → Except EvmError (Evm fork Meter)}
    -- The hypothesis holds.
    (hrun : instruction (Meter := Meter) fork op = some run) (h : run evm = .ok after)
    -- The hypothesis holds.
    (msg : after.message = evm.message) :
    -- The conclusion holds.
    GoodAt address C (Queue D old) after.state ∧
      (after.running = true → ∃ t ∈ l, At D after t) := by
  obtain ⟨pc, stack⟩ := here
  rw [at_] at stack
  have same : mild op = true → after.state.getStorage address = evm.state.getStorage address :=
    fun gentle => (keeps_mild gentle hrun h good.1).2
  have pick : mild op = true → ∀ t ∈ l, after.pc = t.pc →
      Stacks D ((evm.state.getStorage address (U256.toBeBytes 3)).toNat, evm.message.caller)
        t.stack after.stack.val →
      GoodAt address C (Queue D old) after.state ∧
        (after.running = true → ∃ t ∈ l, At D after t) := fun gentle t mem p st =>
    ⟨good.of_keepsAt (keeps_mild gentle hrun h), fun _ =>
      ⟨t, mem, p, by rw [msg, at_, same gentle]; exact st⟩⟩
  have ends : mild op = true → after.running = false →
      GoodAt address C (Queue D old) after.state ∧
        (after.running = true → ∃ t ∈ l, At D after t) :=
    fun gentle stops => ⟨good.of_keepsAt (keeps_mild gentle hrun h),
      fun no => by rw [stops] at no; cases no⟩
  cases ar : arity op with
  | some kn =>
    obtain ⟨k, n⟩ := kn
    rw [next_of_arity ar] at known
    obtain ⟨new, size, p, gone, rest, long, was, is_⟩ := moves_of_arity ar hrun h
    rw [was] at stack
    have all := stack.length
    rw [List.length_append, long] at all
    rw [Nat.ble_eq_true_of_le (by omega : k ≤ s.stack.length), Bool.cond_true] at known
    cases known
    refine pick (mild_of_arity ar) _ List.mem_cons_self (p.trans (by rw [pc])) ?_
    rw [is_, ← size]
    exact (stack.drop long).anys new
  | none =>
    obtain ⟨spc, sst⟩ := s
    dsimp only at stack pc
    cases op with
    | stop =>
      cases hrun
      cases h
      exact ends rfl rfl
    | «return» =>
      cases hrun
      exact ends rfl (stops_haltWithOutput h)
    | revert =>
      refine ends rfl ?_
      have halt : revertStep evm = .ok after := by
        refine instruction_cases hrun ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> intro hf <;>
          first
          | (solve | cases hf)
          | (unfold returnOpStep at hf
             dsimp only at hf
             split at hf <;> cases hf
             exact h)
          | (unfold frameStep at hf
             split at hf <;> cases hf)
      obtain ⟨_, h1, e⟩ := bind_ok_iff.mp halt
      cases e
      have stops := stops_haltWithOutput h1
      exact stops
    | push n =>
      cases known
      cases hrun
      obtain ⟨p, q⟩ := push_step h
      refine pick rfl _ List.mem_cons_self (p.trans (by rw [pc])) ?_
      rw [q]
      exact ⟨data n rfl, stack⟩
    | dup n =>
      cases hrun
      obtain ⟨p, x, found, q⟩ := dup_step h
      obtain ⟨a, there, means⟩ := stack.get found
      simp only [next, there] at known
      cases known
      refine pick rfl _ List.mem_cons_self (p.trans (by rw [pc])) ?_
      rw [q]
      exact ⟨means, stack⟩
    | swap n =>
      cases hrun
      obtain ⟨p, top, rest, x, was, found, q⟩ := swap_step h
      rw [was] at stack
      cases sst with
      | nil => exact stack.elim
      | cons a as =>
        obtain ⟨b, there, means⟩ := stack.2.get found
        simp only [next, there] at known
        cases known
        refine pick rfl _ List.mem_cons_self (p.trans (by rw [pc])) ?_
        rw [q]
        exact ⟨means, stack.2.set stack.1⟩
    | add =>
      cases hrun
      obtain ⟨p, x, y, rest, was, q⟩ := moves_binary h
      rw [was] at stack
      obtain _ | ⟨a, _ | ⟨b, as⟩⟩ := sst
      · exact stack.elim
      · exact stack.2.elim
      · cases known
        refine pick rfl _ List.mem_cons_self (p.trans (by rw [pc])) ?_
        rw [q]
        exact ⟨means_add few range stack.1 stack.2.1, stack.2.2⟩
    | mul =>
      cases hrun
      obtain ⟨p, x, y, rest, was, q⟩ := moves_binary h
      rw [was] at stack
      obtain _ | ⟨a, _ | ⟨b, as⟩⟩ := sst
      · exact stack.elim
      · exact stack.2.elim
      · cases known
        refine pick rfl _ List.mem_cons_self (p.trans (by rw [pc])) ?_
        rw [q]
        exact ⟨means_mul few range stack.1 stack.2.1, stack.2.2⟩
    | eq =>
      cases hrun
      obtain ⟨p, x, y, rest, was, q⟩ := moves_binary h
      rw [was] at stack
      obtain _ | ⟨a, _ | ⟨b, as⟩⟩ := sst
      · exact stack.elim
      · exact stack.2.elim
      · cases known
        refine pick rfl _ List.mem_cons_self (p.trans (by rw [pc])) ?_
        rw [q]
        exact ⟨means_eq never stack.1 stack.2.1, stack.2.2⟩
    | caller =>
      cases hrun
      cases known
      obtain ⟨p, mid, same, q⟩ := readFrame_step h
      refine pick rfl _ List.mem_cons_self (p.trans (by rw [pc])) ?_
      rw [q]
      exact ⟨congrArg (fun m : Message fork => m.caller.toU256) same, stack⟩
    | sload =>
      cases hrun
      obtain ⟨p, word, rest, was, q⟩ := sload_step h
      rw [was] at stack
      obtain _ | ⟨a, as⟩ := sst
      · exact stack.elim
      · cases known
        refine pick rfl _ List.mem_cons_self (p.trans (by rw [pc])) ?_
        rw [q, at_]
        exact ⟨means_load rfl stack.1, stack.2⟩
    | jump =>
      cases hrun
      obtain ⟨dest, was, p⟩ := jump_step h
      rw [was] at stack
      obtain _ | ⟨a, as⟩ := sst
      · exact stack.elim
      · cases a with
        | num d =>
          cases known
          exact pick rfl _ List.mem_cons_self (p.trans stack.1) stack.2
        | _ => cases known
    | jumpi =>
      cases hrun
      obtain ⟨dest, cond_, was, way⟩ := jumpi_step h
      rw [was] at stack
      obtain _ | ⟨a, _ | ⟨b, as⟩⟩ := sst
      · exact stack.elim
      · exact stack.2.elim
      · have two : Stacks D _ as _ := stack.2.2
        have fall : after.pc = evm.pc + 1 → (⟨spc + 1, as⟩ : Spot) ∈ l →
            GoodAt address C (Queue D old) after.state ∧
            (after.running = true → ∃ t ∈ l, At D after t) := fun p mem =>
          pick rfl _ mem (p.trans (by rw [pc])) two
        have goes : ∀ d, a = .num d → l = [⟨spc + 1, as⟩, ⟨d, as⟩] →
            GoodAt address C (Queue D old) after.state ∧
            (after.running = true → ∃ t ∈ l, At D after t) := fun d e el => by
          subst e el
          rcases way with ⟨-, p⟩ | ⟨-, p⟩
          · exact fall p List.mem_cons_self
          · exact pick rfl _ (List.mem_cons_of_mem _ List.mem_cons_self) (p.trans stack.1) two
        cases a with
        | num d =>
          cases b with
          | num m =>
            cases m with
            | zero =>
              cases known
              rcases way with ⟨-, p⟩ | ⟨no, -⟩
              · exact fall p List.mem_cons_self
              · exact absurd (BitVec.eq_of_toNat_eq (y := (0 : U256)) (show cond_.toNat = 0 from
                stack.2.1)) no
            | succ m => cases known; exact goes d rfl rfl
          | _ => cases known; exact goes d rfl rfl
        | _ => cases known
    | sstore =>
      cases hrun
      rcases sstore_step h with ⟨stops, static⟩ | ⟨p, word, new, mid, was, static, set⟩
      · exact ⟨good.of_keepsAt (keepsAt_staticStep static), fun no => by
          rw [stops] at no
          cases no⟩
      rw [was] at stack
      rw [at_] at set
      have calm := good.of_keepsAt (keepsAt_staticStep static)
      obtain _ | ⟨a, _ | ⟨b, as⟩⟩ := sst
      · exact stack.elim
      · exact stack.2.elim
      cases ok : writes D a b with
      | false =>
        simp only [next, ok] at known
        cases known
      | true =>
        simp only [next, ok] at known
        cases known
        have kept : (mid.state.getStorage address (U256.toBeBytes 3)).toNat =
            (evm.state.getStorage address (U256.toBeBytes 3)).toNat := by
          rw [(keepsAt_staticStep static good.1).2]
        obtain ⟨queue, tail⟩ := queue_set few range kept calm.2
          (TransactionState.getStorage_setStorage_self set)
          (fun key ne => TransactionState.getStorage_setStorage_of_ne set
            (.inr fun e => ne (U256.toBeBytes_inj e))) stack.1 stack.2.1 ok
        refine ⟨⟨holds_set set calm.1, queue⟩,
          fun _ => ⟨_, List.mem_cons_self, p.trans (by rw [pc]), ?_⟩⟩
        rw [msg, at_]
        by_cases third : a = .num 3
        · subst third
          have long := stack.2.2.length
          have := Stacks.anys (D := D) (as := []) (rest := [])
            (who := ((after.state.getStorage address (U256.toBeBytes 3)).toNat,
              evm.message.caller)) trivial after.stack.val
          rw [List.append_nil, List.append_nil, long] at this
          exact this
        · rw [tail third]
          have : EthLib.Execution.Blocks.RequestQueue.after a as = as := by
            unfold EthLib.Execution.Blocks.RequestQueue.after
            split
            · exact absurd rfl third
            · rfl
          rw [this]
          exact stack.2.2
    | _ =>
      first
      | (solve | cases ar)
      | (solve | cases known)
      | (simp only [next, ar] at known; cases known)

end

section

variable {fork : Fork} {Meter : Type} [GasMeter Meter]

variable {D : Nat} {C : ByteArray}

private def dataAt (n size pc k : Nat) : Nat := n >>> (8 * (size - 1 - (pc + k))) % 256 ^ k

/-- The data that the opcode reads from the code. -/
private def argOf (n size pc : Nat) : Op → Nat
  | .push k => dataAt n size pc k.val
  | _ => 0

/-- Whether the data of the opcode lies in the code. -/
private def fitsOf (size pc : Nat) : Op → Bool
  | .push k => decide (pc + k.val < size)
  | _ => true

/-- The marks, as a search tree on the counter. -/
private inductive Marks where
  | leaf (marks : List Spot)
  | node (pc : Nat) (low high : Marks)

private def Marks.toList : Marks → List Spot
  | .leaf marks => marks
  | .node _ low high => low.toList ++ high.toList

/-- Whether one of the marks covers this spot. -/
private def covered : Marks → Spot → Bool
  | .leaf marks, t => marks.any fun m => Nat.beq m.pc t.pc && leStack t.stack m.stack
  | .node pc low high, t => cond (Nat.ble pc t.pc) (covered high t) (covered low t)

/-- `f n`, where the kernel computes the number `n` first, once. -/
private def once (f : Nat → Bool) : Nat → Bool
  | 0 => f 0
  | m + 1 => f (m + 1)

private theorem once_eq (f : Nat → Bool) (n : Nat) : once f n = f n := by
  cases n <;> rfl

/-- The reader walks from a spot, and stops at each JUMPDEST that a mark covers. -/
private def walk (D n size : Nat) (marks : Marks) : Nat → Spot → Bool
  | 0, _ => false
  | fuel + 1, s =>
    once (fun pc => cond (Nat.blt pc size)
      (once (fun byte => match Op.decode (UInt8.ofNat byte) with
        | none => true
        | some op =>
          fitsOf size pc op &&
          match next D op (argOf n size pc op) ⟨pc, s.stack⟩ with
          | none => false
          | some l => l.all fun t =>
            (Nat.beq (Logic.NatCode.natByte n size t.pc).toNat 0x5b && covered marks t) ||
              walk D n size marks fuel t) (Logic.NatCode.natByte n size pc).toNat) true) s.pc

private theorem walk_step {n size fuel : Nat} {marks : Marks} {s : Spot} {op : Op}
    (h : walk D n size marks (fuel + 1) s = true) (inside : s.pc < size)
    (decoded : Op.decode (Logic.NatCode.natByte n size s.pc) = some op) :
    fitsOf size s.pc op = true ∧ ∃ l, next D op (argOf n size s.pc op) s = some l ∧
      ∀ t ∈ l, covered marks t = true ∨ walk D n size marks fuel t = true := by
  rw [walk, once_eq] at h
  rw [show Nat.blt s.pc size = true from Nat.ble_eq_true_of_le inside, Bool.cond_true, once_eq] at h
  rw [UInt8.ofNat_toNat, decoded] at h
  simp only [Bool.and_eq_true] at h
  refine ⟨h.1, ?_⟩
  have h := h.2
  cases known : next D op (argOf n size s.pc op) s with
  | none =>
    rw [known] at h
    cases h
  | some l =>
    rw [known] at h
    refine ⟨l, rfl, fun t mem => ?_⟩
    have one := List.all_eq_true.mp h t mem
    simp only [Bool.or_eq_true, Bool.and_eq_true] at one
    exact one.imp (·.2) id

/-- The reader finished its walk from the spot. -/
private def Read (D n size : Nat) (marks : Marks) (s : Spot) : Prop :=
  ∃ fuel, walk D n size marks fuel s = true

omit [GasMeter Meter] in
/-- The walk goes on from a mark. -/
private theorem at_covered {t : Spot} {evm : Evm fork Meter} (here : At D evm t) :
    ∀ {marks : Marks}, covered marks t = true → ∃ m ∈ marks.toList, At D evm m
  | .leaf marks, c => by
    unfold covered at c
    obtain ⟨m, mem, c⟩ := List.any_eq_true.mp c
    obtain ⟨pc, stack⟩ := Bool.and_eq_true_iff.mp c
    exact ⟨m, mem, here.pc.trans (Nat.eq_of_beq_eq_true pc).symm, here.stack.le stack⟩
  | .node pc low high, c => by
    unfold covered at c
    cases way : Nat.ble pc t.pc with
    | true =>
      rw [way] at c
      obtain ⟨m, mem, there⟩ := at_covered here (marks := high) c
      exact ⟨m, List.mem_append_right _ mem, there⟩
    | false =>
      rw [way] at c
      obtain ⟨m, mem, there⟩ := at_covered here (marks := low) c
      exact ⟨m, List.mem_append_left _ mem, there⟩

omit [GasMeter Meter] in
/-- The opcode of a frame at a spot, and the data of a PUSH there, are those of the number. -/
private theorem opcode_at {n size : Nat} (code : C = NatCode.ofNat n size) {evm : Evm fork Meter}
    {s : Spot} (hc : evm.code = C) (pc : evm.pc = s.pc) (inside : evm.pc < evm.code.size)
    {op : Op} (decoded : Op.ofByte fork evm.code[evm.pc] = some op) :
    s.pc < size ∧ Op.decode (NatCode.natByte n size s.pc) = some op ∧
      ∀ k : Fin 33, s.pc + k.val < size →
        (pushData evm.code evm.pc k.val).toNat = dataAt n size s.pc k.val := by
  have all : evm.code = NatCode.ofNat n size := hc.trans code
  have long : evm.code.size = size := by rw [all]; exact NatCode.size_ofNat _ _
  refine ⟨by rw [← pc, ← long]; exact inside, ?_, fun k fits => ?_⟩
  · have one := (Option.filter_eq_some_iff.mp decoded).1
    have two : byteAtOrZero evm.code evm.pc = evm.code[evm.pc] := by
      simp only [byteAtOrZero, dite_eq_left inside]
    rw [← two, all, NatCode.byteAtOrZero_ofNat, pc] at one
    exact one
  · rw [all, pc, Logic.NatCode.pushData_ofNat _ _ _ _ fits, BitVec.toNat_ofNat]
    refine Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.pow_pos (by decide))) ?_)
    rw [show (2 : Nat) ^ 256 = 256 ^ 32 from by decide +kernel]
    exact Nat.pow_le_pow_right (by decide) (Nat.le_of_lt_succ k.isLt)

/-- The reader accepts no opcode that sends a message. -/
private theorem no_message {op : Op} {arg : Nat} {s : Spot} {l : List Spot}
    (known : next D op arg s = some l) {run : Evm fork Meter → Except EvmError (StepResult fork
      Meter)}
    (hrun : messageInstruction fork op = some run) : False := by
  cases op <;> first | (solve | cases hrun) | (solve | cases known)

omit [GasMeter Meter] in
/-- From a spot that the reader read, the next spot is read too. -/
private theorem read_next {n size : Nat} {marks : Marks}
    (all : ∀ m ∈ marks.toList, Read D n size marks m)
    {s t : Spot} {op : Op} {l : List Spot} {evm : Evm fork Meter}
    (read : Read D n size marks s) (inside : s.pc < size)
    (decoded : Op.decode (Logic.NatCode.natByte n size s.pc) = some op)
    (known : next D op (argOf n size s.pc op) s = some l) (mem : t ∈ l) (here : At D evm t) :
    ∃ m, Read D n size marks m ∧ At D evm m := by
  obtain ⟨fuel, read⟩ := read
  cases fuel with
  | zero => cases read
  | succ fuel =>
    obtain ⟨-, l', known', each⟩ := walk_step read inside decoded
    rw [known] at known'
    cases known'
    rcases each t mem with c | one
    · obtain ⟨m, mem, here⟩ := at_covered here c
      exact ⟨m, all m mem, here⟩
    · exact ⟨t, ⟨fuel, one⟩, here⟩

/-- A spot that the reader read has a next step. -/
private theorem read_known {n size : Nat} {marks : Marks} {s : Spot} {op : Op}
    (read : Read D n size marks s) (inside : s.pc < size)
    (decoded : Op.decode (Logic.NatCode.natByte n size s.pc) = some op) :
    (∀ k, op = .push k → s.pc + k.val < size) ∧
      ∃ l, next D op (argOf n size s.pc op) s = some l := by
  obtain ⟨fuel, read⟩ := read
  cases fuel with
  | zero => cases read
  | succ fuel =>
    obtain ⟨fits, l, known, -⟩ := walk_step read inside decoded
    refine ⟨fun k e => ?_, l, known⟩
    subst e
    exact of_decide_eq_true fits

end

section

variable {fork : Fork} {Meter : Type} [GasMeter Meter]

variable {address : Address} {D : Nat} {old : Old} {C : ByteArray}

/-- Each frame of the contract is at a spot that the reader read. -/
private def Stands (D : Nat) (old : Old) (address : Address) (C : ByteArray)
    (n size : Nat) (marks : Marks) (evm : Evm fork Meter) : Prop :=
  GoodAt address C (Queue D old) evm.state ∧ (evm.message.currentTarget = address →
    evm.code = C ∧ (evm.running = true → ∃ s, Read D n size marks s ∧ At D evm s))

/-- What a start asks. -/
private def Good (D : Nat) (old : Old) (address : Address) (C : ByteArray)
    (n size : Nat) (marks : Marks) : BurnStart fork Meter → Prop
  | .frame evm | .body evm => Stands D old address C n size marks evm
  | .call message state _ _ => GoodAt address C (Queue D old) state ∧
      (message.currentTarget = address → message.code = C)
  | .create message state _ _ => GoodAt address C (Queue D old) state ∧
      message.currentTarget ≠ address ∧ message.codeAddress = none

/-- A fair frame avoids code-hash collisions, system calls at the contract, and tail overflow. -/
private def Fair (address : Address) (C : ByteArray) (evm : Evm fork Meter) : Prop :=
  FrameApart C evm ∧ (evm.message.currentTarget = address → evm.message.caller ≠ SYSTEM_ADDRESS ∧
    (evm.state.getStorage address (U256.toBeBytes 3)).toNat < 2 ^ 250)

/-- A step of a frame elsewhere keeps the account of the contract. -/
private theorem keeps_elsewhere (hyp : CodeHyp C) (before : fork < .hegota)
    {evm after : Evm fork Meter}
    (h : step fork evm = .ok (.next after)) (ne : evm.message.currentTarget ≠ address) :
    KeepsAt address C evm.state after.state :=
  ((stepRules_keepsAt hyp fun late => absurd late (Nat.not_le_of_lt before)).step_of_approveSince
    (fun late => absurd late (Nat.not_le_of_lt before)) h).2 ne

private theorem keeps_caller (hyp : CodeHyp C) (before : fork < .hegota)
    {evm caller : Evm fork Meter}
    {message : Message fork} {resume : Evm fork Meter → Except EvmError (Evm fork Meter)}
    (h : step fork evm = .ok (.child caller message resume))
    (ne : evm.message.currentTarget ≠ address) : KeepsAt address C evm.state caller.state :=
  ((stepRules_keepsAt hyp fun late => absurd late (Nat.not_le_of_lt before)).step_of_approveSince
    (fun late => absurd late (Nat.not_le_of_lt before)) h).1.2 ne

private theorem start_child {caller : Evm fork Meter} {message : Message fork} {n size : Nat}
    {marks : Marks} (good : GoodAt address C (Queue D old) caller.state)
    (runs : message.target ≠ none → message.currentTarget = address → message.code = C)
    (away : message.target = none → message.currentTarget ≠ address ∧
      message.codeAddress = none) :
    Good D old address C n size marks (BurnStart.child caller message) := by
  unfold BurnStart.child
  cases target : message.target with
  | none => exact ⟨good, away target⟩
  | some _ => exact ⟨good, runs (by rw [target]; exact Option.some_ne_none _)⟩

/-- The account of the contract runs its own code. -/
private theorem code_of_calls (hyp : CodeHyp C) {tx : TransactionState} {message : Message fork}
    (code : HoldsCode address C tx) (calls : CallsCode tx message)
    (to_ : message.currentTarget = address) : message.code = C := by
  refine calls C (by rw [to_, code.1]; exact code.2) ?_
  by_cases late : fork ≥ .pectra
  · rw [ite_eq_left late, hyp.noDelegate]
  · rw [ite_eq_right late]

/-- A call that runs the code of no account ends with the output of a frame that it reaches. -/
private theorem output_reached {start : BurnStart fork Meter}
    {ended : Evm fork Meter} {burns : BurnLog}
    (h : RunBurns fork Meter start ended burns) {message : Message fork}
    {state : TransactionState} {substate : Substate} {meter : Meter}
    (e : start = .call message state substate meter) (plain : message.codeAddress = none)
    (ok : ended.error = none) :
    ∃ last, RunReaches fork Meter start last ∧ last.output = ended.output := by
  cases h with
  | @call _ _ entry _ entrySubstate _ last _ entered run _ =>
    cases e
    have noPrecompile : precompileAddress fork message = none := by
      unfold precompileAddress
      rw [plain]
      rfl
    have same : rollbackOnError state last = last ∧ last.error = none := by
      rcases rollbackOnError_cases state last with ⟨some_, hs⟩ | ⟨none, hs⟩
      · rw [hs] at ok
        dsimp only at ok
        rw [ok] at some_
        cases some_
      · exact ⟨hs, none⟩
    rw [same.1]
    cases run with
    | bodyFrame selected _ run =>
      exact ⟨last, .call entered (.body selected (run.reaches_of_frame _ rfl same.2)), rfl⟩
    | skipPrecompile _ _ selected _ _ => cases noPrecompile.symm.trans selected
    | precompile selected _ _ _ => cases noPrecompile.symm.trans selected
    | verifierSkip _ selected _ =>
      have selected : message.codeAddress.filter (isProtocolVerifier fork) = _ := selected
      rw [plain] at selected
      cases selected
    | verifierHalt _ selected _ =>
      have selected : message.codeAddress.filter (isProtocolVerifier fork) = _ := selected
      rw [plain] at selected
      cases selected
  | _ => cases e

/-- A run from a good start leaves no new record of the address in the queue. -/
private theorem run_good (hyp : CodeHyp C) (few : D ≤ 4)
    (before : fork < .hegota) {n size : Nat} {marks : Marks} (code : C = NatCode.ofNat n size)
    (all : ∀ m ∈ marks.toList, Read D n size marks m) (first : Read D n size marks ⟨0, []⟩)
    {start : BurnStart fork Meter} {ended : Evm fork Meter} {burns : BurnLog}
    (h : RunBurns fork Meter start ended burns) (fair : ReachesAll (Fair address C) start)
    (good : Good D old address C n size marks start) :
    GoodAt address C (Queue D old) ended.state := by
  induction h with
  | stopped | skipPrecompile | verifierSkip => exact good.1
  | halt | failedResume | verifierHalt =>
    exact good.1.of_keepsAt (keepsAt_staticStep (staticStep_exceptionalHalt _ _))
  | precompile _ _ _ hrun =>
    exact good.1.of_keepsAt (keepsAt_staticStep (staticStep_runPrecompile hrun))
  | @next evm after ended rest running hstep _ ih =>
    have kept := StepRules.step_keepsMessageCode hstep
    refine ih (fun r hr => fair r (.next running hstep hr)) ?_
    by_cases at_ : evm.message.currentTarget = address
    · obtain ⟨hc, spot⟩ := good.2 at_
      obtain ⟨s, read, here⟩ := spot running
      obtain ⟨never, range⟩ := (fair _ (.here _)).2 at_
      rcases step_shape hstep with ⟨inside, op, decoded, shape⟩ | ⟨-, hr⟩
      · obtain ⟨within_, reads, data⟩ := opcode_at code hc here.pc inside decoded
        obtain ⟨fits, l, known⟩ := read_known read within_ reads
        rcases shape with ⟨run, last, hrun, hr, same⟩ | ⟨run, hrun, hr⟩
        · cases same
          obtain ⟨done, spots⟩ := next_right few known here never at_ range good.1 (fun k e => by
            subst e
            exact data k (fits k rfl)) hrun hr kept.1
          refine ⟨done, fun _ => ⟨kept.2.trans hc, fun on => ?_⟩⟩
          obtain ⟨t, mem, there⟩ := spots on
          exact read_next all read within_ reads known mem there
        · exact (no_message known hrun).elim
      · cases hr
        exact ⟨good.1, fun _ => ⟨hc, fun no => by cases no⟩⟩
    · refine ⟨good.1.of_keepsAt (keeps_elsewhere hyp before hstep at_), fun back => ?_⟩
      rw [kept.1] at back
      exact absurd back at_
  | @child evm caller child after ended message resume middle rest running hstep run' resumed _
      ihRun ihTail =>
    have kept := StepRules.step_keepsMessageCode hstep
    have same := sameContext_of_step_eq_child hstep resumed
    have hstate : after.state = child.state := by rw [same.state, state_incorporateChild]
    have hmessage : after.message = evm.message := by
      rw [same.message, message_incorporateChild, kept.1.1]
    by_cases at_ : evm.message.currentTarget = address
    · obtain ⟨hc, spot⟩ := good.2 at_
      obtain ⟨s, read, here⟩ := spot running
      rcases step_shape hstep with ⟨inside, op, decoded, shape⟩ | ⟨-, hr⟩
      · obtain ⟨within_, reads, -⟩ := opcode_at code hc here.pc inside decoded
        obtain ⟨-, l, known⟩ := read_known read within_ reads
        rcases shape with ⟨run, last, hrun, hr, same⟩ | ⟨run, hrun, hr⟩
        · cases same
        · exact (no_message known hrun).elim
      · cases hr
    · have inside := ihRun (fun r hr => fair r (.childRun running hstep hr))
        (start_child (good.1.of_keepsAt (keeps_caller hyp before hstep at_))
          (fun call to_ => code_of_calls hyp good.1.1
            (step_eq_child_callsCode hstep call (by rw [to_]; exact Ne.symm at_)) to_)
          fun create => ⟨fun to_ => by
            have open_ := step_eq_child_deployable hstep create
            rw [to_, good.1.1.not_deployable hyp] at open_
            exact absurd open_ Bool.false_ne_true, step_eq_child_codeAddress hstep create⟩)
      refine ihTail (fun r hr => fair r (.childTail running hstep run' resumed hr))
        ⟨by rw [hstate]; exact inside, fun back => ?_⟩
      rw [hmessage] at back
      exact absurd back at_
  | bodyFrame selected _ _ ih => exact ih (fun r hr => fair r (.body selected hr)) good
  | @call message state entry substate entrySubstate meter ended burns entered run parent ih =>
    have inside := ih (fun r hr => fair r (.call entered hr))
      ⟨good.1.of_keepsAt (keepsAt_entered hyp entered),
        fun at_ => ⟨good.2 at_, fun _ => ⟨_, first, rfl, trivial⟩⟩⟩
    rcases rollbackOnError_cases state ended with ⟨-, hs⟩ | ⟨-, hs⟩ <;> rw [hs]
    · exact good.1.of_keepsAt (keepsAt_restoreTxState parent)
    · exact inside
  | createRollback _ _ _ rolled parent _ =>
    rw [rolled]
    exact good.1.of_keepsAt (keepsAt_restoreTxState parent)
  | @createKeep message state prepared substate meter evm after burns preparation run deposit kept
    ih =>
    obtain ⟨so, away, plain⟩ := good
    have inside := ih (fun r hr => fair r (.create preparation hr))
      ⟨so.of_keepsAt (keepsAt_prepareCreation hyp preparation (Ne.symm away)),
        fun to_ => absurd to_ away⟩
    have ne : evm.message.currentTarget ≠ address := by rw [run.message_eq]; exact away
    by_cases failed : evm.error.isSome = true
    · unfold depositCode at deposit
      rw [ite_eq_left failed] at deposit
      cases deposit
      refine so.of_keepsAt (keepsAt_restoreTxState ?_)
      rw [← blockState_prepareCreation preparation]
      cases run with
      | @call _ _ _ _ _ _ last _ _ _ parent =>
        rcases rollbackOnError_cases prepared last with ⟨-, hs⟩ | ⟨-, hs⟩ <;> rw [hs]
        · exact parent
        · exact parent
    have ok : evm.error = none := by simpa using failed
    obtain ⟨last, reach, output⟩ := output_reached run rfl plain ok
    have apart : ¬Collides C evm.output := by
      rw [← output]
      exact (fair _ (.create preparation reach)).1
    rcases kept with hk | hk | ⟨codeHash, hk⟩
    · rw [hk]
      exact inside
    · exact inside.of_keepsAt (keepsAt_setCode hyp hk (Ne.symm ne) apart)
    · rw [hk]
      exact inside.of_keepsAt (keepsAt_adoptCode (Ne.symm ne))

end

section

variable {fork : Fork} {Meter : Type} [GasMeter Meter]

variable {address : Address} {D : Nat} {old : Old} {C : ByteArray}

open EthLib.Execution.State.TransactionState

/-! ## One message, one transaction -/

variable [LawfulGasMeter Meter]

/-- What the walk over the code needs. -/
private structure Walked (D : Nat) (C : ByteArray) (n size : Nat) (marks : Marks) : Prop where
  few : D ≤ 4
  hyp : CodeHyp C
  alone : ∀ auth, ¬Collides C (delegationCode auth)
  code : C = NatCode.ofNat n size
  all : ∀ m ∈ marks.toList, Read D n size marks m
  first : Read D n size marks ⟨0, []⟩

variable {n size : Nat} {marks : Marks}

private theorem messageCall_good (known : Walked D C n size marks) (cancun : .dencun ≤ fork)
    -- The hypothesis holds.
    (before : fork < .hegota) {chainId : Nat} {message : Message fork}
    {state : TransactionState} {substate : Substate} {auths : List Authorization}
    {paid : Std.ExtTreeSet Address} {output : CallOutput}
    -- The hypothesis holds.
    (h : processMessageCall (Meter := Meter) chainId message state substate auths paid =
      .ok output)
    -- The hypothesis holds.
    (fresh : address ∉ state.createdAccounts)
    -- The hypothesis holds.
    (unmarked : ∀ marked, marked ∉ substate.accountsToDelete)
    -- The hypothesis holds.
    (target : ∀ t, message.target = some t → t = message.currentTarget)
    -- The hypothesis holds.
    (plain : message.target = none → message.codeAddress = none)
    -- The hypothesis holds.
    (fair : CallAll (Meter := Meter) (Fair address C) chainId message state substate auths paid)
    -- The hypothesis holds.
    (so : GoodAt address C (Queue D old) state) :
    -- The conclusion holds.
    GoodAt address C (Queue D old) output.state ∧ address ∉ output.accountsToDelete := by
  have hyp := known.hyp
  have marksOut := accountsToDelete_processMessageCall cancun h unmarked
  rw [processMessageCall_unfold] at h
  rcases hfirst : prepareFirstFrame (Meter := Meter) chainId message state substate auths paid with
    ⟨e, read⟩ | first
  · rw [hfirst] at h
    dsimp only at h
    split at h
    · cases h
    · cases h
      exact ⟨so.of_keepsAt (.of_eq rfl (fun _ => rfl) rfl), by simp [CallOutput.ofHalt]⟩
  rw [hfirst] at h
  dsimp only at h
  obtain ⟨-, -, htarget, hcur⟩ := substate_prepareFirstFrame hfirst
  obtain ⟨keeps, runs, place⟩ := prepareFirstFrame_keepsAt hyp target
    (fun _ _ => known.alone _) hfirst
  have so1 : GoodAt address C (Queue D old) first.state := so.of_keepsAt keeps
  have runs1 := runs so.1
  have fair1 := fair first hfirst
  unfold FirstFrame.start at fair1
  rw [htarget] at fair1
  have coded1 : (first.state.getAccount address).codeHash ≠ EMPTY_CODE_HASH := by
    rw [so1.1.1]
    exact hyp.hash_ne
  have fresh1 : address ∉ first.state.createdAccounts := by
    rw [createdAccounts_prepareFirstFrame hfirst]
    exact fresh
  rcases hsome : message.target with _ | t
  · rw [hsome] at h fair1
    dsimp only at h
    obtain ⟨⟨evm, used⟩, hrun, h⟩ := bind_ok_iff.mp h
    cases h
    have ne : first.message.currentTarget ≠ address := fun at_ =>
      (runs1 at_).2 (htarget.trans hsome)
    obtain ⟨log, burns⟩ := (processMessage_runBurns first.message.gas).2 _ _ _ _ _ rfl _ hrun
    refine ⟨?_, fun mem => ?_⟩
    · rw [state_ofFrame_of_lt before]
      exact run_good hyp known.few before known.code known.all known.first burns fair1
        ⟨so1, ne, (place hsome).trans (plain hsome)⟩
    · have created := marksOut address mem
      rw [createdAccounts_ofFrame] at created
      have guard : (first.state.getAccount first.message.currentTarget).nonce ≠
          EthLib.Execution.State.MAX_NONCE := by
        rw [prepareFirstFrame_create_nonce hsome hfirst]
        decide
      rcases (createsFresh_processCreateMessage guard hrun).fresh address created fresh1 with
        h0 | h0
      · exact coded1 h0.2
      · exact ne h0.symm
  · rw [hsome] at h fair1
    dsimp only at h
    obtain ⟨⟨evm, used⟩, hrun, h⟩ := bind_ok_iff.mp h
    cases h
    have there : first.message.code.size ≠ 0 →
        CodeOrCreated first.state first.message.currentTarget := fun hs =>
      .inl (codeHash_prepareFirstFrame (by rw [hsome, target t hsome]) hfirst hs)
    obtain ⟨log, burns⟩ := (processMessage_runBurns first.message.gas).1 _ _ _ _ _ rfl _ hrun
    refine ⟨?_, fun mem => ?_⟩
    · rw [state_ofFrame_of_lt before]
      exact run_good hyp known.few before known.code known.all known.first burns fair1
        ⟨so1, fun at_ => (runs1 at_).1⟩
    · have created := marksOut address mem
      rw [createdAccounts_ofFrame] at created
      rcases (createsFresh_processMessage hrun there).fresh address created fresh1 with h0 | h0
      · exact coded1 h0.2
      · exact h0

/-- The removal of the empty touched accounts leaves an account with code as it is. -/
private theorem same_destroyTouched (tx : TransactionState) (touched : List Address)
    (coded : (tx.getAccount address).codeHash ≠ EMPTY_CODE_HASH) :
    (tx.destroyTouchedEmptyAccounts fork touched).getAccount address = tx.getAccount address := by
  unfold TransactionState.destroyTouchedEmptyAccounts
  split
  · rfl
  · induction touched generalizing tx with
    | nil => rfl
    | cons other rest ih =>
      rw [List.foldl_cons]
      by_cases hempty : tx.accountExistsAndIsEmpty other = true
      · have ne : address ≠ other := fun same => by
          subst same
          refine absurd ?_ coded
          unfold TransactionState.getAccount
          rw [(accountExistsAndIsEmpty_iff_eq_some tx address).mp hempty]
          rfl
        have kept : (tx.destroyAccount other).getAccount address = tx.getAccount address := by
          simp [TransactionState.getAccount_destroyAccount, ne]
        simp only [hempty, ↓reduceIte]
        rw [ih _ (by rw [kept]; exact coded), kept]
      · simp only [hempty, Bool.false_eq_true, ↓reduceIte]
        exact ih _ coded

private theorem codeAddress_transactionMessage {env : BlockEnvironment fork}
    {txEnv : TransactionEnvironment fork} {sender target : Address} {gas : Nat}
    {tx : Transaction} {message : Message fork}
    (h : transactionMessage env txEnv sender target gas tx = .ok message)
    (create : message.target = none) : message.codeAddress = none := by
  unfold transactionMessage at h
  dsimp only at h
  cases to_ : tx.to <;> rw [to_] at h <;> cases h
  · rfl
  · cases create

private theorem run_good_transaction (known : Walked D C n size marks) (cancun : .dencun ≤ fork)
    (before : fork < .hegota) {env : BlockEnvironment fork} {block : BlockState}
    {included : Included} {tx : Transaction} {out : TransactionOutput}
    (h : runTransaction Meter env block included tx = .ok out)
    (fair : TransactionAll Meter (Fair address C) env block included tx out)
    (so : GoodAt address C (Queue D old) (.ofBlock block)) : GoodAt address C (Queue D old)
      out.state := by
  obtain ⟨target, bought, message, output, settled, run⟩ := runTransaction_eq_ok h
  have fair1 := fair run
  obtain ⟨htarget, hbought, hmessage, houtput, -, hsettle, hdelete⟩ := run
  have created : bought.createdAccounts = ∅ := by
    obtain ⟨mid, hmid, hfee⟩ := bind_ok_iff.mp hbought
    rw [createdAccounts_modifyState hfee, createdAccounts_modifyState hmid]
    rfl
  have so1 := so.of_keepsAt (keepsAt_buyGas known.hyp hbought)
  obtain ⟨so2, unmarked⟩ := messageCall_good known cancun before houtput
    (by simp [created]) (by simp)
    (fun t ht => recipient_of_transactionMessage htarget hmessage t ht)
    (by have plain := codeAddress_transactionMessage hmessage; exact plain) fair1 so1
  have so3 := so2.of_keepsAt (keepsAt_settleGas known.hyp hsettle)
  obtain ⟨deleted, same, final⟩ := deleteAccounts_eq_ok hdelete
  have last : out.state.getAccount address = settled.getAccount address := by
    have first := same.getAccount_eq (address := address) (by simpa using unmarked)
    rw [final, same_destroyTouched deleted _ (by
      rw [first, so3.1.1]; exact known.hyp.hash_ne), first]
  refine so3.of_keepsAt (.of_eq last (fun c => getCode_deleteAccounts hdelete (codeHash := c))
    (funext fun key => ?_))
  rw [getStorage_deleteAccounts hdelete, ite_eq_right]
  rintro (marked | ⟨-, -, empty⟩)
  · exact unmarked marked
  · rw [so3.1.not_empty known.hyp] at empty
    cases empty

/-- Each frame of the run of the transaction, with the meter of the fork, is fair. -/
private def TxFair (address : Address) (C : ByteArray)
    (env : BlockEnvironment fork) (block : BlockState)
    (included : Included) (tx : Transaction) (out : TransactionOutput) : Prop :=
  (fork < .glamsterdam → TransactionAll Nat (Fair address C) env block included tx out) ∧
  (.glamsterdam ≤ fork →
    TransactionAll StateGasMeter (Fair address C) env block included tx out)

omit [GasMeter Meter] [LawfulGasMeter Meter] in
private theorem transaction_good (known : Walked D C n size marks) (cancun : .dencun ≤ fork)
    (before : fork < .hegota) {env : BlockEnvironment fork} {block : BlockState}
    {included : Included} {tx : Transaction} {out : TransactionOutput}
    (h : processTransaction env block included tx = .ok out)
    (fair : TxFair address C env block included tx out)
    (so : GoodAt address C (Queue D old) (.ofBlock block)) : GoodAt address C (Queue D old)
      out.state := by
  by_cases late : .glamsterdam ≤ fork
  · rw [processTransaction_of_glamsterdam late] at h
    exact run_good_transaction known cancun before h (fair.2 late) so
  · rw [processTransaction_of_lt_glamsterdam (Nat.lt_of_not_le late)] at h
    exact run_good_transaction known cancun before h (fair.1 (Nat.lt_of_not_le late)) so

open EthLib.Execution.Blocks

/-- Each frame of the system call, with the meter of the fork, is fair. -/
private def SysFair (address : Address) (C : ByteArray)
    (env : BlockEnvironment fork) (block : BlockState)
    (target : Address) (data : ByteArray) : Prop :=
  (fork < .glamsterdam → CallAll (Meter := Nat) (Fair address C)
    env.chainId.toNat (systemMessage env target data) (.ofBlock block)
    (systemSubstate env target) [] ∅) ∧
  (.glamsterdam ≤ fork → CallAll (Meter := StateGasMeter) (Fair address C)
    env.chainId.toNat (systemMessage env target data) (.ofBlock block)
    (systemSubstate env target) [] ∅)

omit [GasMeter Meter] [LawfulGasMeter Meter] in
private theorem systemCall_good (known : Walked D C n size marks) (cancun : .dencun ≤ fork)
    (before : fork < .hegota) {env : BlockEnvironment fork}
    {block : BlockState} {target : Address} {data : ByteArray} {out : SystemCallOutput}
    (h : systemCall env block target data = .ok out) (fair : SysFair address C env block target
      data)
    (so : GoodAt address C (Queue D old) (.ofBlock block)) : GoodAt address C (Queue D old)
      out.postState := by
  rw [systemCall_unfold] at h
  dsimp only at h
  split at h
  · rename_i late
    obtain ⟨call, hcall, h⟩ := bind_ok_iff.mp h
    cases h
    exact (messageCall_good known cancun before hcall (by simp [TransactionState.ofBlock])
        (by simp [systemSubstate, Substate.empty]) (fun t ht => (Option.some.inj ht).symm)
        (fun no => absurd no (by simp [systemMessage])) (fair.2 late) so).1
  · rename_i late
    obtain ⟨call, hcall, h⟩ := bind_ok_iff.mp h
    cases h
    exact (messageCall_good known cancun before hcall (by simp [TransactionState.ofBlock])
        (by simp [systemSubstate, Substate.empty]) (fun t ht => (Option.some.inj ht).symm)
        (fun no => absurd no (by simp [systemMessage])) (fair.1 (Nat.lt_of_not_le late)) so).1

/-- Each frame of the body is fair, where the body runs it. -/
private structure BodyFair (address : Address) (C : ByteArray) (env : BlockEnvironment fork)
    (block : Block fork Transaction) (start : BlockState) : Prop where
  roots : ∀ hDencun : .dencun ≤ fork, SysFair address C env start BEACON_ROOTS_ADDRESS
    ⟨(env.parentBeaconBlockRoot hDencun).toArray⟩
  history : ∀ (hDencun : .dencun ≤ fork) out mid,
    systemCall env start BEACON_ROOTS_ADDRESS
      ⟨(env.parentBeaconBlockRoot hDencun).toArray⟩ = .ok out →
    (BodyState.init start).joinCall out.postState = .ok mid → .pectra ≤ fork →
    SysFair address C env mid.blockState HISTORY_STORAGE_ADDRESS ⟨block.header.parentHash.toArray⟩
  transactions : ∀ body before tx index included out,
    startSystemCalls env block.header.parentHash (.init start) = .ok body →
    FoldVisits (fun before item => applyBodyTransaction env item.2 before item.1)
      ⟨body, .zero, 0, [], [], []⟩ block.transactions.zipIdx before (tx, index) →
    checkInclusion env.chainId env before.gas (.ofBlock before.block) tx = .ok included →
    processTransaction env before.block included tx = .ok out →
    TxFair address C env before.block included tx out
  requests : ∀ body txs state withdrawn before contract,
    startSystemCalls env block.header.parentHash (.init start) = .ok body →
    applyTransactions env body block.transactions = .ok txs →
    (∀ hShapella : .shapella ≤ fork,
      withdrawalState fork txs.body.blockState (block.withdrawals hShapella) = .ok state) →
    (txs.body.beginBlockAccessIndex
      (UInt32.ofNat (block.transactions.length + 1))).joinCall state = .ok withdrawn →
    .pectra ≤ fork →
    FoldVisits (readRequest env) { body := withdrawn, requestLists := [] }
      (requestContracts fork) before contract →
    SysFair address C env before.body.blockState contract.address .empty


end

/-! ## A record waits in the queue, and its turn comes -/

section

open EthLib.Execution.Blocks EthLib.Execution.Blocks.SystemContract
  EthLib.Execution.Blocks.RequestQueue

/-- The storage, by words. -/
private def words (S : Bytes32 → U256) : U256 → U256 := fun slot => S (U256.toBeBytes slot)

/-- The record waits at a position from the head. -/
private structure Waits (c : QueueContract) (S : Bytes32 → U256) (p : Nat)
    (R : ByteArray) : Prop where
  room : (words S 2).toNat + p < (words S 3).toNat
  same : c.record (words S) (words S 2 + BitVec.ofNat 256 p) = R

/-- Request contract metadata: record width in words and bytes, plus EIP-7002 and EIP-7251 rules. -/
private structure Known (c : QueueContract) (D size : Nat) : Prop where
  depends : ∀ (S T : Bytes32 → U256) (index : U256),
    (∀ k, k < D → S (cell D index.toNat k) = T (cell D index.toNat k)) →
      c.record (words S) index = c.record (words T) index
  long : ∀ read index, (c.record read index).size = size
  rule : ∀ data, c.after data = afterDequeue c.maxPerBlock c.targetPerBlock
  some_ : 0 < c.maxPerBlock

variable {c : QueueContract} {D size : Nat}

private theorem Waits.of_queue (known : Known c D size) {S T : Bytes32 → U256}
    {p : Nat} {R : ByteArray}
    (w : Waits c S p R) (q : Queue D (S, (words S 2).toNat + p + 1) T) : Waits c T p R := by
  obtain ⟨head, long, cells⟩ := q
  have head : words T 2 = words S 2 := head
  have long : (words S 2).toNat + p + 1 ≤ (words T 3).toNat := long
  refine ⟨by rw [head]; omega, ?_⟩
  rw [head, ← w.same]
  have small := (words T 3).isLt
  have at_ : (words S 2 + BitVec.ofNat 256 p).toNat = (words S 2).toNat + p := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  refine known.depends _ _ _ fun k hk => cells _ ?_ k hk
  rw [at_]
  exact Nat.lt_succ_self _

/-- The queue holds against itself. -/
private theorem queue_self {S : Bytes32 → U256} {p : Nat} (room : (words S 2).toNat + p < (words S
    3).toNat) :
    Queue D (S, (words S 2).toNat + p + 1) S := ⟨rfl, room, fun _ _ _ _ => rfl⟩

/-- A longer walk of records keeps the shorter one in front. -/
private theorem taken_split (long : ∀ read index, (c.record read index).size = size)
    (read : U256 → U256)
    (p : Nat) : ∀ n, p < n → ∃ front back, taken c.record read n =
      front ++ c.record read (read 2 + BitVec.ofNat 256 p) ++ back ∧ front.size = size * p
  | 0, h => absurd h (Nat.not_lt_zero _)
  | n + 1, h => by
    rw [taken_succ]
    by_cases e : p = n
    · subst e
      exact ⟨_, .empty, by rw [ByteArray.append_empty], size_taken long read p⟩
    · obtain ⟨front, back, is_, at_⟩ := taken_split long read p n (by omega)
      exact ⟨front, back ++ c.record read (read 2 + BitVec.ofNat 256 n), by
        rw [is_]
        simp only [ByteArray.append_assoc], at_⟩

/-- What the block returns has the record at its place, when its turn is in this block. -/
private theorem dequeued_split (known : Known c D size) {S : Bytes32 → U256}
    {p : Nat} {R : ByteArray}
    (w : Waits c S p R) (turn : p < c.maxPerBlock) :
    ∃ front back, dequeued c.maxPerBlock c.record (words S) = front ++ R ++ back ∧
      front.size = size * p := by
  have := w.room
  obtain ⟨front, back, is_, at_⟩ := taken_split known.long (words S) p
    (numDequeued c.maxPerBlock (words S)) (Nat.lt_min.mpr ⟨by omega, turn⟩)
  exact ⟨front, back, by rw [← w.same]; exact is_, at_⟩

/-- When its turn is later, the record moves up by the number of records that a block takes. -/
private theorem Waits.after_block (known : Known c D size) {S T : Bytes32 → U256}
    {p : Nat} {R : ByteArray}
    (few : D ≤ 4) (range : (words S 3).toNat < 2 ^ 250)
    (w : Waits c S p R) (later : c.maxPerBlock ≤ p)
    (set : ∀ slot, words T slot = afterDequeue c.maxPerBlock c.targetPerBlock (words S) slot) :
    Waits c T (p - c.maxPerBlock) R := by
  obtain ⟨room, same⟩ := w
  have num : numDequeued c.maxPerBlock (words S) = c.maxPerBlock :=
    Nat.min_eq_right (by omega)
  have more : (words S 2).toNat + c.maxPerBlock ≠ (words S 3).toNat := by omega
  have head : words T 2 = BitVec.ofNat 256 ((words S 2).toNat + c.maxPerBlock) := by
    rw [set]
    unfold afterDequeue
    dsimp only
    rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl, num,
      ite_eq_right more]
  have tail : words T 3 = words S 3 := by
    rw [set]
    unfold afterDequeue
    dsimp only
    rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
      ite_eq_left rfl, num, ite_eq_right more]
  have at_ : (words T 2).toNat = (words S 2).toNat + c.maxPerBlock := by
    rw [head, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  have place : words T 2 + BitVec.ofNat 256 (p - c.maxPerBlock) =
      words S 2 + BitVec.ofNat 256 p := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_add, at_, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  refine ⟨by rw [at_, tail]; omega, ?_⟩
  rw [place, ← same]
  have spot : (words S 2 + BitVec.ofNat 256 p).toNat = (words S 2).toNat + p := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  refine known.depends _ _ _ fun k hk => ?_
  rw [spot]
  have le := Nat.mul_le_mul_right ((words S 2).toNat + p) few
  have value : (BitVec.ofNat 256 (4 + D * ((words S 2).toNat + p) + k)).toNat =
      4 + D * ((words S 2).toNat + p) + k := by
    rw [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  have off : ∀ n : U256, n.toNat < 4 →
      BitVec.ofNat 256 (4 + D * ((words S 2).toNat + p) + k) ≠ n := fun n hn e => by
    rw [e] at value
    omega
  show words T _ = words S _
  rw [set]
  unfold afterDequeue
  rw [ite_eq_right (off 0 (by decide)), ite_eq_right (off 1 (by decide)), ite_eq_right (off 2 (by
    decide)),
    ite_eq_right (off 3 (by decide))]

private theorem known_withdrawal : Known WithdrawalRequests.WITHDRAWAL_REQUEST 3 76 where
  depends S T index h := by
    have at_ : ∀ k, k < 3 → S (U256.toBeBytes (BitVec.ofNat 256 (4 + 3 * index.toNat + k))) =
      T (U256.toBeBytes (BitVec.ofNat 256 (4 + 3 * index.toNat + k))) := h
    have e : ∀ k, k < 3 → BitVec.ofNat 256 (4 + 3 * index.toNat + k) =
        4 + 3 * index + BitVec.ofNat 256 k := fun k _ => by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat,
        BitVec.toNat_ofNat, show (3 : U256).toNat = 3 from by decide,
        show (4 : U256).toNat = 4 from by decide]
      omega
    have a := at_ 0 (by decide)
    have b := at_ 1 (by decide)
    have d := at_ 2 (by decide)
    rw [e 0 (by decide), show (4 + 3 * index + BitVec.ofNat 256 0 : U256) = 4 + 3 * index from
      BitVec.add_zero _] at a
    rw [e 1 (by decide)] at b
    rw [e 2 (by decide)] at d
    show WithdrawalRequests.record _ _ = WithdrawalRequests.record _ _
    unfold WithdrawalRequests.record words
    dsimp only
    rw [a, show (4 + 3 * index + 1 : U256) = 4 + 3 * index + BitVec.ofNat 256 1 from rfl, b,
      show (4 + 3 * index + 2 : U256) = 4 + 3 * index + BitVec.ofNat 256 2 from rfl, d]
  long read index := by
    have hr : ∀ a : ByteArray, (⟨a.data.reverse⟩ : ByteArray).size = a.size := fun a => by
      simp [← ByteArray.size_data]
    show (WithdrawalRequests.record _ _).size = _
    simp only [WithdrawalRequests.record, ByteArray.size_append, ByteArray.size_extract,
      size_wordBytes, hr]
    decide
  rule _ := rfl
  some_ := by decide

private theorem known_consolidation : Known ConsolidationRequests.CONSOLIDATION_REQUEST 4 116 where
  depends S T index h := by
    have at_ : ∀ k, k < 4 → S (U256.toBeBytes (BitVec.ofNat 256 (4 + 4 * index.toNat + k))) =
      T (U256.toBeBytes (BitVec.ofNat 256 (4 + 4 * index.toNat + k))) := h
    have e : ∀ k, k < 4 → BitVec.ofNat 256 (4 + 4 * index.toNat + k) =
        4 + 4 * index + BitVec.ofNat 256 k := fun k _ => by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat,
        BitVec.toNat_ofNat, show (4 : U256).toNat = 4 from by decide]
      omega
    have a := at_ 0 (by decide)
    have b := at_ 1 (by decide)
    have d := at_ 2 (by decide)
    have f := at_ 3 (by decide)
    rw [e 0 (by decide), show (4 + 4 * index + BitVec.ofNat 256 0 : U256) = 4 + 4 * index from
      BitVec.add_zero _] at a
    rw [e 1 (by decide)] at b
    rw [e 2 (by decide)] at d
    rw [e 3 (by decide)] at f
    show ConsolidationRequests.record _ _ = ConsolidationRequests.record _ _
    unfold ConsolidationRequests.record words
    dsimp only
    rw [a, show (4 + 4 * index + 1 : U256) = 4 + 4 * index + BitVec.ofNat 256 1 from rfl, b,
      show (4 + 4 * index + 2 : U256) = 4 + 4 * index + BitVec.ofNat 256 2 from rfl, d,
      show (4 + 4 * index + 3 : U256) = 4 + 4 * index + BitVec.ofNat 256 3 from rfl, f]
  long read index := by
    show (ConsolidationRequests.record _ _).size = _
    simp only [ConsolidationRequests.record, ByteArray.size_append, ByteArray.size_extract,
      size_wordBytes]
    decide
  rule _ := rfl
  some_ := by decide

end

/-! ## A block takes the record, or moves it up -/

section

open EthLib.Execution.Blocks EthLib.Execution.Blocks.SystemContract
  EthLib.Execution.Blocks.RequestQueue

variable {c : QueueContract} {D size n long budget : Nat} {marks : Marks}

/-- What is asked of the frames of a block, and of the counters when it calls the contract. -/
private structure Calm (address : Address) (C : ByteArray) {fork : Fork}
    (env : BlockEnvironment fork)
    (block : Block fork Transaction) (start : BlockState) : Prop where
  roots : ∀ hDencun : .dencun ≤ fork, SysFair address C env start BEACON_ROOTS_ADDRESS
    ⟨(env.parentBeaconBlockRoot hDencun).toArray⟩
  history : ∀ (hDencun : .dencun ≤ fork) out mid,
    systemCall env start BEACON_ROOTS_ADDRESS
      ⟨(env.parentBeaconBlockRoot hDencun).toArray⟩ = .ok out →
    (BodyState.init start).joinCall out.postState = .ok mid →
    SysFair address C env mid.blockState HISTORY_STORAGE_ADDRESS ⟨block.header.parentHash.toArray⟩
  transactions : ∀ body before tx index included out,
    startSystemCalls env block.header.parentHash (.init start) = .ok body →
    FoldVisits (fun before item => applyBodyTransaction env item.2 before item.1)
      ⟨body, .zero, 0, [], [], []⟩ block.transactions.zipIdx before (tx, index) →
    checkInclusion env.chainId env before.gas (.ofBlock before.block) tx = .ok included →
    processTransaction env before.block included tx = .ok out →
    TxFair address C env before.block included tx out
  requests : ∀ body txs state withdrawn before contract,
    startSystemCalls env block.header.parentHash (.init start) = .ok body →
    applyTransactions env body block.transactions = .ok txs →
    (∀ hShapella : .shapella ≤ fork,
      withdrawalState fork txs.body.blockState (block.withdrawals hShapella) = .ok state) →
    (txs.body.beginBlockAccessIndex
      (UInt32.ofNat (block.transactions.length + 1))).joinCall state = .ok withdrawn →
    FoldVisits (readRequest env) { body := withdrawn, requestLists := [] }
      (requestContracts fork) before contract →
    (contract.address ≠ address →
      SysFair address C env before.body.blockState contract.address .empty) ∧
    (contract.address = address →
      previousExcess (storageOf (.ofBlock before.body.blockState) address 0) +
        (storageOf (.ofBlock before.body.blockState) address 1).toNat < 2 ^ 256 ∧
      (storageOf (.ofBlock before.body.blockState) address 3).toNat < 2 ^ 250)

private theorem of_writes {store : U256 → U256} {C : ByteArray} {address : Address}
    {S post : TransactionState} (w : WritesStorage address store S post)
    (holds : HoldsCode address C S) : HoldsCode address C post := by
  have account : post.getAccount address = S.getAccount address := by
    simp only [TransactionState.getAccount, w.2.2.1]
  exact ⟨by rw [account]; exact holds.1, (w.2.2.2 _).trans holds.2⟩

/-- The list of requests of the block has the record at its place. -/
private def Served (c : QueueContract) (size p : Nat) (R : ByteArray)
    (lists : List ByteArray) : Prop :=
  ∃ front back, ByteArray.mk #[c.type.toByte] ++ (front ++ R ++ back) ∈ lists ∧
    front.size = size * p

private theorem requests_serve {fork : Fork} (known : Walked D c.code n long marks)
    -- The hypothesis holds.
    (facts : Known c D size) (positive : 0 < size)
    -- The hypothesis holds.
    (cancun : .pectra ≤ fork) (before : fork < .hegota)
    -- The hypothesis holds.
    (deq : c.Dequeues fork budget)
    -- The hypothesis holds.
    (gas : budget * storageGasScale fork ≤ SYSTEM_TRANSACTION_GAS)
    {env : BlockEnvironment fork} {p : Nat} {R : ByteArray} :
    -- The conclusion holds.
    ∀ {contracts : List RequestContract} {start last : RequestsOutput},
      contracts.foldlM (readRequest env) start = .ok last →
      (contracts.filter fun r => r.address = c.entry.address) =
        [{ requestType := c.type, address := c.entry.address }] →
      (∀ before' contract, FoldVisits (readRequest env) start contracts before' contract →
        (contract.address ≠ c.entry.address →
          SysFair c.entry.address c.code env before'.body.blockState contract.address .empty) ∧
        (contract.address = c.entry.address →
          previousExcess (storageOf (.ofBlock before'.body.blockState) c.entry.address 0) +
            (storageOf (.ofBlock before'.body.blockState) c.entry.address 1).toNat < 2 ^ 256 ∧
          (storageOf (.ofBlock before'.body.blockState) c.entry.address 3).toNat < 2 ^ 250)) →
      HoldsCode c.entry.address c.code (.ofBlock start.body.blockState) →
      Waits c ((TransactionState.ofBlock start.body.blockState).getStorage c.entry.address) p R →
      HoldsCode c.entry.address c.code (.ofBlock last.body.blockState) ∧
        ((p < c.maxPerBlock ∧ Served c size p R last.requestLists) ∨
          (c.maxPerBlock ≤ p ∧ Waits c
            ((TransactionState.ofBlock last.body.blockState).getStorage c.entry.address)
              (p - c.maxPerBlock) R)) := by
  have dencun : Fork.dencun ≤ fork := Nat.le_trans (by decide) cancun
  -- Calls to other contracts keep what holds of the storage of this one.
  have others : ∀ {old : Old} {contracts : List RequestContract} {start last : RequestsOutput},
      contracts.foldlM (readRequest env) start = .ok last →
      (∀ r ∈ contracts, r.address ≠ c.entry.address) →
      (∀ before' contract, FoldVisits (readRequest env) start contracts before' contract →
        contract.address ≠ c.entry.address →
          SysFair c.entry.address c.code env before'.body.blockState contract.address .empty) →
      GoodAt c.entry.address c.code (Queue D old) (.ofBlock start.body.blockState) →
      GoodAt c.entry.address c.code (Queue D old) (.ofBlock last.body.blockState) ∧
        ∀ list ∈ start.requestLists, list ∈ last.requestLists := by
    intro old contracts start last h away fair so
    refine foldlM_ok_invariant_of_visits (fun s : RequestsOutput =>
      GoodAt c.entry.address c.code (Queue D old) (.ofBlock s.body.blockState) ∧
        ∀ list ∈ start.requestLists, list ∈ s.requestLists)
      (fun s contract s' visits hs hstep => ?_) ⟨so, fun _ h => h⟩ h
    obtain ⟨out, hOut, hJoin, lists⟩ := readRequest_eq_ok hstep
    have ne : contract.address ≠ c.entry.address := by
      obtain ⟨pre, post, split, -⟩ := visits
      exact away _ (by rw [split]; exact List.mem_append_right _ List.mem_cons_self)
    refine ⟨goodAt_joinCall (systemCall_good known dencun before (checkedSystemCall_ok hOut).2.1
      (fair s contract visits ne) hs.1) hJoin, fun list mem => ?_⟩
    rw [lists]
    exact List.mem_append_left _ (hs.2 list mem)
  intro contracts
  induction contracts with
  | nil => intro _ _ _ no; cases no
  | cons first rest ih =>
    intro start last h one fair holds waits
    rw [List.foldlM_cons, bind_ok_iff] at h
    obtain ⟨mid, hstep, h⟩ := h
    have later : ∀ before' contract, FoldVisits (readRequest env) mid rest before' contract →
        FoldVisits (readRequest env) start (first :: rest) before' contract := by
      rintro before' contract ⟨pre, post, split, reach⟩
      exact ⟨first :: pre, post, by rw [split]; rfl, by
        rw [List.foldlM_cons, hstep]; exact reach⟩
    have now := fair start first ⟨[], rest, rfl, rfl⟩
    have hstep' := hstep
    obtain ⟨out, hOut, hJoin, lists⟩ := readRequest_eq_ok hstep
    by_cases hit : first.address = c.entry.address
    · -- The block calls the contract.
      rw [List.filter_cons_of_pos (by simpa using hit)] at one
      obtain ⟨rfl, none_⟩ := List.cons.inj one
      have away : ∀ r ∈ rest, r.address ≠ c.entry.address := fun r mem e => by
        have : r ∈ rest.filter fun r => r.address = c.entry.address :=
          List.mem_filter.mpr ⟨mem, by simpa using e⟩
        rw [none_] at this
        cases this
      obtain ⟨excess, range⟩ := now.2 rfl
      have room := waits.room
      obtain ⟨out', same, -, data, writes⟩ := c.systemCall_dequeue (env := env) (data := .empty)
        (Nat.le_trans (by decide) cancun) deq gas (block := start.body.blockState)
        (by
          unfold TransactionState.getAccountCode
          rw [holds.1]
          exact holds.2)
        ⟨by show (words _ 2).toNat ≤ (words _ 3).toNat; omega, excess⟩
      have called := (checkedSystemCall_ok hOut).2.1
      rw [called] at same
      cases same
      have code := of_writes writes holds
      have set : ∀ slot, words (out.postState.getStorage c.entry.address) slot =
          afterDequeue c.maxPerBlock c.targetPerBlock
            (words ((TransactionState.ofBlock start.body.blockState).getStorage
              c.entry.address)) slot := fun slot => by
        have := writes.1 slot
        rw [facts.rule] at this
        exact this
      by_cases turn : p < c.maxPerBlock
      · have there : GoodAt c.entry.address c.code
            (Queue D (out.postState.getStorage c.entry.address, 0)) (.ofBlock mid.body.blockState)
              :=
          goodAt_joinCall (tx := out.postState)
            ⟨code, rfl, Nat.zero_le _, fun i no => absurd no (Nat.not_lt_zero i)⟩ hJoin
        obtain ⟨last_, keep⟩ := others h away
          (fun b r v ne => (fair b r (later b r v)).1 ne) there
        refine ⟨last_.1, .inl ⟨turn, ?_⟩⟩
        obtain ⟨front, back, is_, at_⟩ := dequeued_split facts waits turn
        refine ⟨front, back, keep _ ?_, at_⟩
        rw [lists]
        refine List.mem_append_right _ ?_
        have is_ : out.returnData = front ++ R ++ back := data.trans is_
        have some_ : out.returnData.size ≠ 0 := by
          rw [is_, ByteArray.size_append, ByteArray.size_append, ← waits.same, facts.long]
          omega
        have list : requestList c.type out.returnData =
            [ByteArray.mk #[c.type.toByte] ++ out.returnData] := ite_eq_right some_
        rw [list, is_]
        exact List.mem_singleton.mpr rfl
      · have turn := Nat.le_of_not_lt turn
        have next := waits.after_block facts known.few range turn set
        have there := goodAt_joinCall (tx := out.postState)
          (Inv := Queue D (out.postState.getStorage c.entry.address, _))
          ⟨code, queue_self next.room⟩ hJoin
        obtain ⟨last_, -⟩ := others h away
          (fun b r v ne => (fair b r (later b r v)).1 ne) there
        exact ⟨last_.1, .inr ⟨turn, next.of_queue facts last_.2⟩⟩
    · -- The block calls another contract first.
      rw [List.filter_cons_of_neg (by simpa using hit)] at one
      have there := goodAt_joinCall (systemCall_good known dencun before
        (checkedSystemCall_ok hOut).2.1 (now.1 hit) ⟨holds, queue_self waits.room⟩) hJoin
      exact ih h one (fun b r v => fair b r (later b r v)) there.1
        (waits.of_queue facts there.2)

private theorem body_serves {fork : Fork} (known : Walked D c.code n long marks)
    -- The hypothesis holds.
    (facts : Known c D size) (positive : 0 < size)
    -- The hypothesis holds.
    (cancun : .pectra ≤ fork) (before : fork < .hegota)
    -- The hypothesis holds.
    (deq : c.Dequeues fork budget)
    -- The hypothesis holds.
    (gas : budget * storageGasScale fork ≤ SYSTEM_TRANSACTION_GAS)
    -- The hypothesis holds.
    (one : (requestContracts fork).filter (fun r => r.address = c.entry.address) =
      [{ requestType := c.type, address := c.entry.address }])
    {config : ChainConfig} {env : BlockEnvironment fork} {block : Block fork Transaction}
    {start : BlockState} {output : BlockOutput fork} {p : Nat} {R : ByteArray}
    -- The hypothesis holds.
    (h : applyBody config env block start = .ok output)
    -- The hypothesis holds.
    (fair : Calm c.entry.address c.code env block start)
    -- The hypothesis holds.
    (holds : HoldsCode c.entry.address c.code (.ofBlock start))
    -- The hypothesis holds.
    (waits : Waits c ((TransactionState.ofBlock start).getStorage c.entry.address) p R) :
    -- The conclusion holds.
    HoldsCode c.entry.address c.code (.ofBlock output.block) ∧
      ((p < c.maxPerBlock ∧ Served c size p R output.requests) ∨
        (c.maxPerBlock ≤ p ∧ Waits c
          ((TransactionState.ofBlock output.block).getStorage c.entry.address)
            (p - c.maxPerBlock) R)) := by
  let old : Old := ((TransactionState.ofBlock start).getStorage c.entry.address,
    (words ((TransactionState.ofBlock start).getStorage c.entry.address) 2).toNat + p + 1)
  let P : BlockState → Prop := fun b => GoodAt c.entry.address c.code (Queue D old) (.ofBlock b)
  have dencun : Fork.dencun ≤ fork := Nat.le_trans (by decide) cancun
  have paris : Fork.paris ≤ fork := Nat.le_trans (by decide) cancun
  have hShapella : Fork.shapella ≤ fork := Nat.le_trans (by decide) cancun
  have join : ∀ {body body' : BodyState} {tx : TransactionState},
      GoodAt c.entry.address c.code (Queue D old) tx → body.joinCall tx = .ok body' →
        P body'.blockState := fun hs hj => goodAt_joinCall hs hj
  obtain ⟨state, body, txs, withdrawn, requested, hState, hBody, hTxs, hW, hNotW, hRequests,
    hRewards, hLast⟩ := applyBody_eq_ok h
  rw [daoTransfer_of_paris_le paris] at hState
  cases hState
  obtain ⟨mid, hFirst, hNoFirst, hSecond, hNoSecond⟩ := startSystemCalls_eq_ok hBody
  have h₀ : P start := ⟨holds, queue_self waits.room⟩
  have h₁ : P body.blockState := by
    obtain ⟨one, hOne, hJoinOne⟩ := hFirst dencun
    have hmid : P mid.blockState :=
      join (systemCall_good known dencun before hOne (fair.roots dencun) h₀) hJoinOne
    obtain ⟨out, hOut, hJoin⟩ := hSecond cancun
    exact join (systemCall_good known dencun before hOut
      (fair.history dencun one mid hOne hJoinOne) hmid) hJoin
  have h₂ : P txs.body.blockState := by
    have hTxs' := hTxs
    rw [applyTransactions_unfold] at hTxs'
    refine foldlM_ok_invariant_of_visits (fun b : BodyOutput fork => P b.body.blockState)
      (fun b item after visits hb hstep => ?_) h₁ hTxs'
    obtain ⟨tx, index⟩ := item
    rcases applyBodyTransaction_cases hstep with ⟨-, hstep⟩ | ⟨_, -, late, -⟩
    · obtain ⟨run, rfl⟩ := applyTransaction_steps hstep
      exact join (transaction_good known dencun before run.outOk
        (fair.transactions body b tx index _ _ hBody visits run.includedOk run.outOk) hb) run.bodyOk
    · exact absurd late (Nat.not_le_of_lt before)
  obtain ⟨tx, hTx, hJoin⟩ := hW hShapella
  have h₃ : P withdrawn.blockState :=
    join (foldlM_ok_invariant (GoodAt c.entry.address c.code (Queue D old))
      (fun _ _ _ hs step => hs.of_keepsAt (keepsAt_createEther known.hyp step))
      h₂ hTx) hJoin
  obtain ⟨-, hPectra⟩ := blockRequests_eq_ok hRequests
  obtain ⟨_, read, -, hRead, hResult⟩ := hPectra cancun
  obtain ⟨holds', rest⟩ := requests_serve known facts positive cancun before deq gas hRead one
    (fun b r v => fair.requests body txs tx withdrawn b r hBody hTxs (fun _ => hTx) hJoin v)
    h₃.1 (waits.of_queue facts h₃.2)
  have done : ∀ {old : Old}, GoodAt c.entry.address c.code (Queue D old)
      (.ofBlock read.body.blockState) → GoodAt c.entry.address c.code (Queue D old)
        (.ofBlock output.block) := by
    intro old so
    obtain ⟨last, htx, hblock⟩ := runAsTransaction_eq_ok hRewards
    rw [hblock]
    rw [payRewards_of_paris_le paris] at htx
    cases htx
    refine goodAt_incorporate ?_
    rw [(RequestsOutput.mk.inj hResult).1]
    exact so
  rcases rest with ⟨turn, front, back, mem, at_⟩ | ⟨later, waits'⟩
  · refine ⟨(done (old := ((TransactionState.ofBlock read.body.blockState).getStorage
      c.entry.address, 0)) ⟨holds', rfl, Nat.zero_le _,
      fun i no => absurd no (Nat.not_lt_zero i)⟩).1, .inl ⟨turn, front, back, ?_, at_⟩⟩
    rw [(RequestsOutput.mk.inj hResult).2]
    exact List.mem_append_right _ mem
  · have last := done ⟨holds', queue_self waits'.room⟩
    exact ⟨last.1, .inr ⟨later, waits'.of_queue facts last.2⟩⟩

end

/-! ## Over the blocks of a chain -/

section

open EthLib.Execution.Blocks EthLib.Execution.Blocks.SystemContract
  EthLib.Execution.Blocks.RequestQueue

variable {c : QueueContract} {D size n long budget : Nat} {marks : Marks}

private theorem getCode_start {s : State} {H : Hash32} (hH : H ≠ EMPTY_CODE_HASH) :
    (TransactionState.ofBlock ⟨s, ∅, ∅, ∅, ∅⟩).getCode H = s.getCode H := by
  simp only [TransactionState.getCode, TransactionState.ofBlock]
  split
  · rename_i empty
    exact absurd empty hH
  · rfl

private theorem storage_start (s : State) (address : Address) (key : Bytes32) :
    (TransactionState.ofBlock ⟨s, ∅, ∅, ∅, ∅⟩).getStorage address key =
      s.getStorage address key := by
  simp [TransactionState.getStorage, TransactionState.ofBlock, StorageMap.slot]

private theorem holds_applyChanges {C : ByteArray} {address : Address} (hyp : CodeHyp C)
    {block : BlockState} (so : HoldsCode address C (.ofBlock block)) :
    HoldsCode address C (.ofBlock ⟨block.applyChanges, ∅, ∅, ∅, ∅⟩) ∧
      (TransactionState.ofBlock ⟨block.applyChanges, ∅, ∅, ∅, ∅⟩).getStorage address =
        (TransactionState.ofBlock block).getStorage address := by
  have same := BlockState.getAccount_applyChanges block address
  refine ⟨⟨by rw [same]; exact so.1, ?_⟩, funext fun key => by
    rw [storage_start, BlockState.getStorage_applyChanges]⟩
  exact ((getCode_start hyp.hash_ne).trans (BlockState.getCode_applyChanges _ _)).trans so.2

private theorem chain_serves (known : Walked D c.code n long marks) (facts : Known c D size)
    -- The hypothesis holds.
    (positive : 0 < size)
    -- The hypothesis holds.
    (deq : ∀ {fork : Fork}, .pectra ≤ fork → c.Dequeues fork budget)
    -- The hypothesis holds.
    (gas : ∀ {fork : Fork}, budget * storageGasScale fork ≤ SYSTEM_TRANSACTION_GAS)
    -- The hypothesis holds.
    (one : ∀ {fork : Fork}, .pectra ≤ fork → fork < .hegota →
      (requestContracts fork).filter (fun r => r.address = c.entry.address) =
        [{ requestType := c.type, address := c.entry.address }])
    {R : ByteArray} {chain last : BlockChain}
    {blocks : List ((fork : Fork) × Block fork Transaction)}
    -- The hypothesis holds.
    (run : ChainRunTo chain blocks last)
    -- The hypothesis holds.
    (forks : ∀ entry ∈ blocks, .pectra ≤ entry.1 ∧ entry.1 < .hegota) : ∀ {p : Nat},
    HoldsCode c.entry.address c.code (.ofBlock ⟨chain.state, ∅, ∅, ∅, ∅⟩) →
    Waits c ((TransactionState.ofBlock ⟨chain.state, ∅, ∅, ∅, ∅⟩).getStorage c.entry.address) p R →
    p / c.maxPerBlock < blocks.length →
    ∃ earlier fork block later mid hashes,
      -- The run splits at the target or failing block.
      blocks = earlier ++ ⟨fork, block⟩ :: later ∧
      -- The earlier blocks reach `mid` with valid recent hashes.
      ChainRunTo chain earlier mid ∧ recentHashes mid.recent = .ok hashes ∧
      -- Either the block serves the record or an earlier block is not calm.
      ((earlier.length = p / c.maxPerBlock ∧ ∃ output,
        applyBody mid.config
          (blockEnvironment mid.config hashes block.header none mid.verifiers) block
          ⟨mid.state, ∅, ∅, ∅, ∅⟩ = .ok output ∧
        Served c size (p % c.maxPerBlock) R output.requests) ∨
      (earlier.length ≤ p / c.maxPerBlock ∧
        (∃ body, startSystemCalls
          (blockEnvironment mid.config hashes block.header none mid.verifiers)
          block.header.parentHash (.init ⟨mid.state, ∅, ∅, ∅, ∅⟩) = .ok body) ∧
        ¬Calm c.entry.address c.code
          (blockEnvironment mid.config hashes block.header none mid.verifiers)
          block ⟨mid.state, ∅, ∅, ∅, ∅⟩)) := by
  induction run with
  | nil => intro _ _ _ no; exact absurd no (Nat.not_lt_zero _)
  | @cons chain last fork block post rest checkSeal transition _ ih =>
    intro p holds waits room
    obtain ⟨pectra, before⟩ := forks _ List.mem_cons_self
    obtain ⟨-, -, hashes, output, _, there, hbody, -, -, rfl⟩ := stateTransition_eq_ok transition
    have some_ := facts.some_
    by_cases fair : Calm c.entry.address c.code
        (blockEnvironment chain.config hashes block.header none chain.verifiers) block
        ⟨chain.state, ∅, ∅, ∅, ∅⟩
    · obtain ⟨holds', turn⟩ := body_serves known facts positive pectra before (deq pectra) gas
        (one pectra before) hbody fair holds waits
      rcases turn with ⟨now, served⟩ | ⟨later, waits'⟩
      · refine ⟨[], fork, block, rest, chain, hashes, rfl, .nil _, there, .inl ⟨?_, output, hbody,
          ?_⟩⟩
        · exact (Nat.div_eq_of_lt now).symm
        · rw [Nat.mod_eq_of_lt now]
          exact served
      · obtain ⟨holds', same⟩ := holds_applyChanges known.hyp holds'
        have less : p / c.maxPerBlock = (p - c.maxPerBlock) / c.maxPerBlock + 1 :=
          Nat.div_eq_sub_div some_ later
        have mod_ : p % c.maxPerBlock = (p - c.maxPerBlock) % c.maxPerBlock :=
          Nat.mod_eq_sub_mod later
        have room' : p / c.maxPerBlock < rest.length + 1 := room
        have waits'' : Waits c ((TransactionState.ofBlock
            ⟨output.block.applyChanges, ∅, ∅, ∅, ∅⟩).getStorage c.entry.address)
            (p - c.maxPerBlock) R := by
          rw [same]
          exact waits'
        have inside : (p - c.maxPerBlock) / c.maxPerBlock < rest.length := by
          rw [less] at room'
          exact Nat.lt_of_succ_lt_succ room'
        obtain ⟨earlier, f, b, tail, mid, known', split, reach, recent, way⟩ :=
          ih (fun e he => forks e (List.mem_cons_of_mem _ he)) holds' waits'' inside
        refine ⟨⟨fork, block⟩ :: earlier, f, b, tail, mid, known', by rw [split]; rfl,
          .cons checkSeal transition reach, recent, ?_⟩
        rw [less, mod_, List.length_cons]
        rcases way with ⟨at_, served⟩ | ⟨at_, no⟩
        · exact .inl ⟨by rw [at_], served⟩
        · exact .inr ⟨Nat.succ_le_succ at_, no⟩
    · obtain ⟨state, body, _, _, _, hState, hBody, -⟩ := applyBody_eq_ok hbody
      rw [daoTransfer_of_paris_le (Nat.le_trans (by decide) pectra)] at hState
      cases hState
      exact ⟨[], fork, block, rest, chain, hashes, rfl, .nil _, there,
        .inr ⟨Nat.zero_le _, ⟨body, hBody⟩, fair⟩⟩

end

section

/-! ## The walk over the codes of the two contracts -/

private def withdrawals : Marks := .leaf [
  ⟨77, [.any, .any, .any, .any, .num 0x11]⟩,
  ⟨104, [.any, .any, .any, .any, .num 0x11]⟩,
  ⟨136, [.any]⟩,
  ⟨500, []⟩,
  ⟨500, [.any]⟩,
  ⟨500, [.any, .num 0x11]⟩]

private def consolidations : Marks := .leaf [
  ⟨77, [.any, .any, .any, .any, .num 0x11]⟩,
  ⟨104, [.any, .any, .any, .any, .num 0x11]⟩,
  ⟨136, [.any]⟩,
  ⟨410, []⟩,
  ⟨410, [.any]⟩,
  ⟨410, [.any, .num 0x11]⟩]

private theorem walk_withdrawals : once (fun n =>
    ((⟨0, []⟩ : Spot) :: withdrawals.toList).all fun m => walk 3 n 504 withdrawals 400 m)
    EthLib.Execution.Blocks.WithdrawalRequests.CODE_NUMBER = true := by
  decide +kernel

private theorem walk_consolidations : once (fun n =>
    ((⟨0, []⟩ : Spot) :: consolidations.toList).all fun m => walk 4 n 414 consolidations 400 m)
    EthLib.Execution.Blocks.ConsolidationRequests.CODE_NUMBER = true := by
  decide +kernel

private theorem hyp_of_short {code : ByteArray}
    (no : ∀ {fork : Fork}, delegatedAddress fork code = none)
    (_long : 23 < code.size)
    (short : ∀ other : ByteArray, other.size ≤ 23 →
      EthLib.Cryptography.Hash.Keccak.keccak256 other ≠
        EthLib.Cryptography.Hash.Keccak.keccak256 code) : CodeHyp code :=
  ⟨fun same => short .empty (by decide) same.symm, fun _ => no⟩

private theorem alone_of_short {code : ByteArray} (_long : 23 < code.size)
    (short : ∀ other : ByteArray, other.size ≤ 23 →
      EthLib.Cryptography.Hash.Keccak.keccak256 other ≠
        EthLib.Cryptography.Hash.Keccak.keccak256 code) (auth : Authorization) :
    ¬Collides code (delegationCode auth) := fun h =>
  short _ (by
    unfold delegationCode
    split
    · decide
    · rw [size_delegationIndicator]; decide) h.2

private theorem known_withdrawals
    (short : ∀ other : ByteArray, other.size ≤ 23 →
      EthLib.Cryptography.Hash.Keccak.keccak256 other ≠
        EthLib.Cryptography.Hash.Keccak.keccak256 EthLib.Execution.Blocks.WithdrawalRequests.CODE) :
    Walked 3 EthLib.Execution.Blocks.WithdrawalRequests.CODE
      EthLib.Execution.Blocks.WithdrawalRequests.CODE_NUMBER 504 withdrawals := by
  have size : EthLib.Execution.Blocks.WithdrawalRequests.CODE.size = 504 := NatCode.size_ofNat _ _
  have reads := List.all_eq_true.mp ((once_eq _ _).symm.trans walk_withdrawals)
  exact ⟨by decide, hyp_of_short EthLib.Execution.Blocks.WithdrawalRequests.delegatedAddress_CODE
    (by rw [size]; decide) short,
    alone_of_short (by rw [size]; decide) short, rfl,
    fun m mem => ⟨400, reads m (List.mem_cons_of_mem _ mem)⟩, ⟨400, reads _ List.mem_cons_self⟩⟩

private theorem known_consolidations
    (short : ∀ other : ByteArray, other.size ≤ 23 →
      EthLib.Cryptography.Hash.Keccak.keccak256 other ≠
        EthLib.Cryptography.Hash.Keccak.keccak256
          EthLib.Execution.Blocks.ConsolidationRequests.CODE) :
    Walked 4 EthLib.Execution.Blocks.ConsolidationRequests.CODE
      EthLib.Execution.Blocks.ConsolidationRequests.CODE_NUMBER 414 consolidations := by
  have size : EthLib.Execution.Blocks.ConsolidationRequests.CODE.size = 414 := NatCode.size_ofNat _
    _
  have reads := List.all_eq_true.mp ((once_eq _ _).symm.trans walk_consolidations)
  exact ⟨by decide, hyp_of_short
    EthLib.Execution.Blocks.ConsolidationRequests.delegatedAddress_CODE (by rw [size]; decide)
      short,
    alone_of_short (by rw [size]; decide) short, rfl,
    fun m mem => ⟨400, reads m (List.mem_cons_of_mem _ mem)⟩, ⟨400, reads _ List.mem_cons_self⟩⟩


end

section

open EthLib.Execution.Blocks EthLib.Execution.Blocks.SystemContract
  EthLib.Execution.Blocks.RequestQueue

@[expose] public section

theorem request_served_at_block_or_unclean
    {chain last : BlockChain} {blocks : List ((fork : Fork) × Block fork Transaction)}
    -- The blocks run the chain from `chain` to `last`.
    (run : ChainRunTo chain blocks last)
    -- Every block in the run is from Pectra and before Hegota.
    (forks : ∀ entry ∈ blocks, .pectra ≤ entry.1 ∧ entry.1 < .hegota)
    {queue : QueueContract}
    -- The contract is the EIP-7002 withdrawal queue or the EIP-7251 consolidation queue.
    (kind : queue = WithdrawalRequests.WITHDRAWAL_REQUEST ∨
      queue = ConsolidationRequests.CONSOLIDATION_REQUEST)
    -- Before the blocks, the account's code hash matches the queue contract bytecode.
    (hash : (chain.account queue.entry.address).codeHash =
      EthLib.Cryptography.Hash.Keccak.keccak256 queue.code)
    -- The state holds the queue contract bytecode under that hash.
    (stored : chain.state.getCode (chain.account queue.entry.address).codeHash = .ok queue.code)
    -- No bytecode of at most 23 bytes shares the queue contract's code hash.
    (short : ∀ other : ByteArray, other.size ≤ 23 →
      EthLib.Cryptography.Hash.Keccak.keccak256 other ≠
        EthLib.Cryptography.Hash.Keccak.keccak256 queue.code)
    -- A request waits at `position` with expected payload `record`.
    (position : Nat) (record : ByteArray) :
    -- The request is served at its expected block, or an unclean frame occurs earlier.
    let storage : U256 → U256 := fun slot =>
      chain.state.getStorage queue.entry.address (U256.toBeBytes slot)
    -- Slot 2 holds the head of the queue and slot 3 its tail.
    (storage 2).toNat + position < (storage 3).toNat →
    queue.record storage (storage 2 + BitVec.ofNat 256 position) = record →
    -- There are enough blocks for its turn to come.
    position / queue.maxPerBlock < blocks.length →
    -- A frame is clean if it avoids code-hash collisions, system calls at the queue, and overflow.
    let clean : ∀ {fork : Fork} {Meter : Type} [GasMeter Meter], Evm fork Meter → Prop :=
      fun frame => (EthLib.Cryptography.Hash.Keccak.keccak256 frame.output =
          EthLib.Cryptography.Hash.Keccak.keccak256 queue.code → frame.output = queue.code) ∧
        (frame.message.currentTarget = queue.entry.address →
          frame.message.caller ≠ SYSTEM_ADDRESS ∧
          (frame.state.getStorage queue.entry.address (U256.toBeBytes 3)).toNat < 2 ^ 250)
    ∃ earlier fork block later mid hashes,
      blocks = earlier.append (⟨fork, block⟩ :: later) ∧ ChainRunTo chain earlier mid ∧
      recentHashes mid.recent = .ok hashes ∧
      let env := blockEnvironment mid.config hashes block.header none mid.verifiers
      let first : BlockState := ⟨mid.state, .empty, .empty, .empty, .empty⟩
      -- Either this is the block whose number is the position over the most that a block takes,
      ((earlier.length = position / queue.maxPerBlock ∧
        -- and its list of requests has the record, byte for byte, at its place in the line.
        ∃ output, applyBody mid.config env block first = .ok output ∧ ∃ front back,
          ByteArray.mk #[queue.type.toByte] ++ (front ++ record ++ back) ∈ output.requests ∧
          front.size = record.size * (position % queue.maxPerBlock)) ∨
      -- Or in this block or an earlier one, one of these events takes place.
      (earlier.length ≤ position / queue.maxPerBlock ∧
      let root : Fork.dencun ≤ fork → ByteArray := fun h =>
        ⟨(env.parentBeaconBlockRoot h).toArray⟩
      -- The frames count gas with one meter, and from Glamsterdam with another.
      let fails : ((Meter : Type) → [GasMeter Meter] → [LawfulGasMeter Meter] → Prop) → Prop :=
        fun all =>
          (fork < .glamsterdam ∧ ¬all Nat) ∨ (.glamsterdam ≤ fork ∧ ¬all StateGasMeter)
      ∃ body, startSystemCalls env block.header.parentHash (.init first) = .ok body ∧
        -- A frame of a transaction, run where the block runs it, is not clean,
        ((∃ before tx index included out,
          FoldVisits (fun before item => applyBodyTransaction env item.2 before item.1)
            ⟨body, .zero, 0, [], [], []⟩ block.transactions.zipIdx before (tx, index) ∧
          checkInclusion env.chainId env before.gas (.ofBlock before.block) tx = .ok included ∧
          processTransaction env before.block included tx = .ok out ∧
          fails fun Meter _ _ => TransactionAll Meter clean env before.block included tx out) ∨
        -- or at a system call of the block,
        ∃ start target data,
          ((start = first ∧ target = BEACON_ROOTS_ADDRESS ∧
              ∃ hDencun : .dencun ≤ fork,
                data = root hDencun) ∨
            (∃ (hDencun : .dencun ≤ fork) (out : SystemCallOutput) (between : BodyState),
              systemCall env first BEACON_ROOTS_ADDRESS
                (root hDencun) = .ok out ∧
              (BodyState.init first).joinCall out.postState = .ok between ∧
              start = between.blockState ∧ target = HISTORY_STORAGE_ADDRESS ∧
              data = ⟨block.header.parentHash.toArray⟩) ∨
            ∃ txs state withdrawn before request,
              applyTransactions env body block.transactions = .ok txs ∧
              (∀ hShapella : .shapella ≤ fork, withdrawalState fork txs.body.blockState
                (block.withdrawals hShapella) = .ok state) ∧
              (txs.body.beginBlockAccessIndex
                (UInt32.ofNat block.transactions.length.succ)).joinCall state = .ok withdrawn ∧
              FoldVisits (readRequest env) { body := withdrawn, requestLists := [] }
                (requestContracts fork) before request ∧
              start = before.body.blockState ∧ target = request.address ∧ data = .empty) ∧
          -- a frame is not clean, when the call is to another contract,
          ((target ≠ queue.entry.address ∧
              fails fun Meter _ _ => CallAll (Meter := Meter) clean env.chainId.toNat
                (systemMessage env target data) (.ofBlock start) (systemSubstate env target)
                [] .empty) ∨
            -- or, when it is to the contract, a counter in its storage is past its range.
            (target = queue.entry.address ∧
              ¬(previousExcess (storageOf (.ofBlock start) target 0) +
                  (storageOf (.ofBlock start) target 1).toNat < 2 ^ 256 ∧
                (storageOf (.ofBlock start) target 3).toNat < 2 ^ 250)))))) := by
  intro storage room is_ enough clean
  obtain ⟨D, size, number, long, budget, marks, facts, positive, known, deq, gas, one, ne1, ne2⟩ :
      ∃ D size number long budget marks, Known queue D size ∧ 0 < size ∧
        Walked D queue.code number long marks ∧
        (∀ {fork : Fork}, .pectra ≤ fork → queue.Dequeues fork budget) ∧
        (∀ {fork : Fork}, budget * storageGasScale fork ≤ SYSTEM_TRANSACTION_GAS) ∧
        (∀ {fork : Fork}, .pectra ≤ fork → fork < .hegota →
          (requestContracts fork).filter (fun r => r.address = queue.entry.address) =
            [{ requestType := queue.type, address := queue.entry.address }]) ∧
        BEACON_ROOTS_ADDRESS ≠ queue.entry.address ∧
        HISTORY_STORAGE_ADDRESS ≠ queue.entry.address := by
    rcases kind with rfl | rfl
    · exact ⟨3, 76, _, 504, 300000, withdrawals, known_withdrawal, by decide,
        known_withdrawals short,
        fun h => WithdrawalRequests.dequeues (Nat.le_trans (by decide) h),
        fun {fork} => by
          have := storageGasScale_le fork
          simp only [SYSTEM_TRANSACTION_GAS]
          omega,
        fun {fork} h1 h2 => by
          cases fork <;> first
            | (exact absurd h1 (by decide))
            | (exact absurd h2 (by decide))
            | decide +kernel,
        by decide, by decide⟩
    · exact ⟨4, 116, _, 414, 200000, consolidations, known_consolidation, by decide,
        known_consolidations short,
        fun h => ConsolidationRequests.dequeues (Nat.le_trans (by decide) h),
        fun {fork} => by
          have := storageGasScale_le fork
          simp only [SYSTEM_TRANSACTION_GAS]
          omega,
        fun {fork} h1 h2 => by
          cases fork <;> first
            | (exact absurd h1 (by decide))
            | (exact absurd h2 (by decide))
            | decide +kernel,
        by decide, by decide⟩
  have fairly : ∀ {fork : Fork} {Meter : Type} [GasMeter Meter] {frame : Evm fork Meter},
      clean frame → Fair queue.entry.address queue.code frame := fun yes =>
    ⟨fun h => h.1 (yes.1 h.2), yes.2⟩
  have same : words ((TransactionState.ofBlock ⟨chain.state, ∅, ∅, ∅, ∅⟩).getStorage
      queue.entry.address) = storage := funext fun slot => storage_start _ _ _
  obtain ⟨earlier, fork, block, later, mid, hashes, split, reach, there, way⟩ :=
    chain_serves known facts positive deq gas one run forks (p := position) (R := record)
      ⟨hash, (getCode_start known.hyp.hash_ne).trans ((congrArg _ hash.symm).trans stored)⟩
      ⟨by rw [same]; exact room, by rw [same]; exact is_⟩ enough
  refine ⟨earlier, fork, block, later, mid, hashes, split, reach, there, ?_⟩
  intro env first
  rcases way with ⟨at_, output, ran, front, back, mem, len⟩ | ⟨at_, ⟨body, hBody⟩, loud⟩
  · refine .inl ⟨at_, output, ran, front, back, mem, ?_⟩
    rw [len, ← is_, facts.long]
  refine .inr ⟨at_, ?_⟩
  intro root fails
  refine ⟨body, hBody, ?_⟩
  apply Classical.byContradiction
  intro none
  have noTx := fun h => none (.inl h)
  have noSys := fun h => none (.inr h)
  have sys : ∀ start target data, _ → target ≠ queue.entry.address →
      SysFair queue.entry.address queue.code env start target data :=
    fun start target data place away =>
      ⟨fun early => Classical.byContradiction fun bad => noSys ⟨start, target, data, place,
          .inl ⟨away, .inl ⟨early, fun all => bad fun one hf r hr => fairly (all one hf r hr)⟩⟩⟩,
        fun late => Classical.byContradiction fun bad => noSys ⟨start, target, data, place,
          .inl ⟨away, .inr ⟨late, fun all => bad fun one hf r hr => fairly (all one hf r hr)⟩⟩⟩⟩
  refine loud ⟨fun hDencun => sys _ _ _ (.inl ⟨rfl, rfl, hDencun, rfl⟩) ne1,
    fun hDencun out between hOut hJoin =>
      sys _ _ _ (.inr (.inl ⟨hDencun, out, between, hOut, hJoin, rfl, rfl, rfl⟩)) ne2,
    fun body' before tx index included out hBody' visits hIn hOut => ?_,
    fun body' txs state withdrawn before request hBody' hTxs hState hJoin visits => ?_⟩
  · cases hBody.symm.trans hBody'
    refine ⟨fun early => Classical.byContradiction fun bad => ?_,
      fun late => Classical.byContradiction fun bad => ?_⟩
    · exact noTx ⟨before, tx, index, included, out, visits, hIn, hOut, .inl ⟨early,
        fun all => bad fun run one hf r hr => fairly (all run one hf r hr)⟩⟩
    · exact noTx ⟨before, tx, index, included, out, visits, hIn, hOut, .inr ⟨late,
        fun all => bad fun run one hf r hr => fairly (all run one hf r hr)⟩⟩
  · cases hBody.symm.trans hBody'
    refine ⟨fun away => sys _ _ _ (.inr (.inr ⟨txs, state, withdrawn, before, request, hTxs, hState,
      hJoin, visits, rfl, rfl, rfl⟩)) away, fun hit => ?_⟩
    refine Classical.byContradiction fun bad => noSys ⟨before.body.blockState, request.address,
      .empty, .inr (.inr ⟨txs, state, withdrawn, before, request, hTxs, hState, hJoin, visits, rfl,
        rfl, rfl⟩), .inr ⟨hit, ?_⟩⟩
    rw [hit]
    exact bad

end


end

end EthLib.Execution.Blocks.RequestQueue
