module

public import EthLib.Execution.Proofs.Blocks.StorageInvariant
public import EthLib.Execution.Proofs.Blocks.Replay
public import EthLib.Execution.Proofs.Blocks.SystemCall.WithdrawalRequests
public import EthLib.Execution.Proofs.Blocks.SystemCall.ConsolidationRequests
public import EthLib.Execution.Proofs.Blocks.SystemCall.HistoryWindow
import EthLib.Execution.Proofs.Evm.Logic.NatCode

/-!
# Proofs: queued EIP-7002 and EIP-7251 requests are served in order across blocks

From Pectra on, a queued request comes out unchanged in a request list of the block of its turn.

Counted from 0 in the run, that block is its position divided by the per-block cap.

There it follows the requests ahead of it in that block.

Sources: [EIP-7002][eip-7002-contract], [EIP-7251][eip-7251-contract].

[eip-7002-contract]: https://eips.ethereum.org/EIPS/eip-7002#withdrawal-request-contract
[eip-7251-contract]: https://eips.ethereum.org/EIPS/eip-7251#consolidation-request-contract
-/

namespace EthLib.Execution.Blocks.RequestQueue


open EthLib.Base
open EthLib.Execution.Evm
open EthLib.Execution.State
open EthLib.Execution.Transactions
open EthLib.Execution.Evm.Logic (NatCode.natByte NatCode.ofNat NatCode.size_ofNat
  NatCode.byteAtOrZero_ofNat)
open EthLib.Execution.Blocks.SystemContract (storageOf WritesStorage)
open EthLib.Execution.Blocks.HistoryStorage (blockStart)

variable {fork : Fork} {Meter : Type} [GasMeter Meter]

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

private theorem moves_pop {a b : Evm fork Meter} (h : popStep a = .ok b) : Moves 1 [] a b := by
  obtain ⟨⟨x, _⟩, h1, h⟩ := bind_ok_iff.mp h
  obtain ⟨_, h2, h⟩ := bind_ok_iff.mp h
  cases h
  have p := pop_ h1
  have q := idle_chargeGas h2
  exact ⟨congrArg (· + 1) (q.2.trans p.2), [x], _, rfl, p.1, q.1⟩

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
    have s5 := ((s2.trans (staticStep_accessStorageKey e2 e2.message.currentTarget
      (U256.toBeBytes word))).trans (staticStep_recordStorageRead _ e2.message.currentTarget
        (U256.toBeBytes word))).trans (.of_sameContext ((sameContext_refillStateGas _ _).trans
          ((chargeGas_sameContext h4).trans (chargeStateGas_sameContext h5))))
    have q := idle_chargeStateGas h5
    have r := idle_chargeGas h4
    have t := idle_accessStorageKey e2 e2.message.currentTarget (U256.toBeBytes word)
    have all := t.trans (r.trans q)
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

/-! ## The queue of a request contract -/

-- The queue starts at slot 4, after the excess, count, head and tail (EIP-7002, Configuration).
/-- The slot of word `k` of the record at an index. -/
private def cell (D i k : Nat) : Bytes32 := U256.toBeBytes (BitVec.ofNat 256 (4 + D * i + k))

/-- A storage, and a bound: each record with a lower index keeps its slots. -/
private abbrev Old := (Bytes32 → U256) × Nat

/-- The head and the records below the bound are unchanged, and the tail is not below the bound.

Slot 2 is the head, slot 3 the tail ([EIP-7002][eip-7002-config], [EIP-7251][eip-7251-config]).

[eip-7002-config]: https://eips.ethereum.org/EIPS/eip-7002#configuration
[eip-7251-config]: https://eips.ethereum.org/EIPS/eip-7251#configuration -/
private def Queue (D : Nat) (old : Old) (S : Bytes32 → U256) : Prop :=
  S (U256.toBeBytes 2) = old.1 (U256.toBeBytes 2) ∧ old.2 ≤ (S (U256.toBeBytes 3)).toNat ∧
    ∀ i, i < old.2 → ∀ k, k < D → S (cell D i k) = old.1 (cell D i k)

/-! ## A reader that knows some words of the stack -/

/-- What the reader knows of a stack word: nothing, a constant, the caller, or a tail value. -/
private inductive Abs where
  | any
  | num (n : Nat)
  | who
  | tail
  | up
  | mul
  | slot (k : Nat)

/-- A program counter, and what the reader knows of each stack word. -/
private structure Spot where
  pc : Nat
  stack : List Abs

/-- The words that a value of the reader allows, for a tail and a caller. -/
private def Abs.Means (D : Nat) (now : Nat × Address) (x : U256) : Abs → Prop
  | .any => True
  | .num n => x.toNat = n
  | .who => x = now.2.toU256
  | .tail => x.toNat = now.1
  | .up => x.toNat = now.1 + 1
  | .mul => x.toNat = D * now.1
  | .slot k => x.toNat = 4 + D * now.1 + k

/-- Each word of the stack is allowed by what the reader knows of it. -/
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

/-- Each word of the first stack is known at least as well as the same word of the second. -/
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

-- The literal is the system address of EIP-4788.
/-- The comparison of the system address with the caller gives 0: the caller is another account. -/
private def eqAbs : Abs → Abs → Abs
  | .num n, .who => cond (Nat.beq n 0xfffffffffffffffffffffffffffffffffffffffe) (.num 0) .any
  | _, _ => .any

/-- The reader accepts writes of the count, of the tail plus one, and of a new record word. -/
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

/-- The spots that the reader reaches after one opcode, or none when it rejects the opcode. -/
private def next (D : Nat) (op : Op) (arg : Nat) (s : Spot) : Option (List Spot) :=
  match op with
  | .stop | .«return» | .revert => some []
  | .push n => some [{ pc := s.pc + (n.val + 1), stack := .num arg :: s.stack }]
  | .dup n => match s.stack[n.val]? with
    | some a => some [{ pc := s.pc + 1, stack := a :: s.stack }]
    | none => none
  | .swap n => match s.stack with
    | top :: rest => match rest[n.val]? with
      | some a => some [{ pc := s.pc + 1, stack := a :: rest.set n.val top }]
      | none => none
    | [] => none
  | .add => match s.stack with
    | a :: b :: rest => some [{ pc := s.pc + 1, stack := addAbs a b :: rest }]
    | _ => none
  | .mul => match s.stack with
    | a :: b :: rest => some [{ pc := s.pc + 1, stack := mulAbs D a b :: rest }]
    | _ => none
  | .eq => match s.stack with
    | a :: b :: rest => some [{ pc := s.pc + 1, stack := eqAbs a b :: rest }]
    | _ => none
  | .caller => some [{ pc := s.pc + 1, stack := .who :: s.stack }]
  | .sload => match s.stack with
    | a :: rest => some [{ pc := s.pc + 1, stack := loadAbs a :: rest }]
    | _ => none
  | .sstore => match s.stack with
    | a :: b :: rest => cond (writes D a b) (some [{ pc := s.pc + 1, stack := after a rest }]) none
    | _ => none
  | .jump => match s.stack with
    | .num d :: rest => some [{ pc := d, stack := rest }]
    | _ => none
  | .jumpi => match s.stack with
    | .num _ :: .num 0 :: rest => some [{ pc := s.pc + 1, stack := rest }]
    | .num d :: _ :: rest => some [{ pc := s.pc + 1, stack := rest }, { pc := d, stack := rest }]
    | _ => none
  | op => match arity op with
    | some (k, n) =>
      cond (Nat.ble k s.stack.length)
        (some [{ pc := s.pc + 1, stack := List.replicate n .any ++ s.stack.drop k }]) none
    | none => none

end

section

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
  | .sstore | .tstore | .tload | .selfdestruct => false
  | _ => true

/-- These opcodes keep the code and the storage of each contract. -/
private theorem keeps_mild {op : Op} (gentle : mild op = true)
    {run : Evm fork Meter → Except EvmError (Evm fork Meter)} {evm after : Evm fork Meter}
    (hrun : instruction (Meter := Meter) fork op = some run) (h : run evm = .ok after) :
    KeepsAt address C evm.state after.state := by
  refine instruction_cases hrun ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> intro hf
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
      (some [{ pc := s.pc + 1, stack := List.replicate n .any ++ s.stack.drop k }]) none := by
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
private theorem next_right {op : Op} {arg : Nat} {s : Spot} {l : List Spot}
    -- A record has at most four words.
    (few : D ≤ 4)
    -- The reader goes from spot `s` to the spots `l`, and the frame is at spot `s`.
    (known : next D op arg s = some l) {evm after : Evm fork Meter} (here : At D evm s)
    -- The frame runs at the contract, called by another account than the system address.
    (never : evm.message.caller ≠ SYSTEM_ADDRESS) (at_ : evm.message.currentTarget = address)
    -- The tail is below `2^250`.
    (range : (evm.state.getStorage address (U256.toBeBytes 3)).toNat < 2 ^ 250)
    -- The account holds the code, and the queue holds.
    (good : GoodAt address C (Queue D old) evm.state)
    -- A push reads the argument that the reader assumed.
    (data : ∀ n, op = .push n → (pushData evm.code evm.pc n).toNat = arg)
    {run : Evm fork Meter → Except EvmError (Evm fork Meter)}
    -- The instruction runs to `after`.
    (hrun : instruction (Meter := Meter) fork op = some run) (h : run evm = .ok after)
    -- The instruction keeps the message.
    (msg : after.message = evm.message) :
    -- The queue still holds, and a running frame is at one of the spots `l`.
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
        refine instruction_cases hrun ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> intro hf <;>
          first
          | (solve | cases hf)
          | (unfold returnOpStep at hf
             split at hf <;> cases hf
             exact h)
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
          match next D op (argOf n size pc op) { pc := pc, stack := s.stack } with
          | none => false
          | some l => l.all fun t =>
            (Nat.beq (NatCode.natByte n size t.pc).toNat 0x5b && covered marks t) ||
              walk D n size marks fuel t) (NatCode.natByte n size pc).toNat) true) s.pc

private theorem walk_step {n size fuel : Nat} {marks : Marks} {s : Spot} {op : Op}
    (h : walk D n size marks (fuel + 1) s = true) (inside : s.pc < size)
    (decoded : Op.decode (NatCode.natByte n size s.pc) = some op) :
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
    (decoded : Op.decode (NatCode.natByte n size s.pc) = some op)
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
    (decoded : Op.decode (NatCode.natByte n size s.pc) = some op) :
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


/-! ## Every call that runs the code of the contract -/

/-- A frame at the address has a caller other than the system address, and a tail below `2^250`. -/
@[expose] public def OrdinaryQueueFrame {fork : Fork} {Meter : Type} (address : Address)
    (frame : Evm fork Meter) : Prop :=
  frame.message.currentTarget = address → frame.message.caller ≠ SYSTEM_ADDRESS ∧
    (frame.state.getStorage address (U256.toBeBytes 3)).toNat < 2 ^ 250

section

variable {address : Address} {D : Nat} {old : Old} {C : ByteArray} {n size : Nat}
  {marks : Marks}

/-- What the walk over the code needs. -/
private structure Walked (D : Nat) (C : ByteArray) (n size : Nat) (marks : Marks) : Prop where
  /-- A record has at most four words. -/
  few : D ≤ 4
  /-- The code is the number `n` written in `size` bytes. -/
  code : C = NatCode.ofNat n size
  /-- The walk from each mark ends. -/
  all : ∀ m ∈ marks.toList, Read D n size marks m
  /-- The walk from the first byte ends. -/
  first : Read D n size marks ⟨0, []⟩

/-- A frame at a spot that the walk reads sends no message. -/
private theorem not_child (known : Walked D C n size marks) {evm caller : Evm fork Meter}
    {message : Message fork} {resume : Evm fork Meter → Except EvmError (Evm fork Meter)}
    (h : step fork evm = .ok (.child caller message resume)) (hc : evm.code = C)
    (spot : ∃ s, Read D n size marks s ∧ At D evm s) : False := by
  obtain ⟨s, read, here⟩ := spot
  rcases step_eq_ok_iff.mp h with ⟨-, hr⟩ | ⟨inside, op, decoded, ⟨run, last, -, -, hr⟩ |
      ⟨run, -, hm, -⟩⟩
  · cases hr
  · cases hr
  · obtain ⟨within, reads, -⟩ := opcode_at known.code hc here.pc inside decoded
    obtain ⟨-, l, next⟩ := read_known read within reads
    exact no_message next hm

variable [LawfulGasMeter Meter]

/-- The run of a frame at the contract keeps the head and the old records. -/
private theorem runFrame_queue (known : Walked D C n size marks) {bound : Nat}
    {runChild : MessageRunner fork Meter bound} {evm after : Evm fork Meter}
    -- The gas of the frame fits the bound of the runner.
    {within : GasMeter.gasHeld evm.gas ≤ bound}
    -- The frame runs to `after`.
    (h : runFrame (step fork) (step_decreases fork) bound runChild evm within = .ok after)
    -- Each frame that the run reaches is ordinary.
    (all : ReachesAll (OrdinaryQueueFrame address) (.frame evm))
    -- The frame runs at the contract.
    (at_ : evm.message.currentTarget = address)
    -- The frame runs the code `C`.
    (hc : evm.code = C)
    -- A running frame is at a spot that the walk reads.
    (spot : evm.running = true → ∃ s, Read D n size marks s ∧ At D evm s)
    -- The account holds the code, and the queue holds.
    (good : GoodAt address C (Queue D old) evm.state) :
    -- After the run, the account still holds the code, and the queue still holds.
    GoodAt address C (Queue D old) after.state := by
  let T := stepRules_messageCode (fork := fork) (Meter := Meter)
  revert all at_ hc spot good h
  refine runFrame_induct (motive := fun evm _ r =>
    r = .ok after → ReachesAll (OrdinaryQueueFrame address) (.frame evm) →
      evm.message.currentTarget = address → evm.code = C →
      (evm.running = true → ∃ s, Read D n size marks s ∧ At D evm s) →
      GoodAt address C (Queue D old) evm.state → GoodAt address C (Queue D old) after.state)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ evm within
  · intro _ _ _ _ _ _ h
    cases h
  · intro evm _ _ _ _ _ h _ _ _ _ good
    cases h
    exact good.of_keepsAt (keepsAt_staticStep (staticStep_exceptionalHalt _ _))
  · intro evm _ running next hstep _ ih h all at_ hc spot good
    have kept : next.message = evm.message ∧ next.code = evm.code := T.step hstep
    have all' : ReachesAll (OrdinaryQueueFrame address) (.frame next) :=
      fun r hr => all r (.next running hstep hr)
    refine ih h all' (kept.1 ▸ at_) (kept.2.trans hc) ?_ ?_
    · rcases step_eq_ok_iff.mp hstep with ⟨-, hr⟩ | ⟨inside, op, decoded, ⟨run, last, hi, hr,
          same⟩ | ⟨run, -, hm, -⟩⟩
      · cases hr
        intro no
        cases no
      · cases same
        obtain ⟨s, read, here⟩ := spot running
        obtain ⟨never, range⟩ := all evm (.here _) at_
        obtain ⟨within, reads, data⟩ := opcode_at known.code hc here.pc inside decoded
        obtain ⟨fits, l, nx⟩ := read_known read within reads
        obtain ⟨-, spots⟩ := next_right known.few nx here never at_ range good (fun k e => by
          subst e
          exact data k (fits k rfl)) hi hr kept.1
        intro on
        obtain ⟨t, mem, there⟩ := spots on
        exact read_next known.all read within reads nx mem there
      · obtain ⟨s, read, here⟩ := spot running
        obtain ⟨within, reads, -⟩ := opcode_at known.code hc here.pc inside decoded
        obtain ⟨-, l, nx⟩ := read_known read within reads
        exact (no_message nx hm).elim
    · rcases step_eq_ok_iff.mp hstep with ⟨-, hr⟩ | ⟨inside, op, decoded, ⟨run, last, hi, hr,
          same⟩ | ⟨run, -, hm, -⟩⟩
      · cases hr
        exact good
      · cases same
        obtain ⟨s, read, here⟩ := spot running
        obtain ⟨never, range⟩ := all evm (.here _) at_
        obtain ⟨within, reads, data⟩ := opcode_at known.code hc here.pc inside decoded
        obtain ⟨fits, l, nx⟩ := read_known read within reads
        exact (next_right known.few nx here never at_ range good (fun k e => by
          subst e
          exact data k (fits k rfl)) hi hr kept.1).1
      · obtain ⟨s, read, here⟩ := spot running
        obtain ⟨within, reads, -⟩ := opcode_at known.code hc here.pc inside decoded
        obtain ⟨-, l, nx⟩ := read_known read within reads
        exact (no_message nx hm).elim
  all_goals try
    (intro evm _ running _ _ _ hstep
     intros
     rename_i hc spot _
     exact (not_child known hstep hc (spot running)).elim)
  · intro evm _ _ h _ _ _ _ good
    cases h
    exact good

end


/-! ## The records at the front of the queue -/

/-- The words of a storage. -/
private def words (S : Bytes32 → U256) : U256 → U256 := fun slot => S (U256.toBeBytes slot)

/-- The records `L` stay in order at the front of the live records. -/
private def Front (record : (U256 → U256) → U256 → ByteArray) (L : List ByteArray)
    (S : Bytes32 → U256) : Prop :=
  L <+: queuedRecords record (words S)

section

variable [LawfulGasMeter Meter]
  {address : Address} {D : Nat} {C : ByteArray} {n size : Nat} {marks : Marks}
  {record : (U256 → U256) → U256 → ByteArray}

/-- A storage that keeps the head and the old record slots keeps the old records at the front. -/
private theorem prefix_of_queue (reads : ReadsRecord D record) {S T : Bytes32 → U256}
    (q : Queue D (S, (words S 3).toNat) T) :
    queuedRecords record (words S) <+: queuedRecords record (words T) := by
  obtain ⟨head, long, cells⟩ := q
  refine queuedRecords_prefix reads head long fun i j _ hi hj => ?_
  have e : firstSlot D i + j = 4 + D * i + j := by rw [firstSlot, Nat.mul_comm]
  rw [e]
  exact cells i hi j hj

/-- Each call of the code keeps the records at the front, when its frames are ordinary. -/
private theorem framesKeep (known : Walked D C n size marks) (reads : ReadsRecord D record)
    (L : List ByteArray) :
    FramesKeepCodeOn address C fork Meter (Front record L)
      (fun e => ¬Collides C e.output ∧ OrdinaryQueueFrame address e) := by
  intro _ _ _ message state substate meter after _ hat hcode _ _ good all hrun _
  have q := runFrame_queue known
    (old := (state.getStorage address, (words (state.getStorage address) 3).toNat)) hrun
    (fun r hr => (all r hr).2) hat hcode (fun _ => ⟨⟨0, []⟩, known.first, rfl, trivial⟩)
    ⟨good.1, rfl, Nat.le_refl _, fun _ _ _ _ => rfl⟩
  exact ⟨q.1, good.2.trans (prefix_of_queue reads q.2)⟩

end

/-! ## A block takes the records at the front -/

/-- What a system call of a block must meet, for the request contract `c`. -/
@[expose] public def QueueCallChecks (c : QueueContract) {fork : Fork} (env : BlockEnvironment fork)
    (b : BlockState) (target : Address) (data : ByteArray) : Prop :=
  -- A call to another contract reaches only ordinary frames at `c`.
  (target ≠ c.entry.address →
    SystemCallAll (fun _ => OrdinaryQueueFrame c.entry.address) env b target data) ∧
  -- At the call to `c`, the excess plus the count is below `2^256`, and the tail is below `2^250`.
  (target = c.entry.address →
    previousExcess (storageOf (.ofBlock b) target 0) + (storageOf (.ofBlock b) target 1).toNat <
      2 ^ 256 ∧ (storageOf (.ofBlock b) target 3).toNat < 2 ^ 250)

/-- The conditions on a block of the chain, for the request contract `c`. -/
public structure QueueBlock (c : QueueContract) (chain : BlockChain) (fork : Fork)
    (block : Block fork Transaction) : Prop where
  /-- The block runs from Pectra, which adds the request contracts. -/
  active : .pectra ≤ fork
  /-- Assumed: no frame or authorization outputs another code with the hash of the code of `c`. -/
  apart : BlockApart c.code chain block
  /-- Assumed: the frames at `c` are ordinary, and the request call to `c` meets its two bounds. -/
  checks : ∀ hashes, recentHashes chain.recent = .ok hashes →
    let env := blockEnvironment chain.config hashes block.header
    BodyChecks chain.config env block (blockStart chain.state) (QueueCallChecks c env)
      (SystemCallAll (fun _ => OrdinaryQueueFrame c.entry.address) env)
      (TransactionAllAtFork (fun _ => OrdinaryQueueFrame c.entry.address) env)

/-- What the proofs use of a request contract. -/
private structure QueueFacts (c : QueueContract) (D size n long : Nat) (marks : Marks) : Prop where
  /-- The walk over the code ends from every mark. -/
  walked : Walked D c.code n long marks
  /-- The code hash is not the empty code hash, and the code names no delegate. -/
  hyp : CodeHyp c.code
  /-- Each record reads only its own slots. -/
  reads : ReadsRecord D c.record
  /-- Every record has `size` bytes. -/
  recordSize : ∀ read index, (c.record read index).size = size
  /-- A record is not empty. -/
  positive : 0 < size
  /-- A block takes at least one record. -/
  some_ : 0 < c.maxPerBlock
  /-- The contract is not the beacon roots contract. -/
  notBeacon : BEACON_ROOTS_ADDRESS ≠ c.entry.address
  /-- The contract is not the history contract. -/
  notHistory : HISTORY_STORAGE_ADDRESS ≠ c.entry.address
  /-- The call of the block returns the dequeued records and writes the queue past them. -/
  dequeue : ∀ {fork : Fork} {env : BlockEnvironment fork} {block : BlockState}, .pectra ≤ fork →
    (TransactionState.ofBlock block).getAccountCode c.entry.address = .ok c.code →
    Bounded (storageOf (.ofBlock block) c.entry.address) →
    ∃ out, systemCall env block c.entry.address .empty = .ok out ∧ out.error = none ∧
      out.returnData =
        dequeued c.maxPerBlock c.record (storageOf (.ofBlock block) c.entry.address) ∧
      WritesStorage c.entry.address (afterDequeue c.maxPerBlock c.targetPerBlock
        (storageOf (.ofBlock block) c.entry.address)) (.ofBlock block) out.postState
  /-- The contract appears once in the request contracts of the fork. -/
  listed : ∀ {fork : Fork}, .pectra ≤ fork → ∃ front back,
    requestContracts fork =
      front ++ { requestType := c.type, address := c.entry.address } :: back ∧
    ∀ r ∈ front ++ back, r.address ≠ c.entry.address

section

variable {c : QueueContract} {D size n long : Nat} {marks : Marks}
  {env : BlockEnvironment fork}

/-- Calls with ordinary frames keep the records at the front. -/
private theorem call_keeps (facts : QueueFacts c D size n long marks) {L : List ByteArray}
    {b : BlockState} {target : Address} {data : ByteArray} {out : SystemCallOutput}
    -- The system call runs to `out`.
    (h : systemCall env b target data = .ok out)
    -- No frame or authorization of the call outputs another code with the hash of the code.
    (apart : SystemCallApart c.code env b target data)
    -- Each frame of the call at `c` is ordinary.
    (only : SystemCallAll (fun _ => OrdinaryQueueFrame c.entry.address) env b target data)
    -- The records `L` are at the front before the call.
    (good : GoodAt c.entry.address c.code (Front c.record L) (.ofBlock b)) :
    -- They are still at the front after the call.
    GoodAt c.entry.address c.code (Front c.record L) out.postState :=
  goodAt_systemCall_of_all facts.hyp (fun _ => framesKeep facts.walked facts.reads L)
    (fun _ => framesKeep facts.walked facts.reads L) h apart only good

/-- Calls to other request contracts keep the records at the front, and add request lists. -/
private theorem others_keep (facts : QueueFacts c D size n long marks) {L : List ByteArray}
    {contracts : List RequestContract} {start last : RequestsOutput}
    -- The block reads the contracts from `start` to `last`.
    (h : contracts.foldlM (readRequest env) start = .ok last)
    -- None of them is `c`.
    (away : ∀ r ∈ contracts, r.address ≠ c.entry.address)
    -- Each call meets the conditions.
    (fair : ∀ before contract, FoldVisits (readRequest env) start contracts before contract →
      SystemCallApart c.code env before.body.blockState contract.address .empty ∧
        QueueCallChecks c env before.body.blockState contract.address .empty)
    -- The records `L` are at the front before the calls.
    (good : GoodAt c.entry.address c.code (Front c.record L) (.ofBlock start.body.blockState)) :
    -- They are still at the front after the calls,
    GoodAt c.entry.address c.code (Front c.record L) (.ofBlock last.body.blockState) ∧
      -- and the calls only add request lists.
      ∃ more, last.requestLists = start.requestLists ++ more := by
  refine foldlM_ok_invariant_of_visits (fun s : RequestsOutput =>
    GoodAt c.entry.address c.code (Front c.record L) (.ofBlock s.body.blockState) ∧
      ∃ more, s.requestLists = start.requestLists ++ more)
    (fun s contract s' visits hs hstep => ?_) ⟨good, [], (List.append_nil _).symm⟩ h
  obtain ⟨out, hOut, hJoin, lists⟩ := readRequest_eq_ok hstep
  have ne : contract.address ≠ c.entry.address := by
    obtain ⟨pre, post, split, -⟩ := visits
    exact away _ (by rw [split]; exact List.mem_append_right _ List.mem_cons_self)
  obtain ⟨apart, checks⟩ := fair s contract visits
  obtain ⟨more, grown⟩ := hs.2
  exact ⟨goodAt_joinCall (call_keeps facts (checkedSystemCall_ok hOut).2.1 apart (checks.1 ne)
    hs.1) hJoin, more ++ _, by rw [lists, grown, List.append_assoc]⟩

/-- A frame left by a write of the storage of the contract holds the code. -/
private theorem holds_of_writes {store : U256 → U256} {C : ByteArray} {address : Address}
    {S post : TransactionState} (w : WritesStorage address store S post)
    (holds : HoldsCode address C S) : HoldsCode address C post := by
  have account : post.getAccount address = S.getAccount address := by
    simp only [TransactionState.getAccount, w.2.2.1]
  exact ⟨by rw [account]; exact holds.1, (w.2.2.2 _).trans holds.2⟩

/-- The request calls of a block return the oldest records and move the front past them. -/
private theorem requests_serve (facts : QueueFacts c D size n long marks)
    {L : List ByteArray} {start last : RequestsOutput}
    -- The fork is Pectra or later.
    (active : .pectra ≤ fork)
    -- Some records wait.
    (nonempty : L ≠ [])
    -- The block reads the request contracts from `start` to `last`.
    (h : (requestContracts fork).foldlM (readRequest env) start = .ok last)
    -- Each call meets the conditions.
    (fair : ∀ before contract,
      FoldVisits (readRequest env) start (requestContracts fork) before contract →
        SystemCallApart c.code env before.body.blockState contract.address .empty ∧
          QueueCallChecks c env before.body.blockState contract.address .empty)
    -- The records `L` are at the front before the calls.
    (good : GoodAt c.entry.address c.code (Front c.record L) (.ofBlock start.body.blockState)) :
    -- Some storage at the call to `c` has them at the front.
    ∃ read : U256 → U256, L <+: queuedRecords c.record read ∧
      -- The call to `c` returns the oldest records of that storage, in a request list.
      (∀ x ∈ requestList c.type (dequeued c.maxPerBlock c.record read), x ∈ last.requestLists) ∧
      -- After the calls, the rest of `L` is at the front.
      GoodAt c.entry.address c.code (Front c.record (L.drop c.maxPerBlock))
        (.ofBlock last.body.blockState) := by
  obtain ⟨front, back, split, away⟩ := facts.listed active
  rw [split, List.foldlM_append, bind_ok_iff] at h
  obtain ⟨mid, hFront, h⟩ := h
  rw [List.foldlM_cons, bind_ok_iff] at h
  obtain ⟨mid', hOurs, hBack⟩ := h
  -- Name the visits of the three parts as visits of the whole list.
  have vFront : ∀ before contract, FoldVisits (readRequest env) start front before contract →
      FoldVisits (readRequest env) start (requestContracts fork) before contract := by
    rintro before contract ⟨pre, post, e, run⟩
    exact ⟨pre, post ++ { requestType := c.type, address := c.entry.address } :: back,
      by rw [split, e]; simp, run⟩
  have vBack : ∀ before contract, FoldVisits (readRequest env) mid' back before contract →
      FoldVisits (readRequest env) start (requestContracts fork) before contract := by
    rintro before contract ⟨pre, post, e, run⟩
    refine ⟨front ++ { requestType := c.type, address := c.entry.address } :: pre, post,
      by rw [split, e]; simp, ?_⟩
    rw [List.foldlM_append, hFront]
    change (List.foldlM (readRequest env) mid (_ :: pre)) = _
    rw [List.foldlM_cons, hOurs]
    exact run
  obtain ⟨good1, -⟩ := others_keep facts hFront
    (fun r mem => away r (List.mem_append_left _ mem)) (fun b r v => fair b r (vFront b r v)) good
  obtain ⟨apart, checks⟩ := fair mid _ ⟨front, back, split, hFront⟩
  obtain ⟨excess, range⟩ := checks.2 rfl
  let read := storageOf (.ofBlock mid.body.blockState) c.entry.address
  have range : (read 3).toNat < 2 ^ 250 := range
  have prefix_ : L <+: queuedRecords c.record read := good1.2
  -- A record waits, so the head is below the tail.
  have order : (read 2).toNat ≤ (read 3).toNat := by
    refine Nat.le_of_not_lt fun past => nonempty ?_
    have none : queuedRecords c.record read = [] := by
      rw [queuedRecords, Nat.sub_eq_zero_of_le (Nat.le_of_lt past), List.range_zero, List.map_nil]
    rw [none] at prefix_
    exact List.prefix_nil.mp prefix_
  have code : (TransactionState.ofBlock mid.body.blockState).getAccountCode c.entry.address =
      .ok c.code := by
    unfold TransactionState.getAccountCode
    rw [good1.1.1]
    exact good1.1.2
  obtain ⟨out, ran, -, bytes, writes⟩ := facts.dequeue active code ⟨order, excess⟩
  obtain ⟨called, hOut, hJoin, lists⟩ := readRequest_eq_ok hOurs
  cases Except.ok.inj ((checkedSystemCall_ok hOut).2.1.symm.trans ran)
  -- After the call, the queue is the suffix past the records that the call returns.
  have fit : firstSlot D (read 3).toNat ≤ 2 ^ 256 := by
    have := Nat.mul_le_mul_left (read 3).toNat facts.walked.few
    unfold firstSlot
    omega
  have after : GoodAt c.entry.address c.code (Front c.record (L.drop c.maxPerBlock))
      (.ofBlock mid'.body.blockState) := by
    refine goodAt_joinCall ⟨holds_of_writes writes good1.1, ?_⟩ hJoin
    have store : words (out.postState.getStorage c.entry.address) =
        afterDequeue c.maxPerBlock c.targetPerBlock read := funext writes.1
    unfold Front
    rw [store, queuedRecords_afterDequeue _ _ facts.reads fit]
    obtain ⟨t, e⟩ := prefix_
    rw [← e, List.drop_append]
    exact List.prefix_append _ _
  obtain ⟨last_, more, grown⟩ := others_keep facts hBack
    (fun r mem => away r (List.mem_append_right _ mem)) (fun b r v => fair b r (vBack b r v)) after
  refine ⟨read, prefix_, fun x mem => ?_, last_⟩
  rw [grown, lists]
  refine List.mem_append_left _ (List.mem_append_right _ ?_)
  change x ∈ requestList c.type out.returnData
  rw [bytes]
  exact mem

variable {chain : BlockChain} {block : Block fork Transaction}

/-- A block returns the oldest records of the queue and moves the front past them. -/
private theorem body_serves (facts : QueueFacts c D size n long marks)
    -- The block meets the conditions for `c`.
    (adm : QueueBlock c chain fork block) {hashes : List Hash32}
    -- The chain gives the recent hashes.
    (hh : recentHashes chain.recent = .ok hashes) {output : BlockOutput fork}
    -- The body of the block runs to `output`.
    (h : applyBody chain.config (blockEnvironment chain.config hashes block.header) block
      (blockStart chain.state) = .ok output)
    {L : List ByteArray}
    -- Some records wait.
    (nonempty : L ≠ [])
    -- The records `L` are at the front before the block.
    (good : GoodAt c.entry.address c.code (Front c.record L) (.ofBlock (blockStart chain.state))) :
    -- Some storage at the call to `c` has them at the front,
    ∃ read : U256 → U256, L <+: queuedRecords c.record read ∧
      -- the requests of the block list the records that the call returns,
      (∀ x ∈ requestList c.type (dequeued c.maxPerBlock c.record read), x ∈ output.requests) ∧
      -- and the records past the cap are at the front after the block.
      GoodAt c.entry.address c.code (Front c.record (L.drop c.maxPerBlock))
        (.ofBlock output.block) := by
  have dencun : .dencun ≤ fork := Nat.le_trans (by decide) adm.active
  have paris : .paris ≤ fork := Nat.le_trans (by decide) adm.active
  have apart := adm.apart hashes hh
  have checks := adm.checks hashes hh
  obtain ⟨run, rfl⟩ := applyBody_steps h
  have transaction : ∀ {K b included t out},
      processTransaction (blockEnvironment chain.config hashes block.header) b included t =
        .ok out →
      TransactionApart c.code (blockEnvironment chain.config hashes block.header) b included t
        out →
      TransactionAllAtFork (fun _ => OrdinaryQueueFrame c.entry.address)
        (blockEnvironment chain.config hashes block.header) b included t out →
      GoodAt c.entry.address c.code (Front c.record K) (.ofBlock b) →
      GoodAt c.entry.address c.code (Front c.record K) out.state :=
    fun htx ha only good => goodAt_processTransaction_of_all facts.hyp
      (fun _ => framesKeep facts.walked facts.reads _)
      (fun _ => framesKeep facts.walked facts.reads _) dencun htx ha only good
  -- From Paris the DAO transfer changes nothing.
  have dao := daoTransfer_of_paris_le (config := chain.config) (number := block.header.number)
    (start := blockStart chain.state) paris
  have same : run.transferred = blockStart chain.state :=
    Except.ok.inj (run.transferredOk.symm.trans dao)
  -- The opening calls go to other contracts.
  have h₁ : GoodAt c.entry.address c.code (Front c.record L)
      (.ofBlock run.started.blockState) := by
    have opening := run.startedOk
    rw [same] at opening
    obtain ⟨mid, hFirst, -, hSecond, -⟩ := startSystemCalls_eq_ok opening
    obtain ⟨hBeaconApart, hHistoryApart, -⟩ := apart _ dao
    obtain ⟨hBeacon, hHistory, -⟩ := checks _ dao
    obtain ⟨out, hOut, hJoin⟩ := hFirst dencun
    have hmid := goodAt_joinCall (call_keeps facts hOut (hBeaconApart dencun)
      ((hBeacon dencun).1 facts.notBeacon) good) hJoin
    obtain ⟨out', hOut', hJoin'⟩ := hSecond adm.active
    exact goodAt_joinCall (call_keeps facts hOut'
      (hHistoryApart mid (fun _ => ⟨out, hOut, hJoin⟩) (fun no => absurd dencun no) adm.active)
      (hHistory mid (fun _ => ⟨out, hOut, hJoin⟩) (fun no => absurd dencun no) adm.active) hmid)
      hJoin'
  have h₃ := run.goodAt_withdrawn facts.hyp apart checks transaction h₁
  -- The request calls.
  obtain ⟨-, hRequestApart⟩ := (apart run.transferred run.transferredOk).2.2 run.started
    run.startedOk
  obtain ⟨-, hRequest⟩ := (checks run.transferred run.transferredOk).2.2 run.started run.startedOk
  obtain ⟨deposits, read, -, hRead, hResult⟩ := (blockRequests_eq_ok run.requestedOk).2 adm.active
  obtain ⟨storage, prefix_, serves, kept⟩ := requests_serve facts adm.active nonempty hRead
    (fun b r v => ⟨hRequestApart run.txs run.withdrawn run.txsOk run.withdrawnOk
      run.withdrawnBefore adm.active b r v, hRequest run.txs run.withdrawn run.txsOk
      run.withdrawnOk run.withdrawnBefore adm.active b r v⟩) h₃
  obtain ⟨body, rows⟩ := RequestsOutput.mk.inj hResult
  refine ⟨storage, prefix_, fun x mem => ?_, ?_⟩
  · change x ∈ run.requests
    rw [rows]
    exact List.mem_append_right _ (serves x mem)
  · change GoodAt _ _ _ (.ofBlock run.rewarded)
    refine goodAt_runAsTransaction (fun _ _ => keepsAt_payRewards facts.hyp) run.rewardedOk ?_
    rw [body]
    exact kept

end


/-! ## The turn of a record -/

/-- The concatenation of records of one size has record `i` after the first `i` records. -/
private theorem foldl_split {size : Nat} :
    ∀ {xs : List ByteArray} {i : Nat} {R : ByteArray}, (∀ x ∈ xs, x.size = size) →
      xs[i]? = some R →
      ∃ front back, xs.foldl (· ++ ·) .empty = front ++ R ++ back ∧
        front = (xs.take i).foldl (· ++ ·) .empty ∧ front.size = size * i := by
  have shift : ∀ (xs : List ByteArray) (acc : ByteArray),
      xs.foldl (· ++ ·) acc = acc ++ xs.foldl (· ++ ·) .empty := by
    intro xs
    induction xs with
    | nil => intro acc; exact ByteArray.append_empty.symm
    | cons y ys ih =>
      intro acc
      rw [List.foldl_cons, List.foldl_cons, ih, ih (ByteArray.empty ++ y), ByteArray.empty_append,
        ByteArray.append_assoc]
  intro xs
  induction xs with
  | nil => intro _ _ _ no; cases no
  | cons y ys ih =>
    intro i R sizes at_
    rw [List.foldl_cons, shift, ByteArray.empty_append]
    cases i with
    | zero =>
      cases at_
      exact ⟨.empty, ys.foldl (· ++ ·) .empty, by rw [ByteArray.empty_append], rfl, rfl⟩
    | succ i =>
      obtain ⟨front, back, eq, taken, len⟩ :=
        ih (fun x mem => sizes x (List.mem_cons_of_mem _ mem)) at_
      refine ⟨y ++ front, back, by rw [eq]; simp only [ByteArray.append_assoc], ?_, ?_⟩
      · rw [List.take_succ_cons, List.foldl_cons, shift, ByteArray.empty_append, taken]
      · rw [ByteArray.size_append, len, sizes y List.mem_cons_self, Nat.mul_succ, Nat.add_comm]

section

variable {c : QueueContract} {D size n long : Nat} {marks : Marks}

/-- A record at a place in the records at the front comes out at its turn. -/
private theorem chain_serves (facts : QueueFacts c D size n long marks) :
    -- For every run of blocks from a chain,
    ∀ {chain last : BlockChain} {blocks : List ((fork : Fork) × Block fork Transaction)},
      -- The blocks run the chain from `chain` to `last`, and each meets the conditions.
      ChainRunTo chain blocks last → ChainRunTo.Admissible (QueueBlock c) chain blocks →
      ∀ {L : List ByteArray} {p : Nat} {R : ByteArray},
        -- The records `L` are at the front before the run.
        GoodAt c.entry.address c.code (Front c.record L) (.ofBlock (blockStart chain.state)) →
        -- Record `R` is at place `p`, and the run reaches the block of its turn.
        L[p]? = some R → p / c.maxPerBlock < blocks.length →
        -- The run splits at the block of the turn, whose index is the place over the cap.
        ∃ earlier fork block later mid hashes output,
          blocks = earlier ++ ⟨fork, block⟩ :: later ∧ earlier.length = p / c.maxPerBlock ∧
          -- The blocks before it run the chain to `mid`, which gives the recent hashes.
          ChainRunTo chain earlier mid ∧ recentHashes mid.recent = .ok hashes ∧
          -- The body of that block runs from the state of `mid` to `output`.
          applyBody mid.config (blockEnvironment mid.config hashes block.header) block
            (blockStart mid.state) = .ok output ∧
          -- Its requests hold a request list of `c` with `R` after `front`.
          ∃ front back, ByteArray.mk #[c.type.toByte] ++ (front ++ R ++ back) ∈ output.requests ∧
            -- `front` joins the records of `L` ahead of `R` in that block.
            front = ((L.drop (p / c.maxPerBlock * c.maxPerBlock)).take (p % c.maxPerBlock)).foldl
              (· ++ ·) .empty ∧
            -- They are the place modulo the cap, each of `size` bytes.
            front.size = size * (p % c.maxPerBlock) := by
  intro chain last blocks run
  induction run with
  | nil => intro _ _ _ _ _ _ no; exact absurd no (Nat.not_lt_zero _)
  | @cons chain last fork block post rest checkSeal transition _ ih =>
    intro allowed L p R good at_ enough
    obtain ⟨-, -, hashes, output, _, hh, hb, -, -, rfl⟩ := stateTransition_eq_ok transition
    have nonempty : L ≠ [] := by
      rintro rfl
      cases at_
    obtain ⟨read, prefix_, serves, kept⟩ :=
      body_serves facts allowed.head hh hb nonempty good
    have some_ := facts.some_
    by_cases now : p < c.maxPerBlock
    · -- The record is among the oldest records that the block takes.
      have within : p < L.length := (List.getElem?_eq_some_iff.mp at_).1
      have there : (queuedRecords c.record read)[p]? = some R := by
        obtain ⟨t, e⟩ := prefix_
        rw [← e, List.getElem?_append_left within]
        exact at_
      have taken : ((queuedRecords c.record read).take c.maxPerBlock)[p]? = some R := by
        rw [List.getElem?_take_of_lt now]
        exact there
      have sizes : ∀ x ∈ queuedRecords c.record read, x.size = size := by
        intro x mem
        obtain ⟨_, -, rfl⟩ := List.mem_map.mp mem
        exact facts.recordSize _ _
      obtain ⟨front, back, eq, ahead, len⟩ :=
        foldl_split (fun x mem => sizes x (List.mem_of_mem_take mem)) taken
      have data : dequeued c.maxPerBlock c.record read = front ++ R ++ back :=
        (dequeued_eq_take_queuedRecords _).trans eq
      have nonzero : (front ++ R ++ back).size ≠ 0 := by
        have := sizes R (List.mem_of_getElem? there)
        simp only [ByteArray.size_append]
        have := facts.positive
        omega
      refine ⟨[], fork, block, rest, chain, hashes, output, rfl, (Nat.div_eq_of_lt now).symm,
        .nil _, hh, hb, front, back, serves _ ?_, ?_, by rw [Nat.mod_eq_of_lt now]; exact len⟩
      · rw [data, requestList]
        simp only [nonzero, ↓reduceIte, List.mem_singleton]
      · obtain ⟨t, e⟩ := prefix_
        rw [ahead, Nat.div_eq_of_lt now, Nat.zero_mul, List.drop_zero, Nat.mod_eq_of_lt now,
          List.take_take, Nat.min_eq_left now.le, ← e, List.take_append_of_le_length within.le]
    · -- The block takes the records ahead, and the record moves up by that many.
      have later := Nat.le_of_not_lt now
      have at' : (L.drop c.maxPerBlock)[p - c.maxPerBlock]? = some R := by
        rw [List.getElem?_drop, Nat.add_sub_cancel' later]
        exact at_
      have less : p / c.maxPerBlock = (p - c.maxPerBlock) / c.maxPerBlock + 1 :=
        Nat.div_eq_sub_div some_ later
      have inside : (p - c.maxPerBlock) / c.maxPerBlock < rest.length := by
        have : p / c.maxPerBlock < rest.length + 1 := enough
        omega
      obtain ⟨earlier, f, b, tail, mid, hashes', output', split, len, reach, recent, ran, front,
        back, mem, ahead, place⟩ :=
        ih (allowed.tail transition) (goodAt_applyChanges kept) at' inside
      refine ⟨⟨fork, block⟩ :: earlier, f, b, tail, mid, hashes', output', by rw [split]; rfl,
        by rw [List.length_cons, len, less], .cons checkSeal transition reach, recent, ran, front,
        back, mem, ?_, by rw [Nat.mod_eq_sub_mod later]; exact place⟩
      rw [ahead, List.drop_drop, less, Nat.succ_mul, Nat.add_comm _ c.maxPerBlock,
        ← Nat.mod_eq_sub_mod later]

end

/-! ## The two request contracts -/

private def withdrawals : Marks := .leaf [
  { pc := 77, stack := [.any, .any, .any, .any, .num 0x11] },
  { pc := 104, stack := [.any, .any, .any, .any, .num 0x11] },
  { pc := 136, stack := [.any] },
  { pc := 500, stack := [] },
  { pc := 500, stack := [.any] },
  { pc := 500, stack := [.any, .num 0x11] }]

private def consolidations : Marks := .leaf [
  { pc := 77, stack := [.any, .any, .any, .any, .num 0x11] },
  { pc := 104, stack := [.any, .any, .any, .any, .num 0x11] },
  { pc := 136, stack := [.any] },
  { pc := 410, stack := [] },
  { pc := 410, stack := [.any] },
  { pc := 410, stack := [.any, .num 0x11] }]

private theorem walk_withdrawals : once (fun n =>
    (({ pc := 0, stack := [] } : Spot) :: withdrawals.toList).all fun m =>
      walk 3 n 504 withdrawals 400 m)
    WithdrawalRequests.CODE_NUMBER = true := by
  decide +kernel

private theorem walk_consolidations : once (fun n =>
    (({ pc := 0, stack := [] } : Spot) :: consolidations.toList).all fun m =>
      walk 4 n 414 consolidations 400 m)
    ConsolidationRequests.CODE_NUMBER = true := by
  decide +kernel

-- The code hash and the empty code hash differ in their first byte, which the kernel computes.
private theorem codeHyp_withdrawal : CodeHyp WithdrawalRequests.CODE where
  hash_ne h := by
    have := congrArg (fun v : Vector UInt8 32 => v[0]) h
    revert this
    decide +kernel
  noDelegate := WithdrawalRequests.delegatedAddress_CODE

-- The code hash and the empty code hash differ in their first byte, which the kernel computes.
private theorem codeHyp_consolidation : CodeHyp ConsolidationRequests.CODE where
  hash_ne h := by
    have := congrArg (fun v : Vector UInt8 32 => v[0]) h
    revert this
    decide +kernel
  noDelegate := ConsolidationRequests.delegatedAddress_CODE

open WithdrawalRequests (WITHDRAWAL_REQUEST) in
private theorem facts_withdrawal :
    QueueFacts WITHDRAWAL_REQUEST 3 76 WithdrawalRequests.CODE_NUMBER 504 withdrawals where
  walked :=
    have reads := List.all_eq_true.mp ((once_eq _ _).symm.trans walk_withdrawals)
    { few := by decide
      code := rfl
      all := fun m mem => ⟨400, reads m (List.mem_cons_of_mem _ mem)⟩
      first := ⟨400, reads _ List.mem_cons_self⟩ }
  hyp := codeHyp_withdrawal
  reads := WithdrawalRequests.reads_record
  recordSize := WithdrawalRequests.size_record
  positive := by decide
  some_ := by decide
  notBeacon := by decide
  notHistory := by decide
  dequeue active code bounded := WithdrawalRequests.systemCall_dequeue active code bounded
  listed active := by
    refine ⟨[], _, by rw [requestContracts_of_pectra active]; rfl, fun r mem => ?_⟩
    simp only [List.nil_append, List.mem_cons] at mem
    rcases mem with rfl | mem
    · decide
    · split at mem <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl <;> decide

open ConsolidationRequests (CONSOLIDATION_REQUEST) in
private theorem facts_consolidation :
    QueueFacts CONSOLIDATION_REQUEST 4 116 ConsolidationRequests.CODE_NUMBER 414
      consolidations where
  walked :=
    have reads := List.all_eq_true.mp ((once_eq _ _).symm.trans walk_consolidations)
    { few := by decide
      code := rfl
      all := fun m mem => ⟨400, reads m (List.mem_cons_of_mem _ mem)⟩
      first := ⟨400, reads _ List.mem_cons_self⟩ }
  hyp := codeHyp_consolidation
  reads := ConsolidationRequests.reads_record
  recordSize := ConsolidationRequests.size_record
  positive := by decide
  some_ := by decide
  notBeacon := by decide
  notHistory := by decide
  dequeue active code bounded := ConsolidationRequests.systemCall_dequeue active code bounded
  listed active := by
    refine ⟨[{ requestType := .withdrawal, address := WITHDRAWAL_REQUEST_PREDEPLOY_ADDRESS }], _,
      by rw [requestContracts_of_pectra active]; rfl, fun r mem => ?_⟩
    simp only [List.singleton_append, List.mem_cons] at mem
    rcases mem with rfl | mem
    · decide
    · split at mem <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl <;> decide

open WithdrawalRequests (WITHDRAWAL_REQUEST)
open ConsolidationRequests (CONSOLIDATION_REQUEST)

/-- A queued EIP-7002 or EIP-7251 request comes out at its turn, at its place in the line. -/
public theorem request_served_at_block
    {chain last : BlockChain} {blocks : List ((fork : Fork) × Block fork Transaction)}
    {queue : QueueContract} {position : Nat} {record : ByteArray}
    -- The blocks run the chain from `chain` to `last`.
    (run : ChainRunTo chain blocks last)
    -- The contract is the queue of EIP-7002 or that of EIP-7251.
    (kind : queue = WITHDRAWAL_REQUEST ∨ queue = CONSOLIDATION_REQUEST)
    -- Each block of the run meets the conditions for this queue.
    (allowed : ChainRunTo.Admissible (QueueBlock queue) chain blocks)
    -- Before the run, the account at the address of the queue holds its code.
    (installed : HoldsCode queue.entry.address queue.code (.ofBlock (blockStart chain.state)))
    -- The request `record` waits with `position` requests ahead of it.
    (queued : (queuedRecords queue.record
      (storageOf (.ofBlock (blockStart chain.state)) queue.entry.address))[position]? =
        some record)
    -- The run reaches the block of its turn.
    (enough : position / queue.maxPerBlock < blocks.length) :
    -- The run splits at the block of the turn, whose index is the position over the cap.
    ∃ earlier fork block later mid hashes output,
      blocks = earlier ++ ⟨fork, block⟩ :: later ∧ earlier.length = position / queue.maxPerBlock ∧
      -- The blocks before it run the chain to `mid`, which gives the recent hashes.
      ChainRunTo chain earlier mid ∧ recentHashes mid.recent = .ok hashes ∧
      -- The body of that block runs from the state of `mid` to `output`.
      applyBody mid.config (blockEnvironment mid.config hashes block.header) block
        (blockStart mid.state) = .ok output ∧
      -- Its requests hold a request list of the queue with the record after `front`.
      ∃ front back, ByteArray.mk #[queue.type.toByte] ++ (front ++ record ++ back) ∈
          output.requests ∧
        -- `front` joins the requests ahead of the record in that block.
        front = (((queuedRecords queue.record
          (storageOf (.ofBlock (blockStart chain.state)) queue.entry.address)).drop
            (position / queue.maxPerBlock * queue.maxPerBlock)).take
              (position % queue.maxPerBlock)).foldl (· ++ ·) .empty ∧
        -- They are the position modulo the cap, each of the size of the record.
        front.size = record.size * (position % queue.maxPerBlock) := by
  obtain ⟨D, size, n, long, marks, facts⟩ :
      ∃ D size n long marks, QueueFacts queue D size n long marks := by
    rcases kind with rfl | rfl
    · exact ⟨_, _, _, _, _, facts_withdrawal⟩
    · exact ⟨_, _, _, _, _, facts_consolidation⟩
  obtain ⟨k, -, hk⟩ := List.mem_map.mp (List.mem_of_getElem? queued)
  have sized : record.size = size := hk ▸ facts.recordSize _ _
  rw [sized]
  exact chain_serves facts run allowed ⟨installed, List.prefix_refl _⟩ queued enough

end EthLib.Execution.Blocks.RequestQueue
