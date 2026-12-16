module

public import EthLib.Execution.Proofs.Evm.Logic.Fault
public import EthLib.Execution.Proofs.Evm.OpTables

/-!
# Proofs: frames that halt on a short stack or a bad immediate byte

A stack too short for its opcode halts the frame exceptionally, for every opcode at every fork.

So does an immediate byte of DUPN, SWAPN or EXCHANGE that encodes no depth or pair.

The tables of the opcodes give both facts, and the halt tactic applies both rules.
-/

@[expose] public section

namespace EthLib.Execution.Evm.Logic

open EthLib.Base (Fork U256)

variable {fork : Fork} {code : ByteArray} {message : Message fork} {pc : Nat} {stack : List U256}
  {memory : ByteArray} {gas : Nat} {state : State.TransactionState} {substate : Substate}
  {returnData : ByteArray}

/-- A frame halts with some error when its step fails from each frame with its code, pc and stack.

The error does not abort, so the frame halts exceptionally.

The step is monotone in gas, since it also fails from the frame with less gas. -/
theorem At.faultG_of_fails
    (fails : ∀ evm : Evm fork Nat, evm.code = code → evm.pc = pc → evm.stack.val = stack →
      ∃ e, e.aborts = false ∧ step fork evm = .error e) :
    SpecG fork (At code message pc stack memory gas state substate returnData)
      (fun evm => ∃ e, e.aborts = false ∧ Faulted e state substate evm) := by
  apply Triple.of_step
  intro evm hat
  obtain ⟨hcode, -, -, hpc, hst, -, -, hrun, -, -, hs, hss, -⟩ := hat
  obtain ⟨e, he, hstep⟩ := fails evm hcode hpc hst
  refine ⟨_, ⟨Step.halt hrun hstep he, ?_⟩, rfl, e, he, rfl, rfl, rfl, rfl, hs, hss⟩
  -- The frame with less gas has the same code, pc and stack, so its step fails too.
  rintro k low rfl
  obtain ⟨e', -, hlow⟩ := fails low hcode hpc hst
  exact .inl (.inl ⟨e', hlow⟩)

/-- A stack with fewer words than the opcode takes halts the frame exceptionally.

The opcode takes `takes` words, by its tables and its immediate byte.

The error is the first check of the instruction that fails, such as its gas, so it stays unnamed.

The step is monotone in gas, since it fails with any gas. -/
theorem stack_shortG {byte : UInt8} {op : Op} {takes leaves : Nat} (hlt : pc < code.size)
    (hbyte : code[pc] = byte) (hop : Op.ofByte fork byte = some op)
    (hwords : op.stackWords (immediateByte code pc) = some (takes, leaves))
    (hlen : stack.length < takes) :
    SpecG fork (At code message pc stack memory gas state substate returnData)
      (fun evm => ∃ e, e.aborts = false ∧ Faulted e state substate evm) :=
  At.faultG_of_fails fun evm hcode hpc hst => by
    subst hcode hpc
    exact step_eq_error_of_length_lt hlt (by rw [hbyte]; exact hop) hwords (by rw [hst]; exact hlen)

/-- A stack with fewer words than the opcode takes halts the frame exceptionally. -/
theorem stack_short {byte : UInt8} {op : Op} {takes leaves : Nat} (hlt : pc < code.size)
    (hbyte : code[pc] = byte) (hop : Op.ofByte fork byte = some op)
    (hwords : op.stackWords (immediateByte code pc) = some (takes, leaves))
    (hlen : stack.length < takes) :
    Spec fork (At code message pc stack memory gas state substate returnData)
      (fun evm => ∃ e, e.aborts = false ∧ Faulted e state substate evm) :=
  (stack_shortG hlt hbyte hop hwords hlen).toSpec

/-- An immediate byte that encodes no words for the opcode halts the frame exceptionally.

Only DUPN, SWAPN and EXCHANGE read their words from the immediate byte, from Glamsterdam.

The step is monotone in gas, since it fails with any gas. -/
theorem immediate_invalidG {byte : UInt8} {op : Op} (hlt : pc < code.size)
    (hbyte : code[pc] = byte) (hop : Op.ofByte fork byte = some op)
    (hwords : op.stackWords (immediateByte code pc) = none) :
    SpecG fork (At code message pc stack memory gas state substate returnData)
      (fun evm => ∃ e, e.aborts = false ∧ Faulted e state substate evm) :=
  At.faultG_of_fails fun evm hcode hpc _ => by
    subst hcode hpc
    exact step_eq_error_of_stackWords_eq_none hlt (by rw [hbyte]; exact hop) hwords

/-- An immediate byte that encodes no words for the opcode halts the frame exceptionally. -/
theorem immediate_invalid {byte : UInt8} {op : Op} (hlt : pc < code.size)
    (hbyte : code[pc] = byte) (hop : Op.ofByte fork byte = some op)
    (hwords : op.stackWords (immediateByte code pc) = none) :
    Spec fork (At code message pc stack memory gas state substate returnData)
      (fun evm => ∃ e, e.aborts = false ∧ Faulted e state substate evm) :=
  (immediate_invalidG hlt hbyte hop hwords).toSpec

open Lean.Parser.Tactic

-- The halt tactic also tries these cases, besides those of the other halt rules.
macro_rules
  | `(tactic| evm_fault [$ls,*]) => `(tactic| first
      | (refine' stack_short ?lt ?op ?dec ?words ?len
         case lt => evm_code [$ls,*]
         case op => evm_code [$ls,*]
         case dec => refine ofByte_of_decode rfl ?_; evm_fork
         case words => evm_immediate [$ls,*]
         -- The words of DUPN, SWAPN and EXCHANGE come from the byte, so they are evaluated here.
         case len => ((try simp only [List.length_cons, List.length_nil, UInt8.reduceToNat,
           Nat.reduceAdd, Nat.reduceMod, Nat.reduceDiv, Nat.reduceXor]) <;> evm_omega))
      | (refine' immediate_invalid ?lt ?op ?dec ?words
         case lt => evm_code [$ls,*]
         case op => evm_code [$ls,*]
         case dec => refine ofByte_of_decode rfl ?_; evm_fork
         case words => evm_immediate [$ls,*])
      | fail "no rule of an exceptional halt applies to the opcode at the program counter")

end EthLib.Execution.Evm.Logic
