module

public import EthLib.Execution.Proofs.Evm.Logic.GasMono
public import EthLib.Execution.Proofs.Evm.Instructions.MemoryData
public import EthLib.Execution.Proofs.Evm.Instructions.ControlFlow
public import EthLib.Execution.Proofs.Evm.Instructions.Storage
public import EthLib.Execution.Proofs.Evm.Instructions.Return
public import EthLib.Execution.Proofs.Evm.Instructions.EnvironmentData
public import EthLib.Execution.Proofs.Evm.Instructions.LogData
public import EthLib.Execution.Proofs.Evm.Instructions.AccountData

/-!
# Proofs: instructions that are monotone in gas

Each instruction here is monotone in gas.

On a frame with less gas it fails, or it gives the same frame with the same less gas.

Its failure is an error, or a halt with an error.

The rules of the opcodes over the steps from frames that are monotone in gas rest on these facts.

The facts here are for the meter of one counter of gas, the meter of every fork before Glamsterdam.

At a later fork they hold of that meter, not of the meter of the fork.
-/

@[expose] public section

namespace EthLib.Execution.Evm.Logic

open EthLib.Base (Address Bytes32 Fork U256)
open GasCosts

variable {fork : Fork}

/-- A charge of `cost` from `gas`, then `F` of the gas left, fails or follows with `k` more gas.

`F` must give its frame with `k` more gas when its argument has `k` more. -/
theorem follows_map_charge {k gas cost : Nat} {F : Nat → Evm fork Nat}
    (hF : ∀ g, F (g + k) = addGas k (F g)) :
    Follows k ((GasMeter.charge gas cost).map F) ((GasMeter.charge (gas + k) cost).map F) := by
  simp only [GasMeter.charge]
  by_cases h : gas < cost
  · exact .inl (.inl ⟨.outOfGas, by simp [h, Except.map]⟩)
  · have h' : ¬gas + k < cost := by omega
    refine .inr ⟨F (gas - cost), by simp [h, Except.map], ?_⟩
    simp only [h', ↓reduceIte, Except.map]
    rw [show gas + k - cost = (gas - cost) + k by omega, hF]

/-- A charge of gas keeps the stack. -/
theorem stack_of_chargeGas {evm after : Evm fork Nat} {cost : Nat}
    (h : chargeGas evm cost = .ok after) : after.stack = evm.stack := by
  rw [(chargeGas_eq_ok_iff.mp h).2]

/-- A push on a full stack fails. -/
theorem pushWord_of_length_eq {evm : Evm fork Nat} (h : evm.stack.val.length = STACK_LIMIT)
    (x : U256) : pushWord evm x = .error .stackOverflow := by
  simp [pushWord, Stack.push, h, bind, Except.bind]

/-- A step that fails when its charge fails, and fails after each charge that passes, fails. -/
private theorem fails_of_charge {run : Evm fork Nat → Except EvmError (Evm fork Nat)}
    {evm : Evm fork Nat} {cost : Nat}
    (hfail : ∀ {e}, GasMeter.charge evm.gas cost = .error e → run evm = .error e) {e : EvmError}
    (h : ∀ g, GasMeter.charge evm.gas cost = .ok g → run evm = .error e) :
    ∃ e', run evm = .error e' := by
  rcases hc : GasMeter.charge evm.gas cost with e' | g
  · exact ⟨e', hfail hc⟩
  · exact ⟨e, h g hc⟩

/-- A two-operand instruction of the stack is monotone in gas. -/
theorem runMono_binaryOp (cost : Nat) (f : U256 → U256 → U256) :
    RunMono (fork := fork) (binaryOp cost f) := by
  intro evm k
  rcases hs : evm.stack with ⟨_ | ⟨x, _ | ⟨y, rest⟩⟩, hp⟩
  · refine .inl (.inl ⟨.stackUnderflow, ?_⟩)
    simp [binaryOp, popWord, Stack.pop, hs, bind, Except.bind]
  · refine .inl (.inl ⟨.stackUnderflow, ?_⟩)
    simp [binaryOp, popWord, Stack.pop, hs, bind, Except.bind, pure, Except.pure]
  · have h : evm.stack.val = x :: y :: rest := by rw [hs]
    rw [binaryOp_cons h, binaryOp_cons (evm := addGas k evm) h]
    exact follows_map_charge fun _ => rfl

/-- A one-operand instruction of the stack is monotone in gas. -/
theorem runMono_unaryOp (cost : Nat) (f : U256 → U256) :
    RunMono (fork := fork) (unaryOp cost f) := by
  intro evm k
  rcases hs : evm.stack with ⟨_ | ⟨x, rest⟩, hp⟩
  · refine .inl (.inl ⟨.stackUnderflow, ?_⟩)
    simp [unaryOp, popWord, Stack.pop, hs, bind, Except.bind]
  · have h : evm.stack.val = x :: rest := by rw [hs]
    rw [unaryOp_cons h, unaryOp_cons (evm := addGas k evm) h]
    exact follows_map_charge fun _ => rfl

/-- A three-operand instruction of the stack is monotone in gas. -/
theorem runMono_ternaryOp (cost : Nat) (f : U256 → U256 → U256 → U256) :
    RunMono (fork := fork) (ternaryOp cost f) := by
  intro evm k
  rcases hs : evm.stack with ⟨_ | ⟨x, _ | ⟨y, _ | ⟨z, rest⟩⟩⟩, hp⟩
  · refine .inl (.inl ⟨.stackUnderflow, ?_⟩)
    simp [ternaryOp, popWord, Stack.pop, hs, bind, Except.bind]
  · refine .inl (.inl ⟨.stackUnderflow, ?_⟩)
    simp [ternaryOp, popWord, Stack.pop, hs, bind, Except.bind, pure, Except.pure]
  · refine .inl (.inl ⟨.stackUnderflow, ?_⟩)
    simp [ternaryOp, popWord, Stack.pop, hs, bind, Except.bind, pure, Except.pure]
  · have h : evm.stack.val = x :: y :: z :: rest := by rw [hs]
    rw [ternaryOp_cons h, ternaryOp_cons (evm := addGas k evm) h]
    exact follows_map_charge fun _ => rfl

/-- CALLDATALOAD is monotone in gas. -/
theorem runMono_calldataload : RunMono (fork := fork) calldataloadStep := by
  intro evm k
  rcases hs : evm.stack with ⟨_ | ⟨x, rest⟩, hp⟩
  · refine .inl (.inl ⟨.stackUnderflow, ?_⟩)
    simp [calldataloadStep, popWord, Stack.pop, hs, bind, Except.bind]
  · have h : evm.stack.val = x :: rest := by rw [hs]
    rw [calldataloadStep_cons h, calldataloadStep_cons (evm := addGas k evm) h]
    exact follows_map_charge fun _ => rfl

/-- MSTORE is monotone in gas. -/
theorem runMono_mstore : RunMono (fork := fork) mstoreStep := by
  intro evm k
  rcases hs : evm.stack with ⟨_ | ⟨x, _ | ⟨y, rest⟩⟩, hp⟩
  · refine .inl (.inl ⟨.stackUnderflow, ?_⟩)
    simp [mstoreStep, popWord, Stack.pop, hs, bind, Except.bind]
  · refine .inl (.inl ⟨.stackUnderflow, ?_⟩)
    simp [mstoreStep, popWord, Stack.pop, hs, bind, Except.bind, pure, Except.pure]
  · have h : evm.stack.val = x :: y :: rest := by rw [hs]
    rw [mstoreStep_cons h, mstoreStep_cons (evm := addGas k evm) h]
    exact follows_map_charge fun _ => rfl

/-- MLOAD is monotone in gas. -/
theorem runMono_mload : RunMono (fork := fork) mloadStep := by
  intro evm k
  rcases hs : evm.stack with ⟨_ | ⟨x, rest⟩, hp⟩
  · refine .inl (.inl ⟨.stackUnderflow, ?_⟩)
    simp [mloadStep, popWord, Stack.pop, hs, bind, Except.bind]
  · have h : evm.stack.val = x :: rest := by rw [hs]
    rw [mloadStep_cons h, mloadStep_cons (evm := addGas k evm) h]
    exact follows_map_charge fun _ => rfl

/-- KECCAK256 is monotone in gas. -/
theorem runMono_keccak256 : RunMono (fork := fork) keccak256Step := by
  intro evm k
  rcases hs : evm.stack with ⟨_ | ⟨x, _ | ⟨y, rest⟩⟩, hp⟩
  · refine .inl (.inl ⟨.stackUnderflow, ?_⟩)
    simp [keccak256Step, popWord, Stack.pop, hs, bind, Except.bind]
  · refine .inl (.inl ⟨.stackUnderflow, ?_⟩)
    simp [keccak256Step, popWord, Stack.pop, hs, bind, Except.bind, pure, Except.pure]
  · have h : evm.stack.val = x :: y :: rest := by rw [hs]
    rw [keccak256Step_cons h, keccak256Step_cons (evm := addGas k evm) h]
    exact follows_map_charge fun _ => rfl

/-- RETURN is monotone in gas. -/
theorem runMono_return : RunMono (fork := fork) returnStep := by
  intro evm k
  rcases hs : evm.stack with ⟨_ | ⟨x, _ | ⟨y, rest⟩⟩, hp⟩
  · refine .inl (.inl ⟨.stackUnderflow, ?_⟩)
    simp [returnStep, haltWithOutput, popWord, Stack.pop, hs, bind, Except.bind]
  · refine .inl (.inl ⟨.stackUnderflow, ?_⟩)
    simp [returnStep, haltWithOutput, popWord, Stack.pop, hs, bind, Except.bind, pure,
      Except.pure]
  · have h : evm.stack.val = x :: y :: rest := by rw [hs]
    rw [returnStep_cons h, returnStep_cons (evm := addGas k evm) h]
    exact follows_map_charge fun _ => rfl

/-- REVERT is monotone in gas, since RETURN is.

It gives an error, or the frame of RETURN with the error of a revert. -/
theorem runMono_revert : RunMono (fork := fork) revertStep := by
  intro evm k
  rw [revertStep_eq, revertStep_eq]
  rcases runMono_return evm k with (⟨e, he⟩ | ⟨b, hb, stopped, -, empty⟩) | ⟨b, hb, hk⟩
  · exact .inl (.inl ⟨e, by rw [he]; rfl⟩)
  · exact .inl (.inr ⟨{ b with error := some .revert }, by rw [hb]; rfl, stopped, by simp, empty⟩)
  · exact .inr ⟨{ b with error := some .revert }, by rw [hb]; rfl, by rw [hk]; rfl⟩

/-- STOP is monotone in gas. -/
theorem runMono_stop : RunMono (fork := fork) stopStep := by
  intro evm k
  rw [stopStep_eq, stopStep_eq]
  exact .inr ⟨_, rfl, rfl⟩

/-- JUMPDEST is monotone in gas. -/
theorem runMono_jumpdest : RunMono (fork := fork) jumpdestStep := by
  intro evm k
  rw [jumpdestStep_eq, jumpdestStep_eq]
  exact follows_map_charge fun _ => rfl

/-- POP is monotone in gas. -/
theorem runMono_pop : RunMono (fork := fork) popStep := by
  intro evm k
  rcases hs : evm.stack with ⟨_ | ⟨x, rest⟩, hp⟩
  · refine .inl (.inl ⟨.stackUnderflow, ?_⟩)
    simp [popStep, popWord, Stack.pop, hs, bind, Except.bind]
  · have h : evm.stack.val = x :: rest := by rw [hs]
    rw [popStep_cons h, popStep_cons (evm := addGas k evm) h]
    exact follows_map_charge fun _ => rfl

/-- EXP is monotone in gas. -/
theorem runMono_exp : RunMono (fork := fork) (expStep fork) := by
  intro evm k
  rcases hs : evm.stack with ⟨_ | ⟨x, _ | ⟨y, rest⟩⟩, hp⟩
  · refine .inl (.inl ⟨.stackUnderflow, ?_⟩)
    simp [expStep, popWord, Stack.pop, hs, bind, Except.bind]
  · refine .inl (.inl ⟨.stackUnderflow, ?_⟩)
    simp [expStep, popWord, Stack.pop, hs, bind, Except.bind, pure, Except.pure]
  · have h : evm.stack.val = x :: y :: rest := by rw [hs]
    rw [expStep_of_cons h, expStep_of_cons (evm := addGas k evm) h]
    exact follows_map_charge fun _ => rfl

/-- An instruction that pushes a word of the frame follows its run with `k` more gas.

The word it reads must not depend on the gas of the frame. -/
theorem follows_readFrame (cost : Nat) (f : Evm fork Nat → U256) {evm : Evm fork Nat} {k : Nat}
    (hf : ∀ gas, f { evm with gas := gas } = f evm) :
    Follows k (readFrame cost f evm) (readFrame cost f (addGas k evm)) := by
  by_cases room : evm.stack.val.length < STACK_LIMIT
  · rw [readFrame_of_length_lt room, readFrame_of_length_lt (evm := addGas k evm) room]
    refine follows_map_charge fun g => ?_
    simp only [addGas, hf]
  · refine .inl (.inl ?_)
    simp only [readFrame, bind, Except.bind]
    split
    · exact ⟨_, rfl⟩
    · rename_i b hb
      rw [pushWord_of_length_eq (by rw [stack_of_chargeGas hb]; have := evm.stack.property; omega)]
      exact ⟨_, rfl⟩

/-- An instruction that pushes a word of the frame is monotone when the word ignores the gas. -/
theorem runMono_readFrame (cost : Nat) (f : Evm fork Nat → U256)
    (hf : ∀ (evm : Evm fork Nat) gas, f { evm with gas := gas } = f evm) :
    RunMono (readFrame cost f) :=
  fun evm _ => follows_readFrame cost f (hf evm)

/-- An instruction that pushes a number from the environment is monotone in gas.

The number must not depend on the gas of the frame. -/
theorem runMono_readNumber (cost : Nat) (f : Evm fork Nat → Nat)
    (hf : ∀ (evm : Evm fork Nat) gas, f { evm with gas := gas } = f evm) :
    RunMono (readNumber cost f) := by
  intro evm k
  have same : f (addGas k evm) = f evm := hf evm _
  simp only [readNumber, same]
  by_cases fits : f evm < 2 ^ 256
  · simp only [fits, ↓reduceIte]
    exact follows_readFrame cost _ fun _ => rfl
  -- A number that fits no word fails after the charge, with any gas.
  · simp only [fits, ↓reduceIte, bind, Except.bind]
    refine .inl (.inl ?_)
    cases chargeGas evm cost with
    | error e => exact ⟨e, rfl⟩
    | ok _ => exact ⟨_, rfl⟩

/-- Each of PUSH0 to PUSH32 is monotone in gas. -/
theorem runMono_pushN (n : Fin 33) : RunMono (fork := fork) (pushN n) := by
  intro evm k
  by_cases room : evm.stack.val.length < STACK_LIMIT
  · rw [pushN_of_length_lt room, pushN_of_length_lt (evm := addGas k evm) room]
    exact follows_map_charge fun _ => rfl
  · refine .inl (.inl ?_)
    simp only [pushN, bind, Except.bind]
    split
    · exact ⟨_, rfl⟩
    · rename_i b hb
      rw [pushWord_of_length_eq (by rw [stack_of_chargeGas hb]; have := evm.stack.property; omega)]
      exact ⟨_, rfl⟩

/-- Each of DUP1 to DUP16 is monotone in gas. -/
theorem runMono_dupN (n : Fin 16) : RunMono (fork := fork) (dupN n) := by
  intro evm k
  by_cases hroom : evm.stack.val.length < STACK_LIMIT ∧ ∃ x, evm.stack.val[n.val]? = some x
  · obtain ⟨room, x, hx⟩ := hroom
    rw [dupN_of_getElem? hx room, dupN_of_getElem? (evm := addGas k evm) hx room]
    exact follows_map_charge fun _ => rfl
  · refine .inl (.inl ?_)
    simp only [dupN, bind, Except.bind]
    split
    · exact ⟨_, rfl⟩
    · rename_i b hb
      have hs := stack_of_chargeGas hb
      split
      · exact ⟨_, rfl⟩
      · rename_i x hx
        rw [hs] at hx
        have room : ¬evm.stack.val.length < STACK_LIMIT := fun r => hroom ⟨r, x, hx⟩
        rw [pushWord_of_length_eq (by rw [hs]; have := evm.stack.property; omega)]
        exact ⟨_, rfl⟩

/-- Each of SWAP1 to SWAP16 is monotone in gas. -/
theorem runMono_swapN (n : Fin 16) : RunMono (fork := fork) (swapN n) := by
  intro evm k
  have fails := @fails_of_charge _ (swapN n) evm OPCODE_SWAP fun hc => by
    simp [swapN, chargeGas, hc, bind, Except.bind]
  rcases hs : evm.stack with ⟨_ | ⟨top, rest⟩, hp⟩
  · exact .inl (.inl (fails fun _ hc => swapN_of_length_le hc (by rw [hs]; simp)))
  · have h : evm.stack.val = top :: rest := by rw [hs]
    rcases hx : rest[n.val]? with _ | x
    · exact .inl (.inl (fails fun _ hc => swapN_of_length_le hc (by
        rw [h, List.length_cons]; have := List.getElem?_eq_none_iff.mp hx; omega)))
    · rw [swapN_of_getElem? h hx, swapN_of_getElem? (evm := addGas k evm) h hx]
      exact follows_map_charge fun _ => rfl

/-- DUPN is monotone in gas. -/
theorem runMono_dupn : RunMono (fork := fork) dupnStep := by
  intro evm k
  have fails := @fails_of_charge _ dupnStep evm OPCODE_DUPN dupnStep_of_charge_eq_error
  rcases hn : decodeSingle (immediateByte evm.code evm.pc) with _ | n
  · exact .inl (.inl (fails fun _ hc => (dupnStep_eq_error_iff hc).mpr (.inl ⟨hn, rfl⟩)))
  · have h17 := (encodeSingle_of_decodeSingle hn).2.1
    rcases hx : evm.stack.val[n - 1]? with _ | x
    · have short : evm.stack.val.length < n := by
        have := List.getElem?_eq_none_iff.mp hx
        omega
      exact .inl (.inl (fails fun _ hc =>
        (dupnStep_eq_error_iff hc).mpr (.inr ⟨n, hn, .inl ⟨short, rfl⟩⟩)))
    · by_cases room : evm.stack.val.length < STACK_LIMIT
      · rw [dupnStep_of_getElem? hn hx room, dupnStep_of_getElem? (evm := addGas k evm) hn hx room]
        exact follows_map_charge fun _ => rfl
      · have deep : n ≤ evm.stack.val.length := by
          have := (List.getElem?_eq_some_iff.mp hx).1
          omega
        have full : evm.stack.val.length = STACK_LIMIT := by
          have := evm.stack.property
          omega
        exact .inl (.inl (fails fun _ hc =>
          (dupnStep_eq_error_iff hc).mpr (.inr ⟨n, hn, .inr ⟨deep, full, rfl⟩⟩)))

/-- SWAPN is monotone in gas. -/
theorem runMono_swapn : RunMono (fork := fork) swapnStep := by
  intro evm k
  have fails := @fails_of_charge _ swapnStep evm OPCODE_SWAPN swapnStep_of_charge_eq_error
  rcases hn : decodeSingle (immediateByte evm.code evm.pc) with _ | n
  · exact .inl (.inl (fails fun _ hc => (swapnStep_eq_error_iff hc).mpr (.inl ⟨hn, rfl⟩)))
  · rcases hs : exchangeItems evm.stack 0 n with _ | stack
    · have short : evm.stack.val.length ≤ n := by
        have := exchangeItems_isSome (stack := evm.stack) (i := 0) (j := n)
        rw [hs] at this
        simp only [Option.isSome_none, Bool.false_eq_true, false_iff, not_and] at this
        exact Nat.not_lt.mp fun hlt => this (by omega) hlt
      exact .inl (.inl (fails fun _ hc =>
        (swapnStep_eq_error_iff hc).mpr (.inr ⟨n, hn, short, rfl⟩)))
    · rw [swapnStep_of_exchangeItems hn hs,
        swapnStep_of_exchangeItems (evm := addGas k evm) hn hs]
      exact follows_map_charge fun _ => rfl

/-- EXCHANGE is monotone in gas. -/
theorem runMono_exchange : RunMono (fork := fork) exchangeStep := by
  intro evm k
  have fails := @fails_of_charge _ exchangeStep evm OPCODE_EXCHANGE exchangeStep_of_charge_eq_error
  rcases hnm : decodePair (immediateByte evm.code evm.pc) with _ | ⟨n, m⟩
  · exact .inl (.inl (fails fun _ hc => (exchangeStep_eq_error_iff hc).mpr (.inl ⟨hnm, rfl⟩)))
  · have below := (encodePair_of_decodePair hnm).2.2.1
    rcases hs : exchangeItems evm.stack n m with _ | stack
    · have short : evm.stack.val.length ≤ m := by
        have := exchangeItems_isSome (stack := evm.stack) (i := n) (j := m)
        rw [hs] at this
        simp only [Option.isSome_none, Bool.false_eq_true, false_iff, not_and] at this
        exact Nat.not_lt.mp fun hlt => this (by omega) hlt
      exact .inl (.inl (fails fun _ hc =>
        (exchangeStep_eq_error_iff hc).mpr (.inr ⟨n, m, hnm, short, rfl⟩)))
    · rw [exchangeStep_of_exchangeItems hnm hs,
        exchangeStep_of_exchangeItems (evm := addGas k evm) hnm hs]
      exact follows_map_charge fun _ => rfl

/-- JUMP is monotone in gas. -/
theorem runMono_jump : RunMono (fork := fork) jumpStep := by
  intro evm k
  rcases hs : evm.stack with ⟨_ | ⟨d, rest⟩, hp⟩
  · refine .inl (.inl ⟨.stackUnderflow, ?_⟩)
    simp [jumpStep, popWord, Stack.pop, hs, bind, Except.bind]
  · simp only [jumpStep, popWord, Stack.pop, hs, chargeGas, bind, Except.bind, pure,
      Except.pure, addGas, GasMeter.charge]
    by_cases hg : evm.gas < OPCODE_JUMP
    · exact .inl (.inl ⟨.outOfGas, by simp [hg]⟩)
    · have hg' : ¬evm.gas + k < OPCODE_JUMP := by omega
      have he : evm.gas + k - OPCODE_JUMP = evm.gas - OPCODE_JUMP + k := by omega
      simp only [hg, hg', ↓reduceIte, he]
      split
      · exact .inr ⟨_, rfl, rfl⟩
      · exact .inl (.inl ⟨_, rfl⟩)

/-- JUMPI is monotone in gas. -/
theorem runMono_jumpi : RunMono (fork := fork) jumpiStep := by
  intro evm k
  rcases hs : evm.stack with ⟨_ | ⟨d, _ | ⟨c, rest⟩⟩, hp⟩
  · refine .inl (.inl ⟨.stackUnderflow, ?_⟩)
    simp [jumpiStep, popWord, Stack.pop, hs, bind, Except.bind]
  · refine .inl (.inl ⟨.stackUnderflow, ?_⟩)
    simp [jumpiStep, popWord, Stack.pop, hs, bind, Except.bind, pure, Except.pure]
  · simp only [jumpiStep, popWord, Stack.pop, hs, chargeGas, bind, Except.bind, pure,
      Except.pure, addGas, GasMeter.charge]
    by_cases hg : evm.gas < OPCODE_JUMPI
    · exact .inl (.inl ⟨.outOfGas, by simp [hg]⟩)
    · have hg' : ¬evm.gas + k < OPCODE_JUMPI := by omega
      have he : evm.gas + k - OPCODE_JUMPI = evm.gas - OPCODE_JUMPI + k := by omega
      simp only [hg, hg', ↓reduceIte, he]
      by_cases hc : c = 0
      · simp only [hc, ↓reduceIte]
        exact .inr ⟨_, rfl, rfl⟩
      · simp only [hc, ↓reduceIte]
        split
        · exact .inr ⟨_, rfl, rfl⟩
        · exact .inl (.inl ⟨_, rfl⟩)

/-- SLOAD is monotone in gas. -/
theorem runMono_sload : RunMono (fork := fork) sloadStep := by
  intro evm k
  rcases hs : evm.stack with ⟨_ | ⟨x, rest⟩, hp⟩
  · refine .inl (.inl ⟨.stackUnderflow, ?_⟩)
    simp [sloadStep, popWord, Stack.pop, hs, bind, Except.bind]
  · have h : evm.stack.val = x :: rest := by rw [hs]
    rw [sloadStep_cons h, sloadStep_cons (evm := addGas k evm) h]
    simp only [accessStorageKey]
    split <;> exact follows_map_charge fun _ => rfl

@[simp] theorem message_addGas (k : Nat) (evm : Evm fork Nat) :
    (addGas k evm).message = evm.message := rfl

@[simp] theorem state_addGas (k : Nat) (evm : Evm fork Nat) : (addGas k evm).state = evm.state :=
  rfl

/-- A pop from a frame with `k` more gas pops the same word, from the frame with `k` more gas. -/
theorem popWord_addGas (evm : Evm fork Nat) (k : Nat) :
    popWord (addGas k evm) = (popWord evm).map fun p => (p.1, addGas k p.2) := by
  rcases evm with ⟨pc, ⟨_ | ⟨x, rest⟩, hp⟩⟩ <;> rfl

/-- The pops of the topics from a frame with `k` more gas pop the same topics. -/
theorem popTopics_addGas (n : Nat) : ∀ (evm : Evm fork Nat) (k : Nat),
    popTopics (addGas k evm) n = (popTopics evm n).map fun p => (p.1, addGas k p.2) := by
  induction n with
  | zero => intro evm k; rfl
  | succ n ih =>
    intro evm k
    simp only [popTopics]
    rw [popWord_addGas]
    rcases popWord evm with e | ⟨w, b⟩
    · rfl
    · simp only [Except.map, bind, Except.bind]
      rw [ih]
      rcases popTopics b n with e | ⟨t, c⟩ <;> rfl

/-- LOGn is monotone in gas. -/
theorem runMono_log (n : Nat) : RunMono (fork := fork) (logStep n) := by
  intro evm k
  simp only [logStep, bind, Except.bind]
  rw [popWord_addGas]
  rcases popWord evm with e | ⟨start, a1⟩
  · exact .inl (.inl ⟨e, rfl⟩)
  simp only [Except.map]
  rw [popWord_addGas]
  rcases popWord a1 with e | ⟨size, a2⟩
  · exact .inl (.inl ⟨e, rfl⟩)
  simp only [Except.map]
  rw [popTopics_addGas]
  rcases popTopics a2 n with e | ⟨topics, a3⟩
  · exact .inl (.inl ⟨e, rfl⟩)
  simp only [Except.map, chargeGasAndMemory, chargeGas, GasMeter.charge, bind, Except.bind,
    pure, Except.pure, gas_addGas]
  have hm : (addGas k a3).memory = a3.memory := rfl
  rw [hm]
  generalize logCost n size + (extendMemory a3.memory.size [(start, size)]).cost = c
  by_cases hg : a3.gas < c
  · exact .inl (.inl ⟨.outOfGas, by simp [hg]⟩)
  · have hg' : ¬a3.gas + k < c := by omega
    have he : a3.gas + k - c = a3.gas - c + k := by omega
    simp only [hg, hg', ↓reduceIte, he]
    by_cases hst : a3.message.isStatic = true
    · exact .inl (.inl ⟨_, by simp [hst]; rfl⟩)
    · have hst' : (addGas k a3).message.isStatic = false := by simpa using hst
      simp only [hst, hst', Bool.false_eq_true, ↓reduceIte]
      exact .inr ⟨_, rfl, rfl⟩

/-- A charge of `cost` and of the growth of memory, then a success, follows with `k` more gas.

The success must give its frame with `k` more gas from the frame with `k` more gas. -/
theorem follows_chargeGasAndMemory {evm : Evm fork Nat} {k cost : Nat}
    {ranges : List (U256 × U256)} {f : Evm fork Nat → Evm fork Nat}
    (hf : ∀ b, f (addGas k b) = addGas k (f b)) :
    Follows k ((chargeGasAndMemory evm cost ranges).map f)
      ((chargeGasAndMemory (addGas k evm) cost ranges).map f) := by
  simp only [chargeGasAndMemory, chargeGas, GasMeter.charge, bind, Except.bind, pure,
    Except.pure, gas_addGas]
  have hm : (addGas k evm).memory = evm.memory := rfl
  rw [hm]
  generalize cost + (extendMemory evm.memory.size ranges).cost = c
  by_cases hg : evm.gas < c
  · exact .inl (.inl ⟨.outOfGas, by simp [hg, Except.map]⟩)
  · have hg' : ¬evm.gas + k < c := by omega
    have he : evm.gas + k - c = evm.gas - c + k := by omega
    simp only [hg, hg', ↓reduceIte, he, Except.map]
    exact .inr ⟨_, rfl, by rw [← hf]; rfl⟩

/-- MSTORE8 is monotone in gas. -/
theorem runMono_mstore8 : RunMono (fork := fork) mstore8Step := by
  intro evm k
  simp only [mstore8Step, bind, Except.bind]
  rw [popWord_addGas]
  rcases popWord evm with e | ⟨start, a1⟩
  · exact .inl (.inl ⟨e, rfl⟩)
  simp only [Except.map]
  rw [popWord_addGas]
  rcases popWord a1 with e | ⟨value, a2⟩
  · exact .inl (.inl ⟨e, rfl⟩)
  simp only [Except.map]
  exact follows_chargeGasAndMemory (f := fun v =>
    advance { v with memory := memoryWrite v.memory start.toNat ⟨#[UInt8.ofNat value.toNat]⟩ })
    fun _ => rfl

/-- A copy of a buffer to memory, as CALLDATACOPY and CODECOPY do, is monotone in gas. -/
theorem runMono_copyToMemory (base : Nat) (source : ByteArray) :
    RunMono (fork := fork) (copyToMemory base source) := by
  intro evm k
  simp only [copyToMemory, bind, Except.bind]
  rw [popWord_addGas]
  rcases popWord evm with e | ⟨start, a1⟩
  · exact .inl (.inl ⟨e, rfl⟩)
  simp only [Except.map]
  rw [popWord_addGas]
  rcases popWord a1 with e | ⟨offset, a2⟩
  · exact .inl (.inl ⟨e, rfl⟩)
  simp only [Except.map]
  rw [popWord_addGas]
  rcases popWord a2 with e | ⟨size, a3⟩
  · exact .inl (.inl ⟨e, rfl⟩)
  simp only [Except.map]
  exact follows_chargeGasAndMemory (f := fun v => advance { v with
    memory := memoryWrite v.memory start.toNat (bufferBytes source offset.toNat size.toNat) })
    fun _ => rfl

/-- A failure after the reads gives an error, or halts the frame with an error. -/
theorem fails_keepReads {evm : Evm fork Nat} {err : EvmError} :
    Fails (keepReads evm id (.error err)) := by
  simp only [keepReads]
  split
  · exact .inl ⟨_, rfl⟩
  · exact .inr ⟨_, rfl, rfl, by simp [exceptionalHalt]⟩

/-- A charge that the gas covers succeeds, and with `k` more gas it gives `k` more gas. -/
theorem chargeGas_addGas {evm : Evm fork Nat} {cost k : Nat} (h : ¬evm.gas < cost) :
    chargeGas evm cost = .ok { evm with gas := evm.gas - cost } ∧
      chargeGas (addGas k evm) cost = .ok (addGas k { evm with gas := evm.gas - cost }) := by
  have h' : ¬evm.gas + k < cost := by omega
  simp only [chargeGas, GasMeter.charge, bind, Except.bind, h, h', ↓reduceIte, pure,
    Except.pure, addGas]
  refine ⟨trivial, ?_⟩
  congr 2
  omega

/-- A charge of state gas that the gas covers succeeds, and with `k` more gas it gives `k` more. -/
theorem chargeStateGas_addGas {evm : Evm fork Nat} {cost k : Nat} (h : ¬evm.gas < cost) :
    chargeStateGas evm cost = .ok { evm with gas := evm.gas - cost } ∧
      chargeStateGas (addGas k evm) cost =
        .ok (addGas k { evm with gas := evm.gas - cost }) := by
  have h' : ¬evm.gas + k < cost := by omega
  simp only [chargeStateGas, GasMeter.chargeState, bind, Except.bind, h, h',
    ↓reduceIte, pure, Except.pure, addGas]
  refine ⟨trivial, ?_⟩
  congr 2
  omega

/-- A refill of the state gas of a slot commutes with `k` more gas. -/
theorem refillSlotStateGas_addGas (evm : Evm fork Nat) (address : Address) (key : Bytes32)
    (amount k : Nat) :
    refillSlotStateGas (addGas k evm) address key amount =
      addGas k (refillSlotStateGas evm address key amount) := by
  unfold refillSlotStateGas addGas
  dsimp only
  cases evm.message.txEnv.frame with
  | none => rfl
  | some view =>
    dsimp only
    split <;> rfl

/-- A charge of the state gas of a slot that the gas covers succeeds.

With `k` more gas it gives `k` more. -/
theorem chargeSlotStateGas_addGas {evm : Evm fork Nat} {address : Address} {key : Bytes32}
    {cost k : Nat} (h : ¬evm.gas < cost) :
    ∃ after, chargeSlotStateGas evm address key cost = .ok after ∧
      chargeSlotStateGas (addGas k evm) address key cost = .ok (addGas k after) := by
  obtain ⟨h1, h2⟩ := chargeStateGas_addGas (k := k) h
  unfold chargeSlotStateGas
  rw [h1, h2]
  simp only [addGas, bind, Except.bind]
  cases evm.message.txEnv.frame with
  | none => exact ⟨_, rfl, rfl⟩
  | some view =>
    dsimp only
    by_cases hz : cost = 0
    · simp only [hz, ↓reduceIte]
      exact ⟨_, rfl, rfl⟩
    · simp only [hz, ↓reduceIte]
      exact ⟨_, rfl, rfl⟩

/-- SSTORE is monotone in gas. -/
theorem runMono_sstore : RunMono (fork := fork) sstoreStep := by
  intro evm k
  simp only [sstoreStep, bind, Except.bind]
  rw [message_addGas]
  split
  · exact .inl (.inl ⟨_, rfl⟩)
  rw [popWord_addGas]
  rcases popWord evm with e | ⟨word, a1⟩
  · exact .inl (.inl ⟨e, rfl⟩)
  simp only [Except.map]
  rw [popWord_addGas]
  rcases popWord a1 with e | ⟨new, a2⟩
  · exact .inl (.inl ⟨e, rfl⟩)
  simp only [Except.map, gas_addGas, message_addGas, state_addGas]
  by_cases hstip : fork ≥ Fork.istanbul ∧ GasMeter.gasLeft a2.gas ≤ CALL_STIPEND
  · simp only [hstip, and_self, ↓reduceIte]
    exact .inl (.inl ⟨_, rfl⟩)
  have hstip' : ¬(fork ≥ Fork.istanbul ∧ GasMeter.gasLeft (a2.gas + k) ≤ CALL_STIPEND) := by
    rintro ⟨h1, h2⟩
    exact hstip ⟨h1, by simp only [GasMeter.gasLeft] at h2 ⊢; omega⟩
  simp only [hstip, hstip', ↓reduceIte]
  have hacc : accessStorageKey (addGas k a2) a2.message.currentTarget word.toBeBytes =
      ((accessStorageKey a2 a2.message.currentTarget word.toBeBytes).1,
        addGas k (accessStorageKey a2 a2.message.currentTarget word.toBeBytes).2) := by
    simp only [accessStorageKey]
    split <;> rfl
  rw [hacc]
  generalize accessStorageKey a2 a2.message.currentTarget word.toBeBytes = p
  rcases p with ⟨access, b0⟩
  have hrec : recordStorageRead (addGas k b0) a2.message.currentTarget word.toBeBytes =
      addGas k (recordStorageRead b0 a2.message.currentTarget word.toBeBytes) := rfl
  simp only [hrec]
  generalize recordStorageRead b0 a2.message.currentTarget word.toBeBytes = b
  simp only [refillSlotStateGas_addGas]
  generalize refillSlotStateGas b a2.message.currentTarget word.toBeBytes
    (sstoreStateRefill fork (a2.state.getStorageOriginal a2.message.currentTarget word.toBeBytes)
      (a2.state.getStorage a2.message.currentTarget word.toBeBytes) new) = b
  generalize sstoreCost fork
    (a2.state.getStorageOriginal a2.message.currentTarget word.toBeBytes)
    (a2.state.getStorage a2.message.currentTarget word.toBeBytes) new access = c
  by_cases hc : b.gas < c
  · rw [(chargeGas_eq_error_iff).mpr ⟨hc, rfl⟩]
    exact .inl fails_keepReads
  obtain ⟨h1, h2⟩ := chargeGas_addGas (k := k) hc
  rw [h1, h2]
  simp only
  generalize sstoreStateGas fork
    (a2.state.getStorageOriginal a2.message.currentTarget word.toBeBytes)
    (a2.state.getStorage a2.message.currentTarget word.toBeBytes) new = d
  by_cases hd : ({ b with gas := b.gas - c } : Evm fork Nat).gas < d
  · rw [show chargeSlotStateGas { b with gas := b.gas - c } a2.message.currentTarget
        word.toBeBytes d = .error .outOfGas by
      simp [chargeSlotStateGas, chargeStateGas, GasMeter.chargeState, bind, Except.bind, hd]]
    exact .inl fails_keepReads
  obtain ⟨after, h3, h4⟩ := chargeSlotStateGas_addGas (k := k)
    (address := a2.message.currentTarget) (key := word.toBeBytes) hd
  rw [h3, h4]
  simp only [message_addGas, state_addGas]
  by_cases hs : after.message.isStatic = true
  · simp only [hs, ↓reduceIte]
    exact .inl fails_keepReads
  simp only [hs, Bool.false_eq_true, ↓reduceIte]
  split
  · exact .inl fails_keepReads
  · exact .inr ⟨_, rfl, rfl⟩

/-- EXTCODESIZE is monotone in gas. -/
theorem runMono_extcodesize : RunMono (fork := fork) extcodesizeStep := by
  intro evm k
  simp only [extcodesizeStep, bind, Except.bind]
  rw [popWord_addGas]
  rcases popWord evm with e | ⟨word, a1⟩
  · exact .inl (.inl ⟨e, rfl⟩)
  simp only [Except.map]
  have hacc : accessAddress (addGas k a1) (Base.toAddressMasked word) =
      ((accessAddress a1 (Base.toAddressMasked word)).1,
        addGas k (accessAddress a1 (Base.toAddressMasked word)).2) := by
    simp only [accessAddress]
    split <;> rfl
  rw [hacc]
  generalize accessAddress a1 (Base.toAddressMasked word) = p
  rcases p with ⟨access, b⟩
  simp only
  -- The charge fails with less gas, or leaves `k` more gas.
  by_cases hc : b.gas < externalBaseCost fork access
  · rw [(chargeGas_eq_error_iff).mpr ⟨hc, rfl⟩]
    exact .inl (.inl ⟨_, rfl⟩)
  obtain ⟨h1, h2⟩ := chargeGas_addGas (k := k) hc
  rw [h1, h2]
  simp only
  generalize ({ b with gas := b.gas - externalBaseCost fork access } : Evm fork Nat) = c
  -- The read of the account and the lookup of its code ignore the gas.
  have hrec : recordAccountRead (addGas k c) (Base.toAddressMasked word) =
      addGas k (recordAccountRead c (Base.toAddressMasked word)) := rfl
  rw [hrec]
  generalize recordAccountRead c (Base.toAddressMasked word) = d
  have hcode : ((addGas k d).state.getAccountCode
    (Base.toAddressMasked word)).mapError EvmError.state =
      (d.state.getAccountCode (Base.toAddressMasked word)).mapError EvmError.state := rfl
  rw [hcode]
  rcases (d.state.getAccountCode (Base.toAddressMasked word)).mapError EvmError.state with e | code
  · exact .inl (.inl ⟨e, rfl⟩)
  -- The push fails on a full stack, or gives its frame with `k` more gas.
  by_cases room : d.stack.val.length = STACK_LIMIT
  · simp only [pushWord_of_length_eq room]
    exact .inl (.inl ⟨_, rfl⟩)
  · have room' : ¬(addGas k d).stack.val.length = STACK_LIMIT := room
    simp only [pushWord, Stack.push, room, room', bind, Except.bind]
    exact .inr ⟨_, rfl, rfl⟩

end EthLib.Execution.Evm.Logic
