module

public import EthLib.Execution.Proofs.Evm.Logic.Stack

/-!
# Proofs: rules for DUPN, SWAPN and EXCHANGE

From Glamsterdam, DUPN and SWAPN reach the stack below DUP16 and SWAP16.

EXCHANGE exchanges two words below the top in one step.

Each rule here goes from one running frame of a code to the next, for 3 gas of one counter.

Source: [EIP-8024][eip-8024].

[eip-8024]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-8024.md#specification
-/

@[expose] public section

namespace EthLib.Execution.Evm.Logic

open EthLib.Base (Fork U256)
open GasCosts

variable {fork : Fork}

/-- From Glamsterdam, DUPN runs its instruction of the stack. -/
theorem instruction_dupn {Meter : Type} [GasMeter Meter] (hfork : .glamsterdam ≤ fork) :
    instruction (Meter := Meter) fork .dupn = some dupnStep :=
  instruction_of_stackOnlyStep (by simp [stackOnlyStep, hfork])

/-- From Glamsterdam, SWAPN runs its instruction of the stack. -/
theorem instruction_swapn {Meter : Type} [GasMeter Meter] (hfork : .glamsterdam ≤ fork) :
    instruction (Meter := Meter) fork .swapn = some swapnStep :=
  instruction_of_stackOnlyStep (by simp [stackOnlyStep, hfork])

/-- From Glamsterdam, EXCHANGE runs its instruction of the stack. -/
theorem instruction_exchange {Meter : Type} [GasMeter Meter] (hfork : .glamsterdam ≤ fork) :
    instruction (Meter := Meter) fork .exchange = some exchangeStep :=
  instruction_of_stackOnlyStep (by simp [stackOnlyStep, hfork])

variable {code : ByteArray} {message : Message fork} {pc : Nat} {stack : List U256}
  {memory : ByteArray} {gas : Nat} {state : State.TransactionState} {substate : Substate}
  {returnData : ByteArray}

/-! ## DUPN -/

/-- DUPN pushes a copy of the word `x` at depth `n`, counted from 1 at the top, for 3 gas.

The byte after DUPN encodes `n`, and the stack needs room for one more word.

It holds over the steps from frames that are monotone in gas and never abort with less gas. -/
theorem dupnGA {n : Nat} {x : U256} (hfork : .glamsterdam ≤ fork) (hlt : pc < code.size)
    (hbyte : code[pc] = 0xe6) (hn : decodeSingle (immediateByte code pc) = some n)
    (hx : stack[n - 1]? = some x) (hgas : 3 ≤ gas) (hstack : stack.length < STACK_LIMIT) :
    HoareGA fork (At code message pc stack memory gas state substate returnData)
      (At code message (pc + 2) (x :: stack) memory (gas - 3) state substate returnData) := by
  apply At.ruleGA hlt hbyte (ofByte_of_decode (op := .dupn) rfl (by simpa [Op.since] using hfork))
    (instruction_dupn hfork) (fun _ => rfl) runMono_dupn noAbort_dupn
  rintro evm ⟨hcode, hj, hm, hpc, hst, hmem, hg, hrun, herr, hout, hs, hss, hrd⟩
  rw [dupnStep_of_getElem? (by rw [hcode, hpc]; exact hn) (by rw [hst]; exact hx)
      (by rw [hst]; exact hstack),
    charge_nat (by rw [hg]; exact hgas)]
  exact ⟨_, rfl, hcode, hj, hm, by simp [hpc], by simp [hst], hmem,
    by simp [hg, OPCODE_DUPN, VERY_LOW], hrun, herr, hout, hs, hss, hrd⟩

/-- DUPN pushes a copy of the word `x` at depth `n`, counted from 1 at the top, for 3 gas.

The byte after DUPN encodes `n`, and the stack needs room for one more word.

It holds over the steps from frames that are monotone in gas. -/
theorem dupnG {n : Nat} {x : U256} (hfork : .glamsterdam ≤ fork) (hlt : pc < code.size)
    (hbyte : code[pc] = 0xe6) (hn : decodeSingle (immediateByte code pc) = some n)
    (hx : stack[n - 1]? = some x) (hgas : 3 ≤ gas) (hstack : stack.length < STACK_LIMIT) :
    HoareG fork (At code message pc stack memory gas state substate returnData)
      (At code message (pc + 2) (x :: stack) memory (gas - 3) state substate returnData) :=
  (dupnGA hfork hlt hbyte hn hx hgas hstack).toG

/-- DUPN pushes a copy of the word `x` at depth `n`, counted from 1 at the top, for 3 gas.

The byte after DUPN encodes `n`, and the stack needs room for one more word. -/
theorem dupn {n : Nat} {x : U256} (hfork : .glamsterdam ≤ fork) (hlt : pc < code.size)
    (hbyte : code[pc] = 0xe6) (hn : decodeSingle (immediateByte code pc) = some n)
    (hx : stack[n - 1]? = some x) (hgas : 3 ≤ gas) (hstack : stack.length < STACK_LIMIT) :
    Hoare fork (At code message pc stack memory gas state substate returnData)
      (At code message (pc + 2) (x :: stack) memory (gas - 3) state substate returnData) :=
  (dupnG hfork hlt hbyte hn hx hgas hstack).toHoare

/-! ## SWAPN -/

/-- SWAPN exchanges the top word with the word `x` that lies `n` below it, for 3 gas.

The byte after SWAPN encodes `n`.

It holds over the steps from frames that are monotone in gas and never abort with less gas. -/
theorem swapnGA {n : Nat} {top x : U256} {rest : List U256} (hfork : .glamsterdam ≤ fork)
    (hlt : pc < code.size) (hbyte : code[pc] = 0xe7)
    (hn : decodeSingle (immediateByte code pc) = some n) (hx : rest[n - 1]? = some x)
    (hgas : 3 ≤ gas) :
    HoareGA fork (At code message pc (top :: rest) memory gas state substate returnData)
      (At code message (pc + 2) (x :: rest.set (n - 1) top) memory (gas - 3) state substate
        returnData) := by
  -- The depth `n` is at least 17, so `n = (n - 1) + 1`.
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 :=
    ⟨n - 1, by have := (encodeSingle_of_decodeSingle hn).2.1; omega⟩
  apply At.ruleGA hlt hbyte (ofByte_of_decode (op := .swapn) rfl (by simpa [Op.since] using hfork))
    (instruction_swapn hfork) (fun _ => rfl) runMono_swapn noAbort_swapn
  rintro evm ⟨hcode, hj, hm, hpc, hst, hmem, hg, hrun, herr, hout, hs, hss, hrd⟩
  rw [swapnStep_of_exchangeItems (by rw [hcode, hpc]; exact hn)
      (exchangeItems_of_getElem? (by rw [hst]; rfl) (by rw [hst]; simpa using hx)),
    charge_nat (by rw [hg]; exact hgas)]
  exact ⟨_, rfl, hcode, hj, hm, by simp [hpc], by simp [hst], hmem,
    by simp [hg, OPCODE_SWAPN, VERY_LOW], hrun, herr, hout, hs, hss, hrd⟩

/-- SWAPN exchanges the top word with the word `x` that lies `n` below it, for 3 gas.

The byte after SWAPN encodes `n`.

It holds over the steps from frames that are monotone in gas. -/
theorem swapnG {n : Nat} {top x : U256} {rest : List U256} (hfork : .glamsterdam ≤ fork)
    (hlt : pc < code.size) (hbyte : code[pc] = 0xe7)
    (hn : decodeSingle (immediateByte code pc) = some n) (hx : rest[n - 1]? = some x)
    (hgas : 3 ≤ gas) :
    HoareG fork (At code message pc (top :: rest) memory gas state substate returnData)
      (At code message (pc + 2) (x :: rest.set (n - 1) top) memory (gas - 3) state substate
        returnData) :=
  (swapnGA hfork hlt hbyte hn hx hgas).toG

/-- SWAPN exchanges the top word with the word `x` that lies `n` below it, for 3 gas.

The byte after SWAPN encodes `n`. -/
theorem swapn {n : Nat} {top x : U256} {rest : List U256} (hfork : .glamsterdam ≤ fork)
    (hlt : pc < code.size) (hbyte : code[pc] = 0xe7)
    (hn : decodeSingle (immediateByte code pc) = some n) (hx : rest[n - 1]? = some x)
    (hgas : 3 ≤ gas) :
    Hoare fork (At code message pc (top :: rest) memory gas state substate returnData)
      (At code message (pc + 2) (x :: rest.set (n - 1) top) memory (gas - 3) state substate
        returnData) :=
  (swapnG hfork hlt hbyte hn hx hgas).toHoare

/-! ## EXCHANGE -/

/-- EXCHANGE exchanges the word `a` at depth `n` with the word `b` at depth `m`, for 3 gas.

Depths count from 0 at the top, and the byte after EXCHANGE encodes `n` and `m`.

It holds over the steps from frames that are monotone in gas and never abort with less gas. -/
theorem exchangeGA {n m : Nat} {a b : U256} (hfork : .glamsterdam ≤ fork) (hlt : pc < code.size)
    (hbyte : code[pc] = 0xe8) (hnm : decodePair (immediateByte code pc) = some (n, m))
    (ha : stack[n]? = some a) (hb : stack[m]? = some b) (hgas : 3 ≤ gas) :
    HoareGA fork (At code message pc stack memory gas state substate returnData)
      (At code message (pc + 2) ((stack.set n b).set m a) memory (gas - 3) state substate
        returnData) := by
  apply At.ruleGA hlt hbyte
    (ofByte_of_decode (op := .exchange) rfl (by simpa [Op.since] using hfork))
    (instruction_exchange hfork) (fun _ => rfl) runMono_exchange noAbort_exchange
  rintro evm ⟨hcode, hj, hm, hpc, hst, hmem, hg, hrun, herr, hout, hs, hss, hrd⟩
  rw [exchangeStep_of_exchangeItems (by rw [hcode, hpc]; exact hnm)
      (exchangeItems_of_getElem? (by rw [hst]; exact ha) (by rw [hst]; exact hb)),
    charge_nat (by rw [hg]; exact hgas)]
  exact ⟨_, rfl, hcode, hj, hm, by simp [hpc], by simp [hst], hmem,
    by simp [hg, OPCODE_EXCHANGE, VERY_LOW], hrun, herr, hout, hs, hss, hrd⟩

/-- EXCHANGE exchanges the word `a` at depth `n` with the word `b` at depth `m`, for 3 gas.

Depths count from 0 at the top, and the byte after EXCHANGE encodes `n` and `m`.

It holds over the steps from frames that are monotone in gas. -/
theorem exchangeG {n m : Nat} {a b : U256} (hfork : .glamsterdam ≤ fork) (hlt : pc < code.size)
    (hbyte : code[pc] = 0xe8) (hnm : decodePair (immediateByte code pc) = some (n, m))
    (ha : stack[n]? = some a) (hb : stack[m]? = some b) (hgas : 3 ≤ gas) :
    HoareG fork (At code message pc stack memory gas state substate returnData)
      (At code message (pc + 2) ((stack.set n b).set m a) memory (gas - 3) state substate
        returnData) :=
  (exchangeGA hfork hlt hbyte hnm ha hb hgas).toG

/-- EXCHANGE exchanges the word `a` at depth `n` with the word `b` at depth `m`, for 3 gas.

Depths count from 0 at the top, and the byte after EXCHANGE encodes `n` and `m`. -/
theorem exchange {n m : Nat} {a b : U256} (hfork : .glamsterdam ≤ fork) (hlt : pc < code.size)
    (hbyte : code[pc] = 0xe8) (hnm : decodePair (immediateByte code pc) = some (n, m))
    (ha : stack[n]? = some a) (hb : stack[m]? = some b) (hgas : 3 ≤ gas) :
    Hoare fork (At code message pc stack memory gas state substate returnData)
      (At code message (pc + 2) ((stack.set n b).set m a) memory (gas - 3) state substate
        returnData) :=
  (exchangeG hfork hlt hbyte hnm ha hb hgas).toHoare

end EthLib.Execution.Evm.Logic
