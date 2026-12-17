module

public import EthLib.Execution.Proofs.Evm.Logic.Known

/-!
# Proofs: subroutines inside a code

Bytecode often reuses a block of its own code, as a subroutine, with JUMP.

The caller pushes an address to come back to, then the arguments, then the address of the block.

It jumps there, and the block jumps back to the return address once it has its results.

The EVM has no instruction for this: the convention lives only in the code.

A specification of the block holds for every return address and every stack under the arguments.

So one proof of the block serves at every place in the code that calls it.
-/

@[expose] public section

namespace EthLib.Execution.Evm.Logic

open EthLib.Base (Fork U256)
open GasCosts

variable {fork : Fork}

/-- A specification of the block of `code` at `entry`, a subroutine.

From the block, with `args` on top of the return address, the frame reaches the return address.

The frame goes from `memory`, `state` and `substate` to `memory'`, `state'` and `substate'`.

Its return data goes from `returnData` to `returnData'`. -/
def Subroutine (code : ByteArray) (message : Message fork) (entry : Nat)
    (args results : List U256) (room cost : Nat) (memory memory' : ByteArray)
    (state state' : State.TransactionState) (substate substate' : Substate)
    (returnData returnData' : ByteArray) : Prop :=
  -- It holds for every return address and every stack under the arguments.
  ∀ (ret : U256) (rest : List U256) (gas : Nat),
    -- The return address must be a JUMPDEST of the code, since the block jumps back to it.
    isValidJumpDest (validJumpDestinations code) ret.toNat = true →
    -- The stack under the return address must leave room for the `room` words the block pushes.
    --
    -- The limit is 1024 words.
    --
    -- The frame must hold at least the gas `cost` of the block, and the block keeps the rest.
    args.length + 1 + rest.length + room ≤ STACK_LIMIT → cost ≤ gas →
    -- The caller has pushed a return address, then the arguments, then the address of the block.
    --
    -- It has jumped to the block.
    Hoare fork (At code message entry (args ++ ret :: rest) memory gas state substate returnData)
      -- The block jumps back to the return address once it has its results.
      --
      -- There its stack holds `results` on top of the same stack.
      --
      -- The frame has paid `cost`.
      (At code message ret.toNat (results ++ rest) memory' (gas - cost) state' substate'
        returnData')

variable {code : ByteArray} {message : Message fork} {pc : Nat} {memory memory' : ByteArray}
  {gas : Nat} {state state' : State.TransactionState} {substate substate' : Substate}
  {returnData returnData' : ByteArray}

/-- PUSHn of the address of a block, then JUMP to it, keeps the stack and costs 11 gas. -/
theorem pushJump {n : Fin 33} {entry : U256} {stack : List U256}
    -- The push has at least one byte of data, so it is no PUSH0.
    (hn : n.val ≠ 0)
    -- The program counter is within the code.
    (hlt : pc < code.size)
    -- The byte there is PUSHn.
    (hbyte : code[pc] = 0x5f + UInt8.ofNat n.val)
    -- That byte decodes to the push of `n` bytes.
    (decoded : Op.decode (0x5f + UInt8.ofNat n.val) = some (.push n))
    -- The `n` bytes after it read as the word `entry`.
    (hword : pushData code pc n = entry)
    -- The byte after those bytes is within the code.
    (hjlt : pc + (1 + n) < code.size)
    -- That byte is JUMP.
    (hjump : code[pc + (1 + n)] = 0x56)
    -- The address of the block is a JUMPDEST of the code.
    (ventry : isValidJumpDest (validJumpDestinations code) entry.toNat = true)
    -- The stack has room for the pushed address, below the limit of 1024 words.
    (hpush : stack.length < STACK_LIMIT)
    -- The push pays 3 and the jump 8.
    (hgas : 11 ≤ gas) :
    -- From the frame at the push, the run goes on.
    Hoare fork (At code message pc stack memory gas state substate returnData)
      -- It reaches the block with the same stack, having paid 11 gas.
      (At code message entry.toNat stack memory (gas - 11) state substate returnData) := by
  have h1 := push (fork := fork) (code := code) (message := message) (pc := pc) (stack := stack)
    (memory := memory) (gas := gas) (state := state) (substate := substate)
    (returnData := returnData) hn hlt hbyte decoded hword (by omega) hpush
  have h2 := jump (fork := fork) (code := code) (message := message) (pc := pc + (1 + n))
    (memory := memory) (gas := gas - 3) (state := state) (substate := substate)
    (returnData := returnData) (destination := entry) (rest := stack) hjlt hjump (by omega) ventry
  rw [show gas - 3 - 8 = gas - 11 by omega] at h2
  exact h1.seq h2

/-- A call of a subroutine: PUSHn of the address of its block, then JUMP to it. -/
theorem callSubroutine {n : Fin 33} {entry ret : U256} {args results rest : List U256}
    -- The room and the gas of the block.
    {room cost : Nat}
    -- The block at `entry` meets its specification as a subroutine.
    (h : Subroutine code message entry.toNat args results room cost memory memory' state state'
      substate substate' returnData returnData')
    -- The push has at least one byte of data, so it is no PUSH0.
    (hn : n.val ≠ 0)
    -- The program counter is within the code.
    (hlt : pc < code.size)
    -- The byte there is PUSHn.
    (hbyte : code[pc] = 0x5f + UInt8.ofNat n.val)
    -- That byte decodes to the push of `n` bytes.
    (decoded : Op.decode (0x5f + UInt8.ofNat n.val) = some (.push n))
    -- The `n` bytes after it read as the word `entry`.
    (hword : pushData code pc n = entry)
    -- The byte after those bytes is within the code.
    (hjlt : pc + (1 + n) < code.size)
    -- That byte is JUMP.
    (hjump : code[pc + (1 + n)] = 0x56)
    -- The address of the block is a JUMPDEST of the code.
    (ventry : isValidJumpDest (validJumpDestinations code) entry.toNat = true)
    -- The return address is a JUMPDEST of the code.
    (vret : isValidJumpDest (validJumpDestinations code) ret.toNat = true)
    -- The stack under the return address leaves room for the words that the block pushes.
    (hroom : args.length + 1 + rest.length + room ≤ STACK_LIMIT)
    -- The stack also has room for the address of the block, below the limit of 1024 words.
    (hpush : args.length + 1 + rest.length < STACK_LIMIT)
    -- The call pays 3 for the push and 8 for the jump, then the gas of the block.
    (hgas : 11 + cost ≤ gas) :
    -- From a frame with the arguments on top of the return address, the run goes on.
    Hoare fork (At code message pc (args ++ ret :: rest) memory gas state substate returnData)
      -- It reaches the return address with the results of the block on the same stack.
      (At code message ret.toNat (results ++ rest) memory' (gas - (11 + cost)) state'
        substate' returnData') := by
  have h3 := h ret rest (gas - 11) vret hroom (by omega)
  rw [show gas - 11 - cost = gas - (11 + cost) by omega] at h3
  -- The rule for a call composes the push of the address of the block and the JUMP.
  --
  -- It then composes them with the proof of the block.
  exact (pushJump hn hlt hbyte decoded hword hjlt hjump ventry
    (by simp only [List.length_append, List.length_cons]; omega) (by omega)).seq h3

/-! ## Subroutines over frames that know ranges of memory -/

/-- A specification of a subroutine over frames that know only the size of memory and some facts.

It holds for the same return addresses, stacks and gas as a subroutine over exact memory.

The frame goes from memory of size `size` that holds `facts` to size `size'` that holds `facts'`.

Its return data goes from `returnData` to `returnData'`. -/
def KnownSubroutine (code : ByteArray) (message : Message fork) (entry : Nat)
    (args results : List U256) (room cost size size' : Nat) (facts facts' : List (Nat × ByteArray))
    (state state' : State.TransactionState) (substate substate' : Substate)
    (returnData returnData' : ByteArray) : Prop :=
  ∀ (ret : U256) (rest : List U256) (gas : Nat),
    isValidJumpDest (validJumpDestinations code) ret.toNat = true →
    args.length + 1 + rest.length + room ≤ STACK_LIMIT → cost ≤ gas →
    Hoare fork (Known code message entry (args ++ ret :: rest) size facts gas state substate
        returnData)
      (Known code message ret.toNat (results ++ rest) size' facts' (gas - cost) state' substate'
        returnData')

/-- A call of a subroutine over frames that know ranges of memory: PUSHn of its address, then JUMP.

It has the hypotheses of a call of a subroutine over exact memory. -/
theorem callKnownSubroutine {n : Fin 33} {entry ret : U256} {args results rest : List U256}
    -- The room and the gas of the block, and the size and facts of memory before and after it.
    {room cost size size' : Nat} {facts facts' : List (Nat × ByteArray)}
    -- The block at `entry` meets its specification over frames that know ranges of memory.
    (h : KnownSubroutine code message entry.toNat args results room cost size size' facts facts'
      state state' substate substate' returnData returnData')
    -- The push has at least one byte of data, so it is no PUSH0.
    (hn : n.val ≠ 0)
    -- The program counter is within the code.
    (hlt : pc < code.size)
    -- The byte there is PUSHn.
    (hbyte : code[pc] = 0x5f + UInt8.ofNat n.val)
    -- That byte decodes to the push of `n` bytes.
    (decoded : Op.decode (0x5f + UInt8.ofNat n.val) = some (.push n))
    -- The `n` bytes after it read as the word `entry`.
    (hword : pushData code pc n = entry)
    -- The byte after those bytes is within the code.
    (hjlt : pc + (1 + n) < code.size)
    -- That byte is JUMP.
    (hjump : code[pc + (1 + n)] = 0x56)
    -- The address of the block is a JUMPDEST of the code.
    (ventry : isValidJumpDest (validJumpDestinations code) entry.toNat = true)
    -- The return address is a JUMPDEST of the code.
    (vret : isValidJumpDest (validJumpDestinations code) ret.toNat = true)
    -- The stack under the return address leaves room for the words that the block pushes.
    (hroom : args.length + 1 + rest.length + room ≤ STACK_LIMIT)
    -- The stack also has room for the address of the block, below the limit of 1024 words.
    (hpush : args.length + 1 + rest.length < STACK_LIMIT)
    -- The call pays 3 for the push and 8 for the jump, then the gas of the block.
    (hgas : 11 + cost ≤ gas) :
    -- From a frame with the arguments on top of the return address, the run goes on.
    Hoare fork (Known code message pc (args ++ ret :: rest) size facts gas state substate
        returnData)
      -- It reaches the return address with the results of the block on the same stack.
      (Known code message ret.toNat (results ++ rest) size' facts' (gas - (11 + cost)) state'
        substate' returnData') := by
  -- The push and the jump keep the size of memory and every fact.
  have h1 := Known.of_at (size := size) (facts := facts) fun memory =>
    pushJump (fork := fork) (message := message) (memory := memory) (state := state) (gas := gas)
      (stack := args ++ ret :: rest)
      (substate := substate) (returnData := returnData) hn hlt hbyte decoded hword hjlt hjump
      ventry (by simp only [List.length_append, List.length_cons]; omega) (by omega)
  have h3 := h ret rest (gas - 11) vret hroom (by omega)
  rw [show gas - 11 - cost = gas - (11 + cost) by omega] at h3
  exact h1.seq h3

end EthLib.Execution.Evm.Logic
