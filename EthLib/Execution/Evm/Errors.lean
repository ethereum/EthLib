module

public import EthLib.Execution.ErrorFormat
public import EthLib.Execution.State.Tracker
public import EthLib.Serialization.Rlp.Item

/-!
# `Evm.Errors`

The ways in which the execution of EVM code can stop before its end.

The subsection Exceptional Halting of the Yellow Paper, Shanghai version, lists most of them.

Source: [`Paper.tex` at `efc5f9a`][yp] of the Yellow Paper.

[yp]: https://github.com/ethereum/yellowpaper/blob/efc5f9a1f356cba376c978eedb63cb0363c2aa85/Paper.tex
-/

@[expose] public section

namespace EthLib.Execution.Evm

/-- A reason why the execution of EVM code stops before its end. -/
inductive EvmError where
  /-- An instruction needs more items than the stack holds. -/
  | stackUnderflow
  /-- An instruction pushes onto a stack of 1024 items. -/
  | stackOverflow
  /-- An instruction costs more than the gas left of the frame. -/
  | outOfGas
  /-- The byte at the program counter is no opcode at the fork. -/
  | invalidOpcode (code : UInt8)
  /-- A jump goes to `destination`, which is not a valid jump destination. -/
  | invalidJumpDest (destination : Nat)
  /-- An instruction changes the state in a static frame. -/
  | writeInStaticContext
  /-- RETURNDATACOPY reads `size` bytes from `offset`, past the end of `available` bytes.

  The bytes are those of the return data. -/
  | outOfBoundsRead (offset size available : Nat)
  /-- The immediate byte `immediate` of an instruction is out of its range. -/
  | invalidParameter (immediate : UInt8)
  /-- The code that a creation deploys starts with the byte `0xef`. -/
  | invalidContractPrefix
  /-- A creation targets the address `address`, which already has code or a nonce. -/
  | addressCollision (address : Base.Address)
  /-- The precompile `address`, which the message runs, rejects its input, or lacks gas. -/
  | precompile (address : Nat)
  /-- REVERT stops the frame, which keeps its gas left and returns data. -/
  | revert
  /-- The state lacks data that it must hold, such as the code of a code hash. -/
  | state (e : State.StateError)
  /-- The byte is an opcode at the fork, but its instruction is not yet specified here. -/
  | unspecifiedOpcode (code : UInt8)
  /-- The address of a creation has no RLP preimage, which no nonce below 2^256 gives. -/
  | encoding (e : Serialization.Rlp.RlpError)
  /-- The rules of an operation at the fork are not yet specified here. -/
  | forkNotYetSpecified (fork : Base.Fork)
  /-- An instruction pushes `value`, a value of the block or the transaction of `2^256` or more.

  No word holds it, and no source says what the instruction does then. -/
  | wordOverflow (value : Nat)
  /-- BLOCKHASH reads the hash of block `number`, inside its window, which the node does not hold.

  Only a node that answers a query, with fewer blocks than the chain, stops a run so. -/
  | unknownBlockHash (number : Nat)
  /-- An instruction reads what this transaction does not have.

  It has no frame transaction, an index is out of range, or the protocol withholds the value. -/
  | unavailable
  /-- SETSELFDELEGATE runs for an account whose code is not a delegation indicator. -/
  | selfDelegateWithoutDelegation
  /-- SETSELFDELEGATE names the zero address as its delegate. -/
  | selfDelegateToZero
  /-- A verifier in a proof frame runs an instruction that its pure context forbids. -/
  | impureInstruction (code : UInt8)
  /-- A message calls a protocol verifier, which only a proof frame evaluates. -/
  | protocolVerifierCall (address : Base.Address)
  /-- A creation returns data while SETSELFDELEGATE has an indicator pending for its account. -/
  | selfDelegateWithOutput
  deriving DecidableEq, ErrorRepr

/-- Whether an error aborts the whole execution, instead of halting one frame.

A state that lacks data aborts, and so does an opcode whose instruction is not yet specified.

So does a creation whose address has no preimage, which no nonce below 2^256 gives.

So does the build of a payload at a fork whose rules are not yet specified.

So does a value of the environment that no word holds, and a block hash that the node lacks. -/
def EvmError.aborts : EvmError → Bool
  | .state _ | .unspecifiedOpcode _ | .encoding _ | .forkNotYetSpecified _ | .wordOverflow _
  | .unknownBlockHash _ => true
  -- Every other error is a halt of one frame.
  --
  -- Each of them but a revert is an exceptional halt, which consumes all the gas of the frame.
  | _ => false

end EthLib.Execution.Evm
