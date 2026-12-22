module

public import EthLib.Base.Fork

/-!
# `Evm.Op`

The opcodes of the EVM, from Frontier to Glamsterdam.

Each opcode is one byte of code, and a fork can add opcodes.

Appendix H.2 of the Yellow Paper, Shanghai version, lists the opcodes up to Shanghai.

Source: [`Paper.tex` at `efc5f9a`][yp] of the Yellow Paper.

[yp]: https://github.com/ethereum/yellowpaper/blob/efc5f9a1f356cba376c978eedb63cb0363c2aa85/Paper.tex
-/

@[expose] public section

namespace EthLib.Execution.Evm

open EthLib.Base (Fork)

/-- An opcode of the EVM at some fork. -/
inductive Op where
  /-- STOP: halts the frame with no output. -/
  | stop
  /-- ADD: pushes the sum of the top two items, modulo 2^256. -/
  | add
  /-- MUL: pushes the product of the top two items, modulo 2^256. -/
  | mul
  /-- SUB: pushes the top item minus the second, modulo 2^256. -/
  | sub
  /-- DIV: pushes the unsigned quotient of the top item by the second, or 0 for a zero divisor. -/
  | div
  /-- SDIV: pushes the signed quotient of the top item by the second, or 0 for a zero divisor. -/
  | sdiv
  /-- MOD: pushes the unsigned remainder of the top item by the second, or 0 for a zero divisor. -/
  | mod
  /-- SMOD: pushes the signed remainder, with the sign of the dividend, or 0 for a zero divisor. -/
  | smod
  /-- ADDMOD: pushes `(a + b) mod N` without overflow, or 0 when `N` is 0. -/
  | addmod
  /-- MULMOD: pushes `(a * b) mod N` without overflow, or 0 when `N` is 0. -/
  | mulmod
  /-- EXP: pushes the top item to the power of the second, modulo 2^256. -/
  | exp
  /-- SIGNEXTEND: extends the sign of byte `b`, from the low end, of the second item. -/
  | signextend
  /-- LT: pushes 1 if the top item is less than the second, unsigned, else 0. -/
  | lt
  /-- GT: pushes 1 if the top item is greater than the second, unsigned, else 0. -/
  | gt
  /-- SLT: pushes 1 if the top item is less than the second, signed, else 0. -/
  | slt
  /-- SGT: pushes 1 if the top item is greater than the second, signed, else 0. -/
  | sgt
  /-- EQ: pushes 1 if the top two items are equal, else 0. -/
  | eq
  /-- ISZERO: pushes 1 if the top item is 0, else 0. -/
  | iszero
  /-- AND: pushes the bitwise AND of the top two items. -/
  | and
  /-- OR: pushes the bitwise OR of the top two items. -/
  | or
  /-- XOR: pushes the bitwise XOR of the top two items. -/
  | xor
  /-- NOT: pushes the bitwise complement of the top item. -/
  | not
  /-- BYTE: pushes byte `i`, from the high end, of the second item, or 0 for `i ≥ 32`. -/
  | byte
  /-- SHL: shifts the second item left by the top item, from Constantinople by EIP-145. -/
  | shl
  /-- SHR: shifts the second item right, filling with 0, from Constantinople by EIP-145. -/
  | shr
  /-- SAR: shifts the second item right, keeping its sign, from Constantinople by EIP-145. -/
  | sar
  /-- CLZ: pushes the number of leading zero bits of the top item, from Fusaka by EIP-7939. -/
  | clz
  /-- KECCAK256: pushes the Keccak-256 hash of a range of memory. -/
  | keccak256
  /-- ADDRESS: pushes the address of the account that runs the code. -/
  | address
  /-- BALANCE: pushes the balance of an account, in wei. -/
  | balance
  /-- ORIGIN: pushes the sender of the transaction. -/
  | origin
  /-- CALLER: pushes the caller of this frame, which DELEGATECALL keeps from the parent frame. -/
  | caller
  /-- CALLVALUE: pushes the value of this frame, which DELEGATECALL keeps from the parent frame. -/
  | callvalue
  /-- CALLDATALOAD: pushes 32 bytes of the call data from an offset, padded with 0. -/
  | calldataload
  /-- CALLDATASIZE: pushes the size of the call data, in bytes. -/
  | calldatasize
  /-- CALLDATACOPY: copies a range of the call data to memory. -/
  | calldatacopy
  /-- CODESIZE: pushes the size of the running code, in bytes. -/
  | codesize
  /-- CODECOPY: copies a range of the running code to memory. -/
  | codecopy
  /-- GASPRICE: pushes the price per unit of gas that the transaction pays. -/
  | gasprice
  /-- EXTCODESIZE: pushes the size of the code of an account, in bytes. -/
  | extcodesize
  /-- EXTCODECOPY: copies a range of the code of an account to memory. -/
  | extcodecopy
  /-- RETURNDATASIZE: pushes the size of the output of the last call, from Byzantium by EIP-211. -/
  | returndatasize
  /-- RETURNDATACOPY: copies the output of the last call to memory, from Byzantium by EIP-211. -/
  | returndatacopy
  /-- EXTCODEHASH: pushes the hash of the code of an account, from Constantinople by EIP-1052. -/
  | extcodehash
  /-- BLOCKHASH: pushes the hash of one of the 256 most recent blocks, or 0. -/
  | blockhash
  /-- COINBASE: pushes the address of the beneficiary of the block. -/
  | coinbase
  /-- TIMESTAMP: pushes the timestamp of the block. -/
  | timestamp
  /-- NUMBER: pushes the number of the block. -/
  | number
  /-- PREVRANDAO: pushes the RANDAO mix, or the difficulty before Paris, by EIP-4399. -/
  | prevrandao
  /-- GASLIMIT: pushes the gas limit of the block. -/
  | gaslimit
  /-- CHAINID: pushes the chain identifier, from Istanbul by EIP-1344. -/
  | chainid
  /-- SELFBALANCE: pushes the balance of the running account, from Istanbul by EIP-1884. -/
  | selfbalance
  /-- BASEFEE: pushes the base fee of the block, from London by EIP-3198. -/
  | basefee
  /-- BLOBHASH: pushes a versioned hash of a blob of the transaction, from Dencun by EIP-4844. -/
  | blobhash
  /-- BLOBBASEFEE: pushes the blob base fee of the block, from Dencun by EIP-7516. -/
  | blobbasefee
  /-- SLOTNUM: pushes the slot of the block, from Glamsterdam by EIP-7843. -/
  | slotnum
  /-- POP: removes the top item of the stack. -/
  | pop
  /-- MLOAD: pushes the 32 bytes of memory at an offset. -/
  | mload
  /-- MSTORE: writes an item to the 32 bytes of memory at an offset. -/
  | mstore
  /-- MSTORE8: writes the low byte of an item to memory at an offset. -/
  | mstore8
  /-- SLOAD: pushes a storage slot of the running account. -/
  | sload
  /-- SSTORE: writes a storage slot of the running account. -/
  | sstore
  /-- JUMP: moves the program counter to a JUMPDEST. -/
  | jump
  /-- JUMPI: moves the program counter to a JUMPDEST when a condition is not 0. -/
  | jumpi
  /-- PC: pushes the position of this instruction in the code. -/
  | pc
  /-- MSIZE: pushes the size of the active memory, in bytes. -/
  | msize
  /-- GAS: pushes the gas left after this instruction. -/
  | gas
  /-- JUMPDEST: marks a valid target of JUMP and JUMPI, and does nothing. -/
  | jumpdest
  /-- TLOAD: pushes a slot of transient storage, from Dencun by EIP-1153. -/
  | tload
  /-- TSTORE: writes a slot of transient storage, from Dencun by EIP-1153. -/
  | tstore
  /-- MCOPY: copies a range of memory to another offset, from Dencun by EIP-5656. -/
  | mcopy
  /-- PUSHn: pushes the next `n ≤ 32` bytes of code, with PUSH0 from Shapella by EIP-3855. -/
  | push (n : Fin 33)
  /-- DUP(n + 1): copies the item at depth `n` of the stack to its top. -/
  | dup (n : Fin 16)
  /-- SWAP(n + 1): exchanges the top of the stack with the item at depth `n + 1`. -/
  | swap (n : Fin 16)
  /-- LOGn: emits a log with `n` topics, for `n` from 0 to 4. -/
  | log (n : Fin 5)
  /-- DUPN: copies to the top an item beyond DUP16, from Glamsterdam by EIP-8024. -/
  | dupn
  /-- SWAPN: exchanges the top with an item beyond SWAP16, from Glamsterdam by EIP-8024. -/
  | swapn
  /-- EXCHANGE: exchanges two items below the top, from Glamsterdam by EIP-8024. -/
  | exchange
  /-- CREATE: creates an account whose init code is a range of memory. -/
  | create
  /-- CALL: runs the code of an account in a new frame, with a value. -/
  | call
  /-- CALLCODE: runs the code of an account on the storage of the running account. -/
  | callcode
  /-- RETURN: halts the frame with a range of memory as its output. -/
  | «return»
  /-- DELEGATECALL: runs a code with the caller and value of this frame, from Homestead by EIP-7. -/
  | delegatecall
  /-- CREATE2: creates an account at an address from a salt, from Constantinople by EIP-1014. -/
  | create2
  /-- STATICCALL: calls an account in a read-only frame, from Byzantium by EIP-214. -/
  | staticcall
  /-- REVERT: halts the frame with an output and undoes its changes, from Byzantium by EIP-140. -/
  | revert
  /-- SELFDESTRUCT: sends the balance of the running account to a beneficiary. -/
  | selfdestruct
  deriving DecidableEq, Repr

namespace Op

/-- The byte of an opcode. -/
def toByte : Op → UInt8
  -- STOP: Appendix H.2.
  | .stop => 0x00
  -- ADD: Appendix H.2.
  | .add => 0x01
  -- MUL: Appendix H.2.
  | .mul => 0x02
  -- SUB: Appendix H.2.
  | .sub => 0x03
  -- DIV: Appendix H.2.
  | .div => 0x04
  -- SDIV: Appendix H.2.
  | .sdiv => 0x05
  -- MOD: Appendix H.2.
  | .mod => 0x06
  -- SMOD: Appendix H.2.
  | .smod => 0x07
  -- ADDMOD: Appendix H.2.
  | .addmod => 0x08
  -- MULMOD: Appendix H.2.
  | .mulmod => 0x09
  -- EXP: Appendix H.2.
  | .exp => 0x0a
  -- SIGNEXTEND: Appendix H.2.
  | .signextend => 0x0b
  -- LT: Appendix H.2.
  | .lt => 0x10
  -- GT: Appendix H.2.
  | .gt => 0x11
  -- SLT: Appendix H.2.
  | .slt => 0x12
  -- SGT: Appendix H.2.
  | .sgt => 0x13
  -- EQ: Appendix H.2.
  | .eq => 0x14
  -- ISZERO: Appendix H.2.
  | .iszero => 0x15
  -- AND: Appendix H.2.
  | .and => 0x16
  -- OR: Appendix H.2.
  | .or => 0x17
  -- XOR: Appendix H.2.
  | .xor => 0x18
  -- NOT: Appendix H.2.
  | .not => 0x19
  -- BYTE: Appendix H.2.
  | .byte => 0x1a
  -- SHL: EIP-145 §Specification.
  | .shl => 0x1b
  -- SHR: EIP-145 §Specification.
  | .shr => 0x1c
  -- SAR: EIP-145 §Specification.
  | .sar => 0x1d
  -- CLZ: EIP-7939 §Specification.
  | .clz => 0x1e
  -- KECCAK256: Appendix H.2.
  | .keccak256 => 0x20
  -- ADDRESS: Appendix H.2.
  | .address => 0x30
  -- BALANCE: Appendix H.2.
  | .balance => 0x31
  -- ORIGIN: Appendix H.2.
  | .origin => 0x32
  -- CALLER: Appendix H.2.
  | .caller => 0x33
  -- CALLVALUE: Appendix H.2.
  | .callvalue => 0x34
  -- CALLDATALOAD: Appendix H.2.
  | .calldataload => 0x35
  -- CALLDATASIZE: Appendix H.2.
  | .calldatasize => 0x36
  -- CALLDATACOPY: Appendix H.2.
  | .calldatacopy => 0x37
  -- CODESIZE: Appendix H.2.
  | .codesize => 0x38
  -- CODECOPY: Appendix H.2.
  | .codecopy => 0x39
  -- GASPRICE: Appendix H.2.
  | .gasprice => 0x3a
  -- EXTCODESIZE: Appendix H.2.
  | .extcodesize => 0x3b
  -- EXTCODECOPY: Appendix H.2.
  | .extcodecopy => 0x3c
  -- RETURNDATASIZE: EIP-211 §Specification.
  | .returndatasize => 0x3d
  -- RETURNDATACOPY: EIP-211 §Specification.
  | .returndatacopy => 0x3e
  -- EXTCODEHASH: EIP-1052 §Specification.
  | .extcodehash => 0x3f
  -- BLOCKHASH: Appendix H.2.
  | .blockhash => 0x40
  -- COINBASE: Appendix H.2.
  | .coinbase => 0x41
  -- TIMESTAMP: Appendix H.2.
  | .timestamp => 0x42
  -- NUMBER: Appendix H.2.
  | .number => 0x43
  -- PREVRANDAO: Appendix H.2, the byte of DIFFICULTY, which EIP-4399 keeps.
  | .prevrandao => 0x44
  -- GASLIMIT: Appendix H.2.
  | .gaslimit => 0x45
  -- CHAINID: EIP-1344 §Specification.
  | .chainid => 0x46
  -- SELFBALANCE: EIP-1884 §Specification.
  | .selfbalance => 0x47
  -- BASEFEE: EIP-3198 §Specification.
  | .basefee => 0x48
  -- BLOBHASH: `HASH_OPCODE_BYTE` of EIP-4844 §Parameters.
  | .blobhash => 0x49
  -- BLOBBASEFEE: EIP-7516 §Specification.
  | .blobbasefee => 0x4a
  -- SLOTNUM: EIP-7843 §Specification.
  | .slotnum => 0x4b
  -- POP: Appendix H.2.
  | .pop => 0x50
  -- MLOAD: Appendix H.2.
  | .mload => 0x51
  -- MSTORE: Appendix H.2.
  | .mstore => 0x52
  -- MSTORE8: Appendix H.2.
  | .mstore8 => 0x53
  -- SLOAD: Appendix H.2.
  | .sload => 0x54
  -- SSTORE: Appendix H.2.
  | .sstore => 0x55
  -- JUMP: Appendix H.2.
  | .jump => 0x56
  -- JUMPI: Appendix H.2.
  | .jumpi => 0x57
  -- PC: Appendix H.2.
  | .pc => 0x58
  -- MSIZE: Appendix H.2.
  | .msize => 0x59
  -- GAS: Appendix H.2.
  | .gas => 0x5a
  -- JUMPDEST: Appendix H.2.
  | .jumpdest => 0x5b
  -- TLOAD: EIP-1153 §Specification.
  | .tload => 0x5c
  -- TSTORE: EIP-1153 §Specification.
  | .tstore => 0x5d
  -- MCOPY: EIP-5656 §Specification.
  | .mcopy => 0x5e
  -- Appendix H.2: PUSH0 to PUSH32 are `0x5f` to `0x7f`, so PUSHn is `0x5f + n`.
  | .push n => (0x5f + n.val).toUInt8
  -- Appendix H.2: DUP1 to DUP16 are `0x80` to `0x8f`, so DUP(n + 1) is `0x80 + n`.
  | .dup n => (0x80 + n.val).toUInt8
  -- Appendix H.2: SWAP1 to SWAP16 are `0x90` to `0x9f`, so SWAP(n + 1) is `0x90 + n`.
  | .swap n => (0x90 + n.val).toUInt8
  -- Appendix H.2: LOG0 to LOG4 are `0xa0` to `0xa4`, so LOGn is `0xa0 + n`.
  | .log n => (0xa0 + n.val).toUInt8
  -- DUPN: EIP-8024 §Specification.
  | .dupn => 0xe6
  -- SWAPN: EIP-8024 §Specification.
  | .swapn => 0xe7
  -- EXCHANGE: EIP-8024 §Specification.
  | .exchange => 0xe8
  -- CREATE: Appendix H.2.
  | .create => 0xf0
  -- CALL: Appendix H.2.
  | .call => 0xf1
  -- CALLCODE: Appendix H.2.
  | .callcode => 0xf2
  -- RETURN: Appendix H.2.
  | .«return» => 0xf3
  -- DELEGATECALL: EIP-7 §Specification.
  | .delegatecall => 0xf4
  -- CREATE2: EIP-1014 §Specification.
  | .create2 => 0xf5
  -- STATICCALL: EIP-214 §Specification.
  | .staticcall => 0xfa
  -- REVERT: EIP-140 §Specification.
  | .revert => 0xfd
  -- SELFDESTRUCT: Appendix H.2.
  | .selfdestruct => 0xff

/-- The fork that adds an opcode.

Each EIP below gives the opcode in its specification. -/
def since : Op → Fork
  -- EIP-7 adds DELEGATECALL at Homestead.
  | .delegatecall => .homestead
  -- At Byzantium: EIP-211 adds RETURNDATASIZE and RETURNDATACOPY.
  --
  -- EIP-214 adds STATICCALL, and EIP-140 REVERT.
  | .returndatasize | .returndatacopy | .staticcall | .revert => .byzantium
  -- EIP-145 adds SHL, SHR and SAR, EIP-1052 EXTCODEHASH and EIP-1014 CREATE2, at Constantinople.
  | .shl | .shr | .sar | .extcodehash | .create2 => .constantinople
  -- EIP-1344 adds CHAINID and EIP-1884 SELFBALANCE, at Istanbul.
  | .chainid | .selfbalance => .istanbul
  -- EIP-3198 adds BASEFEE at London.
  | .basefee => .london
  -- EIP-3855 adds PUSH0 at Shapella, and the other pushes date from Frontier.
  | .push n => if n = 0 then .shapella else .frontier
  -- EIP-4844 adds BLOBHASH, EIP-7516 BLOBBASEFEE and EIP-5656 MCOPY, at Dencun.
  --
  -- EIP-1153 adds TLOAD and TSTORE, at Dencun too.
  | .blobhash | .blobbasefee | .tload | .tstore | .mcopy => .dencun
  -- EIP-7939 adds CLZ at Fusaka.
  | .clz => .fusaka
  -- EIP-7843 adds SLOTNUM, and EIP-8024 DUPN, SWAPN and EXCHANGE, at Glamsterdam.
  | .slotnum | .dupn | .swapn | .exchange => .glamsterdam
  -- Every other opcode dates from Frontier, PREVRANDAO under the name DIFFICULTY until Paris.
  | _ => .frontier

/-- The opcode of a byte, at the fork that adds that opcode or later, or none. -/
def decode (byte : UInt8) : Option Op :=
  let b := byte.toNat
  -- Appendix H.2: PUSH0 to PUSH32 are `0x5f` to `0x7f`, so PUSHn is `0x5f + n`.
  if h : 0x5f ≤ b ∧ b ≤ 0x7f then some (.push ⟨b - 0x5f, by omega⟩)
  -- DUP1 to DUP16 are `0x80` to `0x8f`, so DUP(n + 1) is `0x80 + n`.
  else if h : 0x80 ≤ b ∧ b ≤ 0x8f then some (.dup ⟨b - 0x80, by omega⟩)
  -- SWAP1 to SWAP16 are `0x90` to `0x9f`, so SWAP(n + 1) is `0x90 + n`.
  else if h : 0x90 ≤ b ∧ b ≤ 0x9f then some (.swap ⟨b - 0x90, by omega⟩)
  -- LOG0 to LOG4 are `0xa0` to `0xa4`, so LOGn is `0xa0 + n`.
  else if h : 0xa0 ≤ b ∧ b ≤ 0xa4 then some (.log ⟨b - 0xa0, by omega⟩)
  -- Each other byte that Appendix H.2 or a later EIP gives to an opcode.
  else match b with
    | 0x00 => some .stop
    | 0x01 => some .add
    | 0x02 => some .mul
    | 0x03 => some .sub
    | 0x04 => some .div
    | 0x05 => some .sdiv
    | 0x06 => some .mod
    | 0x07 => some .smod
    | 0x08 => some .addmod
    | 0x09 => some .mulmod
    | 0x0a => some .exp
    | 0x0b => some .signextend
    | 0x10 => some .lt
    | 0x11 => some .gt
    | 0x12 => some .slt
    | 0x13 => some .sgt
    | 0x14 => some .eq
    | 0x15 => some .iszero
    | 0x16 => some .and
    | 0x17 => some .or
    | 0x18 => some .xor
    | 0x19 => some .not
    | 0x1a => some .byte
    | 0x1b => some .shl
    | 0x1c => some .shr
    | 0x1d => some .sar
    | 0x1e => some .clz
    | 0x20 => some .keccak256
    | 0x30 => some .address
    | 0x31 => some .balance
    | 0x32 => some .origin
    | 0x33 => some .caller
    | 0x34 => some .callvalue
    | 0x35 => some .calldataload
    | 0x36 => some .calldatasize
    | 0x37 => some .calldatacopy
    | 0x38 => some .codesize
    | 0x39 => some .codecopy
    | 0x3a => some .gasprice
    | 0x3b => some .extcodesize
    | 0x3c => some .extcodecopy
    | 0x3d => some .returndatasize
    | 0x3e => some .returndatacopy
    | 0x3f => some .extcodehash
    | 0x40 => some .blockhash
    | 0x41 => some .coinbase
    | 0x42 => some .timestamp
    | 0x43 => some .number
    | 0x44 => some .prevrandao
    | 0x45 => some .gaslimit
    | 0x46 => some .chainid
    | 0x47 => some .selfbalance
    | 0x48 => some .basefee
    | 0x49 => some .blobhash
    | 0x4a => some .blobbasefee
    | 0x4b => some .slotnum
    | 0x50 => some .pop
    | 0x51 => some .mload
    | 0x52 => some .mstore
    | 0x53 => some .mstore8
    | 0x54 => some .sload
    | 0x55 => some .sstore
    | 0x56 => some .jump
    | 0x57 => some .jumpi
    | 0x58 => some .pc
    | 0x59 => some .msize
    | 0x5a => some .gas
    | 0x5b => some .jumpdest
    | 0x5c => some .tload
    | 0x5d => some .tstore
    | 0x5e => some .mcopy
    | 0xe6 => some .dupn
    | 0xe7 => some .swapn
    | 0xe8 => some .exchange
    | 0xf0 => some .create
    | 0xf1 => some .call
    | 0xf2 => some .callcode
    | 0xf3 => some .«return»
    | 0xf4 => some .delegatecall
    | 0xf5 => some .create2
    | 0xfa => some .staticcall
    | 0xfd => some .revert
    | 0xff => some .selfdestruct
    -- Any other byte, INVALID at `0xfe` among them, has `delta_w = ∅`, so `Z` of §9.4.2 holds.
    | _ => none

/-- The opcode of a byte at a fork, or none when the fork has no opcode with that byte. -/
def ofByte (fork : Fork) (byte : UInt8) : Option Op :=
  -- A byte names an opcode only from the fork that adds that opcode.
  --
  -- Before that fork, the byte is no instruction.
  --
  -- No fork up to Glamsterdam removes an opcode or gives a byte to another opcode.
  (decode byte).filter fun op => op.since ≤ fork

end Op

end EthLib.Execution.Evm
