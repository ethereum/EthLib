module

public import EthLib.Base.Fork

/-!
# `Evm.Op`

The opcodes of the EVM, from Frontier to Hegotá.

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
  | stop
  | add
  | mul
  | sub
  | div
  | sdiv
  | mod
  | smod
  | addmod
  | mulmod
  | exp
  | signextend
  | lt
  | gt
  | slt
  | sgt
  | eq
  | iszero
  | and
  | or
  | xor
  | not
  | byte
  | shl
  | shr
  | sar
  | clz
  | keccak256
  | address
  | balance
  | origin
  | caller
  | callvalue
  | calldataload
  | calldatasize
  | calldatacopy
  | codesize
  | codecopy
  | gasprice
  | extcodesize
  | extcodecopy
  | returndatasize
  | returndatacopy
  | extcodehash
  | blockhash
  | coinbase
  | timestamp
  | number
  /-- PREVRANDAO, which is DIFFICULTY before Paris, by EIP-4399. -/
  | prevrandao
  | gaslimit
  | chainid
  | selfbalance
  | basefee
  | blobhash
  | blobbasefee
  /-- SLOTNUM, which pushes the slot of the block, by EIP-7843. -/
  | slotnum
  | pop
  | mload
  | mstore
  | mstore8
  | sload
  | sstore
  | jump
  | jumpi
  | pc
  | msize
  | gas
  | jumpdest
  | tload
  | tstore
  /-- VOUCH writes a vouch for ECRECOVER under EIP-8565. -/
  | vouch
  | mcopy
  /-- PUSHn, which pushes the next `n` bytes of code, for `n` from 0 to 32. -/
  | push (n : Fin 33)
  /-- DUP(n + 1), which copies the item at depth `n` of the stack to its top. -/
  | dup (n : Fin 16)
  /-- SWAP(n + 1), which exchanges the top of the stack with the item at depth `n + 1`. -/
  | swap (n : Fin 16)
  /-- LOGn, which emits a log with `n` topics, for `n` from 0 to 4. -/
  | log (n : Fin 5)
  /-- DUPN, which copies an item deeper than DUP16 reaches, by EIP-8024. -/
  | dupn
  /-- SWAPN, which exchanges the top with an item deeper than SWAP16 reaches, by EIP-8024. -/
  | swapn
  /-- EXCHANGE, which exchanges two items below the top, by EIP-8024. -/
  | exchange
  /-- SETSELFDELEGATE, which delegates the current account and disables its key, by EIP-7851. -/
  | setselfdelegate
  | create
  | call
  | callcode
  | «return»
  | delegatecall
  | create2
  | staticcall
  | revert
  | selfdestruct
  /-- APPROVE, which approves execution or payment of a frame transaction, by EIP-8141. -/
  | approve
  /-- TXPARAM, which pushes a value of the frame transaction, by EIP-8141. -/
  | txparam
  /-- FRAMEDATALOAD, which pushes a word of the data of a frame, by EIP-8141. -/
  | framedataload
  /-- FRAMEDATACOPY, which copies the data of a frame to memory, by EIP-8141. -/
  | framedatacopy
  /-- FRAMEPARAM, which pushes a value of a frame, by EIP-8141. -/
  | frameparam
  /-- HASCLAIM, which tests whether a proof frame proves a claim, by EIP-8141. -/
  | hasclaim
  /-- TXTRACE, which pushes a value of the net change of the transaction, by EIP-7906. -/
  | txtrace
  /-- EVENTDATACOPY, which copies the data of an event of the transaction to memory, by EIP-7906. -/
  | eventdatacopy
  deriving DecidableEq, Repr

namespace Op

/-- The byte of an opcode. -/
def toByte : Op → UInt8
  -- The bytes of Appendix H.2.
  --
  -- The EIP that adds a later opcode gives its byte.
  | .stop => 0x00
  | .add => 0x01
  | .mul => 0x02
  | .sub => 0x03
  | .div => 0x04
  | .sdiv => 0x05
  | .mod => 0x06
  | .smod => 0x07
  | .addmod => 0x08
  | .mulmod => 0x09
  | .exp => 0x0a
  | .signextend => 0x0b
  | .lt => 0x10
  | .gt => 0x11
  | .slt => 0x12
  | .sgt => 0x13
  | .eq => 0x14
  | .iszero => 0x15
  | .and => 0x16
  | .or => 0x17
  | .xor => 0x18
  | .not => 0x19
  | .byte => 0x1a
  | .shl => 0x1b
  | .shr => 0x1c
  | .sar => 0x1d
  | .clz => 0x1e
  | .keccak256 => 0x20
  | .address => 0x30
  | .balance => 0x31
  | .origin => 0x32
  | .caller => 0x33
  | .callvalue => 0x34
  | .calldataload => 0x35
  | .calldatasize => 0x36
  | .calldatacopy => 0x37
  | .codesize => 0x38
  | .codecopy => 0x39
  | .gasprice => 0x3a
  | .extcodesize => 0x3b
  | .extcodecopy => 0x3c
  | .returndatasize => 0x3d
  | .returndatacopy => 0x3e
  | .extcodehash => 0x3f
  | .blockhash => 0x40
  | .coinbase => 0x41
  | .timestamp => 0x42
  | .number => 0x43
  | .prevrandao => 0x44
  | .gaslimit => 0x45
  | .chainid => 0x46
  | .selfbalance => 0x47
  | .basefee => 0x48
  | .blobhash => 0x49
  | .blobbasefee => 0x4a
  | .slotnum => 0x4b
  | .pop => 0x50
  | .mload => 0x51
  | .mstore => 0x52
  | .mstore8 => 0x53
  | .sload => 0x54
  | .sstore => 0x55
  | .jump => 0x56
  | .jumpi => 0x57
  | .pc => 0x58
  | .msize => 0x59
  | .gas => 0x5a
  | .jumpdest => 0x5b
  | .tload => 0x5c
  | .tstore => 0x5d
  | .vouch => 0xa5
  | .mcopy => 0x5e
  -- Appendix H.2: PUSH0 to PUSH32 are `0x5f` to `0x7f`, so PUSHn is `0x5f + n`.
  | .push n => (0x5f + n.val).toUInt8
  -- DUP1 to DUP16 are `0x80` to `0x8f`, so DUP(n + 1) is `0x80 + n`.
  | .dup n => (0x80 + n.val).toUInt8
  -- SWAP1 to SWAP16 are `0x90` to `0x9f`, so SWAP(n + 1) is `0x90 + n`.
  | .swap n => (0x90 + n.val).toUInt8
  -- LOG0 to LOG4 are `0xa0` to `0xa4`, so LOGn is `0xa0 + n`.
  | .log n => (0xa0 + n.val).toUInt8
  | .dupn => 0xe6
  | .swapn => 0xe7
  | .exchange => 0xe8
  -- EIP-7851 gives SETSELFDELEGATE the byte 0xa7.
  | .setselfdelegate => 0xa7
  | .create => 0xf0
  | .call => 0xf1
  | .callcode => 0xf2
  | .«return» => 0xf3
  | .delegatecall => 0xf4
  | .create2 => 0xf5
  | .staticcall => 0xfa
  | .revert => 0xfd
  | .selfdestruct => 0xff
  -- EIP-8141 gives the bytes of APPROVE and of the introspection instructions.
  | .approve => 0xaa
  | .txparam => 0xb0
  | .framedataload => 0xb1
  | .framedatacopy => 0xb2
  | .frameparam => 0xb3
  | .hasclaim => 0xb4
  -- EIP-7906 gives the bytes of TXTRACE and EVENTDATACOPY.
  | .txtrace => 0xb6
  | .eventdatacopy => 0xb7

/-- The fork that adds an opcode. -/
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
  -- EIP-8565 adds VOUCH at Hegotá.
  | .vouch => .hegota
  -- EIP-7939 adds CLZ at Fusaka.
  | .clz => .fusaka
  -- EIP-7843 adds SLOTNUM, and EIP-8024 DUPN, SWAPN and EXCHANGE, at Glamsterdam.
  | .slotnum | .dupn | .swapn | .exchange => .glamsterdam
  -- EIP-8141 adds APPROVE and the introspection of frame transactions at Hegotá.
  | .approve | .txparam | .framedataload | .framedatacopy | .frameparam
  | .hasclaim => .hegota
  -- EIP-7906 adds TXTRACE and EVENTDATACOPY at the provisional fork.
  | .txtrace | .eventdatacopy => .provisional
  -- EIP-7851 adds SETSELFDELEGATE at Hegotá, the fork of hegota-devnet-0.
  | .setselfdelegate => .hegota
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
    | 0xa5 => some .vouch
    | 0x5e => some .mcopy
    | 0xe6 => some .dupn
    | 0xe7 => some .swapn
    | 0xe8 => some .exchange
    | 0xa7 => some .setselfdelegate
    | 0xf0 => some .create
    | 0xf1 => some .call
    | 0xf2 => some .callcode
    | 0xf3 => some .«return»
    | 0xf4 => some .delegatecall
    | 0xf5 => some .create2
    | 0xfa => some .staticcall
    | 0xfd => some .revert
    | 0xff => some .selfdestruct
    -- EIP-8141.
    | 0xaa => some .approve
    | 0xb0 => some .txparam
    | 0xb1 => some .framedataload
    | 0xb2 => some .framedatacopy
    | 0xb3 => some .frameparam
    | 0xb4 => some .hasclaim
    -- EIP-7906.
    | 0xb6 => some .txtrace
    | 0xb7 => some .eventdatacopy
    -- Any other byte, INVALID at `0xfe` among them, has `delta_w = ∅`, so `Z` of §9.4.2 holds.
    | _ => none

/-- The opcode of a byte at a fork, or none when the fork has no opcode with that byte. -/
def ofByte (fork : Fork) (byte : UInt8) : Option Op :=
  -- A byte names an opcode only from the fork that adds that opcode.
  --
  -- Before that fork, the byte is no instruction.
  --
  -- No fork up to Hegotá removes an opcode or gives a byte to another opcode.
  (decode byte).filter fun op => op.since ≤ fork

/-- Whether a verifier in the pure context of a proof frame may run the opcode.

The rest read the call, other accounts, the chain, the block or the transaction, or call code.

[EIP-8141][eip-8141] lists them, and bans every opcode that a later EIP adds unless it says so.

The writes are admitted: they halt as in any static call, and SELFDESTRUCT reverts.

STATICCALL is admitted, and its step checks that it calls an allowed precompile.

[eip-8141]: https://github.com/ethereum/EIPs/blob/4ac9c0fd0002975c199cfdecc49f9c025d036bd6/EIPS/eip-8141.md#pure-context
-/
def pureAdmitted : Op → Bool
  -- Arithmetic, comparisons, bits and hashing: `0x00` to `0x0b`, `0x10` to `0x1e`, `0x20`.
  | .stop | .add | .mul | .sub | .div | .sdiv | .mod | .smod | .addmod | .mulmod | .exp
  | .signextend | .lt | .gt | .slt | .sgt | .eq | .iszero | .and | .or | .xor | .not | .byte
  | .shl | .shr | .sar | .clz | .keccak256 => true
  -- The input, which CALLVALUE gives as zero, the own code and the returned data.
  | .callvalue | .calldataload | .calldatasize | .calldatacopy | .codesize | .codecopy
  | .returndatasize | .returndatacopy => true
  -- The stack, memory and control flow.
  | .pop | .mload | .mstore | .mstore8 | .jump | .jumpi | .pc | .msize | .gas | .jumpdest
  | .mcopy | .push _ | .dup _ | .swap _ | .dupn | .swapn | .exchange | .«return» | .revert => true
  -- A call to a precompile.
  | .staticcall => true
  -- The writes, which halt in a static call; SELFDESTRUCT reverts.
  | .sstore | .tstore | .log _ | .create | .create2 | .selfdestruct => true
  | _ => false

end Op

end EthLib.Execution.Evm
