module

public import EthLib.Networking.Devp2p.P2p

/-!
# `Execution.Network.Protocol`

The versions of eth, the message IDs of each version, and the version that two peers negotiate.

The source is [`execution/eth.md`][eth] of the devp2p specifications, with its change log.

[eth]: https://github.com/ethereum/devp2p/blob/9a2eb4d5b9f652063eb28e55753fb877a311e07d/execution/eth.md

EthLib specifies the versions from eth/68 on, which nodes of every current fork speak.

- eth/68, [EIP-5793](https://eips.ethereum.org/EIPS/eip-5793), status Final.
- eth/69, [EIP-7642](https://eips.ethereum.org/EIPS/eip-7642), status Final.
- eth/70, [EIP-7975][eip-7975], status Last Call.
- eth/71, [EIP-8159][eip-8159], status Last Call.
- eth/72, [EIP-8070][eip-8070], status Last Call.

[eip-7975]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-7975.md
[eip-8159]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-8159.md
[eip-8070]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-8070.md
-/

@[expose] public section

namespace EthLib.Execution.Network

open EthLib.Networking.Devp2p

/-- A version of the eth capability. -/
inductive EthVersion where
  /-- eth/68: transaction announcements carry types and sizes. -/
  | eth68
  /-- eth/69: Status carries the block range, BlockRangeUpdate appears, receipts lose the bloom. -/
  | eth69
  /-- eth/70: a peer can request and send part of the receipts of a block. -/
  | eth70
  /-- eth/71: peers exchange block access lists. -/
  | eth71
  /-- eth/72: transaction announcements carry the cells of blobs, and peers exchange cells. -/
  | eth72
  deriving DecidableEq, Repr

namespace EthVersion

/-- A version is before another when it comes earlier in the list. -/
instance : LT EthVersion := ⟨fun a b => a.ctorIdx < b.ctorIdx⟩

/-- A version is at or before another when it comes no later in the list. -/
instance : LE EthVersion := ⟨fun a b => a.ctorIdx ≤ b.ctorIdx⟩

instance (a b : EthVersion) : Decidable (a < b) := Nat.decLt _ _

instance (a b : EthVersion) : Decidable (a ≤ b) := Nat.decLe _ _

/-- The version number, as a node announces it in Hello and in Status.

The numbers are the headings eth/68 to eth/72 of [§Change Log][log].

[log]: https://github.com/ethereum/devp2p/blob/9a2eb4d5b9f652063eb28e55753fb877a311e07d/execution/eth.md#change-log -/
def number : EthVersion → Nat
  | eth68 => 68
  | eth69 => 69
  | eth70 => 70
  | eth71 => 71
  | eth72 => 72

/-- The version with a number, if EthLib specifies one. -/
def ofNumber? : Nat → Option EthVersion
  | 68 => some eth68
  | 69 => some eth69
  | 70 => some eth70
  | 71 => some eth71
  | 72 => some eth72
  | _ => none

/--
The number of message IDs of a version: its highest message ID plus one.

- eth/68 ends with Receipts (0x10).
- eth/69 adds BlockRangeUpdate (0x11), and eth/70 adds no message.
- eth/71 adds GetBlockAccessLists (0x12) and BlockAccessLists (0x13).
- eth/72 adds GetCells (0x14) and Cells (0x15).

The IDs are the headings of [§Protocol Messages][messages].

The versions are in [§Change Log][log].

[messages]: https://github.com/ethereum/devp2p/blob/9a2eb4d5b9f652063eb28e55753fb877a311e07d/execution/eth.md#protocol-messages
[log]: https://github.com/ethereum/devp2p/blob/9a2eb4d5b9f652063eb28e55753fb877a311e07d/execution/eth.md#change-log
-/
def messageCount : EthVersion → Nat
  | eth68 => 0x11
  | eth69 | eth70 => 0x12
  | eth71 => 0x14
  | eth72 => 0x16

end EthVersion

/-- The name of the capability, `eth` in ASCII, from the first paragraph of [`eth.md`][eth].

[eth]: https://github.com/ethereum/devp2p/blob/9a2eb4d5b9f652063eb28e55753fb877a311e07d/execution/eth.md#ethereum-wire-protocol-eth -/
def ETH_NAME : ByteArray := ⟨#[0x65, 0x74, 0x68]⟩

/-- The capability of a version, as a node lists it in Hello. -/
def EthVersion.capability (v : EthVersion) : Capability := { name := ETH_NAME, version := v.number }

/-- The number of message IDs of a capability, for the multiplexing of RLPx.

A capability takes as many message IDs as its highest message ID plus one.

It is the count of an eth version that EthLib specifies, and 0 for any other capability. -/
def ethLength (c : Capability) : Nat :=
  -- rlpx.md, Message ID-based Multiplexing: each capability states how many message IDs it needs.
  --
  -- A version of eth that EthLib does not specify takes none here.
  if c.name = ETH_NAME then ((EthVersion.ofNumber? c.version).map (·.messageCount)).getD 0
  else 0

/-- The version of eth that two peers negotiate from their Hello lists, if EthLib specifies it.

The rule is the last sentence of [§Message ID-based Multiplexing][mux] of `rlpx.md`.

The versions that EthLib specifies, eth/68 to eth/72, are headings of [§Change Log][log].

[mux]: https://github.com/ethereum/devp2p/blob/9a2eb4d5b9f652063eb28e55753fb877a311e07d/transport/rlpx.md#message-id-based-multiplexing
[log]: https://github.com/ethereum/devp2p/blob/9a2eb4d5b9f652063eb28e55753fb877a311e07d/execution/eth.md#change-log -/
def negotiatedVersion (ours theirs : List Capability) : Option EthVersion :=
  -- Of the versions of eth that both lists share, the shared capabilities keep the highest.
  ((sharedCapabilities ours theirs).find? (·.name = ETH_NAME)).bind
    -- A highest shared version that EthLib does not specify, such as eth/67 or eth/73, gives none.
    fun c => EthVersion.ofNumber? c.version

end EthLib.Execution.Network
