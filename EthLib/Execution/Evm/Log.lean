module

public import EthLib.Base.Address
public import EthLib.Base.Hash32
public import EthLib.Serialization.Rlp.Fields

/-!
# `Evm.Log`

A log: an address, a list of topics and free data, which a LOG instruction writes.

Its RLP form is the list `[address, topics, data]`.

Section 4.4.1 of the Yellow Paper, Shanghai version, defines it: [`Paper.tex`][yp].

[yp]: https://github.com/ethereum/yellowpaper/blob/efc5f9a1f356cba376c978eedb63cb0363c2aa85/Paper.tex
-/

@[expose] public section

namespace EthLib.Execution.Blocks

open EthLib.Base
open EthLib.Serialization.Rlp

/-- A log entry. -/
structure Log where
  /-- The account whose code wrote the log. -/
  address : Address
  /-- The topics that a reader can filter on. -/
  topics : List Hash32
  /-- The data of the log. -/
  data : ByteArray

/-- A log is the list of exactly its three fields, in order.

A byte string, a list of another length or a field that its codec rejects fails. -/
instance : Codec Log where
  -- Yellow Paper §4.4.1: `O = (O_a, O_t, O_d)`.
  toItem l := .list [Codec.toItem l.address, Codec.toItem l.topics, Codec.toItem l.data]
  -- Yellow Paper §4.4.1: a list of exactly the three fields of `O`, read in order.
  ofItem := Item.decodeFields <| Log.mk
    -- `O_a`, the address of the logger, 20 bytes.
    <$> .field
    -- `O_t`, the list of topics, each 32 bytes.
    <*> .field
    -- `O_d`, the data, any number of bytes.
    <*> .field

end EthLib.Execution.Blocks
