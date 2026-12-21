module

public import EthLib.Base.Address
public import EthLib.Base.Hash32
public import EthLib.Serialization.Rlp.FieldTuple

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

/-- Yellow Paper §4.4.1: a log is the RLP list of `O = (O_a, O_t, O_d)`. -/
instance : Codec Log := .ofFieldTuple
  -- The 20-byte address, the list of 32-byte topics, and the data.
  (fun l => (l.address, l.topics, l.data))
  (fun (address, topics, data) => { address, topics, data })

end EthLib.Execution.Blocks
