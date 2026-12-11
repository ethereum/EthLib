module

public import EthLib.Cryptography.Hash.Keccak

/-!
# `Hash.Keccak.Lanes`

A lane as its 8 bytes, least significant first, and back.

FIPS 202 §3.1.2 puts bit `z` of a lane at bit `z` of its part of the state string.

Appendix B.1 reads each byte of a string least significant bit first.

So byte `k` of a lane is its bits `8k` to `8k + 7`.
-/

@[expose] public section

namespace EthLib.Cryptography.Hash.Keccak

open EthLib.Base (Bytes8 bytesOfVector)

/-- The 8 bytes of a lane, least significant first: byte `k` is bits `8k` to `8k + 7`. -/
def toLEBytes (v : UInt64) : Bytes8 :=
  ⟨(Internal.bytesOfLane v).toArray, rfl⟩

/-- The lane of 8 bytes, least significant first: byte `k` gives bits `8k` to `8k + 7`. -/
def ofLEBytes (b : Bytes8) : UInt64 :=
  Internal.laneAt (bytesOfVector b) 0

end EthLib.Cryptography.Hash.Keccak
