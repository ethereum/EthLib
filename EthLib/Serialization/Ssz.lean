module

public import EthLib.Serialization.Ssz.Type.Desc
public import EthLib.Serialization.Ssz.Type.Bounds
public import EthLib.Serialization.Ssz.Type.Value
public import EthLib.Serialization.Ssz.Type.Valid
public import EthLib.Serialization.Ssz.Type.Default
public import EthLib.Serialization.Ssz.Type.Paths
public import EthLib.Serialization.Ssz.Error
public import EthLib.Serialization.Ssz.Packing
public import EthLib.Serialization.Ssz.Codec.Serialize
public import EthLib.Serialization.Ssz.Codec.Deserialize
public import EthLib.Serialization.Ssz.Codec.Layout
public import EthLib.Serialization.Ssz.Codec.Json
public import EthLib.Serialization.Ssz.Codec.HexBytes
public import EthLib.Serialization.Ssz.Codec.Root
public import EthLib.Serialization.Ssz.Codec.Proof
public import EthLib.Serialization.Ssz.Merkle.Chunk
public import EthLib.Serialization.Ssz.Merkle.Merkleize
public import EthLib.Serialization.Ssz.Merkle.Tree
public import EthLib.Serialization.Ssz.Merkle.Gindex
public import EthLib.Serialization.Ssz.Merkle.Verify
public import EthLib.Serialization.Ssz.Merkle.Branch
public import EthLib.Serialization.Ssz.Typed.Class
public import EthLib.Serialization.Ssz.Typed.Basic
public import EthLib.Serialization.Ssz.Typed.Choice
public import EthLib.Serialization.Ssz.Typed.Collections
public import EthLib.Serialization.Ssz.Typed.Container
public import EthLib.Serialization.Ssz.Typed.ForkKind
public import EthLib.Serialization.Ssz.Typed.Gindex
public import EthLib.Serialization.Ssz.Typed.Since
public import EthLib.Serialization.Ssz.Typed.Text
public import EthLib.Serialization.Ssz.Typed.Union
public import EthLib.Serialization.Ssz.Typed.Rooted
public import EthLib.Serialization.Ssz.Typed.RootedList
public import EthLib.Serialization.Ssz.Typed.RootedValue

/-!
# `EthLib.Serialization.Ssz`

Simple Serialize (SSZ), the serialization and merkleization of the consensus layer.

Source: the SSZ specification in [`ethereum/ssz-specs`](https://github.com/ethereum/ssz-specs).

Progressive lists follow [EIP-7916][eip-7916].

Progressive containers follow [EIP-7495][eip-7495].

Compatible unions follow [EIP-8016][eip-8016].

- `Ssz/Type`: declarations, values, well-formedness, defaults and paths.
- `Ssz/Codec`: serialization, deserialization, layouts, roots and proofs.
- `Ssz/Merkle`: bounded and progressive trees, indices and verification.
- `Ssz/Typed`: Lean types as SSZ types, encoded and rooted through the codec.

Hashing uses SHA-256.

The proofs about these definitions mirror this layout under `EthLib.Serialization.Proofs.Ssz`.

[eip-7916]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-7916.md
[eip-7495]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-7495.md
[eip-8016]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-8016.md
-/
