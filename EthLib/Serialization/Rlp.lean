module

public import EthLib.Serialization.Rlp.Item
public import EthLib.Serialization.Rlp.Encode
public import EthLib.Serialization.Rlp.Decode
public import EthLib.Serialization.Rlp.Scalar
public import EthLib.Serialization.Rlp.Codec
public import EthLib.Serialization.Rlp.FieldTuple

/-!
# `EthLib.Serialization.Rlp`

Recursive Length Prefix (RLP), the serialization of the execution layer.

Source: Appendix B of the Yellow Paper, Shanghai version, in [`Paper.tex` at `efc5f9a`][paper].

- `Rlp/Item` holds the items, the errors, and the big-endian bytes of a number.
- `Rlp/Encode` holds the encoding.
- `Rlp/Decode` holds the strict decoding.
- `Rlp/Scalar` holds the strict decoding of a scalar.
- `Rlp/Codec` holds the RLP form of typed values.
- `Rlp/FieldTuple` holds the codec of a structure written as the list of its fields.

The proofs about them mirror this layout under `EthLib.Serialization.Proofs.Rlp`.

[paper]: https://github.com/ethereum/yellowpaper/blob/efc5f9a1f356cba376c978eedb63cb0363c2aa85/Paper.tex
-/
