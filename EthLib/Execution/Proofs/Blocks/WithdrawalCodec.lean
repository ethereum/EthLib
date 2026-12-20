module

public import EthLib.Execution.Blocks.Withdrawal
public import EthLib.Serialization.Proofs.Rlp.FieldTuple

/-!
# Proofs: the codec of a withdrawal

The RLP codec of a withdrawal is lawful.

So a withdrawal decodes from exactly one byte string, its encoding.
-/

@[expose] public section

namespace EthLib.Execution.Blocks

open EthLib.Base
open EthLib.Serialization.Rlp

-- EIP-4895: a withdrawal and its tuple of four fields each rebuild the other.
instance : LawfulCodec Withdrawal := LawfulCodec.ofFieldTuple _ _ (fun _ => rfl) (fun _ => rfl)

end EthLib.Execution.Blocks
