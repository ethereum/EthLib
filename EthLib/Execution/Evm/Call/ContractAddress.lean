module

public import EthLib.Base.Address
public import EthLib.Cryptography.Hash.Keccak
public import EthLib.Serialization.Rlp.Codec

/-!
# `Evm.Call.ContractAddress`

The address `ADDR` of a new contract, by §7 of the [Yellow Paper][yp] and [EIP-1014][eip1014].

The comments write the paper's symbols in ASCII: `zeta` is the salt, `KEC` is Keccak-256.

[yp]: https://github.com/ethereum/yellowpaper/blob/efc5f9a1f356cba376c978eedb63cb0363c2aa85/Paper.tex
[eip1014]: https://eips.ethereum.org/EIPS/eip-1014#specification
-/

@[expose] public section

namespace EthLib.Execution.Evm

open EthLib.Base (Address U256)
open EthLib.Serialization.Rlp
open EthLib.Cryptography.Hash.Keccak (keccak256)

/-- The preimage `L_A(s, n, zeta, i)` of CREATE, with no salt: `RLP((s, n))` (§7). -/
def createPreimage (sender : Address) (nonce : Nat) : Except RlpError ByteArray :=
  -- The RLP list of the sender `s` and the nonce `n` (§7, Appendix B); every `n < 2^256` encodes.
  encode (.list [Codec.toItem sender, Codec.toItem nonce])

/-- The address `ADDR(s, n, zeta, i)` of the contract that CREATE makes at the nonce `n` (§7). -/
def createAddress (sender : Address) (nonce : Nat) : Except RlpError Address := do
  -- `B_{96..255}(KEC(L_A(s, n, zeta, i)))` (§7), with `n` the nonce before the creation grows it.
  return Address.ofHash (keccak256 (← createPreimage sender nonce))

/-- The preimage `L_A(s, n, zeta, i) = (255) . s . zeta . KEC(i)` of CREATE2 (§7, EIP-1014). -/
def create2Preimage (sender : Address) (salt : U256) (initCodeHash : Vector UInt8 32) :
    ByteArray :=
  -- The byte `0xff`, the first of 85 (EIP-1014, Specification).
  ({ data := #[0xff] } : ByteArray) ++
    -- The 20 bytes of the sender `s` (§7).
    ({ data := sender.toArray } : ByteArray) ++
    -- The salt `zeta`, 32 bytes big-endian (§7).
    ({ data := (U256.toBeBytes salt).toArray } : ByteArray) ++
    -- The 32 bytes of the hash `KEC(i)` of the init code (§7).
    ({ data := initCodeHash.toArray } : ByteArray)

/-- The address `ADDR(s, n, zeta, i)` of the contract that CREATE2 makes (§7, EIP-1014). -/
def create2Address (sender : Address) (salt : U256) (initCode : ByteArray) : Address :=
  -- `B_{96..255}(KEC(L_A(s, n, zeta, i)))` (§7): the last 20 bytes of the hash (EIP-1014).
  Address.ofHash (keccak256 (create2Preimage sender salt (keccak256 initCode)))

end EthLib.Execution.Evm
