module

public import EthLib.Execution.Blocks.Receipt
public import EthLib.Execution.Blocks.Withdrawal
public import EthLib.Execution.Trie.Root

/-!
# `Blocks.Roots`

The roots of the lists of a block body: its transactions, its receipts and its withdrawals.

Section 4.4.2 of the Yellow Paper, Shanghai version, "Holistic Validity", defines all three.

It defines them in equation (35), with the pairs of (36) to (38), in [`Paper.tex`][yp].

[EIP-2718][eip-2718] makes the value of a typed transaction or receipt its typed bytes.

[EIP-4895][eip-4895] adds the withdrawals root at Shapella.

[yp]: https://github.com/ethereum/yellowpaper/blob/efc5f9a1f356cba376c978eedb63cb0363c2aa85/Paper.tex
[eip-2718]: https://eips.ethereum.org/EIPS/eip-2718#transactions
[eip-4895]: https://eips.ethereum.org/EIPS/eip-4895#specification
-/

@[expose] public section

namespace EthLib.Execution.Blocks

open EthLib.Base
open EthLib.Execution.Trie
open EthLib.Execution.Transactions
open EthLib.Serialization.Rlp
open EthLib.Cryptography.Hash.Keccak (keccak256)

/-- The entries of the trie of a list: the RLP encoding of each index, and the item there.

The key of the item at index `i`, from 0, is the RLP encoding of `i`.

Its value is the bytes of the item. -/
def indexedEntries (values : List ByteArray) : Except RlpError (List (ByteArray × ByteArray)) :=
  -- Yellow Paper (35) to (38): `RLP(k)` and the encoded item `k`, for each `k < ||values||`.
  --
  -- The indices `0, 1, ..., ||values|| - 1`, each zipped with its item.
  (List.range values.length).zip values
    -- Each pair is the RLP encoding of its index and the item itself.
    |>.mapM fun (index, value) => do
      return (← Codec.encode index, value)

/-- The root of a list: the root of the plain trie of its indexed entries.

The hash may answer inside a monad, as for the root of a trie. -/
def indexedRootM {m : Type → Type} [Monad m] (hash : ByteArray → m Hash32)
    (values : List ByteArray) : ExceptT TrieError m Hash32 := do
  -- `TRIE` of Yellow Paper (206), Appendix D, over those pairs, whose keys are not hashed first.
  rootM hash ⟨false, ← ((indexedEntries values).mapError .rlp : Except TrieError _)⟩

/-- The root of a list, with the hash `KEC` of the Yellow Paper: Keccak-256. -/
def indexedRoot (values : List ByteArray) : Except TrieError Hash32 :=
  (indexedRootM (m := Id) keccak256 values).run

/-- `H_t` of the [Yellow Paper][yp], equation (35): the transactions root of [EIP-2718][eip-2718].

It is the root of the list of the bytes of each transaction.

[yp]: https://github.com/ethereum/yellowpaper/blob/efc5f9a1f356cba376c978eedb63cb0363c2aa85/Paper.tex
[eip-2718]: https://eips.ethereum.org/EIPS/eip-2718#transactions -/
def transactionsRoot (transactions : List Transaction) : Except TrieError Hash32 := do
  -- Yellow Paper (35): `H_t = TRIE({p_T(i, B_T[i])})`, with `p_T` of (37).
  --
  -- The value of `p_T` is `RLP(L_T(T))` for `T_x = 0`, and `(T_x) · RLP(L_T(T))` otherwise.
  indexedRoot (← (transactions.mapM encodeTransaction).mapError .rlp)

/-- `H_e` of the [Yellow Paper][yp], equation (35): the receipts root of [EIP-2718][eip-2718].

It is the root of the list of the bytes of each receipt.

Each receipt comes with the type of its transaction.

[yp]: https://github.com/ethereum/yellowpaper/blob/efc5f9a1f356cba376c978eedb63cb0363c2aa85/Paper.tex
[eip-2718]: https://eips.ethereum.org/EIPS/eip-2718#receipts -/
def receiptsRoot {fork : Fork} (receipts : List (UInt8 × Receipt fork)) :
    Except TrieError Hash32 := do
  -- Yellow Paper (35): `H_e = TRIE({p_R(i, B_R[i])})`, with `p_R` of (38).
  --
  -- The value of `p_R` is `RLP(L_R(R))` for `R_x = 0`, and `(R_x) · RLP(L_R(R))` otherwise.
  indexedRoot (← (receipts.mapM fun (type, r) => encodeReceipt (fork := fork) type r).mapError .rlp)

/-- The root of the list of the RLP encoding of each withdrawal, with any hash.

The hash may answer inside a monad, as for the root of a list. -/
def withdrawalsRootM {m : Type → Type} [Monad m] (hash : ByteArray → m Hash32)
    (withdrawals : List Withdrawal) : ExceptT TrieError m Hash32 := do
  -- Yellow Paper (35): `H_w = TRIE({p_W(i, B_W[i])})`, with `p_W` of (36).
  --
  -- The value of `p_W` is `RLP(L_W(W))`, the second part of `p_W(k, W) = (RLP(k), RLP(L_W(W)))`.
  indexedRootM hash (← ((withdrawals.mapM Codec.encode).mapError .rlp : Except TrieError _))

/-- `H_w` of the [Yellow Paper][yp], equation (35): the withdrawals root of [EIP-4895][eip-4895].

It is the root of the list of the RLP encoding of each withdrawal, with Keccak-256.

[yp]: https://github.com/ethereum/yellowpaper/blob/efc5f9a1f356cba376c978eedb63cb0363c2aa85/Paper.tex
[eip-4895]: https://eips.ethereum.org/EIPS/eip-4895#new-field-in-the-execution-payload-header-withdrawals-root -/
def withdrawalsRoot (withdrawals : List Withdrawal) : Except TrieError Hash32 :=
  (withdrawalsRootM (m := Id) keccak256 withdrawals).run

end EthLib.Execution.Blocks
