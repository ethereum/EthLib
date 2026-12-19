module

public import EthLib.Cryptography.Ethash.Hashimoto
public import EthLib.Execution.Blocks.Header
public import EthLib.Execution.ErrorFormat

/-!
# `Blocks.ProofOfWork`

The proof of work of a header before Paris.

The seal hash is the Keccak-256 hash of the header without its mix digest and nonce.

Ethash of the seal hash and the nonce gives a mix digest and a result.

The header is sealed when it holds that mix digest, and the result is within the target.

The target is `2^256` over the difficulty, rounded down.

Section 4.3.4 of the Yellow Paper, Berlin version, states the check: [`Paper.tex`][yp].

Section 11.5 of the same version describes the seal.

[yp]: https://github.com/ethereum/yellowpaper/blob/beacfbd29ccc04dfd790f2282d4c4b1c0afc9b5a/Paper.tex
-/

@[expose] public section

namespace EthLib.Execution.Blocks

open EthLib.Base
open EthLib.Serialization.Rlp
open EthLib.Cryptography.Ethash (PowOutput hashimotoLight datasetSize cache)
open EthLib.Cryptography.Hash.Keccak (keccak256)

/-- Why the proof of work of a header fails. -/
inductive PowError where
  /-- The header without its mix digest and nonce has no RLP form. -/
  | encoding (error : RlpError)
  /-- The mix digest `actual` of the header is not `expected`, the one that Ethash gives. -/
  | wrongMixDigest (expected : ByteArray) (actual : Bytes32)
  /-- The result `result` of Ethash is above `target`, `2^256` over the difficulty. -/
  | resultAboveTarget (result target : Nat)
  deriving DecidableEq, ErrorRepr

/-- The stable code of each error for the C exports: 221 to 223, a gap in the block error codes. -/
def PowError.code : PowError → UInt32
  -- The header without its mix digest and nonce has no RLP form.
  | .encoding _ => 221
  -- The mix digest of the header is not the one that Ethash gives.
  | .wrongMixDigest .. => 222
  -- The result of Ethash is above the target.
  | .resultAboveTarget .. => 223

namespace Header

variable {fork : Fork}

/-- The item of the seal hash: `L_H(H_ñ)` of the [Yellow Paper][yp], `H_ñ` lacking `H_m` and `H_n`.

From London, it also holds the base fee of [EIP-1559][eip-1559].

[yp]: https://github.com/ethereum/yellowpaper/blob/beacfbd29ccc04dfd790f2282d4c4b1c0afc9b5a/Paper.tex
[eip-1559]: https://eips.ethereum.org/EIPS/eip-1559#specification -/
def sealItem (h : Header fork) : Item :=
  -- `L_H(H)` of Yellow Paper (37), without `H_m` and `H_n`, as below equation (55).
  .list ([
    -- `H_p`, the hash of the parent header.
    Codec.toItem h.parentHash,
    -- `H_o`, the hash of the ommers.
    Codec.toItem h.ommersHash,
    -- `H_c`, the beneficiary.
    Codec.toItem h.coinbase,
    -- `H_r`, `H_t`, `H_e`: the roots of the state, the transactions and the receipts.
    Codec.toItem h.stateRoot, Codec.toItem h.transactionsRoot, Codec.toItem h.receiptRoot,
    -- `H_b`, the logs bloom.
    Codec.toItem h.bloom,
    -- `H_d`, `H_i`: the difficulty and the number.
    Codec.toItem h.difficulty, Codec.toItem h.number,
    -- `H_l`, `H_g`: the gas limit and the gas used.
    Codec.toItem h.gasLimit, Codec.toItem h.gasUsed,
    -- `H_s`, `H_x`: the timestamp and the extra data.
    Codec.toItem h.timestamp, Codec.toItem h.extraData] ++
    -- From London, the base fee, which the header holds after its nonce.
    Item.ofSince h.baseFeePerGas)

/-- The seal hash of a header: the Keccak-256 hash of the RLP form of its seal item. -/
def sealHash (h : Header fork) : Except RlpError Hash32 := do
  -- `KEC(RLP(L_H(H_ñ)))`, the hash that Ethash takes, Appendix J.
  return keccak256 (← encode h.sealItem)

end Header

/-- The largest result that a difficulty accepts: `2^256` over the difficulty, rounded down.

A difficulty of 0 accepts only the result 0, but the difficulty rule never gives less than `2^17`.
-/
def powTarget (difficulty : Nat) : Nat :=
  -- `n ≤ 2^256 / H_d` for an integer `n` is `n ≤ floor(2^256 / H_d)`.
  2 ^ 256 / difficulty

/-- The output of Ethash for a header: over the cache and the dataset size of its epoch. -/
def powOutput {fork : Fork} (h : Header fork) : Except PowError PowOutput := do
  let hash ← h.sealHash.mapError .encoding
  -- `(m, n) = PoW(H_ñ, H_n, d)` of Appendix J: the mix digest `m`, then the result `n`.
  --
  -- `d` comes from the cache and the dataset size of the epoch of `H_i`.
  return hashimotoLight (datasetSize h.number) (cache h.number) ⟨hash.toArray⟩ ⟨h.nonce.toArray⟩

/-- Whether an output of Ethash seals a header: `m = H_m` and `n ≤ 2^256 / H_d`.

The mix digest is checked first. -/
def checkPowOutput {fork : Fork} (h : Header fork) (out : PowOutput) : Except PowError Unit :=
  -- §4.3.4: `m = H_m`; from Paris, EIP-4399 gives this field to the beacon randomness.
  if out.mixDigest ≠ ⟨h.prevRandao.toArray⟩ then
    .error (.wrongMixDigest out.mixDigest h.prevRandao)
  -- And `n ≤ 2^256 / H_d`, with `n` read as a big-endian integer, which §4.3.4 leaves implicit.
  else if powTarget h.difficulty < ByteOrder.ofBE out.result.toList then
    .error (.resultAboveTarget (ByteOrder.ofBE out.result.toList) (powTarget h.difficulty))
  else .ok ()

/-- Check the proof of work of a header, as section 4.3.4 of the Yellow Paper asks. -/
def checkProofOfWork {fork : Fork} (h : Header fork) : Except PowError Unit :=
  powOutput h >>= checkPowOutput h

end EthLib.Execution.Blocks
