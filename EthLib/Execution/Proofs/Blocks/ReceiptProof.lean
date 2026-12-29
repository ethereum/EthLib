module

public import EthLib.Execution.Proofs.Blocks.Roots
public import EthLib.Execution.Proofs.Blocks.Transition
import EthLib.Execution.Proofs.Blocks.BodyGas

/-!
# Proofs: tying a transaction hash to its position and receipt

Passing trie proofs at one index tie a transaction hash to its position and decoded receipt.

Otherwise one of the two proof searches returns a Keccak-256 collision.

The [Yellow Paper][yp], Shanghai version, keys both tries by `RLP(i)` in its pairs (37) and (38).

[EIP-2718][eip-2718] makes the value of a typed transaction or [receipt][receipts] its typed bytes.

[yp]: https://github.com/ethereum/yellowpaper/blob/efc5f9a1f356cba376c978eedb63cb0363c2aa85/Paper.tex
[eip-2718]: https://eips.ethereum.org/EIPS/eip-2718#transactions
[receipts]: https://eips.ethereum.org/EIPS/eip-2718#receipts
-/

@[expose] public section

namespace EthLib.Execution.Blocks

open EthLib.Base
open EthLib.Cryptography.Hash (IsCollision)
open EthLib.Cryptography.Hash.Keccak (keccak256)
open EthLib.Execution.Trie EthLib.Serialization.Rlp
open EthLib.Execution.Transactions

/-- Passing proofs at one index give its transaction, hash and receipt, or a hash collision. -/
theorem receiptProof_of_transactionHash {fork : Fork}
    {chain : BlockChain} {block : Block fork Transaction} {result : BodyResult fork}
    -- The body of the block runs to `result`.
    (body : runBody chain block = .ok result)
    -- The output passes the checks of the header.
    (checks : firstFailure (outputChecks block.header result.output result.roots) = .ok ())
    {i : Nat} {key : ByteArray}
    -- The trie key is the RLP encoding of the index.
    (named : Codec.encode i = .ok key)
    {hash : Hash32} {txProof receiptProof : List ByteArray}
    {txBytes : ByteArray} {receiptAnswer : Option ByteArray}
    -- The transaction proof passes against the transactions root of the header, showing `txBytes`.
    (txPasses : verifyProof keccak256 block.header.transactionsRoot false key txProof =
      .ok (some txBytes))
    -- The shown bytes hash to `hash`.
    (hashed : keccak256 txBytes = hash)
    -- The receipt proof passes against the receipts root of the header.
    (receiptPasses : verifyProof keccak256 block.header.receiptRoot false key receiptProof =
      .ok receiptAnswer) :
    -- Either the index holds a transaction `tx`,
    (∃ tx receipt receiptBytes,
      block.transactions[i]? = some tx ∧
      -- it encodes to the shown bytes,
      encodeTransaction tx = .ok txBytes ∧
      -- its hash is `hash`,
      transactionHash tx = .ok hash ∧
      -- the body records the receipt `receipt` at the index, typed by `tx`,
      result.output.receipts[i]? = some (tx.type, receipt) ∧
      -- the receipt proof shows bytes,
      receiptAnswer = some receiptBytes ∧
      -- and those bytes decode to that receipt;
      decodeReceipt fork receiptBytes = .ok (tx.type, receipt)) ∨
    -- or the transactions encode to `values`, with trie entries `entries`,
    (∃ values entries honest pair,
      block.transactions.mapM encodeTransaction = .ok values ∧
      indexedEntries values = .ok entries ∧
      -- the plain trie of those entries has its own proof `honest` of the key,
      getProof keccak256 { secured := false, data := entries } key = .ok honest ∧
      -- the search finds a pair between the transaction proof, as read, and that proof,
      findProofCollision keccak256
        (readNodes keccak256 block.header.transactionsRoot txProof) honest = some pair ∧
      -- and that pair is a collision of Keccak-256;
      IsCollision keccak256 pair) ∨
    -- or the receipts encode to `values`, with trie entries `entries`,
    ∃ values entries honest pair,
      result.output.receipts.mapM (fun entry => encodeReceipt entry.1 entry.2) = .ok values ∧
      indexedEntries values = .ok entries ∧
      -- the plain trie of those entries has its own proof `honest` of the key,
      getProof keccak256 { secured := false, data := entries } key = .ok honest ∧
      -- the search finds a pair between the receipt proof, as read, and that proof,
      findProofCollision keccak256
        (readNodes keccak256 block.header.receiptRoot receiptProof) honest = some pair ∧
      -- and that pair is a collision of Keccak-256.
      IsCollision keccak256 pair := by
  obtain ⟨txValues, txCoded, txIndexed⟩ :=
    transactionsRoot_eq_ok_iff.mp (transactionsRoot_of_runBody body checks)
  obtain ⟨rcValues, rcCoded, rcIndexed⟩ :=
    receiptsRoot_eq_ok_iff.mp (receiptsRoot_of_runBody body checks)
  -- A collision in either search is the second or the third case.
  refine (verifyProof_indexedRoot txIndexed named txPasses).elim (fun txRight => ?_)
    fun ⟨entries, honest, pair, keyed, own, found, collides⟩ =>
      .inr (.inl ⟨txValues, entries, honest, pair, txCoded, keyed, own, found, collides⟩)
  refine (verifyProof_indexedRoot rcIndexed named receiptPasses).elim (fun rcRight => .inl ?_)
    fun ⟨entries, honest, pair, keyed, own, found, collides⟩ =>
      .inr (.inr ⟨rcValues, entries, honest, pair, rcCoded, keyed, own, found, collides⟩)
  -- The transactions of the body run, and give the receipts of the output.
  obtain ⟨_, -, applied, -⟩ := runBody_eq_ok.mp body
  obtain ⟨run, shape⟩ := applyBody_steps applied
  have listed : result.output.receipts = run.txs.receipts := by rw [shape]
  -- The shown bytes are the encoding at the index, so the index holds a transaction.
  obtain ⟨txHere, txAt⟩ := List.getElem?_eq_some_iff.mp txRight.symm
  have inside : i < block.transactions.length := by
    rw [← mapM_ok_length txCoded]
    exact txHere
  have encodedTx := mapM_ok_getElem txCoded i inside
  rw [txAt] at encodedTx
  -- The receipt at the index has the type of the transaction, active at the fork.
  obtain ⟨receipt, receiptAt⟩ := applyTransactions_getElem?_receipts run.txsOk inside
  rw [← listed] at receiptAt
  have since := applyTransactions_type_since_le run.txsOk _ (List.getElem_mem inside)
  obtain ⟨here, entry⟩ := List.getElem?_eq_some_iff.mp receiptAt
  have encoded := mapM_ok_getElem rcCoded i here
  rw [entry] at encoded
  refine ⟨block.transactions[i], receipt, _, List.getElem?_eq_getElem inside, encodedTx, ?_,
    receiptAt, by rw [rcRight, List.getElem?_eq_getElem], decodeReceipt_encodeReceipt encoded since⟩
  show (keccak256 <$> encodeTransaction _) = .ok hash
  rw [encodedTx]
  exact congrArg Except.ok hashed

end EthLib.Execution.Blocks
