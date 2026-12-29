module

public import EthLib.Execution.Proofs.Blocks.Roots
public import EthLib.Execution.Proofs.Blocks.Transition
import EthLib.Execution.Proofs.Blocks.BodyGas

/-!
# Proofs: tying a transaction hash to its position and receipt

Passing trie proofs at one index tie a transaction hash to its position and decoded receipt.

The only alternative is a named Keccak-256 collision in one of the two proof searches.
-/

@[expose] public section

namespace EthLib.Execution.Blocks

open EthLib.Base
open EthLib.Cryptography.Hash (IsCollision)
open EthLib.Cryptography.Hash.Keccak (keccak256)
open EthLib.Execution.Trie EthLib.Serialization.Rlp
open EthLib.Execution.Transactions

/-- Passing trie proofs at an index give the transaction there its hash and decoded receipt. -/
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
    -- The transaction proof passes against the transactions root, and shows `txBytes`.
    (txPasses : verifyProof keccak256 block.header.transactionsRoot false key txProof =
      .ok (some txBytes))
    -- The shown bytes hash to `hash`.
    (hashed : keccak256 txBytes = hash)
    -- The receipt proof passes against the receipts root of the header.
    (receiptPasses : verifyProof keccak256 block.header.receiptRoot false key receiptProof =
      .ok receiptAnswer) :
    -- Either the index holds a transaction, encoded as the shown bytes, with the hash `hash`,
    (∃ tx receipt receiptBytes,
      block.transactions[i]? = some tx ∧
      encodeTransaction tx = .ok txBytes ∧
      transactionHash tx = .ok hash ∧
      -- and the receipt proof shows bytes that decode to the receipt of the body at the index,
      result.output.receipts[i]? = some (tx.type, receipt) ∧
      receiptAnswer = some receiptBytes ∧
      decodeReceipt fork receiptBytes = .ok (tx.type, receipt)) ∨
    -- or the transaction proof search finds a Keccak-256 collision,
    (∃ values entries honest pair,
      block.transactions.mapM encodeTransaction = .ok values ∧
      indexedEntries values = .ok entries ∧
      getProof keccak256 { secured := false, data := entries } key = .ok honest ∧
      findProofCollision keccak256
        (readNodes keccak256 block.header.transactionsRoot txProof) honest = some pair ∧
      IsCollision keccak256 pair) ∨
    -- or the receipt proof search finds a Keccak-256 collision.
    ∃ values entries honest pair,
      result.output.receipts.mapM (fun entry => encodeReceipt entry.1 entry.2) = .ok values ∧
      indexedEntries values = .ok entries ∧
      getProof keccak256 { secured := false, data := entries } key = .ok honest ∧
      findProofCollision keccak256
        (readNodes keccak256 block.header.receiptRoot receiptProof) honest = some pair ∧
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
