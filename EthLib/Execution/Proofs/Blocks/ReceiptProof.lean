module

public import EthLib.Execution.Proofs.Blocks.Receipt
public import EthLib.Execution.Proofs.Blocks.Roots
public import EthLib.Execution.Proofs.Blocks.Transition
public import EthLib.Execution.Proofs.Trie.Binding
import EthLib.Execution.Proofs.Transactions.Inclusion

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

/-- A run of transactions gives position `i` its result and receipt. -/
private theorem receipt_at {fork : Fork}
    {env : EthLib.Execution.Evm.BlockEnvironment fork} {body : BodyState}
    {transactions : List Transaction} {output : BodyOutput fork}
    -- The transactions of the body run and produce `output`.
    (ran : applyTransactions env body transactions = .ok output)
    -- The index `i` is within the transaction list.
    {i : Nat} (inside : i < transactions.length) :
    -- Some result and receipt exist at index `i`.
    ∃ done receipt,
      -- The output records `done` at index `i`.
      output.transactionResults[i]? = some done ∧
      -- The transaction type is active at `fork`.
      transactions[i].type.since ≤ fork ∧
      -- The output records the typed receipt at index `i`.
      output.receipts[i]? = some (transactions[i].type, receipt) ∧
      -- The bloom filter of the receipt is built from its logs.
      receipt.bloom = logsBloom receipt.logs ∧
      -- From Byzantium, the receipt status matches whether the transaction errored.
      ∀ byzantium : .byzantium ≤ fork, receipt.outcome = .status byzantium done.error.isNone := by
  obtain ⟨-, steps⟩ := applyTransactions_steps
    (fun a b : BodyOutput fork =>
      (∃ more, b.receipts = a.receipts ++ more) ∧
      ∃ more, b.transactionResults = a.transactionResults ++ more)
    (fun a => ⟨⟨[], by simp⟩, ⟨[], by simp⟩⟩)
    (fun {a b c} ab bc => by
      obtain ⟨⟨r, hr⟩, ⟨t, ht⟩⟩ := ab
      obtain ⟨⟨r', hr'⟩, ⟨t', ht'⟩⟩ := bc
      exact ⟨⟨r ++ r', by rw [hr', hr, List.append_assoc]⟩,
        ⟨t ++ t', by rw [ht', ht, List.append_assoc]⟩⟩)
    (fun step => by
      obtain ⟨run, rfl⟩ := applyTransaction_steps step
      exact ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩) ran
  obtain ⟨before, next, first, step, ⟨more, receipts⟩, ⟨rest, results⟩⟩ := steps i inside
  have many : before.receipts.length = i := by
    rw [applyTransactions_receipts_length first, List.length_take]
    omega
  have same : before.transactionResults.length = i := by
    rw [applyTransactions_transactionResults_length first, many]
  obtain ⟨run, rfl⟩ := applyTransaction_steps step
  refine ⟨{ output := run.out.messageOutput
            gasBeforeRefund := run.out.gasBeforeRefund
            error := run.out.error
            simulatedLogs := run.out.simulatedLogs.toList },
    makeReceipt run.outcome (before.cumulativeGasUsed + run.out.gasUsed) run.out.logs.toList,
    ?_, checkInclusion_type_since_le run.includedOk, ?_, rfl,
    fun byzantium => run.outcomeOk byzantium⟩
  · rw [results, List.append_assoc, List.getElem?_append_right (by omega), same]
    simp
  · rw [receipts, List.append_assoc, List.getElem?_append_right (by omega), many]
    simp

/-- Passing trie proofs at one index tie a transaction hash to its position and receipt.

For a valid block, two passing trie proofs at index `i` show the transaction and decoded receipt.

The only alternative is a Keccak-256 collision returned by one of the two proof searches. -/
theorem receiptProof_of_transactionHash {fork : Fork}
    {chain : BlockChain} {block : Block fork Transaction} {checkSeal : Bool}
    {result : BodyResult fork}
    -- The block passes its state transition without an observer.
    (ran : stateTransitionWith .none chain block checkSeal = .ok result)
    {i : Nat} {key : ByteArray}
    -- The trie key is the RLP encoding of the index.
    (named : Codec.encode i = .ok key)
    {hash : Hash32} {txProof receiptProof : List ByteArray}
    {txAnswer receiptAnswer : Option ByteArray} {txBytes : ByteArray}
    -- The transaction proof passes against the transactions root of the header.
    (txPasses : verifyProof keccak256 block.header.transactionsRoot false key txProof =
      .ok txAnswer)
    -- The transaction proof shows `txBytes`.
    (shown : txAnswer = some txBytes)
    -- The shown bytes hash to `hash`.
    (hashed : keccak256 txBytes = hash)
    -- The receipt proof passes against the receipts root of the header.
    (receiptPasses : verifyProof keccak256 block.header.receiptRoot false key receiptProof =
      .ok receiptAnswer) :
    -- Either the index holds that transaction and the receipt proof decodes to its receipt,
    (∃ tx done receipt receiptBytes,
      block.transactions[i]? = some tx ∧
      encodeTransaction tx = .ok txBytes ∧
      transactionHash tx = .ok hash ∧
      result.output.transactionResults[i]? = some done ∧
      result.output.receipts[i]? = some (tx.type, receipt) ∧
      receipt.bloom = logsBloom receipt.logs ∧
      (∀ byzantium : .byzantium ≤ fork, receipt.outcome = .status byzantium done.error.isNone) ∧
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
  obtain ⟨-, -, bodyOk, checks⟩ := stateTransitionWith_eq_ok.mp ran
  obtain ⟨_, -, bodyApplied, roots⟩ := runBody_eq_ok.mp bodyOk
  obtain ⟨run, shape⟩ := applyBody_steps bodyApplied
  have ranAll := run.txsOk
  have listed : result.output.receipts = run.txs.receipts := by rw [shape]
  have resulted : result.output.transactionResults = run.txs.transactionResults := by rw [shape]
  have txRooted : transactionsRoot block.transactions = .ok block.header.transactionsRoot := by
    rw [outputRoots_transactions roots, outputChecks_transactions checks]
  have receiptRooted := receiptsRoot_of_runBody bodyOk checks
  obtain ⟨txValues, txCoded, txIndexed⟩ := transactionsRoot_eq_ok_iff.mp txRooted
  obtain ⟨txEntries, txKeyed, txTrie⟩ := indexedRoot_eq_ok_iff.mp txIndexed
  obtain ⟨txHonest, txOwn⟩ := getProof_ok keccak256 txTrie key
  rcases verifyProof_sound keccak256 (trie := { secured := false, data := txEntries })
      txTrie txOwn (indexedEntries_nodup txKeyed) txPasses with
    ⟨-, txRight⟩ | ⟨pair, found, collides⟩ | ⟨pair, found, -⟩
  · obtain ⟨rcValues, rcCoded, rcIndexed⟩ := receiptsRoot_eq_ok_iff.mp receiptRooted
    obtain ⟨rcEntries, rcKeyed, rcTrie⟩ := indexedRoot_eq_ok_iff.mp rcIndexed
    obtain ⟨rcHonest, rcOwn⟩ := getProof_ok keccak256 rcTrie key
    rcases verifyProof_sound keccak256 (trie := { secured := false, data := rcEntries })
        rcTrie rcOwn (indexedEntries_nodup rcKeyed) receiptPasses with
      ⟨-, rcRight⟩ | ⟨pair, found, collides⟩ | ⟨pair, found, -⟩
    · refine .inl ?_
      rw [valueAt_of_indexedEntries keccak256 txKeyed named] at txRight
      rw [valueAt_of_indexedEntries keccak256 rcKeyed named] at rcRight
      have txCount : txValues.length = block.transactions.length := mapM_ok_length txCoded
      have rcCount : rcValues.length = block.transactions.length := by
        rw [mapM_ok_length rcCoded, listed, applyTransactions_receipts_length ranAll]
      rw [shown] at txRight
      obtain ⟨txHere, txAt⟩ := List.getElem?_eq_some_iff.mp txRight.symm
      have inside : i < block.transactions.length := by omega
      obtain ⟨done, receipt, outcome, since, receiptAt, bloom, status⟩ := receipt_at ranAll inside
      have encodedTx := mapM_ok_getElem txCoded i (by omega)
      rw [txAt] at encodedTx
      have rcAt : rcValues[i]? = some (rcValues[i]'(by omega)) :=
        List.getElem?_eq_getElem (by omega)
      have receiptShown : receiptAnswer = some (rcValues[i]'(by omega)) := by
        rw [rcRight, rcAt]
      refine ⟨block.transactions[i], done, receipt, rcValues[i]'(by omega),
        List.getElem?_eq_getElem inside, encodedTx, ?_,
        by rw [resulted]; exact outcome, by rw [listed]; exact receiptAt,
        bloom, status, receiptShown, ?_⟩
      · show (keccak256 <$> encodeTransaction _) = .ok hash
        rw [encodedTx]
        exact congrArg Except.ok hashed
      · rw [← listed] at receiptAt
        obtain ⟨here, entry⟩ := List.getElem?_eq_some_iff.mp receiptAt
        have encoded := mapM_ok_getElem rcCoded i here
        rw [entry] at encoded
        exact decodeReceipt_encodeReceipt encoded since
    · exact .inr (.inr ⟨rcValues, rcEntries, rcHonest, pair, rcCoded, rcKeyed, rcOwn,
        found, collides⟩)
    · simp [findPathCollision] at found
  · exact .inr (.inl ⟨txValues, txEntries, txHonest, pair, txCoded, txKeyed, txOwn,
      found, collides⟩)
  · simp [findPathCollision] at found

end EthLib.Execution.Blocks
