module

public import EthLib.Execution.Rpc.TransactionInfo
public import EthLib.Execution.Proofs.Rpc.View
public import EthLib.Execution.Proofs.Transactions.Inclusion

/-!
# Proofs: the transactions that the chain view returns

A lookup by hash returns only a transaction of that hash, in a canonical block.

The search under it finds nothing exactly when no canonical block has a transaction of that hash.

A lookup by block and index returns the transaction at that index of the block that it names.

In a valid view, the run of each canonical block after the lowest checked each of its transactions.

The sender and the gas price of each are those of that inclusion check.
-/

public section

namespace EthLib.Execution.Rpc.ChainView

open EthLib.Base
open EthLib.Execution.Blocks
open EthLib.Execution.Transactions

/-- The object of a transaction of a block holds its context, its sender, its hash and its price. -/
theorem _root_.EthLib.Execution.Rpc.BlockRecord.transactionInfo_eq_ok
    -- Take the block, the index and the transaction.
    {r : BlockRecord} {index : Nat} {tx : Transaction}
    -- Take the object of the transaction.
    {info : TransactionInfo} :
    -- The object is `info` exactly when, for some sender and hash, the facts below hold.
    r.transactionInfo index tx = .ok info ↔
      -- The sender recovers from the transaction at the fork of the block.
      ∃ sender hash, recoverSender r.fork tx = .ok sender ∧
      -- The transaction has the hash `hash`.
      transactionHash tx = .ok hash ∧
      -- The object holds the block hash, number and time, the index, sender, hash, price and `tx`.
      info = { blockHash := r.hash, blockNumber := r.block.header.number
               blockTimestamp := r.block.header.timestamp.toNat, index, sender, hash
               gasPrice := effectiveGasPrice r.baseFee tx, tx } := by
  unfold BlockRecord.transactionInfo
  constructor
  · intro h
    obtain ⟨sender, hs, h⟩ := bind_ok_iff.mp h
    obtain ⟨hash, hh, h⟩ := bind_ok_iff.mp h
    cases h
    exact ⟨sender, hash, mapError_ok_iff.mp hs, mapError_ok_iff.mp hh, rfl⟩
  · rintro ⟨sender, hash, hs, hh, rfl⟩
    simp [bind, Except.bind, Base.mapError_ok_iff.mpr hs, Base.mapError_ok_iff.mpr hh, pure,
      Except.pure]

/-- A transaction has a hash that is `hash` exactly when its hash is `hash`. -/
private theorem hasHash_iff {hash : Hash32} {tx : Transaction} :
    hasHash hash tx = true ↔ transactionHash tx = .ok hash := by
  unfold hasHash
  rcases h : transactionHash tx with e | x <;> simp

/-- A transaction that a search of a block finds has its hash and sits at its index. -/
private theorem findTransaction_block_some {r : BlockRecord} {hash : Hash32} {tx : Transaction}
    {index : Nat} (h : r.findTransaction hash = some (tx, index)) :
    r.block.transactions[index]? = some tx ∧ transactionHash tx = .ok hash := by
  unfold BlockRecord.findTransaction at h
  exact ⟨List.mem_zipIdx_iff_getElem?.mp (List.mem_of_find?_eq_some h),
    hasHash_iff.mp (by simpa using List.find?_some h)⟩

/-- A search of a block finds nothing exactly when no transaction of the block has the hash. -/
private theorem findTransaction_block_none {r : BlockRecord} {hash : Hash32} :
    r.findTransaction hash = none ↔
      ∀ tx ∈ r.block.transactions, transactionHash tx ≠ .ok hash := by
  unfold BlockRecord.findTransaction
  rw [List.find?_eq_none]
  constructor
  · intro h tx htx hh
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem htx
    exact h (r.block.transactions[i], i)
      (List.mem_zipIdx_iff_getElem?.mpr (by simp)) (by simpa using hasHash_iff.mpr hh)
  · rintro h ⟨tx, i⟩ hm hp
    have := List.mem_zipIdx_iff_getElem?.mp hm
    exact h tx (List.mem_of_getElem? this) (hasHash_iff.mp (by simpa using hp))

/-- A search of some blocks that finds a transaction names a block among them. -/
private theorem findSome_mem {l : List BlockRecord} {hash : Hash32} {r : BlockRecord}
    {tx : Transaction} {index : Nat}
    (h : l.findSome? (fun r => (r.findTransaction hash).map fun p => (r, p)) =
      some (r, tx, index)) :
    r ∈ l ∧ r.findTransaction hash = some (tx, index) := by
  obtain ⟨l₁, a, l₂, hl, hf, -⟩ := List.findSome?_eq_some_iff.mp h
  obtain ⟨p, hp, hq⟩ := Option.map_eq_some_iff.mp hf
  cases hq
  exact ⟨by simp [hl], hp⟩

/-- The base fee of a block record is the base fee of the environment its header builds. -/
theorem _root_.EthLib.Execution.Rpc.BlockRecord.baseFee_eq_baseFeeOf (r : BlockRecord)
    (config : ChainConfig) (hashes : List Hash32)
    (blobGasPrice : Option Nat := none) (verifiers : Evm.ProofVerifiers := .rejectAll) :
    r.baseFee =
      baseFeeOf (blockEnvironment config hashes r.block.header blobGasPrice
        verifiers) := by
  simp [baseFeeOf, BlockRecord.baseFee, blockEnvironment]

/-- A search by hash finds a transaction with that hash, at its index in a canonical block. -/
theorem findTransaction_some {v : ChainView} {hash : Hash32} {r : BlockRecord} {tx : Transaction}
    {index : Nat} (h : v.findTransaction hash = some (r, tx, index)) :
    r ∈ v.canonical ∧ r.block.transactions[index]? = some tx ∧
      transactionHash tx = .ok hash :=
  have ⟨hr, hf⟩ := findSome_mem h
  ⟨hr, findTransaction_block_some hf⟩

/-- A search by hash finds nothing exactly when no canonical block has a transaction of it. -/
theorem findTransaction_eq_none {v : ChainView} {hash : Hash32} :
    v.findTransaction hash = none ↔
      ∀ r ∈ v.canonical, ∀ tx ∈ r.block.transactions, transactionHash tx ≠ .ok hash := by
  unfold findTransaction
  rw [List.findSome?_eq_none_iff]
  exact forall₂_congr fun r _ => by simpa using findTransaction_block_none (r := r)

/-- The blocks off the canonical chain never change the search by hash. -/
theorem findTransaction_side (v : ChainView) (side : List BlockRecord) (hash : Hash32) :
    ({ v with side } : ChainView).findTransaction hash = v.findTransaction hash :=
  rfl

/-- A lookup by hash returns a transaction of that hash, at its index in a canonical block. -/
theorem transactionByHash_some {v : ChainView} {hash : Hash32} {info : TransactionInfo}
    (h : v.transactionByHash hash = .ok (some info)) :
    ∃ r ∈ v.canonical, r.block.transactions[info.index]? = some info.tx ∧
      r.transactionInfo info.index info.tx = .ok info ∧ transactionHash info.tx = .ok hash ∧
      info.hash = hash := by
  unfold transactionByHash at h
  rcases hf : v.findTransaction hash with _ | ⟨r, tx, index⟩
  · simp [hf] at h
  · simp only [hf] at h
    obtain ⟨hr, hrf⟩ := findSome_mem hf
    obtain ⟨hget, hhash⟩ := findTransaction_block_some hrf
    cases hi : r.transactionInfo index tx with
    | error e => simp [hi, Functor.map, Except.map] at h
    | ok info' =>
      simp only [hi] at h
      cases h
      obtain ⟨sender, hash', -, hh, rfl⟩ := BlockRecord.transactionInfo_eq_ok.mp hi
      exact ⟨r, hr, hget, hi, hhash, (Except.ok.inj (hh.symm.trans hhash))⟩

/-- A lookup by hash finds nothing only when no canonical block has a transaction of it. -/
theorem transactionByHash_none {v : ChainView} {hash : Hash32}
    (h : v.transactionByHash hash = .ok none) :
    ∀ r ∈ v.canonical, ∀ tx ∈ r.block.transactions, transactionHash tx ≠ .ok hash := by
  unfold transactionByHash at h
  cases hf : v.findTransaction hash with
  | some p =>
    simp only [hf] at h
    cases hi : p.1.transactionInfo p.2.2 p.2.1 <;> simp [hi, Functor.map, Except.map] at h
  | none =>
    intro r hr
    have := List.findSome?_eq_none_iff.mp hf r hr
    exact findTransaction_block_none.mp (by simpa using this)

/-- A lookup by block and index returns the transaction at that index of the block it names. -/
theorem transactionByBlockAndIndex_some {v : ChainView} {p : BlockParam} {index : Nat}
    {info : TransactionInfo} (h : v.transactionByBlockAndIndex p index = .ok (some info)) :
    ∃ r, v.resolve p = .ok (some r) ∧ r.block.transactions[index]? = some info.tx ∧
      r.transactionInfo index info.tx = .ok info := by
  unfold transactionByBlockAndIndex at h
  rcases hr : v.resolve p with e | _ | r
  · simp [hr, bind, Except.bind] at h
  · simp [hr, bind, Except.bind, pure, Except.pure] at h
  · simp only [hr, bind, Except.bind] at h
    rcases ht : r.block.transactions[index]? with _ | tx
    · simp [ht, pure, Except.pure] at h
    · simp only [ht] at h
      cases hi : r.transactionInfo index tx with
      | error e => simp [hi, Functor.map, Except.map] at h
      | ok info' =>
        simp only [hi] at h
        cases h
        obtain ⟨sender, hash', -, -, rfl⟩ := BlockRecord.transactionInfo_eq_ok.mp hi
        exact ⟨r, rfl, ht, hi⟩

/-- A lookup by block and index finds nothing exactly when the block is unknown or too short. -/
theorem transactionByBlockAndIndex_none {v : ChainView} {p : BlockParam} {index : Nat} :
    v.transactionByBlockAndIndex p index = .ok none ↔ v.resolve p = .ok none ∨
      ∃ r, v.resolve p = .ok (some r) ∧ r.block.transactions.length ≤ index := by
  unfold transactionByBlockAndIndex
  rcases hr : v.resolve p with e | _ | r
  · simp [bind, Except.bind]
  · simp [bind, Except.bind, pure, Except.pure]
  · simp only [bind, Except.bind]
    rcases ht : r.block.transactions[index]? with _ | tx
    · simp at ht
      simp [ht, pure, Except.pure]
    · have : index < r.block.transactions.length := (List.getElem?_eq_some_iff.mp ht).1
      cases hi : r.transactionInfo index tx <;> simp [hi, Functor.map, Except.map] <;> omega

/-- In a valid view, the run of a canonical block after the lowest applied each transaction.

It ran on the state of the block before, and reached the transaction after those before it.

From Hegotá, the transaction must be no frame transaction. -/
theorem Valid.applyTransaction_at {v : ChainView} {checkSeal : Bool}
    (hv : v.Valid checkSeal) {i : Nat} (hi : i + 1 < v.canonical.length) {index : Nat}
    {tx : Transaction} (htx : v.canonical[i + 1].block.transactions[index]? = some tx)
    (regular : v.canonical[i + 1].fork < .hegota ∨ tx.isFrame = false) :
    ∃ hashes state body, ∃ before next : BodyOutput v.canonical[i + 1].fork,
      -- The hashes are those of the last 256 blocks at most, up to the block before.
      recentHashes (v.chainAt i (by omega)).recent = .ok hashes ∧
      -- The DAO Fork transfer, run only at its block, gives `state` from the block before.
      daoTransfer v.config v.canonical[i + 1].fork v.canonical[i + 1].block.header.number
        { preState := v.canonical[i].postState
          accountWrites := ∅
          storageWrites := ∅
          codeWrites := ∅
          storageClears := ∅ } = .ok state ∧
      -- The system calls at the start of the block, from `state`, give the body `body`.
      startSystemCalls (blockEnvironment v.config hashes v.canonical[i + 1].block.header
          none v.verifiers)
        v.canonical[i + 1].block.header.parentHash (.init state) = .ok body ∧
      -- The transactions before the index, from `body`, give the output `before`.
      applyTransactions (blockEnvironment v.config hashes v.canonical[i + 1].block.header
          none v.verifiers) body
        (v.canonical[i + 1].block.transactions.take index) = .ok before ∧
      -- The transaction, after `before`, runs and gives the output `next`.
      Blocks.applyTransaction (blockEnvironment v.config hashes v.canonical[i + 1].block.header
          none v.verifiers)
        index before tx = .ok next := by
  obtain ⟨-, result, hrun, -⟩ := hv.follows i hi
  obtain ⟨hashes, hrec, happly, -⟩ := Blocks.runBody_eq_ok.mp hrun
  obtain ⟨run, -⟩ := Blocks.applyBody_steps happly
  have hlt : index < v.canonical[i + 1].block.transactions.length :=
    (List.getElem?_eq_some_iff.mp htx).1
  obtain ⟨-, hsteps⟩ := Blocks.applyTransactions_steps (fun _ _ => True) (fun _ => trivial)
    (fun _ _ => trivial) (fun _ => trivial) run.txsOk
  obtain ⟨before, next, hbefore, hnext, -⟩ := hsteps index hlt
  have hget : v.canonical[i + 1].block.transactions[index] = tx :=
    Option.some.inj ((List.getElem?_eq_getElem hlt).symm.trans htx)
  rw [hget] at hnext
  exact ⟨hashes, run.transferred, run.started, before, next, hrec, run.transferredOk,
    run.startedOk, hbefore, (Blocks.applyBodyTransaction_regular hnext regular).2⟩

/-- In a valid view, the run of a canonical block after the lowest checked each transaction. -/
theorem Valid.transactionInfo_inclusion
    -- Take the view and whether its check covers the seals.
    {v : ChainView} {checkSeal : Bool}
    -- The view is valid.
    (hv : v.Valid checkSeal)
    -- Take the position of the block before.
    {i : Nat}
    -- The block after it is canonical.
    (hi : i + 1 < v.canonical.length)
    -- Take the index, the transaction and its object.
    {index : Nat} {tx : Transaction} {info : TransactionInfo}
    -- The transaction sits at that index of the block.
    (htx : v.canonical[i + 1].block.transactions[index]? = some tx)
    -- The object of the transaction is `info`.
    (h : v.canonical[i + 1].transactionInfo index tx = .ok info) :
    -- Some hashes, states, an output before the transaction and an inclusion result exist.
    ∃ hashes state body, ∃ before : BodyOutput v.canonical[i + 1].fork, ∃ inc,
      -- The hashes are those of the last 256 blocks at most, up to the block before.
      recentHashes (v.chainAt i (by omega)).recent = .ok hashes ∧
      -- The DAO Fork transfer, run only at its block, gives `state` from the block before.
      daoTransfer v.config v.canonical[i + 1].fork v.canonical[i + 1].block.header.number
        { preState := v.canonical[i].postState
          accountWrites := ∅
          storageWrites := ∅
          codeWrites := ∅
          storageClears := ∅ } = .ok state ∧
      -- The system calls at the start of the block, from `state`, give the body `body`.
      startSystemCalls (blockEnvironment v.config hashes v.canonical[i + 1].block.header
          none v.verifiers)
        v.canonical[i + 1].block.header.parentHash (.init state) = .ok body ∧
      -- The transactions before the index, from `body`, give the output `before`.
      applyTransactions (blockEnvironment v.config hashes v.canonical[i + 1].block.header
          none v.verifiers) body
        (v.canonical[i + 1].block.transactions.take index) = .ok before ∧
      -- The inclusion check of the transaction passes after `before`, with the result `inc`.
      checkInclusion v.config.chainId
        (blockEnvironment v.config hashes v.canonical[i + 1].block.header
            none v.verifiers) before.gas
        (.ofBlock before.block) tx = .ok inc ∧
      -- The object holds the sender that the check gives.
      info.sender = inc.sender ∧
      -- The object holds the gas price that the check gives.
      info.gasPrice = inc.gasPrice := by
  obtain ⟨sender, hash, hs, -, rfl⟩ := BlockRecord.transactionInfo_eq_ok.mp h
  obtain ⟨hashes, state, body, before, next, hrec, hdao, hstart, hbefore, hnext⟩ :=
    hv.applyTransaction_at hi htx (.inr (Transactions.recoverSender_not_frame hs))
  obtain ⟨txRun, -⟩ := Blocks.applyTransaction_steps hnext
  obtain ⟨run, hrun⟩ := checkInclusion_steps txRun.includedOk
  refine ⟨hashes, state, body, before, _, hrec, hdao, hstart, hbefore, txRun.includedOk, ?_, ?_⟩
  · rw [hrun]
    exact Except.ok.inj (hs.symm.trans run.senderOk)
  · simp only [hrun, BlockRecord.baseFee_eq_baseFeeOf _ v.config hashes
      none v.verifiers]

end EthLib.Execution.Rpc.ChainView
