module

public import EthLib.Base.Except
public import EthLib.Base.Proofs.List
public import EthLib.Base.Proofs.MapM
public import EthLib.Execution.Blocks.Transition
public import EthLib.Execution.Proofs.Blocks.AccessListBuilder
public import EthLib.Execution.Proofs.Blocks.Receipt
public import EthLib.Execution.Proofs.Blocks.Size
public import EthLib.Execution.Proofs.Blocks.Validity
public import EthLib.Execution.Proofs.State.Tracker
public import EthLib.Execution.Proofs.Blocks.Unfold
public import EthLib.Execution.Proofs.Transactions.FrameInclusion

/-!
# Proofs: the state transition of a block

A block that passes the transition commits to the state after it.

The proofs follow such a block through each step of the transition.

They also state when the recent blocks give hashes, and which hashes they give.

The theorems hold for any checks of the protocol verifiers that the chain holds.
-/

@[expose] public section

namespace EthLib.Execution.Blocks

open EthLib.Base
open EthLib.Execution.Evm
open EthLib.Execution.State (BlockState State stateRoot)
open EthLib.Execution.Transactions
open EthLib.Cryptography.Hash.Keccak (keccak256)

variable {fork : Fork}

/-! ## The hashes of the recent blocks -/

/-- The hashes of the recent blocks of a chain, and when they exist. -/
theorem recentHashes_eq_ok_iff {recent : List RecentBlock} {hashes : List Hash32} :
    -- With no recent block there is no hash.
    recentHashes recent = .ok hashes ↔ (recent = [] ∧ hashes = []) ∨
      -- Otherwise the list has a last block, and the hash of its header succeeds.
      ∃ last hash, recent.getLast? = some last ∧ last.header.hash = .ok hash ∧
        -- The hashes are the parent hashes of the last 255 blocks, or of all if fewer, then `hash`.
        hashes = (recent.drop (recent.length - 255)).map (·.header.parentHash) ++ [hash] := by
  unfold recentHashes
  cases hr : recent.getLast? with
  | none =>
    obtain rfl := List.getLast?_eq_none_iff.mp hr
    simp [pure, Except.pure, eq_comm]
  | some last =>
    have hne : recent ≠ [] := by rintro rfl; simp at hr
    have hpos : 0 < recent.length := List.length_pos_iff.mpr hne
    -- The last 255 blocks end with the last block.
    have hd : (recent.drop (recent.length - 255)).getLast? = some last := by
      rw [List.getLast?_drop, hr]
      split
      · omega
      · rfl
    simp only [hd, Except.mapError]
    cases hHash : last.header.hash with
    | error e => simp [hne, hHash, bind, Except.bind]
    | ok hash => simp [hne, hHash, bind, Except.bind, pure, Except.pure, eq_comm]

/-- The recent blocks of a chain give at most 256 hashes. -/
theorem length_of_recentHashes {recent : List RecentBlock} {hashes : List Hash32}
    (h : recentHashes recent = .ok hashes) : hashes.length ≤ 256 := by
  rcases recentHashes_eq_ok_iff.mp h with ⟨_, hh⟩ | ⟨_, _, _, _, hh⟩
  · simp [hh]
  · have := (recent.drop (recent.length - 255)).length_map (f := (·.header.parentHash))
    rw [hh, List.length_append, this, List.length_drop, List.length_singleton]
    omega

/-- The hashes of at least 256 linked recent blocks are the hashes of the last 256 of them.

Linked means that the hash of each recent block is the parent hash of the next one.

The statement assumes that the transition computes the hashes. -/
theorem recentHashes_eq_mapM_hash {recent : List RecentBlock} {hashes : List Hash32}
    (h : recentHashes recent = .ok hashes)
    (hlink : ∀ (i : Nat) (hi : i + 1 < recent.length),
      recent[i].header.hash = .ok recent[i + 1].header.parentHash)
    (hlen : 256 ≤ recent.length) :
    (recent.drop (recent.length - 256)).mapM (·.header.hash) = .ok hashes := by
  rcases recentHashes_eq_ok_iff.mp h with ⟨hnil, -⟩ | ⟨last, hash, hr, hh, hhs⟩
  · simp [hnil] at hlen
  have h255 : 255 ≤ recent.length := by omega
  rw [hhs, mapM_eq_ok_iff]
  refine ⟨by simp [Nat.sub_sub_self hlen, Nat.sub_sub_self h255], fun i hi => ?_⟩
  -- The kept blocks are the last 256, and their parent hashes skip the first of them.
  simp only [List.length_drop, Nat.sub_sub_self hlen] at hi
  rw [List.getElem_drop]
  by_cases hi' : i < 255
  · -- A kept block hashes to the parent hash of the block after it.
    have hk : i < ((recent.drop (recent.length - 255)).map (·.header.parentHash)).length := by
      simp only [List.length_map, List.length_drop, Nat.sub_sub_self h255]
      omega
    rw [List.getElem_append_left hk, List.getElem_map, List.getElem_drop]
    have := hlink (recent.length - 256 + i) (by omega)
    rwa [getElem_congr_idx (show recent.length - 256 + i + 1 = recent.length - 255 + i by omega)]
      at this
  · -- The last kept block is the last block, whose hash comes last.
    have hk : ((recent.drop (recent.length - 255)).map (·.header.parentHash)).length ≤ i := by
      simp only [List.length_map, List.length_drop, Nat.sub_sub_self h255]
      omega
    rw [List.getElem_append_right hk]
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega), Option.some.injEq] at hr
    rw [getElem_congr_idx (show recent.length - 256 + i = recent.length - 1 by omega), hr, hh]
    simp only [List.length_map, List.length_drop, Nat.sub_sub_self h255, List.getElem_singleton]

/-! ## The checks of the block -/

/-- Before Paris, a block that passes its checks has ommers that pass theirs. -/
theorem checkBlock_validateOmmers {config : ChainConfig} {checkSeal : Bool}
    {recent : List RecentBlock} {block : Block fork Transaction} (hParis : fork < .paris)
    (h : checkBlock config checkSeal recent block = .ok ()) :
    validateOmmers config checkSeal recent block.header block.ommers = .ok () := by
  cases hv : validateOmmers config checkSeal recent block.header block.ommers with
  | ok u => rfl
  | error e =>
    exfalso
    unfold checkBlock at h
    simp only [hParis, ↓reduceIte, hv, Except.mapError, bind, Except.bind, throw, throwThe,
      MonadExceptOf.throw] at h
    repeat' (first | contradiction | (split at h))

/-- A block that passes its checks has transactions that all encode as items of its body. -/
theorem checkBlock_transactions {config : ChainConfig} {checkSeal : Bool}
    {recent : List RecentBlock} {block : Block fork Transaction}
    (h : checkBlock config checkSeal recent block = .ok ()) :
    ∃ items, block.transactions.mapM bodyItem = .ok items := by
  unfold checkBlock at h
  obtain ⟨_, hitems, -⟩ := bind_ok_iff.mp h
  unfold bodyItems at hitems
  cases hm : block.transactions.mapM bodyItem with
  | error e => simp [hm, Except.mapError, bind, Except.bind] at hitems
  | ok items => exact ⟨items, rfl⟩

/-- From Paris, a block that passes its checks has no ommers, and its header commits to none. -/
theorem checkBlock_paris {config : ChainConfig} {checkSeal : Bool}
    {recent : List RecentBlock} {block : Block fork Transaction} (hp : ¬ fork < .paris)
    (h : checkBlock config checkSeal recent block = .ok ()) :
    block.ommers = [] ∧ block.header.ommersHash = EMPTY_OMMER_HASH := by
  unfold checkBlock at h
  obtain ⟨_, _, h⟩ := bind_ok_iff.mp h
  obtain ⟨_, _, h⟩ := bind_ok_iff.mp h
  split at h
  · rename_i parent hblockState
    by_cases hF : parent.fork ≤ fork
    · simp only [hF, ↓reduceDIte] at h
      have hhead : checkHeaderWithoutSeal hF parent.header block.header
          (Fees.BlobBaseFee.chainBlobSchedule config fork block.header.number
            block.header.timestamp.toNat) = .ok () := by
        cases hs : checkSeal
        · simp only [hs, Bool.false_eq_true, ↓reduceIte] at h
          cases hc : checkHeaderWithoutSeal hF parent.header block.header
              (Fees.BlobBaseFee.chainBlobSchedule config fork block.header.number
                block.header.timestamp.toNat) with
          | ok u => rfl
          | error e => simp [hc, bind, Except.bind] at h
        · simp only [hs, ↓reduceIte] at h
          cases hc : validateHeader hF parent.header block.header
              (Fees.BlobBaseFee.chainBlobSchedule config fork block.header.number
                block.header.timestamp.toNat) with
          | ok u => exact checkHeaderWithoutSeal_of_validateHeader hc
          | error e => simp [hc, bind, Except.bind] at h
      obtain ⟨-, -, -, -, -, -, -, -, -, -, hpar, -⟩ := checkHeaderWithoutSeal_eq_ok_iff.mp hhead
      refine ⟨?_, (hpar hp).2.2⟩
      refine Classical.byContradiction fun hne => ?_
      have hne' : ¬ block.ommers.isEmpty = true := fun he => hne (List.isEmpty_iff.mp he)
      cases hs : checkSeal
      · simp only [hs, Bool.false_eq_true, ↓reduceIte] at h
        simp [hhead, bind, Except.bind, hp, hne', throw, throwThe, MonadExceptOf.throw] at h
        split at h <;> cases h
      · simp only [hs, ↓reduceIte] at h
        cases hc : validateHeader hF parent.header block.header
            (Fees.BlobBaseFee.chainBlobSchedule config fork block.header.number
              block.header.timestamp.toNat) with
        | ok u =>
          simp [hc, bind, Except.bind, hp, hne', throw, throwThe, MonadExceptOf.throw] at h
          split at h <;> cases h
        | error e => simp [hc, bind, Except.bind] at h
    · simp [hF, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
  · simp [throw, throwThe, MonadExceptOf.throw] at h

/-- From Paris, the checks of a block are the same with or without the seal.

A block from Paris has no proof of work, and no ommers by EIP-3675. -/
theorem checkBlock_seal_of_paris_le {config : ChainConfig} (checkSeal : Bool)
    {recent : List RecentBlock} {block : Block fork Transaction} (paris : .paris ≤ fork) :
    checkBlock config checkSeal recent block = checkBlock config false recent block := by
  have hlt : ¬ fork < .paris := Std.not_lt.mpr paris
  cases checkSeal
  · rfl
  · unfold checkBlock validateHeader
    simp only [hlt, ↓reduceIte, Bool.false_eq_true, bind_pure_unit]

/-- From Paris, the transition of a block is the same with or without the seal. -/
theorem stateTransition_seal_of_paris_le (chain : BlockChain) (block : Block fork Transaction)
    (checkSeal : Bool) (paris : .paris ≤ fork) :
    stateTransition chain block checkSeal = stateTransition chain block false := by
  simp only [stateTransition_unfold, checkBlock_seal_of_paris_le checkSeal paris]

/-! ## The checks against the output -/

/-- The roots that the output gives hold the state root of the state after the block. -/
theorem outputRoots_state {transactions : List Transaction}
    {withdrawals : Since .shapella fork (List Withdrawal)} {output : BlockOutput fork}
    {post : State} {roots : OutputRoots}
    (h : outputRoots transactions withdrawals output post = .ok roots) :
    stateRoot keccak256 post = .ok roots.stateRoot := by
  rw [outputRoots_unfold] at h
  obtain ⟨_, _, h⟩ := bind_ok_iff.mp h
  obtain ⟨postRoot, hPost, h⟩ := bind_ok_iff.mp h
  obtain ⟨_, _, h⟩ := bind_ok_iff.mp h
  obtain ⟨_, _, h⟩ := bind_ok_iff.mp h
  cases h
  exact mapError_ok_iff.mp hPost

/-- A block that passes the checks against its output used the gas that its header states.

Its state root and its Bloom filter are also those that its body gave. -/
theorem of_outputChecks {header : Header fork} {output : BlockOutput fork} {roots : OutputRoots}
    (h : firstFailure (outputChecks header output roots) = .ok ()) :
    output.gas.gasUsed = header.gasUsed ∧ roots.stateRoot = header.stateRoot ∧
      -- Its Bloom filter is the filter of its logs.
      logsBloom output.logs = header.bloom := by
  have all := (firstFailure_eq_ok_iff _).mp h
  have get : ∀ c ∈ outputChecks header output roots, c.1 = true := all
  -- The first five checks come first in the list, before the checks of later forks.
  have first : ∀ c ∈ [(decide (output.gas.gasUsed = header.gasUsed),
      BlockError.wrongGasUsed header.gasUsed output.gas.gasUsed),
      (decide (roots.transactionsRoot = header.transactionsRoot),
        .wrongTransactionsRoot header.transactionsRoot roots.transactionsRoot),
      (decide (roots.stateRoot = header.stateRoot),
        .wrongStateRoot header.stateRoot roots.stateRoot),
      (decide (roots.receiptRoot = header.receiptRoot),
        .wrongReceiptRoot header.receiptRoot roots.receiptRoot),
      (decide (logsBloom output.logs = header.bloom),
        .wrongBloom header.bloom (logsBloom output.logs))], c.1 = true :=
    fun c hc => get c (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ hc))))
  refine ⟨?_, ?_, ?_⟩
  · exact of_decide_eq_true (first _ (.head _))
  · exact of_decide_eq_true (first _ (.tail _ (.tail _ (.head _))))
  · have := first _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    simpa using this

/-- The roots of an output hold the transactions root of the transactions. -/
theorem outputRoots_transactions {transactions : List Transaction}
    {withdrawals : Since .shapella fork (List Withdrawal)} {output : BlockOutput fork}
    {post : State} {roots : OutputRoots}
    (h : outputRoots transactions withdrawals output post = .ok roots) :
    transactionsRoot transactions = .ok roots.transactionsRoot := by
  rw [outputRoots_unfold] at h
  obtain ⟨_, htx, h⟩ := bind_ok_iff.mp h
  obtain ⟨_, _, h⟩ := bind_ok_iff.mp h
  obtain ⟨_, _, h⟩ := bind_ok_iff.mp h
  obtain ⟨_, _, h⟩ := bind_ok_iff.mp h
  cases h
  exact mapError_ok_iff.mp htx

/-- The roots of an output hold the receipts root of its receipts. -/
theorem outputRoots_receipts {transactions : List Transaction}
    {withdrawals : Since .shapella fork (List Withdrawal)} {output : BlockOutput fork}
    {post : State} {roots : OutputRoots}
    (h : outputRoots transactions withdrawals output post = .ok roots) :
    receiptsRoot output.receipts = .ok roots.receiptRoot := by
  rw [outputRoots_unfold] at h
  obtain ⟨_, _, h⟩ := bind_ok_iff.mp h
  obtain ⟨_, _, h⟩ := bind_ok_iff.mp h
  obtain ⟨_, hr, h⟩ := bind_ok_iff.mp h
  obtain ⟨_, _, h⟩ := bind_ok_iff.mp h
  cases h
  exact mapError_ok_iff.mp hr

/-- From Shapella, the roots of an output hold the withdrawals root of the withdrawals. -/
theorem outputRoots_withdrawals {transactions : List Transaction}
    {withdrawals : Since .shapella fork (List Withdrawal)} {output : BlockOutput fork}
    {post : State} {roots : OutputRoots} (hs : .shapella ≤ fork)
    (h : outputRoots transactions withdrawals output post = .ok roots) :
    ∃ r, withdrawalsRoot (withdrawals hs) = .ok r ∧ roots.withdrawalsRoot = some r := by
  rw [outputRoots_unfold] at h
  obtain ⟨_, _, h⟩ := bind_ok_iff.mp h
  obtain ⟨_, _, h⟩ := bind_ok_iff.mp h
  obtain ⟨_, _, h⟩ := bind_ok_iff.mp h
  obtain ⟨w, hw, h⟩ := bind_ok_iff.mp h
  cases h
  simp only [withdrawalsRootOf, hs, ↓reduceDIte] at hw
  cases hr : withdrawalsRoot (withdrawals hs) with
  | error e => simp only [hr, Functor.map, Except.map, Except.mapError] at hw; cases hw
  | ok r =>
    simp only [hr, Functor.map, Except.map, Except.mapError, Except.ok.injEq] at hw
    exact ⟨r, rfl, hw.symm⟩

/-- A block that passes its output checks has the transactions root of its body. -/
theorem outputChecks_transactions {header : Header fork} {output : BlockOutput fork}
    {roots : OutputRoots} (h : firstFailure (outputChecks header output roots) = .ok ()) :
    roots.transactionsRoot = header.transactionsRoot := by
  have all := (firstFailure_eq_ok_iff _).mp h
  have := all (decide (roots.transactionsRoot = header.transactionsRoot),
    .wrongTransactionsRoot header.transactionsRoot roots.transactionsRoot) (by simp [outputChecks])
  simpa using this

/-- A block that passes its output checks has the receipts root of its body. -/
theorem outputChecks_receipts {header : Header fork} {output : BlockOutput fork}
    {roots : OutputRoots} (h : firstFailure (outputChecks header output roots) = .ok ()) :
    roots.receiptRoot = header.receiptRoot := by
  have all := (firstFailure_eq_ok_iff _).mp h
  have := all (decide (roots.receiptRoot = header.receiptRoot),
    .wrongReceiptRoot header.receiptRoot roots.receiptRoot)
    (by simp [outputChecks])
  simpa using this

/-- From Shapella, a block that passes its output checks has the withdrawals root of its body. -/
theorem outputChecks_withdrawals {header : Header fork} {output : BlockOutput fork}
    {roots : OutputRoots} (hs : .shapella ≤ fork)
    (h : firstFailure (outputChecks header output roots) = .ok ()) :
    roots.withdrawalsRoot = some (header.withdrawalsRoot hs) := by
  have all := (firstFailure_eq_ok_iff _).mp h
  have := all (decide (roots.withdrawalsRoot = some (header.withdrawalsRoot hs)),
    .wrongWithdrawalsRoot (header.withdrawalsRoot hs) roots.withdrawalsRoot)
    (by simp [outputChecks, hs])
  simpa using this

/-- From Glamsterdam, a block that passes the checks commits to the list of its body.

The hash of its header is the hash of the block access list that the body built. -/
theorem accessListHash_of_outputChecks {header : Header fork} {output : BlockOutput fork}
    {roots : OutputRoots} (hFork : .glamsterdam ≤ fork)
    (h : firstFailure (outputChecks header output roots) = .ok ()) :
    output.accessListHash = some (header.blockAccessListHash hFork) := by
  have all := (firstFailure_eq_ok_iff _).mp h
  have last : (decide (output.accessListHash = some (header.blockAccessListHash hFork)),
      BlockError.wrongBlockAccessListHash (header.blockAccessListHash hFork)
        output.accessListHash) ∈ outputChecks header output roots := by
    unfold outputChecks
    simp only [hFork, ↓reduceDIte]
    exact List.mem_append_right _ (List.mem_singleton_self _)
  exact of_decide_eq_true (all _ last)

/-- From Dencun, a block that passes the checks used the blob gas that its header states. -/
theorem blobGasUsed_of_outputChecks {header : Header fork} {output : BlockOutput fork}
    {roots : OutputRoots} (hFork : .dencun ≤ fork)
    (h : firstFailure (outputChecks header output roots) = .ok ()) :
    output.gas.blob = (header.blobGasUsed hFork).toNat := by
  have all := (firstFailure_eq_ok_iff _).mp h
  have blob : (decide (output.gas.blob = (header.blobGasUsed hFork).toNat),
      BlockError.wrongBlobGasUsed (header.blobGasUsed hFork).toNat output.gas.blob) ∈
        outputChecks header output roots := by
    unfold outputChecks
    simp only [hFork, ↓reduceDIte]
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
      (List.mem_singleton_self _)))
  exact of_decide_eq_true (all _ blob)

/-- From Pectra, passing output checks give the requests hash of the header. -/
theorem requestsHash_of_outputChecks {header : Header fork} {output : BlockOutput fork}
    {roots : OutputRoots} (hf : .pectra ≤ fork)
    (h : firstFailure (outputChecks header output roots) = .ok ()) :
    requestsHash output.requests = header.requestsHash hf := by
  apply of_decide_eq_true
  -- The requests check is one of the output checks from Pectra.
  exact (firstFailure_eq_ok_iff _).mp h
    (decide (requestsHash output.requests = header.requestsHash hf),
      .wrongRequestsHash (header.requestsHash hf) (requestsHash output.requests))
    (by simp [outputChecks, hf])

/-! ## The block access list -/

/-- Before Glamsterdam, a body gives no block access list. -/
theorem accessListHashOf_of_lt_glamsterdam {body : BodyState} {gasLimit : Nat}
    (h : fork < .glamsterdam) : accessListHashOf fork body gasLimit = .ok none := by
  have hpre : ¬fork ≥ .glamsterdam := Nat.not_le_of_lt h
  simp [accessListHashOf, hpre, pure, Except.pure]

/-- From Glamsterdam, the hash that a body gives is the hash of the list it built.

That list passes every check of a list alone: its order, its uniqueness and its size. -/
theorem accessListHashOf_eq_ok {body : BodyState} {gasLimit : Nat} {hash : Option Hash32}
    (h : accessListHashOf fork body gasLimit = .ok hash) (hFork : .glamsterdam ≤ fork) :
    -- The list is well formed and fits the item limit of the fork.
    BlockAccessList.check fork body.accessListBuilder.build gasLimit = .ok () ∧
      ∃ value, hash = some value ∧
        BlockAccessList.hash body.accessListBuilder.build = .ok value := by
  unfold accessListHashOf at h
  simp only [hFork, ↓reduceIte] at h
  obtain ⟨_, hCheck, h⟩ := bind_ok_iff.mp h
  obtain ⟨value, hHash, h⟩ := bind_ok_iff.mp (show _ >>= _ = _ from h)
  refine ⟨mapError_ok_iff.mp hCheck, value, ?_, mapError_ok_iff.mp hHash⟩
  cases h
  rfl

/-! ## The DAO transfer -/

/-- From Paris the DAO transfer leaves the block state as it was, whatever the configuration. -/
theorem daoTransfer_of_paris_le {config : ChainConfig} {number : Nat} {start : BlockState}
    (h : .paris ≤ fork) : daoTransfer config fork number start = .ok start := by
  have hNot : ¬fork < .paris := Nat.not_lt.mpr h
  simp only [daoTransfer, hNot, false_and, ↓reduceIte]
  rfl

/-- At a block that the configuration does not name for the DAO Fork, the state stays. -/
theorem daoTransfer_of_daoForkBlock_ne {config : ChainConfig} {number : Nat} {start : BlockState}
    (h : daoForkBlock config ≠ some number) :
    daoTransfer config fork number start = .ok start := by
  simp only [daoTransfer, h, and_false, ↓reduceIte]
  rfl

/-- Before Paris, at the DAO Fork block of the configuration, the DAO ether moves. -/
theorem daoTransfer_of_lt_paris {config : ChainConfig} {number : Nat} {start : BlockState}
    (h : fork < .paris) (hBlock : daoForkBlock config = some number) :
    daoTransfer config fork number start = runAsTransaction start (applyDaoFork fork) := by
  simp only [daoTransfer, h, hBlock, and_self, ↓reduceIte]

/-! ## The transactions -/

/-- The values of a transaction that enters the body, each with the step that gives it. -/
structure ApplyTransactionRun (env : BlockEnvironment fork) (index : Nat)
    (before : BodyOutput fork) (tx : Transaction) (overrides : BodyOverrides) where
  /-- What the inclusion check returns. -/
  included : Included
  /-- The inclusion check succeeds against the gas counts and the block state of the body before. -/
  includedOk :
    -- The overrides of a simulation can give the sender and lift rules of the check.
    checkInclusion env.chainId env before.gas (.ofBlock before.block) tx (overrides.senders index)
      overrides.lifted = .ok included
  /-- What the transaction leaves once it has run. -/
  out : TransactionOutput
  /-- The run of the transaction succeeds on the block state of the body before. -/
  outOk :
    -- The overrides can also move a precompile, and they lift the same rules.
    processTransaction env before.block included tx overrides.precompiles overrides.lifted =
      .ok out
  /-- The body after the transaction. -/
  body : BodyState
  /-- The state of the run joins the body before, at position `index + 1`. -/
  bodyOk :
    -- Position 0 of the block access list of EIP-7928 comes before the transactions.
    --
    -- So this transaction is at position `index + 1`.
    (before.body.beginBlockAccessIndex (UInt32.ofNat (index + 1))).joinCall out.state = .ok body
  /-- The outcome of the receipt of the transaction. -/
  outcome : Outcome fork
  /-- From Byzantium, the outcome is a status, true when the run has no error. -/
  outcomeOk :
    -- The status is that of EIP-658.
    ∀ byzantium : .byzantium ≤ fork, outcome = .status byzantium out.error.isNone
  /-- Before Byzantium, the state root of the body succeeds, and the outcome holds that root. -/
  outcomeBefore : ∀ pre : ¬.byzantium ≤ fork, ∃ root,
    stateRoot keccak256 body.blockState.applyChanges = .ok root ∧
      outcome = .postState (Nat.lt_of_not_le pre) root

/-- The output after a run: its body, with the counts, receipt, logs and result of the run added. -/
abbrev ApplyTransactionRun.result {env : BlockEnvironment fork} {index : Nat}
    {before : BodyOutput fork} {tx : Transaction} {overrides : BodyOverrides}
    (run : ApplyTransactionRun env index before tx overrides) : BodyOutput fork :=
  { body := run.body
    -- The gas counts of the block grow by those of the run.
    gas := before.gas.add run.out.blockGas
    -- The gas used that the receipts add up grows by the gas used of the run, after its refund.
    cumulativeGasUsed := before.cumulativeGasUsed + run.out.gasUsed
    -- The receipt holds the outcome, the new gas used of the receipts and the logs of the run.
    receipts := before.receipts ++ [(tx.type,
      makeReceipt run.outcome (before.cumulativeGasUsed + run.out.gasUsed) run.out.logs.toList)]
    -- The logs of the block grow by those of the run.
    logs := before.logs ++ run.out.logs.toList
    -- The result holds the message output, the gas before the refund, the error and simulated logs.
    transactionResults := before.transactionResults ++
      [⟨run.out.messageOutput, run.out.gasBeforeRefund, run.out.error,
        run.out.simulatedLogs.toList⟩] }

/-- A transaction that enters the body gives a run whose result is the output it returns. -/
theorem applyTransaction_steps {env : BlockEnvironment fork} {index : Nat}
    {before after : BodyOutput fork} {tx : Transaction} {overrides : BodyOverrides}
    (h : applyTransaction env index before tx overrides = .ok after) :
    ∃ run : ApplyTransactionRun env index before tx overrides, after = run.result := by
  rw [applyTransaction_unfold] at h
  obtain ⟨included, includedOk, h⟩ := bind_ok_iff.mp h
  obtain ⟨out, outOk, h⟩ := bind_ok_iff.mp h
  obtain ⟨body, bodyOk, h⟩ := bind_ok_iff.mp h
  -- The gas counts are local definitions, so the outcome is the next bind.
  dsimp only at h
  -- From Byzantium the outcome is a status, and before it the state root of the body.
  split at h
  · rename_i byzantium
    obtain ⟨outcome, outcomeOk, h⟩ := bind_ok_iff.mp h
    -- From Byzantium the step returns the status, with nothing that can fail.
    cases outcomeOk
    -- The output is the result of the run.
    cases h
    exact ⟨⟨included, mapError_ok_iff.mp includedOk, out, mapError_ok_iff.mp outOk, body,
      mapError_ok_iff.mp bodyOk, _, fun _ => rfl, fun pre => absurd byzantium pre⟩, rfl⟩
  · rename_i pre
    obtain ⟨outcome, outcomeOk, h⟩ := bind_ok_iff.mp h
    -- The state root succeeds, and the outcome holds it.
    obtain ⟨root, rootOk, rfl⟩ := map_ok_iff.mp outcomeOk
    -- The output is the result of the run.
    cases h
    exact ⟨⟨included, mapError_ok_iff.mp includedOk, out, mapError_ok_iff.mp outOk, body,
      mapError_ok_iff.mp bodyOk, _, fun byzantium => absurd byzantium pre,
      fun _ => ⟨root, mapError_ok_iff.mp rootOk, rfl⟩⟩, rfl⟩

/-- Given a run, the transaction enters the body and returns its result. -/
theorem applyTransaction_eq_result {env : BlockEnvironment fork} {index : Nat}
    {before : BodyOutput fork} {tx : Transaction} {overrides : BodyOverrides}
    (run : ApplyTransactionRun env index before tx overrides) :
    applyTransaction env index before tx overrides = .ok run.result := by
  rw [applyTransaction_unfold]
  -- The inclusion check, the run and the join give the values of the run.
  simp only [run.includedOk, run.outOk, run.bodyOk, Except.mapError, bind, Except.bind]
  -- The outcome is the status from Byzantium, and the state root of the body before Byzantium.
  split
  · rename_i byzantium
    -- From Byzantium the outcome of the run is the status that the step returns.
    simp only [ApplyTransactionRun.result, run.outcomeOk byzantium]
    rfl
  · rename_i pre
    obtain ⟨root, rootOk, outcomeEq⟩ := run.outcomeBefore pre
    -- Before Byzantium the state root succeeds, and the outcome of the run holds it.
    simp only [ApplyTransactionRun.result, rootOk, outcomeEq, Functor.map, Except.map]
    rfl

/-- A transaction that enters the body never lowers the cumulative gas of the receipts.

This holds for any observer whose monads are those of EVM errors and of block errors. -/
theorem applyTransactionWith_cumulativeGasUsed_le
    {obs : BodyObserver (Except EvmError) (Except BlockError) fork}
    {env : BlockEnvironment fork} {index : Nat} {before after : BodyOutput fork}
    {tx : Transaction} {overrides : BodyOverrides}
    (h : applyTransactionWith obs env index before tx overrides = .ok after) :
    before.cumulativeGasUsed ≤ after.cumulativeGasUsed := by
  unfold applyTransactionWith at h
  obtain ⟨_, _, h⟩ := bind_ok_iff.mp h
  obtain ⟨_, _, h⟩ := bind_ok_iff.mp h
  obtain ⟨_, _, h⟩ := bind_ok_iff.mp h
  obtain ⟨_, _, h⟩ := bind_ok_iff.mp h
  -- Before and from Byzantium, the output adds the gas used of the run.
  split at h
  · simp only [bind, Except.bind, pure, Except.pure] at h
    cases h
    exact Nat.le_add_right _ _
  · obtain ⟨_, _, h⟩ := bind_ok_iff.mp h
    cases h
    exact Nat.le_add_right _ _

/-- A transaction that enters the body adds one receipt, with the new cumulative gas. -/
theorem applyTransaction_receipts {env : BlockEnvironment fork} {index : Nat}
    {before after : BodyOutput fork} {tx : Transaction} {overrides : BodyOverrides}
    (h : applyTransaction env index before tx overrides = .ok after) :
    ∃ outcome logs, after.receipts =
      before.receipts ++ [(tx.type, makeReceipt outcome after.cumulativeGasUsed logs)] := by
  obtain ⟨run, rfl⟩ := applyTransaction_steps h
  exact ⟨run.outcome, run.out.logs.toList, rfl⟩

/-- A transaction that enters the body adds one receipt and one result, the result of its run. -/
theorem applyTransaction_transactionResults {env : BlockEnvironment fork} {index : Nat}
    -- The outputs of the body before and after the transaction, and the transaction.
    {before after : BodyOutput fork} {tx : Transaction}
    -- The overrides of a simulation, which may be any.
    {overrides : BodyOverrides}
    -- The transaction at `index` enters the body.
    (h : applyTransaction env index before tx overrides = .ok after) :
    -- Some included transaction and some output of its run exist.
    ∃ included out,
      -- The checks of inclusion pass on the block state before it, and give `included`.
      checkInclusion env.chainId env before.gas (.ofBlock before.block) tx
        (overrides.senders index) overrides.lifted = .ok included ∧
      -- The transaction runs on that block state and gives `out`.
      processTransaction env before.block included tx overrides.precompiles overrides.lifted =
        .ok out ∧
      -- The body gains one receipt.
      after.receipts.length = before.receipts.length + 1 ∧
      -- It gains the result of its message output, gas before the refund, error and simulated logs.
      after.transactionResults = before.transactionResults ++
        [⟨out.messageOutput, out.gasBeforeRefund, out.error, out.simulatedLogs.toList⟩] := by
  obtain ⟨run, rfl⟩ := applyTransaction_steps h
  -- The run adds one receipt and one result.
  exact ⟨run.included, run.out, run.includedOk, run.outOk, by simp, rfl⟩

/-- From Byzantium, a transaction that enters the body adds a receipt and a result that agree.

The receipt has a successful status exactly when the result has no error. -/
theorem applyTransaction_status {env : BlockEnvironment fork} {index : Nat}
    {before after : BodyOutput fork} {tx : Transaction} {overrides : BodyOverrides}
    (hb : .byzantium ≤ fork) (h : applyTransaction env index before tx overrides = .ok after) :
    ∃ (result : TransactionResult) (gas : Nat) (bloom : Bytes256) (logs : List Log),
      after.transactionResults = before.transactionResults ++ [result] ∧
      after.receipts = before.receipts ++ [(tx.type, .regular (
       .status hb result.error.isNone) gas bloom logs)] := by
  obtain ⟨run, rfl⟩ := applyTransaction_steps h
  refine ⟨_, before.cumulativeGasUsed + run.out.gasUsed, logsBloom run.out.logs.toList,
    run.out.logs.toList, rfl, ?_⟩
  -- From Byzantium the outcome of the receipt is the status of the run.
  simp only [makeReceipt, run.outcomeOk hb]

/-- The logs of a frame transaction are the logs of its frame receipts, in order. -/
theorem processFrameTransaction_logs {env : BlockEnvironment fork} {validation : FrameValidation}
    {txEnv : FrameTxEnv} {fees : FrameFees} {baseFee blobBaseFee : Nat}
    {state : State.TransactionState} {precompiles : Address → Option Address}
    {out : FrameTxOutput}
    (h : processFrameTransaction fork env validation txEnv fees baseFee blobBaseFee state
      precompiles = .ok out) :
    out.logs = out.receipts.flatMap (·.logs) := by
  unfold processFrameTransaction at h
  obtain ⟨run, -, h⟩ := bind_ok_iff.mp h
  split at h
  · rename_i payer _
    obtain ⟨_, -, h⟩ := bind_ok_iff.mp h
    obtain ⟨_, -, h⟩ := bind_ok_iff.mp h
    cases h
    simp [List.flatMap_def]
  · cases h

/-- The payer of a frame transaction pays at most the execution gas and the state gas of the block.

The refund lowers what the payer pays, and never what the block counts. -/
theorem settleFrameGas_gasUsed_le (standardGasLimit calldataFloor unused refund stateGas : Nat) :
    (settleFrameGas standardGasLimit calldataFloor unused refund stateGas).gasUsed ≤
      (settleFrameGas standardGasLimit calldataFloor unused refund stateGas).executionGas +
        (settleFrameGas standardGasLimit calldataFloor unused refund stateGas).stateGas := by
  simp only [settleFrameGas]
  omega

/-- The payer of a frame transaction that runs pays at most the gas that its block counts. -/
theorem processFrameTransaction_gasUsed_le {env : BlockEnvironment fork}
    {validation : FrameValidation} {txEnv : FrameTxEnv} {fees : FrameFees}
    {baseFee blobBaseFee : Nat} {state : State.TransactionState}
    {precompiles : Address → Option Address} {out : FrameTxOutput}
    (h : processFrameTransaction fork env validation txEnv fees baseFee blobBaseFee state
      precompiles = .ok out) :
    out.settlement.gasUsed ≤ out.settlement.executionGas + out.settlement.stateGas := by
  unfold processFrameTransaction at h
  obtain ⟨run, -, h⟩ := bind_ok_iff.mp h
  split at h
  · obtain ⟨_, -, h⟩ := bind_ok_iff.mp h
    obtain ⟨_, -, h⟩ := bind_ok_iff.mp h
    cases h
    exact settleFrameGas_gasUsed_le ..
  · cases h

/-- A frame transaction that enters the body passes its checks, and its frames run.

It adds the receipt of the frame transaction, the gas of its settlement and its logs. -/
theorem applyFrameTransaction_eq_ok {env : BlockEnvironment fork} {index : Nat}
    -- The outputs of the body before and after the frame transaction, and the transaction.
    {before after : BodyOutput fork} {tx : FrameTransactions.FrameTransaction}
    -- The overrides of a simulation, which may be any.
    {overrides : BodyOverrides}
    -- The frame transaction at `index` enters the body.
    (h : applyFrameTransaction (N := Except BlockError) env index before tx overrides =
      .ok after) :
    -- Some included frame transaction and some output of its frames exist.
    ∃ (included : FrameIncluded fork) (out : FrameTxOutput),
      -- The checks of inclusion pass on the block state before it, and give `included`.
      checkFrameInclusion env.chainId env before.gas (.ofBlock before.block) tx = .ok included ∧
      -- Its frames run from the state of the checks and give `out`.
      processFrameTransaction fork env included.validation (included.env tx) included.fees
        (baseFeeOf env) (blobGasPriceOf env) included.state overrides.precompiles = .ok out ∧
      -- The body, at the next position of the builder, joins the state of the run.
      (before.body.beginBlockAccessIndex (UInt32.ofNat (index + 1))).joinCall out.state =
        .ok after.body ∧
      -- The gas of the block grows by the execution, state and blob gas of the transaction.
      after.gas = before.gas.add ⟨out.settlement.executionGas, out.settlement.stateGas,
        Transactions.calculateTotalBlobGas (.frame tx)⟩ ∧
      -- The cumulative gas grows by the gas that the settlement charges.
      after.cumulativeGasUsed = before.cumulativeGasUsed + out.settlement.gasUsed ∧
      -- The body gains the frame receipt, with the new cumulative gas, the payer and its frames.
      after.receipts = before.receipts ++ [(.frame,
        .frame included.since after.cumulativeGasUsed out.payer out.receipts)] ∧
      -- The body gains the logs of the run.
      after.logs = before.logs ++ out.logs ∧
      -- It gains a result with no output, the gas of the settlement, no error and the logs.
      after.transactionResults = before.transactionResults ++
        [⟨.empty, out.settlement.executionGas + out.settlement.stateGas, none, out.logs⟩] := by
  rw [applyFrameTransaction_unfold] at h
  obtain ⟨included, hi, h⟩ := bind_ok_iff.mp h
  obtain ⟨out, ho, h⟩ := bind_ok_iff.mp h
  obtain ⟨body, hb, h⟩ := bind_ok_iff.mp h
  cases h
  exact ⟨included, out, mapError_ok_iff.mp hi, mapError_ok_iff.mp ho, mapError_ok_iff.mp hb,
    rfl, rfl, rfl, rfl, rfl⟩

/-- Before Hegotá, a frame transaction makes its block invalid: its type does not exist. -/
theorem applyFrameTransaction_of_lt_hegota {env : BlockEnvironment fork} {index : Nat}
    {before : BodyOutput fork} {tx : FrameTransactions.FrameTransaction}
    {overrides : BodyOverrides} (hlt : fork < .hegota) :
    applyFrameTransaction (N := Except BlockError) env index before tx overrides =
      .error (.invalidTransaction index (.transaction
        (.unsupportedType FrameTransactions.FRAME_TX_TYPE))) := by
  rw [applyFrameTransaction_unfold]
  have hnot : ¬Fork.hegota ≤ fork := Nat.not_le_of_lt hlt
  simp [checkFrameInclusion, hnot, throw, throwThe, MonadExceptOf.throw, Except.mapError, bind,
    Except.bind]

/-- A frame transaction is never invalid for the code of its sender, which it names. -/
theorem applyFrameTransaction_ne_senderNotEoa {env : BlockEnvironment fork} {index : Nat}
    {before : BodyOutput fork} {tx : FrameTransactions.FrameTransaction}
    {overrides : BodyOverrides} (i : Nat) (address : Address) :
    applyFrameTransaction (N := Except BlockError) env index before tx overrides ≠
      .error (.invalidTransaction i (.senderNotEoa address)) := by
  rw [applyFrameTransaction_unfold]
  intro h
  rcases bind_eq_error h with h | ⟨included, -, h⟩
  · obtain ⟨e, he, heq⟩ := mapError_eq_error h
    cases heq
    rcases checkFrameInclusion_error he with ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h
  rcases bind_eq_error h with h | ⟨out, -, h⟩
  · obtain ⟨e, -, heq⟩ := mapError_eq_error h
    cases e <;> cases heq
  rcases bind_eq_error h with h | ⟨_, -, h⟩
  · obtain ⟨_, -, heq⟩ := mapError_eq_error h
    cases heq
  · cases h

/-- A transaction of a body that runs is one with one call, or a frame transaction from Hegotá. -/
theorem applyBodyTransaction_cases {env : BlockEnvironment fork} {index : Nat}
    {before after : BodyOutput fork} {tx : Transaction} {overrides : BodyOverrides}
    (h : applyBodyTransaction env index before tx overrides = .ok after) :
    (tx.isFrame = false ∧ applyTransaction env index before tx overrides = .ok after) ∨
      ∃ frame, tx = .frame frame ∧ Fork.hegota ≤ fork ∧
        applyFrameTransaction (N := Except BlockError) env index before frame overrides =
          .ok after := by
  rw [applyBodyTransaction_unfold] at h
  cases tx with
  | frame frame =>
    obtain ⟨included, -⟩ := applyFrameTransaction_eq_ok h
    exact .inr ⟨frame, rfl, included.since, h⟩
  | _ => exact .inl ⟨rfl, h⟩

/-- Before Hegotá, or for a transaction with one call, a body runs the transaction with its call.
-/
theorem applyBodyTransaction_regular {env : BlockEnvironment fork} {index : Nat}
    {before after : BodyOutput fork} {tx : Transaction} {overrides : BodyOverrides}
    (h : applyBodyTransaction env index before tx overrides = .ok after)
    (regular : fork < .hegota ∨ tx.isFrame = false) :
    tx.isFrame = false ∧ applyTransaction env index before tx overrides = .ok after := by
  rcases applyBodyTransaction_cases h with h | ⟨frame, rfl, hf, -⟩
  · exact h
  · rcases regular with hlt | hfr
    · exact absurd hf (Nat.not_le_of_lt hlt)
    · cases hfr

/-- A transaction that enters the body adds one receipt and one result.

The receipt has the new cumulative gas and the filter of its logs, which the body adds. -/
theorem applyBodyTransaction_receipts {env : BlockEnvironment fork} {index : Nat}
    {before after : BodyOutput fork} {tx : Transaction} {overrides : BodyOverrides}
    -- The transaction, of either kind, at `index` enters the body.
    (h : applyBodyTransaction env index before tx overrides = .ok after) :
    -- The body gains one receipt `receipt`, of the type of the transaction.
    ∃ receipt : Receipt fork, after.receipts = before.receipts ++ [(tx.type, receipt)] ∧
      -- The receipt has the new cumulative gas.
      receipt.cumulativeGasUsed = after.cumulativeGasUsed ∧
      -- Its bloom is the filter of its logs.
      receipt.bloom = logsBloom receipt.logs ∧
      -- The cumulative gas does not fall.
      before.cumulativeGasUsed ≤ after.cumulativeGasUsed ∧
      -- The body gains one result.
      after.transactionResults.length = before.transactionResults.length + 1 ∧
      -- The body gains the logs of the receipt.
      after.logs = before.logs ++ receipt.logs := by
  rcases applyBodyTransaction_cases h with ⟨-, h⟩ | ⟨frame, rfl, -, h⟩
  · obtain ⟨run, rfl⟩ := applyTransaction_steps h
    -- The run adds the receipt of its outcome, with the gas used and the logs of the run.
    exact ⟨_, rfl, rfl, rfl, Nat.le_add_right _ _, by simp, rfl⟩
  · obtain ⟨included, out, -, ho, -, -, hcum, hr, hl, hres⟩ := applyFrameTransaction_eq_ok h
    refine ⟨_, hr, rfl, rfl, by omega, by simp [hres], ?_⟩
    rw [hl, processFrameTransaction_logs ho]
    rfl

/-- The transactions of a body that runs give as many results as receipts. -/
theorem applyTransactions_transactionResults_length {env : BlockEnvironment fork} {body : BodyState}
    {transactions : List Transaction} {overrides : BodyOverrides} {output : BodyOutput fork}
    (h : applyTransactions env body transactions overrides = .ok output) :
    output.transactionResults.length = output.receipts.length := by
  refine foldlM_ok_invariant
    (fun b : BodyOutput fork => b.transactionResults.length = b.receipts.length)
    ?_ rfl h
  rintro before ⟨tx, index⟩ after hBefore hStep
  obtain ⟨_, hReceipts, -, -, -, hResults, -⟩ := applyBodyTransaction_receipts hStep
  rw [hResults, hBefore, hReceipts]
  simp

/-- The transactions of a body that runs give one receipt each. -/
theorem applyTransactions_receipts_length {env : BlockEnvironment fork} {body : BodyState}
    {transactions : List Transaction} {overrides : BodyOverrides} {output : BodyOutput fork}
    (h : applyTransactions env body transactions overrides = .ok output) :
    output.receipts.length = transactions.length := by
  have count := foldlM_ok_weighted (fun (b : BodyOutput fork) c => b.receipts.length = c)
    (fun _ => 1) (fun _ _ _ _ hBefore hStep => by
      obtain ⟨_, hReceipts, -⟩ := applyBodyTransaction_receipts hStep
      rw [hReceipts, List.length_append, hBefore]
      rfl) rfl h
  simpa [List.map_const', List.sum_replicate_nat] using count

/-- A transaction that cannot enter its block makes the block invalid, with its error. -/
theorem applyTransaction_of_checkInclusion {env : BlockEnvironment fork} {index : Nat}
    {before : BodyOutput fork} {tx : Transaction} {e : InclusionError}
    (h : checkInclusion env.chainId env before.gas (.ofBlock before.block) tx =
      .error e) :
    applyTransaction env index before tx = .error (.invalidTransaction index e) := by
  simp [applyTransaction_unfold, h, Except.mapError, bind, Except.bind]

/-- A call that joins the body leaves each account as the call left it. -/
theorem BodyState.getAccount_joinCall {body body' : BodyState} {tx : State.TransactionState}
    (h : body.joinCall tx = .ok body') (address : Address) :
    (State.TransactionState.ofBlock body'.blockState).getAccount address =
      tx.getAccount address := by
  unfold BodyState.joinCall at h
  obtain ⟨_, -, h⟩ := bind_ok_iff.mp h
  cases h
  exact State.TransactionState.getAccount_ofBlock_incorporateTxIntoBlock tx address

/-- A run of transactions reaches each of them, and the result of each relates to the end. -/
theorem applyTransactions_steps {env : BlockEnvironment fork} {body : BodyState}
    -- The transactions of the body and the output of their run.
    {transactions : List Transaction} {output : BodyOutput fork}
    -- A relation between outputs of the body.
    (R : BodyOutput fork → BodyOutput fork → Prop)
    -- The relation is reflexive.
    (refl : ∀ a, R a a)
    -- The relation is transitive.
    (trans : ∀ {a b c}, R a b → R b c → R a c)
    -- Each transaction that enters the body relates the output before it to the output after it.
    (step : ∀ {index before after tx}, applyBodyTransaction env index before tx = .ok after →
      R before after)
    -- The transactions run from the body `body` and give `output`.
    (h : applyTransactions env body transactions = .ok output) :
    -- Then the body before the first transaction is related to the end.
    R ⟨body, .zero, 0, [], [], []⟩ output ∧ ∀ i (hi : i < transactions.length), ∃ before next,
      -- For the transaction at index `i`, from 0, the transactions before it run.
      applyTransactions env body (transactions.take i) = .ok before ∧
      -- That transaction then enters the body, with the output `next`.
      applyBodyTransaction env i before transactions[i] = .ok next ∧ R next output := by
  obtain ⟨hStart, hSteps⟩ := foldlM_ok_steps R refl trans (fun _ _ _ hStep => step hStep) h
  refine ⟨hStart, fun i hi => ?_⟩
  obtain ⟨before, next, hBefore, hNext, hEnd⟩ := hSteps i (by simpa using hi)
  simp only [List.getElem_zipIdx, Nat.zero_add] at hNext
  refine ⟨before, next, ?_, hNext, hEnd⟩
  rw [applyTransactions_unfold]
  rw [zipIdx_take]
  exact hBefore

/-- A body with no frame transaction runs each transaction with its one call. -/
theorem applyTransactions_eq_of_regular {env : BlockEnvironment fork} {body : BodyState}
    {transactions : List Transaction} {overrides : BodyOverrides}
    (regular : ∀ tx ∈ transactions, tx.isFrame = false) :
    applyTransactions env body transactions overrides =
      transactions.zipIdx.foldlM
        (fun before (tx, index) => applyTransaction env index before tx overrides)
        ⟨body, .zero, 0, [], [], []⟩ := by
  rw [applyTransactions_unfold]
  generalize (⟨body, .zero, 0, [], [], []⟩ : BodyOutput fork) = init
  have hall : ∀ x ∈ transactions.zipIdx, x.1.isFrame = false :=
    fun x hx => regular _ (List.fst_mem_of_mem_zipIdx hx)
  generalize transactions.zipIdx = l at hall ⊢
  induction l generalizing init with
  | nil => rfl
  | cons x l ih =>
    rcases x with ⟨tx, index⟩
    simp only [List.foldlM_cons]
    rw [applyBodyTransaction_of_not_frame _ _ _ _ (hall _ List.mem_cons_self)]
    congr 1
    funext b
    exact ih b fun y hy => hall y (List.mem_cons_of_mem _ hy)

/-- Before Hegotá, or in a body with no frame transaction, the transactions run with one call each.
-/
theorem applyTransactions_fold_regular {env : BlockEnvironment fork} {body : BodyState}
    {transactions : List Transaction} {overrides : BodyOverrides} {output : BodyOutput fork}
    (regular : fork < .hegota ∨ ∀ tx ∈ transactions, tx.isFrame = false)
    (h : applyTransactions env body transactions overrides = .ok output) :
    transactions.zipIdx.foldlM
        (fun before (tx, index) => applyTransaction env index before tx overrides)
        ⟨body, .zero, 0, [], [], []⟩ = .ok output := by
  rcases regular with hlt | hall
  · rw [applyTransactions_unfold] at h
    generalize (⟨body, .zero, 0, [], [], []⟩ : BodyOutput fork) = init at h ⊢
    generalize transactions.zipIdx = l at h ⊢
    induction l generalizing init with
    | nil => exact h
    | cons x l ih =>
      rcases x with ⟨tx, index⟩
      rw [List.foldlM_cons] at h ⊢
      obtain ⟨mid, h1, h2⟩ := bind_ok_iff.mp h
      dsimp only at h1 ⊢
      rw [(applyBodyTransaction_regular h1 (.inl hlt)).2]
      exact ih mid h2
  · rw [← applyTransactions_eq_of_regular hall]
    exact h

/-- A run of transactions reaches each of them, as with `applyTransactions_steps`.

Before Hegotá, or in a body with no frame transaction, each runs with its one call. -/
theorem applyTransactions_steps_regular {env : BlockEnvironment fork} {body : BodyState}
    {transactions : List Transaction} {output : BodyOutput fork}
    (regular : fork < .hegota ∨ ∀ tx ∈ transactions, tx.isFrame = false)
    (R : BodyOutput fork → BodyOutput fork → Prop) (refl : ∀ a, R a a)
    (trans : ∀ {a b c}, R a b → R b c → R a c)
    (step : ∀ {index before after tx}, applyTransaction env index before tx = .ok after →
      R before after)
    (h : applyTransactions env body transactions = .ok output) :
    R ⟨body, .zero, 0, [], [], []⟩ output ∧ ∀ i (hi : i < transactions.length), ∃ before next,
      applyTransactions env body (transactions.take i) = .ok before ∧
      transactions[i].isFrame = false ∧
      applyTransaction env i before transactions[i] = .ok next ∧ R next output := by
  rcases regular with hlt | hall
  · obtain ⟨hStart, hSteps⟩ := applyTransactions_steps R refl trans
      (fun hStep => step (applyBodyTransaction_regular hStep (.inl hlt)).2) h
    refine ⟨hStart, fun i hi => ?_⟩
    obtain ⟨before, next, hBefore, hNext, hEnd⟩ := hSteps i hi
    obtain ⟨hFrame, hRun⟩ := applyBodyTransaction_regular hNext (.inl hlt)
    exact ⟨before, next, hBefore, hFrame, hRun, hEnd⟩
  · rw [applyTransactions_eq_of_regular hall] at h
    obtain ⟨hStart, hSteps⟩ := foldlM_ok_steps R refl trans (fun _ _ _ hStep => step hStep) h
    refine ⟨hStart, fun i hi => ?_⟩
    obtain ⟨before, next, hBefore, hNext, hEnd⟩ := hSteps i (by simpa using hi)
    simp only [List.getElem_zipIdx, Nat.zero_add] at hNext
    refine ⟨before, next, ?_, hall _ (List.getElem_mem hi), hNext, hEnd⟩
    rw [applyTransactions_eq_of_regular fun tx htx => hall tx (List.mem_of_mem_take htx)]
    rw [zipIdx_take]
    exact hBefore

/-- A property of the body that each transaction keeps, the run of the transactions keeps. -/
theorem applyTransactions_invariant {env : BlockEnvironment fork} {body : BodyState}
    {transactions : List Transaction} {overrides : BodyOverrides} {output : BodyOutput fork}
    (P : BodyOutput fork → Prop)
    (step : ∀ {index before after tx}, tx ∈ transactions → P before →
      applyBodyTransaction env index before tx overrides = .ok after → P after)
    (start : P ⟨body, .zero, 0, [], [], []⟩)
    (h : applyTransactions env body transactions overrides = .ok output) : P output := by
  rw [applyTransactions_unfold] at h
  exact foldlM_ok_invariant_of_mem P
    (fun _ x _ mem hb hstep => step (List.fst_mem_of_mem_zipIdx mem) hb hstep) start h

/-- A property that each transaction with one call keeps, the run of the transactions keeps.

It holds before Hegotá, or for a body with no frame transaction. -/
theorem applyTransactions_invariant_regular {env : BlockEnvironment fork} {body : BodyState}
    {transactions : List Transaction} {overrides : BodyOverrides} {output : BodyOutput fork}
    (regular : fork < .hegota ∨ ∀ tx ∈ transactions, tx.isFrame = false)
    (P : BodyOutput fork → Prop)
    (step : ∀ {index before after tx}, P before →
      applyTransaction env index before tx overrides = .ok after → P after)
    (start : P ⟨body, .zero, 0, [], [], []⟩)
    (h : applyTransactions env body transactions overrides = .ok output) : P output :=
  applyTransactions_invariant P (fun mem hb hstep =>
    step hb (applyBodyTransaction_regular hstep
      (regular.imp_right fun hall => hall _ mem)).2) start h

/-- Before Hegotá, or in a body with no frame transaction, no receipt is a frame receipt. -/
theorem applyTransactions_receipts_not_frame {env : BlockEnvironment fork} {body : BodyState}
    {transactions : List Transaction} {output : BodyOutput fork}
    (regular : fork < .hegota ∨ ∀ tx ∈ transactions, tx.isFrame = false)
    (h : applyTransactions env body transactions = .ok output) :
    ∀ p ∈ output.receipts, p.2.isFrame = false :=
  applyTransactions_invariant_regular regular
    (fun b : BodyOutput fork => ∀ p ∈ b.receipts, p.2.isFrame = false)
    (fun hb hstep => by
      obtain ⟨outcome, logs, hr⟩ := applyTransaction_receipts hstep
      intro p hp
      rw [hr] at hp
      rcases List.mem_append.mp hp with hp | hp
      · exact hb p hp
      · cases List.mem_singleton.mp hp
        rfl) (by simp) h

/-- The transactions of a body that runs give receipts whose types are below `0xc0`. -/
theorem applyTransactions_receipts_type_lt {env : BlockEnvironment fork} {body : BodyState}
    {transactions : List Transaction} {overrides : BodyOverrides} {output : BodyOutput fork}
    (h : applyTransactions env body transactions overrides = .ok output) :
    ∀ p ∈ output.receipts, p.1.toByte < 0xc0 :=
  applyTransactions_invariant (fun b : BodyOutput fork => ∀ p ∈ b.receipts, p.1.toByte < 0xc0)
    (fun {_ _ _ tx} _ hb hstep => by
      obtain ⟨_, hr, -⟩ := applyBodyTransaction_receipts hstep
      intro p hp
      rw [hr] at hp
      rcases List.mem_append.mp hp with hp | hp
      · exact hb p hp
      · cases List.mem_singleton.mp hp
        -- The type of a transaction is at most 6.
        exact UInt8.lt_of_le_of_lt (Transaction.type_le tx)
          (by decide : (6 : UInt8) < 0xc0)) (by simp) h

/-- A body that runs gives frame receipts exactly for the type of a frame transaction. -/
theorem applyTransactions_receipts_isFrame {env : BlockEnvironment fork} {body : BodyState}
    {transactions : List Transaction} {overrides : BodyOverrides} {output : BodyOutput fork}
    (h : applyTransactions env body transactions overrides = .ok output) :
    ∀ p ∈ output.receipts, p.2.isFrame = (p.1 == TxType.frame) :=
  applyTransactions_invariant
    (fun b : BodyOutput fork =>
      ∀ p ∈ b.receipts, p.2.isFrame = (p.1 == TxType.frame))
    (fun {_ before after tx} _ hb hstep => by
      obtain ⟨receipt, hr, hform⟩ : ∃ receipt : Receipt fork,
          after.receipts = before.receipts ++ [(tx.type, receipt)] ∧
            receipt.isFrame = (tx.type == TxType.frame) := by
        rcases applyBodyTransaction_cases hstep with
          ⟨notFrame, regular⟩ | ⟨_, rfl, _, framed⟩
        -- A transaction with one call has a receipt of one call, and a type other than 6.
        · obtain ⟨_, _, hr⟩ := applyTransaction_receipts regular
          exact ⟨_, hr, by cases tx <;> first | rfl | cases notFrame⟩
        -- A frame transaction has a frame receipt, of type 6.
        · obtain ⟨_, _, _, _, _, _, _, hr, _, _⟩ := applyFrameTransaction_eq_ok framed
          exact ⟨_, hr, rfl⟩
      intro p hp
      rw [hr] at hp
      rcases List.mem_append.mp hp with hp | hp
      · exact hb p hp
      · cases List.mem_singleton.mp hp
        exact hform) (by simp) h

/-- A transaction that enters the body joins its state to the body, at position `index + 1`. -/
theorem applyBodyTransaction_join {env : BlockEnvironment fork} {index : Nat}
    {before after : BodyOutput fork} {tx : Transaction}
    (h : applyBodyTransaction env index before tx = .ok after) :
    ∃ state : State.TransactionState,
      (before.body.beginBlockAccessIndex (UInt32.ofNat (index + 1))).joinCall state =
        .ok after.body := by
  rcases applyBodyTransaction_cases h with ⟨-, h⟩ | ⟨frame, rfl, -, h⟩
  · obtain ⟨run, rfl⟩ := applyTransaction_steps h
    exact ⟨run.out.state, run.bodyOk⟩
  · obtain ⟨_, out, -, -, hJoin, -⟩ := applyFrameTransaction_eq_ok h
    exact ⟨out.state, hJoin⟩

/-- The receipts of the transactions of a body have the Bloom filters of their logs.

Their cumulative gas never decreases, and stays at most the cumulative gas of the output. -/
theorem applyTransactions_receipts {fork : Fork} {env : Evm.BlockEnvironment fork}
    {body : BodyState} {transactions : List Transaction} {output : BodyOutput fork}
    (h : applyTransactions env body transactions = .ok output) :
    (∀ p ∈ output.receipts, p.2.bloom = logsBloom p.2.logs) ∧
      (output.receipts.map (·.2.cumulativeGasUsed)).Pairwise (· ≤ ·) ∧
      ∀ p ∈ output.receipts, p.2.cumulativeGasUsed ≤ output.cumulativeGasUsed := by
  have step : ∀ {index : Nat} {before after : BodyOutput fork} {tx : Transaction},
      applyBodyTransaction env index before tx = .ok after →
      (((∀ p ∈ before.receipts, p.2.bloom = logsBloom p.2.logs) ∧
        (before.receipts.map (fun p : TxType × Receipt fork => p.2.cumulativeGasUsed)).Pairwise
          (· ≤ ·) ∧
        ∀ p ∈ before.receipts, p.2.cumulativeGasUsed ≤ before.cumulativeGasUsed) →
      ((∀ p ∈ after.receipts, p.2.bloom = logsBloom p.2.logs) ∧
        (after.receipts.map (fun p : TxType × Receipt fork => p.2.cumulativeGasUsed)).Pairwise
          (· ≤ ·) ∧
        ∀ p ∈ after.receipts, p.2.cumulativeGasUsed ≤ after.cumulativeGasUsed)) := by
    intro index before after tx hstep hinv
    obtain ⟨receipt, hr, hcum, hbloom, hle, -⟩ := applyBodyTransaction_receipts hstep
    obtain ⟨hb, hp, hl⟩ := hinv
    rw [hr]
    refine ⟨?_, ?_, ?_⟩
    · intro p hp
      rcases List.mem_append.mp hp with hp | hp
      · exact hb p hp
      · cases List.mem_singleton.mp hp
        exact hbloom
    · simp only [List.map_append, List.pairwise_append]
      refine ⟨hp, by simp, ?_⟩
      intro a ha b hb'
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp ha
      simp only [List.map_cons, List.map_nil, List.mem_singleton] at hb'
      subst hb'
      rw [hcum]
      exact Nat.le_trans (hl q hq) hle
    · intro p hp
      rcases List.mem_append.mp hp with hp | hp
      · exact Nat.le_trans (hl p hp) hle
      · cases List.mem_singleton.mp hp
        exact Nat.le_of_eq hcum
  obtain ⟨hR, -⟩ := applyTransactions_steps
    (fun a b : BodyOutput fork =>
      ((∀ p ∈ a.receipts, p.2.bloom = logsBloom p.2.logs) ∧
        (a.receipts.map (fun p : TxType × Receipt fork => p.2.cumulativeGasUsed)).Pairwise
          (· ≤ ·) ∧
        ∀ p ∈ a.receipts, p.2.cumulativeGasUsed ≤ a.cumulativeGasUsed) →
      ((∀ p ∈ b.receipts, p.2.bloom = logsBloom p.2.logs) ∧
        (b.receipts.map (fun p : TxType × Receipt fork => p.2.cumulativeGasUsed)).Pairwise
          (· ≤ ·) ∧
        ∀ p ∈ b.receipts, p.2.cumulativeGasUsed ≤ b.cumulativeGasUsed))
    (fun _ => id) (fun h₁ h₂ x => h₂ (h₁ x)) step h
  exact hR (by simp)

/-! ## The body -/

/-- A step that runs on a block state succeeds on it, and its writes give the block state after. -/
theorem runAsTransaction_eq_ok {block block' : BlockState}
    {step : State.TransactionState → Except State.StateError State.TransactionState}
    (h : runAsTransaction block step = .ok block') :
    ∃ tx, step (.ofBlock block) = .ok tx ∧ block' = tx.incorporateTxIntoBlock.blockState := by
  unfold runAsTransaction at h
  obtain ⟨tx, htx, h⟩ := bind_ok_iff.mp h
  cases h
  exact ⟨tx, mapError_ok_iff.mp htx, rfl⟩

/-- The values of a body that runs, each with the step that gives it. -/
structure ApplyBodyRun (config : ChainConfig) (env : BlockEnvironment fork)
    (block : Block fork Transaction) (start : BlockState) (overrides : BodyOverrides) where
  /-- The block state after the DAO transfer. -/
  transferred : BlockState
  /-- The DAO transfer at the number of the block succeeds from the block state at the start. -/
  transferredOk : daoTransfer config fork block.header.number start = .ok transferred
  /-- The body after the system calls at the start of the block. -/
  started : BodyState
  /-- The system calls at the start succeed from a new body on the state after the transfer. -/
  startedOk :
    -- They are the calls of EIP-4788, from Dencun, and of EIP-2935, from Pectra.
    startSystemCalls env block.header.parentHash (.init transferred) = .ok started
  /-- The output of the transactions. -/
  txs : BodyOutput fork
  /-- The transactions, with the overrides, succeed from the body after the system calls. -/
  txsOk : applyTransactions env started block.transactions overrides = .ok txs
  /-- The body after the withdrawals. -/
  withdrawn : BodyState
  /-- From Shapella, the withdrawals of EIP-4895 succeed from the state after the transactions. -/
  withdrawnOk : ∀ shapella : .shapella ≤ fork, ∃ tx,
    -- Their writes join the body after the transactions, at position `N + 1` for `N` transactions.
    withdrawalState fork txs.body.blockState (block.withdrawals shapella) = .ok tx ∧
    (txs.body.beginBlockAccessIndex
      (UInt32.ofNat (block.transactions.length + 1))).joinCall tx = .ok withdrawn
  /-- Before Shapella, no withdrawal runs, and the body after the transactions moves on. -/
  withdrawnBefore : ¬.shapella ≤ fork →
    -- The body after the withdrawals is that body, at position `N + 1` for `N` transactions.
    withdrawn = txs.body.beginBlockAccessIndex (UInt32.ofNat (block.transactions.length + 1))
  /-- The body after the requests. -/
  requested : BodyState
  /-- The requests of the block, each list with its type byte first. -/
  requests : List ByteArray
  /-- The requests of the block succeed from the body after the withdrawals. -/
  requestedOk :
    -- From Pectra, they are those of EIP-7685, with the deposits from the logs of the transactions.
    --
    -- Before Pectra, the body is kept and there is no request.
    blockRequests config.depositContractAddress env withdrawn txs.logs =
    .ok { body := requested, requestLists := requests }
  /-- The block state after the rewards of the beneficiary and the ommers, paid before Paris. -/
  rewarded : BlockState
  /-- The rewards succeed from the block state after the requests. -/
  rewardedOk : runAsTransaction requested.blockState
    (fun tx => payRewards fork tx block.header.coinbase
    block.header.number (block.ommers.map fun ommer => (ommer.2.coinbase, ommer.2.number))) =
    .ok rewarded
  /-- The hash of the block access list, from Glamsterdam, and none before. -/
  accessListHash : Option Hash32
  /-- The block access list step succeeds from the body after the requests. -/
  accessListHashOk :
    -- From Glamsterdam, the list fits the item limit of the fork, unless the overrides lift it.
    --
    -- Its hash is then the hash that the run holds, and before Glamsterdam there is none.
    accessListHashOf fork requested block.header.gasLimit overrides.enforceItemCap =
      .ok accessListHash

/-- The output of a run: that of its transactions, with the steps after them. -/
abbrev ApplyBodyRun.result {config : ChainConfig} {env : BlockEnvironment fork}
    {block : Block fork Transaction} {start : BlockState} {overrides : BodyOverrides}
    (run : ApplyBodyRun config env block start overrides) : BlockOutput fork :=
  { run.txs with
    -- The body after the requests, with the block state after the rewards.
    body := { run.requested with blockState := run.rewarded }
    requests := run.requests
    accessListHash := run.accessListHash }

/-- A body that runs gives a run whose result is the output it returns. -/
theorem applyBody_steps {config : ChainConfig} {env : BlockEnvironment fork}
    {block : Block fork Transaction} {start : BlockState} {overrides : BodyOverrides}
    {output : BlockOutput fork} (h : applyBody config env block start overrides = .ok output) :
    ∃ run : ApplyBodyRun config env block start overrides, output = run.result := by
  rw [applyBody_unfold] at h
  -- The local definitions of the body unfold, so each step is one bind.
  dsimp only at h
  obtain ⟨transferred, transferredOk, h⟩ := bind_ok_iff.mp h
  obtain ⟨started, startedOk, h⟩ := bind_ok_iff.mp h
  obtain ⟨txs, txsOk, h⟩ := bind_ok_iff.mp h
  -- The withdrawals run from Shapella, and the steps after them are the same in both branches.
  split at h
  · rename_i shapella
    obtain ⟨tx, txOk, h⟩ := bind_ok_iff.mp h
    obtain ⟨withdrawn, joinOk, h⟩ := bind_ok_iff.mp h
    obtain ⟨⟨requested, requests⟩, requestedOk, h⟩ := bind_ok_iff.mp h
    -- The body after the requests and the requests come out of their pair.
    dsimp only at h
    obtain ⟨rewarded, rewardedOk, h⟩ := bind_ok_iff.mp h
    obtain ⟨accessListHash, accessListHashOk, h⟩ := bind_ok_iff.mp h
    -- The output is the result of the run.
    cases h
    exact ⟨⟨transferred, transferredOk, started, mapError_ok_iff.mp startedOk, txs, txsOk,
      withdrawn, fun _ => ⟨tx, mapError_ok_iff.mp txOk, mapError_ok_iff.mp joinOk⟩,
      fun before => absurd shapella before, requested, requests, requestedOk, rewarded, rewardedOk,
      accessListHash, accessListHashOk⟩, rfl⟩
  · rename_i before
    obtain ⟨withdrawn, withdrawnStep, h⟩ := bind_ok_iff.mp h
    -- Before Shapella the body after the transactions is kept.
    cases withdrawnStep
    obtain ⟨⟨requested, requests⟩, requestedOk, h⟩ := bind_ok_iff.mp h
    -- The body after the requests and the requests come out of their pair.
    dsimp only at h
    obtain ⟨rewarded, rewardedOk, h⟩ := bind_ok_iff.mp h
    obtain ⟨accessListHash, accessListHashOk, h⟩ := bind_ok_iff.mp h
    -- The output is the result of the run.
    cases h
    exact ⟨⟨transferred, transferredOk, started, mapError_ok_iff.mp startedOk, txs, txsOk, _,
      fun now => absurd now before, fun _ => rfl, requested, requests, requestedOk, rewarded,
      rewardedOk, accessListHash, accessListHashOk⟩, rfl⟩

/-- Given a run, the body of the block succeeds and returns its result. -/
theorem applyBody_eq_result {config : ChainConfig} {env : BlockEnvironment fork}
    {block : Block fork Transaction} {start : BlockState} {overrides : BodyOverrides}
    (run : ApplyBodyRun config env block start overrides) :
    applyBody config env block start overrides = .ok run.result := by
  rw [applyBody_unfold]
  -- The DAO transfer, the system calls and the transactions give the values of the run.
  simp only [run.transferredOk, run.startedOk, run.txsOk, Except.mapError, bind, Except.bind]
  -- The withdrawals give the body of the run: from Shapella they run, and before it nothing does.
  split
  · rename_i shapella
    obtain ⟨tx, txOk, joinOk⟩ := run.withdrawnOk shapella
    -- The position after the transactions keeps the block state of the body.
    have txOk' : withdrawalState fork (run.txs.body.beginBlockAccessIndex
        (UInt32.ofNat (block.transactions.length + 1))).blockState
          (block.withdrawals shapella) = .ok tx := txOk
    simp only [txOk', joinOk, run.requestedOk, run.rewardedOk, run.accessListHashOk, pure,
      Except.pure]
  · rename_i before
    simp only [pure, Except.pure, ← run.withdrawnBefore before, run.requestedOk, run.rewardedOk,
      run.accessListHashOk]

/-- A body that runs takes each step, in order, and gives the gas counts of its transactions. -/
theorem applyBody_eq_ok {config : ChainConfig} {env : BlockEnvironment fork}
    -- The block, the block state it starts from and the output of its body.
    {block : Block fork Transaction} {start : BlockState} {output : BlockOutput fork}
    -- The body of the block runs from `start` and gives `output`.
    (h : applyBody config env block start = .ok output) :
    -- Some state and body after each step exist.
    ∃ state body txs withdrawn requested,
      -- The DAO transfer runs first.
      daoTransfer config fork block.header.number start = .ok state ∧
      -- Then the system calls that start the block run.
      startSystemCalls env block.header.parentHash (.init state) = .ok body ∧
      -- Then the transactions run.
      applyTransactions env body block.transactions = .ok txs ∧
      -- From Shapella, some state of the withdrawals exists.
      (∀ hShapella : .shapella ≤ fork, ∃ tx,
        -- The withdrawals apply to the block state after the transactions and give that state.
        withdrawalState fork txs.body.blockState (block.withdrawals hShapella) = .ok tx ∧
        -- It joins the body, at the position after the transactions.
        (txs.body.beginBlockAccessIndex
          (UInt32.ofNat (block.transactions.length + 1))).joinCall tx = .ok withdrawn) ∧
      -- Before Shapella the body only moves to the position after the transactions.
      (¬.shapella ≤ fork → withdrawn = txs.body.beginBlockAccessIndex
        (UInt32.ofNat (block.transactions.length + 1))) ∧
      -- The requests then run.
      blockRequests config.depositContractAddress env withdrawn txs.logs =
        .ok { body := requested, requestLists := output.requests } ∧
      -- The rewards run last, and give the block state of the output.
      runAsTransaction requested.blockState (fun tx => payRewards fork tx block.header.coinbase
        block.header.number (block.ommers.map fun ommer => (ommer.2.coinbase, ommer.2.number))) =
        .ok output.block ∧
      -- The builder after the requests is the builder of the output.
      output.body.accessListBuilder = requested.accessListBuilder ∧
      -- It gives the block access list hash of the output.
      accessListHashOf fork requested block.header.gasLimit = .ok output.accessListHash ∧
      -- The gas counts are those of the transactions.
      output.gas = txs.gas ∧
      -- The gas used that the receipts add up is that of the transactions.
      output.cumulativeGasUsed = txs.cumulativeGasUsed := by
  obtain ⟨run, rfl⟩ := applyBody_steps h
  exact ⟨run.transferred, run.started, run.txs, run.withdrawn, run.requested, run.transferredOk,
    run.startedOk, run.txsOk, run.withdrawnOk, run.withdrawnBefore, run.requestedOk,
    run.rewardedOk, rfl, run.accessListHashOk, rfl, rfl⟩

/-- A body that runs with any overrides gives the output of its transactions with a new body state.

The DAO transfer and the system calls run before the transactions. -/
theorem applyBody_toBodyOutput {config : ChainConfig} {env : BlockEnvironment fork}
    {block : Block fork Transaction} {start : BlockState} {overrides : BodyOverrides}
    {output : BlockOutput fork} (h : applyBody config env block start overrides = .ok output) :
    ∃ state body txs, daoTransfer config fork block.header.number start = .ok state ∧
      startSystemCalls env block.header.parentHash (.init state) = .ok body ∧
      applyTransactions env body block.transactions overrides = .ok txs ∧
      output.toBodyOutput = { txs with body := output.body } := by
  obtain ⟨run, rfl⟩ := applyBody_steps h
  exact ⟨run.transferred, run.started, run.txs, run.transferredOk, run.startedOk, run.txsOk, rfl⟩

/-- A body that runs takes the DAO transfer, then the system calls, then its transactions.

Its receipts are those of the run of its transactions. -/
theorem applyBody_receipts {config : ChainConfig} {env : BlockEnvironment fork}
    {block : Block fork Transaction} {start : BlockState} {output : BlockOutput fork}
    (h : applyBody config env block start = .ok output) :
    ∃ state body txs, daoTransfer config fork block.header.number start = .ok state ∧
      startSystemCalls env block.header.parentHash (.init state) = .ok body ∧
      applyTransactions env body block.transactions = .ok txs ∧
      output.receipts = txs.receipts := by
  obtain ⟨run, rfl⟩ := applyBody_steps h
  exact ⟨run.transferred, run.started, run.txs, run.transferredOk, run.startedOk, run.txsOk, rfl⟩

/-- From Glamsterdam, a body gives the hash of the list that its builder built. -/
theorem applyBody_accessListHash {config : ChainConfig} {env : BlockEnvironment fork}
    {block : Block fork Transaction} {start : BlockState} {output : BlockOutput fork}
    (h : applyBody config env block start = .ok output) (hFork : .glamsterdam ≤ fork) :
    ∃ value, output.accessListHash = some value ∧
      BlockAccessList.hash output.body.accessListBuilder.build = .ok value := by
  obtain ⟨run, rfl⟩ := applyBody_steps h
  exact (accessListHashOf_eq_ok run.accessListHashOk hFork).2

/-! ## The transition -/

/-- The body of a block runs on its chain exactly when each of its steps succeeds. -/
theorem runBody_eq_ok {chain : BlockChain} {block : Block fork Transaction}
    -- The result of the body.
    {result : BodyResult fork} :
    -- The body runs to `result` exactly when some recent hashes exist such that the steps pass.
    runBody chain block = .ok result ↔ ∃ hashes,
      -- The recent blocks of the chain give the hashes.
      recentHashes chain.recent = .ok hashes ∧
      -- The body runs on the state of the chain, in the environment those hashes give.
      applyBody chain.config (blockEnvironment chain.config hashes block.header
          none chain.verifiers) block
        ⟨chain.state, ∅, ∅, ∅, ∅⟩ = .ok result.output ∧
      -- The roots come from the output and the state after it.
      outputRoots block.transactions block.withdrawals result.output
        result.output.block.applyChanges = .ok result.roots := by
  constructor
  · intro h
    rw [runBody_unfold] at h
    obtain ⟨hashes, hHashes, h⟩ := bind_ok_iff.mp h
    obtain ⟨output, hOutput, h⟩ := bind_ok_iff.mp h
    obtain ⟨roots, hRoots, h⟩ := bind_ok_iff.mp h
    cases h
    exact ⟨hashes, hHashes, hOutput, hRoots⟩
  · rintro ⟨hashes, hHashes, hOutput, hRoots⟩
    simp only [runBody_unfold, hHashes, hOutput, hRoots, bind, Except.bind, pure, Except.pure]

/-- A body whose output passes the checks of its header has the receipts root of that header. -/
theorem receiptsRoot_of_runBody {chain : BlockChain} {block : Block fork Transaction}
    {result : BodyResult fork} (body : runBody chain block = .ok result)
    (checks : firstFailure (outputChecks block.header result.output result.roots) = .ok ()) :
    receiptsRoot result.output.receipts = .ok block.header.receiptRoot := by
  obtain ⟨_, -, -, roots⟩ := runBody_eq_ok.mp body
  rw [outputRoots_receipts roots, outputChecks_receipts checks]

/-- With no observer, the transition of a block gives a body result exactly when five steps pass. -/
theorem stateTransitionWith_eq_ok {chain : BlockChain} {block : Block fork Transaction}
    -- Whether the seal is checked, and the result of the body.
    {checkSeal : Bool} {verifiers : ProofVerifiers} {result : BodyResult fork} :
    -- The transition gives `result` exactly when the five steps below pass.
    stateTransitionWith .none chain block checkSeal (verifiers := verifiers) = .ok result ↔
      -- The fork is the active fork of the chain at the block.
      chain.config.activeFork block.header.number block.header.timestamp.toNat = some fork ∧
      -- The checks of the block pass.
      checkBlock chain.config checkSeal chain.recent block = .ok () ∧
      -- The body runs to that result, with the root of the whole state, the default.
      runBody { chain with verifiers := verifiers } block = .ok result ∧
      -- The checks of the output against the header pass.
      firstFailure (outputChecks block.header result.output result.roots) = .ok () := by
  rw [stateTransitionWith]
  simp only [liftExcept_except]
  constructor
  · intro h
    split at h
    · rename_i activeOk
      obtain ⟨_, checksOk, h⟩ := bind_ok_iff.mp h
      obtain ⟨body, bodyOk, h⟩ := bind_ok_iff.mp h
      obtain ⟨_, outputChecksOk, h⟩ := bind_ok_iff.mp h
      cases h
      exact ⟨activeOk, checksOk, bodyOk, outputChecksOk⟩
    · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
  · rintro ⟨activeOk, checksOk, bodyOk, outputChecksOk⟩
    -- With no observer, the body runs as on a chain with the supplied verifiers.
    have bodyOk : runBodyWith .none chain block (verifiers := verifiers) = .ok result := bodyOk
    simp only [activeOk, ↓reduceIte, checksOk, bodyOk, outputChecksOk, bind, Except.bind, pure,
      Except.pure]

/-- A block that passes the execution state transition gives its body result and each step's fact.

The facts come in the order that the transition takes the steps. -/
structure StateTransitionRun (chain : BlockChain) (block : Block fork Transaction)
    (checkSeal : Bool) where
  /-- The chain activates the fork of the block at the number and the time of the block. -/
  activeOk : chain.config.activeFork block.header.number block.header.timestamp.toNat = some fork
  /-- The checks of the block, alone and against the recent blocks of the chain, pass. -/
  checksOk : checkBlock chain.config checkSeal chain.recent block = .ok ()
  /-- What the body of the block gives: its output and the roots of the header. -/
  body : BodyResult fork
  /-- The body of the block and the computation of its roots, on the chain, succeed. -/
  bodyOk : runBody chain block = .ok body
  /-- The checks of the header against that output and those roots pass. -/
  outputChecksOk : firstFailure (outputChecks block.header body.output body.roots) = .ok ()

/-- The state after a block that passes the transition: the state that its body gives. -/
abbrev StateTransitionRun.result {chain : BlockChain} {block : Block fork Transaction}
    {checkSeal : Bool} (run : StateTransitionRun chain block checkSeal) : State :=
  run.body.postState

/-- A successful transition of a block gives a run whose result is the state it returns. -/
theorem stateTransition_steps {chain : BlockChain} {block : Block fork Transaction}
    {checkSeal : Bool} {post : State} (h : stateTransition chain block checkSeal = .ok post) :
    ∃ run : StateTransitionRun chain block checkSeal, post = run.result := by
  rw [stateTransition] at h
  obtain ⟨body, hBody, hPost⟩ := map_ok_iff.mp h
  obtain ⟨activeOk, checksOk, bodyOk, outputChecksOk⟩ := stateTransitionWith_eq_ok.mp hBody
  exact ⟨⟨activeOk, checksOk, body, bodyOk, outputChecksOk⟩, hPost.symm⟩

/-- Given a run, the transition of the block succeeds and returns its result. -/
theorem stateTransition_eq_result {chain : BlockChain} {block : Block fork Transaction}
    {checkSeal : Bool} (run : StateTransitionRun chain block checkSeal) :
    stateTransition chain block checkSeal = .ok run.result := by
  -- Each fact of the run passes its step, in order.
  simp only [stateTransition_unfold, run.activeOk, ↓reduceIte, run.checksOk,
    run.bodyOk, run.outputChecksOk, bind, Except.bind, pure, Except.pure]

/-- A block that passes the transition takes each step of it, in order. -/
theorem stateTransition_eq_ok {chain : BlockChain} {block : Block fork Transaction}
    -- Whether the seal is checked, and the state after the block.
    {checkSeal : Bool} {post : State}
    -- The transition of the block gives `post`.
    (h : stateTransition chain block checkSeal = .ok post) :
      -- Its fork is the active fork of its chain.
      chain.config.activeFork block.header.number block.header.timestamp.toNat = some fork ∧
      -- It passes its own checks.
      checkBlock chain.config checkSeal chain.recent block = .ok () ∧
      -- Some recent hashes, output and roots exist.
      ∃ hashes output roots,
        -- The recent hashes give the environment.
        recentHashes chain.recent = .ok hashes ∧
        -- Its body runs in that environment, on the state after its parent.
        applyBody chain.config (blockEnvironment chain.config hashes block.header
            none chain.verifiers) block
          ⟨chain.state, ∅, ∅, ∅, ∅⟩ = .ok output ∧
        -- The roots come from the output and the state after it.
        outputRoots block.transactions block.withdrawals output output.block.applyChanges =
          .ok roots ∧
        -- The roots of the output pass the checks against the header.
        firstFailure (outputChecks block.header output roots) = .ok () ∧
        -- The state after the block is the state that the body gives.
        post = output.block.applyChanges := by
  obtain ⟨run, rfl⟩ := stateTransition_steps h
  obtain ⟨hashes, hHashes, hOutput, hRoots⟩ := runBody_eq_ok.mp run.bodyOk
  exact ⟨run.activeOk, run.checksOk, hashes, run.body.output, run.body.roots,
    hHashes, hOutput, hRoots, run.outputChecksOk, rfl⟩

/-- A block passes the transition when each of its steps succeeds.

Its fork is the active fork of its chain, and it passes its own checks.

Its body runs on its chain, and the roots of the output pass the checks against the header.

The state after the block is the state that the body gives. -/
theorem stateTransition_of_runBody {chain : BlockChain} {block : Block fork Transaction}
    -- Whether the seal is checked, and the result of the body.
    {checkSeal : Bool} {result : BodyResult fork}
    -- The fork is the active fork of the chain at the block.
    (hActive :
      chain.config.activeFork block.header.number block.header.timestamp.toNat = some fork)
    -- The block passes its own checks.
    (hCheck : checkBlock chain.config checkSeal chain.recent block = .ok ())
    -- The body runs on the chain to `result`.
    (hBody : runBody chain block = .ok result)
    -- The roots of the output pass the checks against the header.
    (hChecks : firstFailure (outputChecks block.header result.output result.roots) = .ok ()) :
    -- The transition gives the state after the block that the body gives.
    stateTransition chain block checkSeal = .ok result.postState :=
  stateTransition_eq_result
    { activeOk := hActive, checksOk := hCheck, body := result, bodyOk := hBody,
      outputChecksOk := hChecks }

/-- A block that passes its checks has a header that passes the checks against its parent.

The parent is the last recent block. -/
theorem checkBlock_checkHeaderWithoutSeal {config : ChainConfig} {checkSeal : Bool}
    {recent : List RecentBlock} {block : Block fork Transaction}
    (h : checkBlock config checkSeal recent block = .ok ()) :
    ∃ parent, recent.getLast? = some parent ∧ ∃ hFork : parent.fork ≤ fork,
      checkHeaderWithoutSeal hFork parent.header block.header
        (Fees.BlobBaseFee.chainBlobSchedule config fork block.header.number
          block.header.timestamp.toNat) = .ok () := by
  unfold checkBlock at h
  obtain ⟨_, _, h⟩ := bind_ok_iff.mp h
  obtain ⟨_, _, h⟩ := bind_ok_iff.mp h
  split at h
  · rename_i parent hblockState
    by_cases hF : parent.fork ≤ fork
    · simp only [hF, ↓reduceDIte] at h
      refine ⟨parent, hblockState, hF, ?_⟩
      cases hs : checkSeal
      · simp only [hs, Bool.false_eq_true, ↓reduceIte] at h
        cases hc : checkHeaderWithoutSeal hF parent.header block.header
            (Fees.BlobBaseFee.chainBlobSchedule config fork block.header.number
              block.header.timestamp.toNat) with
        | ok u => rfl
        | error e => simp [hc, bind, Except.bind] at h
      · simp only [hs, ↓reduceIte] at h
        cases hc : validateHeader hF parent.header block.header
            (Fees.BlobBaseFee.chainBlobSchedule config fork block.header.number
              block.header.timestamp.toNat) with
        | ok u => exact checkHeaderWithoutSeal_of_validateHeader hc
        | error e => simp [hc, bind, Except.bind] at h
    · simp [hF, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
  · simp [throw, throwThe, MonadExceptOf.throw] at h

/-- A block that passes its checks has a parent, the last recent block.

The fork of the parent is at most the fork of the block. -/
theorem checkBlock_parent {config : ChainConfig} {checkSeal : Bool} {recent : List RecentBlock}
    {block : Block fork Transaction} (h : checkBlock config checkSeal recent block = .ok ()) :
    ∃ parent, recent.getLast? = some parent ∧ parent.fork ≤ fork :=
  let ⟨parent, hp, hF, _⟩ := checkBlock_checkHeaderWithoutSeal h
  ⟨parent, hp, hF⟩

/-- The chain after a block has the state after it. -/
theorem BlockChain.addBlock_state {chain : BlockChain} {block : Block fork Transaction}
    {post : State} : (chain.addBlock block post).state = post :=
  rfl

/-- The recent blocks after a block are the last 255 of those before it, with the block last. -/
theorem BlockChain.addBlock_recent {chain : BlockChain} {block : Block fork Transaction}
    {post : State} :
    (chain.addBlock block post).recent =
      (chain.recent ++ [(⟨fork, block.header, block.ommers⟩ : RecentBlock)]).drop
        ((chain.recent ++ [(⟨fork, block.header, block.ommers⟩ : RecentBlock)]).length - 255) := by
  simp only [BlockChain.addBlock]

/-- The last recent block of the chain after a block is that block. -/
theorem BlockChain.addBlock_getLast? {chain : BlockChain} {block : Block fork Transaction}
    {post : State} :
    (chain.addBlock block post).recent.getLast? = some ⟨fork, block.header, block.ommers⟩ := by
  simp [BlockChain.addBlock, List.getLast?_drop]
  omega

/-- A block that passes its checks is numbered one above its parent, the last recent block.

Its parent hash is the hash of that parent. -/
theorem checkBlock_link {config : ChainConfig} {checkSeal : Bool} {recent : List RecentBlock}
    {block : Block fork Transaction} (h : checkBlock config checkSeal recent block = .ok ()) :
    ∃ parent, recent.getLast? = some parent ∧
      block.header.number = parent.header.number + 1 ∧
      parent.header.hash = .ok block.header.parentHash := by
  obtain ⟨parent, hlast, hFork, hhead⟩ := checkBlock_checkHeaderWithoutSeal h
  obtain ⟨-, -, -, -, -, -, -, hnumber, -, -, -, hhash⟩ := checkHeaderWithoutSeal_eq_ok_iff.mp hhead
  exact ⟨parent, hlast, hnumber, hhash⟩

/-- A block that passes its transition has a parent, the last recent block of its chain.

The fork of the parent is at most the fork of the block. -/
theorem stateTransition_parent {chain : BlockChain} {block : Block fork Transaction}
    {checkSeal : Bool} {post : State} (h : stateTransition chain block checkSeal = .ok post) :
    ∃ parent, chain.recent.getLast? = some parent ∧ parent.fork ≤ fork :=
  let ⟨run, _⟩ := stateTransition_steps h
  checkBlock_parent run.checksOk

/-- A block that passes the transition is at the active fork of its chain.

Its header commits to the state after it. -/
theorem of_stateTransition {chain : BlockChain} {block : Block fork Transaction}
    {checkSeal : Bool} {post : State} (h : stateTransition chain block checkSeal = .ok post) :
    chain.config.activeFork block.header.number block.header.timestamp.toNat = some fork ∧
      -- The state root of its header is the root of that state.
      stateRoot keccak256 post = .ok block.header.stateRoot := by
  obtain ⟨run, rfl⟩ := stateTransition_steps h
  obtain ⟨_, -, -, hRoots⟩ := runBody_eq_ok.mp run.bodyOk
  refine ⟨run.activeOk, ?_⟩
  rw [← (of_outputChecks run.outputChecksOk).2.1]
  -- The roots that the body gives hold the root of the state after the block.
  exact outputRoots_state hRoots

/-- A header filled from a body passes every check against what that body gave.

The blob gas used must fit 64 bits.

From Shapella the withdrawals root must exist, and from Glamsterdam the access list hash. -/
theorem outputChecks_fillHeader {fork : Fork} {header : Header fork} {output : BlockOutput fork}
    {roots : OutputRoots} (hb : output.gas.blob < 2 ^ 64)
    (hw : .shapella ≤ fork → roots.withdrawalsRoot.isSome)
    (ha : .glamsterdam ≤ fork → output.accessListHash.isSome) :
    firstFailure (outputChecks (fillHeader header output roots) output roots) = .ok () := by
  rw [firstFailure_eq_ok_iff]
  intro c hc
  simp only [outputChecks, fillHeader, List.mem_append, List.mem_cons, List.not_mem_nil,
    or_false] at hc
  rcases hc with ((((hc | hc | hc | hc | hc) | hc) | hc) | hc) | hc <;>
    (try subst hc) <;> (try simp only [decide_true])
  · split at hc
    · next h =>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      subst hc
      obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp (hw h)
      simp [hr]
    · simp at hc
  · split at hc
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      subst hc
      simp [Nat.mod_eq_of_lt hb]
    · simp at hc
  · split at hc
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      subst hc
      simp
    · simp at hc
  · split at hc
    · next h =>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      subst hc
      obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp (ha h)
      simp [hr]
    · simp at hc

/-- The body of a block runs alike before and after its header is filled.

The body reads none of the fields that the fill sets. -/
theorem runBody_fillHeader {fork : Fork} {chain : BlockChain} {transactions : List Transaction}
    {header : Header fork} {output : BlockOutput fork}
    {roots : OutputRoots} {withdrawals : Since .shapella fork (List Withdrawal)} :
    runBody chain ⟨fillHeader header output roots, transactions, [], withdrawals⟩ =
      runBody chain ⟨header, transactions, [], withdrawals⟩ :=
  rfl

/-- From Fusaka, a block that passes its checks has at most `2^23` transactions.

It is the size limit of the RLP of the block in bytes, by [EIP-7934][eip7934].

Each transaction takes a byte.

[eip7934]: https://eips.ethereum.org/EIPS/eip-7934#specification -/
theorem length_transactions_le_of_checkBlock {fork : Fork} {config : ChainConfig}
    {checkSeal : Bool} {recent : List RecentBlock} {block : Block fork Transaction}
    (hFork : .fusaka ≤ fork) (h : checkBlock config checkSeal recent block = .ok ()) :
    block.transactions.length ≤ MAX_RLP_BLOCK_SIZE := by
  unfold checkBlock at h
  obtain ⟨items, hitems, h⟩ := bind_ok_iff.mp h
  obtain ⟨_, hsize, -⟩ := bind_ok_iff.mp h
  rcases (validateBlockSize_eq_ok_iff items).mp hsize with hlt | ⟨bytes, hbytes, hle⟩
  · exact absurd hFork (Nat.not_le_of_lt hlt)
  -- The items of the body are the transactions, one each.
  unfold bodyItems at hitems
  cases hm : block.transactions.mapM bodyItem with
  | error e => simp [hm, Except.mapError, bind, Except.bind] at hitems
  | ok txs =>
    simp [hm, Except.mapError, bind, Except.bind, pure, Except.pure] at hitems
    subst hitems
    have hlen := mapM_ok_length hm
    -- The list of transactions is an item of the block, so it encodes to fewer bytes.
    obtain ⟨-, hmem⟩ := Serialization.Rlp.encode_list_size_gt _ bytes hbytes
    obtain ⟨ex, hex, hlt⟩ := hmem (Serialization.Rlp.Codec.toItem txs) (by simp)
    -- Each transaction takes at least 1 byte of that encoding.
    have hcount := (Serialization.Rlp.encode_list_size_gt _ ex hex).1
    simp only [Serialization.Rlp.Codec.toItem, List.length_map] at hcount
    omega

/-- From Fusaka, a block that passes its checks has fewer than `2^32 - 1` transactions.

The RLP of the block is at most 8 MiB, by [EIP-7934][eip7934], and each transaction takes a byte.

So every position of its body fits 32 bits, that of the last system calls included.

A position of the block access list of [EIP-7928][eip7928] is such a 32-bit number.

[eip7934]: https://eips.ethereum.org/EIPS/eip-7934#specification
[eip7928]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-7928.md#specification -/
theorem length_transactions_lt_of_checkBlock {fork : Fork} {config : ChainConfig}
    {checkSeal : Bool} {recent : List RecentBlock} {block : Block fork Transaction}
    (hFork : .fusaka ≤ fork) (h : checkBlock config checkSeal recent block = .ok ()) :
    block.transactions.length < 2 ^ 32 - 1 := by
  have hle := length_transactions_le_of_checkBlock hFork h
  simp only [MAX_RLP_BLOCK_SIZE, MAX_BLOCK_SIZE, SAFETY_MARGIN] at hle
  omega

/-- From Fusaka, a block that passes its transition has fewer than `2^32 - 1` transactions.

The transition checks the block before its body runs. -/
theorem length_transactions_lt_of_stateTransition {fork : Fork} {chain : BlockChain}
    {block : Block fork Transaction} {checkSeal : Bool} {post : State}
    (hFork : .fusaka ≤ fork) (h : stateTransition chain block checkSeal = .ok post) :
    block.transactions.length < 2 ^ 32 - 1 := by
  obtain ⟨run, -⟩ := stateTransition_steps h
  exact length_transactions_lt_of_checkBlock hFork run.checksOk

end EthLib.Execution.Blocks
