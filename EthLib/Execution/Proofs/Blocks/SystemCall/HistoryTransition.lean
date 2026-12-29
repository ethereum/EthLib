module

public import EthLib.Execution.Proofs.Blocks.SystemCall.BeaconRootsRing
public import EthLib.Execution.Proofs.Blocks.SystemCall.HistoryRing
public import EthLib.Execution.Proofs.Blocks.SystemCall.HistoryWindow

/-!
# Proofs: history reads after the opening calls of an accepted block

The opening calls write a parent beacon root and, from Pectra, a parent execution hash.

Sources are [EIP-4788][beacon], [EIP-2935, Block processing][processing] and its [contract].

[beacon]: https://eips.ethereum.org/EIPS/eip-4788#block-processing
[processing]: https://eips.ethereum.org/EIPS/eip-2935#block-processing
[contract]: https://eips.ethereum.org/EIPS/eip-2935#block-hash-history-contract
-/

@[expose] public section

namespace EthLib.Execution.Blocks

open EthLib.Base
open EthLib.Execution.Evm
open EthLib.Execution.State (BlockState State TransactionState)
open EthLib.Execution.Transactions
open EthLib.Execution.Blocks.SystemContract

variable {fork : Fork} {chain : BlockChain} {block : Block fork Transaction}

variable {env : BlockEnvironment fork} {Inv : (Bytes32 → U256) → Prop}

section
variable {address : Address} {code : ByteArray} {P : Evm fork Nat → Prop}

/-- A system call whose frames meet the condition keeps the code and the storage invariant. -/
private theorem goodAt_other
    -- The system call uses the one-counter meter.
    (counter : fork < .glamsterdam)
    -- The code names no delegate and its hash differs from the empty code hash.
    (hyp : CodeHyp code)
    -- Each frame that meets the condition preserves the invariant.
    (frames : FramesKeepCodeOn address code fork Nat Inv (fun e => ¬Collides code e.output ∧ P e))
    -- The block state, target, input and output.
    {b : BlockState} {target : Address} {data : ByteArray} {out : SystemCallOutput}
    -- The system call returns this output.
    (h : systemCall env b target data = .ok out)
    -- Its frames meet both restrictions.
    (apart : SystemCallApart code env b target data)
    (only : CallAll P env.chainId.toNat (systemMessage env target data) (.ofBlock b)
      (systemSubstate env target) [] ∅)
    -- The account holds the code and meets the invariant.
    (good : GoodAt address code Inv (.ofBlock b)) :
    -- Both facts still hold after the call.
    GoodAt address code Inv out.postState := by
  rw [systemCall_unfold] at h
  dsimp only at h
  split at h
  · exact absurd (by assumption) (Nat.not_le_of_lt counter)
  obtain ⟨call, hcall, h⟩ := bind_ok_iff.mp h
  cases h
  refine (goodAt_processMessageCall_of_all hyp frames (fun _ he => he.1)
    (fun _ ht => (Option.some.inj ht).symm) (by simp [systemMessage]) hcall
    (apart.1 counter).1 ?_ good (by simp [TransactionState.ofBlock])).1
  exact fun first hf e hr => ⟨(apart.1 counter).2 first hf e hr, only first hf e hr⟩

/-- Each transaction keeps the code and the storage invariant, even if it reads the contract. -/
private theorem goodAt_transaction
    -- The block uses the one-counter meter from Dencun until Glamsterdam.
    (active : .dencun ≤ fork) (counter : fork < .glamsterdam)
    -- The code names no delegate and its hash differs from the empty code hash.
    (hyp : CodeHyp code)
    -- Each frame that meets the condition preserves the invariant.
    (frames : FramesKeepCodeOn address code fork Nat Inv (fun e => ¬Collides code e.output ∧ P e))
    -- The block state, inclusion, transaction and output.
    {b : BlockState} {included : Included} {t : Transaction} {out : TransactionOutput}
    -- The transaction gives this output.
    (h : processTransaction env b included t = .ok out)
    -- No authorization or frame produces a code that collides.
    (apart : TransactionApart code env b included t out)
    -- Every frame meets the condition.
    (only : TransactionAll Nat P env b included t out)
    -- The account holds the code and meets the invariant.
    (good : GoodAt address code Inv (.ofBlock b)) :
    -- Both facts still hold after the transaction.
    GoodAt address code Inv out.state := by
  rw [processTransaction_of_lt_glamsterdam counter] at h
  refine goodAt_runTransaction_of_all hyp frames (fun _ he => he.1)
    active h (apart.1 counter).1 ?_ good
  intro _ _ _ _ _ run first hf e hr
  exact ⟨(apart.1 counter).2 run first hf e hr, only run first hf e hr⟩

end

/-- Each storage word equals the value given by the function. -/
private def Matches (read : U256 → U256) (storage : Bytes32 → U256) : Prop :=
  ∀ s, storage (U256.toBeBytes s) = read s

namespace HistoryStorage

/-- The system call reaches no nonstatic history call by the system address. -/
def NoSystemWriteCall (env : BlockEnvironment fork) (b : BlockState) (target : Address)
    (data : ByteArray) : Prop :=
  CallAll NoSystemWrite env.chainId.toNat (systemMessage env target data) (.ofBlock b)
    (systemSubstate env target) [] ∅

/-- Only the opening history call may write history.

Assumed: no other frame calls the contract from the system address, which needs code or a key there.
-/
def NoOtherSystemWrite (chain : BlockChain) (block : Block fork Transaction) : Prop :=
  ∀ hashes, recentHashes chain.recent = .ok hashes →
    let env := blockEnvironment chain.config hashes block.header
    -- Check the beacon and request calls and all transactions, including nested frames.
    BodyChecks chain.config env block (blockStart chain.state) (NoSystemWriteCall env)
      (fun _ _ _ => True) (TransactionAll Nat NoSystemWrite env)

/-- Conditions on each accepted block from Pectra until the meter changes at Glamsterdam. -/
structure HistoryBlock (chain : BlockChain) (fork : Fork) (block : Block fork Transaction) :
    Prop where
  /-- The history call runs. -/
  active : .pectra ≤ fork
  /-- Calls use one gas counter. -/
  counter : fork < .glamsterdam
  /-- NUMBER can push the height. -/
  fits : block.header.number < 2 ^ 256
  /-- Assumed: no frame or authorization outputs other code with the hash of the history code. -/
  apart : BlockApart CODE chain block
  /-- No other call takes the write path. -/
  only : NoOtherSystemWrite chain block

private theorem frames (active : .pectra ≤ fork) :
    FramesKeepCodeOn HISTORY_STORAGE_ADDRESS CODE fork Nat Inv
      (fun e => ¬Collides CODE e.output ∧ NoSystemWrite e) :=
  framesKeepCode_of_noSystemWrite (Nat.le_trans (by decide) active) (fun _ he => he.2)

/-- The word at the parent's slot changes to the parent hash. -/
private def updated (chain : BlockChain) (block : Block fork Transaction) (s : U256) : U256 :=
  if s = slot (block.header.number - 1) then U256.fromBeBytes block.header.parentHash
  else historyWords chain.state s

variable {post : State} {checkSeal : Bool}

/-- The contract holds the specified bytecode under its hash at the start of a block. -/
def Installed (s : State) : Prop :=
  HoldsCode HISTORY_STORAGE_ADDRESS CODE (.ofBlock (blockStart s))

/-- The actual opening calls write the parent hash and preserve every other slot. -/
private theorem goodAt_started
    -- The block meets the fork, word and call restrictions.
    (adm : HistoryBlock chain fork block)
    -- The block has a parent.
    (pos : 1 ≤ block.header.number)
    -- The block starts from the installed code.
    (code : Installed chain.state)
    -- These hashes supply the block environment.
    {hashes : List Hash32} (hh : recentHashes chain.recent = .ok hashes)
    -- The body before the first transaction.
    {body : BodyState}
    -- The two opening calls give this body.
    (started : startSystemCalls (blockEnvironment chain.config hashes block.header)
      block.header.parentHash (.init (blockStart chain.state)) = .ok body) :
    -- The body holds the code and the updated words.
    GoodAt HISTORY_STORAGE_ADDRESS CODE (Matches (updated chain block))
      (.ofBlock body.blockState) := by
  have dencun : .dencun ≤ fork := Nat.le_trans (by decide) adm.active
  have dao : daoTransfer chain.config fork block.header.number (blockStart chain.state) =
      .ok (blockStart chain.state) := daoTransfer_of_paris_le (Nat.le_trans (by decide) dencun)
  obtain ⟨mid, beacon, -, history, -⟩ := startSystemCalls_eq_ok started
  obtain ⟨out, hcall, join⟩ := beacon dencun
  -- The beacon call precedes the history call and preserves all its words.
  have before : GoodAt HISTORY_STORAGE_ADDRESS CODE (Matches (historyWords chain.state))
      (.ofBlock mid.blockState) :=
    goodAt_joinCall (goodAt_other adm.counter codeHyp_CODE (frames adm.active) hcall
      ((adm.apart hashes hh _ dao).1 dencun) ((adm.only hashes hh _ dao).1 dencun)
      ⟨code, fun _ => rfl⟩) join
  have loaded : (TransactionState.ofBlock mid.blockState).getAccountCode
      HISTORY_STORAGE_ADDRESS = .ok CODE := by
    rw [TransactionState.getAccountCode, before.1.1]
    exact before.1.2
  -- Identify the output of the call in the body with the output of the bytecode proof.
  obtain ⟨result, ran, joined⟩ := history adm.active
  obtain ⟨actual, success, -, -, writes⟩ := systemCall_set
    (env := blockEnvironment chain.config hashes block.header)
    (data := ⟨block.header.parentHash.toArray⟩) adm.active loaded pos adm.fits
  obtain rfl : actual = result := Except.ok.inj (success.symm.trans ran)
  refine goodAt_joinCall (Inv := Matches (updated chain block)) ?_ joined
  refine ⟨⟨?_, (writes.2.2.2 _).trans before.1.2⟩, fun s => ?_⟩
  · simp only [TransactionState.getAccount, writes.2.2.1]
    exact before.1.1
  · refine (writes.1 s).trans ?_
    rw [setHash, inputWord_hash, updated, storageOf, before.2 s]
    rfl

/-- The opening and the end of an accepted block have the same updated history. -/
private theorem transition
    -- The block meets the fork, word and call restrictions.
    (adm : HistoryBlock chain fork block)
    -- The contract holds its code before the block.
    (code : Installed chain.state)
    -- The block passes the transition on this chain.
    (tr : stateTransition chain block checkSeal = .ok post) :
    -- The code and updated words persist to the next block.
    (Installed post ∧ ∀ i, historyWords post i = updated chain block i) ∧
    -- The environment uses the recent hashes of this chain.
    ∃ hashes body, recentHashes chain.recent = .ok hashes ∧
      -- The body is the result of the actual opening calls.
      startSystemCalls (blockEnvironment chain.config hashes block.header)
        block.header.parentHash (.init (blockStart chain.state)) = .ok body ∧
      -- It already holds the code and the updated history.
      GoodAt HISTORY_STORAGE_ADDRESS CODE (Matches (updated chain block))
        (.ofBlock body.blockState) ∧
      -- So does the block state before each transaction.
      ∀ before item, FoldVisits
        (fun before (tx, index) => applyTransaction
          (blockEnvironment chain.config hashes block.header) index before tx)
        { body := body, gas := .zero, cumulativeGasUsed := 0, receipts := [], logs := [],
          transactionResults := [] } block.transactions.zipIdx before item →
        GoodAt HISTORY_STORAGE_ADDRESS CODE (Matches (updated chain block))
          (.ofBlock before.body.blockState) := by
  obtain ⟨-, checks, hashes, output, _, hh, hb, -, -, rfl⟩ := stateTransition_eq_ok tr
  obtain ⟨_, -, number, -⟩ := checkBlock_link checks
  obtain ⟨run, rfl⟩ := applyBody_steps hb
  have opening := run.startedOk
  -- From Pectra the DAO transfer is inactive.
  have same : run.transferred = blockStart chain.state := Except.ok.inj
    (run.transferredOk.symm.trans (daoTransfer_of_paris_le (Nat.le_trans (by decide) adm.active)))
  rw [same] at opening
  have good := goodAt_started adm (by omega) code hh opening
  refine ⟨?_, hashes, run.started, hh, opening, good, fun _ _ visits =>
    run.goodAt_before_transaction (adm.apart hashes hh) (adm.only hashes hh)
      (goodAt_transaction (Nat.le_trans (by decide) adm.active) adm.counter codeHyp_CODE
        (frames adm.active)) good visits⟩
  -- Transactions and request calls have no other privileged write.
  exact goodAt_applyChanges (run.goodAt_of_started codeHyp_CODE (adm.apart hashes hh)
    (adm.only hashes hh)
    (fun h call apart only =>
      goodAt_other adm.counter codeHyp_CODE (frames adm.active) call apart only h)
    (goodAt_transaction (Nat.le_trans (by decide) adm.active) adm.counter codeHyp_CODE
      (frames adm.active)) good)

variable {start : BlockChain} {parent : RecentBlock}

/-- A run of accepted blocks preserves the installed code. -/
private theorem installed_of_reaches (run : start.Reaches HistoryBlock chain)
    (code : Installed start.state) : Installed chain.state :=
  run.invariant (P := Installed) (fun adm tr pre => (transition adm pre tr).1.1) code

/-- The account holds the history code and the storage it has after the opening calls. -/
structure SameHistory (body : BodyState) (state : TransactionState) : Prop where
  /-- The account holds the history code. -/
  code : state.getAccountCode HISTORY_STORAGE_ADDRESS = .ok CODE
  /-- Its storage is the storage after the opening calls. -/
  storage : storageOf state HISTORY_STORAGE_ADDRESS =
    storageOf (.ofBlock body.blockState) HISTORY_STORAGE_ADDRESS

/-- Two states that hold the code and match the same words have the same history. -/
private theorem sameHistory_of_matches {read : U256 → U256} {body : BodyState}
    {state : TransactionState}
    (opened : GoodAt HISTORY_STORAGE_ADDRESS CODE (Matches read) (.ofBlock body.blockState))
    (good : GoodAt HISTORY_STORAGE_ADDRESS CODE (Matches read) state) :
    SameHistory body state where
  code := by
    rw [TransactionState.getAccountCode, good.1.1]
    exact good.1.2
  storage := funext fun s => (good.2 s).trans (opened.2 s).symm

/-- The history available after the opening system calls, before the first transaction. -/
structure Opening (start chain : BlockChain) (parent : RecentBlock)
    (block : Block fork Transaction) (hashes : List Hash32) (body : BodyState) : Prop where
  /-- The history contract is active. -/
  active : .pectra ≤ fork
  /-- Calls use one gas counter. -/
  counter : fork < .glamsterdam
  /-- The current block has a parent. -/
  positive : 1 ≤ block.header.number
  /-- The block number fits a word. -/
  fits : block.header.number < 2 ^ 256
  /-- The chain gives BLOCKHASH these hashes. -/
  recent : recentHashes chain.recent = .ok hashes
  /-- BLOCKHASH covers the 256 ancestors, also during the initial fill. -/
  window : Window chain block.header.number
  /-- The opening calls give this body in that same environment. -/
  started : startSystemCalls (blockEnvironment chain.config hashes block.header)
    block.header.parentHash (.init (blockStart chain.state)) = .ok body
  /-- The account holds the history code. -/
  code : (TransactionState.ofBlock body.blockState).getAccountCode HISTORY_STORAGE_ADDRESS =
    .ok CODE
  /-- The block state before each transaction keeps the code and storage of the opening. -/
  transactions : ∀ before item, FoldVisits
    (fun before (tx, index) => applyTransaction
      (blockEnvironment chain.config hashes block.header) index before tx)
    { body := body, gas := .zero, cumulativeGasUsed := 0, receipts := [], logs := [],
      transactionResults := [] } block.transactions.zipIdx before item →
    SameHistory body (.ofBlock before.body.blockState)
  /-- Each written number still in range holds its hash, which BLOCKHASH gives within 256. -/
  written : ∀ q, parent.header.number ≤ q → q < block.header.number →
    block.header.number ≤ q + HISTORY_SERVE_WINDOW → ∃ hash,
      storageOf (.ofBlock body.blockState) HISTORY_STORAGE_ADDRESS (slot q) =
        U256.fromBeBytes hash ∧
      (block.header.number ≤ q + 256 → blockHash hashes block.header.number q =
        U256.fromBeBytes hash) ∧ ParentHashOn HistoryBlock start chain block q hash
  /-- An earlier number in range keeps its initial word. -/
  unwritten : ∀ q, q < parent.header.number → q < block.header.number →
    block.header.number ≤ q + HISTORY_SERVE_WINDOW →
      storageOf (.ofBlock body.blockState) HISTORY_STORAGE_ADDRESS (slot q) =
        historyWords start.state (slot q)
  /-- The slot of the number 8191 below the parent holds the parent hash. -/
  overwritten : HISTORY_SERVE_WINDOW ≤ block.header.number - 1 →
    storageOf (.ofBlock body.blockState) HISTORY_STORAGE_ADDRESS
      (slot (block.header.number - 1 - HISTORY_SERVE_WINDOW)) =
      U256.fromBeBytes block.header.parentHash

/-- The state right after the opening calls has the history of the opening. -/
theorem Opening.sameHistory {hashes : List Hash32} {body : BodyState}
    (opening : Opening start chain parent block hashes body) :
    SameHistory body (.ofBlock body.blockState) :=
  { code := opening.code, storage := rfl }

/-- An accepted block after a run from installed code has its history at the opening. -/
theorem opening_of_reaches
    -- The initial recent blocks are linked and cover the BLOCKHASH window.
    (ok : HistoryOk start)
    -- The first block of the run writes the hash of this parent.
    (first : start.recent.getLast? = some parent)
    -- The contract holds the specified code before the first write.
    (code : Installed start.state)
    -- Each earlier block passed its transition and meets the call restrictions.
    (run : start.Reaches HistoryBlock chain)
    -- The current block meets the same restrictions.
    (adm : HistoryBlock chain fork block)
    -- Its transition succeeds.
    (tr : stateTransition chain block checkSeal = .ok post) :
    -- Some recent hashes and opening body meet every field of the opening.
    ∃ hashes body, Opening start chain parent block hashes body := by
  obtain ⟨-, hashes, body, hh, started, opened, before⟩ :=
    transition adm (installed_of_reaches run code) tr
  obtain ⟨steps, -⟩ := stateTransition_steps tr
  obtain ⟨_, -, number, -⟩ := checkBlock_link steps.checksOk
  let read := storageOf (.ofBlock body.blockState) HISTORY_STORAGE_ADDRESS
  -- Each write follows from the transition at that step of the run.
  have window := fun {q : Nat} (lt : q < block.header.number)
      (within : block.header.number ≤ q + HISTORY_SERVE_WINDOW) =>
    storage_of_reaches (read := read)
      (fun pre allowed h => (transition allowed (installed_of_reaches pre code) h).1.2)
      run ok first tr hh opened.2 lt within
  have ordered := (recent_of_reaches run ok first).1
  refine ⟨hashes, body, adm.active, adm.counter, by omega, adm.fits, hh,
    stateTransition_window ordered tr, started, (sameHistory_of_matches opened opened).code,
    fun _ _ visits => sameHistory_of_matches opened (before _ _ visits),
    fun _ h lt within => (window lt within).1 h, fun _ h lt within => (window lt within).2 h,
    storage_after_eviction (after := read) (before := historyWords chain.state)
      (word := U256.fromBeBytes block.header.parentHash) opened.2⟩

end HistoryStorage

namespace BeaconRoots

open HistoryStorage (blockStart)

variable {post : State} {checkSeal : Bool} {hashes : List Hash32} {body : BodyState}

/-- No reached frame of this system call can write the beacon rings. -/
def NoSystemWriteCall (env : BlockEnvironment fork) (b : BlockState) (target : Address)
    (data : ByteArray) : Prop :=
  CallAll NoSystemWrite env.chainId.toNat (systemMessage env target data) (.ofBlock b)
    (systemSubstate env target) [] ∅

/-- Only the opening beacon call may take the nonstatic system write path, even in nested frames. -/
def NoOtherSystemWrite (chain : BlockChain) (block : Block fork Transaction) : Prop :=
  ∀ hashes, recentHashes chain.recent = .ok hashes →
    let env := blockEnvironment chain.config hashes block.header
    BodyChecks chain.config env block (blockStart chain.state)
      -- Only the request calls have empty input among these calls.
      (fun b target data => data = .empty → NoSystemWriteCall env b target data)
      (NoSystemWriteCall env) (TransactionAll Nat NoSystemWrite env)

/-- The fork range and the two assumptions on the execution of each block. -/
structure BeaconBlock (chain : BlockChain) (fork : Fork) (block : Block fork Transaction) :
    Prop where
  /-- The opening beacon call runs. -/
  active : .dencun ≤ fork
  /-- Each call uses one gas counter. -/
  counter : fork < .glamsterdam
  /-- No frame or authorization produces other code with the hash of the beacon roots code. -/
  apart : BlockApart CODE chain block
  /-- No other frame takes the write path. -/
  only : NoOtherSystemWrite chain block

/-- The account holds the EIP-4788 code under its hash before the first block. -/
def Installed (s : State) : Prop :=
  HoldsCode BEACON_ROOTS_ADDRESS CODE (.ofBlock (blockStart s))

/-- The words of the beacon rings at a block boundary. -/
def beaconWords (s : State) : U256 → U256 :=
  storageOf (.ofBlock (blockStart s)) BEACON_ROOTS_ADDRESS

private theorem frames (active : .dencun ≤ fork) :
    FramesKeepCodeOn BEACON_ROOTS_ADDRESS CODE fork Nat Inv
      (fun e => ¬Collides CODE e.output ∧ NoSystemWrite e) :=
  framesKeepCode_of_noSystemWrite (Nat.le_trans (by decide) active) (fun _ he => he.2)

/-- The beacon call stores the timestamp and the root supplied by the header. -/
private theorem goodAt_beacon
    -- The contract is active and holds its code.
    (active : .dencun ≤ fork) (code : Installed chain.state)
    -- The actual opening call gives this output.
    {out : SystemCallOutput}
    -- Its input is the parent beacon root of the header.
    (call : systemCall (blockEnvironment chain.config hashes block.header) (blockStart chain.state)
      BEACON_ROOTS_ADDRESS ⟨(block.header.parentBeaconBlockRoot active).toArray⟩ = .ok out) :
    -- Only the two slots for the timestamp change.
    GoodAt BEACON_ROOTS_ADDRESS CODE (Matches (setRoot block.header.timestamp
      ⟨(block.header.parentBeaconBlockRoot active).toArray⟩ (beaconWords chain.state)))
      out.postState := by
  have loaded : (TransactionState.ofBlock (blockStart chain.state)).getAccountCode
      BEACON_ROOTS_ADDRESS = .ok CODE := by
    rw [TransactionState.getAccountCode, code.1]
    exact code.2
  obtain ⟨result, ran, -, -, writes⟩ := systemCall_set
    (env := blockEnvironment chain.config hashes block.header)
    (data := ⟨(block.header.parentBeaconBlockRoot active).toArray⟩) active loaded
  obtain rfl : result = out := Except.ok.inj (ran.symm.trans call)
  refine ⟨⟨?_, (writes.2.2.2 _).trans code.2⟩, writes.1⟩
  simp only [TransactionState.getAccount, writes.2.2.1]
  exact code.1

/-- A state from which a direct call reads the given words. -/
structure ReadState (read : U256 → U256) (state : TransactionState) : Prop where
  /-- A call loads the deployed code. -/
  code : state.getAccountCode BEACON_ROOTS_ADDRESS = .ok CODE
  /-- All the storage words agree. -/
  storage : storageOf state BEACON_ROOTS_ADDRESS = read

private theorem readState_of_goodAt {read : U256 → U256} {state : TransactionState}
    (h : GoodAt BEACON_ROOTS_ADDRESS CODE (Matches read) state) : ReadState read state where
  code := by rw [TransactionState.getAccountCode, h.1.1]; exact h.1.2
  storage := funext h.2

/-- The opening calls and the states before transactions all give the same beacon reads. -/
structure BlockReads (chain : BlockChain) (block : Block fork Transaction) (hashes : List Hash32)
    (body : BodyState) (read : U256 → U256) : Prop where
  /-- The contract is active. -/
  active : .dencun ≤ fork
  /-- Direct calls use one gas counter. -/
  counter : fork < .glamsterdam
  /-- The block environment uses the hashes of this chain. -/
  recent : recentHashes chain.recent = .ok hashes
  /-- Both opening calls, when active, have run. -/
  started : startSystemCalls (blockEnvironment chain.config hashes block.header)
    block.header.parentHash (.init (blockStart chain.state)) = .ok body
  /-- The words are available even when there are no transactions. -/
  opened : ReadState read (.ofBlock body.blockState)
  /-- Each transaction starts from a block state with those same words. -/
  transactions : ∀ item ∈ block.transactions.zipIdx, ∃ before, FoldVisits
    (fun before (tx, index) => applyTransaction
      (blockEnvironment chain.config hashes block.header) index before tx)
    { body := body, gas := .zero, cumulativeGasUsed := 0, receipts := [], logs := [],
      transactionResults := [] } block.transactions.zipIdx before item ∧
    ReadState read (.ofBlock before.body.blockState)

/-- The opening write survives to each transaction and to the state after the block. -/
private theorem transition
    -- This block meets the fork and execution restrictions.
    (adm : BeaconBlock chain fork block)
    -- The account holds the code at the start of this block.
    (code : Installed chain.state)
    -- The block passes its transition.
    (tr : stateTransition chain block checkSeal = .ok post) :
    -- The header determines the new contents of both rings.
    let read := setRoot block.header.timestamp
      ⟨(block.header.parentBeaconBlockRoot adm.active).toArray⟩ (beaconWords chain.state)
    -- The next block starts with the code and the new words.
    (Installed post ∧ beaconWords post = read) ∧
    -- The opening and the state before each transaction already have the new words.
    ∃ hashes body, BlockReads chain block hashes body read := by
  obtain ⟨-, -, hashes, _, _, hh, hb, -, -, rfl⟩ := stateTransition_eq_ok tr
  obtain ⟨run, rfl⟩ := applyBody_steps hb
  let env := blockEnvironment chain.config hashes block.header
  let read := setRoot block.header.timestamp
    ⟨(block.header.parentBeaconBlockRoot adm.active).toArray⟩ (beaconWords chain.state)
  let Good := GoodAt BEACON_ROOTS_ADDRESS CODE (Matches read)
  have dao : daoTransfer chain.config fork block.header.number (blockStart chain.state) =
      .ok (blockStart chain.state) := daoTransfer_of_paris_le (Nat.le_trans (by decide) adm.active)
  have started := run.startedOk
  rw [show run.transferred = blockStart chain.state from
    Except.ok.inj (run.transferredOk.symm.trans dao)] at started
  obtain ⟨mid, beacon, early, history, before⟩ := startSystemCalls_eq_ok started
  obtain ⟨out, call, join⟩ := beacon adm.active
  have wrote : Good out.postState := goodAt_beacon (block := block) adm.active code call
  have first := goodAt_joinCall wrote join
  -- From Pectra the history call follows the beacon call.
  have opened : Good (.ofBlock run.started.blockState) := by
    by_cases hp : .pectra ≤ fork
    · obtain ⟨result, ran, joined⟩ := history hp
      exact goodAt_joinCall (goodAt_other adm.counter codeHyp_CODE (frames adm.active) ran
        ((adm.apart hashes hh _ dao).2.1 mid beacon early hp)
        ((adm.only hashes hh _ dao).2.1 mid beacon early hp) first) joined
    · rw [before hp]
      exact first
  -- The body uses one predicate for the beacon call and the request calls.
  --
  -- Supply the result of the write for the former and exclude writes in each request.
  have checks : BodyChecks chain.config env block (blockStart chain.state)
      (fun b target data => ∀ result, systemCall env b target data = .ok result →
        SystemCallApart CODE env b target data → Good (.ofBlock b) → Good result.postState)
      (NoSystemWriteCall env) (TransactionAll Nat NoSystemWrite env) := by
    intro b transfer
    obtain rfl := Except.ok.inj (transfer.symm.trans dao)
    obtain ⟨-, hist, rest⟩ := adm.only hashes hh _ dao
    refine ⟨fun _ result ran _ _ => ?_, hist, fun body start => ⟨(rest body start).1, ?_⟩⟩
    · exact (Except.ok.inj (call.symm.trans ran)) ▸ wrote
    · intro txs withdrawn txRun withdraw skip hp b contract visit result ran apart good
      exact goodAt_other adm.counter codeHyp_CODE (frames adm.active) ran apart
        ((rest body start).2 txs withdrawn txRun withdraw skip hp b contract visit rfl) good
  have kept := goodAt_applyChanges (run.goodAt_of_started codeHyp_CODE (adm.apart hashes hh)
    checks (fun good ran apart h => h _ ran apart good)
    (goodAt_transaction adm.active adm.counter codeHyp_CODE (frames adm.active)) opened)
  refine ⟨⟨kept.1, funext kept.2⟩, hashes, run.started, adm.active, adm.counter, hh, started,
    readState_of_goodAt opened, fun item mem => ?_⟩
  -- A successful transaction fold reaches each indexed transaction.
  have txs := run.txsOk
  rw [applyTransactions_unfold] at txs
  obtain ⟨pre, rest, b, _, split, reached, -⟩ := foldlM_ok_of_mem mem txs
  refine ⟨b, ⟨pre, rest, split, reached⟩, readState_of_goodAt ?_⟩
  exact run.goodAt_before_transaction (adm.apart hashes hh) checks
    (goodAt_transaction adm.active adm.counter codeHyp_CODE (frames adm.active)) opened
    ⟨pre, rest, split, reached⟩

/-! ## The writes on a run of accepted blocks -/

/-- A block with its fork, as in a run of blocks. -/
abbrev Entry := (f : Fork) × Block f Transaction

/-- The timestamp and parent beacon root supplied by a header from Dencun onward. -/
def headerWrite (entry : Entry) : Option (U256 × ByteArray) :=
  if h : .dencun ≤ entry.1 then
    some (entry.2.header.timestamp, ⟨(entry.2.header.parentBeaconBlockRoot h).toArray⟩)
  else none

/-- Each block meets the restrictions on the chain reached by the preceding blocks. -/
def Admissible (start : BlockChain) (blocks : List Entry) : Prop :=
  ∀ {pre rest : List Entry} {f} {b : Block f Transaction} {c},
    blocks = pre ++ ⟨f, b⟩ :: rest → ChainRunTo start pre c → BeaconBlock c f b

/-- A block that passes its transition has a parent and a strictly later timestamp. -/
private theorem later_of_transition (tr : stateTransition chain block checkSeal = .ok post) :
    ∃ parent, chain.recent.getLast? = some parent ∧
      parent.header.timestamp.toNat < block.header.timestamp.toNat := by
  obtain ⟨steps, -⟩ := stateTransition_steps tr
  obtain ⟨parent, last, _, checked⟩ := checkBlock_checkHeaderWithoutSeal steps.checksOk
  obtain ⟨-, -, -, -, -, -, later, -⟩ := checkHeaderWithoutSeal_eq_ok_iff.mp checked
  exact ⟨parent, last, later⟩

/-- The opening after a prefix of accepted blocks, including the current write. -/
structure Opening (start : BlockChain) (prior : List Entry) (chain : BlockChain)
    (block : Block fork Transaction) (hashes : List Hash32) (body : BodyState) : Prop where
  /-- Every header through this opening supplies a root at a positive time. -/
  headers : ∀ b ∈ prior ++ [(⟨fork, block⟩ : Entry)], .dencun ≤ b.1 ∧ b.2.header.timestamp ≠ 0
  /-- All these writes follow the parent of the first block. -/
  later : ∀ parent, start.recent.getLast? = some parent →
    ∀ b ∈ prior ++ [(⟨fork, block⟩ : Entry)],
      parent.header.timestamp.toNat < b.2.header.timestamp.toNat
  /-- The timestamps increase strictly, even across missed slots. -/
  ordered : (prior ++ [(⟨fork, block⟩ : Entry)]).Pairwise
    (fun a b => a.2.header.timestamp.toNat < b.2.header.timestamp.toNat)
  /-- The opening and every transaction see the trace of exactly these headers. -/
  reads : BlockReads chain block hashes body
    (writeTrace (beaconWords start.state)
      ((prior ++ [(⟨fork, block⟩ : Entry)]).filterMap headerWrite))

variable {start : BlockChain} {prior : List Entry}

/-- The writes for the opening come from the accepted prefix and the current header. -/
theorem opening_of_chainRunTo
    -- The beacon roots code is installed before the run.
    (code : Installed start.state)
    -- These blocks pass their transitions in order.
    (run : ChainRunTo start prior chain)
    -- Each meets the fork and execution restrictions where it runs.
    (allowed : Admissible start prior)
    -- The current block meets the same restrictions.
    (adm : BeaconBlock chain fork block)
    -- Its transition succeeds.
    (tr : stateTransition chain block checkSeal = .ok post) :
    -- The opening in the actual block environment has the history of these headers.
    ∃ hashes body, Opening start prior chain block hashes body := by
  induction run with
  | nil =>
    obtain ⟨-, hashes, body, reads⟩ := transition adm code tr
    obtain ⟨p, last, lt⟩ := later_of_transition tr
    have pos : block.header.timestamp ≠ 0 := fun eq => by rw [eq] at lt; exact Nat.not_lt_zero _ lt
    refine ⟨hashes, body, ?_, ?_, by simp, ?_⟩
    · simpa using And.intro adm.active pos
    · intro parent hp
      obtain rfl := Option.some.inj (last.symm.trans hp)
      simpa using lt
    · simpa only [List.nil_append, List.filterMap_cons, headerWrite, adm.active, ↓reduceDIte,
        List.filterMap_nil, writeTrace, List.foldl_cons, List.foldl_nil] using reads
  | @cons c last f b s rest verify accepted tail ih =>
    have first : BeaconBlock c f b := allowed (pre := []) (rest := rest) rfl (.nil _)
    obtain ⟨⟨installed, words⟩, -⟩ := transition first code accepted
    -- The tail runs on the state produced by this same transition.
    have admissible : Admissible (c.addBlock b s) rest := by
      intro pre suffix _ _ _ split preRun
      exact allowed (pre := ⟨f, b⟩ :: pre) (rest := suffix)
        (by rw [split]; rfl) (.cons verify accepted preRun)
    obtain ⟨hashes, body, opened⟩ := ih installed admissible adm tr
    obtain ⟨p, parent, lt⟩ := later_of_transition accepted
    have pos : b.header.timestamp ≠ 0 := fun eq => by rw [eq] at lt; exact Nat.not_lt_zero _ lt
    have later := opened.later _ BlockChain.addBlock_getLast?
    refine ⟨hashes, body, ?_, ?_, List.pairwise_cons.mpr ⟨later, opened.ordered⟩, ?_⟩
    · exact List.forall_mem_cons.mpr ⟨⟨first.active, pos⟩, opened.headers⟩
    · intro prev hp
      obtain rfl := Option.some.inj (parent.symm.trans hp)
      exact List.forall_mem_cons.mpr ⟨lt, fun e he => Nat.lt_trans lt (later e he)⟩
    · have reads := opened.reads
      -- Prepend the first header write to the trace for the tail.
      rw [BlockChain.addBlock_state, words] at reads
      simpa only [List.cons_append, List.filterMap_cons, headerWrite, first.active, ↓reduceDIte,
        writeTrace, List.foldl_cons] using reads

/-! ## Direct reads at the opening and before each transaction -/

/-- A direct query in the block environment with enough gas for both loads. -/
structure DirectRead (env : BlockEnvironment fork) (m : Message fork) : Prop where
  /-- The message uses the environment of the accepted block. -/
  environment : m.blockEnv = env
  /-- A caller other than the system address takes the read path. -/
  caller : m.caller ≠ SYSTEM_ADDRESS
  /-- The message reads the storage of the beacon roots contract. -/
  current : m.currentTarget = BEACON_ROOTS_ADDRESS
  /-- The call goes to the contract. -/
  target : m.target = some BEACON_ROOTS_ADDRESS
  /-- The call loads its code there. -/
  address : m.codeAddress = some BEACON_ROOTS_ADDRESS
  /-- The precompile table does not redirect the call. -/
  precompiles : m.txEnv.precompiles BEACON_ROOTS_ADDRESS = some BEACON_ROOTS_ADDRESS
  /-- The message sends no value. -/
  value : m.value = 0
  /-- The gas covers every read path. -/
  gas : 5100 ≤ m.gas

/-- The error and output of a call with the timestamp as input and no authorizations. -/
abbrev response (state : TransactionState) (m : Message fork) (sub : Substate)
    (paid : Std.ExtTreeSet Address) (t : U256) :=
  (processMessageCall (Meter := Nat) m.blockEnv.chainId.toNat
    { m with calldata := wordBytes t } state sub [] paid).map (fun out => (out.error, out.output))

variable {m : Message fork} {state : TransactionState}
  (opening : Opening start prior chain block hashes body)
  (same : ReadState (writeTrace (beaconWords start.state)
    ((prior ++ [(⟨fork, block⟩ : Entry)]).filterMap headerWrite)) state)
  (call : DirectRead (blockEnvironment chain.config hashes block.header) m)
  (sub : Substate) (paid : Std.ExtTreeSet Address)

include opening same call

/-- A direct query returns the header's root unless a later block wrote the same slots. -/
theorem Opening.response_of_written
    -- The block that supplied the root, and the blocks before and after it.
    {f : Fork} {writer : Block f Transaction} {earlier later : List Entry}
    -- The split includes the current block and no future block.
    (split : prior ++ [(⟨fork, block⟩ : Entry)] = earlier ++ ⟨f, writer⟩ :: later)
    -- The writer has the parent beacon root field.
    (active : .dencun ≤ f) :
    -- A read for the timestamp of this header gives its root or a revert with no output.
    response state m sub paid writer.header.timestamp = .ok
      (if ∀ e ∈ later, timestampSlot e.2.header.timestamp ≠ timestampSlot writer.header.timestamp
       then (none, ⟨(writer.header.parentBeaconBlockRoot active).toArray⟩)
       else (some .revert, .empty)) := by
  have headers := opening.headers
  have ordered := opening.ordered
  rw [split] at headers ordered
  have pos := (headers ⟨f, writer⟩ (by simp)).2
  have after := (List.pairwise_cons.mp (List.pairwise_append.mp ordered).2.1).1
  -- Every later header contributes one write, at a strictly greater timestamp.
  have writes (e : Entry) (he : e ∈ later) :
      ∃ input, headerWrite e = some (e.2.header.timestamp, input) := by
    have active' := (headers e (by simp [he])).1
    simp [headerWrite, active']
  have unique : ∀ event ∈ later.filterMap headerWrite, event.1 ≠ writer.header.timestamp := by
    intro event mem
    obtain ⟨e, he, eq⟩ := List.mem_filterMap.mp mem
    obtain ⟨_, h⟩ := writes e he
    obtain rfl := Option.some.inj (eq.symm.trans h)
    exact fun equal => (Nat.ne_of_gt (after e he)) (congrArg BitVec.toNat equal)
  unfold response
  rw [processMessageCall_query_of_lt_glamsterdam
    (message := { m with calldata := wordBytes writer.header.timestamp }) paid
    (Nat.le_trans (by decide) opening.reads.active) opening.reads.counter call.caller call.current
    call.target call.address call.precompiles same.code call.value
    (by simp [size_wordBytes]) call.gas, same.storage, split, List.filterMap_append]
  have hw : headerWrite ⟨f, writer⟩ =
      some (writer.header.timestamp, ⟨(writer.header.parentBeaconBlockRoot active).toArray⟩) := by
    simp [headerWrite, active]
  simp only [List.filterMap_cons, hw]
  rw [readResult_writeTrace _ _ _ _ _ pos unique]
  -- Test collisions on the accepted headers themselves.
  congr 2
  apply propext
  rw [List.forall_mem_filterMap]
  refine forall_congr' fun e => forall_congr' fun he => ?_
  obtain ⟨_, h⟩ := writes e he
  simp [h]

/-- A write 8191 twelve-second slots later replaces the root and invalidates the old query. -/
theorem Opening.response_of_overwrite
    -- The earlier header is in the accepted prefix.
    {f : Fork} {writer : Block f Transaction} {earlier middle : List Entry}
    -- The blocks in between can have arbitrary timestamps that pass the header checks.
    (split : prior = earlier ++ ⟨f, writer⟩ :: middle)
    -- The current header actually writes at this time, without word wraparound.
    (time : block.header.timestamp.toNat = writer.header.timestamp.toNat + 12 * 8191) :
    -- The earlier timestamp now reverts with empty output.
    response state m sub paid writer.header.timestamp = .ok (some .revert, .empty) ∧
    -- The current timestamp returns the replacement root.
    response state m sub paid block.header.timestamp =
      .ok (none, ⟨(block.header.parentBeaconBlockRoot opening.reads.active).toArray⟩) := by
  have active : .dencun ≤ f := (opening.headers ⟨f, writer⟩ (by simp [split])).1
  have collision : timestampSlot block.header.timestamp =
      timestampSlot writer.header.timestamp := by
    unfold timestampSlot HISTORY_BUFFER_LENGTH
    rw [time, Nat.add_mul_mod_self_right]
  constructor
  · rw [opening.response_of_written same call sub paid
      (earlier := earlier) (later := middle ++ [⟨fork, block⟩]) (writer := writer)
      (by rw [split, List.append_assoc, List.cons_append]) active]
    exact congrArg Except.ok (ite_eq_right fun all =>
      all ⟨fork, block⟩ (by simp) collision)
  · rw [opening.response_of_written same call sub paid
      (earlier := prior) (later := []) (writer := block) rfl opening.reads.active]
    simp

end BeaconRoots

end EthLib.Execution.Blocks
