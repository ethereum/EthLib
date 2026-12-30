module

public import EthLib.Execution.Proofs.Blocks.SystemCall.HistoryRing
public import EthLib.Execution.Proofs.Blocks.SystemCall.HistoryWindow

/-!
# Proofs: the parent hash written by an accepted block

The opening call writes one slot, and the rest of the block keeps the resulting storage.

Source: [EIP-2935, Block processing][processing] and [Block hash history contract][contract].

[processing]: https://eips.ethereum.org/EIPS/eip-2935#block-processing
[contract]: https://eips.ethereum.org/EIPS/eip-2935#block-hash-history-contract
-/

@[expose] public section

namespace EthLib.Execution.Blocks.HistoryStorage

open EthLib.Base
open EthLib.Execution.Evm
open EthLib.Execution.State (BlockState State TransactionState)
open EthLib.Execution.Transactions
open EthLib.Execution.Blocks.SystemContract

variable {fork : Fork} {chain : BlockChain} {block : Block fork Transaction}

/-- The system call reaches no nonstatic history call by the system address. -/
def NoSystemWriteCall (env : BlockEnvironment fork) (b : BlockState) (target : Address)
    (data : ByteArray) : Prop :=
  SystemCallAll (fun _ => NoSystemWrite) env b target data

/-- Only the opening history call may write history.

Assumed: no other frame calls the contract from the system address, which needs code or a key there.
-/
def NoOtherSystemWrite (chain : BlockChain) (block : Block fork Transaction) : Prop :=
  ∀ hashes, recentHashes chain.recent = .ok hashes →
    let env := blockEnvironment chain.config hashes block.header
    -- Check the beacon and request calls and all transactions, including nested frames.
    BodyChecks chain.config env block (blockStart chain.state) (NoSystemWriteCall env)
      (fun _ _ _ => True) (TransactionAllAtFork (fun _ => NoSystemWrite) env)

/-- Conditions on each accepted block from Pectra through Glamsterdam. -/
structure HistoryBlock (chain : BlockChain) (fork : Fork) (block : Block fork Transaction) :
    Prop where
  /-- The history call runs. -/
  active : .pectra ≤ fork
  /-- The last fork covered is Glamsterdam. -/
  supported : fork ≤ .glamsterdam
  /-- NUMBER can push the height. -/
  fits : block.header.number < 2 ^ 256
  /-- Assumed: no frame or authorization outputs other code with the hash of the history code. -/
  apart : BlockApart CODE chain block
  /-- No other call takes the write path. -/
  only : NoOtherSystemWrite chain block

private def Safe {Meter : Type} (e : Evm fork Meter) : Prop :=
  ¬Collides CODE e.output ∧ NoSystemWrite e

variable {env : BlockEnvironment fork} {Inv : (Bytes32 → U256) → Prop}

/-- From Pectra, frames that store no colliding code and skip the write path keep the invariant. -/
private theorem frames (active : .pectra ≤ fork)
    {Meter : Type} [GasMeter Meter] [LawfulGasMeter Meter] :
    FramesKeepCodeOn HISTORY_STORAGE_ADDRESS CODE fork Meter Inv Safe :=
  framesKeepCode_of_noSystemWrite (Nat.le_trans (by decide) active) (fun _ he => he.2)

/-- A system call other than the history call keeps the code and the storage invariant. -/
private theorem goodAt_other
    -- The history contract is active.
    (active : .pectra ≤ fork)
    -- The block state, target, input and output.
    {b : BlockState} {target : Address} {data : ByteArray} {out : SystemCallOutput}
    -- The system call returns this output.
    (h : systemCall env b target data = .ok out)
    -- Its frames meet both restrictions.
    (apart : SystemCallApart CODE env b target data) (only : NoSystemWriteCall env b target data)
    -- The account holds the code and meets the invariant.
    (good : GoodAt HISTORY_STORAGE_ADDRESS CODE Inv (.ofBlock b)) :
    -- Both facts still hold after the call.
    GoodAt HISTORY_STORAGE_ADDRESS CODE Inv out.postState :=
  goodAt_systemCall_of_all_at_fork codeHyp_CODE (frames active) h apart only good

/-- Each transaction keeps the code and the storage invariant, even if it reads history. -/
private theorem goodAt_transaction
    -- The history contract is active.
    (active : .pectra ≤ fork)
    -- The block state, inclusion, transaction and output.
    {b : BlockState} {included : Included} {t : Transaction} {out : TransactionOutput}
    -- The transaction gives this output.
    (h : processTransaction env b included t = .ok out)
    -- No authorization or frame produces a code that collides.
    (apart : TransactionApart CODE env b included t out)
    -- No frame takes the write path.
    (only : TransactionAllAtFork (fun _ => NoSystemWrite) env b included t out)
    -- The account holds the code and meets the invariant.
    (good : GoodAt HISTORY_STORAGE_ADDRESS CODE Inv (.ofBlock b)) :
    -- Both facts still hold after the transaction.
    GoodAt HISTORY_STORAGE_ADDRESS CODE Inv out.state :=
  goodAt_processTransaction_of_all_at_fork codeHyp_CODE (frames active)
    (Nat.le_trans (by decide) active) h apart only good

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
    GoodAt HISTORY_STORAGE_ADDRESS CODE (StorageMatches (updated chain block))
      (.ofBlock body.blockState) := by
  have dencun : .dencun ≤ fork := Nat.le_trans (by decide) adm.active
  have dao : daoTransfer chain.config fork block.header.number (blockStart chain.state) =
      .ok (blockStart chain.state) := daoTransfer_of_paris_le (Nat.le_trans (by decide) dencun)
  obtain ⟨mid, beacon, -, history, -⟩ := startSystemCalls_eq_ok started
  obtain ⟨out, hcall, join⟩ := beacon dencun
  -- The beacon call precedes the history call and preserves all its words.
  have before : GoodAt HISTORY_STORAGE_ADDRESS CODE (StorageMatches (historyWords chain.state))
      (.ofBlock mid.blockState) :=
    goodAt_joinCall (goodAt_other adm.active hcall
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
  refine goodAt_joinCall (Inv := StorageMatches (updated chain block)) ?_ joined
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
      GoodAt HISTORY_STORAGE_ADDRESS CODE (StorageMatches (updated chain block))
        (.ofBlock body.blockState) ∧
      -- The fold runs from this same opening.
      (∃ out, applyTransactions (blockEnvironment chain.config hashes block.header)
        body block.transactions = .ok out) ∧
      -- Each transaction starts with the updated history.
      ∀ before item, FoldVisits
        (fun before (tx, index) => applyTransaction
          (blockEnvironment chain.config hashes block.header) index before tx)
        { body := body, gas := .zero, cumulativeGasUsed := 0, receipts := [], logs := [],
          transactionResults := [] } block.transactions.zipIdx before item →
        GoodAt HISTORY_STORAGE_ADDRESS CODE (StorageMatches (updated chain block))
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
  refine ⟨?_, hashes, run.started, hh, opening, good, ⟨_, run.txsOk⟩, fun _ _ visits =>
    run.goodAt_before_transaction (adm.apart hashes hh) (adm.only hashes hh)
      (goodAt_transaction adm.active) good visits⟩
  -- Transactions and request calls have no other privileged write.
  exact goodAt_applyChanges (run.goodAt_of_started codeHyp_CODE (adm.apart hashes hh)
    (adm.only hashes hh)
    (fun h call apart only => goodAt_other adm.active call apart only h)
    (goodAt_transaction adm.active) good)

variable {start : BlockChain} {parent : RecentBlock}

/-- A run of accepted blocks preserves the installed code. -/
private theorem installed_of_reaches {P : BlockChain → (f : Fork) → Block f Transaction → Prop}
    (run : start.Reaches P chain) (code : Installed start.state)
    (allowed : ∀ {c f b}, P c f b → HistoryBlock c f b) : Installed chain.state :=
  run.invariant (P := Installed) (fun h tr pre => (transition (allowed h) pre tr).1.1) code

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
    (opened : GoodAt HISTORY_STORAGE_ADDRESS CODE (StorageMatches read) (.ofBlock body.blockState))
    (good : GoodAt HISTORY_STORAGE_ADDRESS CODE (StorageMatches read) state) :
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
  /-- The last fork covered is Glamsterdam. -/
  supported : fork ≤ .glamsterdam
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
  /-- The transactions run from that same opening. -/
  executed : ∃ out, applyTransactions (blockEnvironment chain.config hashes block.header)
    body block.transactions = .ok out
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

/-- Each indexed transaction has a starting state with the history of the opening. -/
theorem Opening.before_transaction
    -- The accepted block has this opening.
    {hashes : List Hash32} {body : BodyState}
    (opening : Opening start chain parent block hashes body)
    -- Select a transaction by value and position.
    {item : Transaction × Nat} (mem : item ∈ block.transactions.zipIdx) :
    -- The fold reaches the state before this occurrence.
    ∃ before, FoldVisits
      (fun before (tx, index) => applyTransaction
        (blockEnvironment chain.config hashes block.header) index before tx)
      { body := body, gas := .zero, cumulativeGasUsed := 0, receipts := [], logs := [],
        transactionResults := [] } block.transactions.zipIdx before item ∧
      -- A direct call there sees the same code and storage.
      SameHistory body (.ofBlock before.body.blockState) := by
  obtain ⟨_, ran⟩ := opening.executed
  rw [applyTransactions_unfold] at ran
  obtain ⟨pre, rest, before, _, split, reached, -⟩ := foldlM_ok_of_mem mem ran
  exact ⟨before, ⟨pre, rest, split, reached⟩, opening.transactions _ _ ⟨pre, rest, split, reached⟩⟩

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
  obtain ⟨-, hashes, body, hh, started, opened, executed, before⟩ :=
    transition adm (installed_of_reaches run code (fun h => h)) tr
  obtain ⟨steps, -⟩ := stateTransition_steps tr
  obtain ⟨_, -, number, -⟩ := checkBlock_link steps.checksOk
  let read := storageOf (.ofBlock body.blockState) HISTORY_STORAGE_ADDRESS
  -- Each write follows from the transition at that step of the run.
  have window := fun {q : Nat} (lt : q < block.header.number)
      (within : block.header.number ≤ q + HISTORY_SERVE_WINDOW) =>
    storage_of_reaches (read := read)
      (fun pre allowed h => (transition allowed (installed_of_reaches pre code (fun a => a)) h).1.2)
      run ok first tr hh opened.2 lt within
  have ordered := (recent_of_reaches run ok first).1
  refine ⟨hashes, body, adm.active, adm.supported, by omega, adm.fits, hh,
    stateTransition_window ordered tr, started, (sameHistory_of_matches opened opened).code,
    executed, fun _ _ visits => sameHistory_of_matches opened (before _ _ visits),
    fun _ h lt within => (window lt within).1 h, fun _ h lt within => (window lt within).2 h,
    storage_after_eviction (after := read) (before := historyWords chain.state)
      (word := U256.fromBeBytes block.header.parentHash) opened.2⟩

/-! ## The header that supplied a stored hash -/

/-- An execution block with its fork, as supplied to a chain run. -/
abbrev ForkBlock := (f : Fork) × Block f Transaction

/-- Each block meets the restrictions on the chain reached by the preceding blocks. -/
def Admissible (start : BlockChain) (blocks : List ForkBlock) : Prop :=
  ∀ {pre rest : List ForkBlock} {f} {b : Block f Transaction} {c},
    blocks = pre ++ ⟨f, b⟩ :: rest → ChainRunTo start pre c → HistoryBlock c f b

/-- Retain the conditions at the actual prefix of each accepted block. -/
private theorem reaches_of_chainRunTo
    {P : BlockChain → (f : Fork) → Block f Transaction → Prop}
    {prior : List ForkBlock} (run : ChainRunTo start prior chain)
    (allowed : ∀ {pre rest : List ForkBlock} {f} {b : Block f Transaction} {c},
      prior = pre ++ ⟨f, b⟩ :: rest → ChainRunTo start pre c → P c f b) :
    start.Reaches P chain := by
  induction run with
  | nil => exact .refl _
  | @cons c last f b s rest verify accepted tail ih =>
    refine .step (allowed (pre := []) (rest := rest) rfl (.nil _)) verify accepted (ih ?_)
    intro pre later _ _ _ split preRun
    exact allowed (pre := ⟨f, b⟩ :: pre) (rest := later)
      (by rw [split]; rfl) (.cons verify accepted preRun)

/-- Each written hash still in range comes from the block at height q + 1 in this run. -/
theorem opening_of_chainRunTo
    -- The starting history is linked and ends at the first parent.
    (ok : HistoryOk start) (first : start.recent.getLast? = some parent)
    -- The history code is installed before the run.
    (code : Installed start.state)
    -- Each block in the prefix passes its transition and meets the call restrictions.
    {prior : List ForkBlock} (run : ChainRunTo start prior chain) (allowed : Admissible start prior)
    -- The current block meets the same restrictions.
    (adm : HistoryBlock chain fork block)
    -- Its transition succeeds.
    (tr : stateTransition chain block checkSeal = .ok post) :
    -- The opening and the states before transactions share the history of this run.
    ∃ hashes body, Opening start chain parent block hashes body ∧
      -- For every written number still in range, identify the writer in the supplied list.
      ∀ q, parent.header.number ≤ q → q < block.header.number →
        block.header.number ≤ q + HISTORY_SERVE_WINDOW →
        ∃ writer ∈ prior ++ [(⟨fork, block⟩ : ForkBlock)], writer.2.header.number = q + 1 ∧
          -- The slot holds that header's parent hash.
          storageOf (.ofBlock body.blockState) HISTORY_STORAGE_ADDRESS (slot q) =
            U256.fromBeBytes writer.2.header.parentHash ∧
          -- BLOCKHASH gives the same hash for 256 blocks and zero beyond them.
          blockHash hashes block.header.number q =
            if block.header.number ≤ q + 256 then U256.fromBeBytes writer.2.header.parentHash
            else 0 := by
  have reached := reaches_of_chainRunTo (P := HistoryBlock) run allowed
  obtain ⟨hashes, body, opened⟩ := opening_of_reaches ok first code reached adm tr
  refine ⟨hashes, body, opened, fun q written lt within => ?_⟩
  -- Retain membership so the source of the hash must belong to this particular list.
  let listed := fun c f b => HistoryBlock c f b ∧ (⟨f, b⟩ : ForkBlock) ∈ prior
  have named : start.Reaches listed chain := by
    apply reaches_of_chainRunTo run
    intro pre rest f b c split preRun
    exact ⟨allowed split preRun, by simp [split]⟩
  have installed {c} (pre : start.Reaches listed c) : Installed c.state :=
    installed_of_reaches pre code (fun h => h.1)
  have update := goodAt_started adm opened.positive (installed named) opened.recent opened.started
  obtain ⟨hash, stored, recent, source⟩ := (storage_of_reaches
    (read := storageOf (.ofBlock body.blockState) HISTORY_STORAGE_ADDRESS)
    (fun pre h step => (transition h.1 (installed pre) step).1.2)
    named ok first tr opened.recent update.2 lt within).1 written
  have answer : blockHash hashes block.header.number q =
      if block.header.number ≤ q + 256 then U256.fromBeBytes hash else 0 := by
    split
    · exact recent ‹_›
    · exact blockHash_of_not_mem (by omega)
  rcases source with ⟨height, rfl⟩ | ⟨_, f, b, _, _, _, h, _, _, height, rfl⟩
  · exact ⟨⟨fork, block⟩, by simp, height, stored, answer⟩
  · exact ⟨⟨f, b⟩, List.mem_append_left _ h.2, height, stored, answer⟩

end EthLib.Execution.Blocks.HistoryStorage
