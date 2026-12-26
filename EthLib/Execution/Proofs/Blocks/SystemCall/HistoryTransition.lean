module

public import EthLib.Execution.Proofs.Blocks.SystemCall.HistoryRing
public import EthLib.Execution.Proofs.Blocks.SystemCall.HistoryWindow

/-!
# Proofs: the parent hash written by an accepted block

The opening call writes one slot, and the rest of the block keeps the resulting storage.

Source: [EIP-2935, Block processing and Block hash history contract][history].

[history]: https://eips.ethereum.org/EIPS/eip-2935#specification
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
def NoSetCall (env : BlockEnvironment fork) (b : BlockState) (target : Address)
    (data : ByteArray) : Prop :=
  CallAll NoSet env.chainId.toNat (systemMessage env target data) (.ofBlock b)
    (systemSubstate env target) [] ∅

/-- Only the opening history call may write history. -/
def NoOtherSet (chain : BlockChain) (block : Block fork Transaction) : Prop :=
  ∀ hashes, recentHashes chain.recent = .ok hashes →
    let env := blockEnvironment chain.config hashes block.header
    -- Check the beacon and request calls and all transactions, including nested frames.
    BodyChecks chain.config env block (initial chain.state) (NoSetCall env)
      (fun _ _ _ => True) (TransactionAll Nat NoSet env)

/-- Conditions on each accepted block from Pectra until the meter changes at Glamsterdam. -/
structure HistoryBlock (chain : BlockChain) (fork : Fork) (block : Block fork Transaction) :
    Prop where
  /-- The history call runs. -/
  active : .pectra ≤ fork
  /-- Calls use one gas counter. -/
  counter : fork < .glamsterdam
  /-- NUMBER can push the height. -/
  fits : block.header.number < 2 ^ 256
  /-- Frames and authorizations produce no other code with the hash of the history code. -/
  apart : BlockApart CODE chain block
  /-- No other call takes the write path. -/
  only : NoOtherSet chain block

private def Safe (e : Evm fork Nat) : Prop :=
  ¬Collides CODE e.output ∧ NoSet e

variable {env : BlockEnvironment fork} {Inv : (Bytes32 → U256) → Prop}

/-- A system call other than the history call keeps the code and the storage invariant. -/
private theorem goodAt_other
    -- The code can use PUSH0 and the meter counts gas in one counter.
    (active : .pectra ≤ fork) (counter : fork < .glamsterdam)
    -- The block state, target, input and output.
    {b : BlockState} {target : Address} {data : ByteArray} {out : SystemCallOutput}
    -- The system call returns this output.
    (h : systemCall env b target data = .ok out)
    -- Its frames meet both restrictions.
    (apart : SystemCallApart CODE env b target data) (only : NoSetCall env b target data)
    -- The account holds the code and meets the invariant.
    (good : GoodAt HISTORY_STORAGE_ADDRESS CODE Inv (.ofBlock b)) :
    -- Both facts still hold after the call.
    GoodAt HISTORY_STORAGE_ADDRESS CODE Inv out.postState := by
  rw [systemCall_unfold] at h
  dsimp only at h
  split at h
  · exact absurd (by assumption) (Nat.not_le_of_lt counter)
  obtain ⟨call, hcall, h⟩ := bind_ok_iff.mp h
  cases h
  have frames : FramesKeepCodeOn HISTORY_STORAGE_ADDRESS CODE fork Nat Inv Safe :=
    framesKeepCode_of_noSet (Nat.le_trans (by decide) active) (fun _ he => he.2)
  refine (goodAt_processMessageCall_of_all codeHyp_CODE frames (fun _ he => he.1)
    (fun _ ht => (Option.some.inj ht).symm) (by simp [systemMessage]) hcall
    (apart.1 counter).1 ?_ good (by simp [TransactionState.ofBlock])).1
  exact fun first hf e hr => ⟨(apart.1 counter).2 first hf e hr, only first hf e hr⟩

/-- Each transaction keeps the code and the storage invariant, even if it reads history. -/
private theorem goodAt_transaction
    -- The block uses the one-counter meter from Pectra until Glamsterdam.
    (active : .pectra ≤ fork) (counter : fork < .glamsterdam)
    -- The block state, inclusion, transaction and output.
    {b : BlockState} {included : Included} {t : Transaction} {out : TransactionOutput}
    -- The transaction gives this output.
    (h : processTransaction env b included t = .ok out)
    -- No authorization or frame produces a code that collides.
    (apart : TransactionApart CODE env b included t out)
    -- No frame takes the write path.
    (only : TransactionAll Nat NoSet env b included t out)
    -- The account holds the code and meets the invariant.
    (good : GoodAt HISTORY_STORAGE_ADDRESS CODE Inv (.ofBlock b)) :
    -- Both facts still hold after the transaction.
    GoodAt HISTORY_STORAGE_ADDRESS CODE Inv out.state := by
  rw [processTransaction_of_lt_glamsterdam counter] at h
  have frames : FramesKeepCodeOn HISTORY_STORAGE_ADDRESS CODE fork Nat Inv Safe :=
    framesKeepCode_of_noSet (Nat.le_trans (by decide) active) (fun _ he => he.2)
  refine goodAt_runTransaction_of_all codeHyp_CODE frames (fun _ he => he.1)
    (Nat.le_trans (by decide) active) h (apart.1 counter).1 ?_ good
  intro _ _ _ _ _ run first hf e hr
  exact ⟨(apart.1 counter).2 run first hf e hr, only run first hf e hr⟩

/-- Each storage word equals the value given by the function. -/
private def Matches (read : U256 → U256) (storage : Bytes32 → U256) : Prop :=
  ∀ s, storage (U256.toBeBytes s) = read s

/-- The word at the parent's slot changes to the parent hash. -/
private def updated (chain : BlockChain) (block : Block fork Transaction) (s : U256) : U256 :=
  if s = slot (block.header.number - 1) then U256.fromBeBytes block.header.parentHash
  else words chain.state s

variable {post : State} {checkSeal : Bool}

/-- The contract holds the specified bytecode under its hash at the start of a block. -/
def Installed (s : State) : Prop :=
  HoldsCode HISTORY_STORAGE_ADDRESS CODE (.ofBlock (initial s))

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
      block.header.parentHash (.init (initial chain.state)) = .ok body) :
    -- The body holds the code and the updated words.
    GoodAt HISTORY_STORAGE_ADDRESS CODE (Matches (updated chain block))
      (.ofBlock body.blockState) := by
  have dencun : .dencun ≤ fork := Nat.le_trans (by decide) adm.active
  have dao : daoTransfer chain.config fork block.header.number (initial chain.state) =
      .ok (initial chain.state) := by
    have late : ¬fork < .paris := Nat.not_lt.mpr (Nat.le_trans (by decide) dencun)
    simp [daoTransfer, late, pure, Except.pure]
  obtain ⟨mid, beacon, -, history, -⟩ := startSystemCalls_eq_ok started
  obtain ⟨out, hcall, join⟩ := beacon dencun
  -- The beacon call precedes the history call and preserves all its words.
  have before : GoodAt HISTORY_STORAGE_ADDRESS CODE (Matches (words chain.state))
      (.ofBlock mid.blockState) :=
    goodAt_joinCall (goodAt_other adm.active adm.counter hcall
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
    (Installed post ∧ ∀ i, words post i = updated chain block i) ∧
    -- The environment uses the recent hashes of this chain.
    ∃ hashes body, recentHashes chain.recent = .ok hashes ∧
      -- The body is the result of the actual opening calls.
      startSystemCalls (blockEnvironment chain.config hashes block.header)
        block.header.parentHash (.init (initial chain.state)) = .ok body ∧
      -- It already holds the code and the updated history.
      GoodAt HISTORY_STORAGE_ADDRESS CODE (Matches (updated chain block))
        (.ofBlock body.blockState) := by
  obtain ⟨-, checks, hashes, output, _, hh, hb, -, -, rfl⟩ := stateTransition_eq_ok tr
  obtain ⟨_, -, number, -⟩ := checkBlock_link checks
  obtain ⟨run, rfl⟩ := applyBody_steps hb
  have opening := run.startedOk
  -- From Pectra the DAO transfer is inactive.
  have same : run.transferred = initial chain.state := by
    have dao := run.transferredOk
    have late : ¬fork < .paris := Nat.not_lt.mpr (Nat.le_trans (by decide) adm.active)
    simp only [daoTransfer, late, false_and, ↓reduceIte] at dao
    exact (Except.ok.inj dao).symm
  rw [same] at opening
  have good := goodAt_started adm (by omega) code hh opening
  refine ⟨?_, hashes, run.started, hh, opening, good⟩
  -- Transactions and request calls have no other privileged write.
  exact goodAt_applyChanges (run.goodAt_of_started codeHyp_CODE (adm.apart hashes hh)
    (adm.only hashes hh)
    (fun h call apart only => goodAt_other adm.active adm.counter call apart only h)
    (goodAt_transaction adm.active adm.counter) good)

variable {start : BlockChain} {parent : RecentBlock}

/-- A run of accepted blocks preserves the installed code. -/
private theorem installed_of_reaches (run : start.Reaches HistoryBlock chain)
    (code : Installed start.state) : Installed chain.state :=
  run.invariant (P := Installed) (fun adm tr pre => (transition adm pre tr).1.1) code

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
  /-- BLOCKHASH still covers 256 ancestors during the initial fill. -/
  window : Window chain block.header.number
  /-- The opening calls give this body in that same environment. -/
  started : startSystemCalls (blockEnvironment chain.config hashes block.header)
    block.header.parentHash (.init (initial chain.state)) = .ok body
  /-- The account holds the history code. -/
  code : (TransactionState.ofBlock body.blockState).getAccountCode HISTORY_STORAGE_ADDRESS =
    .ok CODE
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
        words start.state (slot q)
  /-- The slot 8191 below the new parent now holds the new parent hash. -/
  overwritten : HISTORY_SERVE_WINDOW ≤ block.header.number - 1 →
    storageOf (.ofBlock body.blockState) HISTORY_STORAGE_ADDRESS
      (slot (block.header.number - 1 - HISTORY_SERVE_WINDOW)) =
      U256.fromBeBytes block.header.parentHash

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
    -- The actual hashes and body give both windows, including the initial fill.
    ∃ hashes body, Opening start chain parent block hashes body := by
  obtain ⟨-, hashes, body, hh, started, held, write⟩ :=
    transition adm (installed_of_reaches run code) tr
  obtain ⟨steps, -⟩ := stateTransition_steps tr
  obtain ⟨_, -, number, -⟩ := checkBlock_link steps.checksOk
  let read := storageOf (.ofBlock body.blockState) HISTORY_STORAGE_ADDRESS
  -- Each write follows from the transition at that step of the run.
  have window := fun {q : Nat} (lt : q < block.header.number)
      (within : block.header.number ≤ q + HISTORY_SERVE_WINDOW) =>
    storage_of_reaches (read := read)
      (fun pre allowed h => (transition allowed (installed_of_reaches pre code) h).1.2)
      run ok first tr hh write lt within
  have ordered := (recent_of_reaches run ok first).1
  refine ⟨hashes, body, adm.active, adm.counter, by omega, adm.fits, hh,
    stateTransition_window ordered tr, started, ?_,
    fun _ h lt within => (window lt within).1 h, fun _ h lt within => (window lt within).2 h,
    storage_after_eviction (after := read) (before := words chain.state)
      (word := U256.fromBeBytes block.header.parentHash) write⟩
  rw [TransactionState.getAccountCode, held.1]
  exact held.2

end EthLib.Execution.Blocks.HistoryStorage
