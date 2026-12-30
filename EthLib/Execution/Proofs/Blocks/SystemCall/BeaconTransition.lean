module

public import EthLib.Execution.Proofs.Blocks.SystemCall.BeaconRootsRing
public import EthLib.Execution.Proofs.Blocks.SystemCall.HistoryWindow

/-!
# Proofs: beacon root reads after the opening calls of accepted blocks

Each accepted block from Dencun writes its timestamp and parent beacon root at its opening call.

Unless another frame takes the write path, the rest of the block keeps both words.

So a direct query reads the writes of the accepted headers.

Source: [EIP-4788, Block processing][processing] and [Beacon roots contract][contract].

[processing]: https://eips.ethereum.org/EIPS/eip-4788#block-processing
[contract]: https://eips.ethereum.org/EIPS/eip-4788#beacon-roots-contract
-/

@[expose] public section

namespace EthLib.Execution.Blocks.BeaconRoots

open EthLib.Base
open EthLib.Execution.Evm
open EthLib.Execution.State (BlockState State TransactionState)
open EthLib.Execution.Transactions
open EthLib.Execution.Blocks.SystemContract

variable {fork : Fork} {chain : BlockChain} {block : Block fork Transaction}
variable {Inv : (Bytes32 → U256) → Prop}

open HistoryStorage (blockStart)

variable {post : State} {checkSeal : Bool} {hashes : List Hash32} {body : BodyState}

/-- No reached frame of this system call can write the beacon rings. -/
def NoSystemWriteCall (env : BlockEnvironment fork) (b : BlockState) (target : Address)
    (data : ByteArray) : Prop :=
  SystemCallAll (fun _ => NoSystemWrite) env b target data

/-- Only the opening beacon call may take the nonstatic system write path, even in nested frames.

Assumed: no other frame calls the contract from the system address, which needs code or a key there.
-/
def NoOtherSystemWrite (chain : BlockChain) (block : Block fork Transaction) : Prop :=
  ∀ hashes, recentHashes chain.recent = .ok hashes →
    let env := blockEnvironment chain.config hashes block.header
    BodyChecks chain.config env block (blockStart chain.state)
      -- Only the request calls have empty input among these calls.
      (fun b target data => data = .empty → NoSystemWriteCall env b target data)
      (NoSystemWriteCall env) (TransactionAllAtFork (fun _ => NoSystemWrite) env)

/-- The fork range and the two assumptions on the execution of each block. -/
structure BeaconBlock (chain : BlockChain) (fork : Fork) (block : Block fork Transaction) :
    Prop where
  /-- The opening beacon call runs. -/
  active : .dencun ≤ fork
  /-- The last fork covered is Glamsterdam. -/
  supported : fork ≤ .glamsterdam
  /-- Assumed: no frame or authorization outputs other code with the hash of the contract code. -/
  apart : BlockApart CODE chain block
  /-- Assumed: no other frame takes the write path. -/
  only : NoOtherSystemWrite chain block

/-- The account holds the EIP-4788 code under its hash at the start of a block. -/
def Installed (s : State) : Prop :=
  HoldsCode BEACON_ROOTS_ADDRESS CODE (.ofBlock (blockStart s))

/-- The words of the beacon rings at a block boundary. -/
def beaconWords (s : State) : U256 → U256 :=
  storageOf (.ofBlock (blockStart s)) BEACON_ROOTS_ADDRESS

/-- From Dencun, frames that store no colliding code and skip the write path keep the invariant. -/
private theorem frames (active : .dencun ≤ fork)
    {Meter : Type} [GasMeter Meter] [LawfulGasMeter Meter] :
    FramesKeepCodeOn BEACON_ROOTS_ADDRESS CODE fork Meter Inv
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
    GoodAt BEACON_ROOTS_ADDRESS CODE (StorageMatches (setRoot block.header.timestamp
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
    (h : GoodAt BEACON_ROOTS_ADDRESS CODE (StorageMatches read) state) : ReadState read state where
  code := by rw [TransactionState.getAccountCode, h.1.1]; exact h.1.2
  storage := funext h.2

/-- The opening calls and the states before transactions all give the same beacon reads. -/
structure BlockReads (chain : BlockChain) (block : Block fork Transaction) (hashes : List Hash32)
    (body : BodyState) (read : U256 → U256) : Prop where
  /-- The contract is active. -/
  active : .dencun ≤ fork
  /-- The last fork covered is Glamsterdam. -/
  supported : fork ≤ .glamsterdam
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
  let Good := GoodAt BEACON_ROOTS_ADDRESS CODE (StorageMatches read)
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
      exact goodAt_joinCall (goodAt_systemCall_of_all_at_fork codeHyp_CODE (frames adm.active)
        ran ((adm.apart hashes hh _ dao).2.1 mid beacon early hp)
        ((adm.only hashes hh _ dao).2.1 mid beacon early hp) first) joined
    · rw [before hp]
      exact first
  -- The body uses one predicate for the beacon call and the request calls.
  --
  -- Supply the result of the write for the former and exclude writes in each request.
  have checks : BodyChecks chain.config env block (blockStart chain.state)
      (fun b target data => ∀ result, systemCall env b target data = .ok result →
        SystemCallApart CODE env b target data → Good (.ofBlock b) → Good result.postState)
      (NoSystemWriteCall env) (TransactionAllAtFork (fun _ => NoSystemWrite) env) := by
    intro b transfer
    obtain rfl := Except.ok.inj (transfer.symm.trans dao)
    obtain ⟨-, hist, rest⟩ := adm.only hashes hh _ dao
    refine ⟨fun _ result ran _ _ => ?_, hist, fun body start => ⟨(rest body start).1, ?_⟩⟩
    · exact (Except.ok.inj (call.symm.trans ran)) ▸ wrote
    · intro txs withdrawn txRun withdraw skip hp b contract visit result ran apart good
      exact goodAt_systemCall_of_all_at_fork codeHyp_CODE (frames adm.active) ran apart
        ((rest body start).2 txs withdrawn txRun withdraw skip hp b contract visit rfl) good
  have kept := goodAt_applyChanges (run.goodAt_of_started codeHyp_CODE (adm.apart hashes hh)
    checks (fun good ran apart h => h _ ran apart good)
    (goodAt_processTransaction_of_all_at_fork codeHyp_CODE (frames adm.active) adm.active)
    opened)
  refine ⟨⟨kept.1, funext kept.2⟩, hashes, run.started, adm.active, adm.supported, hh, started,
    readState_of_goodAt opened, fun item mem => ?_⟩
  -- A successful transaction fold reaches each indexed transaction.
  have txs := run.txsOk
  rw [applyTransactions_unfold] at txs
  obtain ⟨pre, rest, b, _, split, reached, -⟩ := foldlM_ok_of_mem mem txs
  refine ⟨b, ⟨pre, rest, split, reached⟩, readState_of_goodAt ?_⟩
  exact run.goodAt_before_transaction (adm.apart hashes hh) checks
    (goodAt_processTransaction_of_all_at_fork codeHyp_CODE (frames adm.active) adm.active)
    opened ⟨pre, rest, split, reached⟩

/-! ## The writes on a run of accepted blocks -/

/-- A block with its fork, as in a run of blocks. -/
abbrev ForkBlock := (f : Fork) × Block f Transaction

/-- The timestamp and parent beacon root supplied by a header from Dencun onward. -/
def headerWrite (entry : ForkBlock) : Option (U256 × ByteArray) :=
  if h : .dencun ≤ entry.1 then
    some (entry.2.header.timestamp, ⟨(entry.2.header.parentBeaconBlockRoot h).toArray⟩)
  else none

/-- Each block meets the restrictions on the chain reached by the preceding blocks. -/
def Admissible (start : BlockChain) (blocks : List ForkBlock) : Prop :=
  ∀ {pre rest : List ForkBlock} {f} {b : Block f Transaction} {c},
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
structure Opening (start : BlockChain) (prior : List ForkBlock) (chain : BlockChain)
    (block : Block fork Transaction) (hashes : List Hash32) (body : BodyState) : Prop where
  /-- Every header through this opening supplies a root at a positive time. -/
  headers : ∀ b ∈ prior ++ [(⟨fork, block⟩ : ForkBlock)], .dencun ≤ b.1 ∧ b.2.header.timestamp ≠ 0
  /-- All these writes follow the parent of the first block. -/
  later : ∀ parent, start.recent.getLast? = some parent →
    ∀ b ∈ prior ++ [(⟨fork, block⟩ : ForkBlock)],
      parent.header.timestamp.toNat < b.2.header.timestamp.toNat
  /-- The timestamps increase strictly, even across missed slots. -/
  ordered : (prior ++ [(⟨fork, block⟩ : ForkBlock)]).Pairwise
    (fun a b => a.2.header.timestamp.toNat < b.2.header.timestamp.toNat)
  /-- The opening and every transaction see the trace of exactly these headers. -/
  reads : BlockReads chain block hashes body
    (writeTrace (beaconWords start.state)
      ((prior ++ [(⟨fork, block⟩ : ForkBlock)]).filterMap headerWrite))

variable {start : BlockChain} {prior : List ForkBlock}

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
structure DirectRead (m : Message fork) : Prop where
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
  /-- The state gas meter proof needs the execution gas to fit in one word. -/
  gasFits : .glamsterdam ≤ fork → m.gas < 2 ^ 256

/-- The error and output of a call with the timestamp as input and no authorizations. -/
abbrev queryResponse (state : TransactionState) (m : Message fork) (sub : Substate)
    (paid : Std.ExtTreeSet Address) (t : U256) :=
  withForkMeter fork fun Meter =>
    (processMessageCall (Meter := Meter) m.blockEnv.chainId.toNat
      { m with calldata := wordBytes t } state sub [] paid).map (fun out => (out.error, out.output))

variable {m : Message fork} {state : TransactionState}
  (opening : Opening start prior chain block hashes body)
  (same : ReadState (writeTrace (beaconWords start.state)
    ((prior ++ [(⟨fork, block⟩ : ForkBlock)]).filterMap headerWrite)) state)
  (call : DirectRead m)
  (sub : Substate) (paid : Std.ExtTreeSet Address)

include opening same call

/-- A direct query returns the header's root unless a later block wrote the same slots. -/
theorem Opening.response_of_written
    -- The block that supplied the root, and the blocks before and after it.
    {f : Fork} {writer : Block f Transaction} {earlier later : List ForkBlock}
    -- The split includes the current block and no future block.
    (split : prior ++ [(⟨fork, block⟩ : ForkBlock)] = earlier ++ ⟨f, writer⟩ :: later)
    -- The writer has the parent beacon root field.
    (active : .dencun ≤ f) :
    -- A read for the timestamp of this header gives its root or a revert with no output.
    queryResponse state m sub paid writer.header.timestamp = .ok
      (if ∀ e ∈ later, timestampSlot e.2.header.timestamp ≠ timestampSlot writer.header.timestamp
       then (none, ⟨(writer.header.parentBeaconBlockRoot active).toArray⟩)
       else (some .revert, .empty)) := by
  have headers := opening.headers
  have ordered := opening.ordered
  rw [split] at headers ordered
  have pos := (headers ⟨f, writer⟩ (by simp)).2
  have after := (List.pairwise_cons.mp (List.pairwise_append.mp ordered).2.1).1
  -- Every later header contributes one write, at a strictly greater timestamp.
  have writes (e : ForkBlock) (he : e ∈ later) :
      ∃ input, headerWrite e = some (e.2.header.timestamp, input) := by
    have active' := (headers e (by simp [he])).1
    simp [headerWrite, active']
  have unique : ∀ event ∈ later.filterMap headerWrite, event.1 ≠ writer.header.timestamp := by
    intro event mem
    obtain ⟨e, he, eq⟩ := List.mem_filterMap.mp mem
    obtain ⟨_, h⟩ := writes e he
    obtain rfl := Option.some.inj (eq.symm.trans h)
    exact fun equal => (Nat.ne_of_gt (after e he)) (congrArg BitVec.toNat equal)
  -- The block selects the meter for the direct call, including its revert path.
  have answer : queryResponse state m sub paid writer.header.timestamp = .ok
      (readResult (getRoot (storageOf state BEACON_ROOTS_ADDRESS)
        (wordBytes writer.header.timestamp))) := by
    let msg := { m with calldata := wordBytes writer.header.timestamp }
    have size : msg.calldata.size < 2 ^ 256 := by simp [msg, size_wordBytes]
    unfold queryResponse withForkMeter
    split
    · rename_i late
      exact processMessageCall_query (message := msg) paid late call.caller call.current
        call.target call.address call.precompiles same.code call.value size call.gas
        (call.gasFits late)
    · exact processMessageCall_query_of_lt_glamsterdam (message := msg) paid
        (Nat.le_trans (by decide) opening.reads.active) (Nat.lt_of_not_le ‹_›) call.caller
        call.current call.target call.address call.precompiles same.code call.value size call.gas
  rw [answer, same.storage, split, List.filterMap_append]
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

end EthLib.Execution.Blocks.BeaconRoots
