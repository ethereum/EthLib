module

public import EthLib.Execution.Proofs.Blocks.StorageInvariant
public import EthLib.Execution.Proofs.Blocks.Replay
public import EthLib.Execution.Proofs.Blocks.SystemCall.WithdrawalFrames
public import EthLib.Execution.Proofs.Blocks.SystemCall.ConsolidationFrames
public import EthLib.Execution.Proofs.Blocks.SystemCall.HistoryWindow

/-!
# Proofs: queued EIP-7002 and EIP-7251 requests are served in order across blocks

From Pectra on, a queued request comes out unchanged in a request list of the block of its turn.

Counted from 0 in the run, that block is its position divided by the per-block cap.

There it follows the requests ahead of it in that block.

Sources: [EIP-7002][eip-7002-contract], [EIP-7251][eip-7251-contract].

[eip-7002-contract]: https://eips.ethereum.org/EIPS/eip-7002#withdrawal-request-contract
[eip-7251-contract]: https://eips.ethereum.org/EIPS/eip-7251#consolidation-request-contract
-/

namespace EthLib.Execution.Blocks.RequestQueue


open EthLib.Base
open EthLib.Execution.Evm
open EthLib.Execution.State
open EthLib.Execution.Transactions
open EthLib.Execution.Blocks.SystemContract (storageOf WritesStorage)
open EthLib.Execution.Blocks.HistoryStorage (blockStart)

variable {fork : Fork} {Meter : Type} [GasMeter Meter]

/-! ## A block takes the records at the front -/

/-- What a system call of a block must meet, for the request contract `c`. -/
@[expose] public def QueueCallChecks (c : QueueContract) {fork : Fork} (env : BlockEnvironment fork)
    (b : BlockState) (target : Address) (data : ByteArray) : Prop :=
  -- A call to another contract reaches only ordinary frames at `c`.
  (target ≠ c.entry.address →
    SystemCallAll (fun _ => OrdinaryQueueFrame c.entry.address) env b target data) ∧
  -- At the call to `c`, the excess plus the count is below `2^256`, and the tail is below `2^250`.
  (target = c.entry.address →
    previousExcess (storageOf (.ofBlock b) target 0) + (storageOf (.ofBlock b) target 1).toNat <
      2 ^ 256 ∧ (storageOf (.ofBlock b) target 3).toNat < 2 ^ 250)

/-- The conditions on a block of the chain, for the request contract `c`. -/
public structure QueueBlock (c : QueueContract) (chain : BlockChain) (fork : Fork)
    (block : Block fork Transaction) : Prop where
  /-- The block runs from Pectra, which adds the request contracts. -/
  active : .pectra ≤ fork
  /-- Assumed: no frame or authorization outputs another code with the hash of the code of `c`. -/
  apart : BlockApart c.code chain block
  /-- Assumed: the frames at `c` are ordinary, and the request call to `c` meets its two bounds. -/
  checks : ∀ hashes, recentHashes chain.recent = .ok hashes →
    let env := blockEnvironment chain.config hashes block.header
    BodyChecks chain.config env block (blockStart chain.state) (QueueCallChecks c env)
      (SystemCallAll (fun _ => OrdinaryQueueFrame c.entry.address) env)
      (TransactionAllAtFork (fun _ => OrdinaryQueueFrame c.entry.address) env)

/-- What the proofs use of a request contract. -/
private structure QueueFacts (c : QueueContract) (D size : Nat) : Prop where
  /-- A record has at most four words. -/
  few : D ≤ 4
  /-- Each call of the code keeps the records at the front, when its frames are ordinary. -/
  frames : ∀ {fork : Fork} {Meter : Type} [GasMeter Meter] [LawfulGasMeter Meter]
    (L : List ByteArray), FramesKeepCodeOn c.entry.address c.code fork Meter
      (RecordsAtFront c.record L)
      (fun e => ¬Collides c.code e.output ∧ OrdinaryQueueFrame c.entry.address e)
  /-- The code hash is not the empty code hash, and the code names no delegate. -/
  hyp : CodeHyp c.code
  /-- Each record reads only its own slots. -/
  reads : ReadsRecord D c.record
  /-- Every record has `size` bytes. -/
  recordSize : ∀ read index, (c.record read index).size = size
  /-- A record is not empty. -/
  positive : 0 < size
  /-- A block takes at least one record. -/
  some_ : 0 < c.maxPerBlock
  /-- The contract is not the beacon roots contract. -/
  notBeacon : BEACON_ROOTS_ADDRESS ≠ c.entry.address
  /-- The contract is not the history contract. -/
  notHistory : HISTORY_STORAGE_ADDRESS ≠ c.entry.address
  /-- The call of the block returns the dequeued records and writes the queue past them. -/
  dequeue : ∀ {fork : Fork} {env : BlockEnvironment fork} {block : BlockState}, .pectra ≤ fork →
    (TransactionState.ofBlock block).getAccountCode c.entry.address = .ok c.code →
    Bounded (storageOf (.ofBlock block) c.entry.address) →
    ∃ out, systemCall env block c.entry.address .empty = .ok out ∧ out.error = none ∧
      out.returnData =
        dequeued c.maxPerBlock c.record (storageOf (.ofBlock block) c.entry.address) ∧
      WritesStorage c.entry.address (afterDequeue c.maxPerBlock c.targetPerBlock
        (storageOf (.ofBlock block) c.entry.address)) (.ofBlock block) out.postState
  /-- The contract appears once in the request contracts of the fork. -/
  listed : ∀ {fork : Fork}, .pectra ≤ fork → ∃ front back,
    requestContracts fork =
      front ++ { requestType := c.type, address := c.entry.address } :: back ∧
    ∀ r ∈ front ++ back, r.address ≠ c.entry.address

section

variable {c : QueueContract} {D size : Nat}
  {env : BlockEnvironment fork}

/-- Calls with ordinary frames keep the records at the front. -/
private theorem call_keeps (facts : QueueFacts c D size) {L : List ByteArray}
    {b : BlockState} {target : Address} {data : ByteArray} {out : SystemCallOutput}
    -- The system call runs to `out`.
    (h : systemCall env b target data = .ok out)
    -- No frame or authorization of the call outputs another code with the hash of the code.
    (apart : SystemCallApart c.code env b target data)
    -- Each frame of the call at `c` is ordinary.
    (only : SystemCallAll (fun _ => OrdinaryQueueFrame c.entry.address) env b target data)
    -- The records `L` are at the front before the call.
    (good : GoodAt c.entry.address c.code (RecordsAtFront c.record L) (.ofBlock b)) :
    -- They are still at the front after the call.
    GoodAt c.entry.address c.code (RecordsAtFront c.record L) out.postState :=
  goodAt_systemCall_of_all facts.hyp (fun _ => facts.frames L)
    (fun _ => facts.frames L) h apart only good

/-- Calls to other request contracts keep the records at the front, and add request lists. -/
private theorem others_keep (facts : QueueFacts c D size) {L : List ByteArray}
    {contracts : List RequestContract} {start last : RequestsOutput}
    -- The block reads the contracts from `start` to `last`.
    (h : contracts.foldlM (readRequest env) start = .ok last)
    -- None of them is `c`.
    (away : ∀ r ∈ contracts, r.address ≠ c.entry.address)
    -- Each call meets the conditions.
    (fair : ∀ before contract, FoldVisits (readRequest env) start contracts before contract →
      SystemCallApart c.code env before.body.blockState contract.address .empty ∧
        QueueCallChecks c env before.body.blockState contract.address .empty)
    -- The records `L` are at the front before the calls.
    (good : GoodAt c.entry.address c.code (RecordsAtFront c.record L)
      (.ofBlock start.body.blockState)) :
    -- They are still at the front after the calls,
    GoodAt c.entry.address c.code (RecordsAtFront c.record L) (.ofBlock last.body.blockState) ∧
      -- and the calls only add request lists.
      ∃ more, last.requestLists = start.requestLists ++ more := by
  refine foldlM_ok_invariant_of_visits (fun s : RequestsOutput =>
    GoodAt c.entry.address c.code (RecordsAtFront c.record L) (.ofBlock s.body.blockState) ∧
      ∃ more, s.requestLists = start.requestLists ++ more)
    (fun s contract s' visits hs hstep => ?_) ⟨good, [], (List.append_nil _).symm⟩ h
  obtain ⟨out, hOut, hJoin, lists⟩ := readRequest_eq_ok hstep
  have ne : contract.address ≠ c.entry.address := by
    obtain ⟨pre, post, split, -⟩ := visits
    exact away _ (by rw [split]; exact List.mem_append_right _ List.mem_cons_self)
  obtain ⟨apart, checks⟩ := fair s contract visits
  obtain ⟨more, grown⟩ := hs.2
  exact ⟨goodAt_joinCall (call_keeps facts (checkedSystemCall_ok hOut).2.1 apart (checks.1 ne)
    hs.1) hJoin, more ++ _, by rw [lists, grown, List.append_assoc]⟩

/-- A frame left by a write of the storage of the contract holds the code. -/
private theorem holds_of_writes {store : U256 → U256} {C : ByteArray} {address : Address}
    {S post : TransactionState} (w : WritesStorage address store S post)
    (holds : HoldsCode address C S) : HoldsCode address C post := by
  have account : post.getAccount address = S.getAccount address := by
    simp only [TransactionState.getAccount, w.2.2.1]
  exact ⟨by rw [account]; exact holds.1, (w.2.2.2 _).trans holds.2⟩

/-- The request calls of a block return the oldest records and move the front past them. -/
private theorem requests_serve (facts : QueueFacts c D size)
    {L : List ByteArray} {start last : RequestsOutput}
    -- The fork is Pectra or later.
    (active : .pectra ≤ fork)
    -- Some records wait.
    (nonempty : L ≠ [])
    -- The block reads the request contracts from `start` to `last`.
    (h : (requestContracts fork).foldlM (readRequest env) start = .ok last)
    -- Each call meets the conditions.
    (fair : ∀ before contract,
      FoldVisits (readRequest env) start (requestContracts fork) before contract →
        SystemCallApart c.code env before.body.blockState contract.address .empty ∧
          QueueCallChecks c env before.body.blockState contract.address .empty)
    -- The records `L` are at the front before the calls.
    (good : GoodAt c.entry.address c.code (RecordsAtFront c.record L)
      (.ofBlock start.body.blockState)) :
    -- Some storage at the call to `c` has them at the front.
    ∃ read : U256 → U256, L <+: queuedRecords c.record read ∧
      -- The call to `c` returns the oldest records of that storage, in a request list.
      (∀ x ∈ requestList c.type (dequeued c.maxPerBlock c.record read), x ∈ last.requestLists) ∧
      -- After the calls, the rest of `L` is at the front.
      GoodAt c.entry.address c.code (RecordsAtFront c.record (L.drop c.maxPerBlock))
        (.ofBlock last.body.blockState) := by
  obtain ⟨front, back, split, away⟩ := facts.listed active
  rw [split, List.foldlM_append, bind_ok_iff] at h
  obtain ⟨mid, hFront, h⟩ := h
  rw [List.foldlM_cons, bind_ok_iff] at h
  obtain ⟨mid', hOurs, hBack⟩ := h
  -- Name the visits of the three parts as visits of the whole list.
  have vFront : ∀ before contract, FoldVisits (readRequest env) start front before contract →
      FoldVisits (readRequest env) start (requestContracts fork) before contract := by
    rintro before contract ⟨pre, post, e, run⟩
    exact ⟨pre, post ++ { requestType := c.type, address := c.entry.address } :: back,
      by rw [split, e]; simp, run⟩
  have vBack : ∀ before contract, FoldVisits (readRequest env) mid' back before contract →
      FoldVisits (readRequest env) start (requestContracts fork) before contract := by
    rintro before contract ⟨pre, post, e, run⟩
    refine ⟨front ++ { requestType := c.type, address := c.entry.address } :: pre, post,
      by rw [split, e]; simp, ?_⟩
    rw [List.foldlM_append, hFront]
    change (List.foldlM (readRequest env) mid (_ :: pre)) = _
    rw [List.foldlM_cons, hOurs]
    exact run
  obtain ⟨good1, -⟩ := others_keep facts hFront
    (fun r mem => away r (List.mem_append_left _ mem)) (fun b r v => fair b r (vFront b r v)) good
  obtain ⟨apart, checks⟩ := fair mid _ ⟨front, back, split, hFront⟩
  obtain ⟨excess, range⟩ := checks.2 rfl
  let read := storageOf (.ofBlock mid.body.blockState) c.entry.address
  have range : (read 3).toNat < 2 ^ 250 := range
  have prefix_ : L <+: queuedRecords c.record read := good1.2
  -- A record waits, so the head is below the tail.
  have order : (read 2).toNat ≤ (read 3).toNat := by
    refine Nat.le_of_not_lt fun past => nonempty ?_
    have none : queuedRecords c.record read = [] := by
      rw [queuedRecords, Nat.sub_eq_zero_of_le (Nat.le_of_lt past), List.range_zero, List.map_nil]
    rw [none] at prefix_
    exact List.prefix_nil.mp prefix_
  have code : (TransactionState.ofBlock mid.body.blockState).getAccountCode c.entry.address =
      .ok c.code := by
    unfold TransactionState.getAccountCode
    rw [good1.1.1]
    exact good1.1.2
  obtain ⟨out, ran, -, bytes, writes⟩ := facts.dequeue active code ⟨order, excess⟩
  obtain ⟨called, hOut, hJoin, lists⟩ := readRequest_eq_ok hOurs
  cases Except.ok.inj ((checkedSystemCall_ok hOut).2.1.symm.trans ran)
  -- After the call, the queue is the suffix past the records that the call returns.
  have fit : firstSlot D (read 3).toNat ≤ 2 ^ 256 := by
    have := Nat.mul_le_mul_left (read 3).toNat facts.few
    unfold firstSlot
    omega
  have after : GoodAt c.entry.address c.code (RecordsAtFront c.record (L.drop c.maxPerBlock))
      (.ofBlock mid'.body.blockState) := by
    refine goodAt_joinCall ⟨holds_of_writes writes good1.1, ?_⟩ hJoin
    have store : storageWords (out.postState.getStorage c.entry.address) =
        afterDequeue c.maxPerBlock c.targetPerBlock read := funext writes.1
    unfold RecordsAtFront
    rw [store, queuedRecords_afterDequeue _ _ facts.reads fit]
    obtain ⟨t, e⟩ := prefix_
    rw [← e, List.drop_append]
    exact List.prefix_append _ _
  obtain ⟨last_, more, grown⟩ := others_keep facts hBack
    (fun r mem => away r (List.mem_append_right _ mem)) (fun b r v => fair b r (vBack b r v)) after
  refine ⟨read, prefix_, fun x mem => ?_, last_⟩
  rw [grown, lists]
  refine List.mem_append_left _ (List.mem_append_right _ ?_)
  change x ∈ requestList c.type out.returnData
  rw [bytes]
  exact mem

variable {chain : BlockChain} {block : Block fork Transaction}

/-- A block returns the oldest records of the queue and moves the front past them. -/
private theorem body_serves (facts : QueueFacts c D size)
    -- The block meets the conditions for `c`.
    (adm : QueueBlock c chain fork block) {hashes : List Hash32}
    -- The chain gives the recent hashes.
    (hh : recentHashes chain.recent = .ok hashes) {output : BlockOutput fork}
    -- The body of the block runs to `output`.
    (h : applyBody chain.config (blockEnvironment chain.config hashes block.header) block
      (blockStart chain.state) = .ok output)
    {L : List ByteArray}
    -- Some records wait.
    (nonempty : L ≠ [])
    -- The records `L` are at the front before the block.
    (good : GoodAt c.entry.address c.code (RecordsAtFront c.record L)
      (.ofBlock (blockStart chain.state))) :
    -- Some storage at the call to `c` has them at the front,
    ∃ read : U256 → U256, L <+: queuedRecords c.record read ∧
      -- the requests of the block list the records that the call returns,
      (∀ x ∈ requestList c.type (dequeued c.maxPerBlock c.record read), x ∈ output.requests) ∧
      -- and the records past the cap are at the front after the block.
      GoodAt c.entry.address c.code (RecordsAtFront c.record (L.drop c.maxPerBlock))
        (.ofBlock output.block) := by
  have dencun : .dencun ≤ fork := Nat.le_trans (by decide) adm.active
  have paris : .paris ≤ fork := Nat.le_trans (by decide) adm.active
  have apart := adm.apart hashes hh
  have checks := adm.checks hashes hh
  obtain ⟨run, rfl⟩ := applyBody_steps h
  have transaction : ∀ {K b included t out},
      processTransaction (blockEnvironment chain.config hashes block.header) b included t =
        .ok out →
      TransactionApart c.code (blockEnvironment chain.config hashes block.header) b included t
        out →
      TransactionAllAtFork (fun _ => OrdinaryQueueFrame c.entry.address)
        (blockEnvironment chain.config hashes block.header) b included t out →
      GoodAt c.entry.address c.code (RecordsAtFront c.record K) (.ofBlock b) →
      GoodAt c.entry.address c.code (RecordsAtFront c.record K) out.state :=
    fun htx ha only good => goodAt_processTransaction_of_all facts.hyp
      (fun _ => facts.frames _)
      (fun _ => facts.frames _) dencun htx ha only good
  -- From Paris the DAO transfer changes nothing.
  have dao := daoTransfer_of_paris_le (config := chain.config) (number := block.header.number)
    (start := blockStart chain.state) paris
  have same : run.transferred = blockStart chain.state :=
    Except.ok.inj (run.transferredOk.symm.trans dao)
  -- The opening calls go to other contracts.
  have h₁ : GoodAt c.entry.address c.code (RecordsAtFront c.record L)
      (.ofBlock run.started.blockState) := by
    have opening := run.startedOk
    rw [same] at opening
    obtain ⟨mid, hFirst, -, hSecond, -⟩ := startSystemCalls_eq_ok opening
    obtain ⟨hBeaconApart, hHistoryApart, -⟩ := apart _ dao
    obtain ⟨hBeacon, hHistory, -⟩ := checks _ dao
    obtain ⟨out, hOut, hJoin⟩ := hFirst dencun
    have hmid := goodAt_joinCall (call_keeps facts hOut (hBeaconApart dencun)
      ((hBeacon dencun).1 facts.notBeacon) good) hJoin
    obtain ⟨out', hOut', hJoin'⟩ := hSecond adm.active
    exact goodAt_joinCall (call_keeps facts hOut'
      (hHistoryApart mid (fun _ => ⟨out, hOut, hJoin⟩) (fun no => absurd dencun no) adm.active)
      (hHistory mid (fun _ => ⟨out, hOut, hJoin⟩) (fun no => absurd dencun no) adm.active) hmid)
      hJoin'
  have h₃ := run.goodAt_withdrawn facts.hyp apart checks transaction h₁
  -- The request calls.
  obtain ⟨-, hRequestApart⟩ := (apart run.transferred run.transferredOk).2.2 run.started
    run.startedOk
  obtain ⟨-, hRequest⟩ := (checks run.transferred run.transferredOk).2.2 run.started run.startedOk
  obtain ⟨deposits, read, -, hRead, hResult⟩ := (blockRequests_eq_ok run.requestedOk).2 adm.active
  obtain ⟨storage, prefix_, serves, kept⟩ := requests_serve facts adm.active nonempty hRead
    (fun b r v => ⟨hRequestApart run.txs run.withdrawn run.txsOk run.withdrawnOk
      run.withdrawnBefore adm.active b r v, hRequest run.txs run.withdrawn run.txsOk
      run.withdrawnOk run.withdrawnBefore adm.active b r v⟩) h₃
  obtain ⟨body, rows⟩ := RequestsOutput.mk.inj hResult
  refine ⟨storage, prefix_, fun x mem => ?_, ?_⟩
  · change x ∈ run.requests
    rw [rows]
    exact List.mem_append_right _ (serves x mem)
  · change GoodAt _ _ _ (.ofBlock run.rewarded)
    refine goodAt_runAsTransaction (fun _ _ => keepsAt_payRewards facts.hyp) run.rewardedOk ?_
    rw [body]
    exact kept

end


/-! ## The turn of a record -/

/-- The concatenation of records of one size has record `i` after the first `i` records. -/
private theorem foldl_split {size : Nat} :
    ∀ {xs : List ByteArray} {i : Nat} {R : ByteArray}, (∀ x ∈ xs, x.size = size) →
      xs[i]? = some R →
      ∃ front back, xs.foldl (· ++ ·) .empty = front ++ R ++ back ∧
        front = (xs.take i).foldl (· ++ ·) .empty ∧ front.size = size * i := by
  have shift : ∀ (xs : List ByteArray) (acc : ByteArray),
      xs.foldl (· ++ ·) acc = acc ++ xs.foldl (· ++ ·) .empty := by
    intro xs
    induction xs with
    | nil => intro acc; exact ByteArray.append_empty.symm
    | cons y ys ih =>
      intro acc
      rw [List.foldl_cons, List.foldl_cons, ih, ih (ByteArray.empty ++ y), ByteArray.empty_append,
        ByteArray.append_assoc]
  intro xs
  induction xs with
  | nil => intro _ _ _ no; cases no
  | cons y ys ih =>
    intro i R sizes at_
    rw [List.foldl_cons, shift, ByteArray.empty_append]
    cases i with
    | zero =>
      cases at_
      exact ⟨.empty, ys.foldl (· ++ ·) .empty, by rw [ByteArray.empty_append], rfl, rfl⟩
    | succ i =>
      obtain ⟨front, back, eq, taken, len⟩ :=
        ih (fun x mem => sizes x (List.mem_cons_of_mem _ mem)) at_
      refine ⟨y ++ front, back, by rw [eq]; simp only [ByteArray.append_assoc], ?_, ?_⟩
      · rw [List.take_succ_cons, List.foldl_cons, shift, ByteArray.empty_append, taken]
      · rw [ByteArray.size_append, len, sizes y List.mem_cons_self, Nat.mul_succ, Nat.add_comm]

section

variable {c : QueueContract} {D size : Nat}

/-- A record at a place in the records at the front comes out at its turn. -/
private theorem chain_serves (facts : QueueFacts c D size) :
    -- For every run of blocks from a chain,
    ∀ {chain last : BlockChain} {blocks : List ((fork : Fork) × Block fork Transaction)},
      -- The blocks run the chain from `chain` to `last`, and each meets the conditions.
      ChainRunTo chain blocks last → ChainRunTo.Admissible (QueueBlock c) chain blocks →
      ∀ {L : List ByteArray} {p : Nat} {R : ByteArray},
        -- The records `L` are at the front before the run.
        GoodAt c.entry.address c.code (RecordsAtFront c.record L)
          (.ofBlock (blockStart chain.state)) →
        -- Record `R` is at place `p`, and the run reaches the block of its turn.
        L[p]? = some R → p / c.maxPerBlock < blocks.length →
        -- The run splits at the block of the turn, whose index is the place over the cap.
        ∃ earlier fork block later mid hashes output,
          blocks = earlier ++ ⟨fork, block⟩ :: later ∧ earlier.length = p / c.maxPerBlock ∧
          -- The blocks before it run the chain to `mid`, which gives the recent hashes.
          ChainRunTo chain earlier mid ∧ recentHashes mid.recent = .ok hashes ∧
          -- The body of that block runs from the state of `mid` to `output`.
          applyBody mid.config (blockEnvironment mid.config hashes block.header) block
            (blockStart mid.state) = .ok output ∧
          -- Its requests hold a request list of `c` with `R` after `front`.
          ∃ front back, ByteArray.mk #[c.type.toByte] ++ (front ++ R ++ back) ∈ output.requests ∧
            -- `front` joins the records of `L` ahead of `R` in that block.
            front = ((L.drop (p / c.maxPerBlock * c.maxPerBlock)).take (p % c.maxPerBlock)).foldl
              (· ++ ·) .empty ∧
            -- They are the place modulo the cap, each of `size` bytes.
            front.size = size * (p % c.maxPerBlock) := by
  intro chain last blocks run
  induction run with
  | nil => intro _ _ _ _ _ _ no; exact absurd no (Nat.not_lt_zero _)
  | @cons chain last fork block post rest checkSeal transition _ ih =>
    intro allowed L p R good at_ enough
    obtain ⟨-, -, hashes, output, _, hh, hb, -, -, rfl⟩ := stateTransition_eq_ok transition
    have nonempty : L ≠ [] := by
      rintro rfl
      cases at_
    obtain ⟨read, prefix_, serves, kept⟩ :=
      body_serves facts allowed.head hh hb nonempty good
    have some_ := facts.some_
    by_cases now : p < c.maxPerBlock
    · -- The record is among the oldest records that the block takes.
      have within : p < L.length := (List.getElem?_eq_some_iff.mp at_).1
      have there : (queuedRecords c.record read)[p]? = some R := by
        obtain ⟨t, e⟩ := prefix_
        rw [← e, List.getElem?_append_left within]
        exact at_
      have taken : ((queuedRecords c.record read).take c.maxPerBlock)[p]? = some R := by
        rw [List.getElem?_take_of_lt now]
        exact there
      have sizes : ∀ x ∈ queuedRecords c.record read, x.size = size := by
        intro x mem
        obtain ⟨_, -, rfl⟩ := List.mem_map.mp mem
        exact facts.recordSize _ _
      obtain ⟨front, back, eq, ahead, len⟩ :=
        foldl_split (fun x mem => sizes x (List.mem_of_mem_take mem)) taken
      have data : dequeued c.maxPerBlock c.record read = front ++ R ++ back :=
        (dequeued_eq_take_queuedRecords _).trans eq
      have nonzero : (front ++ R ++ back).size ≠ 0 := by
        have := sizes R (List.mem_of_getElem? there)
        simp only [ByteArray.size_append]
        have := facts.positive
        omega
      refine ⟨[], fork, block, rest, chain, hashes, output, rfl, (Nat.div_eq_of_lt now).symm,
        .nil _, hh, hb, front, back, serves _ ?_, ?_, by rw [Nat.mod_eq_of_lt now]; exact len⟩
      · rw [data, requestList]
        simp only [nonzero, ↓reduceIte, List.mem_singleton]
      · obtain ⟨t, e⟩ := prefix_
        rw [ahead, Nat.div_eq_of_lt now, Nat.zero_mul, List.drop_zero, Nat.mod_eq_of_lt now,
          List.take_take, Nat.min_eq_left now.le, ← e, List.take_append_of_le_length within.le]
    · -- The block takes the records ahead, and the record moves up by that many.
      have later := Nat.le_of_not_lt now
      have at' : (L.drop c.maxPerBlock)[p - c.maxPerBlock]? = some R := by
        rw [List.getElem?_drop, Nat.add_sub_cancel' later]
        exact at_
      have less : p / c.maxPerBlock = (p - c.maxPerBlock) / c.maxPerBlock + 1 :=
        Nat.div_eq_sub_div some_ later
      have inside : (p - c.maxPerBlock) / c.maxPerBlock < rest.length := by
        have : p / c.maxPerBlock < rest.length + 1 := enough
        omega
      obtain ⟨earlier, f, b, tail, mid, hashes', output', split, len, reach, recent, ran, front,
        back, mem, ahead, place⟩ :=
        ih (allowed.tail transition) (goodAt_applyChanges kept) at' inside
      refine ⟨⟨fork, block⟩ :: earlier, f, b, tail, mid, hashes', output', by rw [split]; rfl,
        by rw [List.length_cons, len, less], .cons checkSeal transition reach, recent, ran, front,
        back, mem, ?_, by rw [Nat.mod_eq_sub_mod later]; exact place⟩
      rw [ahead, List.drop_drop, less, Nat.succ_mul, Nat.add_comm _ c.maxPerBlock,
        ← Nat.mod_eq_sub_mod later]

end

/-! ## The two request contracts -/

open WithdrawalRequests (WITHDRAWAL_REQUEST) in
private theorem facts_withdrawal :
    QueueFacts WITHDRAWAL_REQUEST 3 76 where
  few := by decide
  frames L := WithdrawalRequests.framesKeep_recordsAtFront _ L
  hyp := WithdrawalRequests.codeHyp_CODE
  reads := WithdrawalRequests.reads_record
  recordSize := WithdrawalRequests.size_record
  positive := by decide
  some_ := by decide
  notBeacon := by decide
  notHistory := by decide
  dequeue active code bounded := WithdrawalRequests.systemCall_dequeue active code bounded
  listed active := by
    refine ⟨[], _, by rw [requestContracts_of_pectra active]; rfl, fun r mem => ?_⟩
    simp only [List.nil_append, List.mem_cons] at mem
    rcases mem with rfl | mem
    · decide
    · split at mem <;> (try split at mem) <;>
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_assoc] at mem <;>
        rcases mem with rfl | rfl | rfl | rfl <;> decide

open ConsolidationRequests (CONSOLIDATION_REQUEST) in
private theorem facts_consolidation :
    QueueFacts CONSOLIDATION_REQUEST 4 116 where
  few := by decide
  frames L := ConsolidationRequests.framesKeep_recordsAtFront _ L
  hyp := ConsolidationRequests.codeHyp_CODE
  reads := ConsolidationRequests.reads_record
  recordSize := ConsolidationRequests.size_record
  positive := by decide
  some_ := by decide
  notBeacon := by decide
  notHistory := by decide
  dequeue active code bounded := ConsolidationRequests.systemCall_dequeue active code bounded
  listed active := by
    refine ⟨[{ requestType := .withdrawal, address := WITHDRAWAL_REQUEST_PREDEPLOY_ADDRESS }], _,
      by rw [requestContracts_of_pectra active]; rfl, fun r mem => ?_⟩
    simp only [List.singleton_append, List.mem_cons] at mem
    rcases mem with rfl | mem
    · decide
    · split at mem <;> (try split at mem) <;>
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_assoc] at mem <;>
        rcases mem with rfl | rfl | rfl | rfl <;> decide

open WithdrawalRequests (WITHDRAWAL_REQUEST)
open ConsolidationRequests (CONSOLIDATION_REQUEST)

/-- A queued EIP-7002 or EIP-7251 request comes out at its turn, at its place in the line. -/

public theorem request_served_at_block
    {chain last : BlockChain} {blocks : List ((fork : Fork) × Block fork Transaction)}
    {queue : QueueContract} {position : Nat} {record : ByteArray}
    -- The blocks run the chain from `chain` to `last`.
    (run : ChainRunTo chain blocks last)
    -- The contract is the queue of EIP-7002 or that of EIP-7251.
    (kind : queue = WITHDRAWAL_REQUEST ∨ queue = CONSOLIDATION_REQUEST)
    -- Each block of the run meets the conditions for this queue.
    (allowed : ChainRunTo.Admissible (QueueBlock queue) chain blocks)
    -- Before the run, the account at the address of the queue holds its code.
    (installed : HoldsCode queue.entry.address queue.code (.ofBlock (blockStart chain.state)))
    -- The request `record` waits with `position` requests ahead of it.
    (queued : (queuedRecords queue.record
      (storageOf (.ofBlock (blockStart chain.state)) queue.entry.address))[position]? =
        some record)
    -- The run reaches the block of its turn.
    (enough : position / queue.maxPerBlock < blocks.length) :
    -- The run splits at the block of the turn, whose index is the position over the cap.
    ∃ earlier fork block later mid hashes output,
      blocks = earlier ++ ⟨fork, block⟩ :: later ∧ earlier.length = position / queue.maxPerBlock ∧
      -- The blocks before it run the chain to `mid`, which gives the recent hashes.
      ChainRunTo chain earlier mid ∧ recentHashes mid.recent = .ok hashes ∧
      -- The body of that block runs from the state of `mid` to `output`.
      applyBody mid.config (blockEnvironment mid.config hashes block.header) block
        (blockStart mid.state) = .ok output ∧
      -- Its requests hold a request list of the queue with the record after `front`.
      ∃ front back, ByteArray.mk #[queue.type.toByte] ++ (front ++ record ++ back) ∈
          output.requests ∧
        -- `front` joins the requests ahead of the record in that block.
        front = (((queuedRecords queue.record
          (storageOf (.ofBlock (blockStart chain.state)) queue.entry.address)).drop
            (position / queue.maxPerBlock * queue.maxPerBlock)).take
              (position % queue.maxPerBlock)).foldl (· ++ ·) .empty ∧
        -- They are the position modulo the cap, each of the size of the record.
        front.size = record.size * (position % queue.maxPerBlock) := by
  obtain ⟨D, size, facts⟩ : ∃ D size, QueueFacts queue D size := by
    rcases kind with rfl | rfl
    · exact ⟨_, _, facts_withdrawal⟩
    · exact ⟨_, _, facts_consolidation⟩
  obtain ⟨k, -, hk⟩ := List.mem_map.mp (List.mem_of_getElem? queued)
  have sized : record.size = size := hk ▸ facts.recordSize _ _
  rw [sized]
  exact chain_serves facts run allowed ⟨installed, List.prefix_refl _⟩ queued enough

end EthLib.Execution.Blocks.RequestQueue