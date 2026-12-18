module

public import EthLib.Engine.BuildPayload
public import EthLib.Engine.Proofs.NewPayload
public import EthLib.Execution.Proofs.Blocks.Transition
import EthLib.Execution.Proofs.Blocks.BodyGas
import EthLib.Execution.Proofs.Blocks.Unfold

/-!
# Proofs: the payload that the execution layer builds

A built block carries the fields of its attributes and passes the state transition of its chain.

Its value sums the priority fee of each of its transactions.

A build from the attributes of a forkchoice update is a build of a payload, at their fork.
-/

public section

namespace EthLib.Engine

open EthLib.Base
open EthLib.Execution.Blocks
open EthLib.Execution.Evm (BlockEnvironment)
open EthLib.Execution.Transactions (Transaction TransactionOutput checkInclusion
  processTransaction priorityFeeOf baseFeeOf)

variable {fork : Fork} {chain : BlockChain} {attributes : PayloadAttributes fork}
  {choices : BuildChoices} {transactions : List Transaction} {built : BuiltPayload fork}

/-- From Hegotá a build is aborted, since the rules of that fork are not specified here yet. -/
theorem buildPayload_eq_error_of_hegota_le (h : .hegota ≤ fork) :
    buildPayload chain attributes choices transactions =
      .error (.aborted (.forkNotYetSpecified fork)) := by
  simp [buildPayload, h, throw, throwThe, MonadExceptOf.throw, bind, Except.bind]

/-- A build that succeeds went through each of its steps. -/
private theorem buildPayload_spec
    -- The build succeeds with the payload `built`.
    (h : buildPayload chain attributes choices transactions = .ok built) :
    -- The fork is before Hegotá.
    ¬ .hegota ≤ fork ∧
      -- The build has a parent, the hash of the parent's header and the result of the body.
      ∃ parent parentHash result,
      -- The parent is the last recent block.
      chain.recent.getLast? = some parent ∧
      -- The fork is the active fork at the number after the parent and at the timestamp.
      chain.config.activeFork (parent.header.number + 1) attributes.timestamp.toNat = some fork ∧
      -- The header of the parent encodes, with the hash `parentHash`.
      parent.header.hash = .ok parentHash ∧
      -- The body runs on the header before it is filled, with the result `result`.
      runBody chain ⟨buildHeader chain.config parent parentHash attributes choices, transactions,
        [], attributes.withdrawals⟩ = .ok result ∧
      -- The block passes the checks of the chain, without the proof of work.
      checkBlock chain.config false chain.recent built.block = .ok () ∧
      -- The header of the block passes every check against what the body gave.
      firstFailure (outputChecks built.block.header result.output result.roots) = .ok () ∧
      -- The block holds the filled header, the transactions, no ommers and the withdrawals.
      built.block = ⟨fillHeader (buildHeader chain.config parent parentHash attributes choices)
        result.output result.roots, transactions, [], attributes.withdrawals⟩ ∧
      -- The state of the payload is the state after the body.
      built.postState = result.postState ∧
      -- The requests of the payload are those that the body gave.
      built.requests = result.output.requests ∧
      -- The value sums the priority fees of the receipts, at the base fee from London, else 0.
      built.blockValue = priorityFees
        (if h : .london ≤ fork then
          (buildHeader chain.config parent parentHash attributes choices).baseFeePerGas h
        else 0) transactions result.output.receipts ∧
      -- From Glamsterdam, the access list of the payload encodes the list the body recorded.
      ∀ hFork : .glamsterdam ≤ fork,
        Serialization.Rlp.Codec.encode result.output.body.accessListBuilder.build =
          .ok (built.blockAccessList hFork) := by
  have hH : ¬ .hegota ≤ fork := fun hc => by simp [buildPayload_eq_error_of_hegota_le hc] at h
  simp only [buildPayload, hH, reduceIte] at h
  split at h
  next parent hP =>
    split at h
    next hA =>
      simp only [bind_ok_iff] at h
      obtain ⟨-, -, parentHash, hHash, result, hR, u, hC, v, hF, list, hList, hEq⟩ := h
      simp only [pure, Except.pure, Except.ok.injEq] at hEq
      subst hEq
      have hHash' : parent.header.hash = .ok parentHash := by
        cases hp : parent.header.hash <;> simp_all [Except.mapError]
      refine ⟨hH, parent, parentHash, result, hP, hA, hHash', hR, hC, hF, rfl, rfl, rfl, rfl, ?_⟩
      intro hFork
      -- The encoding runs only from Glamsterdam, where the field holds its result.
      simp only [Since.sequence, hFork, dite_true] at hList
      cases hE : (Serialization.Rlp.Codec.encode
        result.output.body.accessListBuilder.build).mapError
          BlockError.encoding with
      | error e => simp [hE, Functor.map, Except.map] at hList
      | ok a =>
        simp only [hE, Functor.map, Except.map] at hList
        obtain rfl := Except.ok.inj hList
        cases hc : Serialization.Rlp.Codec.encode result.output.body.accessListBuilder.build <;>
          simp_all [Except.mapError]
    · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
  · simp [throw, throwThe, MonadExceptOf.throw] at h

/-- A built block passes the state transition of its chain, without the proof of work.

The state after it is the state that the build gives. -/
theorem stateTransition_of_buildPayload
    (h : buildPayload chain attributes choices transactions = .ok built) :
    stateTransition chain built.block false = .ok built.postState := by
  obtain ⟨-, parent, parentHash, result, -, hA, -, hR, hC, hF, hBlock, hState, -⟩ :=
    buildPayload_spec h
  rw [hState]
  rw [hBlock] at hC hF ⊢
  refine stateTransition_of_runBody ?_ hC (by rw [runBody_fillHeader]; exact hR) hF
  rw [show (fillHeader (buildHeader chain.config parent parentHash attributes choices)
      result.output result.roots).timestamp.toNat = attributes.timestamp.toNat from
    toNat_ofNat_timestamp attributes.timestamp]
  exact hA

/-- A built block carries fields of the attributes and of the builder's choices, and its parent. -/
theorem buildPayload_fields
    -- The build succeeds with the payload `built`.
    (h : buildPayload chain attributes choices transactions = .ok built) :
    -- The timestamp is that of the attributes.
    built.block.header.timestamp.toNat = attributes.timestamp.toNat ∧
      -- The RANDAO mix is that of the attributes.
      built.block.header.prevRandao = attributes.prevRandao ∧
      -- The withdrawals are those of the attributes.
      built.block.withdrawals = attributes.withdrawals ∧
      -- The parent beacon block root is that of the attributes.
      built.block.header.parentBeaconBlockRoot = attributes.parentBeaconBlockRoot ∧
      -- The slot number is that of the attributes.
      built.block.header.slotNumber = attributes.slotNumber ∧
      -- The fee recipient is the one that the builder chose.
      built.block.header.coinbase = choices.feeRecipient ∧
      -- The extra data is the one that the builder chose.
      built.block.header.extraData = choices.extraData ∧
      -- The transactions are those that the builder chose.
      built.block.transactions = transactions ∧
      -- The parent is the last recent block.
      ∃ parent, chain.recent.getLast? = some parent ∧
        -- The parent hash of the block is the hash of the parent's header.
        parent.header.hash = .ok built.block.header.parentHash ∧
        -- The number is one more than the parent's.
        built.block.header.number = parent.header.number + 1 ∧
        -- The gas limit is the one nearest the target within one step of the parent's limit.
        built.block.header.gasLimit = gasLimitToward
          -- The parent's limit is doubled at the first London block.
          (Execution.Fees.GasLimit.parentGasLimitForCheck parent.fork fork parent.header.gasLimit)
          (targetGasLimitOf attributes choices) := by
  obtain ⟨-, parent, parentHash, _, hP, -, hHash, -, -, -, hBlock, -, -⟩ := buildPayload_spec h
  rw [hBlock]
  exact ⟨toNat_ofNat_timestamp attributes.timestamp, rfl, rfl, rfl, rfl, rfl, rfl, rfl, parent,
    hP, hHash, rfl, rfl⟩

/-- From Pectra, the header of a built block commits to the requests that the build gives. -/
theorem requestsHash_of_buildPayload
    (h : buildPayload chain attributes choices transactions = .ok built)
    (hPectra : .pectra ≤ fork) :
    built.block.header.requestsHash hPectra = requestsHash built.requests := by
  obtain ⟨-, _, _, _, -, -, -, -, -, -, hBlock, -, hRequests, -⟩ := buildPayload_spec h
  rw [hBlock, hRequests]
  rfl

/-- From Glamsterdam, the header of a built block commits to the access list that the build gives.
-/
theorem blockAccessList_of_buildPayload
    (h : buildPayload chain attributes choices transactions = .ok built)
    (hFork : .glamsterdam ≤ fork) :
    built.block.header.blockAccessListHash hFork =
      Cryptography.Hash.Keccak.keccak256 (built.blockAccessList hFork) := by
  obtain ⟨-, _, _, result, -, -, -, hR, -, -, hBlock, -, -, -, hList⟩ := buildPayload_spec h
  obtain ⟨hashes, -, hApply, -⟩ := runBody_eq_ok.mp hR
  obtain ⟨value, hValue, hHash⟩ := applyBody_accessListHash hApply hFork
  -- The hash of the recorded list is the keccak of its encoding, which the build kept.
  simp only [BlockAccessList.hash, hList hFork, bind, Except.bind] at hHash
  have hValueEq : Cryptography.Hash.Keccak.keccak256 (built.blockAccessList hFork) = value :=
    Except.ok.inj hHash
  rw [hBlock]
  simp [fillHeader, hValue, hValueEq]

/-- A built block comes back from its payload form, with the requests and access list of the build.

The parent beacon block root and the slot are those of its header. -/
theorem toBlock_of_buildPayload (h : buildPayload chain attributes choices transactions = .ok built)
    (hParis : .paris ≤ fork) {p : ExecutionPayload fork}
    (hp : ExecutionPayload.ofBlock hParis built.block = some p) :
    p.toBlock built.block.header.parentBeaconBlockRoot (fun _ => built.requests)
      built.blockAccessList built.block.header.slotNumber = .ok built.block := by
  obtain ⟨-, parent, parentHash, result, -, -, -, hR, -, -, hBlock, -, -, -, hList⟩ :=
    buildPayload_spec h
  obtain ⟨-, -, -, hRoots⟩ := runBody_eq_ok.mp hR
  refine ExecutionPayload.toBlock_ofBlock hParis _ _ _ hp ?_ ?_ ?_ ?_
    (stateTransition_type_since_le (stateTransition_of_buildPayload h)) ?_ ?_
    (requestsHash_of_buildPayload h) ?_ (fun _ => rfl)
  -- The ommers and the fields that EIP-3675 fixes come from the header before the body ran.
  · rw [hBlock]
  · rw [hBlock]
    rfl
  · rw [hBlock]
    rfl
  · rw [hBlock]
    rfl
  -- The roots of the header are the roots that the body gave.
  · rw [hBlock]
    exact outputRoots_transactions hRoots
  · intro hf
    obtain ⟨r, hr, hw⟩ := outputRoots_withdrawals hf hRoots
    rw [hBlock]
    simp [fillHeader, hr, hw]
  -- The access list is the encoding of a list, and the header holds its hash.
  · intro hf
    rw [blockAccessList_of_buildPayload h hf]
    exact (ExecutionPayload.blockAccessListHashOf_eq_ok_iff _ _).mpr
      ⟨⟨_, Serialization.Rlp.Codec.decode_encode (hList hf)⟩, rfl⟩

/-! ## The value of a built block -/

/-- Differences of a list after a start value, with one value appended.

The new difference is that value minus the last of the list, or minus the start when it is empty. -/
private theorem zipWith_sub_append (c : List Nat) (start x : Nat) :
    List.zipWith (· - ·) (c ++ [x]) (start :: (c ++ [x])) =
      List.zipWith (· - ·) c (start :: c) ++ [x - (c.getLast?.getD start)] := by
  induction c generalizing start with
  | nil => rfl
  | cons a c ih =>
    simp only [List.cons_append, List.zipWith_cons_cons, ih a, List.cons.injEq, true_and]
    cases c <;> rfl

/-- A run of transactions with one more is the run of the others, then that one at its index. -/
private theorem applyTransactions_append {env : BlockEnvironment fork} {body : BodyState}
    {l : List Transaction} {tx : Transaction} :
    applyTransactions env body (l ++ [tx]) =
      applyTransactions env body l >>= fun before =>
        applyBodyTransaction env l.length before tx := by
  simp [applyTransactions_unfold, List.zipIdx_append, List.foldlM_append]

/-- A property of every list follows from the empty list and from adding one value at the end. -/
private theorem appendInduction {α : Type} {motive : List α → Prop} (nil : motive [])
    (append_singleton : ∀ l a, motive l → motive (l ++ [a])) (l : List α) : motive l := by
  rw [← List.reverse_reverse l]
  induction l.reverse with
  | nil => exact nil
  | cons a r ih =>
    rw [List.reverse_cons]
    exact append_singleton _ _ ih

/-- A run of transactions gives its priority fees from the run of each transaction. -/
private theorem applyTransactions_priorityFees {env : BlockEnvironment fork} {body : BodyState}
    -- The fork is before Hegotá.
    (hfork : fork < .hegota)
    -- A base fee, the transactions and the output of their run.
    (baseFee : Nat) {l : List Transaction} {output : BodyOutput fork}
    -- The transactions run from the body state `body`, with the output `output`.
    (h : applyTransactions env body l = .ok output) :
    -- The last receipt, if any, has the cumulative gas of the run.
    (output.receipts.map (·.2.cumulativeGasUsed)).getLast?.getD 0 = output.cumulativeGasUsed ∧
      -- There is one transaction output in `outs` for each transaction.
      ∃ outs : List TransactionOutput, outs.length = l.length ∧
        -- The priority fees of the run sum those of each transaction, at the gas its output used.
        priorityFees baseFee l output.receipts =
          (List.zipWith (fun tx out => priorityFeeOf baseFee out.gasUsed tx) l outs).sum ∧
        -- Each transaction has its output `out` in `outs`.
        ∀ i (hi : i < l.length), ∃ before included out, outs[i]? = some out ∧
          -- The transactions before it run with the output `before`.
          applyTransactions env body (l.take i) = .ok before ∧
          -- It passes the inclusion check on the gas and the state after them, giving `included`.
          checkInclusion env.chainId env before.gas (.ofBlock before.block) l[i] = .ok included ∧
          -- It runs on the state after them, with the output `out`.
          processTransaction env before.block included l[i] = .ok out := by
  induction l using appendInduction generalizing output with
  | nil =>
    simp only [applyTransactions_unfold, List.zipIdx_nil, List.foldlM_nil, pure, Except.pure,
      Except.ok.injEq] at h
    subst h
    exact ⟨rfl, [], rfl, rfl, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | append_singleton l tx ih =>
    rw [applyTransactions_append] at h
    obtain ⟨before, hBefore, hStep⟩ := bind_ok_iff.mp h
    obtain ⟨-, hStep⟩ := applyBodyTransaction_regular hStep (.inl hfork)
    obtain ⟨hLast, outs, hOuts, hSum, hRuns⟩ := ih hBefore
    have hLen := applyTransactions_receipts_length hBefore
    obtain ⟨txRun, rfl⟩ := applyTransaction_steps hStep
    refine ⟨by simp [cumulativeGasUsed_makeReceipt], outs ++ [txRun.out], by simp [hOuts], ?_, ?_⟩
    · have hUsed : (List.zipWith (· - ·) (before.receipts.map (·.2.cumulativeGasUsed))
          (0 :: before.receipts.map (·.2.cumulativeGasUsed))).length = l.length := by
        simp [hLen]
      simp only [priorityFees, List.map_append, List.map_cons, List.map_nil]
      rw [zipWith_sub_append, List.zipWith_append hUsed.symm,
        List.zipWith_append hOuts.symm, List.sum_append, List.sum_append]
      simp only [priorityFees] at hSum
      rw [hSum]
      simp only [cumulativeGasUsed_makeReceipt, hLast, Nat.add_sub_cancel_left,
        List.zipWith_cons_cons,
        List.zipWith_nil_left, List.sum_cons, List.sum_nil]
    · intro i hi
      simp only [List.length_append, List.length_cons, List.length_nil] at hi
      rcases Nat.lt_or_ge i l.length with hlt | hge
      · obtain ⟨b, inc, o, ho, hb, hinc, hproc⟩ := hRuns i hlt
        refine ⟨b, inc, o, by rw [List.getElem?_append_left (by omega)]; exact ho, ?_, ?_, ?_⟩
        · rw [List.take_append_of_le_length (by omega)]
          exact hb
        · rw [List.getElem_append_left hlt]
          exact hinc
        · rw [List.getElem_append_left hlt]
          exact hproc
      · have hi' : i = l.length := by omega
        subst hi'
        refine ⟨before, txRun.included, txRun.out, by simp [hOuts], by simpa using hBefore, ?_,
          ?_⟩
        · simpa using txRun.includedOk
        · simpa using txRun.outOk

/-- The value of a built block sums each transaction's priority fee, at the gas its run uses. -/
theorem blockValue_of_buildPayload
    -- The build succeeds with the payload `built`.
    (h : buildPayload chain attributes choices transactions = .ok built) :
    -- The run has the hashes `hashes`, the states `state` and `body`, and the outputs `outs`.
    ∃ hashes state body outs,
      -- The hashes are those of the blocks before the built block, from the recent blocks.
      recentHashes chain.recent = .ok hashes ∧
      -- The DAO transfer, on the state of the chain with no change yet, gives `state`.
      daoTransfer chain.config fork built.block.header.number ⟨chain.state, ∅, ∅, ∅, ∅⟩ =
        .ok state ∧
      startSystemCalls (blockEnvironment chain.config hashes built.block.header
          none chain.verifiers)
        built.block.header.parentHash (.init state) = .ok body ∧
      -- There is one transaction output in `outs` for each transaction.
      outs.length = transactions.length ∧
      -- The value sums each transaction's gas used times its price above the base fee of the block.
      built.blockValue = (List.zipWith (fun tx (out : TransactionOutput) =>
        priorityFeeOf (baseFeeOf (blockEnvironment chain.config hashes built.block.header
            none chain.verifiers))
          out.gasUsed tx) transactions outs).sum ∧
      -- Each transaction has its output `out` in `outs`.
      ∀ i (hi : i < transactions.length), ∃ before included out, outs[i]? = some out ∧
        -- The transactions before it run from `body` in the environment of the block.
        applyTransactions (blockEnvironment chain.config hashes built.block.header
            none chain.verifiers) body
          (transactions.take i) = .ok before ∧
        -- It passes the inclusion check on the gas and the state after them, giving `included`.
        checkInclusion chain.config.chainId
          (blockEnvironment chain.config hashes built.block.header none
              chain.verifiers) before.gas
          (.ofBlock before.block) transactions[i] = .ok included ∧
        -- It runs on the state after them, with the output `out`.
        processTransaction (blockEnvironment chain.config hashes built.block.header
            none chain.verifiers)
          before.block included transactions[i] = .ok out := by
  obtain ⟨-, parent, parentHash, result, -, -, -, hR, -, -, hBlock, -, -, hValue, -⟩ :=
    buildPayload_spec h
  obtain ⟨hashes, hHashes, hApply, -⟩ := runBody_eq_ok.mp hR
  obtain ⟨state, body, txs, hDao, hStart, hTxs, hReceipts⟩ := applyBody_receipts hApply
  rw [hBlock]
  -- A build runs only before Hegotá.
  have hfork : fork < .hegota := Nat.lt_of_not_le fun hle => by
    rw [buildPayload_eq_error_of_hegota_le hle] at h
    cases h
  obtain ⟨-, outs, hOuts, hSum, hRuns⟩ :=
    applyTransactions_priorityFees hfork (baseFeeOf (blockEnvironment chain.config hashes
      (buildHeader chain.config parent parentHash attributes choices))) hTxs
  refine ⟨hashes, state, body, outs, hHashes, hDao, hStart, hOuts, ?_, fun i hi => ?_⟩
  · rw [hValue, hReceipts]
    exact hSum
  · exact hRuns i hi

/-- `engine_newPayload` answers that a built block is valid, on the chain that it was built on. -/
theorem newPayloadOnChain_of_buildPayload {transition : TransitionConfiguration}
    -- The total difficulty, the version, the parameters, the checked block and the build.
    {totalDifficulty : Nat} {version : Nat} {params : Lean.Json}
    {checked : CheckedBlock version} {attributes : PayloadAttributes checked.fork}
    {built : BuiltPayload checked.fork}
    -- The parameters pass the checks of the method before execution, with the block `checked`.
    (hCheck : checkNewPayload chain.config version params = .ok (.ok checked))
    -- The build at the fork of that block succeeds with the payload `built`.
    (h : buildPayload chain attributes choices transactions = .ok built)
    -- The built block is the block of the parameters.
    (hBlock : built.block = checked.block)
    -- The last recent block passes the terminal block check, as one from Paris on always does.
    (hTerminal : ∀ parent, chain.recent.getLast? = some parent →
      passesTerminalCheck transition totalDifficulty parent = true) :
    -- The answer is valid, with no error and the block's own hash as the latest valid hash.
    newPayloadOnChain transition totalDifficulty chain version params =
      .ok
        { payloadStatus :=
            { status := .valid, latestValidHash := checked.block.header.hash.toOption }
          reason := none
          -- The block becomes the last recent block, with the state of the build after it.
          imported := some
            { block := { fork := checked.fork, header := checked.block.header, ommers := [] }
              postState := built.postState } } := by
  obtain ⟨-, -, -, -, -, -, -, -, parent, hP, hHash, -⟩ := buildPayload_fields h
  rw [hBlock] at hHash
  exact newPayloadOnChain_of_stateTransition_ok hCheck hP hHash (hTerminal parent hP)
    (hBlock ▸ stateTransition_of_buildPayload h)

/-- A build on a chain from decoded attributes is a build of a payload, at the fork it gives. -/
theorem buildPayload_of_buildPayloadOnChain {version : Nat}
    -- The decoded attributes, the transactions in payload form and the payload.
    {decoded : Σ f, PayloadAttributes f} {encoded : List ByteArray} {built : BuiltPayload fork}
    -- The build on the chain succeeds at `fork`, with the payload `built`.
    (h : buildPayloadOnChain chain version decoded choices encoded = .ok ⟨fork, built⟩) :
    -- The build has a parent, attributes at `fork` and decoded transactions.
    ∃ parent attributes transactions,
      -- The parent is the last recent block.
      chain.recent.getLast? = some parent ∧
      -- The attributes pass the checks of the update against the parent, and give `attributes`.
      checkAttributes chain.config version
        ⟨parent.header.parentHash, true, parent.header.number,
          parent.header.timestamp.toNat, none⟩ decoded = .ok ⟨fork, attributes⟩ ∧
      -- The transactions are those that decode from the payload form, at `fork`.
      decodeTransactions fork 0 encoded = .ok transactions ∧
      -- The build of a payload from them gives `built`.
      buildPayload chain attributes choices transactions = .ok built := by
  -- So every theorem on that build holds for the payload that it returns.
  unfold buildPayloadOnChain at h
  split at h
  · rename_i parent hParent
    obtain ⟨⟨f, a⟩, hA, h⟩ := bind_ok_iff.mp h
    obtain ⟨txs, hT, h⟩ := bind_ok_iff.mp h
    obtain ⟨b, hB, h⟩ := bind_ok_iff.mp h
    cases h
    exact ⟨parent, a, txs, hParent, mapError_ok_iff.mp hA, mapError_ok_iff.mp hT,
      mapError_ok_iff.mp hB⟩
  · simp [throw, throwThe, MonadExceptOf.throw] at h

/-! ## Each refusal of a build

Each refusal happens when its check fails and every earlier check passes.
-/

/-- A build on a chain with no recent block fails for a missing parent. -/
theorem buildPayload_eq_error_of_getLast?_eq_none (hh : ¬ .hegota ≤ fork)
    (hp : chain.recent.getLast? = none) :
    buildPayload chain attributes choices transactions = .error .noParent := by
  simp [buildPayload, hh, hp, throw, throwThe, MonadExceptOf.throw]

/-- A build whose timestamp and parent do not give its own fork fails for the wrong fork.

The error holds the active fork at the next number and the fork of the build. -/
theorem buildPayload_eq_error_of_activeFork_ne {parent : RecentBlock} (hh : ¬ .hegota ≤ fork)
    (hp : chain.recent.getLast? = some parent)
    (ha : chain.config.activeFork (parent.header.number + 1) attributes.timestamp.toNat
      ≠ some fork) :
    buildPayload chain attributes choices transactions =
      .error (.wrongFork (chain.config.activeFork (parent.header.number + 1)
        attributes.timestamp.toNat) fork) := by
  simp [buildPayload, hh, hp, ha, throw, throwThe, MonadExceptOf.throw, bind, Except.bind]

/-- A build whose parent gives an excess blob gas of `2^64` or more fails.

The error holds that excess, which no header can hold. -/
theorem buildPayload_eq_error_of_excessBlobGas_overflow {parent : RecentBlock}
    (hh : ¬ .hegota ≤ fork) (hp : chain.recent.getLast? = some parent)
    (ha : chain.config.activeFork (parent.header.number + 1) attributes.timestamp.toNat
      = some fork)
    (ho : 2 ^ 64 ≤ builtExcessBlobGas chain.config parent attributes) :
    buildPayload chain attributes choices transactions =
      .error (.excessBlobGasOverflow (builtExcessBlobGas chain.config parent attributes)) := by
  simp [buildPayload, hh, hp, ha, ensure, Nat.not_lt.mpr ho, bind, Except.bind]

/-- A build whose parent header does not encode fails with the error of that encoding. -/
theorem buildPayload_eq_error_of_hash_eq_error {parent : RecentBlock}
    -- An error of the RLP encoding.
    {error : Serialization.Rlp.RlpError}
    -- The fork is before Hegotá.
    (hh : ¬ .hegota ≤ fork)
    -- The parent is the last recent block.
    (hp : chain.recent.getLast? = some parent)
    -- The fork is the active fork at the number after the parent and at the timestamp.
    (ha : chain.config.activeFork (parent.header.number + 1) attributes.timestamp.toNat
      = some fork)
    -- The excess blob gas that the parent gives is less than `2^64`.
    (hb : builtExcessBlobGas chain.config parent attributes < 2 ^ 64)
    -- The header of the parent does not encode, with the error `error`.
    (hx : parent.header.hash = .error error) :
    -- The build fails with that encoding error.
    buildPayload chain attributes choices transactions = .error (.encoding error) := by
  simp [buildPayload, hh, hp, ha, ensure, hb, hx, bind, Except.bind, Except.mapError]

/-- A build whose body does not run fails with the error of that run. -/
theorem buildPayload_eq_error_of_runBody_eq_error {parent : RecentBlock} {parentHash : Hash32}
    -- An error of a block.
    {error : BlockError}
    -- The fork is before Hegotá.
    (hh : ¬ .hegota ≤ fork)
    -- The parent is the last recent block.
    (hp : chain.recent.getLast? = some parent)
    -- The fork is the active fork at the number after the parent and at the timestamp.
    (ha : chain.config.activeFork (parent.header.number + 1) attributes.timestamp.toNat
      = some fork)
    -- The excess blob gas that the parent gives is less than `2^64`.
    (hb : builtExcessBlobGas chain.config parent attributes < 2 ^ 64)
    -- The header of the parent encodes, with the hash `parentHash`.
    (hx : parent.header.hash = .ok parentHash)
    -- The body fails on the header before it is filled, with the error `error`.
    (hr : runBody chain ⟨buildHeader chain.config parent parentHash attributes choices,
      transactions, [], attributes.withdrawals⟩ = .error error) :
    -- The build fails with that error.
    buildPayload chain attributes choices transactions = .error error := by
  simp [buildPayload, hh, hp, ha, ensure, hb, hx, hr, bind, Except.bind, Except.mapError]

/-- A build whose block fails the checks of its chain fails with the error of those checks. -/
theorem buildPayload_eq_error_of_checkBlock_eq_error {parent : RecentBlock} {parentHash : Hash32}
    -- The result of a body and an error of a block.
    {result : BodyResult fork} {error : BlockError}
    -- The fork is before Hegotá.
    (hh : ¬ .hegota ≤ fork)
    -- The parent is the last recent block.
    (hp : chain.recent.getLast? = some parent)
    -- The fork is the active fork at the number after the parent and at the timestamp.
    (ha : chain.config.activeFork (parent.header.number + 1) attributes.timestamp.toNat
      = some fork)
    -- The excess blob gas that the parent gives is less than `2^64`.
    (hb : builtExcessBlobGas chain.config parent attributes < 2 ^ 64)
    -- The header of the parent encodes, with the hash `parentHash`.
    (hx : parent.header.hash = .ok parentHash)
    -- The body runs on the header before it is filled, with the result `result`.
    (hr : runBody chain ⟨buildHeader chain.config parent parentHash attributes choices,
      transactions, [], attributes.withdrawals⟩ = .ok result)
    -- The block with the filled header fails the checks of the chain, with the error `error`.
    (hc : checkBlock chain.config false chain.recent
      ⟨fillHeader (buildHeader chain.config parent parentHash attributes choices) result.output
        result.roots, transactions, [], attributes.withdrawals⟩ = .error error) :
    -- The build fails with that error.
    buildPayload chain attributes choices transactions = .error error := by
  simp [buildPayload, hh, hp, ha, ensure, hb, hx, hr, hc, bind, Except.bind, Except.mapError]

/-- A build whose filled header disagrees with its body's result fails with the first such error. -/
theorem buildPayload_eq_error_of_outputChecks_eq_error {parent : RecentBlock} {parentHash : Hash32}
    -- The result of a body and an error of a block.
    {result : BodyResult fork} {error : BlockError}
    -- The fork is before Hegotá.
    (hh : ¬ .hegota ≤ fork)
    -- The parent is the last recent block.
    (hp : chain.recent.getLast? = some parent)
    -- The fork is the active fork at the number after the parent and at the timestamp.
    (ha : chain.config.activeFork (parent.header.number + 1) attributes.timestamp.toNat
      = some fork)
    -- The excess blob gas that the parent gives is less than `2^64`.
    (hb : builtExcessBlobGas chain.config parent attributes < 2 ^ 64)
    -- The header of the parent encodes, with the hash `parentHash`.
    (hx : parent.header.hash = .ok parentHash)
    -- The body runs on the header before it is filled, with the result `result`.
    (hr : runBody chain ⟨buildHeader chain.config parent parentHash attributes choices,
      transactions, [], attributes.withdrawals⟩ = .ok result)
    -- The block with the filled header passes the checks of the chain, without the proof of work.
    (hc : checkBlock chain.config false chain.recent
      ⟨fillHeader (buildHeader chain.config parent parentHash attributes choices) result.output
        result.roots, transactions, [], attributes.withdrawals⟩ = .ok ())
    -- The first check of the filled header against the body that fails gives `error`.
    (hf : firstFailure (outputChecks
      (fillHeader (buildHeader chain.config parent parentHash attributes choices) result.output
        result.roots) result.output result.roots) = .error error) :
    -- The build fails with that error.
    buildPayload chain attributes choices transactions = .error error := by
  -- After a body that runs, only a blob gas used of 2^64 or more makes the filled header disagree.
  simp [buildPayload, hh, hp, ha, ensure, hb, hx, hr, hc, hf, bind, Except.bind, Except.mapError]

/-- A build on a chain with no recent block fails for a missing parent, with no head to apply. -/
theorem buildPayloadOnChain_eq_error_of_getLast?_eq_none {version : Nat}
    {decoded : Σ f, PayloadAttributes f} {encoded : List ByteArray}
    (hp : chain.recent.getLast? = none) :
    buildPayloadOnChain chain version decoded choices encoded = .error (.block .noParent) := by
  simp [buildPayloadOnChain, hp, throw, throwThe, MonadExceptOf.throw]

/-- Attributes that fail the checks of the update fail a build on a chain, with that error. -/
theorem buildPayloadOnChain_eq_error_of_checkAttributes_eq_error {version : Nat}
    {decoded : Σ f, PayloadAttributes f} {encoded : List ByteArray} {parent : RecentBlock}
    {error : EngineError} (hp : chain.recent.getLast? = some parent)
    (ha : checkAttributes chain.config version
      ⟨parent.header.parentHash, true, parent.header.number,
        parent.header.timestamp.toNat, none⟩ decoded = .error error) :
    buildPayloadOnChain chain version decoded choices encoded = .error (.attributes error) := by
  simp [buildPayloadOnChain, hp, ha, bind, Except.bind, Except.mapError]

/-- A transaction that does not decode at the fork of the attributes fails with that error. -/
theorem buildPayloadOnChain_eq_error_of_decodeTransactions_eq_error {version : Nat}
    -- The decoded attributes, the transactions in payload form, the parent and the error.
    {decoded : Σ f, PayloadAttributes f} {encoded : List ByteArray} {parent : RecentBlock}
    {error : PayloadError}
    -- The parent is the last recent block.
    (hp : chain.recent.getLast? = some parent)
    -- The attributes pass the checks of the update against the parent, and give `attributes`.
    (ha : checkAttributes chain.config version
      ⟨parent.header.parentHash, true, parent.header.number,
        parent.header.timestamp.toNat, none⟩ decoded = .ok ⟨fork, attributes⟩)
    -- The transactions in payload form do not decode at `fork`, with the error `error`.
    (ht : decodeTransactions fork 0 encoded = .error error) :
    -- The build on the chain fails with that error of a transaction.
    buildPayloadOnChain chain version decoded choices encoded = .error (.transaction error) := by
  simp [buildPayloadOnChain, hp, ha, ht, bind, Except.bind, Except.mapError]

/-- A build on a chain whose own build fails gives the error of that build. -/
theorem buildPayloadOnChain_eq_error_of_buildPayload_eq_error {version : Nat}
    -- The decoded attributes, the transactions in payload form, the parent and the error.
    {decoded : Σ f, PayloadAttributes f} {encoded : List ByteArray} {parent : RecentBlock}
    {error : BlockError}
    -- The parent is the last recent block.
    (hp : chain.recent.getLast? = some parent)
    -- The attributes pass the checks of the update against the parent, and give `attributes`.
    (ha : checkAttributes chain.config version
      ⟨parent.header.parentHash, true, parent.header.number,
        parent.header.timestamp.toNat, none⟩ decoded = .ok ⟨fork, attributes⟩)
    -- The transactions in payload form decode at `fork` as `transactions`.
    (ht : decodeTransactions fork 0 encoded = .ok transactions)
    -- The build of a payload from them fails with the error `error`.
    (hb : buildPayload chain attributes choices transactions = .error error) :
    -- The build on the chain fails with that error of its block.
    buildPayloadOnChain chain version decoded choices encoded = .error (.block error) := by
  simp [buildPayloadOnChain, hp, ha, ht, hb, bind, Except.bind, Except.mapError]

end EthLib.Engine
