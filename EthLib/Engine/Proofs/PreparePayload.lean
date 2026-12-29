module

public import EthLib.Base.Except
public import EthLib.Base.Proofs.MapM
public import EthLib.Consensus.Proofs.Builders
public import EthLib.Consensus.Proofs.HonestBuilder
public import EthLib.Consensus.Proofs.Mutators
public import EthLib.Consensus.Proofs.Transition.Block
public import EthLib.Consensus.Proofs.Transition.PayloadInputs
public import EthLib.Consensus.Transition.Upgrade
public import EthLib.Engine.PreparePayload
import EthLib.Consensus.Proofs.Transition.BlockRoots
import EthLib.Consensus.Proofs.Transition.Upgrade

/-!
# Proofs: the forkchoice update of a proposer

The terminal block search finds a block that reaches the terminal total difficulty.

The forkchoice update of a proposer is given field by field, before and from Gloas.

A block whose payload follows that update passes the checks of its parent, mix and time.

From Gloas, a bid built from such a payload passes the checks of its parent hash and parent root.

It passes the check of its mix too.

A payload with the attributes' time, slot number and withdrawals fits the state after its block.
-/

@[expose] public section

namespace EthLib.Engine

open EthLib.Base
open EthLib.Consensus
open Serialization.Ssz.SszType

variable {preset : Preset} {fork : Fork} {config : Config}

/-! ## The terminal block of proof of work -/

/-- A block that the search finds is in the blocks it read, and is a valid terminal block.

It reaches the terminal total difficulty.

Its parent is the zero hash, or a block of the chain whose total difficulty is below it. -/
theorem getPowBlockAtTerminalTotalDifficulty_go_eq_ok_some {powChain rest : List PowBlock}
    {block : PowBlock}
    (found : getPowBlockAtTerminalTotalDifficulty.go config powChain rest = .ok (some block)) :
    block ∈ rest ∧ config.TERMINAL_TOTAL_DIFFICULTY ≤ block.totalDifficulty ∧
      (block.parentHash = ZERO_HASH ∨
        ∃ parent, findPowBlock powChain block.parentHash = some parent ∧
        isValidTerminalPowBlock config block parent = true) := by
  induction rest with
  | nil => simp [getPowBlockAtTerminalTotalDifficulty.go] at found
  | cons head tail step =>
    unfold getPowBlockAtTerminalTotalDifficulty.go at found
    split at found
    · rename_i reached
      split at found
      · rename_i genesis
        cases found
        exact ⟨List.mem_cons_self, reached, .inl genesis⟩
      · split at found
        · cases found
        · rename_i parent known
          split at found
          · rename_i valid
            cases found
            exact ⟨List.mem_cons_self, reached, .inr ⟨parent, known, valid⟩⟩
          · obtain ⟨mem, rest⟩ := step found
            exact ⟨List.mem_cons_of_mem _ mem, rest⟩
    · obtain ⟨mem, rest⟩ := step found
      exact ⟨List.mem_cons_of_mem _ mem, rest⟩

/-- The search finds no block when each block of the chain that reaches the difficulty fails.

Such a block names a parent other than the zero hash, and the chain holds that parent.

That parent reaches the difficulty too.

The search finds no block only then. -/
theorem getPowBlockAtTerminalTotalDifficulty_go_eq_ok_none_iff {powChain rest : List PowBlock} :
    getPowBlockAtTerminalTotalDifficulty.go config powChain rest = .ok none ↔
      ∀ block ∈ rest, config.TERMINAL_TOTAL_DIFFICULTY ≤ block.totalDifficulty →
        block.parentHash ≠ ZERO_HASH ∧
          ∃ parent, findPowBlock powChain block.parentHash = some parent ∧
          config.TERMINAL_TOTAL_DIFFICULTY ≤ parent.totalDifficulty := by
  induction rest with
  | nil => simp [getPowBlockAtTerminalTotalDifficulty.go]
  | cons head tail step =>
    unfold getPowBlockAtTerminalTotalDifficulty.go
    simp only [List.mem_cons, forall_eq_or_imp]
    split
    · rename_i reached
      split
      · rename_i genesis
        simp [reached, genesis]
      · rename_i notGenesis
        split
        · rename_i unknown
          simp [reached, unknown]
        · rename_i parent known
          split
          · rename_i valid
            simp only [isValidTerminalPowBlock, Bool.and_eq_true, decide_eq_true_eq] at valid
            constructor
            · intro same
              cases same
            · rintro ⟨first, -⟩
              obtain ⟨-, other, otherKnown, otherReached⟩ := first reached
              rw [known] at otherKnown
              cases otherKnown
              exact absurd otherReached (BitVec.not_le.mpr valid.2)
          · rename_i invalid
            simp only [isValidTerminalPowBlock, reached, decide_true, Bool.true_and,
              decide_eq_true_eq, BitVec.not_lt] at invalid
            rw [step]
            simp [notGenesis, known, invalid, reached]
    · rename_i below
      rw [step]
      simp [below]

/-- The search fails only on a block that reaches the difficulty and whose parent is unknown.

That block names a parent other than the zero hash, and the error names that parent. -/
theorem getPowBlockAtTerminalTotalDifficulty_go_eq_error {powChain rest : List PowBlock}
    {error : ProposerError}
    (failed : getPowBlockAtTerminalTotalDifficulty.go config powChain rest = .error error) :
    ∃ block ∈ rest, config.TERMINAL_TOTAL_DIFFICULTY ≤ block.totalDifficulty ∧
      block.parentHash ≠ ZERO_HASH ∧ findPowBlock powChain block.parentHash = none ∧
      error = .unknownPowBlock block.parentHash := by
  induction rest with
  | nil => simp [getPowBlockAtTerminalTotalDifficulty.go] at failed
  | cons head tail step =>
    unfold getPowBlockAtTerminalTotalDifficulty.go at failed
    split at failed
    · rename_i reached
      split at failed
      · cases failed
      · rename_i notGenesis
        split at failed
        · rename_i unknown
          cases failed
          exact ⟨head, List.mem_cons_self, reached, notGenesis, unknown, rfl⟩
        · split at failed
          · cases failed
          · obtain ⟨block, mem, rest⟩ := step failed
            exact ⟨block, List.mem_cons_of_mem _ mem, rest⟩
    · obtain ⟨block, mem, rest⟩ := step failed
      exact ⟨block, List.mem_cons_of_mem _ mem, rest⟩

/-- A configured terminal block hash names the block of the chain with that hash, if any. -/
theorem getTerminalPowBlock_of_ne {powChain : List PowBlock}
    (configured : config.TERMINAL_BLOCK_HASH ≠ EMPTY_BLOCK_HASH) :
    getTerminalPowBlock config powChain =
      .ok (findPowBlock powChain config.TERMINAL_BLOCK_HASH) := by
  simp [getTerminalPowBlock, configured]

/-- The block of a chain with a hash has that hash, and is in the chain. -/
theorem findPowBlock_eq_some {powChain : List PowBlock} {hash : Hash32} {block : PowBlock}
    (found : findPowBlock powChain hash = some block) :
    block ∈ powChain ∧ block.blockHash = hash := by
  unfold findPowBlock at found
  exact ⟨List.mem_of_find?_eq_some found, by simpa using List.find?_some found⟩

/-- In a chain whose hashes differ, a block of the chain is the block with its hash. -/
theorem findPowBlock_of_mem {powChain : List PowBlock} {block : PowBlock}
    (distinct : (powChain.map (·.blockHash)).Nodup) (mem : block ∈ powChain) :
    findPowBlock powChain block.blockHash = some block := by
  unfold findPowBlock
  induction powChain with
  | nil => simp at mem
  | cons head tail step =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at distinct
    rcases List.mem_cons.mp mem with rfl | later
    · simp
    · have other : head.blockHash ≠ block.blockHash := fun same => distinct.1 block later same.symm
      simp [other, step distinct.2 later]

/-! ## The forkchoice update -/

/-- Once the merge is complete, and always from Capella, the head is the latest payload hash. -/
theorem payloadHeadBlockHash_of_merged {state : BeaconState preset fork}
    {bellatrix : .bellatrix ≤ fork ∧ fork < .glamsterdam} {powChain : List PowBlock}
    (merged : .shapella ≤ fork ∨ isMergeTransitionComplete state bellatrix = true) :
    payloadHeadBlockHash config state bellatrix powChain =
      .ok (some (state.latestExecutionPayloadHeader bellatrix).blockHash) := by
  simp [payloadHeadBlockHash, merged]

/-- Before the merge, a configured terminal block hash that is not yet active asks for nothing. -/
theorem payloadHeadBlockHash_of_inactive {state : BeaconState preset fork}
    {bellatrix : .bellatrix ≤ fork ∧ fork < .glamsterdam} {powChain : List PowBlock}
    (premerge : ¬ (.shapella ≤ fork ∨ isMergeTransitionComplete state bellatrix = true))
    (configured : config.TERMINAL_BLOCK_HASH ≠ EMPTY_BLOCK_HASH)
    (early : getCurrentEpoch state < config.TERMINAL_BLOCK_HASH_ACTIVATION_EPOCH) :
    payloadHeadBlockHash config state bellatrix powChain = .ok none := by
  simp [payloadHeadBlockHash, premerge, configured, early]

/-- Otherwise, before the merge, the head is the hash of the terminal block of proof of work. -/
theorem payloadHeadBlockHash_of_premerge {state : BeaconState preset fork}
    {bellatrix : .bellatrix ≤ fork ∧ fork < .glamsterdam} {powChain : List PowBlock}
    (premerge : ¬ (.shapella ≤ fork ∨ isMergeTransitionComplete state bellatrix = true))
    (active : ¬ (config.TERMINAL_BLOCK_HASH ≠ EMPTY_BLOCK_HASH ∧
      getCurrentEpoch state < config.TERMINAL_BLOCK_HASH_ACTIVATION_EPOCH)) :
    payloadHeadBlockHash config state bellatrix powChain =
      (getTerminalPowBlock config powChain).map (·.map (·.blockHash)) := by
  simp only [payloadHeadBlockHash, premerge, active, ↓reduceIte]

/-- The withdrawals of the attributes are those the state expects, from Capella. -/
theorem payloadAttributesWithdrawals_spec {state : BeaconState preset fork}
    {withdrawals : Since .shapella fork (List Execution.Blocks.Withdrawal)}
    (computed : payloadAttributesWithdrawals state = .ok withdrawals) (capella : .shapella ≤ fork) :
    ∃ expected, getExpectedWithdrawals state capella = .ok expected ∧
      withdrawals capella = expected.withdrawals.toList.map executionWithdrawal := by
  simp only [payloadAttributesWithdrawals, capella, ↓reduceDIte] at computed
  obtain ⟨expected, found, built⟩ := bind_ok_iff.mp computed
  obtain rfl := Except.ok.inj built
  exact ⟨expected, mapError_ok_iff.mp found, rfl⟩

/-- The parent root of the attributes is the root of the latest block header, from Deneb. -/
theorem payloadAttributesParentRoot_spec {state : BeaconState preset fork}
    {root : Since .dencun fork Hash32}
    (computed : payloadAttributesParentRoot state = .ok root) (deneb : .dencun ≤ fork) :
    hashTreeRoot state.latestBlockHeader = .ok (root deneb) := by
  simp only [payloadAttributesParentRoot, deneb, ↓reduceDIte] at computed
  obtain ⟨value, hashed, built⟩ := bind_ok_iff.mp computed
  obtain rfl := Except.ok.inj built
  exact mapError_ok_iff.mp hashed

/-- The forkchoice update of a proposer, from what it is built of. -/
theorem prepareExecutionPayload_eq_ok_some {state : BeaconState preset fork}
    -- The fork is Bellatrix or later, and before Gloas.
    {bellatrix : .bellatrix ≤ fork ∧ fork < .glamsterdam}
    -- The given hashes and fee recipient, the blocks of proof of work, and the update built.
    {safe finalized : Hash32} {feeRecipient : ExecutionAddress} {powChain : List PowBlock}
    {update : ForkchoiceState} {attributes : PayloadAttributes fork}
    -- The proposer asks for the update `update`, with the attributes `attributes`.
    (prepared :
      prepareExecutionPayload config state bellatrix safe finalized feeRecipient powChain =
        .ok (some (update, attributes))) :
    -- The head of the update is the head that the rules of the proposer give.
    payloadHeadBlockHash config state bellatrix powChain = .ok (some update.headBlockHash) ∧
      -- The safe block is the one given.
      update.safeBlockHash = safe ∧
      -- The finalized block is the one given.
      update.finalizedBlockHash = finalized ∧
      -- The timestamp is the time of the slot of the state.
      computeTimeAtSlot config state.genesisTime state.slot = .ok attributes.timestamp ∧
      -- The RANDAO mix is that of the current epoch of the state.
      getRandaoMix state (getCurrentEpoch state) = .ok attributes.prevRandao ∧
      -- The fee recipient is the one given.
      attributes.suggestedFeeRecipient = feeRecipient ∧
      -- From Capella, the following holds for some withdrawals `expected`.
      (∀ capella : .shapella ≤ fork, ∃ expected,
        -- The state expects the withdrawals `expected`.
        getExpectedWithdrawals state capella = .ok expected ∧
        -- The withdrawals of the attributes are those, as the execution layer reads them.
        attributes.withdrawals capella = expected.withdrawals.toList.map executionWithdrawal) ∧
      -- From Deneb, the parent root is the root of the latest block header of the state.
      (∀ deneb : .dencun ≤ fork,
        hashTreeRoot state.latestBlockHeader = .ok (attributes.parentBeaconBlockRoot deneb)) := by
  unfold prepareExecutionPayload at prepared
  obtain ⟨head, headed, built⟩ := bind_ok_iff.mp prepared
  cases head with
  | none => simp [pure, Except.pure] at built
  | some head =>
    simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq, Option.some.injEq,
      Prod.mk.injEq] at built
    obtain ⟨timestamp, timed, mix, mixed, withdrawals, withdrawn, root, rooted, rfl, rfl⟩ := built
    exact ⟨headed, rfl, rfl, mapError_ok_iff.mp timed, mapError_ok_iff.mp mixed, rfl,
      payloadAttributesWithdrawals_spec withdrawn, payloadAttributesParentRoot_spec rooted⟩

/-- Once the merge is complete, the update names the latest payload from before the empty slots.
-/
theorem headBlockHash_of_prepareExecutionPayload
    -- The fork has payloads in the block body.
    {range : .bellatrix ≤ fork ∧ fork < .glamsterdam}
    {checks : SignatureChecks} {post state : BeaconState preset fork} {slot : Slot}
    -- The fork is Capella or later, or the merge is complete in the state of the head.
    (merged : .shapella ≤ fork ∨ isMergeTransitionComplete post range = true)
    -- The proposer advances the state of the head to the slot of the proposal.
    (advanced : processSlots config checks post slot = .ok state)
    {safe final : Hash32} {feeRecipient : ExecutionAddress} {powChain : List PowBlock}
    {update : ForkchoiceState} {attributes : PayloadAttributes fork}
    -- The proposer prepares the update on that state.
    (prepared : prepareExecutionPayload config state range safe final feeRecipient powChain =
      .ok (some (update, attributes))) :
    -- The head is the latest execution block of the original state.
    update.headBlockHash = (post.latestExecutionPayloadHeader range).blockHash := by
  have headed := (prepareExecutionPayload_eq_ok_some prepared).1
  have kept := processSlots_latestExecutionPayloadHeader advanced
  -- The slots keep the header, so the merge is complete in the state of the proposer too.
  have merged' : .shapella ≤ fork ∨ isMergeTransitionComplete state range = true := by
    simpa only [isMergeTransitionComplete, kept] using merged
  rw [payloadHeadBlockHash_of_merged merged', Except.ok.injEq, Option.some.injEq, kept] at headed
  exact headed.symm

/-- The proposer asks for no update exactly when its rules give no head. -/
theorem prepareExecutionPayload_eq_ok_none_iff {state : BeaconState preset fork}
    {bellatrix : .bellatrix ≤ fork ∧ fork < .glamsterdam} {safe finalized : Hash32}
    {feeRecipient : ExecutionAddress} {powChain : List PowBlock} :
    prepareExecutionPayload config state bellatrix safe finalized feeRecipient powChain =
        .ok none ↔
      payloadHeadBlockHash config state bellatrix powChain = .ok none := by
  constructor
  · intro prepared
    obtain ⟨head, headed, built⟩ := bind_ok_iff.mp prepared
    cases head with
    | none => exact headed
    | some head =>
      simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq, reduceCtorEq, and_false,
        exists_false] at built
  · intro headed
    simp [prepareExecutionPayload, headed, bind, Except.bind, pure, Except.pure]

/-! ## The first payload, in the fork choice -/

/-- Before the merge, a block on a configured terminal block hash passes the merge check. -/
theorem validateMergeBlock_of_payloadHeadBlockHash_of_configured {state : BeaconState preset fork}
    -- The fork is Bellatrix or later, and before Gloas.
    {bellatrix : .bellatrix ≤ fork ∧ fork < .glamsterdam}
    -- The blocks of proof of work, the head, the block, and a lookup of blocks by hash.
    {powChain : List PowBlock}
    {head : Hash32} {block : BeaconBlock preset fork} {powBlock : Hash32 → Option PowBlock}
    -- A terminal block hash is configured: it is not the empty hash.
    (configured : config.TERMINAL_BLOCK_HASH ≠ EMPTY_BLOCK_HASH)
    -- The fork is before Capella, and the state has not passed the merge.
    (premerge : ¬ (.shapella ≤ fork ∨ isMergeTransitionComplete state bellatrix = true))
    -- The rules of the proposer give the head `head`.
    (headed : payloadHeadBlockHash config state bellatrix powChain = .ok (some head))
    -- The block is of the slot of the state.
    (slot : block.slot = state.slot)
    -- Its payload names the head as its parent.
    (parent : (block.body.executionPayload bellatrix).parentHash = head) :
    -- The merge check passes, with any lookup of blocks of proof of work.
    validateMergeBlock config powBlock block bellatrix = .ok () := by
  by_cases early : getCurrentEpoch state < config.TERMINAL_BLOCK_HASH_ACTIVATION_EPOCH
  · rw [payloadHeadBlockHash_of_inactive premerge configured early] at headed
    cases headed
  rw [payloadHeadBlockHash_of_premerge premerge (fun both => early both.2),
    getTerminalPowBlock_of_ne configured] at headed
  simp only [Except.map, Except.ok.injEq, Option.map_eq_some_iff] at headed
  obtain ⟨terminal, found, rfl⟩ := headed
  have named := (findPowBlock_eq_some found).2
  unfold validateMergeBlock
  have nonzero : config.TERMINAL_BLOCK_HASH ≠ Vector.replicate 32 0 := configured
  simp only [nonzero, ne_eq, not_false_eq_true, ↓reduceIte, parent, named]
  rw [slot]
  simp [getCurrentEpoch] at early
  simp [UInt64.not_lt.mpr early, pure, Except.pure]

/-- Before the merge, a block on the head of the terminal total difficulty passes the merge check.
-/
theorem validateMergeBlock_of_payloadHeadBlockHash_of_difficulty {state : BeaconState preset fork}
    -- The fork is Bellatrix or later, and before Gloas.
    {bellatrix : .bellatrix ≤ fork ∧ fork < .glamsterdam}
    -- The blocks of proof of work that the proposer read, the head, and the block.
    {powChain : List PowBlock}
    {head : Hash32} {block : BeaconBlock preset fork}
    -- No terminal block hash is configured: it is the empty hash.
    (unset : config.TERMINAL_BLOCK_HASH = EMPTY_BLOCK_HASH)
    -- The fork is before Capella, and the state has not passed the merge.
    (premerge : ¬ (.shapella ≤ fork ∨ isMergeTransitionComplete state bellatrix = true))
    -- The rules of the proposer give the head `head`.
    (headed : payloadHeadBlockHash config state bellatrix powChain = .ok (some head))
    -- The hashes of the blocks of proof of work differ.
    (distinct : (powChain.map (·.blockHash)).Nodup)
    -- The payload of the block names the head as its parent.
    (parent : (block.body.executionPayload bellatrix).parentHash = head) :
    -- The merge check passes, when it finds the blocks of proof of work in that chain.
    validateMergeBlock config (findPowBlock powChain) block bellatrix = .ok () := by
  rw [payloadHeadBlockHash_of_premerge premerge (fun both => both.1 unset)] at headed
  simp only [getTerminalPowBlock, unset, ne_eq, not_true_eq_false, ↓reduceIte,
    getPowBlockAtTerminalTotalDifficulty] at headed
  cases searched : getPowBlockAtTerminalTotalDifficulty.go config powChain powChain with
  | error e => simp [searched, Except.map] at headed
  | ok found =>
    simp only [searched, Except.map, Except.ok.injEq, Option.map_eq_some_iff] at headed
    obtain ⟨terminal, rfl, rfl⟩ := headed
    obtain ⟨mem, reached, genesisOrParent⟩ :=
      getPowBlockAtTerminalTotalDifficulty_go_eq_ok_some searched
    unfold validateMergeBlock
    have zero : ¬ config.TERMINAL_BLOCK_HASH ≠ Vector.replicate 32 0 := fun ne => ne unset
    simp only [zero, ↓reduceIte, parent, findPowBlock_of_mem distinct mem]
    by_cases genesis : terminal.parentHash = ZERO_HASH
    -- A terminal block at the genesis of its chain needs only the terminal total difficulty.
    · simp [genesis, reached, pure, Except.pure]
    -- Any other terminal block has its parent in the chain.
    · obtain ⟨before, known, valid⟩ := genesisOrParent.resolve_left genesis
      simp [genesis, known, valid, pure, Except.pure]

/-! ## The payload, in the transition -/

/-- A payload on the update of a proposer passes the checks of its parent, mix and time. -/
theorem processExecutionPayload_eq_error_of_prepareExecutionPayload
    -- The state of the proposer, and the state that checks the payload.
    {state checked : BeaconState preset fork}
    -- The fork is Bellatrix or later, and before Gloas.
    {bellatrix : .bellatrix ≤ fork ∧ fork < .glamsterdam}
    -- The given hashes and fee recipient, the blocks of proof of work, and the update built.
    {safe finalized : Hash32} {feeRecipient : ExecutionAddress} {powChain : List PowBlock}
    {update : ForkchoiceState} {attributes : PayloadAttributes fork}
    -- The execution engine, the body of the block, and the error.
    {engine : ExecutionEngine preset fork} {body : BeaconBlockBody preset fork}
    {error : TransitionError}
    -- The proposer asks for the update `update`, with the attributes `attributes`.
    (prepared :
      prepareExecutionPayload config state bellatrix safe finalized feeRecipient powChain =
        .ok (some (update, attributes)))
    -- The two states have the same slot.
    (slot : checked.slot = state.slot)
    -- They have the same genesis time.
    (genesisTime : checked.genesisTime = state.genesisTime)
    -- They have the same RANDAO mixes.
    (randaoMixes : checked.randaoMixes = state.randaoMixes)
    -- They have the same latest payload header.
    (latest : checked.latestExecutionPayloadHeader = state.latestExecutionPayloadHeader)
    -- The payload names the head of the update as its parent.
    (parent : (body.executionPayload bellatrix).parentHash = update.headBlockHash)
    -- It carries the RANDAO mix of the attributes.
    (randao : (body.executionPayload bellatrix).prevRandao = attributes.prevRandao)
    -- It carries the timestamp of the attributes.
    (time : (body.executionPayload bellatrix).timestamp = attributes.timestamp)
    -- The processing of the payload on `checked` fails with the error `error`.
    (failed : processExecutionPayload config engine checked body bellatrix = .error error) :
    -- The error is that the block commits to more blobs than the limit of the state allows.
    error = .tooManyBlobCommitments (body.blobCommitments bellatrix).size
        (maxBlobsPerBlock config state).toNat ∨
      -- Or the execution layer rejects the payload.
      error = .invalidExecutionPayload (body.executionPayload bellatrix).blockHash ∨
      -- Or a hash fails, with an SSZ error.
      ∃ fault, error = .ssz fault := by
  obtain ⟨headed, -, -, timed, mixed, -⟩ := prepareExecutionPayload_eq_ok_some prepared
  unfold processExecutionPayload at failed
  dsimp only at failed
  -- The parent check reads the latest payload header, which the two states share.
  have parentOk : (.shapella ≤ fork ∨ isMergeTransitionComplete checked bellatrix = true) →
      (body.executionPayload bellatrix).parentHash =
        (checked.latestExecutionPayloadHeader bellatrix).blockHash := by
    intro merged
    simp only [isMergeTransitionComplete, latest] at merged ⊢
    rw [payloadHeadBlockHash_of_merged merged, Except.ok.injEq, Option.some.injEq] at headed
    rw [parent, headed]
  rcases bind_eq_error failed with checkFailed | ⟨_, -, failed⟩
  · rw [(ensure_ok_iff (u := ())).mpr parentOk] at checkFailed
    cases checkFailed
  -- The mix and the time read the same fields of the two states.
  have mixOk : getRandaoMix checked (getCurrentEpoch checked) = .ok attributes.prevRandao := by
    simpa [getRandaoMix, getCurrentEpoch, slot, randaoMixes] using mixed
  have timeOk : computeTimeAtSlot config checked.genesisTime checked.slot =
      .ok attributes.timestamp := by
    rw [slot, genesisTime]
    exact timed
  rcases bind_eq_error failed with mixFailed | ⟨mix, mixRead, failed⟩
  · simp [liftAccessor, mixOk, Except.mapError] at mixFailed
  rw [liftAccessor_ok, mixOk, Except.ok.injEq] at mixRead
  subst mixRead
  rcases bind_eq_error failed with checkFailed | ⟨_, -, failed⟩
  · rw [(ensure_ok_iff (u := ())).mpr randao] at checkFailed
    cases checkFailed
  rcases bind_eq_error failed with timeFailed | ⟨slotTime, timeRead, failed⟩
  · simp [liftAccessor, liftArith, timeOk, Except.mapError] at timeFailed
  simp only [liftAccessor, liftArith, timeOk, Except.mapError, Except.ok.injEq] at timeRead
  subst timeRead
  rcases bind_eq_error failed with checkFailed | ⟨_, -, failed⟩
  · rw [(ensure_ok_iff (u := ())).mpr time] at checkFailed
    cases checkFailed
  -- The steps that remain fail only with errors of their own.
  --
  -- The blob limit reads only the slot, which the two states share.
  have blobLimit : maxBlobsPerBlock config checked = maxBlobsPerBlock config state := by
    simp only [maxBlobsPerBlock, getCurrentEpoch, slot]
  rcases bind_eq_error failed with checkFailed | ⟨_, -, failed⟩
  · rw [blobLimit] at checkFailed
    exact .inl (eq_of_ensure_eq_error checkFailed)
  rcases bind_eq_error failed with verifyFailed | ⟨_, -, failed⟩
  · cases verified : engine.verifyAndNotifyNewPayload (body.newPayloadRequest checked bellatrix) <;>
      simp [verified, liftSsz, Except.mapError] at verifyFailed
    exact .inr (.inr ⟨_, verifyFailed.symm⟩)
  rcases bind_eq_error failed with checkFailed | ⟨_, -, failed⟩
  · exact .inr (.inl (eq_of_ensure_eq_error checkFailed))
  rcases bind_eq_error failed with headerFailed | ⟨_, -, failed⟩
  · cases built : (body.executionPayload bellatrix).header <;>
      simp [built, liftSsz, Except.mapError] at headerFailed
    exact .inr (.inr ⟨_, headerFailed.symm⟩)
  · simp [pure, Except.pure] at failed

/-- The execution layer reads a withdrawal of the beacon chain field by field. -/
theorem executionWithdrawal_injective : Function.Injective executionWithdrawal := by
  intro one two same
  cases one
  cases two
  simp only [executionWithdrawal, Execution.Blocks.Withdrawal.mk.injEq] at same
  obtain ⟨rfl, rfl, rfl, rfl⟩ := same
  rfl

/-- From Capella, a payload with the withdrawals of the attributes passes the withdrawal check. -/
theorem processWithdrawals_eq_error_of_prepareExecutionPayload
    -- The state of the proposer, and the state after the header step of the block.
    {state header : BeaconState preset fork}
    -- The fork is Bellatrix or later, and before Gloas.
    {bellatrix : .bellatrix ≤ fork ∧ fork < .glamsterdam}
    -- The given hashes and fee recipient, the blocks of proof of work, and the update built.
    {safe finalized : Hash32} {feeRecipient : ExecutionAddress} {powChain : List PowBlock}
    {update : ForkchoiceState} {attributes : PayloadAttributes fork}
    -- The block.
    {block : BeaconBlock preset fork}
    -- The fork is Capella or later.
    {capella : .shapella ≤ fork}
    -- The payload, present only before Gloas, and the error.
    {payload : Until .glamsterdam fork (Consensus.ExecutionPayload preset fork)}
    {error : TransitionError}
    -- The proposer asks for the update `update`, with the attributes `attributes`.
    (prepared :
      prepareExecutionPayload config state bellatrix safe finalized feeRecipient powChain =
        .ok (some (update, attributes)))
    -- The block passes the header step on the state of the proposer, which gives `header`.
    (headed : processBlockHeader state block = .ok header)
    -- The execution layer reads the withdrawals of the payload as those of the attributes.
    (carried : ((payload bellatrix.2).withdrawals capella).data.toList.map executionWithdrawal =
      attributes.withdrawals capella)
    -- The withdrawal step on `header` fails with the error `error`.
    (failed : processWithdrawals header capella payload = .error error) :
    -- The error is an accessor error, which the step raises when it applies the withdrawals.
    ∃ fault, error = .accessor fault := by
  obtain ⟨-, -, -, -, -, -, withdrawn, -⟩ := prepareExecutionPayload_eq_ok_some prepared
  obtain ⟨expected, found, same⟩ := withdrawn capella
  obtain ⟨_, _, stored⟩ := processBlockHeader_eq headed
  -- The header step does not touch what the expected withdrawals read.
  have foundAfter : getExpectedWithdrawals header capella = .ok expected := by
    rw [stored, getExpectedWithdrawals_latestBlockHeader]
    exact found
  rw [same] at carried
  have equal : ((payload bellatrix.2).withdrawals capella).data = expected.withdrawals :=
    Array.toList_inj.mp
      ((List.map_inj_right fun _ _ => (executionWithdrawal_injective ·)).mp carried)
  have notGloas : ¬ .glamsterdam ≤ fork := Nat.not_le_of_lt bellatrix.2
  simp only [processWithdrawals, notGloas, ↓reduceDIte] at failed
  rcases bind_eq_error failed with expectFailed | ⟨found', foundRead, failed⟩
  · rw [foundAfter] at expectFailed
    cases expectFailed
  rw [foundAfter, Except.ok.injEq] at foundRead
  subst foundRead
  rcases bind_eq_error failed with checkFailed | ⟨_, -, failed⟩
  · rw [(ensure_ok_iff (u := ())).mpr equal] at checkFailed
    cases checkFailed
  cases applied : applyExpectedWithdrawals header capella expected <;>
    simp [applied, liftAccessor, Except.mapError] at failed
  exact ⟨_, failed.symm⟩

/-- From Deneb, the payload request of the block names the parent root of the attributes. -/
theorem parentBeaconBlockRoot_newPayloadRequest_of_prepareExecutionPayload
    -- The state of the proposer, the state after the header step, and the state of the request.
    {state header checked : BeaconState preset fork}
    -- The fork is Bellatrix or later, and before Gloas.
    {bellatrix : .bellatrix ≤ fork ∧ fork < .glamsterdam}
    -- The given hashes and fee recipient, the blocks of proof of work, and the update built.
    {safe finalized : Hash32} {feeRecipient : ExecutionAddress} {powChain : List PowBlock}
    {update : ForkchoiceState} {attributes : PayloadAttributes fork}
    -- The block.
    {block : BeaconBlock preset fork}
    -- The proposer asks for the update `update`, with the attributes `attributes`.
    (prepared :
      prepareExecutionPayload config state bellatrix safe finalized feeRecipient powChain =
        .ok (some (update, attributes)))
    -- The block passes the header step on the state of the proposer, which gives `header`.
    (headed : processBlockHeader state block = .ok header)
    -- The state of the request keeps the latest block header of that step.
    (kept : checked.latestBlockHeader = header.latestBlockHeader)
    -- The fork is Deneb or later.
    (deneb : .dencun ≤ fork) :
    -- The payload request of the block on that state names the parent root of the attributes.
    (block.body.newPayloadRequest checked bellatrix).parentBeaconBlockRoot deneb =
      attributes.parentBeaconBlockRoot deneb := by
  obtain ⟨-, -, -, -, -, -, -, rooted⟩ := prepareExecutionPayload_eq_ok_some prepared
  obtain ⟨-, -, -, parentRoot, -⟩ := processBlockHeader_checks headed
  obtain ⟨_, _, rfl⟩ := processBlockHeader_eq headed
  have same := (rooted deneb).symm.trans parentRoot
  simp only [Except.ok.injEq] at same
  simp only [BeaconBlockBody.newPayloadRequest, kept]
  exact same.symm

/-- A block whose payload follows the update of its proposer passes the payload checks. -/
theorem processBlockExecution_eq_error_of_prepareExecutionPayload
    -- The state of the proposer, and the state after the header step of the block.
    {state header : BeaconState preset fork}
    -- The fork is Bellatrix or later, and before Gloas.
    {bellatrix : .bellatrix ≤ fork ∧ fork < .glamsterdam}
    -- The given hashes and fee recipient, the blocks of proof of work, and the update built.
    {safe finalized : Hash32} {feeRecipient : ExecutionAddress} {powChain : List PowBlock}
    {update : ForkchoiceState} {attributes : PayloadAttributes fork}
    -- The signature checks, the execution engine, the block and the error.
    {checks : SignatureChecks}
    {engine : ExecutionEngine preset fork} {block : BeaconBlock preset fork}
    {error : TransitionError}
    -- The proposer asks for the update `update`, with the attributes `attributes`.
    (prepared :
      prepareExecutionPayload config state bellatrix safe finalized feeRecipient powChain =
        .ok (some (update, attributes)))
    -- The block passes the header step on the state of the proposer, which gives `header`.
    (headed : processBlockHeader state block = .ok header)
    -- Its payload names the head of the update as its parent.
    (parent : (block.body.executionPayload bellatrix).parentHash = update.headBlockHash)
    -- It carries the RANDAO mix of the attributes.
    (randao : (block.body.executionPayload bellatrix).prevRandao = attributes.prevRandao)
    -- It carries the timestamp of the attributes.
    (time : (block.body.executionPayload bellatrix).timestamp = attributes.timestamp)
    -- From Capella, the execution layer reads its withdrawals as those of the attributes.
    (carried : ∀ capella : .shapella ≤ fork,
      ((block.body.executionPayload bellatrix).withdrawals capella).data.toList.map
        executionWithdrawal = attributes.withdrawals capella)
    -- The execution part of the block on `header` fails with the error `error`.
    (failed : processBlockExecution config checks engine header block.body bellatrix.1 =
      .error error) :
    -- The error is that the block commits to more blobs than the limit of the state allows.
    error = .tooManyBlobCommitments (block.body.blobCommitments bellatrix).size
        (maxBlobsPerBlock config state).toNat ∨
      -- Or the execution layer rejects the payload.
      error = .invalidExecutionPayload (block.body.executionPayload bellatrix).blockHash ∨
      -- Or a hash fails, with an SSZ error.
      (∃ fault, error = .ssz fault) ∨
      -- Or it is an accessor error.
      ∃ fault, error = .accessor fault := by
  have headerInputs := payloadInputs_processBlockHeader headed
  have slot : header.slot = state.slot := headerInputs.slot
  have genesisTime : header.genesisTime = state.genesisTime := headerInputs.genesisTime
  have randaoMixes : header.randaoMixes = state.randaoMixes := headerInputs.randaoMixes
  have latest : header.latestExecutionPayloadHeader = state.latestExecutionPayloadHeader :=
    headerInputs.latestExecutionPayloadHeader
  have notGloas : ¬ .glamsterdam ≤ fork := Nat.not_le_of_lt bellatrix.2
  unfold processBlockExecution at failed
  simp only [notGloas, ↓reduceDIte] at failed
  split at failed
  · rename_i capella
    rcases bind_eq_error failed with withdrawFailed | ⟨withdrawn, withdrawOk, failed⟩
    · obtain ⟨fault, rfl⟩ := processWithdrawals_eq_error_of_prepareExecutionPayload prepared headed
        (carried capella) withdrawFailed
      exact .inr (.inr (.inr ⟨fault, rfl⟩))
    have kept := payloadInputs_processWithdrawals withdrawOk
    rcases processExecutionPayload_eq_error_of_prepareExecutionPayload prepared
        (kept.slot.trans slot) (kept.genesisTime.trans genesisTime)
        (kept.randaoMixes.trans randaoMixes)
        (kept.latestExecutionPayloadHeader.trans latest) parent randao time failed with
      blobs | invalid | hashed
    · exact .inl blobs
    · exact .inr (.inl invalid)
    · exact .inr (.inr (.inl hashed))
  · split at failed
    · rcases processExecutionPayload_eq_error_of_prepareExecutionPayload prepared slot genesisTime
          randaoMixes latest parent randao time failed with blobs | invalid | hashed
      · exact .inl blobs
      · exact .inr (.inl invalid)
      · exact .inr (.inr (.inl hashed))
    · cases failed

/-! ## From Gloas -/

section Gloas

variable {checks : SignatureChecks} {store : Store preset fork} {head : ForkChoiceNode}
  {state base : BeaconState preset fork} {gloas : .glamsterdam ≤ fork}

/-- The parent on which a proposer builds does not depend on the clock of the store. -/
theorem payloadParentGloas_timeMs (timeMs : UInt64) :
    payloadParentGloas config checks { store with timeMs } head state gloas =
      payloadParentGloas config checks store head state gloas := by
  rfl

/-- The parent on which a proposer builds, as the fork choice decides at the slot of the state. -/
theorem payloadParentGloas_eq_ok {withdrawals : Array Consensus.Withdrawal} {headBlockHash : Hash32}
    -- The proposer builds on the state `base`, with the withdrawals and the head hash given.
    (computed : payloadParentGloas config checks store head state gloas =
      .ok { state := base, withdrawals, headBlockHash }) :
    -- On the full node, the fork choice builds on the full head at the slot of the state.
    (store.shouldBuildOnFull gloas head state.slot = .ok true ∧
        -- The head is the hash of the latest bid.
        headBlockHash = (state.latestExecutionPayloadBid gloas).blockHash ∧
        -- The store holds a payload for the block of the head.
        ∃ envelope, (store.payloads gloas)[head.root]? = some envelope ∧
          -- The state `base` is the state after that payload.
          applyParentExecutionPayload config checks state gloas envelope.executionRequests =
            .ok base ∧
          -- That state expects the withdrawals `expected`.
          ∃ expected, getExpectedWithdrawals base (Nat.le_trans (by decide) gloas) = .ok expected ∧
            -- The withdrawals are those.
            withdrawals = expected.withdrawals) ∨
      -- On the empty node, the fork choice does not build on the full head.
      (store.shouldBuildOnFull gloas head state.slot = .ok false ∧
        -- The head is the parent hash of the latest bid.
        headBlockHash = (state.latestExecutionPayloadBid gloas).parentBlockHash ∧
        -- The state stays.
        base = state ∧
        -- The withdrawals are those that the state records.
        withdrawals = (state.payloadExpectedWithdrawals gloas).data) := by
  unfold payloadParentGloas at computed
  obtain ⟨full, chosen, computed⟩ := bind_ok_iff.mp computed
  cases full with
  | true =>
    simp only [↓reduceIte] at computed
    split at computed
    · rename_i envelope found
      obtain ⟨applied, appliedOk, computed⟩ := bind_ok_iff.mp computed
      obtain ⟨expected, expectedOk, computed⟩ := bind_ok_iff.mp computed
      simp only [pure, Except.pure, Except.ok.injEq, PayloadParent.mk.injEq] at computed
      obtain ⟨rfl, rfl, rfl⟩ := computed
      exact .inl ⟨mapError_ok_iff.mp chosen, rfl, envelope, found, mapError_ok_iff.mp appliedOk,
        expected, mapError_ok_iff.mp expectedOk, rfl⟩
    · cases computed
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, pure, Except.pure, Except.ok.injEq,
      PayloadParent.mk.injEq] at computed
    obtain ⟨rfl, rfl, rfl⟩ := computed
    exact .inr ⟨mapError_ok_iff.mp chosen, rfl, rfl, rfl⟩

/-- The forkchoice update of a proposer from Gloas, from what it is built of. -/
theorem prepareExecutionPayloadGloas_eq_ok
    -- The given hashes, fee recipient and target of the gas limit, and the update built.
    {safe finalized : Hash32} {feeRecipient : ExecutionAddress} {targetGasLimit : UInt64}
    {update : ForkchoiceState} {attributes : PayloadAttributes fork}
    -- The proposer asks for the update `update`, with the attributes `attributes`.
    (prepared : prepareExecutionPayloadGloas config checks store head state gloas safe finalized
      feeRecipient targetGasLimit = .ok (update, attributes)) :
    -- The proposer builds on a parent, with a state `base` and the withdrawals `withdrawals`.
    ∃ base withdrawals,
      -- The head of the update is the head of that parent.
      payloadParentGloas config checks store head state gloas =
        .ok { state := base, withdrawals, headBlockHash := update.headBlockHash } ∧
      -- The safe block is the one given.
      update.safeBlockHash = safe ∧
      -- The finalized block is the one given.
      update.finalizedBlockHash = finalized ∧
      -- The timestamp is the time of the slot of `base`.
      computeTimeAtSlot config base.genesisTime base.slot = .ok attributes.timestamp ∧
      -- The RANDAO mix is that of the current epoch of `base`.
      getRandaoMix base (getCurrentEpoch base) = .ok attributes.prevRandao ∧
      -- The fee recipient is the one given.
      attributes.suggestedFeeRecipient = feeRecipient ∧
      -- The withdrawals are those of the parent, as the execution layer reads them.
      (∀ capella : .shapella ≤ fork,
        attributes.withdrawals capella = withdrawals.toList.map executionWithdrawal) ∧
      -- The parent root is the root of the latest block header of `base`.
      (∀ deneb : .dencun ≤ fork,
        hashTreeRoot base.latestBlockHeader = .ok (attributes.parentBeaconBlockRoot deneb)) ∧
      -- The slot number is the slot of `base`.
      attributes.slotNumber gloas = base.slot ∧
        -- The target of the gas limit is the one given.
        attributes.targetGasLimit gloas = targetGasLimit := by
  unfold prepareExecutionPayloadGloas at prepared
  obtain ⟨⟨base, withdrawals, headBlockHash⟩, parented, built⟩ := bind_ok_iff.mp prepared
  simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at built
  obtain ⟨timestamp, timed, mix, mixed, root, rooted, rfl, rfl, rfl⟩ := built
  exact ⟨base, withdrawals, parented, rfl, rfl, mapError_ok_iff.mp timed,
    mapError_ok_iff.mp mixed, rfl, fun _ => rfl, fun _ => mapError_ok_iff.mp rooted, rfl, rfl⟩

/-- A block on the update of its proposer leaves the parent step with the state of the attributes.
-/
private theorem processParentExecutionPayload_of_payloadParentGloas
    -- The withdrawals and the head hash of the parent, the body, and the state after.
    {withdrawals : Array Consensus.Withdrawal} {headBlockHash : Hash32}
    {body : BeaconBlockBody preset fork} {after : BeaconState preset fork}
    -- The proposer builds on the state `base`, with the withdrawals and the head hash given.
    (parented : payloadParentGloas config checks store head state gloas =
      .ok { state := base, withdrawals, headBlockHash })
    -- The block hash of the latest bid differs from its parent block hash.
    (distinct : (state.latestExecutionPayloadBid gloas).blockHash ≠
      (state.latestExecutionPayloadBid gloas).parentBlockHash)
    -- The bid of the body builds on the head hash.
    (parentHash : (body.signedExecutionPayloadBid gloas).message.parentBlockHash = headBlockHash)
    -- On a full parent, the body carries the requests of the payload that the store holds.
    (requests : headBlockHash = (state.latestExecutionPayloadBid gloas).blockHash →
      ∀ envelope, (store.payloads gloas)[head.root]? = some envelope →
        body.parentExecutionRequests gloas = envelope.executionRequests)
    -- The parent step on the state of the proposer gives `after`.
    (parent : processParentExecutionPayload config checks state gloas body = .ok after) :
    -- That state is the state `base` on which the proposer builds.
    after = base := by
  obtain ⟨_, rfl, envelope, found, applied, _⟩ | ⟨_, rfl, rfl, _⟩ :=
    payloadParentGloas_eq_ok parented
  · simp only [processParentExecutionPayload, parentHash, ne_eq, not_true_eq_false,
      ↓reduceIte, bind_ok_iff, ensure_ok_iff, requests rfl envelope found] at parent
    obtain ⟨_, _, _, _, appliedAgain⟩ := parent
    rw [applied, Except.ok.injEq] at appliedAgain
    exact appliedAgain.symm
  · simp only [processParentExecutionPayload, parentHash, Ne.symm distinct, ne_eq,
      not_false_eq_true,
      ↓reduceIte, bind_ok_iff, ensure_ok_iff, pure, Except.pure, Except.ok.injEq] at parent
    obtain ⟨_, _, rfl⟩ := parent
    rfl

/-- After the parent, header and withdrawal steps of such a block, the state matches the update. -/
private theorem withdrawals_of_prepareExecutionPayloadGloas
    -- The withdrawals and the head hash of the parent.
    {withdrawals : Array Consensus.Withdrawal} {headBlockHash : Hash32}
    -- The block, and the states after its parent, header and withdrawal steps.
    {block : BeaconBlock preset fork} {parented header after : BeaconState preset fork}
    -- The fork is Capella or later.
    {capella : .shapella ≤ fork}
    -- The payload of the withdrawal step, which exists only before Gloas.
    {payload : Until .glamsterdam fork (Consensus.ExecutionPayload preset fork)}
    -- The proposer builds on the state `base`, with the withdrawals and the head hash given.
    (computed : payloadParentGloas config checks store head state gloas =
      .ok { state := base, withdrawals, headBlockHash })
    -- The block hash of the latest bid differs from its parent block hash.
    (distinct : (state.latestExecutionPayloadBid gloas).blockHash ≠
      (state.latestExecutionPayloadBid gloas).parentBlockHash)
    -- On an empty parent, the latest block hash is the parent block hash of the latest bid.
    (linked : headBlockHash ≠ (state.latestExecutionPayloadBid gloas).blockHash →
      state.latestBlockHash gloas = (state.latestExecutionPayloadBid gloas).parentBlockHash)
    -- The bid of the block builds on the head hash.
    (parentHash :
      (block.body.signedExecutionPayloadBid gloas).message.parentBlockHash = headBlockHash)
    -- On a full parent, the block carries the requests of the payload that the store holds.
    (requests : headBlockHash = (state.latestExecutionPayloadBid gloas).blockHash →
      ∀ envelope, (store.payloads gloas)[head.root]? = some envelope →
        block.body.parentExecutionRequests gloas = envelope.executionRequests)
    -- The parent step of the block on the state of the proposer gives `parented`.
    (parent : processParentExecutionPayload config checks state gloas block.body = .ok parented)
    -- The header step on that state gives `header`.
    (headed : processBlockHeader parented block = .ok header)
    -- The withdrawal step on `header` gives `after`.
    (withdrawn : processWithdrawals header capella payload = .ok after) :
    -- The latest block hash of `after` is the head hash.
    after.latestBlockHash gloas = headBlockHash ∧
      -- The withdrawals that `after` records are those of the parent.
      (after.payloadExpectedWithdrawals gloas).data = withdrawals := by
  obtain rfl := processParentExecutionPayload_of_payloadParentGloas computed distinct parentHash
    requests parent
  obtain ⟨_, _, stored⟩ := processBlockHeader_eq headed
  have kept := payloadInputs_processWithdrawals withdrawn
  have hashKept : header.latestBlockHash = parented.latestBlockHash := by rw [stored]
  have bidKept : header.latestExecutionPayloadBid = parented.latestExecutionPayloadBid := by
    rw [stored]
  obtain ⟨_, rfl, envelope, _, applied, expected, found, rfl⟩ | ⟨_, rfl, rfl, rfl⟩ :=
    payloadParentGloas_eq_ok computed
  · have hash := applyParentExecutionPayload_latestBlockHash applied
    have bid := applyParentExecutionPayload_latestExecutionPayloadBid applied
    have full : isParentBlockFull header gloas = true := by
      simp only [isParentBlockFull, hashKept, bidKept, hash, bid, beq_self_eq_true]
    obtain ⟨recorded, recordedOk, _, recordedData⟩ :=
      processWithdrawals_recorded gloas full withdrawn
    rw [stored, getExpectedWithdrawals_latestBlockHeader, found, Except.ok.injEq] at recordedOk
    subst recordedOk
    exact ⟨(congrFun kept.latestBlockHash gloas).trans ((congrFun hashKept gloas).trans hash),
      recordedData⟩
  · have linked := linked (Ne.symm distinct)
    have empty : isParentBlockFull header gloas = false := by
      simp only [isParentBlockFull, hashKept, bidKept, linked, beq_eq_false_iff_ne, ne_eq]
      exact fun same => distinct same.symm
    rw [processWithdrawals_of_parentEmpty payload gloas empty, Except.ok.injEq] at withdrawn
    subst withdrawn
    refine ⟨(congrFun hashKept gloas).trans linked, ?_⟩
    rw [stored]

/-- A block that follows the update of its proposer leaves the head as the latest block hash. -/
theorem latestBlockHash_of_prepareExecutionPayloadGloas
    -- The given hashes, fee recipient and target of the gas limit, and the update built.
    {safe finalized : Hash32} {feeRecipient : ExecutionAddress} {targetGasLimit : UInt64}
    {update : ForkchoiceState} {attributes : PayloadAttributes fork}
    -- The block, and the states after its parent, header and withdrawal steps.
    {block : BeaconBlock preset fork} {parented header after : BeaconState preset fork}
    -- The fork is Capella or later.
    {capella : .shapella ≤ fork}
    -- The payload of the withdrawal step, which exists only before Gloas.
    {payload : Until .glamsterdam fork (Consensus.ExecutionPayload preset fork)}
    -- The proposer asks for the update `update`, with the attributes `attributes`.
    (prepared : prepareExecutionPayloadGloas config checks store head state gloas safe finalized
      feeRecipient targetGasLimit = .ok (update, attributes))
    -- The block hash of the latest bid differs from its parent block hash.
    (distinct : (state.latestExecutionPayloadBid gloas).blockHash ≠
      (state.latestExecutionPayloadBid gloas).parentBlockHash)
    -- The latest block hash of the state is the parent block hash of the latest bid.
    (linked : state.latestBlockHash gloas = (state.latestExecutionPayloadBid gloas).parentBlockHash)
    -- The bid of the block builds on the head of the update.
    (parentHash :
      (block.body.signedExecutionPayloadBid gloas).message.parentBlockHash = update.headBlockHash)
    -- On a full parent, the block carries the requests of the payload that the store holds.
    (requests : update.headBlockHash = (state.latestExecutionPayloadBid gloas).blockHash →
      ∀ envelope, (store.payloads gloas)[head.root]? = some envelope →
        block.body.parentExecutionRequests gloas = envelope.executionRequests)
    -- The parent step of the block on the state of the proposer gives `parented`.
    (parent : processParentExecutionPayload config checks state gloas block.body = .ok parented)
    -- The header step on that state gives `header`.
    (headed : processBlockHeader parented block = .ok header)
    -- The withdrawal step on `header` gives `after`.
    (withdrawn : processWithdrawals header capella payload = .ok after) :
    -- The latest block hash of the state after those steps is the head of the update.
    after.latestBlockHash gloas = update.headBlockHash := by
  obtain ⟨_, _, computed, -⟩ := prepareExecutionPayloadGloas_eq_ok prepared
  exact (withdrawals_of_prepareExecutionPayloadGloas computed distinct (fun _ => linked)
    parentHash requests parent headed withdrawn).1

/-- Such a block records the withdrawals of the attributes, as the execution layer reads them. -/
theorem payloadExpectedWithdrawals_of_prepareExecutionPayloadGloas
    -- The given hashes, fee recipient and target of the gas limit, and the update built.
    {safe finalized : Hash32} {feeRecipient : ExecutionAddress} {targetGasLimit : UInt64}
    {update : ForkchoiceState} {attributes : PayloadAttributes fork}
    -- The block, and the states after its parent, header and withdrawal steps.
    {block : BeaconBlock preset fork} {parented header after : BeaconState preset fork}
    -- The fork is Capella or later.
    {capella : .shapella ≤ fork}
    -- The payload of the withdrawal step, which exists only before Gloas.
    {payload : Until .glamsterdam fork (Consensus.ExecutionPayload preset fork)}
    -- The proposer asks for the update `update`, with the attributes `attributes`.
    (prepared : prepareExecutionPayloadGloas config checks store head state gloas safe finalized
      feeRecipient targetGasLimit = .ok (update, attributes))
    -- The block hash of the latest bid differs from its parent block hash.
    (distinct : (state.latestExecutionPayloadBid gloas).blockHash ≠
      (state.latestExecutionPayloadBid gloas).parentBlockHash)
    -- The latest block hash of the state is the parent block hash of the latest bid.
    (linked : state.latestBlockHash gloas = (state.latestExecutionPayloadBid gloas).parentBlockHash)
    -- The bid of the block builds on the head of the update.
    (parentHash :
      (block.body.signedExecutionPayloadBid gloas).message.parentBlockHash = update.headBlockHash)
    -- On a full parent, the block carries the requests of the payload that the store holds.
    (requests : update.headBlockHash = (state.latestExecutionPayloadBid gloas).blockHash →
      ∀ envelope, (store.payloads gloas)[head.root]? = some envelope →
        block.body.parentExecutionRequests gloas = envelope.executionRequests)
    -- The parent step of the block on the state of the proposer gives `parented`.
    (parent : processParentExecutionPayload config checks state gloas block.body = .ok parented)
    -- The header step on that state gives `header`.
    (headed : processBlockHeader parented block = .ok header)
    -- The withdrawal step on `header` gives `after`.
    (withdrawn : processWithdrawals header capella payload = .ok after) :
    -- The state after those steps records the withdrawals of the attributes.
    (after.payloadExpectedWithdrawals gloas).data.toList.map executionWithdrawal =
      attributes.withdrawals capella := by
  obtain ⟨_, _, computed, -, -, -, -, -, carried, -⟩ := prepareExecutionPayloadGloas_eq_ok prepared
  rw [carried, (withdrawals_of_prepareExecutionPayloadGloas computed distinct (fun _ => linked)
    parentHash requests parent headed withdrawn).2]

/-- Such a block meets the time, the mix and the slot of the attributes in the state it reaches. -/
theorem slot_of_prepareExecutionPayloadGloas
    -- The given hashes, fee recipient and target of the gas limit, and the update built.
    {safe finalized : Hash32} {feeRecipient : ExecutionAddress} {targetGasLimit : UInt64}
    {update : ForkchoiceState} {attributes : PayloadAttributes fork}
    -- The block, and the states after its parent, header and withdrawal steps.
    {block : BeaconBlock preset fork} {parented header after : BeaconState preset fork}
    -- The fork is Capella or later.
    {capella : .shapella ≤ fork}
    -- The payload of the withdrawal step, which exists only before Gloas.
    {payload : Until .glamsterdam fork (Consensus.ExecutionPayload preset fork)}
    -- The proposer asks for the update `update`, with the attributes `attributes`.
    (prepared : prepareExecutionPayloadGloas config checks store head state gloas safe finalized
      feeRecipient targetGasLimit = .ok (update, attributes))
    -- The block hash of the latest bid differs from its parent block hash.
    (distinct : (state.latestExecutionPayloadBid gloas).blockHash ≠
      (state.latestExecutionPayloadBid gloas).parentBlockHash)
    -- The bid of the block builds on the head of the update.
    (parentHash :
      (block.body.signedExecutionPayloadBid gloas).message.parentBlockHash = update.headBlockHash)
    -- On a full parent, the block carries the requests of the payload that the store holds.
    (requests : update.headBlockHash = (state.latestExecutionPayloadBid gloas).blockHash →
      ∀ envelope, (store.payloads gloas)[head.root]? = some envelope →
        block.body.parentExecutionRequests gloas = envelope.executionRequests)
    -- The parent step of the block on the state of the proposer gives `parented`.
    (parent : processParentExecutionPayload config checks state gloas block.body = .ok parented)
    -- The header step on that state gives `header`.
    (headed : processBlockHeader parented block = .ok header)
    -- The withdrawal step on `header` gives `after`.
    (withdrawn : processWithdrawals header capella payload = .ok after) :
    -- The slot number of the attributes is the slot of the state after those steps.
    attributes.slotNumber gloas = after.slot ∧
      -- The timestamp is the time of that slot.
      computeTimeAtSlot config after.genesisTime after.slot = .ok attributes.timestamp ∧
      -- The RANDAO mix is that of the current epoch of that state.
      getRandaoMix after (getCurrentEpoch after) = .ok attributes.prevRandao := by
  obtain ⟨_, _, computed, -, -, timed, mixed, -, -, -, slotted, -⟩ :=
    prepareExecutionPayloadGloas_eq_ok prepared
  obtain rfl := processParentExecutionPayload_of_payloadParentGloas computed distinct parentHash
    requests parent
  obtain ⟨_, _, rfl⟩ := processBlockHeader_eq headed
  have kept := payloadInputs_processWithdrawals withdrawn
  refine ⟨by rw [slotted, kept.slot], by rw [kept.slot, kept.genesisTime]; exact timed, ?_⟩
  simpa [getRandaoMix, getCurrentEpoch, kept.slot, kept.randaoMixes] using mixed

/-- A payload with the time, slot number and withdrawals of the attributes fits its slot. -/
theorem envelopePayloadForSlot_of_prepareExecutionPayloadGloas
    -- The given hashes, fee recipient and target of the gas limit, and the update built.
    {safe finalized : Hash32} {feeRecipient : ExecutionAddress} {targetGasLimit : UInt64}
    {update : ForkchoiceState} {attributes : PayloadAttributes fork}
    -- The signature checks, the execution engine, the block, the state after it, and the payload.
    {checks : SignatureChecks}
    {engine : ExecutionEngine preset fork} {block : BeaconBlock preset fork}
    {post : BeaconState preset fork} {envelope : ExecutionPayloadEnvelope preset fork}
    -- The proposer asks for the update `update`, with the attributes `attributes`.
    (prepared : prepareExecutionPayloadGloas config checks store head state gloas safe finalized
      feeRecipient targetGasLimit = .ok (update, attributes))
    -- Assumed: the hashes of the latest bid differ.
    (distinct : (state.latestExecutionPayloadBid gloas).blockHash ≠
      (state.latestExecutionPayloadBid gloas).parentBlockHash)
    -- The block builds its bid on the head.
    (parentHash :
      (block.body.signedExecutionPayloadBid gloas).message.parentBlockHash = update.headBlockHash)
    -- From a full parent it carries the requests of the payload that the store holds.
    (requests : update.headBlockHash = (state.latestExecutionPayloadBid gloas).blockHash →
      ∀ envelope, (store.payloads gloas)[head.root]? = some envelope →
        block.body.parentExecutionRequests gloas = envelope.executionRequests)
    -- The block passes block processing from the state of the proposer.
    (processed : processBlock config checks engine state block = .ok post)
    -- Assumed: the payload carries the time of the attributes.
    (timed : envelope.payload.timestamp = attributes.timestamp)
    -- It carries the slot number of the attributes.
    (slotted : envelope.payload.slotNumber gloas = attributes.slotNumber gloas)
    -- It carries the withdrawals of the attributes, as the execution layer reads them.
    (carried : (envelope.payload.withdrawals (Nat.le_trans (by decide) gloas)).data.toList.map
      executionWithdrawal = attributes.withdrawals (Nat.le_trans (by decide) gloas))
    -- Assumed: the count of the expected withdrawals fits the word mixed into their root.
    (sized : Serialization.Ssz.SszType.Sized (post.payloadExpectedWithdrawals gloas)) :
    -- The payload has the time, slot and withdrawals that `post` asks, sized for their root.
    EnvelopePayloadForSlot config post gloas envelope := by
  obtain ⟨parented, header, withdrawn, payload, parent, headed, withdrawnOk, slotKept, timeKept,
    recordKept⟩ := payloadExpectedWithdrawals_processBlock gloas processed
  obtain ⟨slot, time, -⟩ := slot_of_prepareExecutionPayloadGloas prepared distinct parentHash
    requests parent headed withdrawnOk
  obtain ⟨_, _, computed, -, -, -, -, -, attributed, -⟩ :=
    prepareExecutionPayloadGloas_eq_ok prepared
  -- On an empty parent, block processing links the latest block hash to the latest bid.
  have linked (empty : update.headBlockHash ≠ (state.latestExecutionPayloadBid gloas).blockHash) :
      state.latestBlockHash gloas = (state.latestExecutionPayloadBid gloas).parentBlockHash := by
    rw [latestBlockHash_of_parentEmpty_processBlock gloas processed (parentHash ▸ empty),
      parentHash]
    obtain ⟨-, full, -⟩ | ⟨-, chosen, -⟩ := payloadParentGloas_eq_ok computed
    · exact absurd full empty
    · exact chosen
  have recorded : (withdrawn.payloadExpectedWithdrawals gloas).data.toList.map
      executionWithdrawal = attributes.withdrawals (Nat.le_trans (by decide) gloas) := by
    rw [attributed, (withdrawals_of_prepareExecutionPayloadGloas computed distinct linked
      parentHash requests parent headed withdrawnOk).2]
  rw [← carried, ← recordKept] at recorded
  -- The execution layer reads each withdrawal field by field, so the lists agree.
  have same : (envelope.payload.withdrawals (Nat.le_trans (by decide) gloas)).data =
      (post.payloadExpectedWithdrawals gloas).data :=
    Array.toList_inj.mp
      ((List.map_inj_right fun _ _ => (executionWithdrawal_injective ·)).mp recorded.symm)
  refine ⟨?_, ?_, ?_, sized⟩
  · rw [timed, timeKept, slotKept]
    exact time
  · rw [slotted, slot, slotKept]
  · -- A list is its elements, since its bound is a proof.
    revert same
    generalize envelope.payload.withdrawals _ = paid
    generalize post.payloadExpectedWithdrawals gloas = expected
    intro same
    cases paid
    cases expected
    cases same
    rfl

/-- Such a block names the parent root of the attributes as its parent. -/
theorem parentRoot_of_prepareExecutionPayloadGloas
    -- The given hashes, fee recipient and target of the gas limit, and the update built.
    {safe finalized : Hash32} {feeRecipient : ExecutionAddress} {targetGasLimit : UInt64}
    {update : ForkchoiceState} {attributes : PayloadAttributes fork}
    -- The block, and the states after its parent and header steps.
    {block : BeaconBlock preset fork} {parented header : BeaconState preset fork}
    -- The proposer asks for the update `update`, with the attributes `attributes`.
    (prepared : prepareExecutionPayloadGloas config checks store head state gloas safe finalized
      feeRecipient targetGasLimit = .ok (update, attributes))
    -- The block hash of the latest bid differs from its parent block hash.
    (distinct : (state.latestExecutionPayloadBid gloas).blockHash ≠
      (state.latestExecutionPayloadBid gloas).parentBlockHash)
    -- The bid of the block builds on the head of the update.
    (parentHash :
      (block.body.signedExecutionPayloadBid gloas).message.parentBlockHash = update.headBlockHash)
    -- On a full parent, the block carries the requests of the payload that the store holds.
    (requests : update.headBlockHash = (state.latestExecutionPayloadBid gloas).blockHash →
      ∀ envelope, (store.payloads gloas)[head.root]? = some envelope →
        block.body.parentExecutionRequests gloas = envelope.executionRequests)
    -- The parent step of the block on the state of the proposer gives `parented`.
    (parent : processParentExecutionPayload config checks state gloas block.body = .ok parented)
    -- The header step on that state gives `header`.
    (headed : processBlockHeader parented block = .ok header)
    -- The fork is Deneb or later.
    (deneb : .dencun ≤ fork) :
    -- The block names the parent root of the attributes as its parent.
    block.parentRoot = attributes.parentBeaconBlockRoot deneb := by
  obtain ⟨_, _, computed, -, -, -, -, -, -, rooted, -⟩ :=
    prepareExecutionPayloadGloas_eq_ok prepared
  obtain rfl := processParentExecutionPayload_of_payloadParentGloas computed distinct parentHash
    requests parent
  obtain ⟨-, -, -, parentRoot, -⟩ := processBlockHeader_checks headed
  have same := (rooted deneb).symm.trans parentRoot
  simp only [Except.ok.injEq] at same
  exact same.symm

/-- A bid built from a payload on the update of its proposer passes three checks of the bid step.
-/
theorem checkExecutionPayloadBid_of_prepareExecutionPayloadGloas
    -- The given hashes, fee recipient and target of the gas limit, and the update built.
    {safe finalized : Hash32} {feeRecipient : ExecutionAddress} {targetGasLimit : UInt64}
    {update : ForkchoiceState} {attributes : PayloadAttributes fork}
    -- The payload, requests, blob commitments, slot, fee recipient, builder and value of the bid.
    {payload : Consensus.ExecutionPayload preset fork} {requests : ExecutionRequests preset fork}
    {commitments : BlobKZGCommitments preset fork} {slot : Slot} {recipient : ExecutionAddress}
    {builderIndex : BuilderIndex} {value : Gwei}
    -- The bid.
    {bid : ExecutionPayloadBid preset fork}
    -- The block, and the states after its parent, header and withdrawal steps.
    {block : BeaconBlock preset fork} {parented header after : BeaconState preset fork}
    -- The fork is Capella or later.
    {capella : .shapella ≤ fork}
    -- The payload of the withdrawal step, which exists only before Gloas.
    {withdrawalsPayload : Until .glamsterdam fork (Consensus.ExecutionPayload preset fork)}
    -- The proposer asks for the update `update`, with the attributes `attributes`.
    (prepared : prepareExecutionPayloadGloas config checks store head state gloas safe finalized
      feeRecipient targetGasLimit = .ok (update, attributes))
    -- The block hash of the latest bid differs from its parent block hash.
    (distinct : (state.latestExecutionPayloadBid gloas).blockHash ≠
      (state.latestExecutionPayloadBid gloas).parentBlockHash)
    -- The latest block hash of the state is the parent block hash of the latest bid.
    (linked : state.latestBlockHash gloas = (state.latestExecutionPayloadBid gloas).parentBlockHash)
    -- The payload names the head of the update as its parent.
    (parentHash : payload.parentHash = update.headBlockHash)
    -- It carries the RANDAO mix of the attributes.
    (randao : payload.prevRandao = attributes.prevRandao)
    -- The bid `bid` is built from the payload on the state of the proposer.
    (built : getExecutionPayloadBid state payload requests commitments slot recipient builderIndex
      value = .ok bid)
    -- The block carries that bid.
    (carried : (block.body.signedExecutionPayloadBid gloas).message = bid)
    -- The state records the root of its latest block header as the root of the slot before it.
    (recorded : ∀ root, Serialization.Ssz.SszType.hashTreeRoot state.latestBlockHeader = .ok root →
      getBlockRootAtSlot state (state.slot - 1) = .ok root)
    -- On a full parent, the block carries the requests of the payload that the store holds.
    (parentRequests : update.headBlockHash = (state.latestExecutionPayloadBid gloas).blockHash →
      ∀ envelope, (store.payloads gloas)[head.root]? = some envelope →
        block.body.parentExecutionRequests gloas = envelope.executionRequests)
    -- The parent step of the block on the state of the proposer gives `parented`.
    (parent : processParentExecutionPayload config checks state gloas block.body = .ok parented)
    -- The header step on that state gives `header`.
    (headed : processBlockHeader parented block = .ok header)
    -- The withdrawal step on `header` gives `after`.
    (withdrawn : processWithdrawals header capella withdrawalsPayload = .ok after) :
    -- The bid builds on the latest block hash of `after`.
    bid.parentBlockHash = after.latestBlockHash gloas ∧
      -- It builds on the root of the slot before, in `after`.
      getBlockRootAtSlot after (after.slot - 1) = .ok bid.parentBlockRoot ∧
      -- It carries the RANDAO mix of the current epoch of `after`.
      getRandaoMix after (getCurrentEpoch after) = .ok bid.prevRandao := by
  obtain ⟨rooted, -, builtParent, -, builtRandao, -⟩ := getExecutionPayloadBid_eq_ok_iff.mp built
  have onHead : (block.body.signedExecutionPayloadBid gloas).message.parentBlockHash =
      update.headBlockHash := by
    rw [carried, builtParent, parentHash]
  refine ⟨?_, ?_, ?_⟩
  · rw [latestBlockHash_of_prepareExecutionPayloadGloas prepared distinct linked onHead
      parentRequests parent headed withdrawn, builtParent, parentHash]
  · -- The parent, header and withdrawal steps keep the slot and the block roots.
    have parentKept := payloadInputs_processParentExecutionPayload parent
    have headerKept := payloadInputs_processBlockHeader headed
    have withdrawalsKept := payloadInputs_processWithdrawals withdrawn
    have slotKept : after.slot = state.slot :=
      withdrawalsKept.slot.trans (headerKept.slot.trans parentKept.slot)
    have rootsKept : after.blockRoots = state.blockRoots :=
      withdrawalsKept.blockRoots.trans (headerKept.blockRoots.trans parentKept.blockRoots)
    simpa [getBlockRootAtSlot, slotKept, rootsKept] using recorded _ rooted
  · obtain ⟨-, -, mixed⟩ := slot_of_prepareExecutionPayloadGloas prepared distinct onHead
      parentRequests parent headed withdrawn
    rw [builtRandao, randao]
    exact mixed


/-- After upgrading to Gloas and advancing slots, the state keeps the last header's bid facts. -/
private theorem firstGloasUpgrade_facts {config : Config} {checks : SignatureChecks}
    {pre : BeaconState preset .fusaka} {mid state : BeaconState preset .glamsterdam} {slot : Slot}
    -- The state upgrades from Fulu to Gloas.
    (upgraded : upgradeToGloas config checks pre = .ok mid)
    -- Slots advance from the upgraded state to `slot`.
    (advanced : processSlots config checks mid slot = .ok state)
    -- The last payload header before Gloas has distinct block and parent hashes.
    (distinctPre :
      (pre.latestExecutionPayloadHeader ⟨Nat.le_add_right 16 5, Nat.le_add_right 22 5⟩).blockHash ≠
      (pre.latestExecutionPayloadHeader
        ⟨Nat.le_add_right 16 5, Nat.le_add_right 22 5⟩).parentHash) :
    -- The latest bid keeps distinct block and parent hashes.
    (state.latestExecutionPayloadBid (Nat.le_refl _)).blockHash ≠
        (state.latestExecutionPayloadBid (Nat.le_refl _)).parentBlockHash ∧
      -- The latest block hash equals the latest bid's block hash.
      state.latestBlockHash (Nat.le_refl _) =
        (state.latestExecutionPayloadBid (Nat.le_refl _)).blockHash ∧
      -- When the index fits in 64 bits, the previous slot holds the latest block header's root.
      (state.slot.toNat - 1 + preset.SLOTS_PER_HISTORICAL_ROOT.toNat < 2 ^ 64 →
        ∀ root, hashTreeRoot state.latestBlockHeader = .ok root →
          getBlockRootAtSlot state (state.slot - 1) = .ok root) ∧
      -- The advanced slot is past genesis.
      GENESIS_SLOT < state.slot := by
  -- The upgrade leaves a self-built latest bid on the last payload header.
  have bidEq : (mid.latestExecutionPayloadBid (Nat.le_refl _)).blockHash =
        (pre.latestExecutionPayloadHeader
          ⟨Nat.le_add_right 16 5, Nat.le_add_right 22 5⟩).blockHash ∧
      (mid.latestExecutionPayloadBid (Nat.le_refl _)).parentBlockHash =
        (pre.latestExecutionPayloadHeader
          ⟨Nat.le_add_right 16 5, Nat.le_add_right 22 5⟩).parentHash ∧
      mid.latestBlockHash (Nat.le_refl _) =
        (pre.latestExecutionPayloadHeader
          ⟨Nat.le_add_right 16 5, Nat.le_add_right 22 5⟩).blockHash := by
    have upgrade_eq : upgradeToGloas config checks pre =
        (liftSsz (hashTreeRoot (ExecutionRequests.empty preset .glamsterdam))).bind
          fun requestsRoot =>
          (liftAccessor (initializePtcWindow
            (upgradeGloasFields config pre requestsRoot))).bind fun window =>
          onboardBuildersFromPendingDeposits config checks
            { upgradeGloasFields config pre requestsRoot with
              ptcWindow := fun _ => window } := rfl
    rw [upgrade_eq] at upgraded
    obtain ⟨root, -, rest⟩ := bind_ok_iff.mp upgraded
    obtain ⟨window, -, onboarded⟩ := bind_ok_iff.mp rest
    obtain ⟨⟨builders, pending, rfl⟩, -⟩ :=
      onboardBuildersFromPendingDeposits_spec onboarded
    exact ⟨rfl, rfl, rfl⟩
  obtain ⟨hashKept, bidKept⟩ := processSlots_latestBid advanced
  obtain ⟨later, reached⟩ := processSlots_slot advanced
  have positive := UInt64.lt_iff_toNat_lt.mp later
  refine ⟨?_, ?_, fun fits root rooted => ?_, ?_⟩
  · rw [bidKept, bidEq.1, bidEq.2.1]
    exact distinctPre
  · rw [bidKept, hashKept, bidEq.1, bidEq.2.2]
  · obtain ⟨filled, hashed, storedEq⟩ := processSlots_latestBlockRoot advanced
    obtain rfl := Except.ok.inj (hashed.symm.trans rooted)
    rw [reached] at fits ⊢
    have one : (slot - 1).toNat = slot.toNat - 1 := by
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simp; omega))]
      simp
    have nonempty : preset.SLOTS_PER_HISTORICAL_ROOT.toNat ≠ 0 := by
      intro none
      have none : preset.SLOTS_PER_HISTORICAL_ROOT = 0 := UInt64.toNat_inj.mp none
      simp [readCircular, none] at storedEq
    exact getBlockRootAtSlot_ok_iff.mpr
      ⟨by rw [one, reached]; omega, by rw [one]; exact fits, by rw [one, reached]; omega,
        storedEq⟩
  · rw [reached]
    exact UInt64.lt_of_le_of_lt (UInt64.le_iff_toNat_le.mpr (Nat.zero_le _)) later

/-- On a full parent after upgrading to Gloas, the steps before the bid leave the update's head. -/
theorem latestBlockHash_of_first_gloas_proposal {config : Config} {checks : SignatureChecks}
    {store : Store preset .glamsterdam} {head : ForkChoiceNode} {slot : Slot}
    {pre : BeaconState preset .fusaka}
    {mid state parented header after : BeaconState preset .glamsterdam}
    {block : BeaconBlock preset .glamsterdam}
    {withdrawalsPayload :
      Until .glamsterdam .glamsterdam (Consensus.ExecutionPayload preset .glamsterdam)}
    {safe finalized : Hash32} {feeRecipient recipient : ExecutionAddress}
    {targetGasLimit : UInt64} {update : ForkchoiceState}
    {attributes : PayloadAttributes .glamsterdam}
    {payload : Consensus.ExecutionPayload preset .glamsterdam}
    {requests : ExecutionRequests preset .glamsterdam}
    {commitments : BlobKZGCommitments preset .glamsterdam}
    {builderIndex : BuilderIndex} {value : Gwei}
    -- The state upgrades from Fulu to Gloas.
    (upgraded : upgradeToGloas config checks pre = .ok mid)
    -- Slots advance from the upgraded state to the proposer's slot.
    (advanced : processSlots config checks mid slot = .ok state)
    -- The last payload header before Gloas has distinct block and parent hashes.
    (distinctPre :
      (pre.latestExecutionPayloadHeader ⟨Nat.le_add_right 16 5, Nat.le_add_right 22 5⟩).blockHash ≠
      (pre.latestExecutionPayloadHeader
        ⟨Nat.le_add_right 16 5, Nat.le_add_right 22 5⟩).parentHash)
    -- The proposer prepares the forkchoice update and attributes on the post-upgrade state.
    (prepared : prepareExecutionPayloadGloas config checks store head state (Nat.le_refl _)
      safe finalized feeRecipient targetGasLimit = .ok (update, attributes))
    -- The update builds on the full parent, naming the latest bid's block hash as head.
    (full : update.headBlockHash = (state.latestExecutionPayloadBid (Nat.le_refl _)).blockHash)
    -- The payload extends the head of the update.
    (parentHash : payload.parentHash = update.headBlockHash)
    -- The block's bid is built from that payload at the attributes' slot.
    (built : getExecutionPayloadBid state payload requests commitments
      (attributes.slotNumber (Nat.le_refl _)) recipient builderIndex value =
        .ok (block.body.signedExecutionPayloadBid (Nat.le_refl _)).message)
    -- The block carries the execution requests of the stored parent payload envelope.
    (parentRequests : ∀ envelope, (store.payloads (Nat.le_refl _))[head.root]? = some envelope →
        block.body.parentExecutionRequests (Nat.le_refl _) = envelope.executionRequests)
    -- The parent payload step succeeds on the post-upgrade state.
    (parent : processParentExecutionPayload config checks state (Nat.le_refl _) block.body =
      .ok parented)
    -- The block header step succeeds on `parented`.
    (headed : processBlockHeader parented block = .ok header)
    -- The withdrawals step succeeds on `header`.
    (withdrawn : processWithdrawals header (Nat.le_add_right 18 9) withdrawalsPayload = .ok after) :
    -- After those three steps, the latest block hash is the head of the update.
    after.latestBlockHash (Nat.le_refl _) = update.headBlockHash := by
  obtain ⟨distinct, -, -, -⟩ := firstGloasUpgrade_facts upgraded advanced distinctPre
  obtain ⟨-, -, builtParent, -, -, -, -, -, -, -, -, -⟩ := getExecutionPayloadBid_eq_ok_iff.mp built
  have onHead : (block.body.signedExecutionPayloadBid (Nat.le_refl _)).message.parentBlockHash =
      update.headBlockHash := builtParent.trans parentHash
  obtain ⟨base, _, computed, -, -, -, -, -, -, -⟩ := prepareExecutionPayloadGloas_eq_ok prepared
  obtain ⟨-, headEq, envelope, found, applied, -, -, -⟩ | ⟨-, headEq, -, -⟩ :=
    payloadParentGloas_eq_ok computed
  · have parentedEq : parented = base := by
      have requestsEq := parentRequests envelope found
      simp only [processParentExecutionPayload, onHead, full, ne_eq, not_true_eq_false,
        ↓reduceIte, bind_ok_iff, ensure_ok_iff, requestsEq] at parent
      obtain ⟨-, _, _, _, appliedAgain⟩ := parent
      rw [applied, Except.ok.injEq] at appliedAgain
      exact appliedAgain.symm
    obtain ⟨_, -, storedEq⟩ := processBlockHeader_eq headed
    have hashKept : header.latestBlockHash = parented.latestBlockHash := by rw [storedEq]
    have kept := payloadInputs_processWithdrawals withdrawn
    rw [congrFun kept.latestBlockHash (Nat.le_refl _), congrFun hashKept (Nat.le_refl _),
      parentedEq, applyParentExecutionPayload_latestBlockHash applied, ← headEq]
  · rw [full] at headEq
    exact absurd headEq distinct

/-- On the first Gloas proposal on a full parent, the bid step passes under four exact checks. -/
theorem checkExecutionPayloadBid_of_first_gloas_proposal_iff {config : Config}
    {checks : SignatureChecks} {store : Store preset .glamsterdam} {head : ForkChoiceNode}
    {slot : Slot}
    {pre : BeaconState preset .fusaka}
    {mid state parented header after : BeaconState preset .glamsterdam}
    {block : BeaconBlock preset .glamsterdam}
    {withdrawalsPayload :
      Until .glamsterdam .glamsterdam (Consensus.ExecutionPayload preset .glamsterdam)}
    {safe finalized : Hash32} {feeRecipient recipient : ExecutionAddress}
    {targetGasLimit : UInt64} {update : ForkchoiceState}
    {attributes : PayloadAttributes .glamsterdam}
    {payload : Consensus.ExecutionPayload preset .glamsterdam}
    {requests : ExecutionRequests preset .glamsterdam}
    {commitments : BlobKZGCommitments preset .glamsterdam}
    {builderIndex : BuilderIndex} {value : Gwei}
    -- The state upgrades from Fulu to Gloas.
    (upgraded : upgradeToGloas config checks pre = .ok mid)
    -- Slots advance from the upgraded state to the proposer's slot.
    (advanced : processSlots config checks mid slot = .ok state)
    -- The last payload header before Gloas has distinct block and parent hashes.
    (distinctPre :
      (pre.latestExecutionPayloadHeader ⟨Nat.le_add_right 16 5, Nat.le_add_right 22 5⟩).blockHash ≠
      (pre.latestExecutionPayloadHeader
        ⟨Nat.le_add_right 16 5, Nat.le_add_right 22 5⟩).parentHash)
    -- The proposer prepares the forkchoice update and attributes on the post-upgrade state.
    (prepared : prepareExecutionPayloadGloas config checks store head state (Nat.le_refl _)
      safe finalized feeRecipient targetGasLimit = .ok (update, attributes))
    -- The update builds on the full parent, naming the latest bid's block hash as head.
    (full : update.headBlockHash = (state.latestExecutionPayloadBid (Nat.le_refl _)).blockHash)
    -- The payload extends the head of the update.
    (parentHash : payload.parentHash = update.headBlockHash)
    -- The payload carries the RANDAO mix of the attributes.
    (randao : payload.prevRandao = attributes.prevRandao)
    -- The block's bid is built from that payload at the attributes' slot.
    (built : getExecutionPayloadBid state payload requests commitments
      (attributes.slotNumber (Nat.le_refl _)) recipient builderIndex value =
        .ok (block.body.signedExecutionPayloadBid (Nat.le_refl _)).message)
    -- The block carries the execution requests of the stored parent payload envelope.
    (parentRequests : ∀ envelope, (store.payloads (Nat.le_refl _))[head.root]? = some envelope →
        block.body.parentExecutionRequests (Nat.le_refl _) = envelope.executionRequests)
    -- The parent payload step succeeds on the post-upgrade state.
    (parent : processParentExecutionPayload config checks state (Nat.le_refl _) block.body =
      .ok parented)
    -- The block header step succeeds on `parented`.
    (headed : processBlockHeader parented block = .ok header)
    -- The withdrawals step succeeds on `header`.
    (withdrawn : processWithdrawals header (Nat.le_add_right 18 9) withdrawalsPayload = .ok after) :
    -- The bid step accepts the bid exactly when these four checks hold.
    checkExecutionPayloadBid config checks after (Nat.le_refl _)
        (block.body.signedExecutionPayloadBid (Nat.le_refl _)) = .ok () ↔
      -- The bid's builder check passes.
      checkBidBuilder config checks after (Nat.le_refl _)
          (block.body.signedExecutionPayloadBid (Nat.le_refl _)) = .ok () ∧
        -- The blob commitments fit the epoch's blob limit.
        commitments.data.size ≤
          (config.getBlobParameters (getCurrentEpoch after)).maxBlobsPerBlock.toNat ∧
        -- The payload block hash differs from its parent hash.
        payload.blockHash ≠ payload.parentHash ∧
        -- Reading the block root at the previous slot fits in 64 bits.
        state.slot.toNat - 1 + preset.SLOTS_PER_HISTORICAL_ROOT.toNat < 2 ^ 64 := by
  obtain ⟨distinct, -, recorded, started⟩ := firstGloasUpgrade_facts upgraded advanced distinctPre
  obtain ⟨rooted, -, builtParent, builtHash, builtRandao, -, -, -, builtSlot, -, -, builtBlobs⟩ :=
    getExecutionPayloadBid_eq_ok_iff.mp built
  have onHead : (block.body.signedExecutionPayloadBid (Nat.le_refl _)).message.parentBlockHash =
      update.headBlockHash := builtParent.trans parentHash
  have latestHash := latestBlockHash_of_first_gloas_proposal upgraded advanced distinctPre prepared
    full parentHash built parentRequests parent headed withdrawn
  obtain ⟨slotIs, -, mixed⟩ := slot_of_prepareExecutionPayloadGloas prepared distinct onHead
    (fun _ => parentRequests) parent headed withdrawn
  have parentKept := payloadInputs_processParentExecutionPayload parent
  have headerKept := payloadInputs_processBlockHeader headed
  have withdrawalsKept := payloadInputs_processWithdrawals withdrawn
  have slotKept : after.slot = state.slot :=
    withdrawalsKept.slot.trans (headerKept.slot.trans parentKept.slot)
  have rootsKept : after.blockRoots = state.blockRoots :=
    withdrawalsKept.blockRoots.trans (headerKept.blockRoots.trans parentKept.blockRoots)
  refine checkExecutionPayloadBid_ok_iff.trans ⟨?_, ?_⟩
  · rintro ⟨builder, blobs, -, -, -, fresh, rootRead, -⟩
    rw [builtBlobs] at blobs
    rw [builtHash, builtParent] at fresh
    have fits := (getBlockRootAtSlot_ok_iff.mp rootRead).2.1
    have := UInt64.lt_iff_toNat_lt.mp started
    rw [slotKept, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simp; omega))]
      at fits
    exact ⟨builder, blobs, fresh, by simpa using fits⟩
  · rintro ⟨builder, blobs, fresh, fits⟩
    have onLatest :
        (block.body.signedExecutionPayloadBid (Nat.le_refl _)).message.parentBlockHash =
          after.latestBlockHash (Nat.le_refl _) := by
      rw [latestHash, onHead]
    have onRoot : getBlockRootAtSlot after (after.slot - 1) =
        .ok (block.body.signedExecutionPayloadBid (Nat.le_refl _)).message.parentBlockRoot := by
      simpa [getBlockRootAtSlot, slotKept, rootsKept] using recorded fits _ rooted
    have onMix : getRandaoMix after (getCurrentEpoch after) =
        .ok (block.body.signedExecutionPayloadBid (Nat.le_refl _)).message.prevRandao := by
      rw [builtRandao, randao]
      exact mixed
    refine ⟨builder, ?_, builtSlot.trans slotIs, slotKept ▸ started, onLatest, ?_, onRoot, onMix⟩
    · rw [builtBlobs]
      exact blobs
    · rw [builtHash, builtParent]
      exact fresh

end Gloas

end EthLib.Engine
