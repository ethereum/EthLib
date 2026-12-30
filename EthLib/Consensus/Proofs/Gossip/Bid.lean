module

public import EthLib.Base.Except
public import EthLib.Base.Proofs.GasLimit
public import EthLib.Consensus.Gossip.Bid
public import EthLib.Base.Proofs.Uint64
public import EthLib.Networking.Proofs.Gossip.Validation
import EthLib.Base.Proofs.MapM

/-!
# Proofs: the topic of bids

The topic checks a bid in a fixed order, so its outcome is a chain of checks.

A bid is valid exactly when every check passes.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64 Networking.Gossip Networking.Gossip.ValidationResult

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}
  {seen : Seen} {store : Store preset fork} {gloas : .glamsterdam ≤ fork}
  {signed : SignedExecutionPayloadBid preset fork} {currentTimeMs : UInt64}

/-! ## The gas limit -/

/-- A compatible gas limit is within the bounds that the parent's limit sets.

The bounds are the parent's limit minus and plus a 1024th of it, less one.

The Gloas networking specification sets the 1024th, §Helpers, `is_gas_limit_target_compatible`. -/
theorem isGasLimitTargetCompatible_bounds {parent gasLimit target : UInt64}
    (compatible : isGasLimitTargetCompatible parent gasLimit target = .ok true) :
    parent.toNat - (parent.toNat / 1024 - 1) ≤ gasLimit.toNat ∧
      gasLimit.toNat ≤ parent.toNat + (parent.toNat / 1024 - 1) := by
  unfold isGasLimitTargetCompatible at compatible
  cases sum : maxGasLimitAfter parent with
  | error e => simp [sum, bind, Except.bind] at compatible
  | ok high =>
    simp only [sum, bind, Except.bind, pure, Except.pure, Except.ok.injEq, beq_iff_eq] at compatible
    rw [compatible]
    exact gasLimitToward_bounds parent.toNat target.toNat

/-- A compatible gas limit differs from a parent's limit of at least 1024 by less than its 1024th.

The Gloas networking specification sets the 1024th, §Helpers, `is_gas_limit_target_compatible`. -/
theorem isGasLimitTargetCompatible_close {parent gasLimit target : UInt64}
    (large : 1024 ≤ parent.toNat)
    (compatible : isGasLimitTargetCompatible parent gasLimit target = .ok true) :
    gasLimit.toNat < parent.toNat + parent.toNat / 1024 ∧
      parent.toNat < gasLimit.toNat + parent.toNat / 1024 := by
  have := isGasLimitTargetCompatible_bounds compatible
  omega

/-! ## Seen keys -/

/-- A valid bid adds one to the count of the bids of its builder for its slot and parents. -/
theorem executionPayloadBidCount_recordExecutionPayloadBid :
    (seen.recordExecutionPayloadBid signed).executionPayloadBidCount
        (signed.message.slot, signed.message.parentBlockHash, signed.message.parentBlockRoot,
          signed.message.builderIndex) =
      seen.executionPayloadBidCount (signed.message.slot, signed.message.parentBlockHash,
        signed.message.parentBlockRoot, signed.message.builderIndex) + 1 := by
  simp [Seen.recordExecutionPayloadBid, Seen.executionPayloadBidCount]

/-- After a valid bid, the best value for its slot and parents is its own value. -/
theorem bestExecutionPayloadBidFor_recordExecutionPayloadBid :
    (seen.recordExecutionPayloadBid signed).bestExecutionPayloadBidFor
        (signed.message.slot, signed.message.parentBlockHash, signed.message.parentBlockRoot) =
      some signed.message.value := by
  simp [Seen.recordExecutionPayloadBid, Seen.bestExecutionPayloadBidFor]

/-- A bid whose value does not beat the best value for its slot and parents is ignored. -/
theorem validateExecutionPayloadBid_of_not_best {best : Gwei}
    (recorded : seen.bestExecutionPayloadBidFor
      (signed.message.slot, signed.message.parentBlockHash, signed.message.parentBlockRoot) =
        some best)
    (low : signed.message.value ≤ best) :
    validateExecutionPayloadBid config checks seen store gloas signed currentTimeMs =
      .ok (.ignore "bid is not the highest value bid seen for this slot and parent") := by
  have notBelow : ¬best < signed.message.value := by
    rw [UInt64.lt_iff_toNat_lt]
    rw [UInt64.le_iff_toNat_le] at low
    omega
  simp [validateExecutionPayloadBid, recorded, notBelow, pure, Except.pure]

/-- A valid bid beats the best value recorded for its slot and parents, if there is one.

So the best value recorded for a slot and its parents only grows. -/
theorem lt_value_of_validateExecutionPayloadBid_eq_accept {best : Gwei}
    (valid : validateExecutionPayloadBid config checks seen store gloas signed currentTimeMs =
      .ok accept)
    (recorded : seen.bestExecutionPayloadBidFor
      (signed.message.slot, signed.message.parentBlockHash, signed.message.parentBlockRoot) =
        some best) :
    best < signed.message.value := by
  by_cases below : best < signed.message.value
  · exact below
  · have low : signed.message.value ≤ best := by
      rw [UInt64.lt_iff_toNat_lt] at below
      rw [UInt64.le_iff_toNat_le]
      omega
    rw [validateExecutionPayloadBid_of_not_best recorded low] at valid
    cases valid

/-! ## The head branch -/

/-- The result of the check of the head branch, once the head and its block are known. -/
theorem isBidCompatibleWithHead_eq_ok_iff {bid : ExecutionPayloadBid preset fork}
    -- A head node, its block and a result of the check.
    {head : ForkChoiceNode} {headBlock : BeaconBlock preset fork} {compatible : Bool}
    -- The fork choice gives the head `head`.
    (chosen : store.getHead config = .ok head)
    -- The store holds the block `headBlock` at the root of the head.
    (stored : store.blocks[head.root]? = some headBlock) :
    -- The check gives `compatible` exactly when the following holds.
    store.isBidCompatibleWithHead config gloas bid = .ok compatible ↔
      -- A bid on the parent of the head block, and on the payload it builds on, reorgs the head.
      if bid.parentBlockRoot = headBlock.parentRoot ∧ bid.parentBlockHash =
          (headBlock.body.signedExecutionPayloadBid gloas).message.parentBlockHash then
        -- Then the slot after the head block is `next`, with no overflow.
        ∃ next late equivocated, addChecked headBlock.slot 1 = .ok next ∧
          -- The test whether the head is late succeeds, with the answer `late`.
          store.isHeadLate head.root = .ok late ∧
          -- The test whether its proposer equivocated succeeds, with the answer `equivocated`.
          store.isProposerEquivocation head.root = .ok equivocated ∧
          -- The bid passes exactly when its slot is `next` and one of those answers is yes.
          (compatible = true ↔ next = bid.slot ∧ (late = true ∨ equivocated = true))
      -- Otherwise a bid on a block other than the head block fails.
      else if bid.parentBlockRoot ≠ head.root then compatible = false
      -- Otherwise the decision whether to build on the full head succeeds, with the answer `full`.
      else ∃ full, store.shouldBuildOnFull gloas head bid.slot = .ok full ∧
        -- The bid passes exactly when its parent payload is the one below.
        (compatible = true ↔ bid.parentBlockHash =
          -- With `full`, it is the payload of the head block.
          if full then (headBlock.body.signedExecutionPayloadBid gloas).message.blockHash
          -- Otherwise it is the payload that the head block builds on.
          else (headBlock.body.signedExecutionPayloadBid gloas).message.parentBlockHash) := by
  simp only [Store.isBidCompatibleWithHead, chosen, Store.block, stored, bind, Except.bind, pure,
    Except.pure]
  by_cases onParent : bid.parentBlockRoot = headBlock.parentRoot ∧ bid.parentBlockHash =
      (headBlock.body.signedExecutionPayloadBid gloas).message.parentBlockHash
  · simp only [onParent]
    cases added : addChecked headBlock.slot 1 with
    | error e => simp [Except.mapError]
    | ok next =>
      cases timely : store.isHeadLate head.root with
      | error e => simp [Except.mapError]
      | ok late =>
        cases equivocal : store.isProposerEquivocation head.root with
        | error e => simp [Except.mapError]
        | ok equivocated =>
          cases late <;> cases equivocated <;> cases compatible <;>
            simp [Except.mapError, *]
  · have notBoth : (bid.parentBlockRoot == headBlock.parentRoot &&
        bid.parentBlockHash ==
          (headBlock.body.signedExecutionPayloadBid gloas).message.parentBlockHash) = false := by
      simpa using onParent
    rw [ite_eq_right_of_eq_false _ _ (eq_false onParent), notBoth]
    by_cases onHead : bid.parentBlockRoot = head.root
    · cases computed : store.shouldBuildOnFull gloas head bid.slot with
      | error e => simp [onHead]
      | ok full => cases full <;> cases compatible <;> simp [onHead]
    · cases compatible <;> simp [onHead]

/-- A bid on the head branch builds on the head block, or on the parent of the head block. -/
theorem exists_head_of_isBidCompatibleWithHead {bid : ExecutionPayloadBid preset fork}
    -- The bid passes the check of the head branch.
    (compatible : store.isBidCompatibleWithHead config gloas bid = .ok true) :
    -- The fork choice gives a head `head`.
    ∃ head headBlock, store.getHead config = .ok head ∧
      -- The store holds the block `headBlock` at the root of the head.
      store.blocks[head.root]? = some headBlock ∧
      -- Either the bid builds on the head block.
      (bid.parentBlockRoot = head.root ∧
          -- Its parent payload is then the payload of the head block.
          (bid.parentBlockHash =
              (headBlock.body.signedExecutionPayloadBid gloas).message.blockHash ∨
            -- Or its parent payload is the one that the head block builds on.
            bid.parentBlockHash =
              (headBlock.body.signedExecutionPayloadBid gloas).message.parentBlockHash) ∨
        -- Or the bid builds on the parent of the head block.
        bid.parentBlockRoot = headBlock.parentRoot ∧
          -- Its parent payload is then the one that the head block builds on.
          bid.parentBlockHash =
            (headBlock.body.signedExecutionPayloadBid gloas).message.parentBlockHash ∧
          -- Its slot is the slot after the head block, with no overflow.
          addChecked headBlock.slot 1 = .ok bid.slot ∧
          -- The test whether the head is late succeeds, with the answer `late`.
          ∃ late equivocated, store.isHeadLate head.root = .ok late ∧
            -- The test whether its proposer equivocated succeeds, with the answer `equivocated`.
            store.isProposerEquivocation head.root = .ok equivocated ∧
            -- The head is late or its proposer equivocated.
            (late = true ∨ equivocated = true)) := by
  cases chosen : store.getHead config with
  | error e => simp [Store.isBidCompatibleWithHead, chosen, bind, Except.bind] at compatible
  | ok head =>
    cases stored : store.blocks[head.root]? with
    | none =>
      simp [Store.isBidCompatibleWithHead, chosen, Store.block, stored, bind, Except.bind,
        throw, throwThe, MonadExceptOf.throw] at compatible
    | some headBlock =>
      refine ⟨head, headBlock, rfl, stored, ?_⟩
      have value := (isBidCompatibleWithHead_eq_ok_iff chosen stored).mp compatible
      by_cases onParent : bid.parentBlockRoot = headBlock.parentRoot ∧ bid.parentBlockHash =
          (headBlock.body.signedExecutionPayloadBid gloas).message.parentBlockHash
      · -- A reorg needs the slot of the bid right after that of the head, and a late or
        -- equivocated head.
        rw [ite_eq_left_of_eq_true _ _ (eq_true onParent)] at value
        obtain ⟨next, late, equivocated, added, lateOk, equivocatedOk, reorg⟩ := value
        obtain ⟨rfl, either⟩ := reorg.mp rfl
        exact Or.inr ⟨onParent.1, onParent.2, added, late, equivocated, lateOk, equivocatedOk,
          either⟩
      · rw [ite_eq_right_of_eq_false _ _ (eq_false onParent)] at value
        by_cases onHead : bid.parentBlockRoot = head.root
        · simp only [onHead, ne_eq, not_true_eq_false, ↓reduceIte, true_iff] at value
          obtain ⟨full, -, hash⟩ := value
          refine Or.inl ⟨onHead, ?_⟩
          cases full
          · exact Or.inr (by simpa using hash)
          · exact Or.inl (by simpa using hash)
        · simp [onHead] at value

/-- A valid bid passes the check of the head branch. -/
theorem isBidCompatibleWithHead_of_validateExecutionPayloadBid_eq_accept
    (valid : validateExecutionPayloadBid config checks seen store gloas signed currentTimeMs =
      .ok accept) :
    store.isBidCompatibleWithHead config gloas signed.message = .ok true := by
  cases branch : store.isBidCompatibleWithHead config gloas signed.message with
  | ok onHead =>
    cases onHead
    · simp only [validateExecutionPayloadBid, branch, bind, Except.bind, pure, Except.pure,
        Except.mapError, ignoreUnless_andThenM, rejectUnless_andThenM, Bool.false_eq_true,
        ↓reduceIte] at valid
      repeat' split at valid
      all_goals simp at valid
    · rfl
  | error e =>
    simp only [validateExecutionPayloadBid, branch, bind, Except.bind, pure, Except.pure,
      Except.mapError, ignoreUnless_andThenM, rejectUnless_andThenM] at valid
    repeat' split at valid
    all_goals simp at valid

/-- A valid bid builds on the head block, or on the parent of the head block. -/
theorem exists_head_of_validateExecutionPayloadBid_eq_accept
    -- The topic accepts the bid.
    (valid : validateExecutionPayloadBid config checks seen store gloas signed currentTimeMs =
      .ok accept) :
    -- The fork choice gives a head `head`.
    ∃ head headBlock, store.getHead config = .ok head ∧
      -- The store holds the block `headBlock` at the root of the head.
      store.blocks[head.root]? = some headBlock ∧
      -- Either the bid builds on the head block.
      (signed.message.parentBlockRoot = head.root ∧
          -- Its parent payload is then the payload of the head block.
          (signed.message.parentBlockHash =
              (headBlock.body.signedExecutionPayloadBid gloas).message.blockHash ∨
            -- Or its parent payload is the one that the head block builds on.
            signed.message.parentBlockHash =
              (headBlock.body.signedExecutionPayloadBid gloas).message.parentBlockHash) ∨
        -- Or the bid builds on the parent of the head block.
        signed.message.parentBlockRoot = headBlock.parentRoot ∧
          -- Its parent payload is then the one that the head block builds on.
          signed.message.parentBlockHash =
            (headBlock.body.signedExecutionPayloadBid gloas).message.parentBlockHash ∧
          -- Its slot is the slot after the head block, with no overflow.
          addChecked headBlock.slot 1 = .ok signed.message.slot ∧
          -- The test whether the head is late succeeds, with the answer `late`.
          ∃ late equivocated, store.isHeadLate head.root = .ok late ∧
            -- The test whether its proposer equivocated succeeds, with the answer `equivocated`.
            store.isProposerEquivocation head.root = .ok equivocated ∧
            -- The head is late or its proposer equivocated.
            (late = true ∨ equivocated = true)) :=
  exists_head_of_isBidCompatibleWithHead
    (isBidCompatibleWithHead_of_validateExecutionPayloadBid_eq_accept valid)

/-! ## The exit of the builder -/

/-- The answer of the check whether the parent payload of a bid asks a builder to exit. -/
theorem builderMayExit_eq_ok_iff {state : BeaconState preset fork}
    -- A bid, a builder and an answer of the check.
    {bid : ExecutionPayloadBid preset fork} {builder : Builder} {exiting : Bool} :
    -- The check answers `exiting` exactly when the following holds.
    builderMayExit store gloas state bid builder = .ok exiting ↔
      -- If the bid builds on the block hash of the latest bid of the state, the following holds.
      if bid.parentBlockHash = (state.latestExecutionPayloadBid gloas).blockHash then
        -- The store keeps an envelope for the parent block of the bid.
        ∃ envelope, (store.payloads gloas)[bid.parentBlockRoot]? = some envelope ∧
          -- The answer is yes exactly when that envelope holds a matching request.
          (exiting = true ↔
            -- That request is one of the builder exit requests of the envelope.
            ∃ request ∈ (envelope.executionRequests.builderExits gloas).data,
              -- It has the key of the builder.
              request.pubkey = builder.pubkey ∧
                -- It comes from the execution address of the builder.
                request.sourceAddress = builder.executionAddress)
      -- A bid that does not build on the latest payload gets the answer no.
      else exiting = false := by
  unfold builderMayExit ExecutionRequests.exitsBuilder
  by_cases latest : bid.parentBlockHash = (state.latestExecutionPayloadBid gloas).blockHash
  · cases stored : (store.payloads gloas)[bid.parentBlockRoot]? with
    | none => simp [latest, throw, throwThe, MonadExceptOf.throw]
    | some envelope =>
      simp only [latest, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, pure, Except.pure,
        Except.ok.injEq, Option.some.injEq, exists_eq_left']
      cases exiting
      · simp only [Bool.false_eq_true, false_iff, Bool.eq_false_iff, ne_eq, List.any_eq_true,
          Bool.and_eq_true, beq_iff_eq, Array.mem_toList_iff]
      · simp only [true_iff, List.any_eq_true, Bool.and_eq_true, beq_iff_eq, Array.mem_toList_iff]
  · cases exiting <;> simp [latest, pure, Except.pure]

/-- The exit check fails exactly when it needs an envelope that the store lacks.

It needs one when the bid builds on the latest payload of the state.

The error then names the parent block of the bid as a payload not verified. -/
theorem builderMayExit_eq_error_iff {state : BeaconState preset fork}
    {bid : ExecutionPayloadBid preset fork} {builder : Builder} {e : ForkChoiceError} :
    builderMayExit store gloas state bid builder = .error e ↔
      bid.parentBlockHash = (state.latestExecutionPayloadBid gloas).blockHash ∧
        (store.payloads gloas)[bid.parentBlockRoot]? = none ∧
        e = .payloadNotVerified bid.parentBlockRoot := by
  unfold builderMayExit
  by_cases latest : bid.parentBlockHash = (state.latestExecutionPayloadBid gloas).blockHash
  · cases stored : (store.payloads gloas)[bid.parentBlockRoot]? with
    | none => simp [latest, throw, throwThe, MonadExceptOf.throw, eq_comm]
    | some envelope => simp [latest, pure, Except.pure]
  · simp [latest, pure, Except.pure]

/-- A valid bid finds its builder, its bid limit, its preferences and its parent gas limit. -/
private theorem steps_of_validateExecutionPayloadBid
    -- The topic accepts the bid.
    (valid : validateExecutionPayloadBid config checks seen store gloas signed currentTimeMs =
      .ok accept) :
    -- There are two states, a builder, a bid limit, then the reads that bind the preferences.
    ∃ state advanced builder limit,
      -- The store keeps the state `state` for the parent block of the bid.
      store.blockStates[signed.message.parentBlockRoot]? = some state ∧
        -- Processing the slots up to the slot of the bid takes `state` to `advanced`.
        processSlots config checks state signed.message.slot = .ok advanced ∧
        -- The builder index of the bid names the builder `builder` in `advanced`.
        (advanced.builders gloas).data[signed.message.builderIndex.toNat]? = some builder ∧
        -- The bid limit of that builder in `advanced` is `limit`.
        getBuilderBidLimit advanced gloas signed.message.builderIndex = .ok limit ∧
        -- The count of valid bids of the builder for the slot and parents is less than `limit`.
        seen.executionPayloadBidCount (signed.message.slot, signed.message.parentBlockHash,
          signed.message.parentBlockRoot, signed.message.builderIndex) < limit.toNat ∧
        -- The check whether the parent payload asks the builder to exit answers no.
        builderMayExit store gloas advanced signed.message builder = .ok false ∧
        -- The node found the preferences and the verified parent payload's gas limit.
        ∃ dependentRoot preferences parentGasLimit,
          -- The chain of the parent block gives the dependent root for the proposal epoch.
          store.getShufflingDependentRoot signed.message.parentBlockRoot
            (computeEpochAtSlot preset signed.message.slot) = .ok dependentRoot ∧
          -- The node has the preferences for the slot of the bid and that root.
          seen.proposerPreferencesFor (signed.message.slot, dependentRoot) = some preferences ∧
          -- The bid names the fee recipient in those preferences.
          signed.message.feeRecipient = preferences.feeRecipient ∧
          -- The store gives the gas limit of the verified payload with the parent hash.
          store.verifiedPayloadGasLimit gloas signed.message.parentBlockHash = some parentGasLimit ∧
          -- The bid takes the step from that limit toward the target in the preferences.
          isGasLimitTargetCompatible parentGasLimit signed.message.gasLimit
            preferences.targetGasLimit = .ok true := by
  unfold validateExecutionPayloadBid at valid
  replace valid := (andThenM_eq_ok_accept.mp valid).2
  obtain ⟨_, -, valid⟩ := bind_ok_iff.mp valid
  replace valid := (andThenM_eq_ok_accept.mp valid).2
  obtain ⟨_, -, valid⟩ := bind_ok_iff.mp valid
  replace valid := (andThenM_eq_ok_accept.mp valid).2
  replace valid := (andThenM_eq_ok_accept.mp valid).2
  replace valid := (andThenM_eq_ok_accept.mp valid).2
  replace valid := (andThenM_eq_ok_accept.mp valid).2
  cases known : store.blocks[signed.message.parentBlockRoot]? with
  | none => simp [known, pure, Except.pure] at valid
  | some _ =>
  simp only [known] at valid
  replace valid := (andThenM_eq_ok_accept.mp valid).2
  cases held : store.blockStates[signed.message.parentBlockRoot]? with
  | none => simp [held, pure, Except.pure] at valid
  | some state =>
  simp only [held] at valid
  obtain ⟨_, -, valid⟩ := bind_ok_iff.mp valid
  replace valid := (andThenM_eq_ok_accept.mp valid).2
  obtain ⟨dependentRoot, dependent, valid⟩ := bind_ok_iff.mp valid
  cases preferred : seen.proposerPreferencesFor (signed.message.slot, dependentRoot) with
  | none => simp [preferred, pure, Except.pure] at valid
  | some preferences =>
  simp only [preferred] at valid
  obtain ⟨fee, valid⟩ := andThenM_eq_ok_accept.mp valid
  cases payload : store.verifiedPayloadGasLimit gloas signed.message.parentBlockHash with
  | none => simp [payload, pure, Except.pure] at valid
  | some parentGasLimit =>
  simp only [payload] at valid
  obtain ⟨compatible, gas, valid⟩ := bind_ok_iff.mp valid
  obtain ⟨fits, valid⟩ := andThenM_eq_ok_accept.mp valid
  rw [ignoreUnless_eq_accept] at fits
  subst compatible
  obtain ⟨_, -, valid⟩ := bind_ok_iff.mp valid
  replace valid := (andThenM_eq_ok_accept.mp valid).2
  obtain ⟨_, -, valid⟩ := bind_ok_iff.mp valid
  replace valid := (andThenM_eq_ok_accept.mp valid).2
  obtain ⟨advanced, slots, valid⟩ := bind_ok_iff.mp valid
  cases found : (advanced.builders gloas).data[signed.message.builderIndex.toNat]? with
  | none => simp [found, pure, Except.pure] at valid
  | some builder =>
  simp only [found] at valid
  replace valid := (andThenM_eq_ok_accept.mp valid).2
  obtain ⟨_, -, valid⟩ := bind_ok_iff.mp valid
  replace valid := (andThenM_eq_ok_accept.mp valid).2
  obtain ⟨limit, bounded, valid⟩ := bind_ok_iff.mp valid
  have under := (andThenM_eq_ok_accept.mp valid).1
  -- The exit check runs only if the count is below the limit.
  replace valid := (andThenM_eq_ok_accept.mp valid).2
  obtain ⟨_, -, valid⟩ := bind_ok_iff.mp valid
  replace valid := (andThenM_eq_ok_accept.mp valid).2
  obtain ⟨exiting, exit, valid⟩ := bind_ok_iff.mp valid
  have staying := (andThenM_eq_ok_accept.mp valid).1
  refine ⟨state, advanced, builder, limit, rfl, mapError_ok_iff.mp slots, found,
    mapError_ok_iff.mp bounded, by simpa using under, ?_, dependentRoot, preferences,
    parentGasLimit, dependent, preferred, by simpa using fee, rfl, mapError_ok_iff.mp gas⟩
  cases exiting
  · exact exit
  · simp at staying

/-- For a valid bid, the exit check answers no. -/
theorem builderMayExit_of_validateExecutionPayloadBid_eq_accept
    -- The topic accepts the bid.
    (valid : validateExecutionPayloadBid config checks seen store gloas signed currentTimeMs =
      .ok accept) :
    -- There are two states and a builder.
    ∃ state advanced builder,
      -- The store keeps the state `state` for the parent block of the bid.
      store.blockStates[signed.message.parentBlockRoot]? = some state ∧
        -- Processing the slots up to the slot of the bid takes `state` to `advanced`.
        processSlots config checks state signed.message.slot = .ok advanced ∧
        -- The builder index of the bid names the builder `builder` in `advanced`.
        (advanced.builders gloas).data[signed.message.builderIndex.toNat]? = some builder ∧
        -- The check whether the parent payload asks that builder to exit answers no.
        builderMayExit store gloas advanced signed.message builder = .ok false := by
  obtain ⟨state, advanced, builder, _, held, slots, found, _, _, exit, -⟩ :=
    steps_of_validateExecutionPayloadBid valid
  exact ⟨state, advanced, builder, held, slots, found, exit⟩

/-- A valid bid names the fee recipient of its preferences and steps from its parent gas limit. -/
theorem exists_proposerPreferences_of_validateExecutionPayloadBid_eq_accept
    -- The topic accepts the bid.
    (valid : validateExecutionPayloadBid config checks seen store gloas signed currentTimeMs =
      .ok accept) :
    -- There are a dependent root, preferences and a parent gas limit.
    ∃ dependentRoot preferences parentGasLimit,
      -- The chain of the parent block gives the dependent root for the proposal epoch.
      store.getShufflingDependentRoot signed.message.parentBlockRoot
        (computeEpochAtSlot preset signed.message.slot) = .ok dependentRoot ∧
        -- The node has the preferences for the slot of the bid and that root.
        seen.proposerPreferencesFor (signed.message.slot, dependentRoot) = some preferences ∧
        -- The bid names the fee recipient in those preferences.
        signed.message.feeRecipient = preferences.feeRecipient ∧
        -- The store gives the gas limit of the verified payload with the parent hash.
        store.verifiedPayloadGasLimit gloas signed.message.parentBlockHash = some parentGasLimit ∧
        -- The bid takes the step from that limit toward the target in the preferences.
        isGasLimitTargetCompatible parentGasLimit signed.message.gasLimit
          preferences.targetGasLimit = .ok true := by
  obtain ⟨_, _, _, _, -, -, -, -, -, -, read⟩ := steps_of_validateExecutionPayloadBid valid
  exact read

/-- A valid bid finds its builder below its bid limit, so a full count admits no valid bid. -/
theorem lt_limit_of_validateExecutionPayloadBid_eq_accept
    -- The topic accepts the bid.
    (valid : validateExecutionPayloadBid config checks seen store gloas signed currentTimeMs =
      .ok accept) :
    -- There are two states and a bid limit.
    ∃ state advanced limit,
      -- The store keeps the state `state` for the parent block of the bid.
      store.blockStates[signed.message.parentBlockRoot]? = some state ∧
        -- Processing the slots up to the slot of the bid takes `state` to `advanced`.
        processSlots config checks state signed.message.slot = .ok advanced ∧
        -- The bid limit of the builder of the bid in `advanced` is `limit`.
        getBuilderBidLimit advanced gloas signed.message.builderIndex = .ok limit ∧
        -- The count of valid bids of the builder for the slot and parents is less than `limit`.
        seen.executionPayloadBidCount (signed.message.slot, signed.message.parentBlockHash,
          signed.message.parentBlockRoot, signed.message.builderIndex) < limit.toNat := by
  obtain ⟨state, advanced, _, limit, held, slots, _, bounded, under, _⟩ :=
    steps_of_validateExecutionPayloadBid valid
  exact ⟨state, advanced, limit, held, slots, bounded, under⟩

/-- After a valid bid, the count of its builder for its slot and parents is at most its limit. -/
theorem executionPayloadBidCount_le_limit_of_validateExecutionPayloadBid_eq_accept
    -- The topic accepts the bid.
    (valid : validateExecutionPayloadBid config checks seen store gloas signed currentTimeMs =
      .ok accept) :
    -- There are two states and a bid limit.
    ∃ state advanced limit,
      -- The store keeps the state `state` for the parent block of the bid.
      store.blockStates[signed.message.parentBlockRoot]? = some state ∧
        -- Processing the slots up to the slot of the bid takes `state` to `advanced`.
        processSlots config checks state signed.message.slot = .ok advanced ∧
        -- The bid limit of the builder of the bid in `advanced` is `limit`.
        getBuilderBidLimit advanced gloas signed.message.builderIndex = .ok limit ∧
        -- With the bid recorded, its builder has at most `limit` bids for its slot and parents.
        (seen.recordExecutionPayloadBid signed).executionPayloadBidCount (signed.message.slot,
          signed.message.parentBlockHash, signed.message.parentBlockRoot,
          signed.message.builderIndex) ≤ limit.toNat := by
  obtain ⟨state, advanced, limit, held, slots, bounded, under⟩ :=
    lt_limit_of_validateExecutionPayloadBid_eq_accept valid
  refine ⟨state, advanced, limit, held, slots, bounded, ?_⟩
  rw [executionPayloadBidCount_recordExecutionPayloadBid]
  omega

/-- For a valid bid on the latest payload, its parent envelope asks no exit of its builder. -/
theorem exists_envelope_of_validateExecutionPayloadBid_eq_accept
    -- The topic accepts the bid.
    (valid : validateExecutionPayloadBid config checks seen store gloas signed currentTimeMs =
      .ok accept) :
    -- There are two states and a builder.
    ∃ state advanced builder,
      -- The store keeps the state `state` for the parent block of the bid.
      store.blockStates[signed.message.parentBlockRoot]? = some state ∧
        -- Processing the slots up to the slot of the bid takes `state` to `advanced`.
        processSlots config checks state signed.message.slot = .ok advanced ∧
        -- The builder index of the bid names the builder `builder` in `advanced`.
        (advanced.builders gloas).data[signed.message.builderIndex.toNat]? = some builder ∧
        -- Suppose the bid builds on the block hash of the latest bid of `advanced`.
        (signed.message.parentBlockHash = (advanced.latestExecutionPayloadBid gloas).blockHash →
          -- Then the store holds the envelope of the parent block of the bid.
          ∃ envelope, (store.payloads gloas)[signed.message.parentBlockRoot]? = some envelope ∧
            -- Take any builder exit request of that envelope.
            ∀ request ∈ (envelope.executionRequests.builderExits gloas).data,
              -- Suppose it has the key of the builder.
              request.pubkey = builder.pubkey →
                -- Then it does not come from the execution address of the builder.
                request.sourceAddress ≠ builder.executionAddress) := by
  obtain ⟨state, advanced, builder, held, slots, found, exit⟩ :=
    builderMayExit_of_validateExecutionPayloadBid_eq_accept valid
  refine ⟨state, advanced, builder, held, slots, found, fun latest => ?_⟩
  have value := builderMayExit_eq_ok_iff.mp exit
  rw [ite_eq_left_of_eq_true _ _ (eq_true latest)] at value
  obtain ⟨envelope, stored, exits⟩ := value
  refine ⟨envelope, stored, fun request mem key address => ?_⟩
  simpa using exits.mpr ⟨request, mem, key, address⟩

/-! ## The chain of checks -/

section Chain

variable {timely onHead compatible active covered exiting valid : Bool}
  {parent : BeaconBlock preset fork} {state advanced : BeaconState preset fork}
  {lookahead : Epoch} {dependentRoot : Root} {preferences : ProposerPreferences}
  {parentGasLimit due : UInt64} {randao : Bytes32} {builder : Builder} {limit : UInt64}

/-- The outcome of a bid is its chain of checks, in order, once its inputs are computed. -/
theorem validateExecutionPayloadBid_eq
    -- The test whether the clock is in the slot of the bid or the slot before gives `timely`.
    (clock : store.isCurrentOrNextSlot config signed.message.slot currentTimeMs = .ok timely)
    -- The payload votes of the slot before the slot of the bid are due at `due` ms.
    (deadline : store.previousPayloadAttestationDueMs config signed.message.slot = .ok due)
    -- The store holds the parent block `parent` of the bid.
    (known : store.blocks[signed.message.parentBlockRoot]? = some parent)
    -- The store keeps the state `state` for the parent block.
    (held : store.blockStates[signed.message.parentBlockRoot]? = some state)
    -- The current epoch of `state` plus `MIN_SEED_LOOKAHEAD` is `lookahead`, with no overflow.
    (reach : addChecked (getCurrentEpoch state) preset.MIN_SEED_LOOKAHEAD = .ok lookahead)
    -- The dependent root of the epoch of the bid, on the chain of the parent, is `dependentRoot`.
    (dependent : store.getShufflingDependentRoot signed.message.parentBlockRoot
      (computeEpochAtSlot preset signed.message.slot) = .ok dependentRoot)
    -- The node holds the proposer preferences `preferences` for the slot and that root.
    (preferred : seen.proposerPreferencesFor (signed.message.slot, dependentRoot) =
      some preferences)
    -- The store's verified payload with the parent block hash has the gas limit `parentGasLimit`.
    (payload : store.verifiedPayloadGasLimit gloas signed.message.parentBlockHash =
      some parentGasLimit)
    -- The test whether the gas limit moves from `parentGasLimit` to the target gives `compatible`.
    (gas : isGasLimitTargetCompatible parentGasLimit signed.message.gasLimit
      preferences.targetGasLimit = .ok compatible)
    -- The check of the head branch gives `onHead`.
    (branch : store.isBidCompatibleWithHead config gloas signed.message = .ok onHead)
    -- The RANDAO mix of the current epoch of `state` is `randao`.
    (mix : getRandaoMix state (getCurrentEpoch state) = .ok randao)
    -- Processing the slots up to the slot of the bid takes `state` to `advanced`.
    (slots : processSlots config checks state signed.message.slot = .ok advanced)
    -- The builder index of the bid names the builder `builder` in `advanced`.
    (found : (advanced.builders gloas).data[signed.message.builderIndex.toNat]? = some builder)
    -- The test whether that builder is active in `advanced` gives `active`.
    (activity : isActiveBuilder advanced gloas signed.message.builderIndex = .ok active)
    -- The bid limit of that builder in `advanced` is `limit`.
    (bidLimit : getBuilderBidLimit advanced gloas signed.message.builderIndex = .ok limit)
    -- The test whether the balance of the builder covers the value of the bid gives `covered`.
    (funds : canBuilderCoverBid advanced gloas signed.message.builderIndex signed.message.value =
      .ok covered)
    -- The check whether the parent payload asks the builder to exit gives `exiting`.
    (exit : builderMayExit store gloas advanced signed.message builder = .ok exiting)
    -- The check of the signature of the builder on the bid gives `valid`.
    (signature : verifyExecutionPayloadBidSignature config checks advanced gloas signed =
      .ok valid) :
    -- The topic gives the outcome of the checks below, in order.
    validateExecutionPayloadBid config checks seen store gloas signed currentTimeMs =
      -- IGNORE unless the value of the bid beats any best value seen for its slot and parents.
      .ok ((ignoreUnless ((seen.bestExecutionPayloadBidFor (signed.message.slot,
            signed.message.parentBlockHash, signed.message.parentBlockRoot)).all
            (· < signed.message.value))
          "bid is not the highest value bid seen for this slot and parent").andThen fun _ =>
        -- IGNORE unless the clock is in the slot of the bid or in the slot before it.
        (ignoreUnless timely "bid's slot is not the current or next slot").andThen fun _ =>
        -- IGNORE unless the clock is at or after `due`.
        (ignoreUnless (decide (due ≤ currentTimeMs))
          "bid is received before the payload attestation deadline").andThen fun _ =>
        -- REJECT unless the execution payment of the bid is 0.
        (rejectUnless (signed.message.executionPayment == 0)
          "bid's execution payment must be zero").andThen fun _ =>
        -- REJECT when the block hash of the bid is its parent block hash.
        (rejectUnless (signed.message.blockHash != signed.message.parentBlockHash)
          "bid's block hash equals its parent block hash").andThen fun _ =>
        -- REJECT unless it commits to at most the most blobs per block at the epoch of the bid.
        (rejectUnless (signed.message.blobKzgCommitments.data.size ≤
            (config.getBlobParameters
              (computeEpochAtSlot preset signed.message.slot)).maxBlobsPerBlock.toNat)
          "too many blob kzg commitments").andThen fun _ =>
        -- REJECT unless the parent block is at an earlier slot than the bid.
        (rejectUnless (parent.slot < signed.message.slot)
          "bid's slot is not higher than its parent's slot").andThen fun _ =>
        -- IGNORE unless the epoch of the bid is at most `lookahead`.
        (ignoreUnless (computeEpochAtSlot preset signed.message.slot ≤ lookahead)
          "bid's slot is past the parent's proposer lookahead").andThen fun _ =>
        -- IGNORE unless the fee recipient of the bid is the one of the preferences.
        (ignoreUnless (signed.message.feeRecipient == preferences.feeRecipient)
          "bid's fee recipient does not match the proposer's preference").andThen fun _ =>
        -- IGNORE unless the gas limit is compatible with the target.
        (ignoreUnless compatible
          "bid's gas limit is not compatible with the proposer's target").andThen fun _ =>
        -- IGNORE unless the bid builds on the branch of the head.
        (ignoreUnless onHead "bid is not compatible with the current head branch").andThen
          fun _ =>
        -- REJECT unless the RANDAO mix of the bid is `randao`.
        (rejectUnless (signed.message.prevRandao == randao)
          "bid's previous randao is incorrect").andThen fun _ =>
        -- REJECT unless the builder is a payload builder.
        (rejectUnless (builder.version == PAYLOAD_BUILDER_VERSION)
          "builder is not a payload builder").andThen fun _ =>
        -- REJECT unless the builder is active.
        (rejectUnless active "builder is not active").andThen fun _ =>
        -- IGNORE unless the builder has fewer valid bids for the slot and parents than `limit`.
        (ignoreUnless (decide (seen.executionPayloadBidCount (signed.message.slot,
            signed.message.parentBlockHash, signed.message.parentBlockRoot,
            signed.message.builderIndex) < limit.toNat))
          "builder has reached its bid limit for this slot and parent").andThen fun _ =>
        -- IGNORE unless the balance of the builder covers the value of the bid.
        (ignoreUnless covered "builder cannot cover bid value").andThen fun _ =>
        -- IGNORE when the parent payload asks to exit the builder.
        (ignoreUnless (!exiting) "builder may exit").andThen fun _ =>
        -- REJECT unless the builder signed the bid.
        rejectUnless valid "invalid bid signature") := by
  unfold validateExecutionPayloadBid
  simp only [clock, deadline, known, held, reach, dependent, preferred, payload, gas, branch, mix,
    slots, found, activity, bidLimit, funds, exit, signature, bind, Except.bind, pure,
    Except.pure, Except.mapError, ignoreUnless_andThenM, ignoreUnless_andThen,
    rejectUnless_andThenM,
    rejectUnless_andThen, apply_ite (Except.ok (ε := ForkChoiceError))]

/-- Once its inputs are computed, a bid is valid exactly when every check passes. -/
theorem validateExecutionPayloadBid_eq_accept
    -- The test whether the clock is in the slot of the bid or the slot before gives `timely`.
    (clock : store.isCurrentOrNextSlot config signed.message.slot currentTimeMs = .ok timely)
    -- The payload votes of the slot before the slot of the bid are due at `due` ms.
    (deadline : store.previousPayloadAttestationDueMs config signed.message.slot = .ok due)
    -- The store holds the parent block `parent` of the bid.
    (known : store.blocks[signed.message.parentBlockRoot]? = some parent)
    -- The store keeps the state `state` for the parent block.
    (held : store.blockStates[signed.message.parentBlockRoot]? = some state)
    -- The current epoch of `state` plus `MIN_SEED_LOOKAHEAD` is `lookahead`, with no overflow.
    (reach : addChecked (getCurrentEpoch state) preset.MIN_SEED_LOOKAHEAD = .ok lookahead)
    -- The dependent root of the epoch of the bid, on the chain of the parent, is `dependentRoot`.
    (dependent : store.getShufflingDependentRoot signed.message.parentBlockRoot
      (computeEpochAtSlot preset signed.message.slot) = .ok dependentRoot)
    -- The node holds the proposer preferences `preferences` for the slot and that root.
    (preferred : seen.proposerPreferencesFor (signed.message.slot, dependentRoot) =
      some preferences)
    -- The store's verified payload with the parent block hash has the gas limit `parentGasLimit`.
    (payload : store.verifiedPayloadGasLimit gloas signed.message.parentBlockHash =
      some parentGasLimit)
    -- The test whether the gas limit moves from `parentGasLimit` to the target gives `compatible`.
    (gas : isGasLimitTargetCompatible parentGasLimit signed.message.gasLimit
      preferences.targetGasLimit = .ok compatible)
    -- The check of the head branch gives `onHead`.
    (branch : store.isBidCompatibleWithHead config gloas signed.message = .ok onHead)
    -- The RANDAO mix of the current epoch of `state` is `randao`.
    (mix : getRandaoMix state (getCurrentEpoch state) = .ok randao)
    -- Processing the slots up to the slot of the bid takes `state` to `advanced`.
    (slots : processSlots config checks state signed.message.slot = .ok advanced)
    -- The builder index of the bid names the builder `builder` in `advanced`.
    (found : (advanced.builders gloas).data[signed.message.builderIndex.toNat]? = some builder)
    -- The test whether that builder is active in `advanced` gives `active`.
    (activity : isActiveBuilder advanced gloas signed.message.builderIndex = .ok active)
    -- The bid limit of that builder in `advanced` is `limit`.
    (bidLimit : getBuilderBidLimit advanced gloas signed.message.builderIndex = .ok limit)
    -- The test whether the balance of the builder covers the value of the bid gives `covered`.
    (funds : canBuilderCoverBid advanced gloas signed.message.builderIndex signed.message.value =
      .ok covered)
    -- The check whether the parent payload asks the builder to exit gives `exiting`.
    (exit : builderMayExit store gloas advanced signed.message builder = .ok exiting)
    -- The check of the signature of the builder on the bid gives `valid`.
    (signature : verifyExecutionPayloadBidSignature config checks advanced gloas signed =
      .ok valid) :
    -- The topic accepts the bid exactly when every check below passes.
    validateExecutionPayloadBid config checks seen store gloas signed currentTimeMs = .ok accept ↔
      -- The value of the bid beats the best value seen for its slot and parents, if any.
      (seen.bestExecutionPayloadBidFor (signed.message.slot, signed.message.parentBlockHash,
          signed.message.parentBlockRoot)).all (· < signed.message.value) = true ∧
        -- The clock is in the slot of the bid or in the slot before it.
        timely = true ∧
        -- The clock is at or after `due`.
        due ≤ currentTimeMs ∧
        -- The execution payment of the bid is 0.
        signed.message.executionPayment = 0 ∧
        -- The block hash of the bid is not its parent block hash.
        signed.message.blockHash ≠ signed.message.parentBlockHash ∧
        -- The bid commits to at most the most blobs per block at its epoch.
        signed.message.blobKzgCommitments.data.size ≤
          (config.getBlobParameters
            (computeEpochAtSlot preset signed.message.slot)).maxBlobsPerBlock.toNat ∧
        -- The parent block is at an earlier slot than the bid.
        parent.slot < signed.message.slot ∧
        -- The epoch of the bid is at most `lookahead`.
        computeEpochAtSlot preset signed.message.slot ≤ lookahead ∧
        -- The fee recipient of the bid is the one of the preferences.
        signed.message.feeRecipient = preferences.feeRecipient ∧
        -- The gas limit is compatible with the target.
        compatible = true ∧
        -- The bid builds on the branch of the head.
        onHead = true ∧
        -- The RANDAO mix of the bid is `randao`.
        signed.message.prevRandao = randao ∧
        -- The builder is a payload builder.
        builder.version = PAYLOAD_BUILDER_VERSION ∧
        -- The builder is active.
        active = true ∧
        -- The builder has fewer valid bids for the slot and parents than `limit`.
        seen.executionPayloadBidCount (signed.message.slot, signed.message.parentBlockHash,
          signed.message.parentBlockRoot, signed.message.builderIndex) < limit.toNat ∧
        -- The balance of the builder covers the value of the bid.
        covered = true ∧
        -- The parent payload does not ask to exit the builder.
        exiting = false ∧
        -- The builder signed the bid.
        valid = true := by
  rw [validateExecutionPayloadBid_eq clock deadline known held reach dependent preferred payload gas
    branch mix slots found activity bidLimit funds exit signature]
  simp only [Except.ok.injEq, andThen_eq_accept, ignoreUnless_eq_accept, rejectUnless_eq_accept]
  simp

/-- Once its inputs are computed, a bid is ignored only when an ignore check fails. -/
theorem validateExecutionPayloadBid_ignored {reason : String}
    -- The test whether the clock is in the slot of the bid or the slot before gives `timely`.
    (clock : store.isCurrentOrNextSlot config signed.message.slot currentTimeMs = .ok timely)
    -- The payload votes of the slot before the slot of the bid are due at `due` ms.
    (deadline : store.previousPayloadAttestationDueMs config signed.message.slot = .ok due)
    -- The store holds the parent block `parent` of the bid.
    (known : store.blocks[signed.message.parentBlockRoot]? = some parent)
    -- The store keeps the state `state` for the parent block.
    (held : store.blockStates[signed.message.parentBlockRoot]? = some state)
    -- The current epoch of `state` plus `MIN_SEED_LOOKAHEAD` is `lookahead`, with no overflow.
    (reach : addChecked (getCurrentEpoch state) preset.MIN_SEED_LOOKAHEAD = .ok lookahead)
    -- The dependent root of the epoch of the bid, on the chain of the parent, is `dependentRoot`.
    (dependent : store.getShufflingDependentRoot signed.message.parentBlockRoot
      (computeEpochAtSlot preset signed.message.slot) = .ok dependentRoot)
    -- The node holds the proposer preferences `preferences` for the slot and that root.
    (preferred : seen.proposerPreferencesFor (signed.message.slot, dependentRoot) =
      some preferences)
    -- The store's verified payload with the parent block hash has the gas limit `parentGasLimit`.
    (payload : store.verifiedPayloadGasLimit gloas signed.message.parentBlockHash =
      some parentGasLimit)
    -- The test whether the gas limit moves from `parentGasLimit` to the target gives `compatible`.
    (gas : isGasLimitTargetCompatible parentGasLimit signed.message.gasLimit
      preferences.targetGasLimit = .ok compatible)
    -- The check of the head branch gives `onHead`.
    (branch : store.isBidCompatibleWithHead config gloas signed.message = .ok onHead)
    -- The RANDAO mix of the current epoch of `state` is `randao`.
    (mix : getRandaoMix state (getCurrentEpoch state) = .ok randao)
    -- Processing the slots up to the slot of the bid takes `state` to `advanced`.
    (slots : processSlots config checks state signed.message.slot = .ok advanced)
    -- The builder index of the bid names the builder `builder` in `advanced`.
    (found : (advanced.builders gloas).data[signed.message.builderIndex.toNat]? = some builder)
    -- The test whether that builder is active in `advanced` gives `active`.
    (activity : isActiveBuilder advanced gloas signed.message.builderIndex = .ok active)
    -- The bid limit of that builder in `advanced` is `limit`.
    (bidLimit : getBuilderBidLimit advanced gloas signed.message.builderIndex = .ok limit)
    -- The test whether the balance of the builder covers the value of the bid gives `covered`.
    (funds : canBuilderCoverBid advanced gloas signed.message.builderIndex signed.message.value =
      .ok covered)
    -- The check whether the parent payload asks the builder to exit gives `exiting`.
    (exit : builderMayExit store gloas advanced signed.message builder = .ok exiting)
    -- The check of the signature of the builder on the bid gives `valid`.
    (signature : verifyExecutionPayloadBidSignature config checks advanced gloas signed =
      .ok valid)
    -- The topic ignores the bid for `reason`.
    (ignored : validateExecutionPayloadBid config checks seen store gloas signed currentTimeMs =
      .ok (.ignore reason)) :
    -- The value of the bid does not beat the best value seen for its slot and parents.
    (seen.bestExecutionPayloadBidFor (signed.message.slot, signed.message.parentBlockHash,
          signed.message.parentBlockRoot)).all (· < signed.message.value) = false ∨
        -- Or the clock is neither in the slot of the bid nor in the slot before it.
        timely = false ∨
        -- Or the clock is before `due`.
        currentTimeMs < due ∨
        -- Or the epoch of the bid is past `lookahead`.
        lookahead < computeEpochAtSlot preset signed.message.slot ∨
        -- Or the fee recipient of the bid is not the one of the preferences.
        signed.message.feeRecipient ≠ preferences.feeRecipient ∨
        -- Or the gas limit is not compatible with the target.
        compatible = false ∨
        -- Or the bid does not build on the branch of the head.
        onHead = false ∨
        -- Or the builder has at least `limit` valid bids for the slot and parents.
        limit.toNat ≤ seen.executionPayloadBidCount (signed.message.slot,
          signed.message.parentBlockHash, signed.message.parentBlockRoot,
          signed.message.builderIndex) ∨
        -- Or the balance of the builder does not cover the value of the bid.
        covered = false ∨
        -- Or the parent payload asks to exit the builder.
        exiting = true := by
  rw [validateExecutionPayloadBid_eq clock deadline known held reach dependent preferred payload gas
    branch mix slots found activity bidLimit funds exit signature] at ignored
  refine Classical.byContradiction fun none => ?_
  simp only [not_or, Bool.not_eq_false, Bool.not_eq_true, ne_eq, Decidable.not_not,
    UInt64.not_lt] at none
  obtain ⟨best, current, onTime, inside, fee, gasOk, branchOk, underLimit, coveredOk, staying⟩ :=
    none
  simp only [Except.ok.injEq, ignoreUnless_andThen, rejectUnless_andThen, best, current, onTime,
    inside, fee, gasOk, branchOk, coveredOk, staying, beq_self_eq_true, decide_true,
    Bool.not_false, ite_true] at ignored
  repeat' split at ignored
  all_goals cases valid <;> simp_all [rejectUnless]

end Chain

end EthLib.Consensus
