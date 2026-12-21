module

public import EthLib.Base.Except
public import EthLib.Base.Proofs.GasLimit
public import EthLib.Consensus.Gossip.Bid
public import EthLib.Consensus.Proofs.Containers.Forked
public import EthLib.Consensus.Proofs.ForkChoice.Ghost
public import EthLib.Consensus.Proofs.ForkChoice.Store
public import EthLib.Base.Proofs.Uint64
public import EthLib.Networking.Proofs.Gossip.Validation

/-!
# Proofs: the topic of bids

The topic checks a bid in a fixed order, so its outcome is a chain of checks.

A bid is valid exactly when every check passes.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64 Networking.Gossip Networking.Gossip.ValidationResult

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}
  {seen : Seen} {store : Store preset} {gloas : .glamsterdam ≤ fork}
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

/-! ## The gas limit of the parent payload -/

/-- The walk back reads the payload that a block before Gloas holds, at any step. -/
theorem Store.heldPayloadGasLimitBack_succ_of_lt_gloas {hash : Hash32} {steps : Nat}
    {block : ForkedBeaconBlock preset} (before : block.fork < .glamsterdam) :
    store.heldPayloadGasLimitBack hash (steps + 1) block = block.heldPayloadGasLimit hash := by
  have notGloas : ¬ Fork.glamsterdam ≤ block.fork := Nat.not_le_of_lt before
  simp [Store.heldPayloadGasLimitBack, notGloas]

/-- From Gloas, the walk back goes to the parent block when the bid builds on the hash.

Otherwise it finds no gas limit. -/
theorem Store.heldPayloadGasLimitBack_succ_of_gloas {hash : Hash32} {steps : Nat}
    {block : ForkedBeaconBlock preset} (gloas : .glamsterdam ≤ block.fork) :
    store.heldPayloadGasLimitBack hash (steps + 1) block =
      if block.bidParentBlockHash = some hash then
        store.blocks[block.parentRoot]?.bind (store.heldPayloadGasLimitBack hash steps)
      else none := by
  simp [Store.heldPayloadGasLimitBack, gloas]

/-- Take a store whose known blocks sit at higher slots than their known parents.

From a known block, a walk back of more steps than its slot finds the same gas limit.

Each step goes to a parent at a lower slot, so the slot bounds the steps the walk takes. -/
theorem Store.heldPayloadGasLimitBack_of_slot_lt (below : store.ParentsBelow) {hash : Hash32} :
    ∀ (steps more : Nat) {root : Root} {block : ForkedBeaconBlock preset},
      store.blocks[root]? = some block → block.slot.toNat < steps →
        block.slot.toNat < more →
        store.heldPayloadGasLimitBack hash more block =
          store.heldPayloadGasLimitBack hash steps block
  | 0, _, _, _, _, short, _ => absurd short (Nat.not_lt_zero _)
  | _, 0, _, _, _, _, short => absurd short (Nat.not_lt_zero _)
  | steps + 1, more + 1, root, block, known, enough, enoughMore => by
    by_cases gloas : .glamsterdam ≤ block.fork
    · rw [Store.heldPayloadGasLimitBack_succ_of_gloas gloas,
        Store.heldPayloadGasLimitBack_succ_of_gloas gloas]
      split
      · cases parentKnown : store.blocks[block.parentRoot]? with
        | none => rfl
        | some parent =>
          -- The parent sits at a lower slot, so both walks have steps left past its slot.
          have lower := UInt64.lt_iff_toNat_lt.mp (below root block parent known parentKnown)
          exact Store.heldPayloadGasLimitBack_of_slot_lt below steps more parentKnown
            (by omega) (by omega)
      · rfl
    · rw [Store.heldPayloadGasLimitBack_succ_of_lt_gloas (Nat.lt_of_not_le gloas),
        Store.heldPayloadGasLimitBack_succ_of_lt_gloas (Nat.lt_of_not_le gloas)]

/-- Take a store whose known blocks sit at higher slots than their known parents.

From a known block, any walk back longer than its slot finds the same gas limit.

That is the walk of the topic, which takes one more step than the slot. -/
theorem Store.heldPayloadGasLimitBack_of_le (below : store.ParentsBelow) {hash : Hash32}
    {steps : Nat} {root : Root} {block : ForkedBeaconBlock preset}
    (known : store.blocks[root]? = some block) (enough : block.slot.toNat + 1 ≤ steps) :
    store.heldPayloadGasLimitBack hash steps block =
      store.heldPayloadGasLimitBack hash (block.slot.toNat + 1) block :=
  Store.heldPayloadGasLimitBack_of_slot_lt below _ _ known (by omega) (by omega)

/-- A parent block before Gloas gives the gas limit of the payload that it holds. -/
theorem Seen.parentGasLimitFor_of_lt_gloas {hash : Hash32} {parent : ForkedBeaconBlock preset}
    (before : parent.fork < .glamsterdam) :
    seen.parentGasLimitFor store parent hash = parent.heldPayloadGasLimit hash := by
  have notGloas : ¬ Fork.glamsterdam ≤ parent.fork := Nat.not_le_of_lt before
  simp [Seen.parentGasLimitFor, notGloas, Store.heldPayloadGasLimitBack_succ_of_lt_gloas before]

/-- From Gloas, a parent block gives the gas limit of a valid envelope with the hash. -/
theorem Seen.parentGasLimitFor_of_envelope {hash : Hash32} {parent : ForkedBeaconBlock preset}
    {gasLimit : UInt64} (gloas : .glamsterdam ≤ parent.fork)
    (envelope : seen.executionPayloadGasLimitFor hash = some gasLimit) :
    seen.parentGasLimitFor store parent hash = some gasLimit := by
  simp [Seen.parentGasLimitFor, gloas, envelope]

/-- From Gloas, with no valid envelope with the hash, a parent block walks back through the store.

The walk takes one more step than the slot of the parent block. -/
theorem Seen.parentGasLimitFor_of_gloas_of_none {hash : Hash32}
    {parent : ForkedBeaconBlock preset} (gloas : .glamsterdam ≤ parent.fork)
    (none : seen.executionPayloadGasLimitFor hash = none) :
    seen.parentGasLimitFor store parent hash =
      store.heldPayloadGasLimitBack hash (parent.slot.toNat + 1) parent := by
  simp [Seen.parentGasLimitFor, gloas, none]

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
    {head : ForkChoiceNode} {headFork : Fork} {headBlock : BeaconBlock preset headFork}
    {compatible : Bool} (headGloas : .glamsterdam ≤ headFork)
    -- The fork choice gives the head `head`.
    (chosen : store.getHead config fork = .ok head)
    -- The store holds the block `headBlock` at the root of the head.
    (stored : store.blocks[head.root]? = some ⟨headFork, headBlock⟩) :
    -- The check gives `compatible` exactly when the following holds.
    store.isBidCompatibleWithHead config gloas bid = .ok compatible ↔
      -- A bid on the parent of the head block, and on the payload it builds on, reorgs the head.
      if bid.parentBlockRoot = headBlock.parentRoot ∧ bid.parentBlockHash =
          (headBlock.body.signedExecutionPayloadBid headGloas).message.parentBlockHash then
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
      else ∃ full, store.shouldBuildOnFull head bid.slot = .ok full ∧
        -- The bid passes exactly when its parent payload is the one below.
        (compatible = true ↔ bid.parentBlockHash =
          -- With `full`, it is the payload of the head block.
          if full then (headBlock.body.signedExecutionPayloadBid headGloas).message.blockHash
          -- Otherwise it is the payload that the head block builds on.
          else (headBlock.body.signedExecutionPayloadBid headGloas).message.parentBlockHash) := by
  simp only [Store.isBidCompatibleWithHead, chosen, Store.block, stored, headGloas, ↓reduceDIte,
    bind, Except.bind, pure, Except.pure]
  by_cases onParent : bid.parentBlockRoot = headBlock.parentRoot ∧ bid.parentBlockHash =
      (headBlock.body.signedExecutionPayloadBid headGloas).message.parentBlockHash
  · have both : (bid.parentBlockRoot == headBlock.parentRoot &&
        bid.parentBlockHash ==
          (headBlock.body.signedExecutionPayloadBid headGloas).message.parentBlockHash) = true := by
      simpa using onParent
    simp only [onParent]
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
          (headBlock.body.signedExecutionPayloadBid headGloas).message.parentBlockHash) =
          false := by
      simpa using onParent
    rw [ite_eq_right_of_eq_false _ _ (eq_false onParent), notBoth]
    by_cases onHead : bid.parentBlockRoot = head.root
    · cases computed : store.shouldBuildOnFull head bid.slot with
      | error e => simp [onHead]
      | ok full => cases full <;> cases compatible <;> simp [onHead]
    · cases compatible <;> simp [onHead]

/-- The check of the head branch on a head block before Gloas.

From Bellatrix the head block holds its payload.

A bid on the parent of the head block, and on the parent hash of that payload, reorgs it.

It passes exactly when its slot follows the head's and the head is late or its proposer equivocated.

Otherwise the bid passes exactly when it builds on the head block and on the hash of its payload.

Before Bellatrix no bid passes. -/
theorem isBidCompatibleWithHead_eq_ok_iff_of_lt_gloas {bid : ExecutionPayloadBid preset fork}
    {head : ForkChoiceNode} {headFork : Fork} {headBlock : BeaconBlock preset headFork}
    {compatible : Bool} (headBefore : headFork < .glamsterdam)
    (chosen : store.getHead config fork = .ok head)
    (stored : store.blocks[head.root]? = some ⟨headFork, headBlock⟩) :
    store.isBidCompatibleWithHead config gloas bid = .ok compatible ↔
      if bellatrix : .bellatrix ≤ headFork then
        if bid.parentBlockRoot = headBlock.parentRoot ∧ bid.parentBlockHash =
            (headBlock.body.executionPayload ⟨bellatrix, headBefore⟩).parentHash then
          ∃ next late equivocated, addChecked headBlock.slot 1 = .ok next ∧
            store.isHeadLate head.root = .ok late ∧
            store.isProposerEquivocation head.root = .ok equivocated ∧
            (compatible = true ↔ next = bid.slot ∧ (late = true ∨ equivocated = true))
        else (compatible = true ↔ bid.parentBlockRoot = head.root ∧ bid.parentBlockHash =
          (headBlock.body.executionPayload ⟨bellatrix, headBefore⟩).blockHash)
      else compatible = false := by
  have notGloas : ¬ .glamsterdam ≤ headFork := Nat.not_le_of_lt headBefore
  simp only [Store.isBidCompatibleWithHead, chosen, Store.block, stored, notGloas, ↓reduceDIte,
    bind, Except.bind, pure, Except.pure]
  by_cases bellatrix : .bellatrix ≤ headFork
  · simp only [bellatrix, ↓reduceDIte]
    by_cases onParent : bid.parentBlockRoot = headBlock.parentRoot ∧ bid.parentBlockHash =
        (headBlock.body.executionPayload ⟨bellatrix, headBefore⟩).parentHash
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
            (headBlock.body.executionPayload ⟨bellatrix, headBefore⟩).parentHash) = false := by
        simpa using onParent
      rw [ite_eq_right_of_eq_false _ _ (eq_false onParent), notBoth]
      cases compatible <;> simp
  · cases compatible <;> simp [bellatrix]

/-- A bid on the head branch builds on the head block, or on the parent of the head block. -/
theorem exists_head_of_isBidCompatibleWithHead {bid : ExecutionPayloadBid preset fork}
    -- The bid passes the check of the head branch.
    (compatible : store.isBidCompatibleWithHead config gloas bid = .ok true) :
    -- The fork choice gives a head `head`.
    ∃ head headBlock, store.getHead config fork = .ok head ∧
      -- The store holds the block `headBlock` at the root of the head.
      store.blocks[head.root]? = some headBlock ∧
      -- From Gloas, at the fork of the head block:
      (∀ headGloas : .glamsterdam ≤ headBlock.fork,
        -- Either the bid builds on the head block.
        (bid.parentBlockRoot = head.root ∧
            -- Its parent payload is then the payload of the head block.
            (bid.parentBlockHash =
                (headBlock.value.body.signedExecutionPayloadBid headGloas).message.blockHash ∨
              -- Or its parent payload is the one that the head block builds on.
              bid.parentBlockHash = (headBlock.value.body.signedExecutionPayloadBid
                headGloas).message.parentBlockHash) ∨
          -- Or the bid builds on the parent of the head block.
          bid.parentBlockRoot = headBlock.value.parentRoot ∧
            -- Its parent payload is then the one that the head block builds on.
            bid.parentBlockHash =
              (headBlock.value.body.signedExecutionPayloadBid headGloas).message.parentBlockHash ∧
            -- Its slot is the slot after the head block, with no overflow.
            addChecked headBlock.value.slot 1 = .ok bid.slot ∧
            -- The test whether the head is late succeeds, with the answer `late`.
            (∃ late equivocated, store.isHeadLate head.root = .ok late ∧
              -- The test whether its proposer equivocated succeeds, with the answer `equivocated`.
              store.isProposerEquivocation head.root = .ok equivocated ∧
              -- The head is late or its proposer equivocated.
              (late = true ∨ equivocated = true)))) ∧
      -- Before Gloas, at the fork of the head block, which is from Bellatrix on:
      (∀ headBefore : headBlock.fork < .glamsterdam, ∃ bellatrix : .bellatrix ≤ headBlock.fork,
        -- Either the bid builds on the head block and on its execution payload.
        (bid.parentBlockRoot = head.root ∧ bid.parentBlockHash =
            (headBlock.value.body.executionPayload ⟨bellatrix, headBefore⟩).blockHash) ∨
          -- Or the bid builds on the parent of the head block.
          bid.parentBlockRoot = headBlock.value.parentRoot ∧
            -- Its parent payload is then the parent of the payload of the head block.
            bid.parentBlockHash =
              (headBlock.value.body.executionPayload ⟨bellatrix, headBefore⟩).parentHash ∧
            -- Its slot is the slot after the head block, with no overflow.
            addChecked headBlock.value.slot 1 = .ok bid.slot ∧
            -- The test whether the head is late succeeds, with the answer `late`.
            (∃ late equivocated, store.isHeadLate head.root = .ok late ∧
              -- The test whether its proposer equivocated succeeds, with the answer `equivocated`.
              store.isProposerEquivocation head.root = .ok equivocated ∧
              -- The head is late or its proposer equivocated.
              (late = true ∨ equivocated = true))) := by
  cases chosen : store.getHead config fork with
  | error e => simp [Store.isBidCompatibleWithHead, chosen, bind, Except.bind] at compatible
  | ok head =>
    cases stored : store.blocks[head.root]? with
    | none =>
      simp [Store.isBidCompatibleWithHead, chosen, Store.block, stored, bind,
        Except.bind, throw, throwThe, MonadExceptOf.throw] at compatible
    | some forked =>
      obtain ⟨headFork, headBlock⟩ := forked
      refine ⟨head, ⟨headFork, headBlock⟩, rfl, stored, fun headGloas => ?_, fun headBefore => ?_⟩
      · have value := (isBidCompatibleWithHead_eq_ok_iff headGloas chosen stored).mp compatible
        dsimp only
        by_cases onParent : bid.parentBlockRoot = headBlock.parentRoot ∧ bid.parentBlockHash =
            (headBlock.body.signedExecutionPayloadBid headGloas).message.parentBlockHash
        · -- A reorg needs the slot of the bid right after that of the head.
          rw [ite_eq_left_of_eq_true _ _ (eq_true onParent)] at value
          obtain ⟨next, late, equivocated, added, lateOk, equivocatedOk, reorg⟩ := value
          obtain ⟨rfl, either⟩ := reorg.mp rfl
          exact Or.inr ⟨onParent.1, onParent.2, added, late, equivocated, lateOk,
            equivocatedOk, either⟩
        · rw [ite_eq_right_of_eq_false _ _ (eq_false onParent)] at value
          by_cases onHead : bid.parentBlockRoot = head.root
          · simp only [onHead, ne_eq, not_true_eq_false, ↓reduceIte, true_iff] at value
            obtain ⟨full, -, hash⟩ := value
            refine Or.inl ⟨onHead, ?_⟩
            cases full
            · exact Or.inr (by simpa using hash)
            · exact Or.inl (by simpa using hash)
          · simp [onHead] at value
      · have value :=
          (isBidCompatibleWithHead_eq_ok_iff_of_lt_gloas headBefore chosen stored).mp compatible
        dsimp only at headBefore ⊢
        by_cases bellatrix : .bellatrix ≤ headFork
        · simp only [bellatrix, ↓reduceDIte] at value
          refine ⟨bellatrix, ?_⟩
          by_cases onParent : bid.parentBlockRoot = headBlock.parentRoot ∧ bid.parentBlockHash =
              (headBlock.body.executionPayload ⟨bellatrix, headBefore⟩).parentHash
          · rw [ite_eq_left_of_eq_true _ _ (eq_true onParent)] at value
            obtain ⟨next, late, equivocated, added, lateOk, equivocatedOk, reorg⟩ := value
            obtain ⟨rfl, either⟩ := reorg.mp trivial
            exact .inr ⟨onParent.1, onParent.2, added, late, equivocated, lateOk,
              equivocatedOk, either⟩
          · rw [ite_eq_right_of_eq_false _ _ (eq_false onParent)] at value
            exact .inl (value.mp trivial)
        · simp [bellatrix] at value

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
    ∃ head headBlock, store.getHead config fork = .ok head ∧
      -- The store holds the block `headBlock` at the root of the head.
      store.blocks[head.root]? = some headBlock ∧
      -- From Gloas, at the fork of the head block:
      (∀ headGloas : .glamsterdam ≤ headBlock.fork,
        -- Either the bid builds on the head block.
        (signed.message.parentBlockRoot = head.root ∧
            -- Its parent payload is then the payload of the head block.
            (signed.message.parentBlockHash =
                (headBlock.value.body.signedExecutionPayloadBid headGloas).message.blockHash ∨
              -- Or its parent payload is the one that the head block builds on.
              signed.message.parentBlockHash = (headBlock.value.body.signedExecutionPayloadBid
                headGloas).message.parentBlockHash) ∨
          -- Or the bid builds on the parent of the head block.
          signed.message.parentBlockRoot = headBlock.value.parentRoot ∧
            -- Its parent payload is then the one that the head block builds on.
            signed.message.parentBlockHash =
              (headBlock.value.body.signedExecutionPayloadBid headGloas).message.parentBlockHash ∧
            -- Its slot is the slot after the head block, with no overflow.
            addChecked headBlock.value.slot 1 = .ok signed.message.slot ∧
            -- The test whether the head is late succeeds, with the answer `late`.
            (∃ late equivocated, store.isHeadLate head.root = .ok late ∧
              -- The test whether its proposer equivocated succeeds, with the answer `equivocated`.
              store.isProposerEquivocation head.root = .ok equivocated ∧
              -- The head is late or its proposer equivocated.
              (late = true ∨ equivocated = true)))) ∧
      -- Before Gloas, at the fork of the head block, which is from Bellatrix on:
      (∀ headBefore : headBlock.fork < .glamsterdam, ∃ bellatrix : .bellatrix ≤ headBlock.fork,
        -- Either the bid builds on the head block and on its execution payload.
        (signed.message.parentBlockRoot = head.root ∧ signed.message.parentBlockHash =
            (headBlock.value.body.executionPayload ⟨bellatrix, headBefore⟩).blockHash) ∨
          -- Or the bid builds on the parent of the head block.
          signed.message.parentBlockRoot = headBlock.value.parentRoot ∧
            -- Its parent payload is then the parent of the payload of the head block.
            signed.message.parentBlockHash =
              (headBlock.value.body.executionPayload ⟨bellatrix, headBefore⟩).parentHash ∧
            -- Its slot is the slot after the head block, with no overflow.
            addChecked headBlock.value.slot 1 = .ok signed.message.slot ∧
            -- The test whether the head is late succeeds, with the answer `late`.
            (∃ late equivocated, store.isHeadLate head.root = .ok late ∧
              -- The test whether its proposer equivocated succeeds, with the answer `equivocated`.
              store.isProposerEquivocation head.root = .ok equivocated ∧
              -- The head is late or its proposer equivocated.
              (late = true ∨ equivocated = true))) :=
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
        ∃ parent, store.blocks[bid.parentBlockRoot]? = some parent ∧
          if parent.fork < .glamsterdam then exiting = false
          else ∃ envelope : ForkedExecutionPayloadEnvelope preset,
            -- The store keeps an envelope for the parent block of the bid.
            store.payloads[bid.parentBlockRoot]? = some envelope ∧
            -- The answer is yes exactly when that envelope holds a matching request.
            (exiting = true ↔
              -- That request is one of the builder exit requests of the envelope.
              ∃ request ∈ ((envelope.executionRequestsAt fork gloas).builderExits gloas).data,
                -- It has the key of the builder.
                builderExitRegistryKey fork request.pubkey = builder.pubkey ∧
                  -- It comes from the execution address of the builder.
                  request.sourceAddress = builder.executionAddress)
      -- A bid that does not build on the latest payload gets the answer no.
      else exiting = false := by
  unfold builderMayExit ExecutionRequests.exitsBuilder
  by_cases latest : bid.parentBlockHash = (state.latestExecutionPayloadBid gloas).blockHash
  · simp only [latest, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    cases known : store.blocks[bid.parentBlockRoot]? with
    | none =>
      simp [Store.block, known, bind, Except.bind, throw, throwThe, MonadExceptOf.throw]
    | some parent =>
    simp only [Store.block_ok_iff.mpr known, bind, Except.bind, Option.some.injEq,
      exists_eq_left']
    by_cases early : parent.fork < .glamsterdam
    · cases exiting <;> simp [early, pure, Except.pure]
    simp only [early, ↓reduceIte]
    cases stored : store.payloads[bid.parentBlockRoot]? with
    | none => simp [Store.payload_of_none stored]
    | some envelope =>
      simp only [Store.payload_ok_iff.mpr stored, pure, Except.pure,
        Except.ok.injEq, Option.some.injEq, exists_eq_left']
      cases exiting
      · simp only [Bool.false_eq_true, false_iff, Bool.eq_false_iff, ne_eq, List.any_eq_true,
          Bool.and_eq_true, beq_iff_eq, Array.mem_toList_iff]
      · simp only [true_iff, List.any_eq_true, Bool.and_eq_true, beq_iff_eq,
          Array.mem_toList_iff]
  · cases exiting <;> simp [latest, pure, Except.pure]

/-- The exit check fails exactly when it needs a block or an envelope that the store lacks.

It needs them when the bid builds on the latest payload of the state.

An unknown parent block is an error that names the parent root.

Otherwise, from Gloas, the error names the parent block of the bid as a payload not verified. -/
theorem builderMayExit_eq_error_iff {state : BeaconState preset fork}
    {bid : ExecutionPayloadBid preset fork} {builder : Builder} {e : ForkChoiceError} :
    builderMayExit store gloas state bid builder = .error e ↔
      bid.parentBlockHash = (state.latestExecutionPayloadBid gloas).blockHash ∧
        ((store.blocks[bid.parentBlockRoot]? = none ∧ e = .unknownBlock bid.parentBlockRoot) ∨
          ∃ parent, store.blocks[bid.parentBlockRoot]? = some parent ∧
            .glamsterdam ≤ parent.fork ∧ store.payloads[bid.parentBlockRoot]? = none ∧
            e = .payloadNotVerified bid.parentBlockRoot) := by
  unfold builderMayExit
  by_cases latest : bid.parentBlockHash = (state.latestExecutionPayloadBid gloas).blockHash
  · simp only [latest, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, true_and]
    cases known : store.blocks[bid.parentBlockRoot]? with
    | none =>
      simp [Store.block, known, bind, Except.bind, throw, throwThe, MonadExceptOf.throw,
        eq_comm]
    | some parent =>
    simp only [Store.block_ok_iff.mpr known, bind, Except.bind, reduceCtorEq, false_and,
      Option.some.injEq, exists_eq_left', false_or]
    by_cases early : parent.fork < .glamsterdam
    · simp only [early, ↓reduceIte, pure, Except.pure, reduceCtorEq, false_iff, not_and]
      exact fun later => absurd later (Nat.not_le_of_lt early)
    simp only [early, ↓reduceIte]
    cases stored : store.payloads[bid.parentBlockRoot]? with
    | none =>
      simp only [Store.payload_of_none stored, eq_comm, true_and, Except.error.injEq]
      exact ⟨fun same => ⟨Nat.le_of_not_lt early, same⟩, fun both => both.2⟩
    | some envelope =>
      simp [Store.payload_ok_iff.mpr stored, pure, Except.pure]
  · simp [latest, pure, Except.pure]

/-- A valid bid finds its parent state, that state at its slot, its builder and its bid limit. -/
private theorem steps_of_validateExecutionPayloadBid
    -- The topic accepts the bid.
    (valid : validateExecutionPayloadBid config checks seen store gloas signed currentTimeMs =
      .ok accept) :
    -- There are two states, a builder and a bid limit.
    ∃ state advanced builder limit,
      -- The store keeps the state `state` for the parent block of the bid.
      store.blockStates[signed.message.parentBlockRoot]? = some state ∧
        parentStateAtSlot config fork checks signed.message.parentBlockRoot state
          -- Processing the slots up to the slot of the bid takes `state` to `advanced`.
          signed.message.slot = .ok advanced ∧
        -- The builder index of the bid names the builder `builder` in `advanced`.
        (advanced.builders gloas).data[signed.message.builderIndex.toNat]? = some builder ∧
        -- The bid limit of that builder in `advanced` is `limit`.
        getBuilderBidLimit advanced gloas signed.message.builderIndex = .ok limit ∧
        -- The count of valid bids of the builder for the slot and parents is less than `limit`.
        seen.executionPayloadBidCount (signed.message.slot, signed.message.parentBlockHash,
          signed.message.parentBlockRoot, signed.message.builderIndex) < limit.toNat ∧
        -- The check whether the parent payload asks the builder to exit answers no.
        builderMayExit store gloas advanced signed.message builder = .ok false := by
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
  | some parent =>
  simp only [known] at valid
  replace valid := (andThenM_eq_ok_accept.mp valid).2
  cases held : store.blockStates[signed.message.parentBlockRoot]? with
  | none => simp [held, pure, Except.pure] at valid
  | some parentState =>
  simp only [held] at valid
  obtain ⟨_, -, valid⟩ := bind_ok_iff.mp valid
  replace valid := (andThenM_eq_ok_accept.mp valid).2
  obtain ⟨dependentRoot, -, valid⟩ := bind_ok_iff.mp valid
  cases preferred : seen.proposerPreferencesFor (signed.message.slot, dependentRoot) with
  | none => simp [preferred, pure, Except.pure] at valid
  | some _ =>
  simp only [preferred] at valid
  replace valid := (andThenM_eq_ok_accept.mp valid).2
  cases payload : seen.parentGasLimitFor store parent signed.message.parentBlockHash with
  | none => simp [payload, pure, Except.pure] at valid
  | some _ =>
  simp only [payload] at valid
  obtain ⟨_, -, valid⟩ := bind_ok_iff.mp valid
  replace valid := (andThenM_eq_ok_accept.mp valid).2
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
  replace bounded : getBuilderBidLimit advanced gloas signed.message.builderIndex = .ok limit := by
    revert bounded
    cases getBuilderBidLimit advanced gloas signed.message.builderIndex <;>
      simp [Except.mapError]
  -- The exit check runs only if the count is below the limit.
  replace valid := (andThenM_eq_ok_accept.mp valid).2
  obtain ⟨_, -, valid⟩ := bind_ok_iff.mp valid
  replace valid := (andThenM_eq_ok_accept.mp valid).2
  obtain ⟨exiting, exit, valid⟩ := bind_ok_iff.mp valid
  have staying := (andThenM_eq_ok_accept.mp valid).1
  refine ⟨parentState, advanced, builder, limit, rfl, slots, found, bounded,
    by simpa using under, ?_⟩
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
        parentStateAtSlot config fork checks signed.message.parentBlockRoot state
          -- Processing the slots up to the slot of the bid takes `state` to `advanced`.
          signed.message.slot = .ok advanced ∧
        -- The builder index of the bid names the builder `builder` in `advanced`.
        (advanced.builders gloas).data[signed.message.builderIndex.toNat]? = some builder ∧
        -- The check whether the parent payload asks that builder to exit answers no.
        builderMayExit store gloas advanced signed.message builder = .ok false := by
  obtain ⟨state, advanced, builder, _, held, slots, found, _, _, exit⟩ :=
    steps_of_validateExecutionPayloadBid valid
  exact ⟨state, advanced, builder, held, slots, found, exit⟩

/-- A valid bid finds its builder below its bid limit, so a full count admits no valid bid. -/
theorem lt_limit_of_validateExecutionPayloadBid_eq_accept
    -- The topic accepts the bid.
    (valid : validateExecutionPayloadBid config checks seen store gloas signed currentTimeMs =
      .ok accept) :
    -- There are two states and a bid limit.
    ∃ state advanced limit,
      -- The store keeps the state `state` for the parent block of the bid.
      store.blockStates[signed.message.parentBlockRoot]? = some state ∧
        parentStateAtSlot config fork checks signed.message.parentBlockRoot state
          -- Processing the slots up to the slot of the bid takes `state` to `advanced`.
          signed.message.slot = .ok advanced ∧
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
        parentStateAtSlot config fork checks signed.message.parentBlockRoot state
          -- Processing the slots up to the slot of the bid takes `state` to `advanced`.
          signed.message.slot = .ok advanced ∧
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
        parentStateAtSlot config fork checks signed.message.parentBlockRoot state
          -- Processing the slots up to the slot of the bid takes `state` to `advanced`.
          signed.message.slot = .ok advanced ∧
        -- The builder index of the bid names the builder `builder` in `advanced`.
        (advanced.builders gloas).data[signed.message.builderIndex.toNat]? = some builder ∧
        -- Suppose the bid builds on the block hash of the latest bid of `advanced`.
        (signed.message.parentBlockHash = (advanced.latestExecutionPayloadBid gloas).blockHash →
          ∀ parent, store.blocks[signed.message.parentBlockRoot]? = some parent →
            .glamsterdam ≤ parent.fork →
          ∃ envelope : ForkedExecutionPayloadEnvelope preset,
            -- Then the store holds the envelope of the parent block of the bid.
            store.payloads[signed.message.parentBlockRoot]? = some envelope ∧
            -- Take any builder exit request of that envelope.
            ∀ request ∈ ((envelope.executionRequestsAt fork gloas).builderExits gloas).data,
              -- Suppose it has the key of the builder.
              builderExitRegistryKey fork request.pubkey = builder.pubkey →
                -- Then it does not come from the execution address of the builder.
                request.sourceAddress ≠ builder.executionAddress) := by
  obtain ⟨state, advanced, builder, held, slots, found, exit⟩ :=
    builderMayExit_of_validateExecutionPayloadBid_eq_accept valid
  refine ⟨state, advanced, builder, held, slots, found, fun latest parent known later => ?_⟩
  have value := builderMayExit_eq_ok_iff.mp exit
  rw [ite_eq_left_of_eq_true _ _ (eq_true latest)] at value
  obtain ⟨parent', known', value⟩ := value
  obtain rfl : parent' = parent := Option.some.inj (known'.symm.trans known)
  have notEarly : ¬ parent'.fork < Fork.glamsterdam := Nat.not_lt_of_le later
  simp only [notEarly, ↓reduceIte] at value
  obtain ⟨envelope, stored, exits⟩ := value
  refine ⟨envelope, stored, fun request mem key address => ?_⟩
  simpa using exits.mpr ⟨request, mem, key, address⟩

/-! ## The chain of checks -/

section Chain

variable {timely onHead compatible active covered exiting valid : Bool}
  {parent : ForkedBeaconBlock preset} {parentState : ForkedBeaconState preset}
  {advanced : BeaconState preset fork}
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
    (held : store.blockStates[signed.message.parentBlockRoot]? = some parentState)
    -- The current epoch of `state` plus `MIN_SEED_LOOKAHEAD` is `lookahead`, with no overflow.
    (reach : addChecked (getCurrentEpoch parentState.state) preset.MIN_SEED_LOOKAHEAD =
      .ok lookahead)
    -- The dependent root of the epoch of the bid, on the chain of the parent, is `dependentRoot`.
    (dependent : store.getShufflingDependentRoot fork signed.message.parentBlockRoot
      (computeEpochAtSlot preset signed.message.slot) = .ok dependentRoot)
    -- The node holds the proposer preferences `preferences` for the slot and that root.
    (preferred : seen.proposerPreferencesFor (signed.message.slot, dependentRoot) =
      some preferences)
    -- A valid envelope's payload with the parent block hash has the gas limit `parentGasLimit`.
    (payload : seen.parentGasLimitFor store parent signed.message.parentBlockHash =
      some parentGasLimit)
    -- The test whether the gas limit moves from `parentGasLimit` to the target gives `compatible`.
    (gas : isGasLimitTargetCompatible parentGasLimit signed.message.gasLimit
      preferences.targetGasLimit = .ok compatible)
    -- The check of the head branch gives `onHead`.
    (branch : store.isBidCompatibleWithHead config gloas signed.message = .ok onHead)
    -- The RANDAO mix of the current epoch of `state` is `randao`.
    (mix : getRandaoMix parentState.state (getCurrentEpoch parentState.state) = .ok randao)
    -- Processing the slots up to the slot of the bid takes `state` to `advanced`.
    (slots : parentStateAtSlot config fork checks signed.message.parentBlockRoot parentState
      signed.message.slot = .ok advanced)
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
  -- The parent state is read at its own fork, for the fields that every fork has.
  obtain ⟨parentFork, state⟩ := parentState
  simp only [clock, deadline, known, held,
    reach, dependent, preferred, payload, gas, branch, mix,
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
    (held : store.blockStates[signed.message.parentBlockRoot]? = some parentState)
    -- The current epoch of `state` plus `MIN_SEED_LOOKAHEAD` is `lookahead`, with no overflow.
    (reach : addChecked (getCurrentEpoch parentState.state) preset.MIN_SEED_LOOKAHEAD =
      .ok lookahead)
    -- The dependent root of the epoch of the bid, on the chain of the parent, is `dependentRoot`.
    (dependent : store.getShufflingDependentRoot fork signed.message.parentBlockRoot
      (computeEpochAtSlot preset signed.message.slot) = .ok dependentRoot)
    -- The node holds the proposer preferences `preferences` for the slot and that root.
    (preferred : seen.proposerPreferencesFor (signed.message.slot, dependentRoot) =
      some preferences)
    -- A valid envelope's payload with the parent block hash has the gas limit `parentGasLimit`.
    (payload : seen.parentGasLimitFor store parent signed.message.parentBlockHash =
      some parentGasLimit)
    -- The test whether the gas limit moves from `parentGasLimit` to the target gives `compatible`.
    (gas : isGasLimitTargetCompatible parentGasLimit signed.message.gasLimit
      preferences.targetGasLimit = .ok compatible)
    -- The check of the head branch gives `onHead`.
    (branch : store.isBidCompatibleWithHead config gloas signed.message = .ok onHead)
    -- The RANDAO mix of the current epoch of `state` is `randao`.
    (mix : getRandaoMix parentState.state (getCurrentEpoch parentState.state) = .ok randao)
    -- Processing the slots up to the slot of the bid takes `state` to `advanced`.
    (slots : parentStateAtSlot config fork checks signed.message.parentBlockRoot parentState
      signed.message.slot = .ok advanced)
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
    (held : store.blockStates[signed.message.parentBlockRoot]? = some parentState)
    -- The current epoch of `state` plus `MIN_SEED_LOOKAHEAD` is `lookahead`, with no overflow.
    (reach : addChecked (getCurrentEpoch parentState.state) preset.MIN_SEED_LOOKAHEAD =
      .ok lookahead)
    -- The dependent root of the epoch of the bid, on the chain of the parent, is `dependentRoot`.
    (dependent : store.getShufflingDependentRoot fork signed.message.parentBlockRoot
      (computeEpochAtSlot preset signed.message.slot) = .ok dependentRoot)
    -- The node holds the proposer preferences `preferences` for the slot and that root.
    (preferred : seen.proposerPreferencesFor (signed.message.slot, dependentRoot) =
      some preferences)
    -- A valid envelope's payload with the parent block hash has the gas limit `parentGasLimit`.
    (payload : seen.parentGasLimitFor store parent signed.message.parentBlockHash =
      some parentGasLimit)
    -- The test whether the gas limit moves from `parentGasLimit` to the target gives `compatible`.
    (gas : isGasLimitTargetCompatible parentGasLimit signed.message.gasLimit
      preferences.targetGasLimit = .ok compatible)
    -- The check of the head branch gives `onHead`.
    (branch : store.isBidCompatibleWithHead config gloas signed.message = .ok onHead)
    -- The RANDAO mix of the current epoch of `state` is `randao`.
    (mix : getRandaoMix parentState.state (getCurrentEpoch parentState.state) = .ok randao)
    -- Processing the slots up to the slot of the bid takes `state` to `advanced`.
    (slots : parentStateAtSlot config fork checks signed.message.parentBlockRoot parentState
      signed.message.slot = .ok advanced)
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
