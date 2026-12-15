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

The bounds are the parent's limit minus and plus a 1024th of it, less one. -/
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
-/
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

/-- The check of the head branch, once the head and its block are known.

A bid on the parent of the head block, and on the payload that the head block builds on, reorgs it.

It passes exactly when its slot follows the head's and the head is late or its proposer equivocated.

A failure of the slot addition, of the lateness test or of the equivocation test fails the check.

Otherwise a bid on a block other than the head block fails.

Otherwise a bid on the head block needs the decision whether to build on the full head.

If it would, the bid passes exactly when its parent payload is the head's own payload.

If not, it passes exactly when that parent payload is the one that the head block builds on.

A failure of that decision is a failure of the check. -/
theorem isBidCompatibleWithHead_eq_ok_iff {bid : ExecutionPayloadBid preset fork}
    {head : ForkChoiceNode} {headFork : Fork} {headBlock : BeaconBlock preset headFork}
    {compatible : Bool} (headGloas : .glamsterdam ≤ headFork)
    (chosen : store.getHead config fork = .ok head)
    (stored : store.blocks[head.root]? = some ⟨headFork, headBlock⟩) :
    store.isBidCompatibleWithHead config gloas bid = .ok compatible ↔
      if bid.parentBlockRoot = headBlock.parentRoot ∧ bid.parentBlockHash =
          (headBlock.body.signedExecutionPayloadBid headGloas).message.parentBlockHash then
        ∃ next late equivocated, addChecked headBlock.slot 1 = .ok next ∧
          store.isHeadLate head.root = .ok late ∧
          store.isProposerEquivocation head.root = .ok equivocated ∧
          (compatible = true ↔ next = bid.slot ∧ (late = true ∨ equivocated = true))
      else if bid.parentBlockRoot ≠ head.root then compatible = false
      else ∃ full, store.shouldBuildOnFull head bid.slot = .ok full ∧
        (compatible = true ↔ bid.parentBlockHash =
          if full then (headBlock.body.signedExecutionPayloadBid headGloas).message.blockHash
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

/-- A bid on the head branch builds on the head block, or on the parent of the head block.

For a head block from Gloas, its parent payload on the head block is the head's own payload.

Or it is the one the head builds on.

On the parent, its parent payload is the one that the head block builds on, at the next slot.

That needs a late head, or a head whose proposer equivocated.

A head block before Gloas is from Bellatrix.

The bid builds on it and on its payload, or on its parent and on the parent hash of that payload.

The second case needs the next slot and a late or equivocated head too.

Its slot is then the slot after the head block, and the head is late or its proposer equivocated.

The head and its block are then known. -/
theorem exists_head_of_isBidCompatibleWithHead {bid : ExecutionPayloadBid preset fork}
    (compatible : store.isBidCompatibleWithHead config gloas bid = .ok true) :
    ∃ head headBlock, store.getHead config fork = .ok head ∧
      store.blocks[head.root]? = some headBlock ∧
      (∀ headGloas : .glamsterdam ≤ headBlock.fork,
        (bid.parentBlockRoot = head.root ∧
            (bid.parentBlockHash =
                (headBlock.value.body.signedExecutionPayloadBid headGloas).message.blockHash ∨
              bid.parentBlockHash = (headBlock.value.body.signedExecutionPayloadBid
                headGloas).message.parentBlockHash) ∨
          bid.parentBlockRoot = headBlock.value.parentRoot ∧
            bid.parentBlockHash =
              (headBlock.value.body.signedExecutionPayloadBid headGloas).message.parentBlockHash ∧
            addChecked headBlock.value.slot 1 = .ok bid.slot ∧
            (∃ late equivocated, store.isHeadLate head.root = .ok late ∧
              store.isProposerEquivocation head.root = .ok equivocated ∧
              (late = true ∨ equivocated = true)))) ∧
      (∀ headBefore : headBlock.fork < .glamsterdam, ∃ bellatrix : .bellatrix ≤ headBlock.fork,
        (bid.parentBlockRoot = head.root ∧ bid.parentBlockHash =
            (headBlock.value.body.executionPayload ⟨bellatrix, headBefore⟩).blockHash) ∨
          bid.parentBlockRoot = headBlock.value.parentRoot ∧ bid.parentBlockHash =
            (headBlock.value.body.executionPayload ⟨bellatrix, headBefore⟩).parentHash ∧
            addChecked headBlock.value.slot 1 = .ok bid.slot ∧
            (∃ late equivocated, store.isHeadLate head.root = .ok late ∧
              store.isProposerEquivocation head.root = .ok equivocated ∧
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

/-- A valid bid builds on the head block, or on the parent of the head block.

For a head block from Gloas, its parent payload on the head block is the head's own payload.

Or it is the one the head builds on.

On the parent, its parent payload is the one that the head block builds on, at the next slot.

That needs a late head, or a head whose proposer equivocated.

A head block before Gloas is from Bellatrix.

The bid builds on it and on its payload, or on its parent and on the parent hash of that payload.

The second case needs the next slot and a late or equivocated head too. -/
theorem exists_head_of_validateExecutionPayloadBid_eq_accept
    (valid : validateExecutionPayloadBid config checks seen store gloas signed currentTimeMs =
      .ok accept) :
    ∃ head headBlock, store.getHead config fork = .ok head ∧
      store.blocks[head.root]? = some headBlock ∧
      (∀ headGloas : .glamsterdam ≤ headBlock.fork,
        (signed.message.parentBlockRoot = head.root ∧
            (signed.message.parentBlockHash =
                (headBlock.value.body.signedExecutionPayloadBid headGloas).message.blockHash ∨
              signed.message.parentBlockHash = (headBlock.value.body.signedExecutionPayloadBid
                headGloas).message.parentBlockHash) ∨
          signed.message.parentBlockRoot = headBlock.value.parentRoot ∧
            signed.message.parentBlockHash =
              (headBlock.value.body.signedExecutionPayloadBid headGloas).message.parentBlockHash ∧
            addChecked headBlock.value.slot 1 = .ok signed.message.slot ∧
            (∃ late equivocated, store.isHeadLate head.root = .ok late ∧
              store.isProposerEquivocation head.root = .ok equivocated ∧
              (late = true ∨ equivocated = true)))) ∧
      (∀ headBefore : headBlock.fork < .glamsterdam, ∃ bellatrix : .bellatrix ≤ headBlock.fork,
        (signed.message.parentBlockRoot = head.root ∧ signed.message.parentBlockHash =
            (headBlock.value.body.executionPayload ⟨bellatrix, headBefore⟩).blockHash) ∨
          signed.message.parentBlockRoot = headBlock.value.parentRoot ∧
            signed.message.parentBlockHash =
              (headBlock.value.body.executionPayload ⟨bellatrix, headBefore⟩).parentHash ∧
            addChecked headBlock.value.slot 1 = .ok signed.message.slot ∧
            (∃ late equivocated, store.isHeadLate head.root = .ok late ∧
              store.isProposerEquivocation head.root = .ok equivocated ∧
              (late = true ∨ equivocated = true))) :=
  exists_head_of_isBidCompatibleWithHead
    (isBidCompatibleWithHead_of_validateExecutionPayloadBid_eq_accept valid)

/-! ## The exit of the builder -/

/-- The answer of the check whether the parent payload of a bid asks a builder to exit.

A bid that does not build on the latest payload of the state gets the answer no.

A bid on that payload needs its parent block in the store.

A parent block before Gloas has no envelope, and gets the answer no.

From Gloas it needs the envelope that the store keeps for its parent block.

The answer is then yes exactly when a request of that envelope has the builder's key and address.

The requests are read at the fork of the bid, converted from the fork of the envelope.

From PQ only the last 36 bytes of the key of a request count.
-/
theorem builderMayExit_eq_ok_iff {state : BeaconState preset fork}
    {bid : ExecutionPayloadBid preset fork} {builder : Builder} {exiting : Bool} :
    builderMayExit store gloas state bid builder = .ok exiting ↔
      if bid.parentBlockHash = (state.latestExecutionPayloadBid gloas).blockHash then
        ∃ parent, store.blocks[bid.parentBlockRoot]? = some parent ∧
          if parent.fork < .glamsterdam then exiting = false
          else ∃ envelope : ForkedExecutionPayloadEnvelope preset,
            store.payloads[bid.parentBlockRoot]? = some envelope ∧
            (exiting = true ↔
              ∃ request ∈ ((envelope.executionRequestsAt fork gloas).builderExits gloas).data,
                builderExitRegistryKey fork request.pubkey = builder.pubkey ∧
                  request.sourceAddress = builder.executionAddress)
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

/-- A valid bid finds the parent state, that state advanced to its slot, its builder and its limit.

The count of its key is below that limit, and the exit check answers no. -/
private theorem steps_of_validateExecutionPayloadBid
    (valid : validateExecutionPayloadBid config checks seen store gloas signed currentTimeMs =
      .ok accept) :
    ∃ state advanced builder limit,
      store.blockStates[signed.message.parentBlockRoot]? = some state ∧
        parentStateAtSlot config fork checks signed.message.parentBlockRoot state
          signed.message.slot = .ok advanced ∧
        (advanced.builders gloas).data[signed.message.builderIndex.toNat]? = some builder ∧
        getBuilderBidLimit advanced gloas signed.message.builderIndex = .ok limit ∧
        seen.executionPayloadBidCount (signed.message.slot, signed.message.parentBlockHash,
          signed.message.parentBlockRoot, signed.message.builderIndex) < limit.toNat ∧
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

/-- For a valid bid, the exit check answers no.

The check reads the state of the parent block, advanced to the slot of the bid.

The builder is the one at the index of the bid in that state.
-/
theorem builderMayExit_of_validateExecutionPayloadBid_eq_accept
    (valid : validateExecutionPayloadBid config checks seen store gloas signed currentTimeMs =
      .ok accept) :
    ∃ state advanced builder,
      store.blockStates[signed.message.parentBlockRoot]? = some state ∧
        parentStateAtSlot config fork checks signed.message.parentBlockRoot state
          signed.message.slot = .ok advanced ∧
        (advanced.builders gloas).data[signed.message.builderIndex.toNat]? = some builder ∧
        builderMayExit store gloas advanced signed.message builder = .ok false := by
  obtain ⟨state, advanced, builder, _, held, slots, found, _, _, exit⟩ :=
    steps_of_validateExecutionPayloadBid valid
  exact ⟨state, advanced, builder, held, slots, found, exit⟩

/-- A valid bid finds its builder below its bid limit for its slot and parents.

The limit is read in the state of the parent block, advanced to the slot of the bid.

So once the count has reached the limit, no bid with that key is valid. -/
theorem lt_limit_of_validateExecutionPayloadBid_eq_accept
    (valid : validateExecutionPayloadBid config checks seen store gloas signed currentTimeMs =
      .ok accept) :
    ∃ state advanced limit,
      store.blockStates[signed.message.parentBlockRoot]? = some state ∧
        parentStateAtSlot config fork checks signed.message.parentBlockRoot state
          signed.message.slot = .ok advanced ∧
        getBuilderBidLimit advanced gloas signed.message.builderIndex = .ok limit ∧
        seen.executionPayloadBidCount (signed.message.slot, signed.message.parentBlockHash,
          signed.message.parentBlockRoot, signed.message.builderIndex) < limit.toNat := by
  obtain ⟨state, advanced, _, limit, held, slots, _, bounded, under, _⟩ :=
    steps_of_validateExecutionPayloadBid valid
  exact ⟨state, advanced, limit, held, slots, bounded, under⟩

/-- After a valid bid, the count of its builder for its slot and parents is at most its limit.

So each valid bid keeps the count of its key within the limit. -/
theorem executionPayloadBidCount_le_limit_of_validateExecutionPayloadBid_eq_accept
    (valid : validateExecutionPayloadBid config checks seen store gloas signed currentTimeMs =
      .ok accept) :
    ∃ state advanced limit,
      store.blockStates[signed.message.parentBlockRoot]? = some state ∧
        parentStateAtSlot config fork checks signed.message.parentBlockRoot state
          signed.message.slot = .ok advanced ∧
        getBuilderBidLimit advanced gloas signed.message.builderIndex = .ok limit ∧
        (seen.recordExecutionPayloadBid signed).executionPayloadBidCount (signed.message.slot,
          signed.message.parentBlockHash, signed.message.parentBlockRoot,
          signed.message.builderIndex) ≤ limit.toNat := by
  obtain ⟨state, advanced, limit, held, slots, bounded, under⟩ :=
    lt_limit_of_validateExecutionPayloadBid_eq_accept valid
  refine ⟨state, advanced, limit, held, slots, bounded, ?_⟩
  rw [executionPayloadBidCount_recordExecutionPayloadBid]
  omega

/-- For a valid bid on the latest payload, the store holds the envelope of a parent from Gloas.

No exit request of that envelope has both the key and the address of its builder.

Its requests are read at the fork of the bid, converted from the fork of the envelope.

From PQ an exit request names the builder by the last 36 bytes of its key.

The state is that of the parent block at the slot of the bid, which the check reads. -/
theorem exists_envelope_of_validateExecutionPayloadBid_eq_accept
    (valid : validateExecutionPayloadBid config checks seen store gloas signed currentTimeMs =
      .ok accept) :
    ∃ state advanced builder,
      store.blockStates[signed.message.parentBlockRoot]? = some state ∧
        parentStateAtSlot config fork checks signed.message.parentBlockRoot state
          signed.message.slot = .ok advanced ∧
        (advanced.builders gloas).data[signed.message.builderIndex.toNat]? = some builder ∧
        (signed.message.parentBlockHash = (advanced.latestExecutionPayloadBid gloas).blockHash →
          ∀ parent, store.blocks[signed.message.parentBlockRoot]? = some parent →
            .glamsterdam ≤ parent.fork →
          ∃ envelope : ForkedExecutionPayloadEnvelope preset,
            store.payloads[signed.message.parentBlockRoot]? = some envelope ∧
            ∀ request ∈ ((envelope.executionRequestsAt fork gloas).builderExits gloas).data,
              builderExitRegistryKey fork request.pubkey = builder.pubkey →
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

/-- The outcome of a bid is its chain of checks, in order.

It holds once the clock, the deadline of the slot before, the parent block and its state are set.

So must the lookahead and the dependent root.

The preferences, the parent gas limit and the head test must be fixed too.

So must the RANDAO mix, the advanced state, the builder and the tests on the builder. -/
theorem validateExecutionPayloadBid_eq
    (clock : store.isCurrentOrNextSlot config signed.message.slot currentTimeMs = .ok timely)
    (deadline : store.previousPayloadAttestationDueMs config signed.message.slot = .ok due)
    (known : store.blocks[signed.message.parentBlockRoot]? = some parent)
    (held : store.blockStates[signed.message.parentBlockRoot]? = some parentState)
    (reach : addChecked (getCurrentEpoch parentState.state) preset.MIN_SEED_LOOKAHEAD =
      .ok lookahead)
    (dependent : store.getShufflingDependentRoot fork signed.message.parentBlockRoot
      (computeEpochAtSlot preset signed.message.slot) = .ok dependentRoot)
    (preferred : seen.proposerPreferencesFor (signed.message.slot, dependentRoot) =
      some preferences)
    (payload : seen.parentGasLimitFor store parent signed.message.parentBlockHash =
      some parentGasLimit)
    (gas : isGasLimitTargetCompatible parentGasLimit signed.message.gasLimit
      preferences.targetGasLimit = .ok compatible)
    (branch : store.isBidCompatibleWithHead config gloas signed.message = .ok onHead)
    (mix : getRandaoMix parentState.state (getCurrentEpoch parentState.state) = .ok randao)
    (slots : parentStateAtSlot config fork checks signed.message.parentBlockRoot parentState
      signed.message.slot = .ok advanced)
    (found : (advanced.builders gloas).data[signed.message.builderIndex.toNat]? = some builder)
    (activity : isActiveBuilder advanced gloas signed.message.builderIndex = .ok active)
    (bidLimit : getBuilderBidLimit advanced gloas signed.message.builderIndex = .ok limit)
    (funds : canBuilderCoverBid advanced gloas signed.message.builderIndex signed.message.value =
      .ok covered)
    (exit : builderMayExit store gloas advanced signed.message builder = .ok exiting)
    (signature : verifyExecutionPayloadBidSignature config checks advanced gloas signed =
      .ok valid) :
    validateExecutionPayloadBid config checks seen store gloas signed currentTimeMs =
      .ok ((ignoreUnless ((seen.bestExecutionPayloadBidFor (signed.message.slot,
            signed.message.parentBlockHash, signed.message.parentBlockRoot)).all
            (· < signed.message.value))
          "bid is not the highest value bid seen for this slot and parent").andThen fun _ =>
        (ignoreUnless timely "bid's slot is not the current or next slot").andThen fun _ =>
        (ignoreUnless (decide (due ≤ currentTimeMs))
          "bid is received before the payload attestation deadline").andThen fun _ =>
        (rejectUnless (signed.message.executionPayment == 0)
          "bid's execution payment must be zero").andThen fun _ =>
        (rejectUnless (signed.message.blockHash != signed.message.parentBlockHash)
          "bid's block hash equals its parent block hash").andThen fun _ =>
        (rejectUnless (signed.message.blobKzgCommitments.data.size ≤
            (config.getBlobParameters
              (computeEpochAtSlot preset signed.message.slot)).maxBlobsPerBlock.toNat)
          "too many blob kzg commitments").andThen fun _ =>
        (rejectUnless (parent.slot < signed.message.slot)
          "bid's slot is not higher than its parent's slot").andThen fun _ =>
        (ignoreUnless (computeEpochAtSlot preset signed.message.slot ≤ lookahead)
          "bid's slot is past the parent's proposer lookahead").andThen fun _ =>
        (ignoreUnless (signed.message.feeRecipient == preferences.feeRecipient)
          "bid's fee recipient does not match the proposer's preference").andThen fun _ =>
        (ignoreUnless compatible
          "bid's gas limit is not compatible with the proposer's target").andThen fun _ =>
        (ignoreUnless onHead "bid is not compatible with the current head branch").andThen
          fun _ =>
        (rejectUnless (signed.message.prevRandao == randao)
          "bid's previous randao is incorrect").andThen fun _ =>
        (rejectUnless (builder.version == PAYLOAD_BUILDER_VERSION)
          "builder is not a payload builder").andThen fun _ =>
        (rejectUnless active "builder is not active").andThen fun _ =>
        (ignoreUnless (decide (seen.executionPayloadBidCount (signed.message.slot,
            signed.message.parentBlockHash, signed.message.parentBlockRoot,
            signed.message.builderIndex) < limit.toNat))
          "builder has reached its bid limit for this slot and parent").andThen fun _ =>
        (ignoreUnless covered "builder cannot cover bid value").andThen fun _ =>
        (ignoreUnless (!exiting) "builder may exit").andThen fun _ =>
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
    (clock : store.isCurrentOrNextSlot config signed.message.slot currentTimeMs = .ok timely)
    (deadline : store.previousPayloadAttestationDueMs config signed.message.slot = .ok due)
    (known : store.blocks[signed.message.parentBlockRoot]? = some parent)
    (held : store.blockStates[signed.message.parentBlockRoot]? = some parentState)
    (reach : addChecked (getCurrentEpoch parentState.state) preset.MIN_SEED_LOOKAHEAD =
      .ok lookahead)
    (dependent : store.getShufflingDependentRoot fork signed.message.parentBlockRoot
      (computeEpochAtSlot preset signed.message.slot) = .ok dependentRoot)
    (preferred : seen.proposerPreferencesFor (signed.message.slot, dependentRoot) =
      some preferences)
    (payload : seen.parentGasLimitFor store parent signed.message.parentBlockHash =
      some parentGasLimit)
    (gas : isGasLimitTargetCompatible parentGasLimit signed.message.gasLimit
      preferences.targetGasLimit = .ok compatible)
    (branch : store.isBidCompatibleWithHead config gloas signed.message = .ok onHead)
    (mix : getRandaoMix parentState.state (getCurrentEpoch parentState.state) = .ok randao)
    (slots : parentStateAtSlot config fork checks signed.message.parentBlockRoot parentState
      signed.message.slot = .ok advanced)
    (found : (advanced.builders gloas).data[signed.message.builderIndex.toNat]? = some builder)
    (activity : isActiveBuilder advanced gloas signed.message.builderIndex = .ok active)
    (bidLimit : getBuilderBidLimit advanced gloas signed.message.builderIndex = .ok limit)
    (funds : canBuilderCoverBid advanced gloas signed.message.builderIndex signed.message.value =
      .ok covered)
    (exit : builderMayExit store gloas advanced signed.message builder = .ok exiting)
    (signature : verifyExecutionPayloadBidSignature config checks advanced gloas signed =
      .ok valid) :
    validateExecutionPayloadBid config checks seen store gloas signed currentTimeMs = .ok accept ↔
      (seen.bestExecutionPayloadBidFor (signed.message.slot, signed.message.parentBlockHash,
          signed.message.parentBlockRoot)).all (· < signed.message.value) = true ∧
        timely = true ∧ due ≤ currentTimeMs ∧ signed.message.executionPayment = 0 ∧
        signed.message.blockHash ≠ signed.message.parentBlockHash ∧
        signed.message.blobKzgCommitments.data.size ≤
          (config.getBlobParameters
            (computeEpochAtSlot preset signed.message.slot)).maxBlobsPerBlock.toNat ∧
        parent.slot < signed.message.slot ∧
        computeEpochAtSlot preset signed.message.slot ≤ lookahead ∧
        signed.message.feeRecipient = preferences.feeRecipient ∧ compatible = true ∧
        onHead = true ∧ signed.message.prevRandao = randao ∧
        builder.version = PAYLOAD_BUILDER_VERSION ∧ active = true ∧
        seen.executionPayloadBidCount (signed.message.slot, signed.message.parentBlockHash,
          signed.message.parentBlockRoot, signed.message.builderIndex) < limit.toNat ∧
        covered = true ∧
        exiting = false ∧ valid = true := by
  rw [validateExecutionPayloadBid_eq clock deadline known held reach dependent preferred payload gas
    branch mix slots found activity bidLimit funds exit signature]
  simp only [Except.ok.injEq, andThen_eq_accept, ignoreUnless_eq_accept, rejectUnless_eq_accept]
  simp

/-- Once its inputs are computed, a bid is ignored only when an ignore check fails. -/
theorem validateExecutionPayloadBid_ignored {reason : String}
    (clock : store.isCurrentOrNextSlot config signed.message.slot currentTimeMs = .ok timely)
    (deadline : store.previousPayloadAttestationDueMs config signed.message.slot = .ok due)
    (known : store.blocks[signed.message.parentBlockRoot]? = some parent)
    (held : store.blockStates[signed.message.parentBlockRoot]? = some parentState)
    (reach : addChecked (getCurrentEpoch parentState.state) preset.MIN_SEED_LOOKAHEAD =
      .ok lookahead)
    (dependent : store.getShufflingDependentRoot fork signed.message.parentBlockRoot
      (computeEpochAtSlot preset signed.message.slot) = .ok dependentRoot)
    (preferred : seen.proposerPreferencesFor (signed.message.slot, dependentRoot) =
      some preferences)
    (payload : seen.parentGasLimitFor store parent signed.message.parentBlockHash =
      some parentGasLimit)
    (gas : isGasLimitTargetCompatible parentGasLimit signed.message.gasLimit
      preferences.targetGasLimit = .ok compatible)
    (branch : store.isBidCompatibleWithHead config gloas signed.message = .ok onHead)
    (mix : getRandaoMix parentState.state (getCurrentEpoch parentState.state) = .ok randao)
    (slots : parentStateAtSlot config fork checks signed.message.parentBlockRoot parentState
      signed.message.slot = .ok advanced)
    (found : (advanced.builders gloas).data[signed.message.builderIndex.toNat]? = some builder)
    (activity : isActiveBuilder advanced gloas signed.message.builderIndex = .ok active)
    (bidLimit : getBuilderBidLimit advanced gloas signed.message.builderIndex = .ok limit)
    (funds : canBuilderCoverBid advanced gloas signed.message.builderIndex signed.message.value =
      .ok covered)
    (exit : builderMayExit store gloas advanced signed.message builder = .ok exiting)
    (signature : verifyExecutionPayloadBidSignature config checks advanced gloas signed =
      .ok valid)
    (ignored : validateExecutionPayloadBid config checks seen store gloas signed currentTimeMs =
      .ok (.ignore reason)) :
    (seen.bestExecutionPayloadBidFor (signed.message.slot, signed.message.parentBlockHash,
          signed.message.parentBlockRoot)).all (· < signed.message.value) = false ∨
        timely = false ∨ currentTimeMs < due ∨
        lookahead < computeEpochAtSlot preset signed.message.slot ∨
        signed.message.feeRecipient ≠ preferences.feeRecipient ∨ compatible = false ∨
        onHead = false ∨
        limit.toNat ≤ seen.executionPayloadBidCount (signed.message.slot,
          signed.message.parentBlockHash, signed.message.parentBlockRoot,
          signed.message.builderIndex) ∨
        covered = false ∨ exiting = true := by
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
