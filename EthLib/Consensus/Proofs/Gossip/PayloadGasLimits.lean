module

public import EthLib.Consensus.ForkChoice.OptimisticSync
public import EthLib.Consensus.Gossip.Bid
public import EthLib.Consensus.Gossip.Payload

/-!
# Proofs: the gas limits of payloads, and pending optimistic blocks

From Gloas a payload may raise its gas limit only within a bound from the payload it builds on.

The walk to that payload goes up the chain to the closest ancestor that is full for its child.

A node keeps the gas limit of each valid envelope by the hash of its payload.

A block from Bellatrix to Fulu holds its payload, and with it the gas limit of that payload.

From Gloas, a block is pending optimistic when the payload that its bid builds on is optimistic.

Before Gloas, a block from Bellatrix is pending optimistic when it is optimistic.
-/

@[expose] public section

namespace EthLib.Consensus

open Base

variable {preset : Preset} {fork : Fork}

/-- A walk that reaches a block whose parent the store lacks reads the bid of the first block.

That bid then bounds the gas limit of the payload. -/
theorem Store.getMaxPayloadGasLimit_walk_of_none {store : Store preset}
    {gloas : .glamsterdam ≤ fork} {block : BeaconBlock preset fork}
    {child : ForkedBeaconBlock preset} (missing : store.blocks[child.parentRoot]? = none) :
    Store.getMaxPayloadGasLimit.walk store gloas block child =
      .ok (block.body.signedExecutionPayloadBid gloas).message.gasLimit := by
  rw [Store.getMaxPayloadGasLimit.walk]
  simp only [missing]
  rfl

/-- The walk from a block that builds on the full payload of its parent stops there.

The bound is then the gas limit that EIP-1559 allows after the gas limit of that payload. -/
theorem Store.getMaxPayloadGasLimit_walk_of_full {store : Store preset}
    {gloas : .glamsterdam ≤ fork} {block : BeaconBlock preset fork}
    {child parent : ForkedBeaconBlock preset}
    (found : store.blocks[child.parentRoot]? = some parent)
    (full : parentPayloadStatus fork child parent = .full) :
    Store.getMaxPayloadGasLimit.walk store gloas block child =
      (store.payload child.parentRoot >>= fun envelope =>
        (maxGasLimitAfter envelope.gasLimit).mapError .arith) := by
  rw [Store.getMaxPayloadGasLimit.walk]
  simp only [found, full, ite_true]

/-- The walk from a block that does not build on the full payload of its parent goes to the parent.

The parent must have a lower slot. -/
theorem Store.getMaxPayloadGasLimit_walk_of_lower {store : Store preset}
    {gloas : .glamsterdam ≤ fork} {block : BeaconBlock preset fork}
    {child parent : ForkedBeaconBlock preset}
    (found : store.blocks[child.parentRoot]? = some parent)
    (empty : parentPayloadStatus fork child parent ≠ .full) (lower : parent.slot < child.slot) :
    Store.getMaxPayloadGasLimit.walk store gloas block child =
      Store.getMaxPayloadGasLimit.walk store gloas block parent := by
  rw [Store.getMaxPayloadGasLimit.walk]
  simp only [found, empty, lower, ite_false, dite_true]

/-- A parent without a lower slot stops the walk with an error. -/
theorem Store.getMaxPayloadGasLimit_walk_of_not_lower {store : Store preset}
    {gloas : .glamsterdam ≤ fork} {block : BeaconBlock preset fork}
    {child parent : ForkedBeaconBlock preset}
    (found : store.blocks[child.parentRoot]? = some parent)
    (empty : parentPayloadStatus fork child parent ≠ .full)
    (notLower : ¬ parent.slot < child.slot) :
    Store.getMaxPayloadGasLimit.walk store gloas block child =
      .error (.parentSlotNotLower child.parentRoot) := by
  rw [Store.getMaxPayloadGasLimit.walk]
  simp only [found, empty, notLower, ite_false]
  rfl

/-- The gas limit kept for a payload hash is that of the first entry with the hash. -/
theorem Seen.executionPayloadGasLimitFor_eq_some_iff {seen : Seen} {blockHash : Hash32}
    {gasLimit : UInt64} :
    seen.executionPayloadGasLimitFor blockHash = some gasLimit ↔
      ∃ before after, seen.executionPayloadGasLimits = before ++ (blockHash, gasLimit) :: after ∧
        ∀ entry ∈ before, entry.1 ≠ blockHash := by
  unfold Seen.executionPayloadGasLimitFor
  generalize seen.executionPayloadGasLimits = entries
  induction entries with
  | nil => simp
  | cons head tail ih =>
    obtain ⟨hash, limit⟩ := head
    by_cases same : hash = blockHash
    · subst same
      simp only [List.lookup_cons_self, Option.some.injEq]
      constructor
      · rintro rfl
        exact ⟨[], tail, rfl, by simp⟩
      · rintro ⟨before, after, split, fresh⟩
        cases before with
        | nil => simp_all
        | cons first rest =>
          simp only [List.cons_append, List.cons.injEq] at split
          exact absurd (by rw [← split.1]) (fresh first (by simp))
    · have other : (blockHash == hash) = false := by simpa using Ne.symm same
      rw [List.lookup_cons, other]
      simp only
      rw [ih]
      constructor
      · rintro ⟨before, after, split, fresh⟩
        refine ⟨(hash, limit) :: before, after, by simp [split], ?_⟩
        simpa [same] using fresh
      · rintro ⟨before, after, split, fresh⟩
        cases before with
        | nil => simp_all
        | cons first rest =>
          simp only [List.cons_append, List.cons.injEq] at split
          exact ⟨rest, after, split.2, fun entry mem => fresh entry (by simp [mem])⟩

/-- A block holds the gas limit of a payload with a hash exactly when:

- it is from Bellatrix and before Gloas;
- and its payload has that hash and that gas limit. -/
theorem ForkedBeaconBlock.heldPayloadGasLimit_eq_some_iff {block : ForkedBeaconBlock preset}
    {blockHash : Hash32} {gasLimit : UInt64} :
    block.heldPayloadGasLimit blockHash = some gasLimit ↔
      ∃ (bellatrix : .bellatrix ≤ block.fork) (before : block.fork < .glamsterdam),
        (block.value.body.executionPayload ⟨bellatrix, before⟩).blockHash = blockHash ∧
          (block.value.body.executionPayload ⟨bellatrix, before⟩).gasLimit = gasLimit := by
  unfold ForkedBeaconBlock.heldPayloadGasLimit
  by_cases gloas : .glamsterdam ≤ block.fork
  · simp only [gloas, ↓reduceDIte]
    simp only [reduceCtorEq, false_iff, not_exists]
    exact fun _ before => absurd gloas (Nat.not_le.mpr before)
  · simp only [gloas, ↓reduceDIte]
    by_cases bellatrix : .bellatrix ≤ block.fork
    · rw [dite_eq_left_of_eq_true (eq_true bellatrix)]
      simp only [beq_iff_eq, Option.ite_none_right_eq_some, Option.some.injEq]
      exact ⟨fun h => ⟨bellatrix, Nat.lt_of_not_le gloas, h⟩,
        fun ⟨_, _, h⟩ => h⟩
    · rw [dite_eq_right_of_eq_false (eq_false bellatrix)]
      simp only [reduceCtorEq, false_iff, not_exists]
      exact fun later => absurd later bellatrix

namespace OptimisticStore

variable {store : OptimisticStore preset fork}

/-- From Gloas, a block with a bid is pending optimistic when the payload of its bid is. -/
theorem isPendingOptimistic_of_bid (gloas : .glamsterdam ≤ fork) {root : Root}
    {block : ForkedBeaconBlock preset} {parentBlockHash : Hash32}
    (bid : block.bidParentBlockHash = some parentBlockHash) :
    store.isPendingOptimistic root block = store.isOptimisticPayload gloas parentBlockHash := by
  simp [isPendingOptimistic, bid, gloas]

/-- A store before Gloas tracks no payload, so a block with a bid is not pending optimistic. -/
theorem isPendingOptimistic_of_bid_of_lt (before : fork < .glamsterdam) {root : Root}
    {block : ForkedBeaconBlock preset} {parentBlockHash : Hash32}
    (bid : block.bidParentBlockHash = some parentBlockHash) :
    store.isPendingOptimistic root block = false := by
  have notGloas : ¬ .glamsterdam ≤ fork := Nat.not_le.mpr before
  simp [isPendingOptimistic, bid, notGloas]

/-- A block without a bid is pending optimistic when it is from Bellatrix and optimistic. -/
theorem isPendingOptimistic_of_none {root : Root} {block : ForkedBeaconBlock preset}
    (noBid : block.bidParentBlockHash = none) :
    store.isPendingOptimistic root block =
      (decide (.bellatrix ≤ block.fork) && store.isOptimistic root) := by
  by_cases bellatrix : .bellatrix ≤ block.fork <;> simp [isPendingOptimistic, noBid, bellatrix]

end OptimisticStore

end EthLib.Consensus
