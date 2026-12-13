module

public import EthLib.Consensus.ForkChoice.OptimisticSync
public import EthLib.Consensus.Gossip.Bid
public import EthLib.Consensus.Gossip.Payload

/-!
# Proofs: the gas limits of payloads, and pending optimistic blocks

From Gloas a payload may raise its gas limit only within a bound from the payload it builds on.

The walk to that payload goes up the chain to the closest ancestor that is full for its child.

A node keeps the gas limit of each valid envelope by the hash of its payload.

From Gloas, a block is pending optimistic when the payload that its bid builds on is optimistic.

Before Gloas, a block from Bellatrix is pending optimistic when it is optimistic.
-/

@[expose] public section

namespace EthLib.Consensus

open Base

variable {preset : Preset} {fork : Fork}

namespace Store

variable {store : Store preset fork} {gloas : .glamsterdam ≤ fork}
  {block child parent : BeaconBlock preset fork}

/-- The bound on the gas limit of a payload is the walk that starts at its block. -/
theorem getMaxPayloadGasLimit_eq_walk :
    store.getMaxPayloadGasLimit gloas block = getMaxPayloadGasLimit.walk store gloas block block :=
  rfl

/-- A walk that reaches a block whose parent the store lacks reads the bid of the first block.

That bid then bounds the gas limit of the payload. -/
theorem getMaxPayloadGasLimit_walk_of_none (missing : store.blocks[child.parentRoot]? = none) :
    getMaxPayloadGasLimit.walk store gloas block child =
      .ok (block.body.signedExecutionPayloadBid gloas).message.gasLimit := by
  rw [getMaxPayloadGasLimit.walk]
  simp only [missing]
  rfl

/-- The walk from a block that builds on the full payload of its parent stops there.

The bound is then the gas limit that EIP-1559 allows after the gas limit of that payload. -/
theorem getMaxPayloadGasLimit_walk_of_full {envelope : ExecutionPayloadEnvelope preset fork}
    (found : store.blocks[child.parentRoot]? = some parent)
    (full : parentPayloadStatus child parent = .full)
    (stored : (store.payloads gloas)[child.parentRoot]? = some envelope) :
    getMaxPayloadGasLimit.walk store gloas block child =
      (maxGasLimitAfter envelope.payload.gasLimit).mapError .arith := by
  rw [getMaxPayloadGasLimit.walk]
  simp only [found, full, stored, ite_true]

/-- The walk from a block that builds on the full payload of its parent needs that payload.

Without it, the walk stops with an error. -/
theorem getMaxPayloadGasLimit_walk_of_full_of_none
    (found : store.blocks[child.parentRoot]? = some parent)
    (full : parentPayloadStatus child parent = .full)
    (absent : (store.payloads gloas)[child.parentRoot]? = none) :
    getMaxPayloadGasLimit.walk store gloas block child =
      .error (.payloadNotVerified child.parentRoot) := by
  rw [getMaxPayloadGasLimit.walk]
  simp only [found, full, absent, ite_true]
  rfl

/-- The walk from a block that does not build on the full payload of its parent goes to the parent.

The parent must have a lower slot. -/
theorem getMaxPayloadGasLimit_walk_of_lower (found : store.blocks[child.parentRoot]? = some parent)
    (empty : parentPayloadStatus child parent ≠ .full) (lower : parent.slot < child.slot) :
    getMaxPayloadGasLimit.walk store gloas block child =
      getMaxPayloadGasLimit.walk store gloas block parent := by
  rw [getMaxPayloadGasLimit.walk]
  simp only [found, empty, lower, ite_false, dite_true]

/-- A parent without a lower slot stops the walk with an error. -/
theorem getMaxPayloadGasLimit_walk_of_not_lower
    (found : store.blocks[child.parentRoot]? = some parent)
    (empty : parentPayloadStatus child parent ≠ .full) (notLower : ¬ parent.slot < child.slot) :
    getMaxPayloadGasLimit.walk store gloas block child =
      .error (.parentSlotNotLower child.parentRoot) := by
  rw [getMaxPayloadGasLimit.walk]
  simp only [found, empty, notLower, ite_false]
  rfl

end Store

/-- The gas limit kept for a payload hash is that of the first entry with the hash.

A new entry goes on the front, so that entry is the latest one recorded for the hash. -/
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

namespace OptimisticStore

variable {store : OptimisticStore preset fork}

/-- A block from Gloas is pending optimistic exactly when the payload that its bid builds on is.

The store and the block, by the epoch of its slot, are from Gloas. -/
theorem isPendingOptimistic_of_gloas (gloas : .glamsterdam ≤ fork) {root : Root}
    {block : BeaconBlock preset fork} (late : .glamsterdam ≤ blockFork config block) :
    store.isPendingOptimistic config root block = store.isOptimisticPayload gloas
      (block.body.signedExecutionPayloadBid gloas).message.parentBlockHash := by
  simp [isPendingOptimistic, gloas, late]

/-- A block before Gloas is pending optimistic exactly when it is from Bellatrix and optimistic.

The store or the block, by the epoch of its slot, is before Gloas.

Bellatrix is read from the fork of the store. -/
theorem isPendingOptimistic_of_lt {root : Root} {block : BeaconBlock preset fork}
    (before : fork < .glamsterdam ∨ blockFork config block < .glamsterdam) :
    store.isPendingOptimistic config root block =
      (decide (.bellatrix ≤ fork) && store.isOptimistic root) := by
  have notGloas : ¬ (.glamsterdam ≤ fork ∧ .glamsterdam ≤ blockFork config block) :=
    fun ⟨gloas, late⟩ => before.elim (Nat.not_le.mpr · gloas) (Nat.not_le.mpr · late)
  by_cases bellatrix : .bellatrix ≤ fork <;>
    simp only [isPendingOptimistic, notGloas, bellatrix, ↓reduceDIte, ↓reduceIte, decide_true,
      decide_false, Bool.true_and, Bool.false_and]

end OptimisticStore

end EthLib.Consensus
