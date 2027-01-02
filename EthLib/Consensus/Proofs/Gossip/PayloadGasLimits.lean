module

public import EthLib.Consensus.ForkChoice.OptimisticSync
public import EthLib.Consensus.Gossip.Bid
public import EthLib.Consensus.Gossip.Payload

/-!
# Proofs: the gas limits of payloads, and pending optimistic blocks

From Gloas a payload may raise its gas limit only within a bound from the payload it builds on.

The walk to that payload goes up the chain to the closest ancestor that is full for its child.

A bid reads the gas limit of the verified payload with its parent block hash from the store.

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

variable {blockHash : Hash32}

/-- The lookup finds no gas limit for a block hash exactly when no payload of the store has it. -/
theorem verifiedPayloadGasLimit_eq_none_iff :
    -- The lookup finds no gas limit for the block hash.
    store.verifiedPayloadGasLimit gloas blockHash = none ↔
      -- No payload that the store keeps has that block hash.
      ∀ (root : Root) (envelope : ExecutionPayloadEnvelope preset fork),
        (store.payloads gloas)[root]? = some envelope →
        envelope.payload.blockHash ≠ blockHash := by
  unfold verifiedPayloadGasLimit
  rw [List.findSomeRev?_eq_findSome?_reverse, List.findSome?_eq_none_iff]
  simp only [List.mem_reverse, Prod.forall, Std.TreeMap.mem_toList_iff_getElem?_eq_some,
    beq_iff_eq, ite_eq_right_iff, reduceCtorEq, imp_false, ne_eq]

/-- The lookup gives the gas limit of the payload with the hash and the greatest block root. -/
theorem verifiedPayloadGasLimit_eq_some_iff {gasLimit : UInt64} :
    -- The lookup finds the gas limit `gasLimit` for the block hash.
    store.verifiedPayloadGasLimit gloas blockHash = some gasLimit ↔
      -- The store keeps, at the root `root`, a payload with that hash and limit.
      ∃ (root : Root) (envelope : ExecutionPayloadEnvelope preset fork),
        (store.payloads gloas)[root]? = some envelope ∧
        envelope.payload.blockHash = blockHash ∧ envelope.payload.gasLimit = gasLimit ∧
        -- No payload that the store keeps at a greater root has that hash.
        ∀ (later : Root) (other : ExecutionPayloadEnvelope preset fork),
          compare root later = .lt → (store.payloads gloas)[later]? = some other →
          other.payload.blockHash ≠ blockHash := by
  have ordered := Std.TreeMap.ordered_keys_toList (t := store.payloads gloas)
  unfold verifiedPayloadGasLimit
  rw [List.findSomeRev?_eq_findSome?_reverse, List.findSome?_eq_some_iff]
  constructor
  · rintro ⟨first, ⟨root, envelope⟩, rest, split, hit, miss⟩
    have whole :
        (store.payloads gloas).toList = rest.reverse ++ (root, envelope) :: first.reverse := by
      simpa using congrArg List.reverse split
    simp only [beq_iff_eq, Option.ite_none_right_eq_some, Option.some.injEq] at hit
    refine ⟨root, envelope, Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp (by simp [whole]),
      hit.1, hit.2, fun later other lt found => ?_⟩
    have mem := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr found
    rw [whole] at mem ordered
    simp only [List.mem_append, List.mem_reverse, List.mem_cons, Prod.mk.injEq] at mem
    rcases mem with before | ⟨rfl, rfl⟩ | after
    · have back := (List.pairwise_append.mp ordered).2.2 _ (List.mem_reverse.mpr before) _
        List.mem_cons_self
      have self := Std.TransCmp.lt_trans lt back
      simp [Std.ReflCmp.compare_self] at self
    · simp [Std.ReflCmp.compare_self] at lt
    · simpa using miss _ after
  · rintro ⟨root, envelope, found, hashed, value, last⟩
    obtain ⟨before, after, split⟩ :=
      List.append_of_mem (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr found)
    refine ⟨after.reverse, (root, envelope), before.reverse, by simp [split],
      by simp [hashed, value], fun ⟨later, other⟩ mem => ?_⟩
    rw [List.mem_reverse] at mem
    rw [split] at ordered
    have lt := (List.pairwise_cons.mp (List.pairwise_append.mp ordered).2.1).1 _ mem
    have kept : (store.payloads gloas)[later]? = some other :=
      Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp (by rw [split]; simp [mem])
    simp [last later other lt kept]

end Store

namespace OptimisticStore

variable {store : OptimisticStore preset fork}

/-- A block from Gloas is pending optimistic exactly when the payload that its bid builds on is.

A payload whose status the store cannot tell reads as verified.

The store and the block, by the epoch of its slot, are from Gloas. -/
theorem isPendingOptimistic_of_gloas (gloas : .glamsterdam ≤ fork) {root : Root}
    {block : BeaconBlock preset fork} (late : .glamsterdam ≤ blockFork config block) :
    store.isPendingOptimistic config root block =
      (store.parentPayloadOptimistic? config gloas block).getD false := by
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
