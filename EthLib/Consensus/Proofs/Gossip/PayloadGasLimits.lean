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

end Store

/-- A fold that keeps the last match is `none` exactly when it starts there and nothing hashed.

It reads the gas limit of each envelope whose payload has the block hash. -/
private theorem foldl_lastMatch_eq_none {E : Type} {blockHash : Hash32}
    {hash : E → Hash32} {limit : E → UInt64} :
    ∀ (entries : List (Root × E)) (start : Option UInt64),
      entries.foldl (fun found entry =>
          if hash entry.2 == blockHash then some (limit entry.2) else found) start = none ↔
        start = none ∧ ∀ entry ∈ entries, hash entry.2 ≠ blockHash
  | [], start => by simp
  | entry :: rest, start => by
    rw [List.foldl_cons, foldl_lastMatch_eq_none rest]
    by_cases same : hash entry.2 = blockHash <;> simp [same]

/-- A fold that keeps the last match gives the limit of the last entry that matches.

With no match it gives the value that it started with. -/
private theorem foldl_lastMatch_eq_some_iff {E : Type} {blockHash : Hash32}
    {hash : E → Hash32} {limit : E → UInt64} {gasLimit : UInt64} :
    -- A list of entries and a value to start from.
    ∀ (entries : List (Root × E)) (start : Option UInt64),
      -- The fold from `start` gives `gasLimit`.
      entries.foldl (fun found entry =>
          if hash entry.2 == blockHash then some (limit entry.2) else found) start =
          some gasLimit ↔
        -- Some entry matches with that limit, and no entry after it matches.
        (∃ before entry after, entries = before ++ entry :: after ∧ hash entry.2 = blockHash ∧
          limit entry.2 = gasLimit ∧ ∀ later ∈ after, hash later.2 ≠ blockHash) ∨
          -- Or no entry matches, and the fold started at `gasLimit`.
          (start = some gasLimit ∧ ∀ entry ∈ entries, hash entry.2 ≠ blockHash)
  | [], start => by simp
  | first :: rest, start => by
    rw [List.foldl_cons, foldl_lastMatch_eq_some_iff rest]
    -- A split of the list puts the match first, or it splits the rest.
    have split : (∃ before entry after, first :: rest = before ++ entry :: after ∧
        hash entry.2 = blockHash ∧ limit entry.2 = gasLimit ∧
          ∀ later ∈ after, hash later.2 ≠ blockHash) ↔
        (hash first.2 = blockHash ∧ limit first.2 = gasLimit ∧
          ∀ later ∈ rest, hash later.2 ≠ blockHash) ∨
          ∃ before entry after, rest = before ++ entry :: after ∧ hash entry.2 = blockHash ∧
            limit entry.2 = gasLimit ∧ ∀ later ∈ after, hash later.2 ≠ blockHash := by
      constructor
      · rintro ⟨before, entry, after, equal, hashed, value, fresh⟩
        rcases List.cons_eq_append_iff.mp equal with ⟨rfl, same⟩ | ⟨tail, rfl, rest⟩
        · obtain ⟨rfl, rfl⟩ := List.cons.inj same
          exact .inl ⟨hashed, value, fresh⟩
        · exact .inr ⟨tail, entry, after, rest, hashed, value, fresh⟩
      · rintro (⟨hashed, value, fresh⟩ | ⟨before, entry, after, rfl, hashed, value, fresh⟩)
        · exact ⟨[], first, rest, rfl, hashed, value, fresh⟩
        · exact ⟨first :: before, entry, after, rfl, hashed, value, fresh⟩
    rw [split]
    by_cases same : hash first.2 = blockHash
    · simp only [same, beq_self_eq_true, ite_true, Option.some.injEq, true_and, ne_eq,
        not_true_eq_false, false_and, and_false, or_false, List.mem_cons, forall_eq_or_imp]
      exact Or.comm
    · simp only [beq_iff_eq, same, ite_false, false_and, false_or, List.mem_cons,
        forall_eq_or_imp, ne_eq, not_false_eq_true, true_and]

namespace Store

variable {store : Store preset fork} {gloas : .glamsterdam ≤ fork} {blockHash : Hash32}

/-- The store has no verified payload with a block hash exactly when no payload has that hash. -/
theorem verifiedPayloadGasLimit_eq_none_iff :
    -- The lookup finds no gas limit for the block hash.
    store.verifiedPayloadGasLimit gloas blockHash = none ↔
      -- No payload that the store keeps has that block hash.
      ∀ (root : Root) (envelope : ExecutionPayloadEnvelope preset fork),
        (store.payloads gloas)[root]? = some envelope →
        envelope.payload.blockHash ≠ blockHash := by
  unfold verifiedPayloadGasLimit
  rw [Std.TreeMap.foldl_eq_foldl_toList,
    foldl_lastMatch_eq_none (hash := fun envelope : ExecutionPayloadEnvelope preset fork =>
      envelope.payload.blockHash) (limit := fun envelope => envelope.payload.gasLimit)]
  simp only [true_and, Prod.forall, Std.TreeMap.mem_toList_iff_getElem?_eq_some]

/-- The lookup gives the gas limit of the last payload with the block hash, in order of block root.

No payload after it, in the list of the store, has that block hash. -/
theorem verifiedPayloadGasLimit_eq_some_iff {gasLimit : UInt64} :
    -- The lookup finds the gas limit `gasLimit` for the block hash.
    store.verifiedPayloadGasLimit gloas blockHash = some gasLimit ↔
      -- The list of the payloads splits at an envelope whose payload has that hash and limit.
      ∃ before entry after, (store.payloads gloas).toList = before ++ entry :: after ∧
        entry.2.payload.blockHash = blockHash ∧ entry.2.payload.gasLimit = gasLimit ∧
          -- No later envelope in the list has a payload with that hash.
          ∀ later ∈ after, later.2.payload.blockHash ≠ blockHash := by
  unfold verifiedPayloadGasLimit
  rw [Std.TreeMap.foldl_eq_foldl_toList]
  rw [foldl_lastMatch_eq_some_iff (hash := fun envelope : ExecutionPayloadEnvelope preset fork =>
    envelope.payload.blockHash) (limit := fun envelope => envelope.payload.gasLimit)]
  simp

/-- A gas limit that the lookup finds is that of a payload the store keeps, with the block hash. -/
theorem exists_of_verifiedPayloadGasLimit_eq_some {gasLimit : UInt64}
    -- The lookup finds the gas limit `gasLimit` for the block hash.
    (found : store.verifiedPayloadGasLimit gloas blockHash = some gasLimit) :
    -- The store keeps, at some block root, an envelope whose payload has that hash and limit.
    ∃ (root : Root) (envelope : ExecutionPayloadEnvelope preset fork),
      (store.payloads gloas)[root]? = some envelope ∧
      envelope.payload.blockHash = blockHash ∧ envelope.payload.gasLimit = gasLimit := by
  obtain ⟨before, ⟨root, envelope⟩, after, split, hashed, value, -⟩ :=
    verifiedPayloadGasLimit_eq_some_iff.mp found
  have mem : (root, envelope) ∈ (store.payloads gloas).toList := by simp [split]
  exact ⟨root, envelope, Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp mem, hashed, value⟩

end Store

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
