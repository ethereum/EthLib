module

public import EthLib.Base.Proofs.Bytes
public import EthLib.Consensus.BeaconApi.Identifiers
public import EthLib.Consensus.Proofs.ForkChoice.Store
public import EthLib.Consensus.Proofs.Transition.StateTransition
public import EthLib.Serialization.Proofs.Ssz.Codec.HexBytes
public import EthLib.Serialization.Proofs.Ssz.Codec.JsonHex
public import EthLib.Serialization.Proofs.Ssz.Codec.JsonLaws

/-!
# Proofs: the identifiers of the Beacon API

Each identifier reads back from its text, and a text that is no identifier gives code 400.

The head that the API names is the head of the fork choice.

A slot names the block at that slot on the chain of the head.

A slot with no block on that chain names no block, but the state of the block before it, advanced.

On a chain that holds the finalized block, every block at or below it counts as finalized.
-/

@[expose] public section

namespace EthLib.Consensus.BeaconApi

open Serialization.Ssz

/-- Each character of the decimal text of a number is a digit. -/
private theorem isDigit_of_mem_toString {n : Nat} {c : Char} (h : c ∈ (toString n).toList) :
    c.isDigit = true := by
  rw [Nat.toString_eq_repr, Nat.toList_repr] at h
  exact Nat.isDigit_of_mem_toDigits (by decide) (by decide) h

/-- The decimal text of a number is no text that holds a character other than a digit. -/
private theorem toString_ne_of_mem {n : Nat} {text : String} {c : Char}
    (mem : c ∈ text.toList) (notDigit : c.isDigit = false) : toString n ≠ text := by
  intro h
  rw [← h] at mem
  rw [isDigit_of_mem_toString mem] at notDigit
  exact Bool.noConfusion notDigit

/-- A slot written in decimal reads back as that slot. -/
private theorem parseUInt64_print (slot : UInt64) :
    parseUInt64 (toString slot.toNat) = some slot := by
  unfold parseUInt64
  rw [readNat_str]
  exact Base.Uint64.ofNat?_toNat slot

/-- A slot or an index reads only from its plain decimal text, with no sign or leading zero. -/
theorem parseUInt64_print_of_some {text : String} {n : UInt64}
    (parsed : parseUInt64 text = some n) : toString n.toNat = text := by
  unfold parseUInt64 at parsed
  split at parsed
  · rename_i m read
    rw [readNat_str_eq_ok_iff.mp read, Base.Uint64.ofNat?_eq_some_iff.mp parsed]
  · cases parsed

/-- The hex text of bytes is no decimal number. -/
private theorem parseUInt64_toHex (data : Bytes) : parseUInt64 (toHex data) = none := by
  have mem : 'x' ∈ (toHex data).toList := by
    unfold toHex; rw [Base.toList_hexString]; simp
  unfold parseUInt64
  split
  · rename_i n read
    exact absurd (readNat_str_eq_ok_iff.mp read).symm (toString_ne_of_mem mem (by decide))
  · rfl

/-- The hex text of bytes is none of the words, which start with a letter. -/
private theorem toHex_ne_word (data : Bytes) {word : String} (c : Char)
    (first : word.toList.head? = some c)
    (notZero : c ≠ '0') : toHex data ≠ word := by
  intro h
  have := congrArg (fun t => t.toList.head?) h
  unfold toHex at this
  rw [Base.toList_hexString, first] at this
  simp at this
  exact notZero this.symm

/-- A state identifier reads back from its text. -/
theorem parseStateId_print (id : StateId) : parseStateId (printStateId id) = .ok id := by
  cases id with
  | head | genesis | finalized | justified => simp [parseStateId, printStateId]
  | slot slot =>
    have h1 : toString slot.toNat ≠ "head" := toString_ne_of_mem (c := 'h') (by decide) (by decide)
    have h2 : toString slot.toNat ≠ "genesis" :=
      toString_ne_of_mem (c := 'g') (by decide) (by decide)
    have h3 : toString slot.toNat ≠ "finalized" :=
      toString_ne_of_mem (c := 'f') (by decide) (by decide)
    have h4 : toString slot.toNat ≠ "justified" :=
      toString_ne_of_mem (c := 'j') (by decide) (by decide)
    simp only [printStateId, parseStateId, eq_false h1, eq_false h2, eq_false h3, eq_false h4,
      ↓reduceIte, parseUInt64_print]
  | root root =>
    have h1 : toHex ⟨root.toArray⟩ ≠ "head" := toHex_ne_word _ 'h' (by decide) (by decide)
    have h2 : toHex ⟨root.toArray⟩ ≠ "genesis" := toHex_ne_word _ 'g' (by decide) (by decide)
    have h3 : toHex ⟨root.toArray⟩ ≠ "finalized" := toHex_ne_word _ 'f' (by decide) (by decide)
    have h4 : toHex ⟨root.toArray⟩ ≠ "justified" := toHex_ne_word _ 'j' (by decide) (by decide)
    simp [printStateId, parseStateId, h1, h2, h3, h4,
      parseUInt64_toHex, parseHexBytes_toHex]

/-- A block identifier reads back from its text. -/
theorem parseBlockId_print (id : BlockId) : parseBlockId (printBlockId id) = .ok id := by
  cases id with
  | head | genesis | finalized => simp [parseBlockId, printBlockId]
  | slot slot =>
    have h1 : toString slot.toNat ≠ "head" := toString_ne_of_mem (c := 'h') (by decide) (by decide)
    have h2 : toString slot.toNat ≠ "genesis" :=
      toString_ne_of_mem (c := 'g') (by decide) (by decide)
    have h3 : toString slot.toNat ≠ "finalized" :=
      toString_ne_of_mem (c := 'f') (by decide) (by decide)
    simp only [printBlockId, parseBlockId, eq_false h1, eq_false h2, eq_false h3, ↓reduceIte,
      parseUInt64_print]
  | root root =>
    have h1 : toHex ⟨root.toArray⟩ ≠ "head" := toHex_ne_word _ 'h' (by decide) (by decide)
    have h2 : toHex ⟨root.toArray⟩ ≠ "genesis" := toHex_ne_word _ 'g' (by decide) (by decide)
    have h3 : toHex ⟨root.toArray⟩ ≠ "finalized" := toHex_ne_word _ 'f' (by decide) (by decide)
    simp [printBlockId, parseBlockId, h1, h2, h3,
      parseUInt64_toHex, parseHexBytes_toHex]

/-- A validator identifier reads back from its text. -/
theorem parseValidatorId_print (id : ValidatorId) :
    parseValidatorId (printValidatorId id) = .ok id := by
  cases id with
  | index index => simp only [printValidatorId, parseValidatorId, parseUInt64_print]
  | pubkey pubkey =>
    simp only [printValidatorId, parseValidatorId, parseUInt64_toHex, parseHexBytes_toHex]

/-- A text that names no state gives an error with code 400. -/
theorem parseStateId_error_code {text : String} {error : ErrorMessage}
    (refused : parseStateId text = .error error) : error.code = 400 := by
  unfold parseStateId at refused
  repeat' split at refused
  all_goals (cases refused; try rfl)

/-- A text that names no block gives an error with code 400. -/
theorem parseBlockId_error_code {text : String} {error : ErrorMessage}
    (refused : parseBlockId text = .error error) : error.code = 400 := by
  unfold parseBlockId at refused
  repeat' split at refused
  all_goals (cases refused; try rfl)

/-- A text that names no validator gives an error with code 400. -/
theorem parseValidatorId_error_code {text : String} {error : ErrorMessage}
    (refused : parseValidatorId text = .error error) : error.code = 400 := by
  unfold parseValidatorId at refused
  repeat' split at refused
  all_goals (cases refused; try rfl)

variable {preset : Preset} {fork : Base.Fork}

/-- The head that the API names is the root of the head of the fork choice. -/
theorem resolveBlockId_head (config : Config) (store : Store preset fork) :
    resolveBlockId config store .head = (store.getHead config).toOption.map (·.root) := rfl

/-- A slot names a known block at that slot, the ancestor of the head at the slot. -/
theorem resolveBlockId_slot {config : Config} {store : Store preset fork} {slot : Slot}
    {root : Root} (resolved : resolveBlockId config store (.slot slot) = some root) :
    ∃ head node block, store.getHead config = .ok head ∧
      store.getAncestor { root := head.root } slot = .ok node ∧ node.root = root ∧
      store.blocks[root]? = some block ∧ block.slot = slot := by
  simp only [resolveBlockId, headRoot, blockAtSlot] at resolved
  cases hh : store.getHead config with
  | error e => simp [hh, Except.toOption] at resolved
  | ok head =>
    cases ha : store.getAncestor ⟨head.root, .pending⟩ slot with
    | error e => simp [hh, ha, Except.toOption] at resolved
    | ok node =>
      cases hb : store.blocks[node.root]? with
      | none => simp [hh, ha, hb, Except.toOption] at resolved
      | some block =>
        by_cases hs : block.slot = slot
        · simp [hh, ha, hb, hs, Except.toOption] at resolved
          exact ⟨head, node, block, rfl, ha, resolved, resolved ▸ hb, hs⟩
        · simp [hh, ha, hb, hs, Except.toOption] at resolved

/-- From the parent of a canonical block to the block, a slot names one of the two or none. -/
theorem resolveBlockId_slot_of_parent {config : Config} {store : Store preset fork}
    {root : Root} {block parent : BeaconBlock preset fork} {slot : Slot}
    -- The slot of `block` names `root` on the chain of the head.
    (canonical : resolveBlockId config store (.slot block.slot) = some root)
    -- The store holds `block` at `root`.
    (childHeld : store.blocks[root]? = some block)
    -- The store holds `parent` at the parent root of `block`.
    (parentHeld : store.blocks[block.parentRoot]? = some parent)
    -- The queried slot lies between `parent` and `block`.
    (afterParent : parent.slot ≤ slot) (beforeChild : slot ≤ block.slot) :
    -- The slot names `root`, the parent root, or none: no block of the chain lies between them.
    resolveBlockId config store (.slot slot) =
      if slot = block.slot then some root
      else if slot = parent.slot then some block.parentRoot else none := by
  by_cases childSlot : slot = block.slot
  · subst slot
    simp [canonical]
  obtain ⟨head, child, _, headOk, childOnChain, rfl, -, -⟩ := resolveBlockId_slot canonical
  have below : slot < block.slot := UInt64.lt_of_le_of_ne beforeChild childSlot
  simp only [resolveBlockId, headRoot, headOk, Except.toOption, Option.map_some,
    Option.bind_some, blockAtSlot]
  rw [Store.getAncestor_trans beforeChild childOnChain,
    Store.getAncestor_step childHeld (UInt64.not_le.mpr below) parentHeld
      (UInt64.lt_of_le_of_lt afterParent below),
    Store.getAncestor_of_le parentHeld afterParent]
  by_cases atParent : slot = parent.slot
  · subst slot
    simp [childSlot, parentHeld]
  · simp [childSlot, atParent, Ne.symm atParent, parentHeld]

/-- A state taken to a slot is itself at its own slot, or the state that the slots up to it give. -/
theorem advanceToSlot_eq_ok_iff {config : Config} {checks : SignatureChecks}
    {state after : BeaconState preset fork} {slot : Slot} :
    -- Taking `state` to the slot gives `after`.
    advanceToSlot config checks state slot = .ok after ↔
      -- The state is at the slot and is `after`.
      state.slot = slot ∧ after = state ∨
      -- Or the slots from the state up to the slot give `after`.
      processSlots config checks state slot = .ok after := by
  unfold advanceToSlot
  by_cases same : state.slot = slot
  · have notAfter : slot ≤ state.slot := by rw [same]; exact UInt64.le_refl _
    simp [same, processSlots_of_le notAfter, eq_comm]
  · simp [same]

/-- A state taken to a slot is at that slot. -/
theorem slot_of_advanceToSlot {config : Config} {checks : SignatureChecks}
    {state after : BeaconState preset fork} {slot : Slot}
    -- Taking `state` to the slot gives `after`.
    (computed : advanceToSlot config checks state slot = .ok after) :
    -- The state `after` is at the slot.
    after.slot = slot := by
  rcases advanceToSlot_eq_ok_iff.mp computed with ⟨same, rfl⟩ | advanced
  · exact same
  · exact (processSlots_slot advanced).2

/-- A slot names the state at that slot on the chain of the head, also after empty slots. -/
theorem resolveStateId_slot_eq_some_iff {config : Config} {checks : SignatureChecks}
    {store : Store preset fork} {slot : Slot} {root : Root} {state : BeaconState preset fork} :
    -- The slot names the state `state`, which follows the block at `root`.
    resolveStateId config checks store (.slot slot) = some (root, state) ↔
      -- The fork choice has a head `head`.
      ∃ head, store.getHead config = .ok head ∧
        -- The store holds the head block `block`.
        ∃ block, store.blocks[head.root]? = some block ∧
        -- The slot is at or below the slot of the head block.
        slot ≤ block.slot ∧
        -- The latest ancestor of the head at or below the slot is the node `node`.
        ∃ node, store.getAncestor { root := head.root } slot = .ok node ∧
        -- That node has the root `root`.
        node.root = root ∧
        -- The store keeps the state `kept` after the block at `root`.
        ∃ kept, store.blockStates[root]? = some kept ∧
        -- That state is at the slot and is `state`, or the slots up to the slot give `state`.
        (kept.slot = slot ∧ state = kept ∨ processSlots config checks kept slot = .ok state) := by
  simp only [← advanceToSlot_eq_ok_iff]
  simp only [resolveStateId, headRoot, stateAtSlotOnChain, stateAfterBlock]
  cases hh : store.getHead config with
  | error e => simp [Except.toOption]
  | ok head =>
    cases hb : store.blocks[head.root]? with
    | none => simp [Except.toOption, hb]
    | some block =>
      by_cases late : block.slot < slot
      · simp [Except.toOption, hb, late, UInt64.not_le.mpr late]
      · have early : slot ≤ block.slot := UInt64.not_lt.mp late
        cases ha : store.getAncestor { root := head.root } slot with
        | error e => simp [Except.toOption, hb, ha]
        | ok node =>
          cases hk : store.blockStates[node.root]? with
          | none =>
            simp only [Except.toOption, hb, late, ha, hk, early, Option.map_some,
              Option.bind_eq_bind, Option.bind_some, Option.map_none, Option.bind_none, ↓reduceIte,
              reduceCtorEq, false_iff, Except.ok.injEq, Option.some.injEq, exists_eq_left',
              true_and, not_exists, not_and]
            rintro rfl other found
            simp [hk] at found
          | some kept =>
            cases hp : advanceToSlot config checks kept slot with
            | error e =>
              simp only [Except.toOption, hb, late, ha, hk, hp, early, Option.map_some,
                Option.bind_eq_bind, Option.bind_some, Option.map_none, ↓reduceIte,
                reduceCtorEq, false_iff, Except.ok.injEq, Option.some.injEq, exists_eq_left',
                true_and, not_exists, not_and]
              rintro rfl other found
              rw [hk, Option.some.injEq] at found
              subst found
              simp [hp]
            | ok after =>
              simp only [Except.toOption, hb, late, ha, hk, hp, early, Option.map_some,
                Option.bind_eq_bind, Option.bind_some, ↓reduceIte, Option.some.injEq,
                Prod.mk.injEq, Except.ok.injEq, exists_eq_left', true_and]
              constructor
              · rintro ⟨rfl, rfl⟩
                exact ⟨rfl, _, hk, hp⟩
              · rintro ⟨rfl, other, found, advanced⟩
                rw [hk, Option.some.injEq] at found
                subst found
                rw [hp, Except.ok.injEq] at advanced
                exact ⟨rfl, advanced⟩

/-- The state that a slot names is at that slot. -/
theorem slot_eq_of_resolveStateId_slot {config : Config} {checks : SignatureChecks}
    {store : Store preset fork} {slot : Slot} {root : Root} {state : BeaconState preset fork}
    -- The slot names the state `state`, which follows the block at `root`.
    (resolved : resolveStateId config checks store (.slot slot) = some (root, state)) :
    -- The state `state` is at the slot.
    state.slot = slot := by
  obtain ⟨-, -, -, -, -, -, -, -, kept, -, taken⟩ := resolveStateId_slot_eq_some_iff.mp resolved
  exact slot_of_advanceToSlot (advanceToSlot_eq_ok_iff.mpr taken)

/-- A named state is one that the store keeps after its block, or such a state taken to a slot. -/
theorem exists_blockState_of_resolveStateId {config : Config} {checks : SignatureChecks}
    {store : Store preset fork} {stateId : StateId} {root : Root} {state : BeaconState preset fork}
    -- The identifier names the state `state`, which follows the block at `root`.
    (resolved : resolveStateId config checks store stateId = some (root, state)) :
    -- The store keeps a state `kept` after the block at `root`.
    ∃ kept, store.blockStates[root]? = some kept ∧
      -- The named state is `kept`, or `kept` advanced to the slot of the named state.
      (state = kept ∨ processSlots config checks kept state.slot = .ok state) := by
  have after {named : Root} (found : stateAfterBlock store named = some (root, state)) :
      ∃ kept, store.blockStates[root]? = some kept ∧
        (state = kept ∨ processSlots config checks kept state.slot = .ok state) := by
    simp only [stateAfterBlock, Option.map_eq_some_iff, Prod.mk.injEq] at found
    obtain ⟨_, kept, rfl, rfl⟩ := found
    exact ⟨_, kept, .inl rfl⟩
  cases stateId with
  | slot slot =>
    obtain ⟨-, -, -, -, -, -, -, -, kept, keptFound, ⟨-, rfl⟩ | advanced⟩ :=
      resolveStateId_slot_eq_some_iff.mp resolved
    · exact ⟨_, keptFound, .inl rfl⟩
    · exact ⟨kept, keptFound, .inr ((processSlots_slot advanced).2 ▸ advanced)⟩
  | _ =>
    simp only [resolveStateId, Option.bind_eq_some_iff] at resolved
    first
      | exact after resolved
      | exact Exists.elim resolved fun _ found => after found.2

/-- A block on the chain of a head, at or below the finalized block on that chain, is finalized. -/
theorem isFinalizedRoot_of_slot_le {store : Store preset fork} {head root : Root}
    {final ancestor : ForkChoiceNode} {block : BeaconBlock preset fork} {finalSlot : Slot}
    -- The ancestor of the head at the slot `finalSlot` is the node `final`.
    (finalOnChain : store.getAncestor { root := head } finalSlot = .ok final)
    -- That node is the block of the finalized checkpoint.
    (finalRoot : final.root = store.finalizedCheckpoint.root)
    -- The store holds the block of `root`.
    (found : store.blocks[root]? = some block)
    -- That block is at or below the slot `finalSlot`.
    (le : block.slot ≤ finalSlot)
    -- The ancestor of the head at the slot of the block is that block.
    (onChain : store.getAncestor { root := head } block.slot = .ok ancestor)
    -- That ancestor has the root `root`.
    (ancestorRoot : ancestor.root = root) :
    -- The block is reported finalized.
    isFinalizedRoot store root = true := by
  have trans := Store.getAncestor_trans le finalOnChain
  rw [onChain] at trans
  have rootEq := Store.getAncestor_root (store := store) final .pending block.slot
  rw [← trans] at rootEq
  rw [finalRoot] at rootEq
  unfold isFinalizedRoot
  rw [found]
  cases h : store.getAncestor ⟨store.finalizedCheckpoint.root, .pending⟩ block.slot with
  | error e =>
    rw [h] at rootEq
    simp [Functor.map, Except.map] at rootEq
  | ok node =>
    rw [h] at rootEq
    have same : ancestor.root = node.root := by simpa [Functor.map, Except.map] using rootEq
    simp [h, ← same, ancestorRoot]

end EthLib.Consensus.BeaconApi
