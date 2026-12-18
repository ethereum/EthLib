module

public import EthLib.Serialization.Proofs.Ssz.Type.CompatibilityIndices

/-!
A path that two compatible types both resolve selects the same generalized index in both.

[EIP-8016][compat] defines when two types have compatible Merkleization.

[compat]: https://github.com/ethereum/EIPs/blob/f2a1996987ca6753f026f7265dfac9c036bcfa58/EIPS/eip-8016.md#compatible-merkleization
-/

@[expose] public section

namespace EthLib.Serialization.Ssz

/-- A boolean is compatible with itself only. -/
theorem compatibleAt_bool {budget : Nat} {right : Desc}
    (compatible : compatibleAt (budget + 1) .bool right = true) : right = .bool := by
  by_cases same : Desc.bool = right
  · exact same.symm
  unfold compatibleAt at compatible
  rw [ite_eq_right_of_eq_false _ _ (by simpa using same)] at compatible
  cases bytes : right.byteSequence <;> rw [bytes] at compatible <;>
    simp only [Desc.byteSequence] at compatible
  · cases right <;> simp_all
  · simp at compatible

/-- An unsigned integer is compatible with one of its own width only. -/
theorem compatibleAt_uint {budget width : Nat} {right : Desc}
    (compatible : compatibleAt (budget + 1) (.uint width) right = true) :
    right = .uint width := by
  by_cases same : Desc.uint width = right
  · exact same.symm
  unfold compatibleAt at compatible
  rw [ite_eq_right_of_eq_false _ _ (by simpa using same)] at compatible
  cases bytes : right.byteSequence <;> rw [bytes] at compatible <;>
    simp only [Desc.byteSequence] at compatible
  · cases right <;> simp_all
  · simp at compatible

/-- Compatible types take the same width inside a node. -/
theorem compatibleAt_itemLength {budget : Nat} {left right : Desc}
    (compatible : compatibleAt budget left right = true) : left.itemLength = right.itemLength := by
  cases budget with
  | zero => simp [compatibleAt] at compatible
  | succ budget =>
    -- Only the basic shapes are narrower than a node, and each is compatible with itself only.
    cases left with
    | bool => rw [compatibleAt_bool compatible]
    | uint width => rw [compatibleAt_uint compatible]
    | _ =>
      rw [compatibleAt_symm] at compatible
      cases right with
      | bool => cases compatibleAt_bool compatible
      | uint width => cases compatibleAt_uint compatible
      | _ => rfl

/-- A type that spells a fixed byte array resolves every step as the byte vector does. -/
theorem resolveStep_asVector {shape : Desc} {length : Nat}
    (spelled : shape.byteSequence = some (.asVector length)) (step : PathStep) :
    shape.resolveStep step = (Desc.byteVector length).resolveStep step := by
  unfold Desc.byteSequence at spelled
  split at spelled <;> cases spelled
  · rfl
  · cases step <;> simp [Desc.resolveStep, Desc.resolveChild, Desc.chunkPosition, Desc.elementType,
      Desc.positionCount, Desc.chunkCount, Desc.itemLength, Desc.mixesIn]

/-- A type that spells a bounded byte array resolves every step as the byte list does. -/
theorem resolveStep_asList {shape : Desc} {limit : Nat}
    (spelled : shape.byteSequence = some (.asList limit)) (step : PathStep) :
    shape.resolveStep step = (Desc.byteList limit).resolveStep step := by
  unfold Desc.byteSequence at spelled
  split at spelled <;> cases spelled
  · rfl
  · cases step <;> simp [Desc.resolveStep, Desc.resolveChild, Desc.chunkPosition, Desc.elementType,
      Desc.positionCount, Desc.chunkCount, Desc.itemLength, Desc.mixesIn]

/-- Two spellings of one byte array resolve every step alike. -/
theorem resolveStep_byteSequence {left right : Desc} {bytes : ByteShape}
    (leftBytes : left.byteSequence = some bytes) (rightBytes : right.byteSequence = some bytes)
    (step : PathStep) : left.resolveStep step = right.resolveStep step := by
  cases bytes with
  | asVector length => rw [resolveStep_asVector leftBytes, resolveStep_asVector rightBytes]
  | asList limit => rw [resolveStep_asList leftBytes, resolveStep_asList rightBytes]

/-- A progressive bitlist resolves every step alike, whatever bound it declares. -/
theorem resolveStep_progressiveBitList_bound (limit limit' : Option Nat) (step : PathStep) :
    (Desc.progressiveBitList limit).resolveStep step
      = (Desc.progressiveBitList limit').resolveStep step := by
  cases step <;> rfl

/-- A vector resolves only a position it declares. -/
theorem resolveStep_vector_inv {element : Desc} {count : Nat} {step : PathStep}
    {index : Nat} {target : Option Desc}
    (resolved : (Desc.vector element count).resolveStep step = .ok (index, target)) :
    ∃ ordinal, step = .position ordinal ∧ ordinal < count := by
  cases step <;> simp [Desc.resolveStep, Desc.resolveChild, Desc.chunkPosition, Desc.elementType,
    Desc.positionCount, Desc.mixesIn, throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind,
    Pure.pure, Except.pure] at resolved ⊢
  -- A position past the length is refused before any node is named.
  refine Nat.lt_of_not_le fun outside => ?_
  simp [outside] at resolved

/-- A list resolves only a position within its limit, or its length. -/
theorem resolveStep_list_inv {element : Desc} {limit : Nat} {step : PathStep}
    {index : Nat} {target : Option Desc}
    (resolved : (Desc.list element limit).resolveStep step = .ok (index, target)) :
    (∃ ordinal, step = .position ordinal ∧ ordinal < limit) ∨
      step = .length ∧ index = 3 ∧ target = none := by
  cases step <;> simp [Desc.resolveStep, Desc.resolveChild, Desc.chunkPosition, Desc.elementType,
    Desc.positionCount, Desc.mixesIn, throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind,
    Pure.pure, Except.pure] at resolved ⊢
  case length => exact ⟨resolved.1.symm, resolved.2.symm⟩
  case position =>
    -- A position past the limit is refused before any node is named.
    refine Nat.lt_of_not_le fun outside => ?_
    simp [outside] at resolved

/-- A progressive list resolves a position or its length. -/
theorem resolveStep_progressiveList_inv {element : Desc} {limit : Option Nat} {step : PathStep}
    {index : Nat} {target : Option Desc}
    (resolved : (Desc.progressiveList element limit).resolveStep step = .ok (index, target)) :
    (∃ ordinal, step = .position ordinal) ∨ step = .length ∧ index = 3 ∧ target = none := by
  cases step <;> simp [Desc.resolveStep, Desc.resolveChild, Desc.chunkPosition, Desc.elementType,
    Desc.positionCount, Desc.mixesIn, throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind,
    Pure.pure, Except.pure] at resolved ⊢
  exact ⟨resolved.1.symm, resolved.2.symm⟩

/-- A container resolves only a step that names one of its fields. -/
theorem resolveStep_container_inv {names : List String} {fields : List Desc} {step : PathStep}
    {index : Nat} {target : Option Desc}
    (resolved : (Desc.container names fields).resolveStep step = .ok (index, target)) :
    ∃ ordinal child, fieldOrdinal names step = .ok ordinal ∧ fields[ordinal]? = some child ∧
      index = nextPow2 fields.length + ordinal ∧ target = some child := by
  -- A step that names no field, or a word the container does not mix in, is refused.
  cases step <;> simp only [Desc.resolveStep, Desc.resolveChild, Desc.chunkPosition,
    Desc.elementType, fieldType, Desc.chunkCount, Desc.mixesIn, throw, throwThe,
    MonadExceptOf.throw, Bind.bind, Except.bind, Pure.pure, Except.pure] at resolved
  case length | activeFields | selector => simp at resolved
  -- A field step reads the ordinal of its name, then the field type at that ordinal.
  all_goals
    cases found : fieldOrdinal names _ with
    | error fault => simp [found] at resolved
    | ok ordinal =>
      cases picked : fields[ordinal]? with
      | none => simp [found, picked] at resolved
      | some child =>
        simp only [found, picked, Except.ok.injEq, Prod.mk.injEq] at resolved
        exact ⟨ordinal, child, rfl, picked, resolved.1.symm, resolved.2.symm⟩

/-- A progressive container resolves a step that names a placed field, or its layout. -/
theorem resolveStep_progressiveContainer_inv
    -- Fix the active positions, field names and field types of a container, a step and its result.
    {active : List Bool} {names : List String}
    {fields : List Desc} {step : PathStep} {index : Nat} {target : Option Desc}
    -- The container resolves the step to the node `index` and the child type `target`.
    (resolved : (Desc.progressiveContainer active names fields).resolveStep step
      = .ok (index, target)) :
    -- Either the step names a field, with a number, a layout position and a type.
    (∃ ordinal position child,
      -- The step names field `ordinal`.
      fieldOrdinal names step = .ok ordinal ∧
      -- That field has the type `child`.
      fields[ordinal]? = some child ∧
      -- The layout places that field at `position`.
      layoutPosition active ordinal = .ok position ∧
      -- The node is the one of that position in the progressive tree.
      index = progressiveChunkGindex position ∧
      -- The child type is the field type.
      target = some child) ∨
      -- Or the step names the active positions of the layout.
      step = .activeFields ∧
      -- Its node is node 3.
      index = 3 ∧
      -- It has no child type.
      target = none := by
  -- A step that names no field, or a word other than the layout, is refused.
  cases step <;> simp only [Desc.resolveStep, Desc.resolveChild, Desc.chunkPosition,
    Desc.elementType, fieldType, Desc.mixesIn, throw, throwThe, MonadExceptOf.throw, Bind.bind,
    Except.bind, Pure.pure, Except.pure] at resolved
  case length | selector => simp at resolved
  case activeFields => simp at resolved; exact .inr ⟨rfl, resolved.1.symm, resolved.2.symm⟩
  -- A field step reads the ordinal of its name, its type, then its place in the layout.
  all_goals
    cases found : fieldOrdinal names _ with
    | error fault => simp [found] at resolved
    | ok ordinal =>
      cases picked : fields[ordinal]? with
      | none => simp [found, picked] at resolved
      | some child =>
        cases placed : layoutPosition active ordinal with
        | error fault => simp [found, picked, placed] at resolved
        | ok position =>
          simp only [found, picked, placed, Except.ok.injEq, Prod.mk.injEq] at resolved
          exact .inl ⟨ordinal, position, child, rfl, picked, placed, resolved.1.symm,
            resolved.2.symm⟩

/-- A union resolves a selector it declares, or its selector word. -/
theorem resolveStep_compatibleUnion_inv {selectors : List Nat} {options : List Desc}
    {step : PathStep} {index : Nat} {target : Option Desc}
    (resolved : (Desc.compatibleUnion selectors options).resolveStep step = .ok (index, target)) :
    (∃ selector slot child, step = .position selector ∧ selectors.idxOf? selector = some slot ∧
      options[slot]? = some child ∧ index = 2 ∧ target = some child) ∨
      step = .selector ∧ index = 3 ∧ target = none := by
  -- A name, or a word other than the selector, is refused.
  cases step <;> simp only [Desc.resolveStep, Desc.mixesIn, throw, throwThe, MonadExceptOf.throw,
    Bind.bind, Except.bind, Pure.pure, Except.pure] at resolved
  case field | length | activeFields => simp at resolved
  case selector => simp at resolved; exact .inr ⟨rfl, resolved.1.symm, resolved.2.symm⟩
  case position selector =>
    cases found : selectors.idxOf? selector with
    | none => simp [found] at resolved
    | some slot =>
      cases picked : options[slot]? with
      | none => simp [found, picked] at resolved
      | some child =>
        simp only [found, picked, Except.ok.injEq, Prod.mk.injEq] at resolved
        exact .inl ⟨selector, slot, child, rfl, found, picked, resolved.1.symm, resolved.2.symm⟩

/-- The ordinal a field step finds is that of one name, which any other list is searched for. -/
theorem fieldOrdinal_named {names : List String} {step : PathStep} {ordinal : Nat}
    (found : fieldOrdinal names step = .ok ordinal) :
    ∃ name, names.idxOf? name = some ordinal ∧
      ∀ others other, fieldOrdinal others step = .ok other → others.idxOf? name = some other := by
  cases step <;> simp [fieldOrdinal, throw, throwThe, MonadExceptOf.throw, Bind.bind,
    Except.bind, Pure.pure, Except.pure] at found ⊢
  -- A field step searches for its own name, and a position for the name its number spells.
  case field name =>
    refine ⟨name, ?_, fun others other searched => ?_⟩
    · split at found <;> simp_all
    · split at searched <;> simp_all
  case position index =>
    refine ⟨index.repr, ?_, fun others other searched => ?_⟩
    · split at found <;> simp_all
    · split at searched <;> simp_all

/-- Compatible field lists pair up one to one, each pair compatible. -/
theorem fieldsCompatible_getElem? {budget : Nat} : ∀ {left right : List Desc},
    fieldsCompatible budget left right = true → left.length = right.length ∧
      ∀ (ordinal : Nat) field field', left[ordinal]? = some field → right[ordinal]? = some field' →
        compatibleAt budget field field' = true := by
  intro left
  induction left with
  | nil => intro right compatible; cases right <;> simp_all [fieldsCompatible]
  | cons field rest ih =>
    intro right compatible
    cases right with
    | nil => simp [fieldsCompatible] at compatible
    | cons field' rest' =>
      simp only [fieldsCompatible, Bool.and_eq_true] at compatible
      obtain ⟨length, later⟩ := ih compatible.2
      refine ⟨by simp [length], fun ordinal one other picked picked' => ?_⟩
      cases ordinal with
      | zero => simp_all
      | succ ordinal => exact later ordinal one other picked picked'

/-- Two steps that land on one node, and on equal or compatible children, or on none. -/
def StepsAgree (budget : Nat) (left right : Nat × Option Desc) : Prop :=
  left.1 = right.1 ∧ (left.2 = none ↔ right.2 = none) ∧
    ∀ child child', left.2 = some child → right.2 = some child' →
      child = child' ∨ compatibleAt budget child child' = true

/-- A step that resolves alike in both types agrees with itself. -/
theorem StepsAgree.of_eq {budget : Nat} {left right : Nat × Option Desc} (same : left = right) :
    StepsAgree budget left right := by
  subst same
  exact ⟨rfl, Iff.rfl, fun _ _ picked picked' => .inl (Option.some.inj (picked.symm.trans picked'))⟩

/-- Two steps into compatible children at one node agree. -/
theorem StepsAgree.child {budget index : Nat} {child child' : Desc}
    (compatible : compatibleAt budget child child' = true) :
    StepsAgree budget (index, some child) (index, some child') :=
  ⟨rfl, by simp, fun _ _ picked picked' => by cases picked; cases picked'; exact .inr compatible⟩

/-- One step into two compatible types lands on one node, and on compatible children. -/
theorem resolveStep_compatible {budget : Nat} {left right : Desc}
    (compatible : compatibleAt (budget + 1) left right = true) {step : PathStep}
    {resolution resolution' : Nat × Option Desc}
    (resolved : left.resolveStep step = .ok resolution)
    (resolved' : right.resolveStep step = .ok resolution') :
    StepsAgree budget resolution resolution' := by
  obtain ⟨index, target⟩ := resolution
  obtain ⟨index', target'⟩ := resolution'
  -- Two types that resolve the step alike agree on it outright.
  by_cases equal : left.resolveStep step = right.resolveStep step
  · rw [equal, resolved'] at resolved
    exact .of_eq (Except.ok.inj resolved).symm
  have distinct : left ≠ right := fun same => equal (by rw [same])
  unfold compatibleAt at compatible
  rw [ite_eq_right_of_eq_false _ _ (by simpa using distinct)] at compatible
  cases leftBytes : left.byteSequence <;> cases rightBytes : right.byteSequence <;>
    rw [leftBytes, rightBytes] at compatible
  rotate_left
  · simp at compatible
  · simp at compatible
  · -- Two spellings of one byte array resolve every step alike.
    simp only [beq_iff_eq, Option.some.injEq] at compatible
    subst compatible
    exact absurd (resolveStep_byteSequence leftBytes rightBytes step) equal
  simp only at compatible
  cases left with
  | bool | uint _ =>
    -- A basic value has no parts to step into.
    simp [Desc.resolveStep, throw, throwThe, MonadExceptOf.throw, Bind.bind,
      Except.bind] at resolved
  | byteVector _ | byteList _ => simp [Desc.byteSequence] at leftBytes
  | bitVector _ | bitList _ =>
    -- Bitfields are compatible only at one capacity, which makes the two types one.
    cases right <;> simp at compatible
    exact absurd (by rw [compatible]) distinct
  | progressiveBitList _ =>
    cases right <;> simp at compatible
    exact absurd (resolveStep_progressiveBitList_bound _ _ step) equal
  | vector element length =>
    cases right <;> simp at compatible
    rename_i element' length'
    obtain ⟨rfl, inner⟩ := compatible
    -- One position, one width of element, so one node.
    obtain ⟨ordinal, rfl, inside⟩ := resolveStep_vector_inv resolved
    rw [resolveStep_vector _ _ _ inside, compatibleAt_itemLength inner] at resolved
    rw [resolveStep_vector _ _ _ inside] at resolved'
    simp only [Except.ok.injEq, Prod.mk.injEq] at resolved resolved'
    obtain ⟨rfl, rfl⟩ := resolved
    obtain ⟨rfl, rfl⟩ := resolved'
    exact .child inner
  | list element limit =>
    cases right <;> simp at compatible
    rename_i element' limit'
    obtain ⟨rfl, inner⟩ := compatible
    rcases resolveStep_list_inv resolved with ⟨ordinal, rfl, inside⟩ | ⟨rfl, rfl, rfl⟩
    · -- One position, one width of element, so one node below the length.
      rw [resolveStep_list _ _ _ inside, compatibleAt_itemLength inner] at resolved
      rw [resolveStep_list _ _ _ inside] at resolved'
      generalize gindexConcat 2 (nextPow2 ((limit * element'.itemLength + bytesPerChunk - 1) /
        bytesPerChunk) + ordinal * element'.itemLength / bytesPerChunk) = joined
        at resolved resolved'
      cases joined with
      | error fault => cases resolved
      | ok joined =>
        simp only [Bind.bind, Except.bind, Pure.pure, Except.pure, Except.ok.injEq,
          Prod.mk.injEq] at resolved resolved'
        obtain ⟨rfl, rfl⟩ := resolved
        obtain ⟨rfl, rfl⟩ := resolved'
        exact .child inner
    · rcases resolveStep_list_inv resolved' with ⟨_, wrong, _⟩ | ⟨_, rfl, rfl⟩
      · cases wrong
      · exact .of_eq rfl
  | progressiveList element limit =>
    cases right <;> simp at compatible
    rename_i element' limit'
    rcases resolveStep_progressiveList_inv resolved with ⟨ordinal, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · -- One position, one width of element, so one spine node.
      rw [resolveStep_progressiveList, compatibleAt_itemLength compatible] at resolved
      rw [resolveStep_progressiveList] at resolved'
      simp only [Except.ok.injEq, Prod.mk.injEq] at resolved resolved'
      obtain ⟨rfl, rfl⟩ := resolved
      obtain ⟨rfl, rfl⟩ := resolved'
      exact .child compatible
    · rcases resolveStep_progressiveList_inv resolved' with ⟨_, wrong⟩ | ⟨_, rfl, rfl⟩
      · cases wrong
      · exact .of_eq rfl
  | container names fields =>
    cases right <;> simp at compatible
    rename_i names' fields'
    obtain ⟨rfl, fitted⟩ := compatible
    obtain ⟨length, pairs⟩ := fieldsCompatible_getElem? fitted
    -- One list of names, so one ordinal, and one count of fields, so one node.
    obtain ⟨ordinal, child, found, picked, rfl, rfl⟩ := resolveStep_container_inv resolved
    obtain ⟨ordinal', child', found', picked', rfl, rfl⟩ := resolveStep_container_inv resolved'
    rw [found] at found'
    cases found'
    rw [length]
    exact .child (pairs _ _ _ picked picked')
  | progressiveContainer active names fields =>
    cases right <;> simp at compatible
    rename_i active' names' fields'
    rcases resolveStep_progressiveContainer_inv resolved with
      ⟨ordinal, position, child, found, picked, placed, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · rcases resolveStep_progressiveContainer_inv resolved' with
        ⟨ordinal', position', child', found', picked', placed', rfl, rfl⟩ | ⟨rfl, _, _⟩
      · -- One name, which the two layouts place at one position, holding compatible fields.
        obtain ⟨name, named, other⟩ := fieldOrdinal_named found
        have entry := placedOrdinals_mem (layoutPosition_ok.mp placed) (getElem?_of_idxOf? named)
        have entry' := placedOrdinals_mem (layoutPosition_ok.mp placed')
          (getElem?_of_idxOf? (other _ _ found'))
        have same : position = position' := layoutsAgree_name_position compatible entry entry' rfl
        subst same
        obtain ⟨_, leftType, rightType, leftPicked, rightPicked, fits⟩ :=
          layoutsAgree_shared_position compatible entry entry' rfl
        simp only [picked, picked', Option.some.injEq] at leftPicked rightPicked
        subst leftPicked rightPicked
        exact .child fits
      · simp [fieldOrdinal, throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at found
    · rcases resolveStep_progressiveContainer_inv resolved' with
        ⟨_, _, _, found', _⟩ | ⟨_, rfl, rfl⟩
      · simp [fieldOrdinal, throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at found'
      · exact .of_eq rfl
  | compatibleUnion selectors options =>
    cases right <;> simp at compatible
    rename_i selectors' options'
    rw [unionOptionsAgree_iff] at compatible
    rcases resolveStep_compatibleUnion_inv resolved with
      ⟨selector, slot, child, rfl, _, picked, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · -- Every option hangs at the contents node, and every pair of options is compatible.
      rcases resolveStep_compatibleUnion_inv resolved' with
        ⟨_, _, child', _, _, picked', rfl, rfl⟩ | ⟨wrong, _, _⟩
      · exact .child (compatible _ (List.mem_of_getElem? picked) _ (List.mem_of_getElem? picked'))
      · cases wrong
    · rcases resolveStep_compatibleUnion_inv resolved' with ⟨_, _, _, wrong, _⟩ | ⟨_, rfl, rfl⟩
      · cases wrong
      · exact .of_eq rfl

/-- Along one path, two equal types, or two compatible at a budget, select one node. -/
theorem getGeneralizedIndex_stable_at : ∀ (path : List PathStep) {budget : Nat}
    {left right : Desc} {index index' : Nat},
    (left = right ∨ compatibleAt budget left right = true) →
    getGeneralizedIndex left path = .ok index → getGeneralizedIndex right path = .ok index' →
    index = index'
  | [], _, _, _, _, _, _, resolved, resolved' => by
    simp only [getGeneralizedIndex_nil, Except.ok.injEq] at resolved resolved'
    rw [← resolved, ← resolved']
  | step :: rest, budget, left, right, index, index', related, resolved, resolved' => by
    rcases related with rfl | compatible
    · rw [resolved] at resolved'
      exact Except.ok.inj resolved'
    cases budget with
    | zero => simp [compatibleAt] at compatible
    | succ budget =>
      -- Both first steps resolve, onto one node.
      cases first : left.resolveStep step with
      | error fault => simp [getGeneralizedIndex, first, Bind.bind, Except.bind] at resolved
      | ok resolution =>
      cases first' : right.resolveStep step with
      | error fault => simp [getGeneralizedIndex, first', Bind.bind, Except.bind] at resolved'
      | ok resolution' =>
      obtain ⟨head, target⟩ := resolution
      obtain ⟨head', target'⟩ := resolution'
      obtain ⟨same, ends, children⟩ := resolveStep_compatible compatible first first'
      simp only at same ends children
      subst same
      cases target with
      | none =>
        cases target' with
        | some => simp at ends
        | none =>
          -- A mixing word ends the path, at its own node.
          cases rest with
          | nil =>
            rw [getGeneralizedIndex_terminal first] at resolved
            rw [getGeneralizedIndex_terminal first'] at resolved'
            rw [← Except.ok.inj resolved, ← Except.ok.inj resolved']
          | cons next rest => simp [getGeneralizedIndex_after_terminal first] at resolved
      | some child =>
        cases target' with
        | none => simp at ends
        | some child' =>
          -- The rest of the path runs through compatible children, onto one node below.
          rw [getGeneralizedIndex_cons first] at resolved
          rw [getGeneralizedIndex_cons first'] at resolved'
          cases below : getGeneralizedIndex child rest with
          | error fault => simp [below, Bind.bind, Except.bind] at resolved
          | ok tail =>
          cases below' : getGeneralizedIndex child' rest with
          | error fault => simp [below', Bind.bind, Except.bind] at resolved'
          | ok tail' =>
          have same :=
            getGeneralizedIndex_stable_at rest (children child child' rfl rfl) below below'
          subst same
          simp only [below, below', Bind.bind, Except.bind] at resolved resolved'
          rw [resolved] at resolved'
          exact Except.ok.inj resolved'

/-- EIP-8016: a path that two compatible types both resolve selects the same index in both. -/
theorem getGeneralizedIndex_stable {left right : Desc} (compatible : isCompatible left right = true)
    {path : List PathStep} {index index' : Nat}
    (resolved : getGeneralizedIndex left path = .ok index)
    (resolved' : getGeneralizedIndex right path = .ok index') :
    index = index' :=
  getGeneralizedIndex_stable_at path (.inr compatible) resolved resolved'

end EthLib.Serialization.Ssz
