module

public import EthLib.Consensus.Proofs.DirectSafety.Execution
public import EthLib.Serialization.Proofs.Ssz.Typed.Root
import EthLib.Consensus.Proofs.Containers.Misc
import EthLib.Consensus.Proofs.Transition.BlockRoots
import EthLib.Consensus.Proofs.Transition.TargetUpgrades
import EthLib.Consensus.Proofs.Transition.PayloadInputs
import EthLib.Consensus.Proofs.Transition.RootLinks

/-!
# Hash evidence restricted to the supplied executions

Collision evidence uses the selected block headers, not beacon-state commitments.

States are included only for the zero-root alternative.

Caching a slot fills a zero state root of the latest header, unless the state hashes to zero.

A later slot can then refill it.
-/

@[expose] public section

namespace EthLib.Consensus.DirectSafety

open Base Serialization.Ssz Serialization.Ssz.SszType

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-- An object of a run whose root the evidence may name: a block header or a state. -/
inductive HashObject (preset : Preset) where
  | header (value : BeaconBlockHeader)
  | state (value : ForkedBeaconState preset)

/-- The root of the object, when hashing succeeds. -/
def HashObject.root (object : HashObject preset) : Option Root :=
  match object with
  | .header h => (hashTreeRoot h).toOption
  | .state s => (hashTreeRoot s.state).toOption

/-- The inputs of the binary hashes that the root of a header computes; none for a state. -/
def HashObject.messages (object : HashObject preset) : List Bytes :=
  match object with
  | .header h => valueMessages (SszType.desc BeaconBlockHeader) (SszType.toValue h)
  | .state _ => []

/-- The objects that a step exposes: its two states, their headers and the header of its block.

A slot step also exposes the state and the header after caching. -/
def _root_.EthLib.Consensus.Step.hashObjects {before after : ForkedBeaconState preset}
    (step : Step config checks before after) : List (HashObject preset) :=
  [.state before, .state after, .header before.state.latestBlockHeader,
    .header after.state.latestBlockHeader] ++
  (match step with
  | .slot _ => match (processSlot before.state).toOption with
    | none => []
    | some cached => [.state ⟨before.fork, cached⟩, .header cached.latestBlockHeader]
  | .block (fork := fork) _ signed _ _ => (blockHeader signed.message).toList.map HashObject.header)

/-- The objects of the steps of a run, with the first state and its header. -/
def _root_.EthLib.Consensus.Run.hashObjects {first last : ForkedBeaconState preset}
    (run : Run config checks first last) : List (HashObject preset) :=
  match run with
  | .nil => [.state first, .header first.state.latestBlockHeader]
  | .snoc pre step => pre.hashObjects ++ step.hashObjects

/-- The first object of the list whose root is zero, if any. -/
def findZeroRoot (objects : List (HashObject preset)) : Option (HashObject preset) :=
  objects.find? fun object => decide (object.root = some (Vector.replicate 32 0))

/-- An object that the zero search returns is one of the objects, and its root is zero. -/
theorem findZeroRoot_valid {objects : List (HashObject preset)} {object : HashObject preset}
    (found : findZeroRoot objects = some object) :
    object ∈ objects ∧ object.root = some (Vector.replicate 32 0) :=
  ⟨List.mem_of_find?_eq_some found, by simpa using List.find?_some found⟩

/-- The zero search fails exactly when no object has root zero. -/
theorem findZeroRoot_eq_none_iff {objects : List (HashObject preset)} :
    findZeroRoot objects = none ↔
      ∀ object ∈ objects, object.root ≠ some (Vector.replicate 32 0) := by
  simp [findZeroRoot, List.find?_eq_none]

/-- Two different inputs of the SHA-256 node hash with one digest, or an object whose root is zero.

Both are read among the given objects.

Each alternative says that a search over those objects returns one. -/
def HashEvidence (objects : List (HashObject preset)) : Prop :=
  (∃ x y, findMessageCollision (objects.flatMap HashObject.messages)
      (objects.flatMap HashObject.messages) = some (x, y)) ∨
    ∃ object, findZeroRoot objects = some object

/-- The searches find evidence exactly when that evidence exists.

Two different inputs of the node hash share a digest, or an object has root zero. -/
theorem hashEvidence_iff {objects : List (HashObject preset)} :
    HashEvidence objects ↔
      (∃ x ∈ objects.flatMap HashObject.messages, ∃ y ∈ objects.flatMap HashObject.messages,
        MessageCollision x y) ∨
      ∃ object ∈ objects, object.root = some (Vector.replicate 32 0) := by
  constructor
  · rintro (⟨x, y, found⟩ | ⟨object, found⟩)
    · obtain ⟨xMember, yMember, collision⟩ := findMessageCollision_valid found
      exact .inl ⟨x, xMember, y, yMember, collision⟩
    · exact .inr ⟨object, findZeroRoot_valid found⟩
  · rintro (⟨x, xMember, y, yMember, collision⟩ | ⟨object, member, zero⟩)
    · exact .inl (findMessageCollision_of_collision xMember yMember collision)
    · refine .inr (Option.isSome_iff_exists.mp (Option.isSome_iff_ne_none.mpr fun none => ?_))
      exact findZeroRoot_eq_none_iff.mp none object member zero

/-- Two headers among the objects with one root are equal, or the objects hold hash evidence. -/
theorem header_binding (objects : List (HashObject preset)) (a b : BeaconBlockHeader)
    -- Both headers are among the objects.
    (one : .header a ∈ objects) (two : .header b ∈ objects) (root : Root)
    -- Both headers hash to one root.
    (sameA : hashTreeRoot a = .ok root) (sameB : hashTreeRoot b = .ok root) :
    -- The headers are equal, or the objects hold a SHA-256 collision or a zero root.
    a = b ∨ HashEvidence objects := by
  rcases SszType.hashTreeRoot_binding a.commitmentSized b.commitmentSized sameA sameB with
    same | collision
  · exact .inl same
  · obtain ⟨leftTree, rightTree, leftOk, rightOk, x, y, _, leftMem, rightMem, collided⟩ :=
      collision
    right
    refine hashEvidence_iff.mpr (.inl ⟨x, List.mem_flatMap.mpr ⟨.header a, one, ?_⟩,
      y, List.mem_flatMap.mpr ⟨.header b, two, ?_⟩, collided⟩)
    · simpa [HashObject.messages, valueMessages_of_valueTree leftOk] using leftMem
    · simpa [HashObject.messages, valueMessages_of_valueTree rightOk] using rightMem

/-- A step never lowers the slot, and the header it adds is at the slot of the state before it. -/
theorem _root_.EthLib.Consensus.Step.slot_le_and_header_slot_eq
    {before after : ForkedBeaconState preset}
    (step : Step config checks before after) :
    before.state.slot.toNat ≤ after.state.slot.toNat ∧
      ∀ header ∈ step.headers, header.slot = before.state.slot := by
  cases step with
  | slot ok =>
    obtain ⟨advanced, advancedOk, upgraded⟩ := bind_ok_iff.mp ok
    obtain ⟨-, -, -, -, -, -, -, next⟩ := advanceSlot_cachedRoots advancedOk
    have kept : after.state.slot.toNat = advanced.slot.toNat :=
      congrArg UInt64.toNat (processUpgrades_slot upgraded)
    exact ⟨by omega, by simp [Step.headers]⟩
  | block engine signed due ok =>
    obtain ⟨blockRun, rfl⟩ := applySignedBlock_steps ok
    have same := (frame_processBlock blockRun.processedOk).slot
    refine ⟨by rw [same], ?_⟩
    intro header member
    simp only [Step.headers, Option.mem_toList] at member
    unfold blockHeader at member
    cases body : (hashTreeRoot signed.message.body).toOption <;>
      simp [body] at member
    subst header
    exact (processBlock_parentRoot blockRun.processedOk).1

/-- The slot never decreases along a run. -/
theorem _root_.EthLib.Consensus.Run.slot_le {a b : ForkedBeaconState preset}
    (run : Run config checks a b) :
    a.state.slot.toNat ≤ b.state.slot.toNat :=
  slot_le_of_chainSteps run.chainSteps

private theorem path_append_stable {g a b : ForkedBeaconState preset}
    (pre : Run config checks g a) (tail : Run config checks a b) (epoch : Epoch)
    (before : epoch.toNat * preset.SLOTS_PER_EPOCH.toNat < a.state.slot.toNat) :
    (pre.append tail).checkpointPath epoch = pre.checkpointPath epoch := by
  induction tail with
  | nil => rfl
  | @snoc middle last tail step ih =>
    have empty : step.headers.filter
        (fun h => h.slot.toNat ≤ epoch.toNat * preset.SLOTS_PER_EPOCH.toNat) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro h member
      have same := (Step.slot_le_and_header_slot_eq step).2 h member
      have bound := tail.slot_le
      simp only [same, decide_eq_true_eq]
      omega
    simpa only [Run.append, Run.checkpointPath, Run.headers, List.filter_append, empty,
      List.append_nil] using ih

/-- Differing checkpoint paths put the shared state no later than the epoch's first slot. -/
theorem _root_.EthLib.Consensus.Run.slot_le_of_checkpointPath_ne
    {g x a b : ForkedBeaconState preset}
    (shared : Run config checks g x) (left : Run config checks x a)
    (right : Run config checks x b) (epoch : Epoch)
    (differ : (shared.append left).checkpointPath epoch ≠
      (shared.append right).checkpointPath epoch) :
    x.state.slot.toNat ≤ epoch.toNat * preset.SLOTS_PER_EPOCH.toNat := by
  by_contra later
  have before := Nat.lt_of_not_ge later
  exact differ ((path_append_stable shared left epoch before).trans
    (path_append_stable shared right epoch before).symm)

private inductive HeaderChain (objects : List (HashObject preset)) :
    List BeaconBlockHeader → BeaconBlockHeader → Prop where
  | genesis {header} (zero : header.slot = 0) :
      HeaderChain objects [] header
  | block {headers parent header} (pre : HeaderChain objects headers parent)
      (parentRoot : hashTreeRoot parent = .ok header.parentRoot)
      (later : parent.slot < header.slot) (member : .header parent ∈ objects) :
      HeaderChain objects (headers ++ [header]) header

private theorem HeaderChain.mono {one two : List (HashObject preset)}
    {headers : List BeaconBlockHeader} {header : BeaconBlockHeader}
    (chain : HeaderChain one headers header) (subset : one ⊆ two) :
    HeaderChain two headers header := by
  induction chain with
  | genesis zero => exact .genesis zero
  | block _ parent later member ih => exact .block ih parent later (subset member)

private theorem HeaderChain.binding {objects : List (HashObject preset)}
    {one two : List BeaconBlockHeader} {a b : BeaconBlockHeader}
    (left : HeaderChain objects one a) (right : HeaderChain objects two b)
    (same : a = b) : one = two ∨ HashEvidence objects := by
  induction left generalizing two b with
  | genesis zero =>
    cases right with
    | genesis => exact .inl rfl
    | block pre parent later member =>
      have later := UInt64.lt_iff_toNat_lt.mp later
      rw [← same, zero] at later
      simp at later
  | @block headers parent header pre hashed later member ih =>
    cases right with
    | genesis zero =>
      have later := UInt64.lt_iff_toNat_lt.mp later
      rw [same, zero] at later
      simp at later
    | @block other parent' header' pre' hashed' later' member' =>
      cases same
      rcases header_binding objects parent parent' member member' _ hashed hashed'
          with eq | evidence
      · rcases ih pre' eq with eq | evidence
        · exact .inl (congrArg (· ++ [header]) eq)
        · exact .inr evidence
      · exact .inr evidence

private def HeaderState (objects : List (HashObject preset))
    (headers : List BeaconBlockHeader) (state : ForkedBeaconState preset) : Prop :=
  (state.state.latestBlockHeader.stateRoot ≠ Vector.replicate 32 0 ∧
    HeaderChain objects headers state.state.latestBlockHeader) ∨
  (state.state.latestBlockHeader.stateRoot = Vector.replicate 32 0 ∧
    state.state.latestBlockHeader.slot = state.state.slot ∧
    ∀ root, hashTreeRoot state.state = .ok root →
      HeaderChain objects headers { state.state.latestBlockHeader with stateRoot := root })

private theorem HeaderState.cached {objects : List (HashObject preset)}
    {headers : List BeaconBlockHeader} {state : ForkedBeaconState preset}
    (invariant : HeaderState objects headers state)
    {cached : BeaconState preset state.fork} (ok : processSlot state.state = .ok cached) :
    HeaderChain objects headers cached.latestBlockHeader := by
  obtain ⟨root, hashed, header⟩ := processSlot_latestBlockHeader ok
  rcases invariant with ⟨nonzero, chain⟩ | ⟨zero, _, pending⟩
  · simpa only [header, nonzero, ↓reduceIte] using chain
  · simpa only [header, zero, ↓reduceIte] using pending root hashed

private theorem HeaderState.mono {one two : List (HashObject preset)}
    {headers : List BeaconBlockHeader} {state : ForkedBeaconState preset}
    (invariant : HeaderState one headers state) (subset : one ⊆ two) :
    HeaderState two headers state := by
  rcases invariant with ⟨nonzero, chain⟩ | ⟨zero, slot, pending⟩
  · exact .inl ⟨nonzero, chain.mono subset⟩
  · exact .inr ⟨zero, slot, fun root hashed => (pending root hashed).mono subset⟩

private theorem run_header_state {g a : ForkedBeaconState preset}
    (run : Run config checks g a) (genesis : Genesis config checks g)
    (nonzero : ∀ object ∈ run.hashObjects, object.root ≠ some (Vector.replicate 32 0)) :
    HeaderState run.hashObjects run.headers a := by
  induction run with
  | nil =>
    obtain ⟨zeroSlot, zeroRoot⟩ := genesis_header genesis
    obtain ⟨_, _, _, _, initialized⟩ := genesis
    have stateSlot := (initializeBeaconStateFromEth1_checkpoints initialized).1
    right
    refine ⟨zeroRoot, zeroSlot.trans stateSlot.symm, ?_⟩
    intro root hashed
    exact HeaderChain.genesis zeroSlot
  | @snoc middle last pre step ih =>
    have invariant := (ih (fun object member =>
      nonzero object (List.mem_append_left _ member))).mono
        (fun _ member => List.mem_append_left step.hashObjects member)
    cases step with
    | slot ok =>
      obtain ⟨advanced, advancedOk, upgraded⟩ := bind_ok_iff.mp ok
      obtain ⟨cached, cachedOk, _, _, header, _, _, _⟩ :=
        advanceSlot_cachedRoots advancedOk
      have header := (latestBlockHeader_processUpgrades upgraded).trans header
      have chain := invariant.cached cachedOk
      left
      refine ⟨?_, ?_⟩
      · obtain ⟨root, hashed, filled⟩ := processSlot_latestBlockHeader cachedOk
        have nz := nonzero (.state middle) (by simp [Run.hashObjects, Step.hashObjects])
        have nzRoot : root ≠ Vector.replicate 32 0 := by
          intro eq
          exact nz (by simp [HashObject.root, hashed, eq, Except.toOption])
        rw [header, filled]
        split
        · exact nzRoot
        · assumption
      · simpa only [Run.headers, Run.hashObjects, Step.headers, List.append_nil, header] using chain
    | block engine signed due ok =>
      rename_i fork before after
      obtain ⟨blockRun, rfl⟩ := applySignedBlock_steps ok
      obtain ⟨slot, later, parent⟩ := processBlock_parentRoot blockRun.processedOk
      have ready : HeaderChain (pre.hashObjects ++ (Step.block engine signed due ok).hashObjects)
          pre.headers before.latestBlockHeader := by
        rcases invariant with ⟨_, chain⟩ | ⟨_, same, _⟩
        · exact chain
        · rw [same, slot] at later
          exact False.elim (UInt64.lt_irrefl _ later)
      obtain ⟨bodyRoot, bodyOk, header⟩ :=
        latestBlockHeader_processBlock blockRun.processedOk
      have stateRoot := blockRun.rootOk rfl
      right
      refine ⟨by simp only [header], ?_, ?_⟩
      · simpa only [header, (frame_processBlock blockRun.processedOk).slot] using slot
      · intro root hashed
        have eq : root = signed.message.stateRoot := Except.ok.inj (hashed.symm.trans stateRoot)
        subst root
        have selected : blockHeader signed.message = some
            ⟨signed.message.slot, signed.message.proposerIndex, signed.message.parentRoot,
              signed.message.stateRoot, bodyRoot⟩ := by
          simp [blockHeader, bodyOk, Except.toOption]
        simp only [Run.headers, Step.headers, selected, Option.toList_some, header]
        exact HeaderChain.block ready parent later
          (by simp [Run.hashObjects, Step.hashObjects, selected])

/-- Each header of a run is at or below the slot of its last state. -/
theorem _root_.EthLib.Consensus.Run.header_slot_le {g a : ForkedBeaconState preset}
    (run : Run config checks g a) :
    ∀ header ∈ run.headers, header.slot.toNat ≤ a.state.slot.toNat := by
  induction run with
  | nil => simp [Run.headers]
  | snoc pre step ih =>
    intro header member
    rcases List.mem_append.mp member with member | member
    · exact (ih header member).trans (Step.slot_le_and_header_slot_eq step).1
    · rw [(Step.slot_le_and_header_slot_eq step).2 header member]
      exact (Step.slot_le_and_header_slot_eq step).1

private theorem run_root_chain {g a : ForkedBeaconState preset}
    (run : Run config checks g a)
    -- The run starts at a genesis built from deposits.
    (genesis : Genesis config checks g)
    -- No object that the run hashes has root zero.
    (nonzero : ∀ object ∈ run.hashObjects, object.root ≠ some (Vector.replicate 32 0))
    {slot : Slot} {root : Root}
    -- The last state records `root` as the block root at `slot`.
    (read : getBlockRootAtSlot a.state slot = .ok root) :
    -- The run hashes a header.
    ∃ header : BeaconBlockHeader, .header header ∈ run.hashObjects ∧
      -- Its root is `root`.
      hashTreeRoot header = .ok root ∧
      -- The headers of the run up to `slot` chain to it by parent roots, from a header at slot 0.
      HeaderChain run.hashObjects
        (run.headers.filter fun h => h.slot.toNat ≤ slot.toNat) header := by
  induction run with
  | nil =>
    obtain ⟨_, _, _, _, initialized⟩ := genesis
    have zero := (initializeBeaconStateFromEth1_checkpoints initialized).1
    have before := (getBlockRootAtSlot_ok_iff.mp read).1
    rw [zero] at before
    simp [GENESIS_SLOT] at before
  | @snoc middle last pre step ih =>
    have nz : ∀ object ∈ pre.hashObjects, object.root ≠ some (Vector.replicate 32 0) :=
      fun object member => nonzero object (List.mem_append_left _ member)
    have liftEarlier (earlier : getBlockRootAtSlot middle.state slot = .ok root)
        (empty : step.headers.filter (fun h => h.slot.toNat ≤ slot.toNat) = []) :
        ∃ header : BeaconBlockHeader, .header header ∈ (pre.snoc step).hashObjects ∧
          hashTreeRoot header = .ok root ∧ HeaderChain (pre.snoc step).hashObjects
            ((pre.snoc step).headers.filter fun h => h.slot.toNat ≤ slot.toNat) header := by
      obtain ⟨header, member, hashed, chain⟩ := ih nz earlier
      refine ⟨header, List.mem_append_left _ member, hashed, ?_⟩
      simpa only [Run.headers, Run.hashObjects, List.filter_append, empty, List.append_nil] using
        chain.mono (fun _ member => List.mem_append_left step.hashObjects member)
    cases step with
    | slot ok =>
      obtain ⟨-, -, origin, -⟩ := advanceSlotAcross_cases ok
      rcases origin read with ⟨-, earlier⟩ | ⟨same, hashed⟩
      · exact liftEarlier earlier (by simp [Step.headers])
      -- The root at the slot before is that of the header that caching the slot leaves.
      · subst slot
        obtain ⟨advanced, advancedOk, upgraded⟩ := bind_ok_iff.mp ok
        obtain ⟨cached, cachedOk, _, _, header, _⟩ := advanceSlot_cachedRoots advancedOk
        rw [(latestBlockHeader_processUpgrades upgraded).trans header] at hashed
        have chain := ((run_header_state pre genesis nz).mono
          (fun _ member => List.mem_append_left (Step.slot ok).hashObjects member)).cached cachedOk
        refine ⟨cached.latestBlockHeader, ?_, hashed, ?_⟩
        · simp [Run.hashObjects, Step.hashObjects, cachedOk, Except.toOption]
        · have filtered : pre.headers.filter
              (fun h => h.slot.toNat ≤ middle.state.slot.toNat) = pre.headers :=
            List.filter_eq_self.mpr (fun h member => by simpa using pre.header_slot_le h member)
          simpa only [Run.headers, Run.hashObjects, Step.headers, List.append_nil, filtered]
            using chain
    | block engine signed due ok =>
      rename_i fork before after
      obtain ⟨blockRun, rfl⟩ := applySignedBlock_steps ok
      have frame := frame_processBlock blockRun.processedOk
      have roots := processBlock_blockRoots blockRun.processedOk
      have earlier : getBlockRootAtSlot before slot = .ok root := by
        simpa only [getBlockRootAtSlot_congr frame.slot roots] using read
      apply liftEarlier earlier
      apply List.filter_eq_nil_iff.mpr
      intro h member
      have same := (Step.slot_le_and_header_slot_eq (.block engine signed due ok)).2 h member
      have before := (getBlockRootAtSlot_ok_iff.mp earlier).1
      simp only [same, decide_eq_true_eq]
      omega

/-- Equal checkpoint roots identify equal header prefixes, or the scan finds hash evidence. -/
private theorem checkpoint_binding {g a b : ForkedBeaconState preset}
    -- Two runs from `g`.
    (left : Run config checks g a) (right : Run config checks g b)
    -- The runs start at a genesis built from deposits.
    (genesis : Genesis config checks g)
    -- The epoch and the root of a checkpoint.
    (epoch : Epoch) (root : Root)
    -- The last state of the left run records `root` for the epoch.
    (one : getBlockRoot a.state epoch = .ok root)
    -- The last state of the right run records `root` for the epoch.
    (two : getBlockRoot b.state epoch = .ok root) :
    -- The two runs have the same headers up to the first slot of the epoch.
    left.checkpointPath epoch = right.checkpointPath epoch ∨
      -- Otherwise the objects that the two runs hash hold hash evidence.
      HashEvidence (left.hashObjects ++ right.hashObjects) := by
  by_cases evidence : HashEvidence (left.hashObjects ++ right.hashObjects)
  · exact .inr evidence
  have nonzero : ∀ object ∈ left.hashObjects ++ right.hashObjects,
      object.root ≠ some (Vector.replicate 32 0) := by
    intro object member zero
    exact evidence (hashEvidence_iff.mpr (.inr ⟨object, member, zero⟩))
  obtain ⟨slot₁, start₁, read₁⟩ := getBlockRoot_ok_iff.mp one
  obtain ⟨slot₂, start₂, read₂⟩ := getBlockRoot_ok_iff.mp two
  have sameSlot : slot₁ = slot₂ := Except.ok.inj (start₁.symm.trans start₂)
  subst slot₂
  obtain ⟨h₁, mem₁, hash₁, chain₁⟩ := run_root_chain left genesis
    (fun object member => nonzero object (List.mem_append_left _ member)) read₁
  obtain ⟨h₂, mem₂, hash₂, chain₂⟩ := run_root_chain right genesis
    (fun object member => nonzero object (List.mem_append_right _ member)) read₂
  rcases header_binding _ h₁ h₂ (List.mem_append_left _ mem₁)
      (List.mem_append_right _ mem₂) root hash₁ hash₂ with same | collision
  · have chain₁ := chain₁.mono (fun _ member => List.mem_append_left right.hashObjects member)
    have chain₂ := chain₂.mono (fun _ member => List.mem_append_right left.hashObjects member)
    rcases chain₁.binding chain₂ same with paths | collision
    · left
      have start := (Uint64.mulChecked_ok_iff.mp start₁).2
      simpa only [Run.checkpointPath, start] using paths
    · exact False.elim (evidence collision)
  · exact False.elim (evidence collision)

/-- A run that extends another hashes every object that the run it extends hashes. -/
theorem hashObjects_append_subset {g a b : ForkedBeaconState preset}
    (pre : Run config checks g a) (tail : Run config checks a b) :
    pre.hashObjects ⊆ (pre.append tail).hashObjects := by
  induction tail with
  | nil => exact fun _ h => h
  | snoc tail step ih => exact fun _ h => List.mem_append_left _ (ih h)

private theorem hashEvidence_mono {one two : List (HashObject preset)}
    (subset : one ⊆ two) (evidence : HashEvidence one) : HashEvidence two := by
  rw [hashEvidence_iff] at evidence ⊢
  rcases evidence with ⟨x, xm, y, ym, collision⟩ | ⟨object, member, zero⟩
  · left
    have mem {z} (member : z ∈ one.flatMap HashObject.messages) :
        z ∈ two.flatMap HashObject.messages := by
      obtain ⟨object, member, hashed⟩ := List.mem_flatMap.mp member
      exact List.mem_flatMap.mpr ⟨object, subset member, hashed⟩
    exact ⟨x, mem xm, y, mem ym, collision⟩
  · exact .inr ⟨object, subset member, zero⟩

/-- Two runs whose prefixes record one root for an epoch have the same headers up to it. -/
theorem checkpoint_binding_prefixes {g a b a' b' : ForkedBeaconState preset}
    -- The runs start at one genesis built from deposits.
    (genesis : Genesis config checks g)
    -- The first run is a prefix to `a'` and the rest of the run to `a`.
    (preA : Run config checks g a') (tailA : Run config checks a' a)
    -- The second run is a prefix to `b'` and the rest of the run to `b`.
    (preB : Run config checks g b') (tailB : Run config checks b' b)
    -- The epoch and the root of a checkpoint.
    (epoch : Epoch) (root : Root)
    -- The last state of the first prefix records `root` for the epoch.
    (readA : getBlockRoot a'.state epoch = .ok root)
    -- The last state of the second prefix records `root` for the epoch.
    (readB : getBlockRoot b'.state epoch = .ok root)
    -- The first prefix ends after the first slot of the epoch.
    (earlyA : epoch.toNat * preset.SLOTS_PER_EPOCH.toNat < a'.state.slot.toNat)
    -- The second prefix ends after the first slot of the epoch too.
    (earlyB : epoch.toNat * preset.SLOTS_PER_EPOCH.toNat < b'.state.slot.toNat) :
    -- The two runs have the same headers up to the first slot of the epoch.
    (preA.append tailA).checkpointPath epoch = (preB.append tailB).checkpointPath epoch ∨
      -- Otherwise SHA-256 collides in a header root, or a header or state has root zero.
      HashEvidence ((preA.append tailA).hashObjects ++ (preB.append tailB).hashObjects) := by
  -- Each prefix ends after the first slot of the epoch, so its rest adds no header up to it.
  rcases checkpoint_binding preA preB genesis epoch root readA readB with same | evidence
  · exact .inl ((path_append_stable preA tailA epoch earlyA).trans
      (same.trans (path_append_stable preB tailB epoch earlyB).symm))
  · right
    apply hashEvidence_mono (one := preA.hashObjects ++ preB.hashObjects) _ evidence
    intro object member
    rcases List.mem_append.mp member with member | member
    · exact List.mem_append_left _ (hashObjects_append_subset preA tailA member)
    · exact List.mem_append_right _ (hashObjects_append_subset preB tailB member)

/-- Two slot steps of the runs that cache one root for an epoch give the same headers up to it. -/
theorem checkpoint_binding_cached {g a b before₁ after₁ before₂ after₂ : ForkedBeaconState preset}
    -- Two runs from `g`.
    (left : Run config checks g a) (right : Run config checks g b)
    -- The runs start at one genesis built from deposits.
    (genesis : Genesis config checks g)
    -- A slot step from `before₁` to `after₁`.
    (ok₁ : advanceSlotAcross config checks before₁ = .ok after₁)
    -- A slot step from `before₂` to `after₂`.
    (ok₂ : advanceSlotAcross config checks before₂ = .ok after₂)
    -- The left run contains the first step.
    (member₁ : left.Contains (.slot ok₁))
    -- The right run contains the second step.
    (member₂ : right.Contains (.slot ok₂))
    -- The states after caching the slot in each step.
    (cached₁ : BeaconState preset before₁.fork) (cached₂ : BeaconState preset before₂.fork)
    -- The first step caches its slot to `cached₁`.
    (cachedOk₁ : processSlot before₁.state = .ok cached₁)
    -- The second step caches its slot to `cached₂`.
    (cachedOk₂ : processSlot before₂.state = .ok cached₂)
    -- The epoch and the root of a checkpoint.
    (epoch : Epoch) (root : Root)
    -- The first cached state records `root` for the epoch.
    (read₁ : getBlockRoot cached₁ epoch = .ok root)
    -- The second cached state records `root` for the epoch.
    (read₂ : getBlockRoot cached₂ epoch = .ok root)
    -- The first step comes after the first slot of the epoch.
    (early₁ : epoch.toNat * preset.SLOTS_PER_EPOCH.toNat < before₁.state.slot.toNat)
    -- The second step comes after the first slot of the epoch.
    (early₂ : epoch.toNat * preset.SLOTS_PER_EPOCH.toNat < before₂.state.slot.toNat)
    -- The first step comes while the root of the epoch is still in the buffer.
    (recent₁ : before₁.state.slot.toNat <
      epoch.toNat * preset.SLOTS_PER_EPOCH.toNat + preset.SLOTS_PER_HISTORICAL_ROOT.toNat)
    -- The second step comes while the root of the epoch is still in the buffer.
    (recent₂ : before₂.state.slot.toNat <
      epoch.toNat * preset.SLOTS_PER_EPOCH.toNat + preset.SLOTS_PER_HISTORICAL_ROOT.toNat) :
    -- The two runs have the same headers up to the first slot of the epoch.
    left.checkpointPath epoch = right.checkpointPath epoch ∨
      -- Otherwise SHA-256 collides in a header root, or a header or state has root zero.
      HashEvidence (left.hashObjects ++ right.hashObjects) := by
  rw [getBlockRoot_processSlot cachedOk₁ recent₁] at read₁
  rw [getBlockRoot_processSlot cachedOk₂ recent₂] at read₂
  obtain ⟨pre₁, post₁, rfl⟩ := left.contains_split (.slot ok₁) member₁
  obtain ⟨pre₂, post₂, rfl⟩ := right.contains_split (.slot ok₂) member₂
  have result := checkpoint_binding_prefixes genesis pre₁ ((Run.nil.snoc (.slot ok₁)).append post₁)
    pre₂ ((Run.nil.snoc (.slot ok₂)).append post₂) epoch root read₁ read₂ early₁ early₂
  rwa [Run.append_assoc, Run.append_assoc] at result

end EthLib.Consensus.DirectSafety
