module

public import EthLib.Consensus.Proofs.ForkChoice.BlockStates
public import EthLib.Consensus.Proofs.ForkChoice.SharedAncestry
public import EthLib.Serialization.Proofs.Ssz.Typed.Root
import EthLib.Base.Except
import EthLib.Consensus.Proofs.Containers.State
import EthLib.Consensus.Proofs.Transition.Execution
import EthLib.Consensus.Proofs.Transition.Slot
import EthLib.Consensus.Proofs.Transition.StateTransition

/-!
# Proofs: two stores agree on the states of shared blocks

From one anchor, both stores run one setting of the signature checks.

The other outcome is two different blocks at one root, which is a hash collision.

The stores may have judged payloads with different execution engines.

From any two anchors, the other outcome is a SHA-256 collision at the shared root.
-/

@[expose] public section

namespace EthLib.Consensus

open Base

variable {preset : Preset} {fork : Fork} {config : Config}
  {anchorState : BeaconState preset fork} {anchorBlock : BeaconBlock preset fork}

/-! ## One block gives one state, whichever engine judged its payload -/

/-- Two steps of the transition give the same value whenever both give one. -/
private def Agree {α : Type} (one two : Except TransitionError α) : Prop :=
  ∀ a b, one = .ok a → two = .ok b → a = b

private theorem Agree.same {α : Type} (step : Except TransitionError α) : Agree step step :=
  fun _ _ one two => Except.ok.inj (one.symm.trans two)

private theorem Agree.bind {α β : Type} {one two : Except TransitionError α}
    {next other : α → Except TransitionError β} (first : Agree one two)
    (rest : ∀ a, Agree (next a) (other a)) : Agree (one >>= next) (two >>= other) := by
  intro a b left right
  obtain ⟨x, xOk, leftRest⟩ := bind_ok_iff.mp left
  obtain ⟨y, yOk, rightRest⟩ := bind_ok_iff.mp right
  obtain rfl := first x y xOk yOk
  exact rest x a b leftRest rightRest

/-- The execution engine only accepts or refuses a payload: it does not change the state. -/
private theorem agree_processExecutionPayload {engine other : ExecutionEngine preset fork}
    (state : BeaconState preset fork) (body : BeaconBlockBody preset fork)
    (execution : .bellatrix ≤ fork ∧ fork < .glamsterdam) :
    Agree (processExecutionPayload config engine state body execution)
      (processExecutionPayload config other state body execution) := by
  -- Each step that succeeds writes the header of the payload, which the body fixes.
  intro a b left right
  obtain ⟨-, header, made, rfl⟩ := processExecutionPayload_ok left
  obtain ⟨-, header', made', rfl⟩ := processExecutionPayload_ok right
  rw [made, Except.ok.injEq] at made'
  rw [made']

/-- Two engines that both accept a block give one state after it. -/
private theorem agree_processBlock {checks : SignatureChecks}
    {engine other : ExecutionEngine preset fork} (state : BeaconState preset fork)
    (block : BeaconBlock preset fork) :
    Agree (processBlock config checks engine state block)
      (processBlock config checks other state block) := by
  have execution : ∀ (s : BeaconState preset fork) (bellatrix : .bellatrix ≤ fork),
      Agree (processBlockExecution config checks engine s block.body bellatrix)
        (processBlockExecution config checks other s block.body bellatrix) := by
    intro s bellatrix
    unfold processBlockExecution
    split
    · exact .same _
    split
    · exact .bind (.same _) fun _ => agree_processExecutionPayload _ _ _
    dsimp only
    split
    · exact agree_processExecutionPayload _ _ _
    · exact .same _
  have before : Agree (stateBeforeOperations config checks engine state block)
      (stateBeforeOperations config checks other state block) := by
    unfold stateBeforeOperations
    refine .bind (.same _) fun _ => .bind (.same _) fun s => .bind ?_ fun _ => .same _
    split
    · exact execution s _
    · exact .same _
  unfold processBlock processBlockAltair
  split
  · exact .bind before fun _ => .same _
  · exact .bind before fun _ => .same _

/-- One block after one parent state gives one state, whichever engine judged its payload. -/
private theorem stateTransition_eq_of_engines {checks : SignatureChecks}
    {engine other : ExecutionEngine preset fork} {state left right : BeaconState preset fork}
    {one two : SignedBeaconBlock preset fork}
    -- The two signed blocks carry the same block.
    (message : one.message = two.message)
    -- The transition under the first engine gives `left`.
    (leftOk : stateTransition config checks engine state one true = .ok left)
    -- The transition under the second engine gives `right`.
    (rightOk : stateTransition config checks other state two true = .ok right) :
    -- The two states are equal.
    left = right := by
  obtain ⟨run, rfl⟩ := stateTransition_steps leftOk
  obtain ⟨run', rfl⟩ := stateTransition_steps rightOk
  have advancedOk := run.advancedOk
  have advancedOk' := run'.advancedOk
  have processed := run.block.processedOk
  have processed' := run'.block.processedOk
  rw [message] at advancedOk processed
  have advanced := Except.ok.inj (advancedOk.symm.trans advancedOk')
  conv at processed => lhs; rw [advanced]
  exact agree_processBlock _ _ _ _ processed processed'

/-! ## Two stores from one anchor -/

/-- Two stores from one anchor and one setting of the checks hold one state for a shared root.

The other outcome is two different blocks at one root. -/
theorem Store.ForwardReachableWith.blockStates_eq_or_collision {checks : SignatureChecks}
    {first second : Store preset fork}
    -- The handlers build each store from the anchor, with the same signature checks.
    (one : Store.ForwardReachableWith config checks anchorState anchorBlock first)
    (two : Store.ForwardReachableWith config checks anchorState anchorBlock second)
    {root : Root} {left right : BeaconState preset fork}
    -- The first store holds the state `left` for `root`.
    (leftFound : first.blockStates[root]? = some left)
    -- The second holds `right` for it.
    (rightFound : second.blockStates[root]? = some right) :
    -- The states are equal, or the two stores hold different blocks at one root.
    left = right ∨
      ∃ collisionRoot collision,
        Store.findBlockCollision first second [collisionRoot] = some collision := by
  -- Strong induction on the slot of the state, down the parents of the block.
  generalize height : left.slot.toNat = slot
  induction slot using Nat.strong_induction_on generalizing root left right with
  | _ slot ih =>
    obtain ⟨block, leftBlock⟩ := one.reachable.known_of_blockState leftFound
    obtain ⟨block', rightBlock⟩ := two.reachable.known_of_blockState rightFound
    by_cases same : block = block'
    swap
    · exact .inr ⟨root, (root, block, block'),
        by simp [Store.findBlockCollision, leftBlock, rightBlock, same]⟩
    subst same
    obtain ⟨kept, keptFound, isAnchor, produced⟩ := one.blockStatesFromParents leftBlock
    rw [leftFound, Option.some.injEq] at keptFound
    subst keptFound
    obtain ⟨kept, keptFound, isAnchor', produced'⟩ := two.blockStatesFromParents rightBlock
    rw [rightFound, Option.some.injEq] at keptFound
    subst keptFound
    by_cases anchored : block = anchorBlock
    · exact .inl ((isAnchor anchored).trans (isAnchor' anchored).symm)
    obtain ⟨parent, firstChecks, engine, signed, rfl, message, parentFound, transition⟩ :=
      produced anchored
    obtain ⟨parent', secondChecks, engine', signed', rfl, message', parentFound',
      transition'⟩ := produced' anchored
    obtain ⟨earlier, atSlot⟩ := stateTransition_slot transition
    have lower : parent.slot.toNat < slot := by
      rw [← height, atSlot]
      exact UInt64.lt_iff_toNat_lt.mp earlier
    rcases ih _ lower parentFound parentFound' rfl with parents | collision
    swap
    · exact .inr collision
    subst parents
    exact .inl (stateTransition_eq_of_engines (message.trans message'.symm) transition transition')

/-! ## Two stores from any anchors -/

open Serialization.Ssz in
/-- At `root`, the SSZ trees of two stores' blocks, or of their states, give a SHA-256 collision.

The search over the messages of the two trees finds it. -/
def Store.TreeCollisionAt (first second : Store preset fork) (root : Root) : Prop :=
  ∃ leftTree rightTree x y,
    -- The two trees are those of the blocks that the stores hold at `root`,
    ((∃ leftBlock rightBlock : BeaconBlock preset fork,
        first.blocks[root]? = some leftBlock ∧ second.blocks[root]? = some rightBlock ∧
        valueTree (SszType.desc (BeaconBlock preset fork)) (SszType.toValue leftBlock) =
          .ok leftTree ∧
        valueTree (SszType.desc (BeaconBlock preset fork)) (SszType.toValue rightBlock) =
          .ok rightTree) ∨
      -- or those of the states that they hold at `root`.
      (∃ leftState rightState : BeaconState preset fork,
        first.blockStates[root]? = some leftState ∧ second.blockStates[root]? = some rightState ∧
        valueTree (SszType.desc (BeaconState preset fork)) (SszType.toValue leftState) =
          .ok leftTree ∧
        valueTree (SszType.desc (BeaconState preset fork)) (SszType.toValue rightState) =
          .ok rightTree)) ∧
    -- The search finds a message of each tree, and the two are distinct with one digest.
    findMessageCollision leftTree.messages rightTree.messages = some (x, y) ∧
    x ∈ leftTree.messages ∧ y ∈ rightTree.messages ∧ MessageCollision x y

open Serialization.Ssz in
/-- Two stores from any anchors hold one block and one state for a root that both have a state for.

The other outcome is a SHA-256 collision at that root.

Each store keeps a block at its hash tree root, and its state at the block's state root. -/
theorem Store.Reachable.blockStates_eq_or_collision
    -- The SSZ laws of blocks and states need these preset lengths to be positive.
    [NeZero preset.BYTES_PER_LOGS_BLOOM.toNat] [NeZero preset.SYNC_COMMITTEE_SIZE.toNat]
    [NeZero preset.SLOTS_PER_HISTORICAL_ROOT.toNat]
    [NeZero preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat]
    [NeZero preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat]
    [NeZero ((preset.MIN_SEED_LOOKAHEAD.toNat + 1) * preset.SLOTS_PER_EPOCH.toNat)]
    [NeZero preset.PTC_SIZE.toNat] [NeZero (2 * preset.SLOTS_PER_EPOCH.toNat)]
    [NeZero ((preset.MIN_SEED_LOOKAHEAD.toNat + 2) * preset.SLOTS_PER_EPOCH.toNat)]
    [NeZero preset.MAX_COMMITTEES_PER_SLOT.toNat]
    {firstConfig secondConfig : Config}
    {firstAnchor secondAnchor : BeaconState preset fork}
    {firstAnchorBlock secondAnchorBlock : BeaconBlock preset fork}
    {first second : Store preset fork}
    -- The handlers build the first store from its anchor.
    (one : Store.Reachable firstConfig firstAnchor firstAnchorBlock first)
    -- They build the second from its own anchor, under its own config.
    (two : Store.Reachable secondConfig secondAnchor secondAnchorBlock second)
    {root : Root} {left right : BeaconState preset fork}
    -- The first store holds the state `left` for `root`.
    (leftFound : first.blockStates[root]? = some left)
    -- The second holds `right` for it.
    (rightFound : second.blockStates[root]? = some right) :
    -- The blocks at `root` are equal and so are the states,
    (first.blocks[root]? = second.blocks[root]? ∧ left = right) ∨
      -- or the two stores give a SHA-256 collision at `root`.
      Store.TreeCollisionAt first second root := by
  -- Both blocks hash to `root`.
  obtain ⟨leftBlock, leftKnown⟩ := one.known_of_blockState leftFound
  obtain ⟨rightBlock, rightKnown⟩ := two.known_of_blockState rightFound
  have leftRoot := one.root leftKnown
  have rightRoot := two.root rightKnown
  rcases SszType.hashTreeRoot_binding (SszType.sized_of_hashTreeRoot leftRoot)
      (SszType.sized_of_hashTreeRoot rightRoot) leftRoot rightRoot with
    rfl | ⟨leftTree, rightTree, leftOk, rightOk, x, y, collision⟩
  swap
  · exact .inr ⟨leftTree, rightTree, x, y,
      .inl ⟨leftBlock, rightBlock, leftKnown, rightKnown, leftOk, rightOk⟩, collision⟩
  -- So both states hash to the state root of that one block.
  have leftStateRoot := one.blockState_root leftKnown leftFound
  have rightStateRoot := two.blockState_root rightKnown rightFound
  rcases SszType.hashTreeRoot_binding (SszType.sized_of_hashTreeRoot leftStateRoot)
      (SszType.sized_of_hashTreeRoot rightStateRoot) leftStateRoot rightStateRoot with
    rfl | ⟨leftTree, rightTree, leftOk, rightOk, x, y, collision⟩
  · exact .inl ⟨leftKnown.trans rightKnown.symm, rfl⟩
  · exact .inr ⟨leftTree, rightTree, x, y,
      .inr ⟨left, right, leftFound, rightFound, leftOk, rightOk⟩, collision⟩

end EthLib.Consensus
