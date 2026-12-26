module

public import EthLib.Consensus.Proofs.ForkChoice.BlockStates
public import EthLib.Consensus.Proofs.ForkChoice.SharedAncestry
import EthLib.Base.Except
import EthLib.Consensus.Proofs.Transition.Slot
import EthLib.Consensus.Proofs.Transition.StateTransition

/-!
# Proofs: two stores from one anchor agree on the states of shared blocks

Or they hold two different blocks at one root.

The stores may have judged payloads with different execution engines.
-/

@[expose] public section

namespace EthLib.Consensus

open Base

variable {preset : Preset} {fork : Base.Fork} {config : Config}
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
  unfold processExecutionPayload
  -- The parent hash, the RANDAO mix, the time and the blob count are checked the same way.
  refine Agree.bind (.same _) fun _ => Agree.bind (.same _) fun _ => Agree.bind (.same _) fun _ =>
    Agree.bind (.same _) fun _ => Agree.bind (.same _) fun _ => Agree.bind (.same _) fun _ => ?_
  -- The engine only says yes or no, and the step stops on no.
  intro a b left right
  obtain ⟨_, -, leftRest⟩ := bind_ok_iff.mp left
  obtain ⟨_, -, rightRest⟩ := bind_ok_iff.mp right
  obtain ⟨_, -, leftRest⟩ := bind_ok_iff.mp leftRest
  obtain ⟨_, -, rightRest⟩ := bind_ok_iff.mp rightRest
  exact Agree.same _ a b leftRest rightRest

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

/-! ## Two stores from one anchor -/

/-- Two stores from one anchor hold one state at a shared root, or two blocks at one root. -/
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
      ∃ visited collision, Store.findBlockCollision first second [visited] = some collision := by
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
    obtain ⟨parent, checks', engine, signed, rfl, message, parentFound, transition⟩ :=
      produced anchored
    obtain ⟨parent', checks', engine', signed', rfl, message', parentFound', transition'⟩ :=
      produced' anchored
    obtain ⟨earlier, atSlot⟩ := stateTransition_slot transition
    have lower : parent.slot.toNat < slot := by
      rw [← height, atSlot]
      exact UInt64.lt_iff_toNat_lt.mp earlier
    rcases ih _ lower parentFound parentFound' rfl with parents | collision
    swap
    · exact .inr collision
    subst parents
    obtain ⟨run, rfl⟩ := stateTransition_steps transition
    obtain ⟨run', rfl⟩ := stateTransition_steps transition'
    have advancedOk := run.advancedOk
    have advancedOk' := run'.advancedOk
    have processed := run.block.processedOk
    have processed' := run'.block.processedOk
    rw [message] at advancedOk processed
    rw [message'] at advancedOk' processed'
    have advanced := Except.ok.inj (advancedOk.symm.trans advancedOk')
    conv at processed => lhs; rw [advanced]
    exact .inl (agree_processBlock _ _ _ _ processed processed')

end EthLib.Consensus
