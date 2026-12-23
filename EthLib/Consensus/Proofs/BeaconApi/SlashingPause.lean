module

public import EthLib.Consensus.BeaconApi.SlashingPause

/-!
# Beacon API outcomes during the pause on attester slashings

A request barred by the pause causes no broadcast, change of seen keys or event.
-/

@[expose] public section

namespace EthLib.Consensus.SlashingPause

open Base BeaconApi

variable {preset : Preset} {fork : Fork} {policy : SlashingPause}
  {context : SubmitContext preset fork} {seen : Seen} {sources : BlockSources preset fork}
  {level : BroadcastValidation} {signed : SignedBeaconBlock preset fork}
  {optimistic : OptimisticStore preset fork} {outcome : PublishOutcome}

/-- No validation level broadcasts or imports a block barred by the pause. -/
theorem publishBlock_refused (barred : policy.allowsBlock context.config signed.message = false) :
    policy.publishBlock context sources seen level signed =
      (.refused "block contains attester slashings", context.store, seen) := by
  simp [publishBlock, barred]

/-- A block barred by the pause produces neither a gossip event nor an import event. -/
theorem publishBlockEvents_empty
    (barred : policy.allowsBlock context.config signed.message = false) :
    policy.publishBlockEvents context seen optimistic signed outcome = .ok [] := by
  simp [publishBlockEvents, barred]

/-- Every other block gets the ordinary publication checks. -/
theorem publishBlock_eq (allowed : policy.allowsBlock context.config signed.message = true) :
    policy.publishBlock context sources seen level signed =
      BeaconApi.publishBlock context sources seen level signed := by
  simp [publishBlock, allowed]

/-- Every other block keeps its ordinary gossip and import events. -/
theorem publishBlockEvents_eq (allowed : policy.allowsBlock context.config signed.message = true) :
    policy.publishBlockEvents context seen optimistic signed outcome =
      BeaconApi.publishBlockEvents context seen optimistic signed outcome := by
  simp [publishBlockEvents, allowed]

/-- The node declines to publish the slashing and records neither indices nor events. -/
theorem submitPool_failed {slashing : AttesterSlashing preset fork}
    (paused : policy.allowsStandalone context.config context.store = .ok false) :
    policy.submitPool context seen (.attesterSlashing slashing) =
      .ok (.failed [(0, "attester slashings are disabled")], seen, []) := by
  simp [submitPool, paused, bind, Except.bind, pure, Except.pure]

/-- All other pool requests, including proposer slashings, keep their checks and events. -/
theorem submitPool_eq {request : PoolRequest preset fork}
    -- Only an attester slashing needs the store clock to permit publication.
    (allowed : ∀ slashing, request = .attesterSlashing slashing →
      policy.allowsStandalone context.config context.store = .ok true) :
    -- The ordinary events, failures and seen keys all agree.
    policy.submitPool context seen request = (do
      let events ← (submittedEvents context seen (request.items context)).mapError .ssz
      let (result, after) := BeaconApi.submitPool context seen request
      return (result, after, events)) := by
  cases request with
  | attesterSlashing slashing =>
    simp [submitPool, allowed slashing rfl, bind, Except.bind]
  | _ => rfl

end EthLib.Consensus.SlashingPause
