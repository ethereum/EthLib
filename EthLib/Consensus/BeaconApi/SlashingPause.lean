module

public import EthLib.Consensus.BeaconApi.ObjectEvents
public import EthLib.Consensus.SlashingPause

/-!
# Publication through the Beacon API during the pause on attester slashings

[EIP-8560][pause], Blocks, Attester Slashings Outside Blocks and Other Operations.

[pause]: https://github.com/ethereum/EIPs/blob/255a0b123e449404e1fa8c732cd14a5afda3ca2b/EIPS/eip-8560.md#specification
-/

@[expose] public section

namespace EthLib.Consensus.SlashingPause

open Base BeaconApi Serialization.Ssz

variable {preset : Preset} {fork : Fork}

/-- Refuse a block barred by the pause at every level of broadcast validation. -/
def publishBlock (policy : SlashingPause) (context : SubmitContext preset fork)
    (sources : BlockSources preset fork) (seen : Seen) (level : BroadcastValidation)
    (signed : SignedBeaconBlock preset fork) : PublishOutcome × Store preset × Seen :=
  if policy.allowsBlock context.config signed.message then
    BeaconApi.publishBlock context sources seen level signed
  else (.refused "block contains attester slashings", context.store, seen)

/-- A block barred by the pause fails gossip, so it gives no event. -/
def publishBlockEvents (policy : SlashingPause) (context : SubmitContext preset fork)
    (seen : Seen) (optimistic : OptimisticStore preset fork)
    (signed : SignedBeaconBlock preset fork) (outcome : PublishOutcome) :
    Except Err (List (ObjectEvent preset fork)) :=
  -- Even a refused block can have a gossip event if it passes the topic checks.
  if policy.allowsBlock context.config signed.message then
    BeaconApi.publishBlockEvents context seen optimistic signed outcome
  else .ok []

/-- The pool answer, seen keys and events after applying the pause to a client request.

The [attester slashing endpoint][pool] takes one item and broadcasts it on success.

[pool]: https://github.com/ethereum/beacon-APIs/blob/0145e001d497de23313ea9263469f43077067afd/apis/beacon/pool/attester_slashings.v2.yaml#L38-L41 -/
def submitPool (policy : SlashingPause) (context : SubmitContext preset fork) (seen : Seen)
    (request : PoolRequest preset fork) :
    Except ForkChoiceError (SubmitOutcome × Seen × List (ObjectEvent preset fork)) := do
  if let .attesterSlashing _ := request then
    -- Check the store epoch before either validation or event generation.
    unless ← policy.allowsStandalone context.config context.store do
      return (.failed [(0, "attester slashings are disabled")], seen, [])
  let events ← (submittedEvents context seen (request.items context)).mapError .ssz
  let (outcome, after) := BeaconApi.submitPool context seen request
  return (outcome, after, events)

end EthLib.Consensus.SlashingPause
