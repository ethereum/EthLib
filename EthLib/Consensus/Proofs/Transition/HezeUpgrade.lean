-- SPDX-License-Identifier: CC0-1.0 OR MIT OR Apache-2.0
module

public import EthLib.Consensus.Transition.ForkBoundary
import EthLib.Consensus.Proofs.Transition.ForkBoundary
import EthLib.Consensus.Proofs.Transition.BlockRoots
import EthLib.Consensus.Proofs.Transition.ParentPayload

/-!
# Proofs: the latest bid across the upgrade to Heze

Slots without a block, from a Gloas state to a Heze state, keep the latest bid.

The check of a parent payload from Heze on reads the slot of that bid.

See §Modified `process_parent_execution_payload` in the Heze beacon chain specification.

For a parent bid before the fork epoch, a Heze block checks the requests in the form of Gloas.
-/

@[expose] public section

namespace EthLib.Consensus

open Base

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-- A Gloas or Heze bid in the form of Heze, and none at the other forks.

A fork after Heze falls in the last case, so it needs a case of its own here. -/
private def latestBidAsHeze : (fork : Fork) →
    Since .glamsterdam fork (ExecutionPayloadBid preset fork) →
    Option (ExecutionPayloadBid preset .heze)
  | .glamsterdam, bid => some (upgradeBidToHeze (bid (by decide)))
  | .heze, bid => some (bid (by decide))
  | _, _ => none

/-- One slot, then its upgrades, keeps the fork from Gloas on and the bid in the form of Heze. -/
private theorem latestBidAsHeze_advanceSlotAcross {forked after : ForkedBeaconState preset}
    (computed : advanceSlotAcross config checks forked = .ok after)
    (gloas : .glamsterdam ≤ forked.fork) :
    .glamsterdam ≤ after.fork ∧
      latestBidAsHeze after.fork after.state.latestExecutionPayloadBid =
        latestBidAsHeze forked.fork forked.state.latestExecutionPayloadBid := by
  obtain ⟨stepped, steppedOk, upgraded⟩ := bind_ok_iff.mp computed
  refine ⟨Nat.le_trans gloas (processUpgrades_fork_le (forked := ⟨_, stepped⟩) upgraded), ?_⟩
  -- The upgrade to Heze converts the bid field by field, and the slot keeps it.
  rw [processUpgrades_read_of_glamsterdam_le
    (fun fork state => latestBidAsHeze fork state.latestExecutionPayloadBid) (fun _ => rfl)
    (forked := ⟨_, stepped⟩) upgraded gloas]
  exact congrArg _ (advanceSlot_latestBid steppedOk)

/-- Slots without a block, from a Gloas state to a Heze state, keep the latest bid.

The Heze state holds the Gloas bid, converted field by field. -/
theorem latestExecutionPayloadBid_processSlotsAcross_heze {state : BeaconState preset .glamsterdam}
    {after : BeaconState preset .heze} {slot : Slot}
    -- Slots without a block take the Gloas state `state` to the Heze state `after`.
    (computed : processSlotsAcross config checks ⟨.glamsterdam, state⟩ slot = .ok ⟨.heze, after⟩) :
    -- The bid of `after` is the bid of `state` in the form of Heze.
    after.latestExecutionPayloadBid (by decide) =
      upgradeBidToHeze (state.latestExecutionPayloadBid (by decide)) := by
  obtain ⟨-, advanced⟩ := processSlotsAcross_ok_iff.mp computed
  have kept := relation_of_advanceSlotsAcross
    (fun s t => .glamsterdam ≤ s.fork → .glamsterdam ≤ t.fork ∧
      latestBidAsHeze t.fork t.state.latestExecutionPayloadBid =
        latestBidAsHeze s.fork s.state.latestExecutionPayloadBid)
    (fun _ gloas => ⟨gloas, rfl⟩)
    (fun first second gloas =>
      have ⟨middle, same⟩ := first gloas
      have ⟨last, same'⟩ := second middle
      ⟨last, same'.trans same⟩)
    (fun step gloas => latestBidAsHeze_advanceSlotAcross step gloas) advanced (Nat.le_refl _)
  exact Option.some.inj kept.2

/-- From Heze, a block accepts a full parent with a bid before the fork only in the form of Gloas.

For the first Heze block after slots without a block, the theorem above gives that bid.

Its slot is that of the Gloas bid. -/
theorem processParentExecutionPayload_toGloas_of_preFork {fork : Fork}
    -- The fork is Gloas or later, with two states and the body of a block.
    {gloas : .glamsterdam ≤ fork} {state after : BeaconState preset fork}
    {body : BeaconBlockBody preset fork}
    -- The fork is Heze or later.
    (heze : .heze ≤ fork)
    -- The latest bid, that of the parent, is of a slot before the Heze fork epoch.
    (preFork : computeEpochAtSlot preset (state.latestExecutionPayloadBid gloas).slot <
      config.HEZE_FORK_EPOCH)
    -- The bid of the block builds on the block hash of that bid, so the parent is full.
    (full : (body.signedExecutionPayloadBid gloas).message.parentBlockHash =
      (state.latestExecutionPayloadBid gloas).blockHash)
    -- The block processes the payload of its parent and takes `state` to `after`.
    (computed : processParentExecutionPayload config checks state gloas body = .ok after) :
    -- The requests of the parent hold no post-quantum (PQ) registration.
    (body.parentExecutionRequests gloas).pqCount = 0 ∧
      -- In the form of Gloas, they have the root that the parent bid commits to.
      liftSsz (Serialization.Ssz.SszType.hashTreeRoot
        ((body.parentExecutionRequests gloas).toGloas gloas)) =
        .ok (state.latestExecutionPayloadBid gloas).executionRequestsRoot := by
  rcases processParentExecutionPayload_cases computed with ⟨empty, -⟩ | ⟨-, root, -⟩
  · exact absurd full empty
  -- Before the fork epoch, the root is that of the Gloas form, once no PQ registration is found.
  rw [parentRequestsRoot, dite_eq_left ⟨heze, preFork⟩, bind_ok_iff] at root
  obtain ⟨_, none, hashed⟩ := root
  exact ⟨ensure_ok_iff.mp none, hashed⟩

end EthLib.Consensus
