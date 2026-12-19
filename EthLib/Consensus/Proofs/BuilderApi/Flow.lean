module

public import EthLib.Consensus.BuilderApi
public import EthLib.Consensus.Proofs.BuilderApi.Bid

/-!
# Proofs: the body built from an accepted bid holds a payload on the state's head

From Bellatrix to Fulu, the unblinded payload extends the head that the proposer checked.

The proposer does not check the fee recipient of the bid, which may be the builder's own address.

From Deneb, the relay checks the payment to the proposer instead.
-/

@[expose] public section

namespace EthLib.Consensus.BuilderApi

open Base

variable {preset : Preset} {fork : Fork}

/-- From Bellatrix to Fulu, a body that unblinds holds the payload, whose header is the blinded one.
-/
theorem BlindedBeaconBlockBody.executionPayload_unblind
    {body : BlindedBeaconBlockBody preset fork} {range : HasBuilderApi fork}
    {payload : ExecutionPayload preset fork} {full : BeaconBlockBody preset fork}
    (made : body.unblind range payload = .ok full) :
    full.executionPayload range = payload ∧
      payload.header = .ok (body.executionPayloadHeader range) := by
  unfold BlindedBeaconBlockBody.unblind at made
  split at made
  · simp at made
  · rename_i header computed
    split at made
    · rename_i same
      simp only [Except.ok.injEq] at made
      subst made
      exact ⟨rfl, by rw [computed, same]⟩
    · simp at made

/-- From Bellatrix to Fulu, a body built from an accepted bid holds a payload on the state's head.
-/
theorem parentHash_unblind_of_processBid {config : Config} {checks : SignatureChecks}
    -- The proposer's state, the signed bid, the blinded body, the payload and the full body.
    {state : BeaconState preset fork} {range : HasBuilderApi fork}
    {signed : SignedBuilderBid preset fork}
    {body : BlindedBeaconBlockBody preset fork} {payload : ExecutionPayload preset fork}
    {full : BeaconBlockBody preset fork}
    -- The proposer accepts the bid.
    (accepted : processBid config checks state range signed = .ok ())
    -- The proposer builds the blinded body from the header of the bid.
    (fromBid : body.executionPayloadHeader range = signed.message.header)
    -- It unblinds that body with the payload that the builder reveals.
    (made : body.unblind range payload = .ok full) :
    -- The payload of the full body extends the latest payload header of the state.
    (full.executionPayload range).parentHash =
      (state.latestExecutionPayloadHeader range).blockHash := by
  -- The proposer accepts a bid only when the header of the bid extends the state.
  obtain ⟨onHead, -⟩ := processBid_ok_iff.mp accepted
  -- The payload unblinds the body only when its header is the header of the body.
  obtain ⟨held, header⟩ := BlindedBeaconBlockBody.executionPayload_unblind made
  -- The header of the payload is the header of the bid, which names that parent.
  rw [held, ← (ExecutionPayload.header_parentHash_feeRecipient header).1, fromBid, onHead]

end EthLib.Consensus.BuilderApi
