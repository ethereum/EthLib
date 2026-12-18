module

public import EthLib.Consensus.Constants
public import EthLib.Consensus.ReqResp.Messages

/-!
# `Consensus.ReqResp.Concurrency`

How many requests a requester may have open at once with one protocol ID.

The source is the phase 0 networking specification, section Req/Resp interaction.
-/

@[expose] public section

namespace EthLib.Consensus

/-- Whether a requester may open one more stream for a protocol ID, given its streams to one peer.

It counts the open streams to that peer, each one request, given by its protocol ID. -/
def mayOpenStream (openStreams : List ProtocolId) (id : ProtocolId) : Bool :=
  -- The requester must not make more concurrent requests than the limit with one protocol ID.
  openStreams.count id < MAX_CONCURRENT_REQUESTS.toNat

end EthLib.Consensus
