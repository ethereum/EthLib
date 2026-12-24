module

public import EthLib.Networking.Discv5.Distance
public import EthLib.Networking.Discv5.Message
public import EthLib.Networking.Discv5.Table
public import EthLib.Networking.Enr.V4

/-!
# `Networking.Discv5.Exchange`

The rules that relate a discv5 answer to its request.

The source is the section Protocol Messages of [the wire spec].

A distance is a logarithmic distance from the node that received the FINDNODE.

Distance 0 asks for the record of that node itself.

Topic discovery, with REGTOPIC and TOPICQUERY, is not covered here.

[the wire spec]: https://github.com/ethereum/devp2p/blob/9a2eb4d5b9f652063eb28e55753fb877a311e07d/discovery/discv5/discv5-wire.md#L158-L241
-/

@[expose] public section

namespace EthLib.Networking.Discv5

open EthLib.Serialization.Rlp

namespace Message

/-- The type of the answer to a request.

It is none for a response, and for the topic requests, whose answers are not covered here. -/
def answerType : Message → Option UInt8
  -- PONG (0x02) is the reply to PING.
  | .ping .. => some 2
  -- NODES (0x04) is sent as a response to FINDNODE.
  | .findnode .. => some 4
  -- TALKRESP (0x06) is the response to TALKREQ.
  | .talkreq .. => some 6
  -- A response answers nothing; NODES also answers REGTOPIC and TOPICQUERY, left out here.
  | _ => none

end Message

/-- Whether a message answers a request: it has the type of the answer and the same request ID.
-/
def answersRequest (request answer : Message) : Bool :=
  -- The recipient must mirror the `request-id` of the request in the response.
  request.answerType == some answer.type && request.requestId == answer.requestId

/-- The node ID of a record in a message, when it is a record of the scheme v4 that verifies. -/
def recordNodeId (item : Item) : Option NodeId :=
  -- EIP-778: a record whose signature verifies under the scheme v4 gives its node ID.
  match Enr.ofItem item with
  | .ok r => if Enr.verifyV4 r then (Enr.nodeId r).toOption else none
  | .error _ => none

/-- Whether the records of a NODES answer match the distances that the FINDNODE asked for.

The recipient is the node that received the FINDNODE and sent the records. -/
def nodesMatch (recipient : NodeId) (distances : List Nat) (records : List Item) : Bool :=
  -- NODES: the requester should verify that the received nodes match the requested distances.
  records.all fun item =>
    match recordNodeId item with
    -- `logdistance(recipient, id)` is one of the requested distances.
    | some id => distances.contains (logDistance recipient id)
    -- Not in the source: a record that cannot be read, or does not verify, matches no distance.
    | none => false

/-- The recommended result limit for FINDNODE queries, 16 nodes, of [§FINDNODE Request][findnode].

[findnode]: https://github.com/ethereum/devp2p/blob/9a2eb4d5b9f652063eb28e55753fb877a311e07d/discovery/discv5/discv5-wire.md#findnode-request-0x03 -/
def FINDNODE_RESULT_LIMIT : Nat := 16

/-- The records that a node returns for a FINDNODE, from its own record and its node table.

It follows [§FINDNODE Request][findnode], with at most 16 records.

It relays only verified nodes, as [§Table Maintenance In Practice][maintenance] asks.

[findnode]: https://github.com/ethereum/devp2p/blob/9a2eb4d5b9f652063eb28e55753fb877a311e07d/discovery/discv5/discv5-wire.md#findnode-request-0x03
[maintenance]: https://github.com/ethereum/devp2p/blob/9a2eb4d5b9f652063eb28e55753fb877a311e07d/discovery/discv5/discv5-theory.md#table-maintenance-in-practice -/
def findnodeResult (ownRecord : Item) (table : Table) (distances : List Nat) : List Item :=
  -- When distance 0 is requested, the result set should contain the recipient's current record.
  --
  -- Not in the source: EthLib puts that record first, so that the limit never cuts it.
  let own := if distances.contains 0 then [ownRecord] else []
  -- The recipient should create the result set from its node table, by the requested distances.
  --
  -- Not in the source: each distance counts once, in the order of the request.
  let collected := distances.eraseDups.flatMap fun d =>
    -- Bucket `d - 1` holds the nodes at logarithmic distance `d`, for `1 ≤ d ≤ 256`.
    if h : 0 < d ∧ d ≤ BUCKET_COUNT then
      -- Implementations must avoid relaying any nodes whose liveness has not been verified.
      --
      -- Not in the source: a bucket gives its nodes from the least to the most recently seen.
      ((table.buckets[d - 1]'(by omega)).entries.filter (·.verified)).map (·.record)
    -- Distance 0 is the own record, added above, and a distance above 256 has no node.
    else []
  -- Implementations should limit the number of nodes in the result set, recommended 16.
  --
  -- Not in the source: the limit keeps the first 16 records, in the order above.
  (own ++ collected).take FINDNODE_RESULT_LIMIT

/-- The records cut into consecutive groups of `perMessage`, the last group possibly shorter.

No record gives one empty group. -/
def splitRecords (perMessage : Nat) (positive : 0 < perMessage) (records : List Item) :
    List (List Item) :=
  if records.length ≤ perMessage then [records]
  else records.take perMessage :: splitRecords perMessage positive (records.drop perMessage)
termination_by records.length
decreasing_by simp only [List.length_drop]; omega

/-- The NODES messages that answer a FINDNODE with records, `perMessage` records in each.

There are `ceil(n / perMessage)` messages for `n` records, and one message for none. -/
def splitNodes (requestId : ByteArray) (records : List Item) (perMessage : Nat)
    (positive : 0 < perMessage) : List Message :=
  -- UDP Communication: to stay below 1280 bytes, NODES responses are sent as multiple messages.
  --
  -- Not in the source: the number of records in a message, which the caller sets.
  --
  -- Not in the source: the records keep their order, cut into consecutive groups.
  --
  -- The packet size is not checked here, so the caller allows for the largest record.
  let groups := splitRecords perMessage positive records
  -- `total` is the total number of responses to the request, the same in every message.
  --
  -- For REGTOPIC and TOPICQUERY, `total` also counts REGCONFIRMATION or TOPICNODES messages.
  --
  -- So these messages answer a FINDNODE only.
  --
  -- Not in the source: an empty result still gets one NODES message, as an answer.
  groups.map fun group => .nodes requestId groups.length.toUInt64 group

/-- The NODES answers that a node keeps for its FINDNODE, among the messages that it receives.

A total of 0 keeps nothing. -/
def acceptNodes (limit : Nat) (request : Message) (received : List Message) : List Message :=
  -- Only the messages that answer the request, in the order that they arrive.
  let answers := received.filter (answersRequest request)
  match answers with
  -- `total` is the total number of responses to the request.
  --
  -- The source does not say which NODES message gives it; EthLib reads the first one.
  --
  -- Implementations may place a limit on `total`; past it, additional responses may be ignored.
  --
  -- Not in the source: answers past `total` are ignored too, so the node keeps `min(total, limit)`.
  | .nodes _ total _ :: _ => answers.take (min total.toNat limit)
  -- No answer, so nothing is kept.
  | _ => []

/-- The TALKRESP that answers a TALKREQ, or none for another message.

A protocol that the node knows has a handler, which gives the response to a request. -/
def talkResponse (handlers : ByteArray → Option (ByteArray → ByteArray)) :
    Message → Option Message
  -- The recipient must respond with a TALKRESP, whose `request-id` is that of the TALKREQ.
  --
  -- A known `protocol` gives the response of its handler.
  --
  -- An unknown `protocol` gets a TALKRESP with empty `response` data.
  | .talkreq id protocol request =>
    some (.talkresp id (((handlers protocol).map (· request)).getD .empty))
  -- Only a TALKREQ gets a TALKRESP.
  | _ => none

end EthLib.Networking.Discv5
