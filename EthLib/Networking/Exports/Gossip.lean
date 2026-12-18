module

public import EthLib.Base.Exports
public import EthLib.Base.Exports.PyDerive
public import EthLib.Base.Exports.PyValue
public import EthLib.Networking.Gossip.MessageId
public import EthLib.Networking.Gossip.Payload
public import EthLib.Networking.Gossip.Router
public import EthLib.Networking.Gossip.Rpc
public import EthLib.Networking.Gossip.Topic

/-!
# `Exports.Gossip`

C-ABI exports for the gossip message ID, payload, RPC and router.

The Python C extension calls them.

The router exports receive an RPC, join and leave a topic, publish, and run the heartbeat.

Another router export disconnects a peer.

Two more send the partial messages of the application: to chosen peers, or as a publish.

Another names the score events of the parts that the application validated.
-/

public section

namespace EthLib.Networking.Gossip.Exports

open EthLib.Exports (ExportError FromPy FromPyItems LawfulPy LawfulPyItems PlainPy PyValue Result
  ToPy ToPyItems UnreadArgument forkOfName fromPy pyExport rejectArgument toPy toResult)

-- An RPC crosses as a `dict` whose keys are the field names of its Lean structure, in snake case.
--
-- Each nested message crosses the same way, and each list as a `list`.
--
-- Every field has its key, in both directions.
derive_py SubOpts
derive_py_laws SubOpts
derive_py Message
derive_py_laws Message
derive_py IHave
derive_py_laws IHave
derive_py IWant
derive_py_laws IWant
derive_py Graft
derive_py_laws Graft
derive_py PeerInfo
derive_py_laws PeerInfo
derive_py Prune
derive_py_laws Prune
derive_py IDontWant
derive_py_laws IDontWant
derive_py ControlExtensions
derive_py_laws ControlExtensions
derive_py PartialMessagesExtension
derive_py_laws PartialMessagesExtension
derive_py Control
derive_py_laws Control
derive_py Rpc
derive_py_laws Rpc

/-- A rejected payload reaches Python with its code, and its message is the printed error. -/
instance : ExportError PayloadError where
  code := PayloadError.code
  message := reprStr

/-- A rejected topic reaches Python with its code, and its message is the printed error. -/
instance : ExportError TopicError where
  code := TopicError.code
  message := reprStr

/-- A rejected RPC reaches Python with its code, and its message is the printed error. -/
instance : ExportError RpcError where
  code := RpcError.code
  message := reprStr

/-- The message ID of a message on a topic of a named fork, from the payload cap, topic and data. -/
def messageIdOf (args : String × UInt64 × ByteArray × ByteArray) : Result MessageId := do
  let (fork, maxPayloadSize, topic, data) := args
  return messageId (← forkOfName fork.toUTF8) maxPayloadSize topic data

/-- The message ID of a message on a topic of a named fork.

The arguments are the name of the fork, the payload cap, the topic and the data.

They are typed values: the name of a fork is a `str`. -/
@[export eth_gossip_message_id]
def messageIdExport (args : PyValue) : Result PyValue :=
  pyExport messageIdOf args

/-- The SSZ bytes of the data of a gossip message, given the payload cap and the size bound. -/
@[export eth_gossip_decode_payload]
def decodePayloadExport (maxPayloadSize typeBound : UInt64) (data : ByteArray) :
    Result ByteArray :=
  toResult "gossip payload rejected" (decodePayload maxPayloadSize typeBound data)

/-- The RPC that the bytes encode, under the `StrictNoSign` policy and the size limit of the cap. -/
@[export eth_gossip_rpc_decode]
def rpcDecodeExport (args : PyValue) : Result PyValue :=
  pyExport (fun ((maxPayloadSize, data) : UInt64 × ByteArray) =>
    toResult "gossip RPC rejected" (decodeRpc maxPayloadSize data)) args

/-- The bytes of an RPC. -/
@[export eth_gossip_rpc_encode]
def rpcEncodeExport (args : PyValue) : Result PyValue :=
  pyExport (fun (rpc : Rpc) => (pure rpc.encode : Result ByteArray)) args

derive_py GossipsubParameters
derive_py_laws GossipsubParameters
derive_py ValidationResult
derive_py_laws ValidationResult
derive_py Standing
derive_py_laws Standing
/-- A map keyed by message ID crosses as the `list` of its entries, in the order of the IDs. -/
instance {β : Type} [ToPyItems β] : ToPy (Std.ExtTreeMap MessageId β compare) :=
  ⟨fun m => toPy m.toList⟩

/-- A map keyed by message ID is read from the `list` of its entries.

A later entry of a key wins; the Python wrapper passes each key once. -/
instance {β : Type} [FromPyItems β] : FromPy (Std.ExtTreeMap MessageId β compare) :=
  ⟨fun v => do
    let entries : List (MessageId × β) ← fromPy v
    return Std.ExtTreeMap.ofList entries compare⟩

/-- The entries of a map, read back, give that map. -/
theorem ofList_toList {β : Type} (m : Std.ExtTreeMap MessageId β compare) :
    Std.ExtTreeMap.ofList m.toList compare = m := by
  apply Std.ExtTreeMap.ext_getElem?
  intro k
  cases h : m[k]? with
  | some v =>
    exact Std.ExtTreeMap.getElem?_ofList_of_mem Std.ReflCmp.compare_self
      Std.ExtTreeMap.distinct_keys_toList (Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.2 h)
  | none =>
    apply Std.ExtTreeMap.getElem?_ofList_of_contains_eq_false
    rw [Std.ExtTreeMap.map_fst_toList_eq_keys, Std.ExtTreeMap.contains_keys,
      Std.ExtTreeMap.contains_eq_isSome_getElem?, h]
    rfl

instance {β : Type} [ToPyItems β] [FromPyItems β] [LawfulPyItems β] :
    LawfulPy (Std.ExtTreeMap MessageId β compare) where
  fromPy_toPy m := by
    show (do
      let entries : List (MessageId × β) ← fromPy (toPy m.toList)
      return Std.ExtTreeMap.ofList entries compare) = _
    rw [LawfulPy.fromPy_toPy]
    exact congrArg Except.ok (ofList_toList m)

instance {β : Type} [ToPyItems β] : PlainPy (Std.ExtTreeMap MessageId β compare) where
  isPlain_toPy := fun _ => rfl

derive_py MessageCache
derive_py_laws MessageCache
derive_py SeenCache
derive_py_laws SeenCache
derive_py GossipCounts
derive_py_laws GossipCounts
derive_py PartialMode
derive_py_laws PartialMode
derive_py RouterState
derive_py_laws RouterState
derive_py ScoreEvent
derive_py_laws ScoreEvent
derive_py RouterOutput
derive_py_laws RouterOutput

/-- The gossipsub parameters, from the slot duration in milliseconds and the slots per epoch.

Both are 64-bit integers, and an overflow of two epochs in milliseconds has code 0. -/
@[export eth_gossip_parameters]
def parametersExport (args : PyValue) : Result PyValue :=
  pyExport (fun ((slotDurationMs, slotsPerEpoch) : UInt64 × UInt64) =>
    toResult none ((gossipsubParameters slotDurationMs slotsPerEpoch).mapError fun _ =>
      UnreadArgument.mk "two epochs in milliseconds are not below 2^64")) args

derive_py ClientChoices
derive_py_laws ClientChoices

/-- The client choices, when they keep their bounds for the parameters. -/
def checkChoices (p : GossipsubParameters) (c : ClientChoices) : Result ClientChoices :=
  have : Decidable (c.Valid p) := by unfold ClientChoices.Valid; infer_instance
  if c.Valid p then pure c
  -- A topic both in the grace list and in the requests breaks the one bound on partial messages.
  else if c.partialGrace.any (· ∈ c.partialRequests) then
    rejectArgument none "client choices with a partial grace topic that is also a partial request"
  else rejectArgument none "client choices outside the bounds of gossipsub v1.1"

/-- The standing of a peer, from a table; a peer missing from it has every flag false.

The first entry for a peer counts. -/
def standingOf (standings : List (PeerId × Standing)) (peer : PeerId) : Standing :=
  (standings.lookup peer).getD {}

/-- What the router does with one RPC, with its client choices given as tables.

The arguments come in this order.

- The name of a fork, whose rule gives the ID of every message, whatever the digest of its topic.
- The payload cap, which the ID of every message takes.
- The gossipsub parameters, the client choices, then the two durations in milliseconds.
- The standing of some peers.
- The validation result of some message IDs.
- The time in milliseconds, the peer that sent the RPC, the RPC and the state.

A peer outside the standings has every flag false.

A message whose ID has no validation result is ignored.

In each table, the first entry for a key counts.

Client choices outside their bounds are rejected.

One rule for every message fits a router whose topics all carry digests of forks with that rule.

Phase 0 has one rule, and every fork from Altair on has another. -/
def receiveRpcOf (args : String × UInt64 × GossipsubParameters × ClientChoices × Nat × Nat ×
    List (PeerId × Standing) × List (MessageId × ValidationResult) × Nat × PeerId × Rpc ×
    RouterState) : Result (RouterState × RouterOutput) := do
  let (fork, maxPayloadSize, p, c, backoffMs, pruneBackoffMs, standings, results, now, src, rpc,
    s) := args
  let fork ← forkOfName fork.toUTF8
  let c ← checkChoices p c
  let msgId (m : Message) : MessageId := messageId fork maxPayloadSize m.topic.toUTF8 m.data
  let standing := standingOf standings
  let validate (m : Message) : ValidationResult :=
    (results.lookup (msgId m)).getD (.ignore "no validation result")
  return receiveRpc p c backoffMs pruneBackoffMs standing msgId validate now src rpc s

/-- What the router does with one RPC, given a fork name, the parameters, choices and tables.

The result is the new state, and what the router sends and delivers. -/
@[export eth_gossip_receive_rpc]
def receiveRpcExport (args : PyValue) : Result PyValue :=
  pyExport receiveRpcOf args

/-- The order of the peers by score in the exports, from a list of peers, the best first.

A peer missing from the list ranks after every listed peer. -/
def rankOf (ranking : List PeerId) : Rank := fun a b => ranking.idxOf a ≤ ranking.idxOf b

/-- The router after this node joins a topic, and the GRAFTs it sends.

The arguments are the parameters, some standings, the time in milliseconds, the topic and the state.

The mesh takes the first peers of each candidate list. -/
def joinOf (args : GossipsubParameters × List (PeerId × Standing) × Nat × String × RouterState) :
    Result (RouterState × RouterOutput) := do
  let (p, standings, now, topic, s) := args
  return join p Select.first (standingOf standings) now topic s

/-- The router after this node joins a topic, given the parameters and some standings. -/
@[export eth_gossip_join]
def joinExport (args : PyValue) : Result PyValue :=
  pyExport joinOf args

/-- The router after this node leaves a topic, and the PRUNEs it sends.

The arguments are the parameters, the choices, the time in milliseconds, the topic and the state.

The parameters serve only to check the client choices. -/
def leaveOf (args : GossipsubParameters × ClientChoices × Nat × String × RouterState) :
    Result (RouterState × RouterOutput) := do
  let (p, c, now, topic, s) := args
  let c ← checkChoices p c
  return leave c now topic s

/-- The router after this node leaves a topic, given the parameters and the client choices. -/
@[export eth_gossip_leave]
def leaveExport (args : PyValue) : Result PyValue :=
  pyExport leaveOf args

/-- The router after this node publishes a message, and where the message goes.

The arguments come in this order.

- The name of a fork, whose rule gives the ID of the message, whatever the digest of its topic.
- The payload cap, which the ID of the message takes.
- The parameters, the client choices and the standing of some peers.
- The time in milliseconds, the message and the state.

For an unseen message on a topic not joined, with flood publishing off, EthLib uses the fanout.

By EthLib's choice, it keeps the cached peers that still announce the topic.

By the same choice, a fanout without such a peer counts as empty.

Then it selects the first eligible peers of the topic, up to `D`, if there are any.

By EthLib's choice, that selection follows the order of the peers in the state.

An eligible peer is neither explicit nor below the publish threshold.

Client choices outside their bounds are rejected. -/
def publishOf (args : String × UInt64 × GossipsubParameters × ClientChoices ×
    List (PeerId × Standing) × Nat × Message × RouterState) :
    Result (RouterState × RouterOutput) := do
  let (fork, maxPayloadSize, p, c, standings, now, m, s) := args
  let fork ← forkOfName fork.toUTF8
  let c ← checkChoices p c
  let msgId (m : Message) : MessageId := messageId fork maxPayloadSize m.topic.toUTF8 m.data
  return publish p c Select.first (standingOf standings) msgId now m s

/-- The router after this node publishes a message, given a fork name and some standings. -/
@[export eth_gossip_publish]
def publishExport (args : PyValue) : Result PyValue :=
  pyExport publishOf args

/-- The data and metadata that a peer gets of a group, from a table. -/
def partsOf (parts : List (PeerId × Option ByteArray × Option ByteArray)) (peer : PeerId) :
    Option ByteArray × Option ByteArray :=
  -- The first entry for a peer counts, and a peer missing from the table gets neither.
  match parts.lookup peer with
  | some x => x
  | none => (none, none)

/-- The router after the application publishes a partial message of a group, and where it goes. -/
def publishPartialOf (args : GossipsubParameters × ClientChoices × List (PeerId × Standing) ×
    Nat × String × ByteArray × List (PeerId × Option ByteArray × Option ByteArray) ×
    RouterState) :
    Result (RouterState × RouterOutput) := do
  -- The parameters, client choices, standings, time, topic, group, parts and state.
  --
  -- The time is in milliseconds, and the parts of each peer come as a table.
  let (p, c, standings, now, topic, group, parts, s) := args
  -- Client choices outside their bounds are rejected.
  let c ← checkChoices p c
  -- The peers are chosen as the publish export chooses them.
  --
  -- Each entry gives the data and the metadata of its peer, and the router adds topic and group.
  return publishPartial p c Select.first (standingOf standings) now topic group (partsOf parts) s

/-- The router after the application publishes a partial message, given its parameters and parts. -/
@[export eth_gossip_publish_partial]
def publishPartialExport (args : PyValue) : Result PyValue :=
  pyExport publishPartialOf args

/-- What the router sends of the partial messages of the application, each to its peer. -/
def sendPartialsOf (args : GossipsubParameters × ClientChoices ×
    List (PeerId × PartialMessagesExtension) × RouterState) : Result RouterOutput := do
  -- The parameters, the client choices, the messages and the state.
  let (p, c, msgs, s) := args
  -- The parameters serve only to check the client choices.
  let c ← checkChoices p c
  return sendPartials c s msgs

/-- What the router sends of the partial messages of the application, given the choices. -/
@[export eth_gossip_send_partials]
def sendPartialsExport (args : PyValue) : Result PyValue :=
  pyExport sendPartialsOf args

/-- The score events of the parts that the application validated, given the reports and state. -/
def reportPartialOf (args : List (PeerId × String × ValidationResult) × RouterState) :
    Result RouterOutput := do
  -- Each report gives a peer, the topic of its part and the result of its validation.
  let (reports, s) := args
  return reportPartial s reports

/-- The score events of the parts that the application validated, as Python values. -/
@[export eth_gossip_report_partial]
def reportPartialExport (args : PyValue) : Result PyValue :=
  pyExport reportPartialOf args

/-- The router after one heartbeat, and the control messages it sends.

The arguments come in this order.

- The parameters and the client choices.
- The peers in the order of their score, the best first; the others come after them.
- The standing of some peers, the time in milliseconds and the state.

Every choice among candidate peers takes the first ones, in the order of the candidates.

Client choices outside their bounds are rejected. -/
def heartbeatOf (args : GossipsubParameters × ClientChoices × List PeerId ×
    List (PeerId × Standing) × Nat × RouterState) : Result (RouterState × RouterOutput) := do
  let (p, c, ranking, standings, now, s) := args
  let c ← checkChoices p c
  return heartbeat p c Select.first (rankOf ranking) (standingOf standings) now s

/-- The router after one heartbeat, given the parameters, the choices, a ranking and standings.
-/
@[export eth_gossip_heartbeat]
def heartbeatExport (args : PyValue) : Result PyValue :=
  pyExport heartbeatOf args

/-- The router after a peer disconnects, and the events of the score that it names.

The arguments are the peer and the state. -/
def disconnectOf (args : PeerId × RouterState) : Result (RouterState × RouterOutput) := do
  let (q, s) := args
  return disconnect q s

/-- The router after a peer disconnects, given the peer and the state. -/
@[export eth_gossip_disconnect]
def disconnectExport (args : PyValue) : Result PyValue :=
  pyExport disconnectOf args

end EthLib.Networking.Gossip.Exports
