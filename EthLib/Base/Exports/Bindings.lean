module

/-!
# `EthLib.Base.Exports.Bindings`

The contract of each method of the Python extension, read by the binding generator.

Each entry names the specification operation whose docstring the method carries.

It names the export instead when the export reshapes the result, so the docstring stays true.
-/

public section

namespace EthLib.Exports

/-- One method of the Python extension. -/
structure Binding where
  /-- The name of the method in the method table of the extension. -/
  method : String
  /-- The declaration whose docstring the method carries: the operation, or a reshaping export. -/
  operation : Lean.Name
  /-- The Python signature of the method, from its arguments to its result. -/
  signature : String
  /-- The Lean error types whose codes the method can raise. -/
  errors : List Lean.Name
  /-- The class of `ethlib.errors` that the method raises, if it can fail. -/
  errorClass : Option String

/-- A Python type alias, which the generator writes into a module of the package.

The stub of the extension imports it, so a signature can name it. -/
structure PythonAlias where
  /-- The dotted name of the module that defines the alias. -/
  pyModule : String
  /-- The name of the alias, unique among all aliases. -/
  name : String
  /-- What a value of the type holds, written as the comment above the alias. -/
  doc : String
  /-- The Python type: it may name the earlier types of its module, and itself in quotes. -/
  type : String

/-- A Python `TypedDict`, which the generator writes into a module of the package.

It states the keys of a `dict` that the extension returns, and the type of each value. -/
structure PythonRecord where
  /-- The dotted name of the module that defines the record. -/
  pyModule : String
  /-- The name of the record, unique among all aliases and records. -/
  name : String
  /-- What a value of the record holds, in one line: its docstring. -/
  doc : String
  /-- Each key and the Python type of its value, which may name earlier types of its module. -/
  fields : List (String × String)
  /-- The structure whose `derive_py` dict the export writes, if any: its fields are the keys. -/
  source : Option Lean.Name := none

/-- A Python type that the generator writes: an alias, or a record. -/
inductive PythonType where
  /-- A type alias. -/
  | alias (a : PythonAlias)
  /-- A `TypedDict`. -/
  | record (r : PythonRecord)

/-- The module of the Noise state aliases. -/
def noiseTypesModule : String := "ethlib.networking.noise._types"

/-- The Python type of a Noise cipher state. -/
def noiseCipherAlias : PythonAlias := ⟨noiseTypesModule, "CipherState",
  "A Noise cipher state: its key, if set, and its next nonce.",
  "tuple[bytes | None, int]"⟩

/-- The Python type of a Noise XX handshake state, in the field order of its export. -/
def noiseStateAlias : PythonAlias := ⟨noiseTypesModule, "HandshakeState",
  "A Noise XX state: role, keys, remote keys, message index, chaining key, hash, cipher key, " ++
    "nonce.",
  "tuple[bool, bytes, bytes, bytes | None, bytes | None, int, bytes, bytes, bytes | None, int]"⟩

/-- The Python type of the authenticated remote that a libp2p Noise state stores. -/
def noiseRemoteAlias : PythonAlias := ⟨noiseTypesModule, "Remote",
  "An authenticated remote: static key, identity key protobuf, signature and extensions.\n" ++
    "An Identity has the same shape in another order.",
  "tuple[bytes, bytes, bytes, bytes | None]"⟩

/-- The Python type of a libp2p Noise state. -/
def noiseLibp2pAlias : PythonAlias := ⟨noiseTypesModule, "Libp2pState",
  "A libp2p Noise state: the XX state, and its authenticated remote once read.",
  "tuple[" ++ noiseStateAlias.name ++ ", " ++ noiseRemoteAlias.name ++ " | None]"⟩

/-- The Python type of the remote identity that completion reports. -/
def noiseIdentityAlias : PythonAlias := ⟨noiseTypesModule, "Identity",
  "A remote identity: key protobuf, peer ID, signature and extensions.\n" ++
    "A Remote has the same shape in another order.",
  "tuple[bytes, bytes, bytes, bytes | None]"⟩

/-- The Python type of the result of libp2p completion. -/
def noiseCompletionAlias : PythonAlias := ⟨noiseTypesModule, "Completion",
  "A completed libp2p handshake: remote static key, identity, send and receive ciphers.\n" ++
    "Last comes the handshake hash.",
  "tuple[bytes, " ++ noiseIdentityAlias.name ++ ", " ++ noiseCipherAlias.name ++ ", " ++
    noiseCipherAlias.name ++ ", bytes]"⟩

/-- The module of the consensus aliases. -/
def consensusTypesModule : String := "ethlib.consensus._types"

/-- The Python type of a step of a fork choice case. -/
def forkChoiceStepAlias : PythonAlias := ⟨consensusTypesModule, "ForkChoiceStep",
  "A step of a fork choice case: its kind, then its data.\n" ++
    "A block may come alone, or with the blobs and proofs that the node holds.\n" ++
    "It may also come with the columns that the node holds.\n" ++
    "A standalone_attester_slashing step skips the handler in the EIP-8560 pause, from Fulu.\n" ++
    "An attester_slashing step calls the handler directly.\n" ++
    "A Gloas envelope may come alone or with the columns that the node holds.\n" ++
    "A read is one bool, or the three parts that it asks for.\n" ++
    "A payload verdict is the Engine API status and the latest valid hash, or None.",
  "tuple[Literal['tick'], int] | tuple[Literal['block'], bytes | " ++
    "tuple[bytes, list[bytes], list[bytes]] | tuple[bytes, list[bytes]]] | " ++
    "tuple[Literal['attestation', 'attester_slashing', 'standalone_attester_slashing', " ++
    "'pow_block', 'execution_payload', 'payload_attestation_message'], bytes] | " ++
    "tuple[Literal['execution_payload_with_columns'], bytes, list[bytes]] | " ++
    "tuple[Literal['checks'], bool | tuple[bool, bool, bytes | None]] | " ++
    "tuple[Literal['payload'], tuple[str, bytes | None]] | " ++
    "tuple[Literal['fast_confirmation'], None]"⟩

/-- The Python type of a Beacon API query. -/
def apiQueryAlias : PythonAlias := ⟨consensusTypesModule, "ApiQuery",
  "A query of the Beacon API: a state identifier or a block identifier.\n" ++
    "Or a state identifier and a validator identifier.\n" ++
    "It is a tagged tuple, with the tag first.",
  "tuple[Literal['state', 'block'], str] | tuple[Literal['validator'], str, str]"⟩

/-- The Python type of what a Beacon API identifier names in the store. -/
def apiReadRecord : PythonRecord := ⟨consensusTypesModule, "ApiRead",
  "What an identifier names: a block, or a state and its root, and a validator index.",
  [("root", "bytes"), ("slot", "int"), ("finalized", "bool"), ("index", "int | None"),
    ("state_root", "bytes | None")],
  some `EthLib.Consensus.Exports.ApiRead⟩

/-- The Python type of the answer to a Beacon API query. -/
def apiAnswerAlias : PythonAlias := ⟨consensusTypesModule, "ApiAnswer",
  "The answer to a query: what it names, or None, or the code and message of its refusal.",
  "tuple[Literal['found'], ApiRead | None] | tuple[Literal['refused'], int, str]"⟩

/-- The Python type of the head of a fork choice store. -/
def headReadRecord : PythonRecord := ⟨consensusTypesModule, "HeadRead",
  "The head of a store: its slot, its root and the status of its payload.",
  [("slot", "int"), ("root", "bytes"), ("payload_status", "int")],
  some `EthLib.Consensus.Exports.HeadRead⟩

/-- The Python type of a checkpoint that a fork choice read gives. -/
def checkpointReadRecord : PythonRecord := ⟨consensusTypesModule, "CheckpointRead",
  "A checkpoint: an epoch and a root.",
  [("epoch", "int"), ("root", "bytes")],
  some `EthLib.Consensus.Exports.CheckpointRead⟩

/-- The Python type of a viable leaf of the filtered tree of a store. -/
def leafReadRecord : PythonRecord := ⟨consensusTypesModule, "LeafRead",
  "A viable leaf of the filtered tree: its root, its weight and the status of its payload.",
  [("root", "bytes"), ("weight", "int"), ("payload_status", "int")],
  some `EthLib.Consensus.Exports.LeafRead⟩

/-- The Python type of a read of a fork choice store. -/
def storeReadRecord : PythonRecord := ⟨consensusTypesModule, "StoreRead",
  "What a read of a store gives; a part that the read does not ask for is None.",
  [("head", "HeadRead"), ("time_ms", "int"), ("genesis_time_ms", "int"),
    ("justified_checkpoint", "CheckpointRead"), ("finalized_checkpoint", "CheckpointRead"),
    ("proposer_boost_root", "bytes"), ("proposer_head", "bytes | None"),
    ("viable_for_head_roots_and_weights", "list[LeafRead] | None"),
    ("payload_timeliness_vote", "list[bool | None] | None"),
    ("payload_data_availability_vote", "list[bool | None] | None")],
  some `EthLib.Consensus.Exports.StoreRead⟩

/-- The Python type of what the fast confirmation of a slot gives. -/
def fastConfirmationReadRecord : PythonRecord := ⟨consensusTypesModule, "FastConfirmationRead",
  "What a fast confirmation gives; the safe execution block hash is None before Bellatrix.",
  [("previous_epoch_observed_justified_checkpoint", "CheckpointRead"),
    ("current_epoch_observed_justified_checkpoint", "CheckpointRead"),
    ("previous_epoch_greatest_unrealized_checkpoint", "CheckpointRead"),
    ("previous_slot_head", "bytes"), ("current_slot_head", "bytes"), ("confirmed_root", "bytes"),
    ("safe_execution_block_hash", "bytes | None")],
  some `EthLib.Consensus.Exports.FastConfirmationRead⟩

/-- The Python type of what a step of a fork choice case reads. -/
def stepReadAlias : PythonAlias := ⟨consensusTypesModule, "StepRead",
  "What a step reads: a read of the store, which has a head, or a fast confirmation.",
  "StoreRead | FastConfirmationRead"⟩

/-- The Python type of a header after a step of a light client sync. -/
def syncHeaderAlias : PythonAlias := ⟨consensusTypesModule, "SyncHeader",
  "A header after a step of a sync: its slot, its beacon root and its execution root.",
  "tuple[int, bytes, bytes]"⟩

/-- The Python type of the name of a light client update container. -/
def updateTypeAlias : PythonAlias := ⟨consensusTypesModule, "UpdateType",
  "The light client containers that a light client update gives.",
  "Literal['LightClientUpdate', 'LightClientFinalityUpdate', 'LightClientOptimisticUpdate']"⟩

/-- The Python type of the outcome of a gossip message. -/
def gossipOutcomeAlias : PythonAlias := ⟨consensusTypesModule, "GossipOutcome",
  "The outcome of a gossip message: valid with no reason, or ignore or reject with its reason.",
  "tuple[Literal['valid'], None] | tuple[Literal['ignore', 'reject'], str]"⟩

/-- The Python type of a light client update that a node knows. -/
def knownUpdateAlias : PythonAlias := ⟨consensusTypesModule, "KnownUpdate",
  "A light client update that a node knows: its period, the name of its fork and its SSZ bytes.",
  "tuple[int, str, bytes]"⟩

/-- The Python type of an item of a deposit tree in preorder. -/
def depositSubtreeAlias : PythonAlias := ⟨consensusTypesModule, "DepositSubtree",
  "An item of a deposit tree in preorder: \"node\", which its two subtrees follow.\n" ++
    "Or a subtree: (\"zero\", height), (\"leaf\", root) or (\"finalized\", count, root).",
  "Literal['node'] | tuple[Literal['zero'], int] | tuple[Literal['leaf'], bytes] | " ++
    "tuple[Literal['finalized'], int, bytes]"⟩

/-- The Python type of a deposit tree. -/
def depositTreeAlias : PythonAlias := ⟨consensusTypesModule, "DepositTree",
  "A deposit tree: its subtrees in preorder, its count of deposits, and its finalized block.\n" ++
    "Every function that reads a tree raises DepositTreeError when it has not that shape.",
  "tuple[list[DepositSubtree], int, tuple[bytes, int] | None]"⟩

/-- The Python type of a deposit tree snapshot. -/
def depositTreeSnapshotAlias : PythonAlias := ⟨consensusTypesModule, "DepositTreeSnapshot",
  "A deposit tree snapshot: the finalized roots, the deposit root and the count.\n" ++
    "Then the hash and the height of the block.",
  "tuple[list[bytes], bytes, int, bytes, int]"⟩

/-- The Python type of the deposit data of the chain. -/
def eth1DataAlias : PythonAlias := ⟨consensusTypesModule, "Eth1Data",
  "Deposit data of the chain: the deposit root, the deposit count and the block hash.",
  "tuple[bytes, int, bytes]"⟩

/-- The module of the discv5 aliases. -/
def discv5TypesModule : String := "ethlib.networking.discv5._types"

/-- The Python type of what a discv5 node knows. -/
def discv5LocalNodeAlias : PythonAlias := ⟨discv5TypesModule, "LocalNode",
  "What a node knows: its private key, node ID, record and record sequence number.\n" ++
    "Then its peers, each a node ID, a public key and a sequence number.\n" ++
    "Last, its answer to any message, if it answers.",
  "tuple[bytes, bytes, bytes, int, list[tuple[bytes, bytes, int]], bytes | None]"⟩

/-- The Python type of the random values of a discv5 step. -/
def discv5RandomsAlias : PythonAlias := ⟨discv5TypesModule, "Randoms",
  "The random values of a step: masking IV, nonce tail, ID nonce and ephemeral private key.",
  "tuple[bytes, bytes, bytes, bytes]"⟩

/-- The Python type of a discv5 session. -/
def discv5SessionAlias : PythonAlias := ⟨discv5TypesModule, "Session",
  "A session: the peer, its IP and port, the two keys and whether this node initiated it.\n" ++
    "Then its message counter and its last use in milliseconds.",
  "tuple[bytes, bytes, int, bytes, bytes, bool, int, int]"⟩

/-- The Python type of a challenge that a discv5 node sent. -/
def discv5SentChallengeAlias : PythonAlias := ⟨discv5TypesModule, "SentChallenge",
  "A sent challenge: the peer, its IP and port, the packet and the challenge data.\n" ++
    "Last comes the time of sending, in milliseconds.",
  "tuple[bytes, bytes, int, bytes, bytes, int]"⟩

/-- The Python type of a request that a discv5 node awaits an answer to. -/
def discv5PendingRequestAlias : PythonAlias := ⟨discv5TypesModule, "PendingRequest",
  "A pending request: the IP and port of the peer, its node ID, the nonce and the plaintext.",
  "tuple[bytes, int, bytes, bytes, bytes]"⟩

/-- The Python type of the state of a discv5 node. -/
def discv5StateAlias : PythonAlias := ⟨discv5TypesModule, "NodeState",
  "The state of a node: its sessions, its sent challenges and its pending requests.",
  "tuple[list[Session], list[SentChallenge], list[PendingRequest]]"⟩

/-- The Python type of a discv5 packet with flag 0, as a destination node reads it. -/
def discv5MessagePacketRecord : PythonRecord := ⟨discv5TypesModule, "MessagePacket",
  "An ordinary message packet, with the additional data of its message.",
  [("flag", "Literal[0]"), ("masking_iv", "bytes"), ("nonce", "bytes"),
    ("message", "bytes"), ("message_ad", "bytes"),
    ("src_id", "bytes")], none⟩

/-- The Python type of a discv5 packet with flag 1, as a destination node reads it. -/
def discv5WhoareyouPacketRecord : PythonRecord := ⟨discv5TypesModule, "WhoareyouPacket",
  "A WHOAREYOU packet, with the additional data of its empty message.",
  [("flag", "Literal[1]"), ("masking_iv", "bytes"), ("nonce", "bytes"),
    ("message", "bytes"), ("message_ad", "bytes"),
    ("id_nonce", "bytes"), ("enr_seq", "int")], none⟩

/-- The Python type of a discv5 packet with flag 2, as a destination node reads it. -/
def discv5HandshakePacketRecord : PythonRecord := ⟨discv5TypesModule, "HandshakePacket",
  "A handshake message packet, with the additional data of its message.",
  [("flag", "Literal[2]"), ("masking_iv", "bytes"), ("nonce", "bytes"),
    ("message", "bytes"), ("message_ad", "bytes"),
    ("src_id", "bytes"), ("id_signature", "bytes"),
    ("ephemeral_pubkey", "bytes"), ("record", "bytes")], none⟩

/-- The Python type of a discv5 packet, as a destination node reads it. -/
def discv5PacketAlias : PythonAlias := ⟨discv5TypesModule, "Packet",
  "A packet that a destination node reads, which its flag tells apart.",
  "MessagePacket | WhoareyouPacket | HandshakePacket"⟩

/-- The Python type of a discv5 message of type 1. -/
def discv5PingRecord : PythonRecord := ⟨discv5TypesModule, "PingMessage",
  "A PING: whether the recipient is alive, with the record sequence number of the sender.",
  [("type", "Literal[1]"), ("request_id", "bytes"), ("enr_seq", "int")], none⟩

/-- The Python type of a discv5 message of type 2. -/
def discv5PongRecord : PythonRecord := ⟨discv5TypesModule, "PongMessage",
  "A PONG: the reply to PING, with the address and the UDP port of the recipient as seen.",
  [("type", "Literal[2]"), ("request_id", "bytes"), ("enr_seq", "int"), ("recipient_ip", "bytes"),
    ("recipient_port", "int")], none⟩

/-- The Python type of a discv5 message of type 3. -/
def discv5FindnodeRecord : PythonRecord := ⟨discv5TypesModule, "FindnodeMessage",
  "A FINDNODE: the nodes at some logarithmic distances from the recipient.",
  [("type", "Literal[3]"), ("request_id", "bytes"), ("distances", "list[int]")], none⟩

/-- The Python type of a discv5 message of type 4. -/
def discv5NodesRecord : PythonRecord := ⟨discv5TypesModule, "NodesMessage",
  "A NODES: records, each None if it has no encoding, and the total of responses.",
  [("type", "Literal[4]"), ("request_id", "bytes"),
    ("total", "int"), ("records", "list[bytes | None]")], none⟩

/-- The Python type of a discv5 message of type 5. -/
def discv5TalkreqRecord : PythonRecord := ⟨discv5TypesModule, "TalkreqMessage",
  "A TALKREQ: an application request, for the protocol that its name selects.",
  [("type", "Literal[5]"), ("request_id", "bytes"),
    ("protocol", "bytes"), ("request", "bytes")], none⟩

/-- The Python type of a discv5 message of type 6. -/
def discv5TalkrespRecord : PythonRecord := ⟨discv5TypesModule, "TalkrespMessage",
  "A TALKRESP: the reply to TALKREQ.",
  [("type", "Literal[6]"), ("request_id", "bytes"), ("response", "bytes")], none⟩

/-- The Python type of a discv5 message of type 7. -/
def discv5RegtopicRecord : PythonRecord := ⟨discv5TypesModule, "RegtopicMessage",
  "A REGTOPIC: a request to register the sender for a topic, with its record.",
  [("type", "Literal[7]"), ("request_id", "bytes"), ("topic", "bytes"), ("record", "bytes | None"),
    ("ticket", "bytes"), ("distances", "list[int]")], none⟩

/-- The Python type of a discv5 message of type 8. -/
def discv5RegconfirmationRecord : PythonRecord := ⟨discv5TypesModule, "RegconfirmationMessage",
  "A REGCONFIRMATION: the reply to REGTOPIC, with a ticket and a wait in milliseconds.",
  [("type", "Literal[8]"), ("request_id", "bytes"), ("total", "int"), ("ticket", "bytes"),
    ("wait_time", "int")], none⟩

/-- The Python type of a discv5 message of type 9. -/
def discv5TopicqueryRecord : PythonRecord := ⟨discv5TypesModule, "TopicqueryMessage",
  "A TOPICQUERY: a request for the registered advertisers of a topic.",
  [("type", "Literal[9]"), ("request_id", "bytes"),
    ("topic", "bytes"), ("distances", "list[int]")], none⟩

/-- The Python type of a discv5 message of type 10. -/
def discv5TopicnodesRecord : PythonRecord := ⟨discv5TypesModule, "TopicnodesMessage",
  "A TOPICNODES: advertiser records for a topic, and the total of responses.",
  [("type", "Literal[10]"), ("request_id", "bytes"),
    ("total", "int"), ("records", "list[bytes | None]")], none⟩

/-- The Python type of a discv5 message. -/
def discv5MessageAlias : PythonAlias := ⟨discv5TypesModule, "Message",
  "A message, which its type tells apart.",
  "PingMessage | PongMessage | FindnodeMessage | NodesMessage | TalkreqMessage | " ++
    "TalkrespMessage | RegtopicMessage | RegconfirmationMessage | TopicqueryMessage | " ++
    "TopicnodesMessage"⟩

/-- The Python type of node A's reading of a WHOAREYOU packet. -/
def discv5ChallengeRecord : PythonRecord := ⟨discv5TypesModule, "Challenge",
  "A WHOAREYOU challenge: the nonce that caused it, the ID nonce, the seq and its data.",
  [("nonce", "bytes"), ("id_nonce", "bytes"), ("enr_seq", "int"), ("challenge_data", "bytes")],
  none⟩

/-- The Python type of node B's reading of a handshake message packet. -/
def discv5OpenedHandshakeRecord : PythonRecord := ⟨discv5TypesModule, "OpenedHandshake",
  "A handshake that node B reads: node A's ID and record, or b'', the plaintext and two keys.",
  [("src_id", "bytes"), ("record", "bytes"), ("plaintext", "bytes"), ("initiator_key", "bytes"),
    ("recipient_key", "bytes")], none⟩

/-- The module of the DNS discovery entry types. -/
def dnsdiscTypesModule : String := "ethlib.networking.dnsdisc._types"

/-- The Python type of a parsed DNS discovery root. -/
def dnsdiscRootRecord : PythonRecord := ⟨dnsdiscTypesModule, "RootEntry",
  "The signed root of a node list, with the hashes of its two subtrees.",
  [("type", "Literal['root']"), ("enr_root", "bytes"), ("link_root", "bytes"),
    ("seq", "int"), ("signature", "bytes")], none⟩

/-- The Python type of a parsed DNS discovery branch. -/
def dnsdiscBranchRecord : PythonRecord := ⟨dnsdiscTypesModule, "BranchEntry",
  "A branch with the hashes of the entries below it.",
  [("type", "Literal['branch']"), ("hashes", "list[bytes]")], none⟩

/-- The Python type of a parsed DNS discovery link. -/
def dnsdiscLinkRecord : PythonRecord := ⟨dnsdiscTypesModule, "LinkEntry",
  "A link to another node list, with its compressed public key and domain.",
  [("type", "Literal['link']"), ("key", "bytes"), ("domain", "str")], none⟩

/-- The Python type of a parsed DNS discovery node record. -/
def dnsdiscEnrRecord : PythonRecord := ⟨dnsdiscTypesModule, "EnrEntry",
  "A node record in RLP encoding.",
  [("type", "Literal['enr']"), ("record", "bytes")], none⟩

/-- The Python type of a parsed DNS discovery entry. -/
def dnsdiscEntryAlias : PythonAlias := ⟨dnsdiscTypesModule, "Entry",
  "An entry in a DNS node list.", "RootEntry | BranchEntry | LinkEntry | EnrEntry"⟩

/-- The module of the libp2p records. -/
def libp2pTypesModule : String := "ethlib.networking.libp2p._types"

/-- The Python type of an mplex frame. -/
def mplexFrameRecord : PythonRecord := ⟨libp2pTypesModule, "MplexFrameValue",
  "An mplex frame with its stream ID, flag and data.",
  [("stream_id", "int"),
    ("flag", "Literal['new_stream', 'message_receiver', 'message_initiator', 'close_receiver', " ++
      "'close_initiator', 'reset_receiver', 'reset_initiator']"),
    ("data", "bytes")],
  some `EthLib.Networking.Libp2p.Mplex.Frame⟩

/-- The module of the execution JSON-RPC aliases. -/
def rpcTypesModule : String := "ethlib.execution.rpc._types"

/-- The Python type of an error code, which may be negative. -/
def rpcSignedCodeAlias : PythonAlias := ⟨rpcTypesModule, "SignedCode",
  "An error code: whether it is negative, then its absolute value.\n" ++
    "The extension carries only integers that are not negative.\n" ++
    "So a code crosses with its sign.",
  "tuple[bool, int]"⟩

/-- The Python type of a tag that names a block. -/
def rpcBlockTagAlias : PythonAlias := ⟨rpcTypesModule, "BlockTag",
  "A tag that names a block by its role.",
  "Literal['earliest', 'finalized', 'safe', 'latest', 'pending']"⟩

/-- The Python type of a block parameter. -/
def rpcBlockParamAlias : PythonAlias := ⟨rpcTypesModule, "BlockParam",
  "A block parameter: a number, a tag, or a hash with the flag that the block be canonical.",
  "tuple[Literal['number'], int] | tuple[Literal['tag'], BlockTag] | " ++
    "tuple[Literal['hash'], bytes, bool]"⟩

/-- The module of the RLP aliases. -/
def rlpTypesModule : String := "ethlib.serialization.rlp._types"

/-- The Python type of an RLP item. -/
def rlpItemAlias : PythonAlias := ⟨rlpTypesModule, "Item",
  "An RLP item: a byte string, or a list of items.",
  "bytes | list['Item']"⟩

/-- The module of the aliases that the whole package shares. -/
def packageTypesModule : String := "ethlib._types"

/-- The Python type of a JSON value. -/
def jsonValueAlias : PythonAlias := ⟨packageTypesModule, "JsonValue",
  "A JSON value, as `json.loads` gives it.",
  "bool | int | float | str | list['JsonValue'] | dict[str, 'JsonValue'] | None"⟩

/-- The module of the Engine API aliases. -/
def engineTypesModule : String := "ethlib.engine._types"

/-- The Python type of the name of a payload status. -/
def enginePayloadStatusNameAlias : PythonAlias := ⟨engineTypesModule, "PayloadStatusName",
  "The status of a payload, as the Engine API writes it.",
  "Literal['VALID', 'INVALID', 'SYNCING', 'ACCEPTED', 'INVALID_BLOCK_HASH']"⟩

/-- The Python type of the name of a payload status that a forkchoice update answers. -/
def engineForkchoiceStatusNameAlias : PythonAlias := ⟨engineTypesModule, "ForkchoiceStatusName",
  "The status of a payload in the response to a forkchoice update.",
  "Literal['VALID', 'INVALID', 'SYNCING']"⟩

/-- The module of the gossip records. -/
def gossipTypesModule : String := "ethlib.networking.gossip._types"

/-- The Python type of the verdict of the application on a message. -/
def gossipValidationAlias : PythonAlias := ⟨gossipTypesModule, "ValidationResult",
  "A validation result: accepted, or ignored or rejected with a reason.",
  "Literal['accept'] | tuple[Literal['ignore', 'reject'], str]"⟩

/-- The Python type of the gossipsub parameters at the gossip exports. -/
def gossipParametersRecord : PythonRecord := ⟨gossipTypesModule, "GossipsubParametersValue",
  "The gossipsub parameters, under the snake-case names of their Lean fields.",
  [("_d", "int"), ("_d_low", "int"), ("_d_high", "int"), ("_d_lazy", "int"),
    ("heartbeat_interval_ms", "int"), ("fanout_ttl", "int"), ("mcache_len", "int"),
    ("mcache_gossip", "int"), ("seen_ttl", "int")],
  some `EthLib.Networking.Gossip.GossipsubParameters⟩

/-- The Python type of the choices of a gossipsub client at the gossip exports. -/
def gossipChoicesRecord : PythonRecord := ⟨gossipTypesModule, "ClientChoicesValue",
  "The values that gossipsub v1.1 and the partial message extension leave to the client.",
  [("d_score", "int"), ("d_out", "int"), ("gossip_factor", "tuple[int, int]"),
    ("gossip_round_up", "bool"), ("flood_publish", "bool"), ("prune_backoff_s", "int"),
    ("unsubscribe_backoff_s", "int"), ("max_i_have_messages", "int"), ("max_i_have_length", "int"),
    ("gossip_retransmission", "int"), ("max_i_dont_want_messages", "int"),
    ("partial_requests", "list[str]"), ("partial_supports", "list[str]"),
    ("partial_grace", "list[str]")],
  some `EthLib.Networking.Gossip.ClientChoices⟩

/-- The Python type of the standing of a peer at the gossip exports. -/
def gossipStandingRecord : PythonRecord := ⟨gossipTypesModule, "StandingValue",
  "What the router reads of the score of a peer.",
  [("negative", "bool"), ("below_gossip", "bool"), ("below_publish", "bool"),
    ("below_graylist", "bool")],
  some `EthLib.Networking.Gossip.Standing⟩

/-- The Python type of a subscription change at the gossip exports. -/
def gossipSubOptsRecord : PythonRecord := ⟨gossipTypesModule, "SubOptsValue",
  "A subscription change of an RPC.",
  [("subscribe", "bool"), ("topic_id", "str"), ("requests_partial", "bool"),
    ("supports_sending_partial", "bool")],
  some `EthLib.Networking.Gossip.SubOpts⟩

/-- The Python type of a published message at the gossip exports. -/
def gossipMessageRecord : PythonRecord := ⟨gossipTypesModule, "MessageValue",
  "A published message: its data and its topic.",
  [("data", "bytes"), ("topic", "str")],
  some `EthLib.Networking.Gossip.Message⟩

/-- The Python type of an IHAVE message at the gossip exports. -/
def gossipIHaveRecord : PythonRecord := ⟨gossipTypesModule, "IHaveValue",
  "IHAVE: the IDs of messages that the sender has seen on a topic.",
  [("topic_id", "str"), ("message_ids", "list[bytes]")],
  some `EthLib.Networking.Gossip.IHave⟩

/-- The Python type of an IWANT message at the gossip exports. -/
def gossipIWantRecord : PythonRecord := ⟨gossipTypesModule, "IWantValue",
  "IWANT: the IDs of messages that the sender asks for.",
  [("message_ids", "list[bytes]")],
  some `EthLib.Networking.Gossip.IWant⟩

/-- The Python type of a GRAFT message at the gossip exports. -/
def gossipGraftRecord : PythonRecord := ⟨gossipTypesModule, "GraftValue",
  "GRAFT: the sender added the receiver to its mesh of a topic.",
  [("topic_id", "str")],
  some `EthLib.Networking.Gossip.Graft⟩

/-- The Python type of a peer that a PRUNE offers at the gossip exports. -/
def gossipPeerInfoRecord : PythonRecord := ⟨gossipTypesModule, "PeerInfoValue",
  "A peer that a PRUNE offers, with its signed peer record or empty bytes.",
  [("peer_id", "bytes"), ("signed_peer_record", "bytes")],
  some `EthLib.Networking.Gossip.PeerInfo⟩

/-- The Python type of a PRUNE message at the gossip exports. -/
def gossipPruneRecord : PythonRecord := ⟨gossipTypesModule, "PruneValue",
  "PRUNE: the sender removed the receiver from its mesh of a topic, with peers and a backoff.",
  [("topic_id", "str"), ("peers", "list[PeerInfoValue]"), ("backoff", "int")],
  some `EthLib.Networking.Gossip.Prune⟩

/-- The Python type of an IDONTWANT message at the gossip exports. -/
def gossipIDontWantRecord : PythonRecord := ⟨gossipTypesModule, "IDontWantValue",
  "IDONTWANT: the IDs of messages that the sender does not want.",
  [("message_ids", "list[bytes]")],
  some `EthLib.Networking.Gossip.IDontWant⟩

/-- The Python type of the extensions of a control message at the gossip exports. -/
def gossipControlExtensionsRecord : PythonRecord := ⟨gossipTypesModule, "ControlExtensionsValue",
  "The extensions that the sender supports, from gossipsub v1.3.",
  [("partial_messages", "bool")],
  some `EthLib.Networking.Gossip.ControlExtensions⟩

/-- The Python type of the control messages of an RPC at the gossip exports. -/
def gossipControlRecord : PythonRecord := ⟨gossipTypesModule, "ControlValue",
  "The control messages of one RPC.",
  [("ihave", "list[IHaveValue]"), ("iwant", "list[IWantValue]"), ("graft", "list[GraftValue]"),
    ("prune", "list[PruneValue]"), ("idontwant", "list[IDontWantValue]"),
    ("extensions", "ControlExtensionsValue | None")],
  some `EthLib.Networking.Gossip.Control⟩

/-- The Python type of a partial message at the gossip exports. -/
def gossipPartialRecord : PythonRecord := ⟨gossipTypesModule, "PartialMessagesExtensionValue",
  "A partial message: a part of a full message, or the parts the sender has and wants.",
  [("topic_id", "bytes"), ("group_id", "bytes"), ("partial_message", "bytes | None"),
    ("parts_metadata", "bytes | None")],
  some `EthLib.Networking.Gossip.PartialMessagesExtension⟩

/-- The Python type of a gossipsub RPC at the gossip exports. -/
def gossipRpcRecord : PythonRecord := ⟨gossipTypesModule, "RpcValue",
  "One RPC: subscription changes, published, control and partial messages.",
  [("subscriptions", "list[SubOptsValue]"), ("publish", "list[MessageValue]"),
    ("control", "ControlValue"), ("partial_message", "PartialMessagesExtensionValue | None")],
  some `EthLib.Networking.Gossip.Rpc⟩

/-- The Python type of the message cache of a router at the gossip exports. -/
def gossipMessageCacheRecord : PythonRecord := ⟨gossipTypesModule, "MessageCacheValue",
  "The message cache: the windows of IDs and topics, the shifts, and each message by ID.",
  [("windows", "list[list[tuple[bytes, str]]]"), ("shifts", "int"),
    ("messages", "list[tuple[bytes, MessageValue, int]]")],
  some `EthLib.Networking.Gossip.MessageCache⟩

/-- The Python type of the seen cache of a router at the gossip exports. -/
def gossipSeenCacheRecord : PythonRecord := ⟨gossipTypesModule, "SeenCacheValue",
  "The seen cache: the latest time of each message ID, in the order of the IDs.",
  [("times", "list[tuple[bytes, int]]")],
  some `EthLib.Networking.Gossip.SeenCache⟩

/-- The Python type of the counts of a router since its heartbeat at the gossip exports. -/
def gossipCountsRecord : PythonRecord := ⟨gossipTypesModule, "GossipCountsValue",
  "Per peer, the IHAVEs, asked IDs and IDONTWANTs since the heartbeat, and answers per ID.",
  [("ihaves", "list[tuple[bytes, int]]"), ("requested", "list[tuple[bytes, int]]"),
    ("answered", "list[tuple[tuple[bytes, bytes], int]]"),
    ("idontwants", "list[tuple[bytes, int]]")],
  some `EthLib.Networking.Gossip.GossipCounts⟩

/-- The Python type of what a peer said of partial messages on a topic. -/
def gossipPartialModeAlias : PythonAlias := ⟨gossipTypesModule, "PartialMode",
  "What a peer said of partial messages on a topic: neither, can send them, or asked for them.",
  "Literal['neither', 'sends', 'requests']"⟩

/-- The Python type of the state of a gossipsub router at the gossip exports. -/
def gossipRouterStateRecord : PythonRecord := ⟨gossipTypesModule, "RouterStateValue",
  "The state of a router, with message IDs of 20 bytes and times in milliseconds.",
  [("topics", "list[str]"), ("peer_topics", "list[tuple[bytes, list[str]]]"),
    ("mesh", "list[tuple[str, list[bytes]]]"), ("fanout", "list[tuple[str, list[bytes]]]"),
    ("last_publish", "list[tuple[str, int]]"), ("backoff", "list[tuple[tuple[str, bytes], int]]"),
    ("outbound", "list[bytes]"), ("explicit", "list[bytes]"), ("mcache", "MessageCacheValue"),
    ("seen", "SeenCacheValue"), ("counts", "GossipCountsValue"),
    ("dont_send", "list[tuple[bytes, SeenCacheValue]]"),
    ("peer_extensions", "list[tuple[bytes, ControlExtensionsValue | None]]"),
    ("peer_partial", "list[tuple[tuple[bytes, str], PartialMode]]")],
  some `EthLib.Networking.Gossip.RouterState⟩

/-- The Python type of an event of the peer score that a router step names. -/
def gossipScoreEventAlias : PythonAlias := ⟨gossipTypesModule, "ScoreEvent",
  "A score event: a mesh change, a delivery, an early GRAFT, or a protocol violation.",
  "tuple[Literal['graft', 'prune', 'graft_in_backoff'], str] | " ++
    "tuple[Literal['first_delivery'], str, bytes, ValidationResult] | " ++
    "tuple[Literal['duplicate'], str, bytes] | " ++
    "tuple[Literal['partial_delivery'], str, ValidationResult] | " ++
    "Literal['extensions_after_first', 'unrequested_partial']"⟩

/-- The Python type of what a router step sends and delivers at the gossip exports. -/
def gossipOutRecord : PythonRecord := ⟨gossipTypesModule, "OutValue",
  "What the router sends and delivers on one step, in the order it was produced.",
  [("forward", "list[tuple[bytes, MessageValue]]"), ("answers", "list[tuple[bytes, MessageValue]]"),
    ("control", "list[tuple[bytes, ControlValue]]"), ("delivered", "list[MessageValue]"),
    ("events", "list[tuple[bytes, ScoreEvent]]"),
    ("partials", "list[tuple[bytes, PartialMessagesExtensionValue]]"),
    ("delivered_partials", "list[tuple[bytes, PartialMessagesExtensionValue]]"),
    ("partial_gossip", "list[tuple[bytes, str]]"), ("partial_forward", "list[tuple[bytes, str]]")],
  some `EthLib.Networking.Gossip.RouterOutput⟩

/-- Every Python type that the generator writes, in the order of definition.

The list is EthLib's choice: no specification defines a Python interface. -/
def pythonTypes : List PythonType := [.alias noiseCipherAlias, .alias noiseStateAlias,
  .alias noiseRemoteAlias, .alias noiseLibp2pAlias, .alias noiseIdentityAlias,
  .alias noiseCompletionAlias, .alias forkChoiceStepAlias, .alias apiQueryAlias,
  .record apiReadRecord, .alias apiAnswerAlias, .record headReadRecord,
  .record checkpointReadRecord, .record leafReadRecord, .record storeReadRecord,
  .record fastConfirmationReadRecord, .alias stepReadAlias, .alias syncHeaderAlias,
  .alias updateTypeAlias, .alias gossipOutcomeAlias, .alias knownUpdateAlias,
  .alias depositSubtreeAlias, .alias depositTreeAlias, .alias depositTreeSnapshotAlias,
  .alias eth1DataAlias, .alias discv5LocalNodeAlias, .alias discv5RandomsAlias,
  .alias discv5SessionAlias, .alias discv5SentChallengeAlias, .alias discv5PendingRequestAlias,
  .alias discv5StateAlias, .record discv5MessagePacketRecord, .record discv5WhoareyouPacketRecord,
  .record discv5HandshakePacketRecord, .alias discv5PacketAlias, .record discv5PingRecord,
  .record discv5PongRecord, .record discv5FindnodeRecord, .record discv5NodesRecord,
  .record discv5TalkreqRecord, .record discv5TalkrespRecord, .record discv5RegtopicRecord,
  .record discv5RegconfirmationRecord, .record discv5TopicqueryRecord,
  .record discv5TopicnodesRecord, .alias discv5MessageAlias, .record discv5ChallengeRecord,
  .record discv5OpenedHandshakeRecord, .record dnsdiscRootRecord, .record dnsdiscBranchRecord,
  .record dnsdiscLinkRecord, .record dnsdiscEnrRecord, .alias dnsdiscEntryAlias,
  .record mplexFrameRecord, .alias rpcSignedCodeAlias, .alias rpcBlockTagAlias,
  .alias rpcBlockParamAlias, .alias rlpItemAlias, .alias jsonValueAlias,
  .alias enginePayloadStatusNameAlias, .alias engineForkchoiceStatusNameAlias,
  .alias gossipValidationAlias, .record gossipParametersRecord, .record gossipChoicesRecord,
  .record gossipStandingRecord, .record gossipSubOptsRecord, .record gossipMessageRecord,
  .record gossipIHaveRecord, .record gossipIWantRecord, .record gossipGraftRecord,
  .record gossipPeerInfoRecord, .record gossipPruneRecord, .record gossipIDontWantRecord,
  .record gossipControlExtensionsRecord, .record gossipControlRecord, .record gossipPartialRecord,
  .record gossipRpcRecord, .record gossipMessageCacheRecord, .record gossipSeenCacheRecord,
  .record gossipCountsRecord, .alias gossipPartialModeAlias, .record gossipRouterStateRecord,
  .alias gossipScoreEventAlias, .record gossipOutRecord]

/-- The types as plain data: module, name, comment, then the alias type or the record. -/
def pythonTypesData :
    List (String × String × String × (String ⊕ (List (String × String) × Option Lean.Name))) :=
  pythonTypes.map fun
    | .alias a => (a.pyModule, a.name, a.doc, .inl a.type)
    | .record r => (r.pyModule, r.name, r.doc, .inr (r.fields, r.source))

/-- A shared Python type imported by the native stub instead of generated as an alias. -/
structure PythonTypeImport where
  pyModule : String
  name : String
  stubName : String

/-- Shared types written by hand, under distinct names in the native stub.

The names are EthLib's choice: no specification defines a Python interface. -/
def pythonTypeImports : List PythonTypeImport := [
  ⟨"ethlib.networking.quic._codec_types", "Header", "QuicHeader"⟩,
  ⟨"ethlib.networking.quic._codec_types", "Frame", "QuicFrame"⟩,
  ⟨"ethlib.networking.quic._codec_types", "PacketType", "QuicPacketType"⟩,
  ⟨"ethlib.networking.quic._tls_types", "Message", "TlsMessage"⟩,
  ⟨"ethlib.networking.quic._tls_types", "Extension", "TlsExtension"⟩,
  ⟨"ethlib.networking.quic._tls_types", "Payload", "TlsPayload"⟩,
  ⟨"ethlib.networking.quic._tls_types", "PayloadForm", "TlsPayloadForm"⟩,
  ⟨"ethlib.networking.quic._tls_types", "Config", "TlsConfig"⟩,
  ⟨"ethlib.networking.quic._tls_types", "State", "TlsState"⟩,
  ⟨"ethlib.networking.quic._tls_types", "Step", "TlsStep"⟩,
  ⟨"ethlib.networking.quic._tls_types", "FlightMessage", "TlsFlightMessage"⟩,
  ⟨"ethlib.errors", "ForkChoiceError", "ForkChoiceError"⟩,
  ⟨"ethlib.errors", "ReqRespError", "ReqRespError"⟩,
  ⟨"ethlib.errors", "ConsensusError", "ConsensusError"⟩]

/-- The shared imports as plain data: module, original name and native-stub name. -/
def pythonTypeImportsData : List (String × String × String) :=
  pythonTypeImports.map fun value => (value.pyModule, value.name, value.stubName)

/-- The methods whose C wrappers read a list argument only as a Python `list`.

A `Sequence` argument of a signature is one that its C wrapper copies with `sequence_snapshot`.

Every other list argument goes through the generic converter, which also reads a tuple.

The list describes EthLib's C wrappers, not a specification. -/
def listOnlyMethods : List String := ["rlp_encode"]

/-- The integer constants of the extension module, in the order that it adds them.

The list is EthLib's choice; the module that defines each value cites its source. -/
def pythonConstants : List String := [
  "BYTES_PER_PUBKEY", "BYTES_PER_SIGNATURE", "BYTES_PER_BLOB", "BYTES_PER_FIELD_ELEMENT",
  "BYTES_PER_COMMITMENT", "BYTES_PER_PROOF", "FIELD_ELEMENTS_PER_BLOB", "FIELD_ELEMENTS_PER_CELL",
  "BYTES_PER_CELL", "CELLS_PER_EXT_BLOB", "SECP256K1_HASH_LEN", "SECP256K1_SIGNATURE_LEN",
  "SECP256R1_PUBLIC_KEY_LEN", "SECP256R1_HASH_LEN", "SECP256R1_SIGNATURE_LEN",
  "ENR_MAX_RECORD_SIZE", "RLPX_SECRETS_SIZE", "REQRESP_MAX_ERROR_MESSAGE_SIZE", "PBKDF2_HASH_LEN",
  "SALSA_BLOCK_SIZE", "SCRYPT_BLOCK_SIZE", "X25519_KEY_SIZE", "CHACHAPOLY_KEY_SIZE",
  "CHACHAPOLY_NONCE_SIZE", "CHACHAPOLY_TAG_SIZE", "CHACHA20_BLOCK_SIZE", "KECCAK_STATE_SIZE"]

/-- The name of the Python type of a Noise cipher state. -/
def noiseCipherType : String := noiseCipherAlias.name

/-- The name of the Python type of a Noise XX handshake state. -/
def noiseStateType : String := noiseStateAlias.name

/-- The name of the Python type of a libp2p Noise state. -/
def noiseLibp2pType : String := noiseLibp2pAlias.name

/-- Every method of the Python extension, in the order of its method table.

The table is EthLib's choice: no specification defines a Python interface. -/
def bindings : List Binding := [
  ⟨"eth_aggregate_pubkeys", `EthLib.Cryptography.Bls.Signatures.ethAggregatePubkeys,
    "(pubkeys: Sequence[bytes]) -> bytes",
    [`EthLib.Cryptography.Bls.BlsError], some "BlsError"⟩,
  ⟨"eth_fast_aggregate_verify", `EthLib.Cryptography.Bls.Signatures.ethFastAggregateVerify,
    "(pubkeys: Sequence[bytes], message: bytes, signature: bytes) -> bool",
    [`EthLib.Cryptography.Bls.BlsError], some "BlsError"⟩,
  ⟨"bls_key_gen", `EthLib.Cryptography.Bls.Signatures.keyGen,
    "(ikm: bytes, key_info: bytes) -> bytes",
    [`EthLib.Cryptography.Bls.BlsError], some "BlsError"⟩,
  ⟨"bls_derive_master_sk", `EthLib.Cryptography.Bls.Exports.deriveMasterSkExport,
    "(seed: bytes) -> bytes",
    [`EthLib.Cryptography.Bls.BlsError], some "BlsError"⟩,
  ⟨"bls_derive_child_sk", `EthLib.Cryptography.Bls.Exports.deriveChildSkExport,
    "(parent_sk: bytes, index: int) -> bytes",
    [`EthLib.Cryptography.Bls.BlsError], some "BlsError"⟩,
  ⟨"bls_derive_path", `EthLib.Cryptography.Bls.Exports.derivePathExport,
    "(seed: bytes, path: str) -> bytes",
    [`EthLib.Cryptography.Bls.Exports.KeyDerivationError, `EthLib.Cryptography.Bls.BlsError,
      `EthLib.Cryptography.Bls.KeyPath.KeyPathError], some "KeyDerivationError"⟩,
  ⟨"bls_withdrawal_path", `EthLib.Cryptography.Bls.Exports.withdrawalPathExport,
    "(index: int) -> str", [], some "KeyDerivationError"⟩,
  ⟨"bls_signing_path", `EthLib.Cryptography.Bls.Exports.signingPathExport,
    "(index: int) -> str", [], some "KeyDerivationError"⟩,
  ⟨"bls_sign", `EthLib.Cryptography.Bls.Signatures.sign,
    "(secret_key: bytes, message: bytes) -> bytes",
    [`EthLib.Cryptography.Bls.BlsError], some "BlsError"⟩,
  ⟨"bls_verify", `EthLib.Cryptography.Bls.Signatures.verify,
    "(pubkey: bytes, message: bytes, signature: bytes) -> bool",
    [`EthLib.Cryptography.Bls.BlsError], some "BlsError"⟩,
  ⟨"bls_aggregate", `EthLib.Cryptography.Bls.Signatures.aggregate,
    "(signatures: Sequence[bytes]) -> bytes",
    [`EthLib.Cryptography.Bls.BlsError], some "BlsError"⟩,
  ⟨"bls_aggregate_verify", `EthLib.Cryptography.Bls.Signatures.aggregateVerify,
    "(pubkeys: Sequence[bytes], messages: Sequence[bytes], signature: bytes) -> bool",
    [`EthLib.Cryptography.Bls.BlsError], some "BlsError"⟩,
  ⟨"bls_batch_verify", `EthLib.Cryptography.Bls.Signatures.batchVerify,
    "(pubkeys: Sequence[bytes], messages: Sequence[bytes], signatures: Sequence[bytes], " ++
      "scalars: Sequence[bytes]) -> bool",
    [`EthLib.Cryptography.Bls.BlsError], some "BlsError"⟩,
  ⟨"bls_fast_aggregate_verify", `EthLib.Cryptography.Bls.Signatures.fastAggregateVerify,
    "(pubkeys: Sequence[bytes], message: bytes, signature: bytes) -> bool",
    [`EthLib.Cryptography.Bls.BlsError], some "BlsError"⟩,
  ⟨"bls_pop_prove", `EthLib.Cryptography.Bls.Signatures.popProve,
    "(secret_key: bytes) -> bytes",
    [`EthLib.Cryptography.Bls.BlsError], some "BlsError"⟩,
  ⟨"bls_pop_verify", `EthLib.Cryptography.Bls.Signatures.popVerify,
    "(pubkey: bytes, proof: bytes) -> bool",
    [`EthLib.Cryptography.Bls.BlsError], some "BlsError"⟩,
  ⟨"bls_decode_g1", `EthLib.Cryptography.Bls.Exports.decodeG1Export,
    "(point: bytes) -> bytes",
    [`EthLib.Cryptography.Bls.BlsError], some "BlsError"⟩,
  ⟨"bls_decode_g2", `EthLib.Cryptography.Bls.Exports.decodeG2Export,
    "(point: bytes) -> bytes",
    [`EthLib.Cryptography.Bls.BlsError], some "BlsError"⟩,
  ⟨"bls_key_validate", `EthLib.Cryptography.Bls.Exports.keyValidateExport,
    "(pubkey: bytes) -> bool",
    [`EthLib.Cryptography.Bls.BlsError], some "BlsError"⟩,
  ⟨"bls_sk_to_pk", `EthLib.Cryptography.Bls.Exports.skToPkExport,
    "(secret_key: bytes) -> bytes",
    [`EthLib.Cryptography.Bls.BlsError], some "BlsError"⟩,
  ⟨"bls_bytes48_to_g1", `EthLib.Cryptography.Bls.Exports.bytes48ToG1Export,
    "(point: bytes) -> bytes",
    [`EthLib.Cryptography.Bls.BlsError], some "BlsError"⟩,
  ⟨"bls_g1_add", `EthLib.Cryptography.Bls.Exports.g1AddExport,
    "(lhs: bytes, rhs: bytes) -> bytes",
    [`EthLib.Cryptography.Bls.BlsError], some "BlsError"⟩,
  ⟨"bls_g1_neg", `EthLib.Cryptography.Bls.Exports.g1NegExport,
    "(point: bytes) -> bytes",
    [`EthLib.Cryptography.Bls.BlsError], some "BlsError"⟩,
  ⟨"bls_expand_message_xmd", `EthLib.Cryptography.Bls.HashToCurve.expandMessageXmd,
    "(message: bytes, dst: bytes, length: int) -> bytes",
    [`EthLib.Cryptography.Bls.BlsError], some "BlsError"⟩,
  ⟨"bls_hash_to_g2", `EthLib.Cryptography.Bls.HashToCurve.hashToG2,
    "(message: bytes, dst: bytes) -> bytes",
    [`EthLib.Cryptography.Bls.BlsError], some "BlsError"⟩,
  ⟨"bls_pairing", `EthLib.Cryptography.Bls.Exports.pairingExport,
    "(g1_point: bytes, g2_point: bytes) -> bytes",
    [`EthLib.Cryptography.Bls.BlsError], some "BlsError"⟩,
  ⟨"blob_to_kzg_commitment", `EthLib.Cryptography.Kzg.blobToKzgCommitment,
    "(blob: bytes) -> bytes",
    [`EthLib.Cryptography.Kzg.KzgError], some "KzgError"⟩,
  ⟨"compute_challenge", `EthLib.Cryptography.Kzg.computeChallenge,
    "(blob: bytes, commitment: bytes) -> bytes",
    [`EthLib.Cryptography.Kzg.KzgError], some "KzgError"⟩,
  ⟨"compute_kzg_proof", `EthLib.Cryptography.Kzg.computeKzgProof,
    "(blob: bytes, z: bytes) -> tuple[bytes, bytes]",
    [`EthLib.Cryptography.Kzg.KzgError], some "KzgError"⟩,
  ⟨"verify_kzg_proof", `EthLib.Cryptography.Kzg.verifyKzgProof,
    "(commitment: bytes, z: bytes, y: bytes, proof: bytes) -> bool",
    [`EthLib.Cryptography.Kzg.KzgError], some "KzgError"⟩,
  ⟨"compute_blob_kzg_proof", `EthLib.Cryptography.Kzg.computeBlobKzgProof,
    "(blob: bytes, commitment: bytes) -> bytes",
    [`EthLib.Cryptography.Kzg.KzgError], some "KzgError"⟩,
  ⟨"verify_blob_kzg_proof", `EthLib.Cryptography.Kzg.verifyBlobKzgProof,
    "(blob: bytes, commitment: bytes, proof: bytes) -> bool",
    [`EthLib.Cryptography.Kzg.KzgError], some "KzgError"⟩,
  ⟨"verify_blob_kzg_proof_batch", `EthLib.Cryptography.Kzg.verifyBlobKzgProofBatch,
    "(blobs: Sequence[bytes], commitments: Sequence[bytes], proofs: Sequence[bytes]) -> bool",
    [`EthLib.Cryptography.Kzg.KzgError], some "KzgError"⟩,
  ⟨"compute_cells", `EthLib.Cryptography.Kzg.computeCells,
    "(blob: bytes) -> list[bytes]",
    [`EthLib.Cryptography.Kzg.KzgError], some "KzgError"⟩,
  ⟨"compute_cells_and_kzg_proofs", `EthLib.Cryptography.Kzg.computeCellsAndKzgProofs,
    "(blob: bytes) -> tuple[list[bytes], list[bytes]]",
    [`EthLib.Cryptography.Kzg.KzgError], some "KzgError"⟩,
  ⟨"compute_verify_cell_kzg_proof_batch_challenge",
    `EthLib.Cryptography.Kzg.computeVerifyCellKzgProofBatchChallenge,
    "(commitments: Sequence[bytes], commitment_indices: Sequence[int], " ++
      "cell_indices: Sequence[int], cosets_evals: Sequence[Sequence[bytes]], " ++
      "proofs: Sequence[bytes]) -> bytes",
    [`EthLib.Cryptography.Kzg.KzgError], some "KzgError"⟩,
  ⟨"verify_cell_kzg_proof_batch", `EthLib.Cryptography.Kzg.verifyCellKzgProofBatch,
    "(commitments: Sequence[bytes], cell_indices: Sequence[int], cells: Sequence[bytes], " ++
      "proofs: Sequence[bytes]) -> bool",
    [`EthLib.Cryptography.Kzg.KzgError], some "KzgError"⟩,
  ⟨"recover_cells_and_kzg_proofs", `EthLib.Cryptography.Kzg.recoverCellsAndKzgProofs,
    "(cell_indices: Sequence[int], cells: Sequence[bytes]) -> tuple[list[bytes], list[bytes]]",
    [`EthLib.Cryptography.Kzg.KzgError], some "KzgError"⟩,
  ⟨"sha256", `EthLib.Cryptography.Hash.sha256,
    "(data: bytes) -> bytes",
    [], none⟩,
  ⟨"sha512", `EthLib.Cryptography.Hash.Sha512.hash,
    "(data: bytes) -> bytes",
    [], none⟩,
  ⟨"keccak256", `EthLib.Cryptography.Hash.Keccak.keccak256,
    "(data: bytes) -> bytes",
    [], none⟩,
  ⟨"keccak512", `EthLib.Cryptography.Hash.Keccak.keccak512,
    "(data: bytes) -> bytes",
    [], none⟩,
  ⟨"shake256", `EthLib.Cryptography.Hash.Keccak.shake256,
    "(data: bytes, length: int) -> bytes",
    [], none⟩,
  ⟨"ethash_cache_size", `EthLib.Cryptography.Ethash.cacheSize,
    "(block_number: int) -> int",
    [], some "EthashError"⟩,
  ⟨"ethash_dataset_size", `EthLib.Cryptography.Ethash.datasetSize,
    "(block_number: int) -> int",
    [], some "EthashError"⟩,
  ⟨"ethash_seed", `EthLib.Cryptography.Ethash.seed,
    "(block_number: int) -> bytes",
    [], some "EthashError"⟩,
  ⟨"ethash_cache", `EthLib.Cryptography.Ethash.cache,
    "(block_number: int) -> bytes",
    [], some "EthashError"⟩,
  ⟨"ethash_dataset_item", `EthLib.Cryptography.Ethash.datasetItem,
    "(cache: bytes, index: int) -> bytes",
    [], some "EthashError"⟩,
  ⟨"ethash_hashimoto_light", `EthLib.Cryptography.Ethash.Exports.hashimotoLightExport,
    "(dataset_size: int, cache: bytes, header_hash: bytes, nonce: bytes) -> " ++
      "tuple[bytes, bytes]",
    [], some "EthashError"⟩,
  ⟨"keccak_f1600", `EthLib.Cryptography.Hash.Keccak.keccakF,
    "(state: bytes) -> bytes",
    [], some "KeccakError"⟩,
  ⟨"trie_root", `EthLib.Execution.Trie.Exports.rootExport,
    "(secured: int, pairs: bytes) -> bytes",
    [`EthLib.Execution.Trie.TrieError, `EthLib.Execution.Trie.ProofError], some "TrieError"⟩,
  ⟨"trie_verify_proof", `EthLib.Execution.Trie.Exports.verifyProofExport,
    "(root: bytes, secured: int, key: bytes, proof: bytes) -> bytes | None",
    [`EthLib.Execution.Trie.TrieError, `EthLib.Execution.Trie.ProofError], some "TrieError"⟩,
  ⟨"trie_hex_prefix", `EthLib.Execution.Trie.Exports.hexPrefixExport,
    "(nibbles: list[int], is_leaf: bool) -> bytes",
    [], some "TrieError"⟩,
  ⟨"trie_verify_range", `EthLib.Execution.Trie.Exports.verifyRangeOf,
    "(root: bytes, start: bytes, entries: list[tuple[bytes, bytes]], proof: list[bytes]) -> bool",
    [`EthLib.Execution.Trie.RangeError], some "TrieError"⟩,
  ⟨"trie_verify_account_proof", `EthLib.Engine.Exports.verifyAccountProofExport,
    "(root: bytes, answer: dict[str, Any]) -> list[bool] | None",
    [`EthLib.Execution.State.AccountProofError], some "TrieError"⟩,
  ⟨"trie_verify_account_proof_for", `EthLib.Engine.Exports.verifyAccountProofForExport,
    "(root: bytes, address: str, keys: list[str], answer: dict[str, Any]) -> list[bool] | None",
    [`EthLib.Execution.Rpc.ProofRequestError, `EthLib.Execution.State.AccountProofError],
    some "TrieError"⟩,
  ⟨"crc32", `EthLib.Cryptography.Hash.Crc32.digest,
    "(data: bytes) -> bytes",
    [], some "BindingError"⟩,
  ⟨"crc32_number", `EthLib.Cryptography.Hash.Crc32.crc32,
    "(data: bytes) -> int",
    [], some "BindingError"⟩,
  ⟨"crc32c", `EthLib.Cryptography.Hash.Crc32c.digest,
    "(data: bytes) -> bytes",
    [], some "BindingError"⟩,
  ⟨"crc32c_number", `EthLib.Cryptography.Hash.Crc32c.crc32c,
    "(data: bytes) -> int",
    [], some "BindingError"⟩,
  ⟨"aes_encrypt_block", `EthLib.Cryptography.Aes.Exports.encryptBlock,
    "(key: bytes, block: bytes) -> bytes",
    [], some "AesError"⟩,
  ⟨"aes_decrypt_block", `EthLib.Cryptography.Aes.Exports.decryptBlock,
    "(key: bytes, block: bytes) -> bytes",
    [], some "AesError"⟩,
  ⟨"aes_ctr", `EthLib.Cryptography.Aes.Exports.ctrExport,
    "(key: bytes, initial_counter: bytes, data: bytes) -> bytes",
    [], some "AesError"⟩,
  ⟨"aes_gcm_encrypt", `EthLib.Cryptography.Aes.Exports.gcmEncrypt,
    "(key: bytes, iv: bytes, plaintext: bytes, aad: bytes, tag_length: int) -> bytes",
    [`EthLib.Cryptography.Aes.Gcm.Error], some "AesError"⟩,
  ⟨"aes_gcm_decrypt", `EthLib.Cryptography.Aes.Exports.gcmDecrypt,
    "(key: bytes, iv: bytes, ciphertext: bytes, aad: bytes, tag: bytes, tag_length: int) -> bytes",
    [`EthLib.Cryptography.Aes.Gcm.Error], some "AesError"⟩,
  ⟨"hmac_sha256", `EthLib.Cryptography.Hash.Hmac.hmacSha256Bytes,
    "(key: bytes, message: bytes) -> bytes",
    [], none⟩,
  ⟨"hmac_sha512", `EthLib.Cryptography.Hash.Exports.hmacSha512,
    "(key: bytes, message: bytes) -> bytes",
    [], none⟩,
  ⟨"hkdf_sha256", `EthLib.Cryptography.Hash.Hkdf.hkdf,
    "(salt: bytes, ikm: bytes, info: bytes, length: int) -> bytes",
    [`EthLib.Cryptography.Hash.Hkdf.HkdfError], some "HkdfError"⟩,
  ⟨"tls13_hkdf_label", `EthLib.Cryptography.Hash.Tls13.Exports.labelExport,
    "(label: bytes, context: bytes, length: int) -> bytes",
    [`EthLib.Cryptography.Hash.Tls13.Error], some "Tls13Error"⟩,
  ⟨"tls13_expand_label", `EthLib.Cryptography.Hash.Tls13.Exports.expandExport,
    "(secret: bytes, label: bytes, context: bytes, length: int) -> bytes",
    [`EthLib.Cryptography.Hash.Tls13.Error], some "Tls13Error"⟩,
  ⟨"concat_kdf_sha256", `EthLib.Cryptography.Hash.ConcatKdf.concatKdf,
    "(z: bytes, fixed_info: bytes, length: int) -> bytes",
    [`EthLib.Cryptography.Hash.ConcatKdf.ConcatKdfError], some "ConcatKdfError"⟩,
  ⟨"pbkdf2_sha256", `EthLib.Cryptography.Hash.Pbkdf2.pbkdf2Sha256,
    "(password: bytes, salt: bytes, iterations: int, length: int) -> bytes",
    [`EthLib.Cryptography.Hash.Pbkdf2.Pbkdf2Error], some "Pbkdf2Error"⟩,
  ⟨"pbkdf2_sha512", `EthLib.Cryptography.Hash.Pbkdf2.pbkdf2Sha512,
    "(password: bytes, salt: bytes, iterations: int, length: int) -> bytes",
    [`EthLib.Cryptography.Hash.Pbkdf2.Pbkdf2Error], some "Pbkdf2Error"⟩,
  ⟨"bip39_entropy_to_mnemonic", `EthLib.Cryptography.Bip39.entropyToMnemonic,
    "(entropy: bytes) -> str",
    [`EthLib.Cryptography.Bip39.MnemonicError], some "Bip39Error"⟩,
  ⟨"bip39_mnemonic_to_entropy", `EthLib.Cryptography.Bip39.mnemonicToEntropy,
    "(mnemonic: str) -> bytes",
    [`EthLib.Cryptography.Bip39.MnemonicError], some "Bip39Error"⟩,
  ⟨"bip39_seed", `EthLib.Cryptography.Bip39.seed,
    "(mnemonic: str, passphrase: str) -> bytes",
    [`EthLib.Cryptography.Hash.Pbkdf2.Pbkdf2Error], some "Pbkdf2Error"⟩,
  ⟨"salsa208", `EthLib.Cryptography.Hash.Scrypt.salsa208,
    "(block: bytes) -> bytes",
    [`EthLib.Cryptography.Hash.Scrypt.ScryptError], some "ScryptError"⟩,
  ⟨"scrypt_block_mix", `EthLib.Cryptography.Hash.Scrypt.blockMix,
    "(block: bytes, r: int) -> bytes",
    [`EthLib.Cryptography.Hash.Scrypt.ScryptError], some "ScryptError"⟩,
  ⟨"scrypt_romix", `EthLib.Cryptography.Hash.Scrypt.romix,
    "(block: bytes, n: int, r: int) -> bytes",
    [`EthLib.Cryptography.Hash.Scrypt.ScryptError], some "ScryptError"⟩,
  ⟨"scrypt", `EthLib.Cryptography.Hash.Scrypt.scrypt,
    "(password: bytes, salt: bytes, n: int, r: int, p: int, length: int) -> bytes",
    [`EthLib.Cryptography.Hash.Scrypt.ScryptError], some "ScryptError"⟩,
  ⟨"x25519", `EthLib.Cryptography.X25519.Exports.x25519Export,
    "(scalar: bytes, u: bytes) -> bytes", [], some "X25519Error"⟩,
  ⟨"x25519_public_key", `EthLib.Cryptography.X25519.Exports.x25519PublicKeyExport,
    "(scalar: bytes) -> bytes", [], some "X25519Error"⟩,
  ⟨"chacha20_quarter_round", `EthLib.Cryptography.ChaCha20Poly1305.Exports.quarterRoundExport,
    "(a: int, b: int, c: int, d: int) -> tuple[int, int, int, int]",
    [], some "ChaCha20Poly1305Error"⟩,
  ⟨"chacha20_quarter_round_state",
    `EthLib.Cryptography.ChaCha20Poly1305.Exports.quarterRoundStateExport,
    "(state: bytes, a: int, b: int, c: int, d: int) -> bytes",
    [], some "ChaCha20Poly1305Error"⟩,
  ⟨"chacha20_block", `EthLib.Cryptography.ChaCha20Poly1305.Exports.blockExport,
    "(key: bytes, counter: int, nonce: bytes) -> bytes", [], some "ChaCha20Poly1305Error"⟩,
  ⟨"chacha20_crypt", `EthLib.Cryptography.ChaCha20Poly1305.Exports.cryptExport,
    "(key: bytes, counter: int, nonce: bytes, message: bytes) -> bytes",
    [`EthLib.Cryptography.ChaCha20Poly1305.ChaCha20Poly1305Error], some "ChaCha20Poly1305Error"⟩,
  ⟨"poly1305", `EthLib.Cryptography.ChaCha20Poly1305.Exports.poly1305Export,
    "(key: bytes, message: bytes) -> bytes", [], some "ChaCha20Poly1305Error"⟩,
  ⟨"poly1305_key", `EthLib.Cryptography.ChaCha20Poly1305.Exports.poly1305KeyExport,
    "(key: bytes, nonce: bytes) -> bytes", [], some "ChaCha20Poly1305Error"⟩,
  ⟨"chacha20_poly1305_encrypt", `EthLib.Cryptography.ChaCha20Poly1305.Exports.encryptExport,
    "(key: bytes, nonce: bytes, aad: bytes, plaintext: bytes) -> tuple[bytes, bytes]",
    [`EthLib.Cryptography.ChaCha20Poly1305.ChaCha20Poly1305Error], some "ChaCha20Poly1305Error"⟩,
  ⟨"chacha20_poly1305_decrypt", `EthLib.Cryptography.ChaCha20Poly1305.Exports.decryptExport,
    "(key: bytes, nonce: bytes, aad: bytes, ciphertext: bytes, tag: bytes) -> bytes",
    [`EthLib.Cryptography.ChaCha20Poly1305.ChaCha20Poly1305Error], some "ChaCha20Poly1305Error"⟩,
  ⟨"keystore_nfkd", `EthLib.Cryptography.Keystore.Exports.nfkd,
    "(text: str) -> str", [], some "KeystoreError"⟩,
  ⟨"keystore_password", `EthLib.Cryptography.Keystore.Exports.password,
    "(password: str) -> bytes", [], some "KeystoreError"⟩,
  ⟨"keystore_decrypt", `EthLib.Cryptography.Keystore.Exports.decrypt,
    "(keystore: str, password: str, max_memory: int, max_work: int) -> bytes",
    [`EthLib.Cryptography.Keystore.KeystoreError], some "KeystoreError"⟩,
  ⟨"keystore_encrypt", `EthLib.Cryptography.Keystore.Exports.encrypt,
    "(kdf: str, metadata: str, iv: bytes, password: str, secret: bytes) -> str",
    [`EthLib.Cryptography.Keystore.KeystoreError], some "KeystoreError"⟩,
  ⟨"secp256k1_verify", `EthLib.Cryptography.Secp256k1.Ecdsa.verify,
    "(public_key: bytes, msg_hash: bytes, signature: bytes) -> bool",
    [`EthLib.Cryptography.Secp256k1.Secp256k1Error], some "Secp256k1Error"⟩,
  ⟨"secp256k1_is_low_s", `EthLib.Cryptography.Secp256k1.Ecdsa.isLowS,
    "(signature: bytes) -> bool",
    [`EthLib.Cryptography.Secp256k1.Secp256k1Error], some "Secp256k1Error"⟩,
  ⟨"secp256k1_recover", `EthLib.Cryptography.Secp256k1.Ecdsa.recover,
    "(msg_hash: bytes, signature: bytes, recovery_id: int) -> bytes",
    [`EthLib.Cryptography.Secp256k1.Secp256k1Error], some "Secp256k1Error"⟩,
  ⟨"secp256k1_sign", `EthLib.Cryptography.Secp256k1.Ecdsa.sign,
    "(private_key: bytes, msg_hash: bytes) -> bytes",
    [`EthLib.Cryptography.Secp256k1.Secp256k1Error], some "Secp256k1Error"⟩,
  ⟨"secp256k1_ecdh", `EthLib.Cryptography.Secp256k1.ecdh,
    "(private_key: bytes, public_key: bytes) -> bytes",
    [`EthLib.Cryptography.Secp256k1.Secp256k1Error], some "Secp256k1Error"⟩,
  ⟨"secp256k1_address", `EthLib.Cryptography.Secp256k1.Exports.addressExport,
    "(private_key: bytes) -> bytes",
    [`EthLib.Cryptography.Secp256k1.Secp256k1Error], some "Secp256k1Error"⟩,
  ⟨"secp256r1_verify", `EthLib.Cryptography.Secp256r1.verify,
    "(public_key: bytes, msg_hash: bytes, signature: bytes) -> bool",
    [`EthLib.Cryptography.Secp256r1.Secp256r1Error], some "Secp256r1Error"⟩,
  ⟨"enr_from_text", `EthLib.Networking.Enr.fromText,
    "(text: str) -> bytes",
    [`EthLib.Networking.Enr.EnrError], some "EnrError"⟩,
  ⟨"noise_initialize", `EthLib.Networking.Noise.Exports.initializeExport,
    "(initiator: bool, static_key: bytes, ephemeral_key: bytes, prologue: bytes) -> " ++
      noiseStateType,
    [], some "NoiseError"⟩,
  ⟨"noise_write_message", `EthLib.Networking.Noise.Exports.writeExport,
    "(state: " ++ noiseStateType ++ ", payload: bytes) -> tuple[" ++ noiseStateType ++ ", bytes]",
    [`EthLib.Networking.Noise.NoiseError], some "NoiseError"⟩,
  ⟨"noise_read_message", `EthLib.Networking.Noise.Exports.readExport,
    "(state: " ++ noiseStateType ++ ", message: bytes) -> tuple[" ++ noiseStateType ++ ", bytes]",
    [`EthLib.Networking.Noise.NoiseError], some "NoiseError"⟩,
  ⟨"noise_transport", `EthLib.Networking.Noise.Exports.transportExport,
    "(state: " ++ noiseStateType ++ ") -> " ++
      "tuple[" ++ noiseCipherType ++ ", " ++ noiseCipherType ++ ", bytes]",
    [`EthLib.Networking.Noise.NoiseError], some "NoiseError"⟩,
  ⟨"noise_cipher_encrypt", `EthLib.Networking.Noise.Exports.cipherEncryptExport,
    "(state: " ++ noiseCipherType ++ ", aad: bytes, plaintext: bytes) -> " ++
      "tuple[" ++ noiseCipherType ++ ", bytes]",
    [`EthLib.Networking.Noise.NoiseError], some "NoiseError"⟩,
  ⟨"noise_cipher_decrypt", `EthLib.Networking.Noise.Exports.cipherDecryptExport,
    "(state: " ++ noiseCipherType ++ ", aad: bytes, ciphertext: bytes) -> " ++
      "tuple[" ++ noiseCipherType ++ ", bytes]",
    [`EthLib.Networking.Noise.NoiseError], some "NoiseError"⟩,
  ⟨"noise_frame", `EthLib.Networking.Noise.Exports.frameExport,
    "(message: bytes) -> bytes", [`EthLib.Networking.Noise.NoiseError], some "NoiseError"⟩,
  ⟨"noise_unframe", `EthLib.Networking.Noise.Exports.unframeExport,
    "(frame: bytes) -> bytes", [`EthLib.Networking.Noise.NoiseError], some "NoiseError"⟩,
  ⟨"noise_libp2p_initialize", `EthLib.Networking.Noise.Exports.initializeLibp2pExport,
    "(initiator: bool, static_key: bytes, ephemeral_key: bytes) -> " ++ noiseLibp2pType,
    [], some "NoiseError"⟩,
  ⟨"noise_libp2p_write", `EthLib.Networking.Noise.Exports.writeLibp2pExport,
    "(state: " ++ noiseLibp2pType ++ ", identity_secret: bytes, extensions: bytes | None) -> " ++
      "tuple[" ++ noiseLibp2pType ++ ", bytes]",
    [`EthLib.Networking.Noise.NoiseError], some "NoiseError"⟩,
  ⟨"noise_libp2p_read", `EthLib.Networking.Noise.Exports.readLibp2pExport,
    "(state: " ++ noiseLibp2pType ++ ", message: bytes) -> " ++ noiseLibp2pType,
    [`EthLib.Networking.Noise.NoiseError], some "NoiseError"⟩,
  ⟨"noise_libp2p_complete", `EthLib.Networking.Noise.Exports.completeExport,
    "(state: " ++ noiseLibp2pType ++ ") -> " ++ noiseCompletionAlias.name,
    [`EthLib.Networking.Noise.NoiseError], some "NoiseError"⟩,
  ⟨"enr_seq", `EthLib.Networking.Enr.Exports.seqExport,
    "(record: bytes) -> int",
    [`EthLib.Networking.Enr.EnrError], some "EnrError"⟩,
  ⟨"enr_verify_v4", `EthLib.Networking.Enr.verifyV4,
    "(record: bytes) -> bool",
    [`EthLib.Networking.Enr.EnrError], some "EnrError"⟩,
  ⟨"enr_node_id", `EthLib.Networking.Enr.nodeId,
    "(record: bytes) -> bytes",
    [`EthLib.Networking.Enr.EnrError], some "EnrError"⟩,
  ⟨"enr_sign_v4", `EthLib.Networking.Enr.Exports.signV4Export,
    "(secret_key: bytes, record: bytes) -> bytes",
    [`EthLib.Networking.Enr.EnrError], some "EnrError"⟩,
  ⟨"enr_make_record_v4", `EthLib.Networking.Enr.Exports.makeRecordV4Export,
    "(secret_key: bytes, seq: int, pairs: bytes) -> bytes",
    [`EthLib.Networking.Enr.EnrError], some "EnrError"⟩,
  ⟨"enr_consensus_entries", `EthLib.Networking.Enr.Exports.consensusEntriesExport,
    "(fork: str, count: int, record: bytes) -> " ++
      "tuple[tuple[bytes, bytes, int], bytes | None, bytes | None, int | None, bytes | None]",
    [`EthLib.Networking.Enr.EnrError, `EthLib.Networking.Enr.EntryError], some "EnrError"⟩,
  ⟨"enr_eth_fork_id", `EthLib.Networking.Enr.Exports.ethForkIdExport,
    "(record: bytes) -> tuple[bytes, int] | None",
    [`EthLib.Networking.Enr.EnrError], some "EnrError"⟩,
  ⟨"enr_endpoints", `EthLib.Networking.Enr.Exports.endpointsExport,
    "(record: bytes) -> tuple[" ++
      "tuple[bytes, int | None, int | None, int | None] | None, " ++
      "tuple[bytes, int | None, int | None, int | None] | None]",
    [`EthLib.Networking.Enr.EnrError], some "EnrError"⟩,
  ⟨"enr_multiaddrs", `EthLib.Networking.Enr.Exports.multiaddrsExport,
    "(record: bytes) -> tuple[list[bytes], list[bytes]]",
    [`EthLib.Networking.Enr.EnrError], some "EnrError"⟩,
  ⟨"discv5_log_distance", `EthLib.Networking.Discv5.logDistance,
    "(a: bytes, b: bytes) -> int",
    [], some "Discv5Error"⟩,
  ⟨"discv5_bucket_index", `EthLib.Networking.Discv5.Exports.bucketIndexExport,
    "(self_id: bytes, node_id: bytes) -> int | None",
    [], some "Discv5Error"⟩,
  ⟨"discv5_ecdh", `EthLib.Networking.Discv5.ecdh,
    "(secret_key: bytes, public_key: bytes) -> bytes",
    [], some "Discv5Error"⟩,
  ⟨"discv5_derive_keys", `EthLib.Networking.Discv5.deriveKeys,
    "(ephemeral_key: bytes, dest_pubkey: bytes, node_id_a: bytes, node_id_b: bytes, " ++
      "challenge_data: bytes) -> tuple[bytes, bytes]",
    [], some "Discv5Error"⟩,
  ⟨"discv5_id_sign", `EthLib.Networking.Discv5.idSign,
    "(static_key: bytes, challenge_data: bytes, ephemeral_pubkey: bytes, " ++
      "node_id_b: bytes) -> bytes",
    [], some "Discv5Error"⟩,
  ⟨"discv5_id_verify", `EthLib.Networking.Discv5.idVerify,
    "(public_key: bytes, challenge_data: bytes, ephemeral_pubkey: bytes, " ++
      "node_id_b: bytes, signature: bytes) -> bool",
    [], some "Discv5Error"⟩,
  ⟨"discv5_decode_packet", `EthLib.Networking.Discv5.Exports.decodePacketExport,
    "(dest_id: bytes, packet: bytes) -> Packet",
    [`EthLib.Networking.Discv5.PacketError], some "Discv5Error"⟩,
  ⟨"discv5_reencode_packet", `EthLib.Networking.Discv5.Exports.reencodePacketExport,
    "(dest_id: bytes, packet: bytes) -> bytes",
    [`EthLib.Networking.Discv5.PacketError], some "Discv5Error"⟩,
  ⟨"discv5_encrypt_message", `EthLib.Networking.Discv5.encryptMessage,
    "(key: bytes, nonce: bytes, plaintext: bytes, ad: bytes) -> bytes",
    [], some "Discv5Error"⟩,
  ⟨"discv5_decrypt_message", `EthLib.Networking.Discv5.decryptMessage,
    "(key: bytes, nonce: bytes, message: bytes, ad: bytes) -> bytes",
    [], some "Discv5Error"⟩,
  ⟨"discv5_decode_message", `EthLib.Networking.Discv5.Exports.decodeMessageExport,
    "(plaintext: bytes) -> Message",
    [`EthLib.Networking.Discv5.MessageError], some "Discv5Error"⟩,
  ⟨"discv5_reencode_message", `EthLib.Networking.Discv5.Exports.reencodeMessageExport,
    "(plaintext: bytes) -> bytes",
    [`EthLib.Networking.Discv5.MessageError], some "Discv5Error"⟩,
  ⟨"discv5_answers_request", `EthLib.Networking.Discv5.Exports.answersRequestExport,
    "(request: bytes, answer: bytes) -> bool",
    [`EthLib.Networking.Discv5.MessageError], some "Discv5Error"⟩,
  ⟨"discv5_talk_response", `EthLib.Networking.Discv5.Exports.talkResponseExport,
    "(request: bytes) -> bytes",
    [`EthLib.Networking.Discv5.MessageError], some "Discv5Error"⟩,
  ⟨"discv5_nodes_match", `EthLib.Networking.Discv5.Exports.nodesMatchExport,
    "(recipient: bytes, distances: list[int], records: list[bytes]) -> bool",
    [], some "Discv5Error"⟩,
  ⟨"discv5_findnode_result", `EthLib.Networking.Discv5.Exports.findnodeResultExport,
    "(own_id: bytes, own_record: bytes, entries: list[tuple[bytes, bytes, bool]], " ++
      "distances: list[int]) -> list[bytes]",
    [], some "Discv5Error"⟩,
  ⟨"discv5_split_nodes", `EthLib.Networking.Discv5.Exports.splitNodesExport,
    "(request_id: bytes, records: list[bytes], per_message: int) -> list[bytes]",
    [], some "Discv5Error"⟩,
  ⟨"discv5_node_step", `EthLib.Networking.Discv5.Exports.nodeStepExport,
    "(node: LocalNode, randoms: Randoms, now: int, state: NodeState, ip: bytes, port: int, " ++
      "packet: bytes) -> tuple[NodeState, list[bytes]]",
    [], some "Discv5Error"⟩,
  ⟨"discv5_node_send", `EthLib.Networking.Discv5.Exports.nodeSendExport,
    "(node: LocalNode, randoms: Randoms, now: int, state: NodeState, node_id: bytes, ip: bytes, " ++
      "port: int, unknown_key: bytes, plaintext: bytes) -> tuple[NodeState, list[bytes]]",
    [], some "Discv5Error"⟩,
  ⟨"discv5_make_whoareyou", `EthLib.Networking.Discv5.Exports.makeWhoareyouExport,
    "(dest_id: bytes, masking_iv: bytes, nonce: bytes, id_nonce: bytes, enr_seq: int) -> " ++
      "tuple[bytes, bytes]",
    [`EthLib.Networking.Discv5.PacketError, `EthLib.Networking.Discv5.SessionError],
      some "Discv5Error"⟩,
  ⟨"discv5_read_whoareyou", `EthLib.Networking.Discv5.Exports.readWhoareyouExport,
    "(dest_id: bytes, packet: bytes) -> Challenge",
    [`EthLib.Networking.Discv5.PacketError, `EthLib.Networking.Discv5.SessionError],
      some "Discv5Error"⟩,
  ⟨"discv5_seal_message", `EthLib.Networking.Discv5.Exports.sealMessageExport,
    "(key: bytes, src_id: bytes, dest_id: bytes, masking_iv: bytes, nonce: bytes, " ++
      "plaintext: bytes) -> bytes",
    [`EthLib.Networking.Discv5.PacketError, `EthLib.Networking.Discv5.SessionError],
      some "Discv5Error"⟩,
  ⟨"discv5_open_message", `EthLib.Networking.Discv5.Exports.openMessageExport,
    "(key: bytes, src_id: bytes, dest_id: bytes, packet: bytes) -> bytes",
    [`EthLib.Networking.Discv5.PacketError, `EthLib.Networking.Discv5.SessionError],
      some "Discv5Error"⟩,
  ⟨"discv5_seal_handshake", `EthLib.Networking.Discv5.Exports.sealHandshakeExport,
    "(ephemeral_key: bytes, static_key: bytes, challenge_data: bytes, src_id: bytes, " ++
      "dest_id: bytes, dest_pubkey: bytes, masking_iv: bytes, nonce: bytes, record: bytes, " ++
      "plaintext: bytes) -> tuple[bytes, bytes, bytes]",
    [`EthLib.Networking.Discv5.PacketError, `EthLib.Networking.Discv5.HandshakeError],
      some "Discv5Error"⟩,
  ⟨"discv5_open_handshake", `EthLib.Networking.Discv5.Exports.openHandshakeExport,
    "(static_key: bytes, challenge_data: bytes, dest_id: bytes, src_pubkey: bytes, " ++
      "packet: bytes) -> OpenedHandshake",
    [`EthLib.Networking.Discv5.PacketError, `EthLib.Networking.Discv5.HandshakeError],
      some "Discv5Error"⟩,
  ⟨"consensus_preset", `EthLib.Consensus.Exports.presetExport,
    "(name: str) -> dict[str, int]",
    [], some "ConsensusError"⟩,
  ⟨"consensus_config", `EthLib.Consensus.Exports.configExport,
    "(name: str) -> dict[str, Any]",
    [], some "ConsensusError"⟩,
  ⟨"consensus_parameters", `EthLib.Consensus.Exports.parametersExport,
    "(name: str, fork: str) -> dict[str, int]",
    [], some "ConsensusError"⟩,
  ⟨"consensus_get_custody_groups", `EthLib.Consensus.Exports.getCustodyGroupsExport,
    "(name: str, node_id: int, custody_group_count: int) -> list[int]",
    [`EthLib.Consensus.DataAvailability.CustodyError], some "ConsensusError"⟩,
  ⟨"consensus_get_sampling_columns", `EthLib.Consensus.Exports.getSamplingColumnsExport,
    "(name: str, node_id: int, custody_group_count: int) -> list[int]",
    [`EthLib.Consensus.DataAvailability.CustodyError], some "ConsensusError"⟩,
  ⟨"consensus_compute_columns_for_custody_group",
    `EthLib.Consensus.Exports.computeColumnsForCustodyGroupExport,
    "(name: str, custody_group: int) -> list[int]",
    [`EthLib.Consensus.DataAvailability.CustodyError], some "ConsensusError"⟩,
  ⟨"consensus_get_custody_column_bits", `EthLib.Consensus.Exports.getCustodyColumnBitsExport,
    "(name: str, node_id: int, custody_group_count: int) -> bytes",
    [`EthLib.Consensus.DataAvailability.CustodyError], some "ConsensusError"⟩,
  ⟨"consensus_ssz_static", `EthLib.Consensus.Exports.sszStaticExport,
    "(name: str, fork: str, type: str, data: bytes) -> tuple[bytes, bytes]",
    [`EthLib.Serialization.Ssz.Err], some "SszError"⟩,
  ⟨"consensus_api_json", `EthLib.Consensus.Exports.apiJsonExport,
    "(name: str, fork: str, type: str, data: bytes) -> Any",
    [`EthLib.Serialization.Ssz.Err], some "SszError"⟩,
  ⟨"consensus_api_ssz", `EthLib.Consensus.Exports.apiSszExport,
    "(name: str, fork: str, type: str, document: object) -> bytes",
    [`EthLib.Serialization.Ssz.Err], some "SszError"⟩,
  ⟨"consensus_api_spec", `EthLib.Consensus.Exports.apiSpecExport,
    "(name: str, config: dict[str, Any] | None) -> dict[str, Any]",
    [], some "ConsensusError"⟩,
  ⟨"consensus_api_fork_schedule", `EthLib.Consensus.Exports.apiForkScheduleExport,
    "(name: str, config: dict[str, Any] | None) -> list[dict[str, str]]",
    [], some "ConsensusError"⟩,
  ⟨"consensus_api_deposit_contract", `EthLib.Consensus.Exports.apiDepositContractExport,
    "(name: str, config: dict[str, Any] | None) -> dict[str, str]",
    [], some "ConsensusError"⟩,
  ⟨"consensus_api_genesis", `EthLib.Consensus.Exports.apiGenesisExport,
    "(name: str, fork: str, state: bytes, config: dict[str, Any] | None) -> dict[str, str]",
    [], some "ConsensusError"⟩,
  ⟨"consensus_api_state_query", `EthLib.Consensus.Exports.apiStateQueryExport,
    "(name: str, fork: str, state: bytes, query: str, epoch: int | None) -> dict[str, Any]",
    [], some "ConsensusError"⟩,
  ⟨"consensus_api_state_query_ssz", `EthLib.Consensus.Exports.apiStateQuerySszExport,
    "(name: str, fork: str, state: bytes, query: str) -> bytes",
    [], some "ConsensusError"⟩,
  ⟨"consensus_api_validator_status", `EthLib.Consensus.Exports.apiValidatorStatusExport,
    "(validator: dict[str, Any], balance: int, epoch: int) -> tuple[str, str]",
    [], some "ConsensusError"⟩,
  ⟨"consensus_api_builder_status", `EthLib.Consensus.Exports.apiBuilderStatusExport,
    "(name: str, fork: str, state: bytes, index: int) -> str",
    [], some "ConsensusError"⟩,
  ⟨"consensus_api_registry_query", `EthLib.Consensus.Exports.apiRegistryQueryExport,
    "(name: str, fork: str, state: bytes, query: str, ids: list[str] | None, " ++
      "statuses: list[str] | None, in_query: bool) -> dict[str, Any]",
    [], some "ConsensusError"⟩,
  ⟨"consensus_api_validator_balances_ssz",
    `EthLib.Consensus.Exports.apiValidatorBalancesSszExport,
    "(name: str, fork: str, state: bytes, ids: list[str] | None, in_query: bool) -> bytes",
    [], some "ConsensusError"⟩,
  ⟨"consensus_api_validator_identities_ssz",
    `EthLib.Consensus.Exports.apiValidatorIdentitiesSszExport,
    "(name: str, fork: str, state: bytes, ids: list[str] | None) -> bytes",
    [], some "ConsensusError"⟩,
  ⟨"consensus_api_block_query", `EthLib.Consensus.Exports.apiBlockQueryExport,
    "(name: str, fork: str, block: bytes, query: str) -> dict[str, Any]",
    [], some "ConsensusError"⟩,
  ⟨"consensus_api_blobs", `EthLib.Consensus.Exports.apiBlobsExport,
    "(name: str, fork: str, block: bytes, blobs: list[bytes], " ++
      "hashes: list[bytes] | None) -> dict[str, Any]",
    [], some "ConsensusError"⟩,
  ⟨"consensus_api_blobs_ssz", `EthLib.Consensus.Exports.apiBlobsSszExport,
    "(name: str, fork: str, block: bytes, blobs: list[bytes], " ++
      "hashes: list[bytes] | None) -> bytes",
    [], some "ConsensusError"⟩,
  ⟨"consensus_api_block_query_ssz", `EthLib.Consensus.Exports.apiBlockQuerySszExport,
    "(name: str, fork: str, block: bytes, query: str) -> bytes",
    [], some "ConsensusError"⟩,
  ⟨"consensus_api_header", `EthLib.Consensus.Exports.apiHeaderExport,
    "(name: str, fork: str, anchor_state: bytes, anchor_block: bytes, " ++
      "steps: list[ForkChoiceStep], verify: bool, block: bytes) -> dict[str, Any]",
    [`EthLib.Consensus.ForkChoiceError], some "ForkChoiceError"⟩,
  ⟨"consensus_api_headers", `EthLib.Consensus.Exports.apiHeadersExport,
    "(name: str, fork: str, anchor_state: bytes, anchor_block: bytes, " ++
      "steps: list[ForkChoiceStep], verify: bool, headers: list[bytes], slot: int | None, " ++
      "parent_root: bytes | None) -> dict[str, Any]",
    [`EthLib.Consensus.ForkChoiceError], some "ForkChoiceError"⟩,
  ⟨"consensus_api_pool", `EthLib.Consensus.Exports.apiPoolExport,
    "(name: str, fork: str, endpoint: str, items: list[bytes], slot: int | None, " ++
      "committee_index: int | None) -> dict[str, Any]",
    [], some "ConsensusError"⟩,
  ⟨"consensus_api_columns", `EthLib.Consensus.Exports.apiColumnsExport,
    "(name: str, fork: str, sidecars: list[bytes], indices: list[int] | None) -> dict[str, Any]",
    [], some "ConsensusError"⟩,
  ⟨"consensus_api_columns_ssz", `EthLib.Consensus.Exports.apiColumnsSszExport,
    "(name: str, fork: str, sidecars: list[bytes], indices: list[int] | None) -> bytes",
    [], some "ConsensusError"⟩,
  ⟨"consensus_api_payload_envelope", `EthLib.Consensus.Exports.apiPayloadEnvelopeExport,
    "(name: str, fork: str, anchor_state: bytes, anchor_block: bytes, " ++
      "steps: list[ForkChoiceStep], verify: bool, root: bytes, envelope: bytes) " ++
      "-> dict[str, Any]",
    [`EthLib.Consensus.ForkChoiceError], some "ForkChoiceError"⟩,
  ⟨"consensus_api_payload_envelope_ssz", `EthLib.Consensus.Exports.apiPayloadEnvelopeSszExport,
    "(name: str, fork: str, anchor_state: bytes, anchor_block: bytes, " ++
      "steps: list[ForkChoiceStep], verify: bool, root: bytes, envelope: bytes) -> bytes",
    [`EthLib.Consensus.ForkChoiceError], some "ForkChoiceError"⟩,
  ⟨"consensus_api_cached_envelope", `EthLib.Consensus.Exports.apiCachedEnvelopeExport,
    "(name: str, fork: str, cached: tuple[int, bytes] | None, slot: int, root: bytes) -> " ++
      "dict[str, Any]",
    [], some "ConsensusError"⟩,
  ⟨"consensus_api_cached_envelope_ssz", `EthLib.Consensus.Exports.apiCachedEnvelopeSszExport,
    "(name: str, fork: str, cached: tuple[int, bytes] | None, slot: int, root: bytes) -> bytes",
    [], some "ConsensusError"⟩,
  ⟨"consensus_api_light_client_bootstrap",
    `EthLib.Consensus.Exports.apiLightClientBootstrapExport,
    "(name: str, fork: str, anchor_state: bytes, anchor_block: bytes, " ++
      "steps: list[ForkChoiceStep], verify: bool, config: dict[str, Any] | None, root: bytes) " ++
      "-> dict[str, Any]",
    [`EthLib.Consensus.ForkChoiceError], some "ForkChoiceError"⟩,
  ⟨"consensus_api_light_client_bootstrap_ssz",
    `EthLib.Consensus.Exports.apiLightClientBootstrapSszExport,
    "(name: str, fork: str, anchor_state: bytes, anchor_block: bytes, " ++
      "steps: list[ForkChoiceStep], verify: bool, config: dict[str, Any] | None, root: bytes) " ++
      "-> bytes",
    [`EthLib.Consensus.ForkChoiceError], some "ForkChoiceError"⟩,
  ⟨"consensus_api_light_client_updates",
    `EthLib.Consensus.Exports.apiLightClientUpdatesExport,
    "(name: str, config: dict[str, Any] | None, known: list[KnownUpdate], " ++
      "start_period: int, count: int) -> list[dict[str, Any]]",
    [`EthLib.Consensus.BeaconApi.ChunkError], some "ConsensusError"⟩,
  ⟨"consensus_api_light_client_updates_ssz",
    `EthLib.Consensus.Exports.apiLightClientUpdatesSszExport,
    "(name: str, config: dict[str, Any] | None, genesis_validators_root: bytes, " ++
      "known: list[KnownUpdate], start_period: int, count: int) -> bytes",
    [`EthLib.Consensus.BeaconApi.ChunkError], some "ConsensusError"⟩,
  ⟨"consensus_api_light_client_decode_updates",
    `EthLib.Consensus.Exports.apiLightClientDecodeUpdatesExport,
    "(name: str, config: dict[str, Any] | None, genesis_validators_root: bytes, " ++
      "data: bytes) -> list[tuple[str, bytes]]",
    [`EthLib.Consensus.BeaconApi.ChunkError, `EthLib.Consensus.BoundsError],
    some "ConsensusError"⟩,
  ⟨"consensus_api_light_client_latest", `EthLib.Consensus.Exports.apiLightClientLatestExport,
    "(name: str, fork: str, kind: str, update: bytes | None) -> dict[str, Any]",
    [`EthLib.Consensus.LightClientError], some "ConsensusError"⟩,
  ⟨"consensus_api_attestation_data", `EthLib.Consensus.Exports.apiAttestationDataExport,
    "(name: str, fork: str, anchor_state: bytes, anchor_block: bytes, " ++
      "steps: list[ForkChoiceStep], verify: bool, optimistic_roots: list[bytes], slot: int, " ++
      "committee_index: int) -> dict[str, Any]",
    [`EthLib.Consensus.ForkChoiceError], some "ForkChoiceError"⟩,
  ⟨"consensus_api_payload_attestation_data",
    `EthLib.Consensus.Exports.apiPayloadAttestationDataExport,
    "(name: str, fork: str, anchor_state: bytes, anchor_block: bytes, " ++
      "steps: list[ForkChoiceStep], verify: bool, slot: int, payload_present: bool, " ++
      "blob_data_available: bool) -> dict[str, Any] | None",
    [`EthLib.Consensus.ForkChoiceError], some "ForkChoiceError"⟩,
  ⟨"consensus_api_fork_choice", `EthLib.Consensus.Exports.apiForkChoiceExport,
    "(name: str, fork: str, anchor_state: bytes, anchor_block: bytes, " ++
      "steps: list[ForkChoiceStep], verify: bool, optimistic_roots: list[bytes], " ++
      "config: dict[str, Any] | None) -> dict[str, Any]",
    [`EthLib.Consensus.ForkChoiceError], some "ForkChoiceError"⟩,
  ⟨"consensus_status_verdict", `EthLib.Consensus.Exports.statusVerdictOf,
    "(name: str, fork: str, anchor_state: bytes, anchor_block: bytes, " ++
      "steps: list[ForkChoiceStep], verify: bool, config: dict[str, Any] | None, " ++
      "local_digest: bytes, fork_digest: bytes, finalized_root: bytes, finalized_epoch: int, " ++
      "head_root: bytes, head_slot: int) -> " ++
      "tuple[Literal['keep', 'other_fork', 'other_finalized'], bytes | None]",
    [`EthLib.Consensus.ForkChoiceError], some "ForkChoiceError"⟩,
  ⟨"consensus_api_chain_heads", `EthLib.Consensus.Exports.apiChainHeadsExport,
    "(name: str, fork: str, anchor_state: bytes, anchor_block: bytes, " ++
      "steps: list[ForkChoiceStep], verify: bool, optimistic_roots: list[bytes], " ++
      "config: dict[str, Any] | None) -> dict[str, Any]",
    [`EthLib.Consensus.ForkChoiceError], some "ForkChoiceError"⟩,
  ⟨"consensus_api_syncing", `EthLib.Consensus.Exports.apiSyncingExport,
    "(name: str, fork: str, anchor_state: bytes, anchor_block: bytes, " ++
      "steps: list[ForkChoiceStep], verify: bool, optimistic_roots: list[bytes], " ++
      "is_syncing: bool, el_offline: bool, config: dict[str, Any] | None) -> dict[str, Any]",
    [`EthLib.Consensus.ForkChoiceError], some "ForkChoiceError"⟩,
  ⟨"consensus_api_chain_events", `EthLib.Consensus.Exports.apiChainEventsExport,
    "(name: str, fork: str, anchor_state: bytes, anchor_block: bytes, " ++
      "steps: list[ForkChoiceStep], verify: bool, first: int, genesis_root: bytes, " ++
      "optimistic_roots: list[bytes], config: dict[str, Any] | None) -> list[tuple[str, str]]",
    [`EthLib.Consensus.ForkChoiceError], some "ForkChoiceError"⟩,
  ⟨"consensus_api_chain_event_batches", `EthLib.Consensus.Exports.apiChainEventBatchesExport,
    "(name: str, fork: str, anchor_state: bytes, anchor_block: bytes, " ++
      "steps: list[ForkChoiceStep], verify: bool, counts: list[int], genesis_root: bytes, " ++
      "optimistic_roots: list[bytes], config: dict[str, Any] | None) " ++
      "-> list[list[tuple[str, str]]]",
    [`EthLib.Consensus.ForkChoiceError], some "ForkChoiceError"⟩,
  ⟨"consensus_api_fast_confirmation_event",
    `EthLib.Consensus.Exports.apiFastConfirmationEventExport,
    "(name: str, fork: str, anchor_state: bytes, anchor_block: bytes, " ++
      "steps: list[ForkChoiceStep], verify: bool, config: dict[str, Any] | None) " ++
      "-> tuple[str, str]",
    [`EthLib.Consensus.ForkChoiceError], some "ForkChoiceError"⟩,
  ⟨"consensus_api_aggregate_attestation",
    `EthLib.Consensus.Exports.apiAggregateAttestationExport,
    "(name: str, fork: str, state: bytes, attestations: list[bytes], singles: list[bytes], " ++
      "optimistic_roots: list[bytes], data_root: bytes, slot: int, " ++
      "committee_index: int) -> dict[str, Any]",
    [], some "ConsensusError"⟩,
  ⟨"consensus_api_sync_committee_contribution",
    `EthLib.Consensus.Exports.apiSyncCommitteeContributionExport,
    "(name: str, fork: str, state: bytes, messages: list[bytes], " ++
      "optimistic_roots: list[bytes], slot: int, subcommittee_index: int, " ++
      "root: bytes) -> dict[str, Any]",
    [], some "ConsensusError"⟩,
  ⟨"consensus_api_liveness", `EthLib.Consensus.Exports.apiLivenessExport,
    "(observed: list[tuple[int, int]], epoch: int, indices: list[int]) -> dict[str, Any]",
    [], some "ConsensusError"⟩,
  ⟨"consensus_api_attestation_rewards", `EthLib.Consensus.Exports.apiAttestationRewardsExport,
    "(name: str, fork: str, state: bytes, replacements: dict[str, Any] | None, epoch: int, " ++
      "ids: list[str]) -> dict[str, Any]",
    [], some "ConsensusError"⟩,
  ⟨"consensus_api_block_rewards", `EthLib.Consensus.Exports.apiBlockRewardsExport,
    "(name: str, fork: str, state: bytes, block: bytes, replacements: dict[str, Any] | None) " ++
      "-> dict[str, Any]",
    [], some "ConsensusError"⟩,
  ⟨"consensus_api_consensus_block_value",
    `EthLib.Consensus.Exports.apiConsensusBlockValueExport,
    "(name: str, fork: str, state: bytes, block: bytes, replacements: dict[str, Any] | None) " ++
      "-> int",
    [`EthLib.Consensus.TransitionError], some "TransitionError"⟩,
  ⟨"consensus_api_prefer_local_v3", `EthLib.Consensus.BeaconApi.preferLocalV3,
    "(local_value: int, builder_value: int, builder_boost_factor: int) -> bool",
    [], some "ConsensusError"⟩,
  ⟨"consensus_api_capped_bid_value", `EthLib.Consensus.BeaconApi.cappedBidValue,
    "(bid: dict[str, Any]) -> int",
    [], some "ConsensusError"⟩,
  ⟨"consensus_api_bid_accepted", `EthLib.Consensus.BeaconApi.bidAccepted,
    "(bid: dict[str, Any]) -> bool",
    [], some "ConsensusError"⟩,
  ⟨"consensus_api_select_payload", `EthLib.Consensus.BeaconApi.selectPayload,
    "(fee_recipient: bytes, target_gas_limit: int, local_value: int, " ++
      "bids: list[dict[str, Any]]) -> dict[str, Any] | None",
    [], some "ConsensusError"⟩,
  ⟨"consensus_api_builder_config_terms",
    `EthLib.Consensus.Exports.apiBuilderConfigTermsExport,
    "(data: bytes, slot: int) -> tuple[dict[str, Any], list[dict[str, Any]]]",
    [`EthLib.Serialization.Ssz.Err], some "SszError"⟩,
  ⟨"consensus_api_sync_committee_rewards",
    `EthLib.Consensus.Exports.apiSyncCommitteeRewardsExport,
    "(name: str, fork: str, state: bytes, aggregate: bytes, ids: list[str]) -> dict[str, Any]",
    [], some "ConsensusError"⟩,
  ⟨"consensus_api_duties", `EthLib.Consensus.Exports.apiDutiesExport,
    "(name: str, fork: str, state: bytes, replacements: dict[str, Any] | None, kind: str, " ++
      "epoch: int, indices: list[int], genesis_root: bytes) -> dict[str, Any]",
    [], some "ConsensusError"⟩,
  ⟨"consensus_api_committees", `EthLib.Consensus.Exports.apiCommitteesExport,
    "(name: str, fork: str, state: bytes, epoch: int | None, index: int | None, " ++
      "slot: int | None) -> dict[str, Any]",
    [], some "ConsensusError"⟩,
  ⟨"consensus_api_sync_committees", `EthLib.Consensus.Exports.apiSyncCommitteesExport,
    "(name: str, fork: str, state: bytes, epoch: int | None) -> dict[str, Any]",
    [], some "ConsensusError"⟩,
  ⟨"consensus_api_ptc", `EthLib.Consensus.Exports.apiPtcExport,
    "(name: str, fork: str, state: bytes, config: dict[str, Any] | None, " ++
      "slot: int | None) -> dict[str, Any]",
    [], some "ConsensusError"⟩,
  ⟨"consensus_api_ptc_ssz", `EthLib.Consensus.Exports.apiPtcSszExport,
    "(name: str, fork: str, state: bytes, config: dict[str, Any] | None, " ++
      "slot: int | None) -> bytes",
    [], some "ConsensusError"⟩,
  ⟨"consensus_api_resolve", `EthLib.Consensus.Exports.apiResolveExport,
    "(name: str, fork: str, anchor_state: bytes, anchor_block: bytes, " ++
      "steps: list[ForkChoiceStep], verify: bool, queries: list[ApiQuery]) -> list[ApiAnswer]",
    [`EthLib.Consensus.ForkChoiceError], some "ForkChoiceError"⟩,
  ⟨"consensus_builder_api_json", `EthLib.Consensus.Exports.builderApiJsonExport,
    "(name: str, fork: str, type: str, data: bytes) -> Any",
    [`EthLib.Serialization.Ssz.Err], some "SszError"⟩,
  ⟨"consensus_builder_api_ssz", `EthLib.Consensus.Exports.builderApiSszExport,
    "(name: str, fork: str, type: str, document: object) -> bytes",
    [`EthLib.Serialization.Ssz.Err], some "SszError"⟩,
  ⟨"consensus_is_valid_builder_signature",
    `EthLib.Consensus.Exports.isValidBuilderSignatureExport,
    "(name: str, fork: str, config: dict[str, Any] | None, type: str, data: bytes) -> bool",
    [`EthLib.Serialization.Ssz.Err], some "SszError"⟩,
  ⟨"consensus_process_registration", `EthLib.Consensus.Exports.processRegistrationExport,
    "(name: str, fork: str, config: dict[str, Any] | None, state: bytes, " ++
      "registry: list[bytes], signed: bytes, now: int) -> str | None",
    [`EthLib.Serialization.Ssz.Err], some "SszError"⟩,
  ⟨"consensus_is_eligible_for_bid", `EthLib.Consensus.Exports.isEligibleForBidExport,
    "(name: str, fork: str, state: bytes, registry: list[bytes], slot: int, " ++
      "parent_hash: bytes, pubkey: bytes) -> bool",
    [`EthLib.Consensus.TransitionError], some "TransitionError"⟩,
  ⟨"consensus_process_bid", `EthLib.Consensus.Exports.processBidExport,
    "(name: str, fork: str, config: dict[str, Any] | None, state: bytes, " ++
      "signed: bytes) -> str | None",
    [`EthLib.Serialization.Ssz.Err], some "SszError"⟩,
  ⟨"consensus_is_eligible_for_bid_gloas", `EthLib.Consensus.Exports.isEligibleForBidGloasExport,
    "(name: str, fork: str, anchor_state: bytes, anchor_block: bytes, " ++
      "steps: list[ForkChoiceStep], verify: bool, state: bytes, preferences: list[bytes], " ++
      "slot: int, parent_hash: bytes, parent_root: bytes, pubkey: bytes) -> bool",
    [`EthLib.Consensus.ForkChoiceError], some "ForkChoiceError"⟩,
  ⟨"consensus_validate_bid", `EthLib.Consensus.Exports.validateBidExport,
    "(name: str, fork: str, anchor_state: bytes, anchor_block: bytes, " ++
      "steps: list[ForkChoiceStep], verify: bool, config: dict[str, Any] | None, " ++
      "state: bytes, parent_hash: bytes, preferences: list[bytes], parent_gas_limit: int, " ++
      "parent_requests: bytes, signed: bytes) -> str | None",
    [`EthLib.Consensus.ForkChoiceError], some "ForkChoiceError"⟩,
  ⟨"consensus_unblind_signed_blinded_block", `EthLib.Consensus.Exports.unblindExport,
    "(name: str, fork: str, blinded: bytes, revealed: bytes) -> tuple[bytes, bytes] | None",
    [`EthLib.Serialization.Ssz.Err], some "SszError"⟩,
  ⟨"consensus_submit_blinded_block_status",
    `EthLib.Consensus.Exports.submitBlindedBlockStatusExport,
    "(name: str, fork: str, state: bytes, blinded: bytes, payload: bytes, version: str) -> int",
    [`EthLib.Serialization.Ssz.Err], some "SszError"⟩,
  ⟨"consensus_submit_signed_block_status",
    `EthLib.Consensus.Exports.submitSignedBlockStatusExport,
    "(name: str, fork: str, state: bytes, signed: bytes) -> int",
    [`EthLib.Serialization.Ssz.Err], some "SszError"⟩,
  ⟨"consensus_verify_builder_request_auth_signature",
    `EthLib.Consensus.Exports.verifyBuilderRequestAuthSignatureExport,
    "(name: str, fork: str, config: dict[str, Any] | None, pubkey: bytes, data: bytes) -> bool",
    [`EthLib.Serialization.Ssz.Err], some "SszError"⟩,
  ⟨"consensus_builder_request_auth_failures",
    `EthLib.Consensus.Exports.builderRequestAuthFailuresExport,
    "(name: str, fork: str, config: dict[str, Any] | None, agreed: bytes, path_slot: int, " ++
      "pubkey: bytes, version_header: str | None, data: bytes) -> list[str]",
    [`EthLib.Serialization.Ssz.Err], some "SszError"⟩,
  ⟨"consensus_builder_preferences_failures",
    `EthLib.Consensus.Exports.builderPreferencesFailuresExport,
    "(name: str, fork: str, config: dict[str, Any] | None, agreed: bytes, current_slot: int, " ++
      "state: bytes | None, pubkey: bytes, version_header: str | None, data: bytes) -> list[str]",
    [`EthLib.Serialization.Ssz.Err], some "SszError"⟩,
  ⟨"consensus_default_auth_data", `EthLib.Consensus.BuilderApi.defaultAuthData,
    "(url: str) -> bytes", [`EthLib.Consensus.BuilderApi.AuthDataError], some "ConsensusError"⟩,
  ⟨"consensus_relay_submission_bid", `EthLib.Consensus.Exports.relaySubmissionBidExport,
    "(name: str, fork: str, data: bytes, pubkey: bytes) -> bytes",
    [`EthLib.Serialization.Ssz.Err], some "SszError"⟩,
  ⟨"consensus_relay_verify_bid_value", `EthLib.Consensus.Exports.relayVerifyBidValueExport,
    "(name: str, fork: str, payload: bytes, fee_recipient: bytes, bid_value: int, " ++
      "balance_difference: int) -> bool",
    [`EthLib.Serialization.Ssz.Err], some "SszError"⟩,
  ⟨"consensus_relay_validators", `EthLib.Consensus.Exports.relayValidatorsExport,
    "(name: str, fork: str, state: bytes, registry: list[bytes]) -> list[dict[str, Any]]",
    [`EthLib.Serialization.Ssz.Err], some "SszError"⟩,
  ⟨"consensus_relay_validator_registration",
    `EthLib.Consensus.Exports.relayValidatorRegistrationExport,
    "(registrations: list[bytes], pubkey: str | None) -> tuple[int, dict[str, Any]] | None",
    [`EthLib.Serialization.Ssz.Err], some "SszError"⟩,
  ⟨"consensus_relay_delivered_payload", `EthLib.Consensus.Exports.relayDeliveredPayloadExport,
    "(document: dict[str, Any]) -> dict[str, Any]",
    [`EthLib.Serialization.Ssz.Err], some "SszError"⟩,
  ⟨"consensus_relay_received_bid", `EthLib.Consensus.Exports.relayReceivedBidExport,
    "(document: dict[str, Any]) -> dict[str, Any]",
    [`EthLib.Serialization.Ssz.Err], some "SszError"⟩,
  ⟨"consensus_relay_delivered_keeps", `EthLib.Consensus.Exports.relayDeliveredKeepsExport,
    "(document: dict[str, Any], slot: int | None, block_hash: bytes | None, " ++
      "block_number: int | None, proposer_pubkey: bytes | None, " ++
      "builder_pubkey: bytes | None) -> bool",
    [`EthLib.Serialization.Ssz.Err], some "SszError"⟩,
  ⟨"consensus_relay_received_keeps", `EthLib.Consensus.Exports.relayReceivedKeepsExport,
    "(document: dict[str, Any], slot: int | None, block_hash: bytes | None, " ++
      "block_number: int | None, builder_pubkey: bytes | None) -> bool",
    [`EthLib.Serialization.Ssz.Err], some "SszError"⟩,
  ⟨"consensus_relay_sort_delivered", `EthLib.Consensus.Exports.relaySortDeliveredExport,
    "(order: str, documents: list[dict[str, Any]]) -> list[dict[str, Any]]",
    [`EthLib.Serialization.Ssz.Err], some "SszError"⟩,
  ⟨"consensus_builder_bid_value", `EthLib.Consensus.Exports.builderBidValueExport,
    "(value: int, execution_payment: int, max_execution_payment: int) -> int",
    [], some "ConsensusError"⟩,
  ⟨"consensus_consensus_version", `EthLib.Consensus.Exports.consensusVersionExport,
    "(fork: str) -> str | None", [], some "ConsensusError"⟩,
  ⟨"consensus_consensus_version_fork", `EthLib.Consensus.Exports.consensusVersionForkExport,
    "(name: str) -> str", [], some "ConsensusError"⟩,
  ⟨"consensus_merkle_proof", `EthLib.Consensus.Exports.merkleProofExport,
    "(name: str, fork: str, type: str, data: bytes, gindex: int) -> tuple[bytes, list[bytes]]",
    [`EthLib.Serialization.Ssz.Err], some "SszError"⟩,
  ⟨"consensus_upgrade_operation", `EthLib.Consensus.Exports.upgradeOperationExport,
    "(name: str, type: str, data: bytes) -> tuple[bytes, bytes]",
    [`EthLib.Serialization.Ssz.Err], some "SszError"⟩,
  ⟨"consensus_verify_blob_sidecar_inclusion_proof",
    `EthLib.Consensus.Exports.verifyBlobSidecarInclusionProofExport,
    "(name: str, fork: str, data: bytes) -> bool",
    [`EthLib.Serialization.Ssz.Err], some "SszError"⟩,
  ⟨"consensus_process_operation", `EthLib.Consensus.Exports.processOperationExport,
    "(name: str, fork: str, handler: str, pre: bytes, operation: bytes, " ++
      "config: dict[str, Any] | None, verify: bool, execution_valid: bool) -> bytes",
    [`EthLib.Consensus.TransitionError], some "TransitionError"⟩,
  ⟨"consensus_process_epoch", `EthLib.Consensus.Exports.processEpochExport,
    "(name: str, fork: str, handler: str, pre: bytes, config: dict[str, Any] | None) -> bytes",
    [`EthLib.Consensus.TransitionError], some "TransitionError"⟩,
  ⟨"consensus_rewards_deltas", `EthLib.Consensus.Exports.rewardsDeltasExport,
    "(name: str, fork: str, component: str, pre: bytes, config: dict[str, Any] | None) -> bytes",
    [`EthLib.Consensus.TransitionError], some "TransitionError"⟩,
  ⟨"consensus_rewards_deltas_batch", `EthLib.Consensus.Exports.rewardsDeltasBatchExport,
    "(name: str, fork: str, components: list[str], pre: bytes, " ++
      "config: dict[str, Any] | None) -> list[bytes]",
    [`EthLib.Consensus.TransitionError], some "TransitionError"⟩,
  ⟨"consensus_process_slots", `EthLib.Consensus.Exports.processSlotsExport,
    "(name: str, fork: str, pre: bytes, config: dict[str, Any] | None, slots: int) -> bytes",
    [`EthLib.Consensus.TransitionError], some "TransitionError"⟩,
  ⟨"consensus_state_transition", `EthLib.Consensus.Exports.stateTransitionExport,
    "(name: str, fork: str, pre: bytes, block: bytes, config: dict[str, Any] | None, " ++
      "verify: bool) -> bytes",
    [`EthLib.Consensus.TransitionError], some "TransitionError"⟩,
  ⟨"consensus_state_transition_across",
    `EthLib.Consensus.Exports.stateTransitionAcrossExport,
    "(name: str, fork: str, pre: bytes, block_fork: str, block: bytes, " ++
      "config: dict[str, Any] | None, verify: bool) -> bytes",
    [`EthLib.Consensus.TransitionError], some "TransitionError"⟩,
  ⟨"consensus_state_transitions", `EthLib.Consensus.Exports.stateTransitionsExport,
    "(name: str, fork: str, pre: bytes, blocks: list[bytes], config: dict[str, Any] | None, " ++
      "verify: bool) -> bytes",
    [`EthLib.Consensus.TransitionError], some "TransitionError"⟩,
  ⟨"consensus_state_transitions_across",
    `EthLib.Consensus.Exports.stateTransitionsAcrossExport,
    "(name: str, fork: str, pre: bytes, block_forks: list[str], blocks: list[bytes], " ++
      "config: dict[str, Any] | None, verify: bool) -> bytes",
    [`EthLib.Consensus.TransitionError], some "TransitionError"⟩,
  ⟨"consensus_initialize_genesis", `EthLib.Consensus.Exports.initializeGenesisExport,
    "(name: str, fork: str, eth1_block_hash: bytes, deposits: list[bytes], " ++
      "config: dict[str, Any] | None, eth1_timestamp: int, verify: bool) -> bytes",
    [`EthLib.Consensus.TransitionError], some "TransitionError"⟩,
  ⟨"consensus_is_valid_genesis_state", `EthLib.Consensus.Exports.isValidGenesisStateExport,
    "(name: str, fork: str, state: bytes, config: dict[str, Any] | None) -> bool",
    [], some "TransitionError"⟩,
  ⟨"consensus_deposit_tree_new", `EthLib.Consensus.Exports.depositTreeNewExport,
    "() -> DepositTree", [], some "DepositTreeError"⟩,
  ⟨"consensus_deposit_tree_push_leaf", `EthLib.Consensus.Exports.depositTreePushLeafExport,
    "(tree: DepositTree, leaf: bytes) -> DepositTree",
    [`EthLib.Consensus.DepositTreeError], some "DepositTreeError"⟩,
  ⟨"consensus_deposit_tree_push_leaves", `EthLib.Consensus.Exports.depositTreePushLeavesExport,
    "(tree: DepositTree, leaves: list[bytes]) -> DepositTree",
    [`EthLib.Consensus.DepositTreeError], some "DepositTreeError"⟩,
  ⟨"consensus_deposit_tree_get_root", `EthLib.Consensus.Exports.depositTreeGetRootExport,
    "(tree: DepositTree) -> bytes", [`EthLib.Consensus.DepositTreeError],
    some "DepositTreeError"⟩,
  ⟨"consensus_deposit_tree_finalize", `EthLib.Consensus.Exports.depositTreeFinalizeExport,
    "(tree: DepositTree, eth1_data: Eth1Data, " ++
      "execution_block_height: int) -> DepositTree",
    [`EthLib.Consensus.DepositTreeError], some "DepositTreeError"⟩,
  ⟨"consensus_deposit_tree_get_proof", `EthLib.Consensus.Exports.depositTreeGetProofExport,
    "(tree: DepositTree, index: int) -> tuple[bytes, list[bytes]]",
    [`EthLib.Consensus.DepositTreeError], some "DepositTreeError"⟩,
  ⟨"consensus_deposit_tree_get_snapshot", `EthLib.Consensus.Exports.depositTreeGetSnapshotExport,
    "(tree: DepositTree) -> DepositTreeSnapshot",
    [`EthLib.Consensus.DepositTreeError], some "DepositTreeError"⟩,
  ⟨"consensus_deposit_tree_from_snapshot", `EthLib.Consensus.Exports.depositTreeFromSnapshotExport,
    "(snapshot: DepositTreeSnapshot) -> DepositTree",
    [`EthLib.Consensus.DepositTreeError], some "DepositTreeError"⟩,
  ⟨"consensus_deposit_tree_snapshot_calculate_root",
    `EthLib.Consensus.Exports.depositTreeSnapshotCalculateRootExport,
    "(snapshot: DepositTreeSnapshot) -> bytes",
    [`EthLib.Consensus.DepositTreeError], some "DepositTreeError"⟩,
  ⟨"consensus_compute_weak_subjectivity_period",
    `EthLib.Consensus.Exports.computeWeakSubjectivityPeriodExport,
    "(name: str, fork: str, state: bytes, config: dict[str, Any] | None) -> int",
    [`EthLib.Consensus.WeakSubjectivityError], some "WeakSubjectivityError"⟩,
  ⟨"consensus_is_within_weak_subjectivity_period",
    `EthLib.Consensus.Exports.isWithinWeakSubjectivityPeriodExport,
    "(name: str, fork: str, state: bytes, checkpoint: bytes, config: dict[str, Any] | None, " ++
      "genesis_time_ms: int, time_ms: int) -> bool",
    [`EthLib.Consensus.WeakSubjectivityError], some "WeakSubjectivityError"⟩,
  ⟨"consensus_get_committee_assignment",
    `EthLib.Consensus.Exports.getCommitteeAssignmentExport,
    "(name: str, fork: str, state: bytes, config: dict[str, Any] | None, epoch: int, " ++
      "validator_index: int) -> tuple[list[int], int, int] | None",
    [`EthLib.Consensus.ValidatorDutyError], some "ValidatorDutyError"⟩,
  ⟨"consensus_is_proposer", `EthLib.Consensus.Exports.isProposerExport,
    "(name: str, fork: str, state: bytes, config: dict[str, Any] | None, " ++
      "validator_index: int) -> bool",
    [`EthLib.Consensus.ValidatorDutyError], some "ValidatorDutyError"⟩,
  ⟨"consensus_is_assigned_to_sync_committee",
    `EthLib.Consensus.Exports.isAssignedToSyncCommitteeExport,
    "(name: str, fork: str, state: bytes, config: dict[str, Any] | None, epoch: int, " ++
      "validator_index: int) -> bool",
    [`EthLib.Consensus.ValidatorDutyError], some "ValidatorDutyError"⟩,
  ⟨"consensus_compute_subnets_for_sync_committee",
    `EthLib.Consensus.Exports.computeSubnetsForSyncCommitteeExport,
    "(name: str, fork: str, state: bytes, config: dict[str, Any] | None, slot: int, " ++
      "validator_index: int) -> list[int]",
    [`EthLib.Consensus.ValidatorDutyError], some "ValidatorDutyError"⟩,
  ⟨"consensus_get_ptc_assignment", `EthLib.Consensus.Exports.getPtcAssignmentExport,
    "(name: str, fork: str, state: bytes, config: dict[str, Any] | None, epoch: int, " ++
      "validator_index: int) -> int | None",
    [`EthLib.Consensus.ValidatorDutyError], some "ValidatorDutyError"⟩,
  ⟨"consensus_get_upcoming_proposal_slots",
    `EthLib.Consensus.Exports.getUpcomingProposalSlotsExport,
    "(name: str, fork: str, state: bytes, config: dict[str, Any] | None, " ++
      "validator_index: int) -> list[int]",
    [`EthLib.Consensus.ValidatorDutyError], some "ValidatorDutyError"⟩,
  ⟨"consensus_get_validator_signature",
    `EthLib.Consensus.Exports.getValidatorSignatureExport,
    "(name: str, fork: str, state: bytes, config: dict[str, Any] | None, duty: str, " ++
      "object: bytes, secret_key: bytes) -> bytes",
    [`EthLib.Consensus.ValidatorDutyError], some "ValidatorDutyError"⟩,
  ⟨"consensus_get_attestation_data", `EthLib.Consensus.Exports.getAttestationDataExport,
    "(name: str, fork: str, state: bytes, head_root: bytes, head_slot: int, " ++
      "committee_index: int, payload_status: int) -> bytes",
    [`EthLib.Consensus.ValidatorDutyError], some "ValidatorDutyError"⟩,
  ⟨"consensus_get_aggregate_signature",
    `EthLib.Consensus.Exports.getAggregateSignatureExport,
    "(name: str, fork: str, attestations: list[bytes]) -> bytes | None",
    [`EthLib.Consensus.ValidatorDutyError], some "ValidatorDutyError"⟩,
  ⟨"consensus_construct_attestation", `EthLib.Consensus.Exports.constructAttestationExport,
    "(name: str, fork: str, state: bytes, config: dict[str, Any] | None, data: bytes, " ++
      "validator_index: int, secret_key: bytes) -> bytes",
    [`EthLib.Consensus.ValidatorDutyError], some "ValidatorDutyError"⟩,
  ⟨"consensus_construct_single_attestation",
    `EthLib.Consensus.Exports.constructSingleAttestationExport,
    "(name: str, fork: str, state: bytes, config: dict[str, Any] | None, data: bytes, " ++
      "committee_index: int, validator_index: int, secret_key: bytes) -> bytes",
    [`EthLib.Consensus.ValidatorDutyError], some "ValidatorDutyError"⟩,
  ⟨"consensus_construct_aggregate", `EthLib.Consensus.Exports.constructAggregateExport,
    "(name: str, fork: str, state: bytes, data: bytes, attestations: Sequence[bytes]) -> bytes",
    [`EthLib.Consensus.ValidatorDutyError], some "ValidatorDutyError"⟩,
  ⟨"consensus_construct_aggregate_of_single_attestations",
    `EthLib.Consensus.Exports.constructAggregateOfSingleAttestationsExport,
    "(name: str, fork: str, state: bytes, data: bytes, committee_index: int, " ++
      "singles: Sequence[bytes]) -> bytes",
    [`EthLib.Consensus.ValidatorDutyError], some "ValidatorDutyError"⟩,
  ⟨"consensus_construct_sync_committee_contribution",
    `EthLib.Consensus.Exports.constructSyncCommitteeContributionExport,
    "(name: str, fork: str, state: bytes, committee: bytes, block_root: bytes, " ++
      "subcommittee_index: int, messages: Sequence[bytes]) -> bytes",
    [`EthLib.Consensus.ValidatorDutyError], some "ValidatorDutyError"⟩,
  ⟨"consensus_read_slashing_interchange",
    `EthLib.Consensus.Exports.readSlashingInterchangeExport, "(text: bytes) -> bytes",
    [`EthLib.Consensus.SlashingProtectionError], some "SlashingProtectionError"⟩,
  ⟨"consensus_import_slashing_interchange",
    `EthLib.Consensus.Exports.importSlashingInterchangeExport,
    "(held: bytes, file: bytes) -> bytes",
    [`EthLib.Consensus.SlashingProtectionError], some "SlashingProtectionError"⟩,
  ⟨"consensus_read_signing_request", `EthLib.Consensus.Exports.readSigningRequestExport,
    "(name: str, document: object) -> Any",
    [`EthLib.Consensus.RemoteSigningApi.RequestError], some "RemoteSigningError"⟩,
  ⟨"consensus_signing_request_root", `EthLib.Consensus.Exports.signingRequestRootExport,
    "(name: str, config: str, document: object) -> bytes",
    [`EthLib.Consensus.RemoteSigningApi.RequestError], some "RemoteSigningError"⟩,
  ⟨"consensus_remote_signer_sign", `EthLib.Consensus.Exports.remoteSignerSignExport,
    "(name: str, config: str, keys: list[bytes], protection: bytes, identifier: str, " ++
      "document: object) -> tuple[int, bytes | None, bytes]",
    [], some "RemoteSigningError"⟩,
  ⟨"consensus_remote_signer_public_keys", `EthLib.Consensus.Exports.remoteSignerPublicKeysExport,
    "(keys: list[bytes]) -> list[str]", [], some "RemoteSigningError"⟩,
  ⟨"consensus_check_block_signing", `EthLib.Consensus.Exports.checkBlockSigningExport,
    "(interchange: bytes, pubkey: bytes, slot: int, signing_root: bytes) -> bool",
    [`EthLib.Consensus.SlashingProtectionError], some "SlashingProtectionError"⟩,
  ⟨"consensus_check_attestation_signing",
    `EthLib.Consensus.Exports.checkAttestationSigningExport,
    "(interchange: bytes, pubkey: bytes, source_epoch: int, target_epoch: int, " ++
      "signing_root: bytes) -> bool",
    [`EthLib.Consensus.SlashingProtectionError], some "SlashingProtectionError"⟩,
  ⟨"consensus_record_block_signing", `EthLib.Consensus.Exports.recordBlockSigningExport,
    "(interchange: bytes, pubkey: bytes, slot: int, signing_root: bytes) -> bytes",
    [`EthLib.Consensus.SlashingProtectionError], some "SlashingProtectionError"⟩,
  ⟨"consensus_record_attestation_signing",
    `EthLib.Consensus.Exports.recordAttestationSigningExport,
    "(interchange: bytes, pubkey: bytes, source_epoch: int, target_epoch: int, " ++
      "signing_root: bytes) -> bytes",
    [`EthLib.Consensus.SlashingProtectionError], some "SlashingProtectionError"⟩,
  ⟨"consensus_keymanager_json", `EthLib.Consensus.Exports.keymanagerJsonExport,
    "(schema: str, document: object) -> Any",
    [`EthLib.Consensus.KeymanagerApi.KeymanagerError], some "KeymanagerError"⟩,
  ⟨"consensus_keymanager_run", `EthLib.Consensus.Exports.keymanagerRunExport,
    "(memory: int, work: int, fee_recipient: bytes, gas_limit: int, graffiti: str, " ++
      "protection: str, chain: tuple[str, str, str, bytes] | None, " ++
      "calls: list[tuple[str, str, Any]], builder: dict[str, Any]) -> " ++
      "tuple[list[tuple[int, Any]], dict[str, Any]]",
    [`EthLib.Consensus.KeymanagerApi.KeymanagerError], some "KeymanagerError"⟩,
  ⟨"consensus_is_execution_block", `EthLib.Consensus.Exports.isExecutionBlockExport,
    "(name: str, fork: str, block: bytes) -> bool",
    [`EthLib.Consensus.ForkChoiceError], some "ForkChoiceError"⟩,
  ⟨"consensus_is_optimistic_candidate_block",
    `EthLib.Consensus.Exports.isOptimisticCandidateBlockExport,
    "(name: str, fork: str, blocks: Sequence[bytes], current_slot: int, safe_slots: int, " ++
      "block: bytes) -> bool",
    [`EthLib.Consensus.ForkChoiceError], some "ForkChoiceError"⟩,
  ⟨"consensus_latest_verified_ancestor",
    `EthLib.Consensus.Exports.latestVerifiedAncestorExport,
    "(name: str, fork: str, blocks: list[bytes], optimistic_roots: list[bytes], " ++
      "root: bytes, payload_status: int) -> tuple[bytes, int]",
    [`EthLib.Consensus.ForkChoiceError], some "ForkChoiceError"⟩,
  ⟨"consensus_on_valid_payload", `EthLib.Consensus.Exports.onValidPayloadExport,
    "(name: str, fork: str, blocks: list[bytes], optimistic_roots: list[bytes], " ++
      "root: bytes) -> list[bytes]",
    [`EthLib.Consensus.ForkChoiceError], some "ForkChoiceError"⟩,
  ⟨"consensus_on_invalidated_payload", `EthLib.Consensus.Exports.onInvalidatedPayloadExport,
    "(name: str, fork: str, blocks: list[bytes], optimistic_roots: list[bytes], " ++
      "first: bytes) -> list[bytes]",
    [`EthLib.Consensus.ForkChoiceError], some "ForkChoiceError"⟩,
  ⟨"consensus_is_optimistic_node", `EthLib.Consensus.Exports.isOptimisticNodeExport,
    "(name: str, fork: str, anchor_state: bytes, anchor_block: bytes, " ++
      "steps: list[ForkChoiceStep], verify: bool, config: dict[str, Any] | None, " ++
      "optimistic_roots: list[bytes], head: bytes, head_payload_status: int) -> bool",
    [`EthLib.Consensus.ForkChoiceError], some "ForkChoiceError"⟩,
  ⟨"consensus_is_optimistic_restricted_domain",
    `EthLib.Consensus.Exports.isOptimisticRestrictedDomainExport,
    "(domain_type: bytes) -> bool", [], some "ForkChoiceError"⟩,
  ⟨"consensus_get_eth1_vote", `EthLib.Consensus.Exports.getEth1VoteExport,
    "(name: str, fork: str, state: bytes, config: dict[str, Any] | None, " ++
      "chain: list[tuple[int, bytes]]) -> bytes",
    [`EthLib.Consensus.ProposerError], some "ProposerError"⟩,
  ⟨"consensus_get_eth1_pending_deposit_count",
    `EthLib.Consensus.Exports.getEth1PendingDepositCountExport,
    "(name: str, fork: str, state: bytes) -> int",
    [`EthLib.Consensus.ProposerError], some "ProposerError"⟩,
  ⟨"consensus_compute_new_state_root", `EthLib.Consensus.Exports.computeNewStateRootExport,
    "(name: str, fork: str, state: bytes, block: bytes, config: dict[str, Any] | None, " ++
      "verify: bool) -> bytes",
    [`EthLib.Consensus.ProposerError], some "ProposerError"⟩,
  ⟨"consensus_compute_on_chain_aggregate",
    `EthLib.Consensus.Exports.computeOnChainAggregateExport,
    "(name: str, fork: str, aggregates: list[bytes]) -> bytes | None",
    [`EthLib.Consensus.ProposerError], some "ProposerError"⟩,
  ⟨"consensus_process_sync_committee_contributions",
    `EthLib.Consensus.Exports.processSyncCommitteeContributionsExport,
    "(name: str, fork: str, contributions: Sequence[bytes]) -> bytes",
    [`EthLib.Consensus.ProposerError], some "ProposerError"⟩,
  ⟨"consensus_get_execution_requests", `EthLib.Consensus.Exports.getExecutionRequestsExport,
    "(name: str, fork: str, requests: Sequence[bytes]) -> bytes",
    [`EthLib.Consensus.ProposerError], some "ProposerError"⟩,
  ⟨"consensus_get_execution_payload_bid", `EthLib.Consensus.Exports.getExecutionPayloadBidExport,
    "(name: str, fork: str, state: bytes, payload: bytes, requests: bytes, " ++
      "commitments: bytes, fee_recipient: bytes, slot: int, " ++
      "builder_index: int, value: int) -> bytes",
    [`EthLib.Serialization.Ssz.Err], some "SszError"⟩,
  ⟨"consensus_get_self_built_execution_payload_bid",
    `EthLib.Consensus.Exports.getSelfBuiltExecutionPayloadBidExport,
    "(name: str, fork: str, state: bytes, payload: bytes, requests: bytes, " ++
      "commitments: bytes, fee_recipient: bytes) -> bytes",
    [`EthLib.Serialization.Ssz.Err], some "SszError"⟩,
  ⟨"consensus_get_execution_payload_envelope",
    `EthLib.Consensus.Exports.getExecutionPayloadEnvelopeExport,
    "(name: str, fork: str, block: bytes, payload: bytes, requests: bytes) -> bytes",
    [`EthLib.Serialization.Ssz.Err], some "SszError"⟩,
  ⟨"consensus_get_validators_custody_requirement",
    `EthLib.Consensus.Exports.getValidatorsCustodyRequirementExport,
    "(name: str, fork: str, state: bytes, config: dict[str, Any] | None, " ++
      "validator_indices: list[int]) " ++
      "-> int",
    [`EthLib.Consensus.ProposerError], some "ProposerError"⟩,
  ⟨"consensus_upgrade_state", `EthLib.Consensus.Exports.upgradeStateExport,
    "(name: str, fork: str, pre: bytes, config: dict[str, Any] | None, verify: bool) -> bytes",
    [`EthLib.Consensus.TransitionError], some "TransitionError"⟩,
  ⟨"consensus_fork_choice", `EthLib.Consensus.Exports.forkChoiceExport,
    "(name: str, fork: str, anchor_state: bytes, anchor_block: bytes, " ++
      "steps: list[ForkChoiceStep], verify: bool, config: dict[str, Any] | None) " ++
      "-> list[list[StepRead | ForkChoiceError | None]]",
    [`EthLib.Consensus.ForkChoiceError], some "ForkChoiceError"⟩,
  ⟨"consensus_fork_choice_with_sampling", `EthLib.Consensus.Exports.forkChoiceWithSamplingExport,
    "(node_id: int, custody_group_count: int, name: str, fork: str, anchor_state: bytes, " ++
      "anchor_block: bytes, steps: list[ForkChoiceStep], verify: bool, config: dict[str, Any] " ++
      "| None) -> list[list[StepRead | ForkChoiceError | None]]",
    [`EthLib.Consensus.ForkChoiceError], some "ForkChoiceError"⟩,
  ⟨"consensus_gossip_validation", `EthLib.Engine.Exports.gossipValidationExport,
    "(name: str, fork: str, anchor_state: bytes, anchor_block: bytes, " ++
      "blocks: list[tuple[int, int | None, bytes] | " ++
      "tuple[int, int | None, bytes, bytes | None] | " ++
      "tuple[int, int | None, bytes, bytes | None, bool]], " ++
      "finalized: tuple[int, bytes] | None, topic: str, " ++
      "messages: list[tuple[int, int, bytes] | tuple[int, int, bytes, str]], " ++
      "config: dict[str, Any] | None, verify: bool) -> list[tuple[str, str | None]]",
    [`EthLib.Consensus.ForkChoiceError], some "ForkChoiceError"⟩,
  ⟨"consensus_api_post", `EthLib.Engine.Exports.apiPostExport,
    "(name: str, fork: str, anchor_state: bytes, anchor_block: bytes, " ++
      "blocks: list[tuple[int, int | None, bytes] | " ++
      "tuple[int, int | None, bytes, bytes | None] | " ++
      "tuple[int, int | None, bytes, bytes | None, bool]], " ++
      "finalized: tuple[int, bytes] | None, " ++
      "requests: list[tuple[int, str, list[bytes]] | " ++
      "tuple[int, str, list[bytes], str | None]], " ++
      "config: dict[str, Any] | None, verify: bool) -> " ++
      "list[tuple[int, list[tuple[int, str]], list[tuple[str, str]]]]",
    [`EthLib.Consensus.ForkChoiceError], some "ForkChoiceError"⟩,
  ⟨"consensus_api_gossip_event", `EthLib.Consensus.Exports.apiGossipEventExport,
    "(name: str, fork: str, topic: str, data: bytes) -> tuple[str, str] | None",
    [`EthLib.Consensus.ForkChoiceError], some "ForkChoiceError"⟩,
  ⟨"consensus_light_client_sync", `EthLib.Consensus.Exports.lightClientSyncExport,
    "(name: str, fork: str, bootstrap_fork: str, config: dict[str, Any] | None, " ++
      "trusted: bytes, genesis_validators_root: bytes, bootstrap: bytes, " ++
      "steps: list[tuple[str, str, int, bytes] | tuple[str, int] | tuple[str, str]]) " ++
      "-> list[tuple[SyncHeader, SyncHeader]]",
    [`EthLib.Consensus.LightClientError], some "LightClientError"⟩,
  ⟨"consensus_block_to_light_client_header",
    `EthLib.Consensus.Exports.blockToLightClientHeaderExport,
    "(name: str, fork: str, config: dict[str, Any] | None, block: bytes) -> tuple[bytes, bytes]",
    [`EthLib.Consensus.LightClientError], some "LightClientError"⟩,
  ⟨"consensus_light_client_update_proofs", `EthLib.Consensus.Exports.lightClientUpdateProofsExport,
    "(name: str, fork: str, type: str, config: dict[str, Any] | None, data: bytes) -> bool",
    [`EthLib.Consensus.LightClientError], some "LightClientError"⟩,
  ⟨"consensus_is_better_update", `EthLib.Consensus.Exports.isBetterUpdateExport,
    "(name: str, fork: str, old_fork: str, config: dict[str, Any] | None, new_update: bytes, " ++
      "old_update: bytes) -> bool",
    [`EthLib.Consensus.LightClientError], some "LightClientError"⟩,
  ⟨"consensus_genesis_block", `EthLib.Consensus.Exports.genesisBlockExport,
    "(name: str, fork: str, state: bytes) -> bytes",
    [`EthLib.Consensus.LightClientError], some "LightClientError"⟩,
  ⟨"consensus_create_light_client_bootstrap",
    `EthLib.Consensus.Exports.createLightClientBootstrapExport,
    "(name: str, fork: str, config: dict[str, Any] | None, state: bytes, block: bytes) -> bytes",
    [`EthLib.Consensus.LightClientError], some "LightClientError"⟩,
  ⟨"consensus_create_light_client_update", `EthLib.Consensus.Exports.createLightClientUpdateExport,
    "(name: str, fork: str, attested_fork: str, finalized_fork: str, type: str, " ++
      "config: dict[str, Any] | None, state: bytes, block: bytes, attested_state: bytes, " ++
      "attested_block: bytes, finalized_block: bytes | None) -> bytes",
    [`EthLib.Consensus.LightClientError], some "LightClientError"⟩,
  ⟨"consensus_light_client_update_as", `EthLib.Consensus.Exports.lightClientUpdateAsExport,
    "(name: str, fork: str, type: UpdateType, data: bytes) -> bytes",
    [`EthLib.Consensus.LightClientError], some "LightClientError"⟩,
  ⟨"consensus_light_client_gossip_full_node",
    `EthLib.Consensus.Exports.lightClientGossipFullNodeExport,
    "(name: str, fork: str, config: dict[str, Any] | None, genesis_time_ms: int, " ++
      "messages: list[tuple[str, int, bytes, bytes | None]]) -> list[GossipOutcome]",
    [`EthLib.Consensus.LightClientError], some "LightClientError"⟩,
  ⟨"consensus_light_client_gossip_light_client",
    `EthLib.Consensus.Exports.lightClientGossipLightClientExport,
    "(name: str, fork: str, config: dict[str, Any] | None, genesis_time_ms: int, " ++
      "trusted: bytes, genesis_validators_root: bytes, bootstrap: bytes, verify: bool, " ++
      "messages: list[tuple[str, int, bytes]]) -> list[GossipOutcome]",
    [`EthLib.Consensus.LightClientError], some "LightClientError"⟩,
  ⟨"consensus_compute_fork_digest", `EthLib.Consensus.Exports.computeForkDigestExport,
    "(name: str, config: dict[str, Any] | None, genesis_validators_root: bytes, " ++
      "epoch: int) -> bytes",
    [`EthLib.Serialization.Ssz.Err], some "SszError"⟩,
  ⟨"consensus_enr_fork_id", `EthLib.Consensus.Exports.enrForkIdExport,
    "(name: str, config: dict[str, Any] | None, genesis_validators_root: bytes, " ++
      "epoch: int) -> tuple[bytes, bytes, int]",
    [`EthLib.Serialization.Ssz.Err], some "SszError"⟩,
  ⟨"consensus_next_fork_digest", `EthLib.Consensus.Exports.nextForkDigestExport,
    "(name: str, config: dict[str, Any] | None, genesis_validators_root: bytes, " ++
      "epoch: int) -> bytes",
    [`EthLib.Serialization.Ssz.Err], some "SszError"⟩,
  ⟨"consensus_bootnode_fork_id", `EthLib.Consensus.Exports.bootnodeForkIdExport,
    "(name: str, config: dict[str, Any] | None) -> tuple[bytes, bytes, int]",
    [`EthLib.Serialization.Ssz.Err], some "SszError"⟩,
  ⟨"consensus_enr_record", `EthLib.Consensus.Exports.consensusRecordExport,
    "(name: str, config: dict[str, Any] | None, genesis_validators_root: bytes, epoch: int, " ++
      "secret_key: bytes, seq: int, attnets: bytes, syncnets: bytes, cgc: int) -> bytes",
    [`EthLib.Serialization.Ssz.Err], some "SszError"⟩,
  ⟨"consensus_digest_epochs", `EthLib.Consensus.Exports.digestEpochsExport,
    "(name: str, config: dict[str, Any] | None) -> list[int]", [], some "ConsensusError"⟩,
  ⟨"consensus_fork_of_digest", `EthLib.Consensus.Exports.forkOfDigestExport,
    "(name: str, config: dict[str, Any] | None, genesis_validators_root: bytes, " ++
      "digest: bytes) -> tuple[int, str] | None", [], some "ConsensusError"⟩,
  ⟨"consensus_digests_identify", `EthLib.Consensus.Exports.digestsIdentifyExport,
    "(name: str, config: dict[str, Any] | None, genesis_validators_root: bytes) -> bool",
    [], some "ConsensusError"⟩,
  ⟨"consensus_verify_data_column_sidecar",
    `EthLib.Consensus.Exports.verifyDataColumnSidecarExport,
    "(name: str, fork: str, data: bytes, block: bytes, config: dict[str, Any] | None) " ++
      "-> bool",
    [`EthLib.Serialization.Ssz.Err], some "SszError"⟩,
  ⟨"consensus_verify_data_column_sidecar_inclusion_proof",
    `EthLib.Consensus.Exports.verifyDataColumnSidecarInclusionProofExport,
    "(name: str, fork: str, data: bytes) -> bool",
    [`EthLib.Serialization.Ssz.Err], some "SszError"⟩,
  ⟨"consensus_verify_data_column_sidecar_kzg_proofs",
    `EthLib.Consensus.Exports.verifyDataColumnSidecarKzgProofsExport,
    "(name: str, fork: str, data: bytes, block: bytes) -> bool",
    [`EthLib.Cryptography.Kzg.KzgError], some "KzgError"⟩,
  ⟨"consensus_verify_partial_data_column_header_inclusion_proof",
    `EthLib.Consensus.Exports.verifyPartialDataColumnHeaderInclusionProofExport,
    "(name: str, fork: str, data: bytes) -> bool",
    [`EthLib.Serialization.Ssz.Err], some "SszError"⟩,
  ⟨"consensus_verify_partial_data_column_sidecar_kzg_proofs",
    `EthLib.Consensus.Exports.verifyPartialDataColumnSidecarKzgProofsExport,
    "(name: str, fork: str, data: bytes, commitments: bytes, column_index: int) -> bool",
    [`EthLib.Cryptography.Kzg.KzgError], some "KzgError"⟩,
  ⟨"consensus_compute_matrix", `EthLib.Consensus.Exports.computeMatrixExport,
    "(blobs: list[bytes]) -> list[bytes]",
    [`EthLib.Cryptography.Kzg.KzgError], some "KzgError"⟩,
  ⟨"consensus_recover_matrix", `EthLib.Consensus.Exports.recoverMatrixExport,
    "(entries: list[bytes], blob_count: int) -> list[bytes]",
    [`EthLib.Cryptography.Kzg.KzgError], some "KzgError"⟩,
  ⟨"consensus_get_data_column_sidecars_from_block",
    `EthLib.Consensus.Exports.getDataColumnSidecarsFromBlockExport,
    "(name: str, fork: str, block: bytes, rows: list[tuple[list[bytes], list[bytes]]]) " ++
      "-> list[bytes]",
    [`EthLib.Serialization.Ssz.Err], some "SszError"⟩,
  ⟨"consensus_get_data_column_sidecars_from_column_sidecar",
    `EthLib.Consensus.Exports.getDataColumnSidecarsFromColumnSidecarExport,
    "(name: str, fork: str, sidecar: bytes, rows: list[tuple[list[bytes], list[bytes]]]) " ++
      "-> list[bytes]",
    [`EthLib.Serialization.Ssz.Err], some "SszError"⟩,
  ⟨"consensus_compute_shuffled_permutation",
    `EthLib.Consensus.Exports.computeShuffledPermutationExport,
    "(name: str, count: int, seed: bytes) -> list[int]",
    [`EthLib.Consensus.ShuffleError], some "ConsensusError"⟩,
  ⟨"consensus_compute_shuffled_index", `EthLib.Consensus.computeShuffledIndex,
    "(name: str, index: int, count: int, seed: bytes) -> int",
    [`EthLib.Consensus.ShuffleError], some "ConsensusError"⟩,
  ⟨"consensus_reqresp_protocol_ids", `EthLib.Consensus.protocolIds,
    "(fork: str) -> list[str]",
    [], some "ConsensusError"⟩,
  ⟨"consensus_reqresp_parse_protocol_id", `EthLib.Consensus.ProtocolId.parse?,
    "(text: str) -> tuple[str, int]",
    [], some "ConsensusError"⟩,
  ⟨"consensus_reqresp_may_open_stream", `EthLib.Consensus.mayOpenStream,
    "(open_streams: list[str], protocol: str) -> bool",
    [], some "ConsensusError"⟩,
  ⟨"consensus_reqresp_message", `EthLib.Consensus.Exports.reqRespMessageExport,
    "(name: str, fork: str, type: str, data: bytes) -> tuple[bytes, bytes]",
    [`EthLib.Serialization.Ssz.Err], some "SszError"⟩,
  ⟨"consensus_compute_min_epochs_for_block_requests",
    `EthLib.Consensus.Config.computeMinEpochsForBlockRequests,
    "(name: str, fork: str) -> int",
    [], some "ConsensusError"⟩,
  ⟨"consensus_gossip_topics", `EthLib.Consensus.Config.gossipTopics,
    "(name: str, fork: str) -> list[str]",
    [], some "ConsensusError"⟩,
  ⟨"consensus_reqresp_request_bounds", `EthLib.Consensus.Exports.reqRespRequestBoundsExport,
    "(name: str, fork: str, protocol: str) -> tuple[int, int]",
    [`EthLib.Consensus.BoundsError], some "ConsensusError"⟩,
  ⟨"consensus_reqresp_response_bounds", `EthLib.Consensus.Exports.reqRespResponseBoundsExport,
    "(name: str, chunk_fork: str, protocol: str) -> tuple[int, int]",
    [`EthLib.Consensus.BoundsError], some "ConsensusError"⟩,
  ⟨"consensus_reqresp_decode_chunk", `EthLib.Consensus.Exports.reqRespDecodeChunkExport,
    "(name: str, config: dict[str, Any] | None, genesis_validators_root: bytes, fork: str, " ++
      "protocol: str, data: bytes) -> tuple[str, int, bytes, bytes]",
    [`EthLib.Consensus.BoundsError, `EthLib.Networking.ReqResp.ReqRespError],
    some "ConsensusError"⟩,
  ⟨"consensus_reqresp_read_stream", `EthLib.Consensus.readResponseStreamAtFork,
    "(name: str, config: dict[str, Any] | None, genesis_validators_root: bytes, fork: str, " ++
      "protocol: str, max_chunks: int, data: bytes) -> " ++
      "tuple[list[tuple[str, int, bytes, bytes]], " ++
      "str | ConsensusError | tuple[int, bytes | ConsensusError]]",
    [`EthLib.Consensus.BoundsError, `EthLib.Networking.ReqResp.ReqRespError],
    some "ConsensusError"⟩,
  ⟨"consensus_reqresp_handle_request", `EthLib.Consensus.Exports.reqRespHandleRequestExport,
    "(name: str, fork: str, protocol: str, data: bytes) -> " ++
      "tuple[bytes | ConsensusError, tuple[int, bytes, bytes] | None]",
    [`EthLib.Consensus.BoundsError, `EthLib.Networking.ReqResp.ReqRespError,
      `EthLib.Consensus.RequestError], some "ConsensusError"⟩,
  ⟨"consensus_reqresp_response_valid", `EthLib.Consensus.Exports.reqRespResponseValidExport,
    "(name: str, config: dict[str, Any] | None, fork: str, protocol: str, request: bytes, " ++
      "items: list[tuple[int | bytes, ...]], genesis_validators_root: bytes | None) -> bool",
    [`EthLib.Consensus.BoundsError, `EthLib.Serialization.Ssz.Err], some "ConsensusError"⟩,
  ⟨"consensus_gossip_topic_bound", `EthLib.Consensus.Exports.gossipTopicBoundExport,
    "(name: str, fork: str, topic: str) -> int",
    [`EthLib.Consensus.BoundsError], some "ConsensusError"⟩,
  ⟨"consensus_gossip_decode_at_topic", `EthLib.Consensus.Exports.gossipDecodeAtTopicExport,
    "(name: str, config: dict[str, Any] | None, genesis_validators_root: bytes, " ++
      "topic: str, data: bytes) -> tuple[str, str, bytes]",
    [`EthLib.Networking.Gossip.TopicError, `EthLib.Consensus.BoundsError,
      `EthLib.Networking.Gossip.PayloadError], some "ConsensusError"⟩,
  ⟨"consensus_compute_subnet_for_attestation", `EthLib.Consensus.computeSubnetForAttestation,
    "(name: str, committees_per_slot: int, slot: int, committee_index: int) -> int",
    [`EthLib.Networking.Gossip.SubnetError], some "ConsensusError"⟩,
  ⟨"consensus_compute_subnet_for_blob_sidecar", `EthLib.Consensus.computeSubnetForBlobSidecar,
    "(name: str, fork: str, blob_index: int) -> int",
    [`EthLib.Networking.Gossip.SubnetError], some "ConsensusError"⟩,
  ⟨"consensus_compute_subnet_for_data_column_sidecar",
    `EthLib.Consensus.computeSubnetForDataColumnSidecar,
    "(name: str, column_index: int) -> int",
    [`EthLib.Networking.Gossip.SubnetError], some "ConsensusError"⟩,
  ⟨"consensus_compute_subscribed_subnets", `EthLib.Consensus.computeSubscribedSubnets,
    "(name: str, node_id: int, epoch: int) -> list[int]",
    [`EthLib.Networking.Gossip.SubnetError], some "ConsensusError"⟩,
  ⟨"reqresp_max_compressed_len", `EthLib.Networking.ReqResp.maxCompressedLen,
    "(n: int) -> int",
    [`EthLib.Networking.ReqResp.ReqRespError], some "ReqRespError"⟩,
  ⟨"reqresp_decode_payload", `EthLib.Networking.ReqResp.decodePayload,
    "(max_payload_size: int, type_min: int, type_bound: int, data: bytes) -> bytes",
    [`EthLib.Networking.ReqResp.ReqRespError], some "ReqRespError"⟩,
  ⟨"reqresp_decode_response_chunk", `EthLib.Networking.ReqResp.decodeResponseChunk,
    "(max_payload_size: int, context_bytes: int, type_min: int, type_bound: int, data: bytes) -> \
      tuple[int, bytes, bytes]",
    [`EthLib.Networking.ReqResp.ReqRespError], some "ReqRespError"⟩,
  ⟨"reqresp_read_response_stream", `EthLib.Networking.ReqResp.Exports.readResponseStreamExport,
    "(max_payload_size: int, context_bytes: int, type_min: int, type_bound: int, " ++
      "max_chunks: int, data: bytes) -> tuple[list[tuple[int, bytes, bytes]], " ++
      "str | ReqRespError | tuple[int, bytes | ReqRespError]]",
    [`EthLib.Networking.ReqResp.ReqRespError], some "ReqRespError"⟩,
  ⟨"reqresp_handle_request", `EthLib.Networking.ReqResp.Exports.handleRequestExport,
    "(max_payload_size: int, bounds: tuple[int, int] | None, data: bytes) -> " ++
      "tuple[bytes | ReqRespError, tuple[int, bytes, bytes] | None]",
    [`EthLib.Networking.ReqResp.ReqRespError], some "ReqRespError"⟩,
  ⟨"reqresp_encode_payload", `EthLib.Networking.ReqResp.encodePayload,
    "(ssz_bytes: bytes) -> bytes",
    [], none⟩,
  ⟨"reqresp_encode_response_chunk", `EthLib.Networking.ReqResp.Exports.encodeResponseChunkExport,
    "(code: int, context: bytes, payload: bytes) -> bytes",
    [], none⟩,
  ⟨"block_header_hash", `EthLib.Execution.Blocks.Exports.headerHashExport,
    "(fork: str, header: bytes) -> bytes",
    [`EthLib.Serialization.Rlp.RlpError], some "BlockError"⟩,
  ⟨"block_reencode", `EthLib.Execution.Blocks.Exports.reencodeExport,
    "(fork: str, block: bytes) -> bytes",
    [`EthLib.Serialization.Rlp.RlpError], some "BlockError"⟩,
  ⟨"pow_block_difficulty", `EthLib.Execution.Blocks.blockDifficulty,
    "(fork: str, number: int, timestamp: int, parent_timestamp: int, " ++
      "parent_difficulty: int, parent_ommers: int) -> int",
    [], some "BlockError"⟩,
  ⟨"pow_chain_forks", `EthLib.Execution.Blocks.Exports.chainForksExport,
    "(forks: list[tuple[str, int]]) -> bytes",
    [`EthLib.Serialization.Rlp.RlpError], some "BlockError"⟩,
  ⟨"pow_seal_hash", `EthLib.Execution.Blocks.Exports.sealHashExport,
    "(fork: str, header: bytes) -> bytes",
    [`EthLib.Serialization.Rlp.RlpError], some "BlockError"⟩,
  ⟨"pow_check", `EthLib.Execution.Blocks.checkProofOfWork,
    "(fork: str, header: bytes) -> bool",
    [`EthLib.Serialization.Rlp.RlpError, `EthLib.Execution.Blocks.PowError], some "BlockError"⟩,
  ⟨"pow_validate_ommers", `EthLib.Execution.Blocks.Exports.validateOmmersExport,
    "(forks: bytes, recent: bytes, block: bytes, check_seal: int) -> bool",
    [`EthLib.Serialization.Rlp.RlpError, `EthLib.Execution.Blocks.OmmerError], some "BlockError"⟩,
  ⟨"block_transactions_root", `EthLib.Execution.Blocks.Exports.transactionsRootExport,
    "(fork: str, block: bytes) -> bytes",
    [`EthLib.Serialization.Rlp.RlpError], some "BlockError"⟩,
  ⟨"block_withdrawals_root", `EthLib.Execution.Blocks.Exports.withdrawalsRootExport,
    "(fork: str, block: bytes) -> bytes",
    [`EthLib.Serialization.Rlp.RlpError], some "BlockError"⟩,
  ⟨"block_deposit_requests", `EthLib.Execution.Blocks.Exports.depositRequestsExport,
    "(deposit_contract: bytes, logs: bytes) -> bytes",
    [`EthLib.Serialization.Rlp.RlpError, `EthLib.Execution.Blocks.DepositError],
    some "BlockError"⟩,
  ⟨"block_requests_hash", `EthLib.Execution.Blocks.Exports.requestsHashExport,
    "(requests: bytes) -> bytes",
    [`EthLib.Serialization.Rlp.RlpError], some "BlockError"⟩,
  ⟨"block_access_list_hash", `EthLib.Execution.Blocks.Exports.blockAccessListHashExport,
    "(block_access_list: bytes) -> bytes",
    [`EthLib.Serialization.Rlp.RlpError], some "BlockError"⟩,
  ⟨"block_access_list_check", `EthLib.Execution.Blocks.Exports.blockAccessListCheckExport,
    "(fork: str, block_access_list: bytes, gas_limit: int) -> bool",
    [`EthLib.Serialization.Rlp.RlpError, `EthLib.Execution.Blocks.BlockAccessList.Error],
    some "BlockError"⟩,
  ⟨"block_validate_size", `EthLib.Execution.Blocks.Exports.validateSizeExport,
    "(fork: str, block: bytes) -> bool",
    [`EthLib.Serialization.Rlp.RlpError, `EthLib.Execution.Blocks.BlockError],
    some "BlockError"⟩,
  ⟨"fees_base_fee_per_gas", `EthLib.Execution.Fees.Exports.baseFeePerGasExport,
    "(parent_gas_limit: int, parent_gas_used: int, parent_base_fee_per_gas: int) -> int",
    [], some "FeesError"⟩,
  ⟨"fees_fake_exponential", `EthLib.Execution.Fees.Exports.fakeExponentialExport,
    "(factor: int, numerator: int, denominator: int) -> int",
    [], some "FeesError"⟩,
  ⟨"fees_base_fee_per_blob_gas", `EthLib.Execution.Fees.Exports.baseFeePerBlobGasExport,
    "(fork: str, excess_blob_gas: int) -> int",
    [], some "FeesError"⟩,
  ⟨"fees_blob_data_fee", `EthLib.Execution.Fees.Exports.blobDataFeeExport,
    "(fork: str, excess_blob_gas: int, transaction: bytes) -> int",
    [], some "FeesError"⟩,
  ⟨"fees_excess_blob_gas", `EthLib.Execution.Fees.Exports.excessBlobGasExport,
    "(fork: str, parent_excess_blob_gas: int, parent_blob_gas_used: int, " ++
      "parent_base_fee_per_gas: int) -> int",
    [], some "FeesError"⟩,
  ⟨"evm_word_op", `EthLib.Execution.Evm.Exports.wordOpExport,
    "(opcode: int, operands: list[int]) -> int",
    [], some "EvmError"⟩,
  ⟨"evm_immediate_depths", `EthLib.Execution.Evm.Exports.immediateDepthsExport,
    "(opcode: int, immediate: int) -> bytes",
    [], some "EvmError"⟩,
  ⟨"evm_memory_gas_cost", `EthLib.Execution.Evm.Exports.memoryGasCostExport,
    "(size: int) -> int",
    [], some "EvmError"⟩,
  ⟨"evm_extend_memory", `EthLib.Execution.Evm.Exports.extendMemoryExport,
    "(current_size: int, ranges: list[tuple[int, int]]) -> tuple[int, int]",
    [], some "EvmError"⟩,
  ⟨"evm_create_address", `EthLib.Execution.Evm.Exports.createAddressExport,
    "(sender: bytes, nonce: int) -> bytes",
    [`EthLib.Serialization.Rlp.RlpError, `EthLib.Execution.Evm.Exports.ArgumentError],
    some "EvmError"⟩,
  ⟨"evm_create2_address", `EthLib.Execution.Evm.Exports.create2AddressExport,
    "(sender: bytes, salt: bytes, init_code: bytes) -> bytes",
    [`EthLib.Execution.Evm.Exports.ArgumentError], some "EvmError"⟩,
  ⟨"rlp_encode", `EthLib.Serialization.Rlp.encode,
    "(item: bytes | list[Any]) -> bytes",
    [`EthLib.Serialization.Rlp.RlpError], some "RlpError"⟩,
  ⟨"rlp_decode", `EthLib.Serialization.Rlp.decode,
    "(data: bytes) -> Item",
    [`EthLib.Serialization.Rlp.RlpError], some "RlpError"⟩,
  ⟨"rlp_decode_as", `EthLib.Serialization.Rlp.Exports.decodeAsExport,
    "(kind: str, data: bytes) -> int | bool | bytes | list[int] | None",
    [`EthLib.Serialization.Rlp.RlpError], some "RlpError"⟩,
  ⟨"ssz_serialize", `EthLib.Serialization.Ssz.Exports.serializeExport,
    "(type: str | dict[str, Any], value: dict[str, Any]) -> bytes",
    [`EthLib.Serialization.Ssz.Err], some "SszError"⟩,
  ⟨"ssz_deserialize", `EthLib.Serialization.Ssz.Exports.deserializeExport,
    "(type: str | dict[str, Any], data: bytes) -> dict[str, Any]",
    [`EthLib.Serialization.Ssz.Err], some "SszError"⟩,
  ⟨"ssz_hash_tree_root", `EthLib.Serialization.Ssz.Exports.hashTreeRootExport,
    "(type: str | dict[str, Any], value: dict[str, Any]) -> bytes",
    [`EthLib.Serialization.Ssz.Err], some "SszError"⟩,
  ⟨"ssz_generalized_index", `EthLib.Serialization.Ssz.Exports.generalizedIndexExport,
    "(type: str | dict[str, Any], path: list[int | str]) -> int",
    [`EthLib.Serialization.Ssz.Err], some "SszError"⟩,
  ⟨"ssz_merkle_proof", `EthLib.Serialization.Ssz.Exports.merkleProofExport,
    "(type: str | dict[str, Any], value: dict[str, Any], index: int) -> list[bytes]",
    [`EthLib.Serialization.Ssz.Err], some "SszError"⟩,
  ⟨"ssz_merkleize_chunks", `EthLib.Serialization.Ssz.Exports.merkleizeChunksExport,
    "(chunks: list[bytes], limit: int | None) -> bytes",
    [`EthLib.Serialization.Ssz.Err], some "SszError"⟩,
  ⟨"ssz_verify_merkle_proof", `EthLib.Serialization.Ssz.Exports.verifyMerkleProofExport,
    "(leaf: bytes, branch: list[bytes], index: int, root: bytes) -> bool",
    [`EthLib.Serialization.Ssz.Err], some "SszError"⟩,
  ⟨"ssz_merkle_multiproof", `EthLib.Serialization.Ssz.Exports.merkleMultiproofExport,
    "(type: str | dict[str, Any], value: dict[str, Any], indices: list[int]) -> list[bytes]",
    [`EthLib.Serialization.Ssz.Err], some "SszError"⟩,
  ⟨"ssz_verify_merkle_multiproof",
    `EthLib.Serialization.Ssz.Exports.verifyMerkleMultiproofExport,
    "(leaves: list[bytes], proof: list[bytes], indices: list[int], root: bytes) -> bool",
    [`EthLib.Serialization.Ssz.Err], some "SszError"⟩,
  ⟨"ssz_value_of_json", `EthLib.Serialization.Ssz.Exports.valueOfJsonExport,
    "(type: str | dict[str, Any], document: JsonValue) -> dict[str, Any]",
    [`EthLib.Serialization.Ssz.Err], some "SszError"⟩,
  ⟨"ssz_json_of_value", `EthLib.Serialization.Ssz.Exports.jsonOfValueExport,
    "(type: str | dict[str, Any], value: dict[str, Any]) -> JsonValue",
    [`EthLib.Serialization.Ssz.Err], some "SszError"⟩,
  ⟨"rlpx_ecies_encrypt", `EthLib.Networking.Rlpx.Ecies.encrypt,
    "(recipient: bytes, ephemeral: bytes, iv: bytes, shared_mac: bytes, message: bytes) -> bytes",
    [`EthLib.Networking.Rlpx.Ecies.EciesError], some "RlpxError"⟩,
  ⟨"rlpx_ecies_decrypt", `EthLib.Networking.Rlpx.Ecies.decrypt,
    "(key: bytes, shared_mac: bytes, ciphertext: bytes) -> bytes",
    [`EthLib.Networking.Rlpx.Ecies.EciesError], some "RlpxError"⟩,
  ⟨"devp2p_decode_message", `EthLib.Networking.Devp2p.Exports.decodeMessageExport,
    "(snappy: bool, frame_data: bytes) -> bytes",
    [`EthLib.Networking.Devp2p.P2pError], some "Devp2pError"⟩,
  ⟨"devp2p_encode_message", `EthLib.Networking.Devp2p.Exports.encodeMessageExport,
    "(snappy: bool, plain: bytes) -> bytes",
    [`EthLib.Networking.Devp2p.P2pError], some "Devp2pError"⟩,
  ⟨"devp2p_route", `EthLib.Execution.Network.Exports.routeExport,
    "(ours: list[tuple[bytes, int]], theirs: list[tuple[bytes, int]], message_id: int) -> " ++
      "tuple[bytes, int, int] | None",
    [], some "Devp2pError"⟩,
  ⟨"devp2p_session", `EthLib.Execution.Network.Exports.sessionExport,
    "(hello: bytes, remote: bytes, frames: list[bytes]) -> " ++
      "list[tuple[str, str, bytes, int, int, bytes, bool, int | None]]",
    [`EthLib.Networking.Devp2p.SessionError], some "Devp2pError"⟩,
  ⟨"discv4_decode", `EthLib.Networking.Discv4.Exports.decodeExport,
    "(packet: bytes) -> bytes",
    [`EthLib.Networking.Discv4.Discv4Error], some "Discv4Error"⟩,
  ⟨"discv4_encode", `EthLib.Networking.Discv4.Exports.encodeExport,
    "(key: bytes, content: bytes) -> bytes",
    [`EthLib.Networking.Discv4.Discv4Error], some "Discv4Error"⟩,
  ⟨"discv4_record_signed_by", `EthLib.Networking.Discv4.Exports.recordSignedByExport,
    "(sender: bytes, record: bytes) -> bool",
    [], some "Discv4Error"⟩,
  ⟨"discv4_receive", `EthLib.Networking.Discv4.Exports.receiveExport,
    "(now: int, key: bytes, ip: bytes, port: int, last_ping: bytes | None, " ++
      "last_pong: int | None, " ++
      "packet: bytes, expiration: int, enr_seq: int | None, record: bytes, nodes: bytes) -> " ++
      "tuple[tuple[bytes | None, int | None], list[bytes]]",
    [`EthLib.Networking.Discv4.Discv4Error], some "Discv4Error"⟩,
  ⟨"discv4_accept_enr_response", `EthLib.Networking.Discv4.Exports.acceptEnrResponseExport,
    "(queried: bytes, request: bytes, response: bytes) -> bool",
    [`EthLib.Networking.Discv4.Discv4Error], some "Discv4Error"⟩,
  ⟨"dnsdisc_parse_entry", `EthLib.Networking.DnsDisc.Exports.parseEntryExport,
    "(text: str) -> Entry",
    [`EthLib.Networking.DnsDisc.DnsError], some "DnsDiscError"⟩,
  ⟨"dnsdisc_subdomain", `EthLib.Networking.DnsDisc.Exports.subdomainExport,
    "(text: str) -> str",
    [], some "DnsDiscError"⟩,
  ⟨"dnsdisc_verify_root", `EthLib.Networking.DnsDisc.Exports.verifyRootExport,
    "(key: bytes, text: str) -> bool",
    [`EthLib.Networking.DnsDisc.DnsError], some "DnsDiscError"⟩,
  ⟨"dnsdisc_resolve", `EthLib.Networking.DnsDisc.Exports.resolveExport,
    "(key: bytes, seen_seq: int, domain: str, budget: int, table: list[tuple[str, str]]) -> " ++
      "tuple[int, list[bytes], list[str]]",
    [`EthLib.Networking.DnsDisc.DnsError], some "DnsDiscError"⟩,
  ⟨"dnsdisc_sign_root", `EthLib.Networking.DnsDisc.Exports.signRootExport,
    "(secret_key: bytes, enr_root: bytes, link_root: bytes, seq: int) -> str",
    [`EthLib.Networking.DnsDisc.DnsError], some "DnsDiscError"⟩,
  ⟨"dnsdisc_parse_url", `EthLib.Networking.DnsDisc.Exports.parseUrlExport,
    "(text: str) -> tuple[bytes, str]",
    [`EthLib.Networking.DnsDisc.DnsError], some "DnsDiscError"⟩,
  ⟨"fork_id", `EthLib.Networking.Devp2p.Exports.forkIdExport,
    "(fork_schedule: bytes, number: int, timestamp: int) -> tuple[bytes, int]",
    [], some "ForkIdError"⟩,
  ⟨"fork_id_schedule", `EthLib.Networking.Devp2p.Exports.forkScheduleExport,
    "(genesis_hash: bytes, genesis_time: int, merge_fork_block: int | None, " ++
      "forks: list[tuple[str, int, int]]) -> bytes",
    [], some "ForkIdError"⟩,
  ⟨"fork_id_encode", `EthLib.Networking.Devp2p.Exports.encodeExport,
    "(fork_hash: bytes, fork_next: int) -> bytes",
    [], some "ForkIdError"⟩,
  ⟨"mainnet_fork_id", `EthLib.Networking.Devp2p.Exports.mainnetForkIdExport,
    "(number: int, timestamp: int) -> tuple[bytes, int]",
    [], some "ForkIdError"⟩,
  ⟨"sepolia_fork_id", `EthLib.Networking.Devp2p.Exports.sepoliaForkIdExport,
    "(number: int, timestamp: int) -> tuple[bytes, int]",
    [], some "ForkIdError"⟩,
  ⟨"hoodi_fork_id", `EthLib.Networking.Devp2p.Exports.hoodiForkIdExport,
    "(number: int, timestamp: int) -> tuple[bytes, int]",
    [], some "ForkIdError"⟩,
  ⟨"fork_id_validate", `EthLib.Networking.Devp2p.ForkSchedule.validatePeerForkId,
    "(fork_schedule: bytes, number: int, timestamp: int, remote: bytes) -> bool",
    [`EthLib.Networking.Devp2p.ForkIdError], some "ForkIdError"⟩,
  ⟨"eth_message_decode", `EthLib.Execution.Network.Exports.decodeExport,
    "(version: int, id: int, data: bytes) -> bytes",
    [`EthLib.Execution.Network.EthError], some "EthWireError"⟩,
  ⟨"eth_check_status", `EthLib.Execution.Network.checkStatus,
    "(version: int, fork_schedule: bytes, number: int, timestamp: int, data: bytes) -> bool",
    [`EthLib.Execution.Network.EthError, `EthLib.Execution.Network.StatusError],
    some "EthWireError"⟩,
  ⟨"eth_check_headers", `EthLib.Execution.Network.Message.checkHeaderResponse,
    "(version: int, request: bytes, response: bytes) -> bool",
    [`EthLib.Execution.Network.EthError, `EthLib.Execution.Network.HeadersError],
    some "EthWireError"⟩,
  ⟨"eth_check_pooled", `EthLib.Execution.Network.Message.checkPooledResponse,
    "(version: int, request: bytes, response: bytes) -> bool",
    [`EthLib.Execution.Network.EthError, `EthLib.Execution.Network.PoolError],
    some "EthWireError"⟩,
  ⟨"eth_session", `EthLib.Execution.Network.Exports.ethSessionExport,
    "(version: int, fork_schedule: bytes, number: int, timestamp: int, " ++
      "events: list[tuple[bool, int, bytes]]) -> list[tuple[str, int]]",
    [`EthLib.Execution.Network.EthError, `EthLib.Execution.Network.StatusError,
      `EthLib.Execution.Network.EthSessionError],
    some "EthWireError"⟩,
  ⟨"eth_wire_hash", `EthLib.Execution.Network.wireHash,
    "(tx: bytes) -> bytes",
    [], some "EthWireError"⟩,
  ⟨"eth_receipts_match", `EthLib.Execution.Network.receiptsMatch,
    "(version: int, fork: str, receipts_root: bytes, receipts: bytes) -> bool",
    [], some "EthWireError"⟩,
  ⟨"eth_check_body", `EthLib.Execution.Network.Exports.checkBodyExport,
    "(fork: str, header: bytes, body: bytes) -> bool",
    [`EthLib.Execution.Network.BodyError], some "EthWireError"⟩,
  ⟨"eth_access_lists_answer", `EthLib.Execution.Network.Exports.accessListsAnswerExport,
    "(version: int, request: bytes, response: bytes, expected: Sequence[bytes]) -> bool",
    [`EthLib.Execution.Network.EthError], some "EthWireError"⟩,
  ⟨"eth_check_access_lists_response",
    `EthLib.Execution.Network.Exports.checkAccessListsResponseExport,
    "(version: int, request: bytes, response: bytes, headers: list[bytes]) -> bool",
    [`EthLib.Execution.Network.EthError], some "EthWireError"⟩,
  ⟨"eth_check_partial_receipts", `EthLib.Execution.Network.checkPartialReceipts,
    "(gas_limits: bytes, block_gas_limit: int, receipts: bytes) -> bool",
    [`EthLib.Execution.Network.PartialReceiptsError], some "EthWireError"⟩,
  ⟨"eth_check_cells", `EthLib.Execution.Network.Exports.checkCellsExport,
    "(version: int, request: bytes, response: bytes, blob_counts: list[int]) -> bool",
    [`EthLib.Execution.Network.EthError, `EthLib.Execution.Network.CellsError],
    some "EthWireError"⟩,
  ⟨"eth_verify_cells", `EthLib.Execution.Network.Exports.verifyCellsExport,
    "(mask: bytes, groups: list[list[bytes]], " ++
      "transactions: list[tuple[list[bytes], list[bytes]]]) -> bool",
    [`EthLib.Execution.Network.CellProofError, `EthLib.Execution.Network.CellsError],
    some "EthWireError"⟩,
  ⟨"eth_verify_pooled_cells", `EthLib.Execution.Network.Exports.verifyPooledCellsExport,
    "(version: int, pooled: bytes, request: bytes, response: bytes) -> bool",
    [`EthLib.Execution.Network.EthError, `EthLib.Execution.Network.PooledCellsError,
      `EthLib.Execution.Network.CellProofError, `EthLib.Execution.Network.CellsError],
    some "EthWireError"⟩,
  ⟨"snap_message_decode", `EthLib.Execution.Network.Snap.Exports.decodeExport,
    "(version: int, id: int, data: bytes) -> bytes",
    [`EthLib.Execution.Network.SnapError], some "SnapError"⟩,
  ⟨"snap_codes_answer", `EthLib.Execution.Network.Snap.Exports.codesAnswerExport,
    "(version: int, request: bytes, response: bytes) -> bool",
    [`EthLib.Execution.Network.SnapError], some "SnapError"⟩,
  ⟨"snap_access_lists_answer", `EthLib.Execution.Network.Snap.Exports.accessListsAnswerExport,
    "(request: bytes, response: bytes, expected: Sequence[bytes]) -> bool",
    [`EthLib.Execution.Network.SnapError], some "SnapError"⟩,
  ⟨"snap_check_access_lists_response",
    `EthLib.Execution.Network.Snap.Exports.checkAccessListsResponseExport,
    "(request: bytes, response: bytes, headers: list[bytes]) -> bool",
    [`EthLib.Execution.Network.SnapError], some "SnapError"⟩,
  ⟨"snap_catch_up", `EthLib.Execution.Network.Snap.Exports.catchUpExport,
    "(state: bytes, response: bytes, expected: list[bytes]) -> tuple[bytes, bytes, int]",
    [`EthLib.Execution.Network.SnapError, `EthLib.Execution.Network.CatchUpError],
    some "SnapError"⟩,
  ⟨"snap_catch_up_response", `EthLib.Execution.Network.Snap.Exports.catchUpResponseExport,
    "(state: bytes, request: bytes, response: bytes, headers: list[bytes]) -> " ++
      "tuple[bytes, bytes, int]",
    [`EthLib.Execution.Network.SnapError, `EthLib.Execution.Network.CatchUpError],
    some "SnapError"⟩,
  ⟨"snap_entries_to_fetch", `EthLib.Execution.Network.Snap.Exports.entriesToFetchExport,
    "(old: list[bytes], new: list[bytes]) -> tuple[list[bytes], list[tuple[bytes, bytes]]]",
    [`EthLib.Execution.Network.CatchUpError], some "SnapError"⟩,
  ⟨"snap_trie_nodes_answer", `EthLib.Execution.Network.Snap.Exports.trieNodesAnswerExport,
    "(request: bytes, response: bytes) -> bool",
    [`EthLib.Execution.Network.SnapError], some "SnapError"⟩,
  ⟨"snap_full_account", `EthLib.Execution.Network.Snap.Exports.fullAccountExport,
    "(slim: bytes) -> bytes",
    [], some "SnapError"⟩,
  ⟨"snap_verify_account_range", `EthLib.Execution.Network.Snap.Exports.verifyAccountRangeOf,
    "(root: bytes, start: bytes, accounts: list[tuple[bytes, bytes]], proof: list[bytes]) -> " ++
      "bool | None",
    [`EthLib.Execution.Network.SnapRangeError, `EthLib.Execution.Trie.RangeError],
    some "SnapError"⟩,
  ⟨"snap_verify_storage_ranges", `EthLib.Execution.Network.Snap.Exports.verifyStorageRangesOf,
    "(roots: list[bytes], start: bytes, slots: list[list[tuple[bytes, bytes]]], " ++
      "proof: list[bytes]) -> bool | None",
    [`EthLib.Execution.Network.SnapRangeError, `EthLib.Execution.Trie.RangeError],
    some "SnapError"⟩,
  ⟨"era1_decode", `EthLib.Execution.History.Exports.decodeEra1Of,
    "(data: bytes) -> tuple[int, list[tuple[bytes, bytes, bytes, int]], " ++
      "list[tuple[int, bytes]], bytes]",
    [`EthLib.Execution.History.Era1Error], some "Era1Error"⟩,
  ⟨"era1_encode", `EthLib.Execution.History.Exports.encodeEra1Of,
    "(starting_number: int, blocks: list[tuple[bytes, bytes, bytes, int]], " ++
      "others: list[tuple[int, bytes]], accumulator: bytes) -> bytes",
    [`EthLib.Execution.History.Era1Error], some "Era1Error"⟩,
  ⟨"era1_accumulator_root", `EthLib.Execution.History.Exports.era1AccumulatorRootOf,
    "(blocks: list[tuple[bytes, int]]) -> bytes",
    [`EthLib.Execution.History.Era1Error], some "Era1Error"⟩,
  ⟨"e2hs_decode", `EthLib.Execution.History.Exports.decodeE2hsOf,
    "(data: bytes) -> tuple[int, list[tuple[bytes, bytes, bytes, bytes]], " ++
      "list[tuple[int, bytes]]]",
    [`EthLib.Execution.History.E2hsError], some "E2hsError"⟩,
  ⟨"e2hs_file_name", `EthLib.Execution.History.Exports.e2hsFileNameOf,
    "(network: str, data: bytes) -> str",
    [`EthLib.Execution.History.E2hsError], some "E2hsError"⟩,
  ⟨"e2hs_encode", `EthLib.Execution.History.Exports.encodeE2hsOf,
    "(starting_number: int, blocks: list[tuple[bytes, bytes, bytes, bytes]], " ++
      "others: list[tuple[int, bytes]]) -> bytes",
    [`EthLib.Execution.History.E2hsError], some "E2hsError"⟩,
  ⟨"ere_decode", `EthLib.Execution.History.Exports.decodeEreOf,
    "(data: bytes) -> tuple[int, list[int], list[tuple[bytes, bytes, bytes | None, int | None, " ++
      "tuple[int | None, bytes] | None, int]], list[tuple[int, bytes]], bytes | None]",
    [`EthLib.Execution.History.EreError], some "EreError"⟩,
  ⟨"ere_file_name", `EthLib.Execution.History.Exports.ereFileNameOf,
    "(network: str, data: bytes) -> str",
    [`EthLib.Execution.History.EreError], some "EreError"⟩,
  ⟨"history_frozen_accumulator_root",
    `EthLib.Execution.History.Exports.frozenAccumulatorRootOf,
    "(epochs: list[bytes]) -> bytes",
    [`EthLib.Execution.History.HeaderProofError], some "HeaderProofError"⟩,
  ⟨"history_check_mainnet_epoch_roots", `EthLib.Execution.History.checkMainnetEpochRoots,
    "(epochs: list[bytes]) -> None",
    [`EthLib.Execution.History.HeaderProofError], some "HeaderProofError"⟩,
  ⟨"history_verify_header_proof", `EthLib.Execution.History.verifyHeaderProof,
    "(network: str, epoch_roots: list[bytes], historical_roots: list[bytes], " ++
      "block_summary_roots: list[bytes], header: bytes, proof_type: int, proof: bytes) -> None",
    [`EthLib.Execution.History.HeaderProofError], some "HeaderProofError"⟩,
  ⟨"history_verify_ere_proof", `EthLib.Execution.History.verifyEreProof,
    "(network: str, epoch_roots: list[bytes], historical_roots: list[bytes], " ++
      "block_summary_roots: list[bytes], header: bytes, " ++
      "proof: tuple[int | None, bytes] | None) -> None",
    [`EthLib.Execution.History.HeaderProofError], some "HeaderProofError"⟩,
  ⟨"history_verify_e2hs_proof", `EthLib.Execution.History.verifyE2hsProof,
    "(network: str, epoch_roots: list[bytes], historical_roots: list[bytes], " ++
      "block_summary_roots: list[bytes], header: bytes, proof: bytes) -> None",
    [`EthLib.Execution.History.HeaderProofError], some "HeaderProofError"⟩,
  ⟨"history_check_epoch_root", `EthLib.Execution.History.checkEpochRoot,
    "(epoch_roots: list[bytes], starting_number: int, accumulator: bytes) -> None",
    [`EthLib.Execution.History.HeaderProofError], some "HeaderProofError"⟩,
  ⟨"ere_encode", `EthLib.Execution.History.Exports.encodeEreOf,
    "(starting_number: int, blocks: list[tuple[bytes, bytes, " ++
      "bytes | None, int | None, tuple[int | None, bytes] | None]], " ++
      "others: list[tuple[int, bytes]], accumulator: bytes | None) -> bytes",
    [`EthLib.Execution.History.EreError], some "EreError"⟩,
  ⟨"ere_accumulator_root", `EthLib.Execution.History.Exports.ereAccumulatorRootOf,
    "(blocks: list[tuple[bytes, int | None]]) -> bytes",
    [`EthLib.Execution.History.EreError], some "EreError"⟩,
  ⟨"era_decode", `EthLib.Consensus.History.Exports.decodeEraOf,
    "(name: str, config: dict[str, Any] | None, data: bytes) -> " ++
      "tuple[str | None, list[tuple[int, list[tuple[int, str, bytes, bytes]], str, bytes, " ++
      "list[tuple[int, bytes]]]]]",
    [`EthLib.Consensus.History.EraError], some "EraError"⟩,
  ⟨"era_check_boundary", `EthLib.Consensus.History.Exports.checkEraBoundaryOf,
    "(name: str, config: dict[str, Any] | None, previous: bytes, current: bytes, " ++
      "previous_index: int, current_index: int) -> bool",
    [`EthLib.Consensus.History.EraError], some "EraError"⟩,
  ⟨"snappy_decompress", `EthLib.Networking.Snappy.decompress,
    "(block: bytes) -> bytes",
    [`EthLib.Networking.Snappy.SnappyError], some "SnappyError"⟩,
  ⟨"snappy_compress", `EthLib.Networking.Snappy.compressChecked,
    "(data: bytes) -> bytes",
    [`EthLib.Networking.Snappy.SnappyError], some "SnappyError"⟩,
  ⟨"snappy_decode_frames", `EthLib.Networking.Snappy.decodeFrames,
    "(stream: bytes) -> bytes",
    [`EthLib.Networking.Snappy.SnappyError, `EthLib.Networking.Snappy.FrameError],
    some "SnappyError"⟩,
  ⟨"snappy_encode_frames_literal", `EthLib.Networking.Snappy.encodeFramesUncompressed,
    "(data: bytes) -> bytes",
    [], none⟩,
  ⟨"snappy_encode_frames", `EthLib.Networking.Snappy.encodeFrames,
    "(data: bytes) -> bytes",
    [], none⟩,
  ⟨"snappy_masked_crc", `EthLib.Networking.Snappy.maskedCrc,
    "(data: bytes) -> int",
    [], none⟩,
  ⟨"varint_encode", `EthLib.Networking.Encoding.Varint.encode,
    "(value: int) -> bytes",
    [], none⟩,
  ⟨"varint_decode", `EthLib.Networking.Encoding.Varint.decode,
    "(data: bytes) -> int",
    [`EthLib.Networking.Encoding.Varint.VarintError], some "VarintError"⟩,
  ⟨"uvarint_encode", `EthLib.Networking.Encoding.Uvarint.Exports.encodeExport,
    "(value: int) -> bytes",
    [], some "UvarintError"⟩,
  ⟨"uvarint_decode", `EthLib.Networking.Encoding.Uvarint.Exports.decodeExport,
    "(data: bytes) -> tuple[int, bytes]",
    [`EthLib.Networking.Encoding.Uvarint.UvarintError], some "UvarintError"⟩,
  ⟨"quic_initial_secrets", `EthLib.Networking.Quic.Exports.initialExport,
    "(destination_connection_id: bytes) -> tuple[bytes, bytes]",
    [`EthLib.Cryptography.Hash.Tls13.Error], some "Tls13Error"⟩,
  ⟨"quic_packet_keys", `EthLib.Networking.Quic.Exports.packetExport,
    "(suite: str, secret: bytes) -> tuple[bytes, bytes, bytes]",
    [`EthLib.Cryptography.Hash.Tls13.Error], some "Tls13Error"⟩,
  ⟨"quic_tls_client_start",
    `EthLib.Networking.Quic.Tls.Handshake.Exports.clientStartExport,
    "(config: TlsConfig) -> TlsStep",
    [`EthLib.Networking.Quic.Tls.Handshake.Error], some "TlsStepError"⟩,
  ⟨"quic_tls_server_start",
    `EthLib.Networking.Quic.Tls.Handshake.Exports.serverStartExport,
    "(config: TlsConfig) -> TlsState",
    [`EthLib.Networking.Quic.Tls.Handshake.Error], some "TlsStepError"⟩,
  ⟨"quic_tls_client_step",
    `EthLib.Networking.Quic.Tls.Handshake.Exports.clientStepExport,
    "(config: TlsConfig, expected: bytes, state: TlsState, message: TlsFlightMessage) -> " ++
      "TlsStep",
    [`EthLib.Networking.Quic.Tls.Handshake.Error], some "TlsStepError"⟩,
  ⟨"quic_tls_server_step",
    `EthLib.Networking.Quic.Tls.Handshake.Exports.serverStepExport,
    "(config: TlsConfig, state: TlsState, message: TlsFlightMessage) -> TlsStep",
    [`EthLib.Networking.Quic.Tls.Handshake.Error], some "TlsStepError"⟩,
  ⟨"quic_tls_key_schedule", `EthLib.Networking.Quic.Exports.keyScheduleExport,
    "(shared_secret: bytes, hello_transcript: bytes, server_transcript: bytes) -> " ++
      "tuple[bytes, bytes, bytes, bytes, bytes, bytes, bytes]",
    [`EthLib.Cryptography.Hash.Tls13.Error], some "Tls13Error"⟩,
  ⟨"quic_tls_derive_secret", `EthLib.Networking.Quic.Exports.deriveExport,
    "(secret: bytes, label: bytes, messages: bytes) -> bytes",
    [`EthLib.Cryptography.Hash.Tls13.Error], some "Tls13Error"⟩,
  ⟨"quic_tls_finished", `EthLib.Networking.Quic.Exports.finishedExport,
    "(secret: bytes, transcript: bytes) -> bytes",
    [`EthLib.Cryptography.Hash.Tls13.Error], some "Tls13Error"⟩,
  ⟨"quic_tls_message_encode", `EthLib.Networking.Quic.Exports.messageEncodeExport,
    "(hash_length: int, message: TlsMessage) -> bytes",
    [`EthLib.Networking.Quic.Tls.Wire.Error], some "TlsHandshakeError"⟩,
  ⟨"quic_tls_message_decode", `EthLib.Networking.Quic.Exports.messageDecodeExport,
    "(hash_length: int, data: bytes) -> tuple[TlsMessage, bytes]",
    [`EthLib.Networking.Quic.Tls.Wire.Error], some "TlsHandshakeError"⟩,
  ⟨"quic_tls_payload_encode", `EthLib.Networking.Quic.Exports.payloadEncodeExport,
    "(payload: TlsPayload) -> TlsExtension",
    [`EthLib.Networking.Quic.Tls.Wire.Error], some "TlsHandshakeError"⟩,
  ⟨"quic_tls_payload_decode", `EthLib.Networking.Quic.Exports.payloadDecodeExport,
    "(form: TlsPayloadForm, extension: TlsExtension) -> TlsPayload",
    [`EthLib.Networking.Quic.Tls.Wire.Error], some "TlsHandshakeError"⟩,
  ⟨"quic_tls_transcript", `EthLib.Networking.Quic.Exports.transcriptExport,
    "(messages: list[bytes]) -> tuple[bytes, bytes]",
    [`EthLib.Networking.Quic.Tls.Wire.Error], some "TlsHandshakeError"⟩,
  ⟨"quic_tls_certificate_verify_input",
    `EthLib.Networking.Quic.Exports.certificateVerifyInputExport,
    "(server: bool, digest: bytes) -> bytes", [], some "TlsHandshakeError"⟩,
  ⟨"quic_protect", `EthLib.Networking.Quic.ProtectionExports.protectExport,
    "(suite: str, secret: bytes, number: int, offset: int, " ++
      "header: bytes, plaintext: bytes) -> bytes",
    [`EthLib.Networking.Quic.Protection.Error], some "QuicProtectionError"⟩,
  ⟨"quic_unprotect", `EthLib.Networking.Quic.ProtectionExports.unprotectExport,
    "(suite: str, secret: bytes, expected: int, offset: int, packet: bytes) -> tuple[bytes, bytes]",
    [`EthLib.Networking.Quic.Protection.Error], some "QuicProtectionError"⟩,
  ⟨"quic_retry_tag", `EthLib.Networking.Quic.ProtectionExports.retryExport,
    "(original_dcid: bytes, retry: bytes) -> bytes",
    [`EthLib.Networking.Quic.Protection.Error], some "QuicProtectionError"⟩,
  ⟨"quic_varint_encode", `EthLib.Networking.Quic.Exports.encodeExport,
    "(value: int) -> bytes",
    [], some "QuicVarintError"⟩,
  ⟨"quic_varint_decode", `EthLib.Networking.Quic.Exports.decodeExport,
    "(data: bytes) -> tuple[int, bytes]",
    [`EthLib.Networking.Quic.Varint.VarintError], some "QuicVarintError"⟩,
  ⟨"quic_header_encode", `EthLib.Networking.Quic.Exports.headerEncodeExport,
    "(header: QuicHeader) -> bytes",
    [`EthLib.Networking.Quic.Wire.Error], some "QuicError"⟩,
  ⟨"quic_header_decode", `EthLib.Networking.Quic.Exports.headerDecodeExport,
    "(short_connection_id_length: int, data: bytes) -> tuple[QuicHeader, bytes]",
    [`EthLib.Networking.Quic.Wire.Error], some "QuicError"⟩,
  ⟨"quic_frame_encode", `EthLib.Networking.Quic.Exports.frameEncodeExport,
    "(frame: QuicFrame) -> bytes",
    [`EthLib.Networking.Quic.Wire.Error], some "QuicError"⟩,
  ⟨"quic_frame_decode", `EthLib.Networking.Quic.Exports.frameDecodeExport,
    "(packet: QuicPacketType, data: bytes) -> tuple[QuicFrame, bytes]",
    [`EthLib.Networking.Quic.Wire.Error], some "QuicError"⟩,
  ⟨"quic_packet_number_width", `EthLib.Networking.Quic.Exports.packetNumberWidthExport,
    "(number: int, largest_acked: int | None) -> int",
    [`EthLib.Networking.Quic.Packet.WidthError], some "QuicError"⟩,
  ⟨"quic_packet_number_encode", `EthLib.Networking.Quic.Exports.packetNumberEncodeExport,
    "(width: int, number: int) -> bytes",
    [`EthLib.Networking.Quic.Wire.Error], some "QuicError"⟩,
  ⟨"quic_packet_number_decode", `EthLib.Networking.Quic.Exports.packetNumberDecodeExport,
    "(width: int, truncated: int, expected: int) -> int",
    [`EthLib.Networking.Quic.Wire.Error], some "QuicError"⟩,
  ⟨"multistream_encode", `EthLib.Networking.Libp2p.Exports.multistreamEncodeExport,
    "(message: bytes) -> bytes",
    [], some "MultistreamError"⟩,
  ⟨"multistream_decode", `EthLib.Networking.Libp2p.Exports.multistreamDecodeExport,
    "(data: bytes) -> tuple[bytes, bytes]",
    [`EthLib.Networking.Libp2p.Multistream.MultistreamError], some "MultistreamError"⟩,
  ⟨"multistream_listen", `EthLib.Networking.Libp2p.Exports.multistreamListenExport,
    "(supported: list[bytes], data: bytes) -> tuple[str, bytes, bytes, bytes]",
    [`EthLib.Networking.Libp2p.Multistream.MultistreamError], some "MultistreamError"⟩,
  ⟨"multistream_dial", `EthLib.Networking.Libp2p.Exports.multistreamDialExport,
    "(proposals: list[bytes], data: bytes) -> tuple[str, bytes, bytes, bytes]",
    [`EthLib.Networking.Libp2p.Multistream.MultistreamError], some "MultistreamError"⟩,
  ⟨"libp2p_upgrade", `EthLib.Networking.Libp2p.Exports.upgradeExport,
    "(dialer_yamux: bool, listener_yamux: bool) -> tuple[bytes, bytes]",
    [], some "MultistreamError"⟩,
  ⟨"mplex_encode", `EthLib.Networking.Libp2p.Exports.mplexEncodeExport,
    "(frame: MplexFrameValue) -> bytes",
    [], some "MplexError"⟩,
  ⟨"mplex_decode", `EthLib.Networking.Libp2p.Exports.mplexDecodeExport,
    "(data: bytes) -> tuple[MplexFrameValue, bytes]",
    [`EthLib.Networking.Libp2p.Mplex.MplexError], some "MplexError"⟩,
  ⟨"mplex_session", `EthLib.Networking.Libp2p.Exports.mplexSessionExport,
    "(events: list[tuple[bool, bytes]]) -> list[tuple[int, bool, str]]",
    [`EthLib.Networking.Libp2p.Mplex.MplexError,
      `EthLib.Networking.Libp2p.Mplex.MplexSessionError], some "MplexError"⟩,
  ⟨"yamux_encode", `EthLib.Networking.Libp2p.Exports.yamuxEncodeExport,
    "(frame: dict[str, Any]) -> bytes",
    [], some "YamuxError"⟩,
  ⟨"yamux_decode", `EthLib.Networking.Libp2p.Exports.yamuxDecodeExport,
    "(data: bytes) -> tuple[dict[str, Any], bytes]",
    [`EthLib.Networking.Libp2p.Yamux.YamuxError], some "YamuxError"⟩,
  ⟨"yamux_session", `EthLib.Networking.Libp2p.Exports.yamuxSessionExport,
    "(is_client: bool, events: list[tuple[bool, bytes]]) -> " ++
      "tuple[list[tuple[int, str, int, int]], bool, list[bytes]]",
    [`EthLib.Networking.Libp2p.Yamux.YamuxError,
      `EthLib.Networking.Libp2p.Yamux.YamuxSessionError], some "YamuxError"⟩,
  ⟨"tls_certificate_read",
    `EthLib.Networking.Libp2p.Tls.Exports.readExport,
    "(data: bytes) -> tuple[Any, ...]",
    [`EthLib.Networking.Libp2p.Tls.TlsCertError], some "TlsCertificateError"⟩,
  ⟨"tls_certificate_authenticate",
    `EthLib.Networking.Libp2p.Tls.Exports.authenticateExport,
    "(policy: dict[str, Any], now: int, chain: list[bytes]) -> bytes",
    [`EthLib.Networking.Libp2p.Tls.TlsCertError], some "TlsCertificateError"⟩,
  ⟨"tls_certificate_authenticate_peer",
    `EthLib.Networking.Libp2p.Tls.Exports.authenticatePeerExport,
    "(policy: dict[str, Any], now: int, expected: bytes, chain: list[bytes]) -> bytes",
    [`EthLib.Networking.Libp2p.Tls.TlsCertError], some "TlsCertificateError"⟩,
  ⟨"tls_certificate_verify_p256",
    `EthLib.Networking.Libp2p.Tls.Exports.verifyP256Export,
    "(spki: bytes, message: bytes, signature: bytes) -> bool",
    [`EthLib.Networking.Libp2p.Tls.TlsCertError], some "TlsCertificateError"⟩,
  ⟨"libp2p_public_key", `EthLib.Networking.Libp2p.Exports.publicKeyExport,
    "(secret: bytes) -> bytes",
    [`EthLib.Networking.Libp2p.IdentityError], some "Libp2pIdentityError"⟩,
  ⟨"libp2p_peer_id", `EthLib.Networking.Libp2p.Exports.peerIdExport,
    "(public_key: bytes) -> bytes",
    [`EthLib.Networking.Libp2p.IdentityError], some "Libp2pIdentityError"⟩,
  ⟨"libp2p_decode_peer_id", `EthLib.Networking.Libp2p.Exports.decodePeerIdExport,
    "(peer_id: bytes) -> bytes",
    [`EthLib.Networking.Libp2p.IdentityError], some "Libp2pIdentityError"⟩,
  ⟨"libp2p_peer_id_text", `EthLib.Networking.Libp2p.Exports.peerIdTextExport,
    "(peer_id: bytes) -> str", [], some "Libp2pIdentityError"⟩,
  ⟨"libp2p_peer_id_cid_text", `EthLib.Networking.Libp2p.Exports.peerIdCidTextExport,
    "(peer_id: bytes) -> str", [], some "Libp2pIdentityError"⟩,
  ⟨"libp2p_multihash_of_peer_id_text",
    `EthLib.Networking.Libp2p.Exports.multihashOfPeerIdTextExport, "(text: str) -> bytes",
    [`EthLib.Networking.Libp2p.PeerIdTextError], some "Libp2pIdentityError"⟩,
  ⟨"libp2p_decode_peer_id_text", `EthLib.Networking.Libp2p.Exports.decodePeerIdTextExport,
    "(text: str) -> bytes",
    [`EthLib.Networking.Libp2p.IdentityError, `EthLib.Networking.Libp2p.PeerIdTextError],
    some "Libp2pIdentityError"⟩,
  ⟨"libp2p_multiaddr_from_text", `EthLib.Networking.Libp2p.Exports.multiaddrFromTextExport,
    "(text: str) -> bytes",
    [`EthLib.Networking.Libp2p.Multiaddr.MultiaddrError], some "MultiaddrError"⟩,
  ⟨"libp2p_multiaddr_to_text", `EthLib.Networking.Libp2p.Exports.multiaddrToTextExport,
    "(multiaddr: bytes) -> str",
    [`EthLib.Networking.Libp2p.Multiaddr.MultiaddrError], some "MultiaddrError"⟩,
  ⟨"gossip_message_id", `EthLib.Networking.Gossip.messageId,
    "(fork: str, max_payload_size: int, topic: bytes, data: bytes) -> bytes",
    [], some "GossipError"⟩,
  ⟨"gossip_decode_payload", `EthLib.Networking.Gossip.decodePayload,
    "(max_payload_size: int, type_bound: int, data: bytes) -> bytes",
    [`EthLib.Networking.Gossip.PayloadError], some "GossipError"⟩,
  ⟨"gossip_rpc_decode", `EthLib.Networking.Gossip.Exports.rpcDecodeExport,
    "(max_payload_size: int, data: bytes) -> RpcValue",
    [`EthLib.Networking.Gossip.RpcError], some "GossipError"⟩,
  ⟨"gossip_rpc_encode", `EthLib.Networking.Gossip.Rpc.encode,
    "(rpc: RpcValue) -> bytes",
    [], some "GossipError"⟩,
  ⟨"gossip_parameters", `EthLib.Networking.Gossip.gossipsubParameters,
    "(slot_duration_ms: int, slots_per_epoch: int) -> GossipsubParametersValue",
    [], some "GossipError"⟩,
  ⟨"gossip_receive_rpc", `EthLib.Networking.Gossip.Exports.receiveRpcOf,
    "(fork: str, max_payload_size: int, params: GossipsubParametersValue, " ++
      "choices: ClientChoicesValue, " ++
      "backoff_ms: int, prune_backoff_ms: int, standing: list[tuple[bytes, StandingValue]], " ++
      "validation: list[tuple[bytes, ValidationResult]], now: int, src: bytes, " ++
      "rpc: RpcValue, state: RouterStateValue) -> tuple[RouterStateValue, OutValue]",
    [], some "GossipError"⟩,
  ⟨"gossip_join", `EthLib.Networking.Gossip.Exports.joinOf,
    "(params: GossipsubParametersValue, standing: list[tuple[bytes, StandingValue]], now: int, " ++
      "topic: str, state: RouterStateValue) -> tuple[RouterStateValue, OutValue]",
    [], some "GossipError"⟩,
  ⟨"gossip_leave", `EthLib.Networking.Gossip.Exports.leaveOf,
    "(params: GossipsubParametersValue, choices: ClientChoicesValue, now: int, topic: str, " ++
      "state: RouterStateValue) -> tuple[RouterStateValue, OutValue]",
    [], some "GossipError"⟩,
  ⟨"gossip_publish", `EthLib.Networking.Gossip.Exports.publishOf,
    "(fork: str, max_payload_size: int, params: GossipsubParametersValue, " ++
      "choices: ClientChoicesValue, " ++
      "standing: list[tuple[bytes, StandingValue]], now: int, message: MessageValue, " ++
      "state: RouterStateValue) -> tuple[RouterStateValue, OutValue]",
    [], some "GossipError"⟩,
  ⟨"gossip_heartbeat", `EthLib.Networking.Gossip.Exports.heartbeatOf,
    "(params: GossipsubParametersValue, choices: ClientChoicesValue, ranking: list[bytes], " ++
      "standing: list[tuple[bytes, StandingValue]], now: int, state: RouterStateValue) -> " ++
      "tuple[RouterStateValue, OutValue]",
    [], some "GossipError"⟩,
  ⟨"gossip_disconnect", `EthLib.Networking.Gossip.Exports.disconnectOf,
    "(peer: bytes, state: RouterStateValue) -> tuple[RouterStateValue, OutValue]",
    [], some "GossipError"⟩,
  ⟨"gossip_publish_partial", `EthLib.Networking.Gossip.Exports.publishPartialOf,
    "(params: GossipsubParametersValue, choices: ClientChoicesValue, " ++
      "standing: list[tuple[bytes, StandingValue]], now: int, topic: str, group_id: bytes, " ++
      "parts: list[tuple[bytes, bytes | None, bytes | None]], state: RouterStateValue) -> " ++
      "tuple[RouterStateValue, OutValue]",
    [], some "GossipError"⟩,
  ⟨"gossip_report_partial", `EthLib.Networking.Gossip.Exports.reportPartialOf,
    "(reports: list[tuple[bytes, str, ValidationResult]], state: RouterStateValue) -> OutValue",
    [], some "GossipError"⟩,
  ⟨"gossip_send_partials", `EthLib.Networking.Gossip.Exports.sendPartialsOf,
    "(params: GossipsubParametersValue, choices: ClientChoicesValue, " ++
      "messages: list[tuple[bytes, PartialMessagesExtensionValue]], state: RouterStateValue) -> " ++
      "OutValue",
    [], some "GossipError"⟩,
  ⟨"receipt_reencode", `EthLib.Execution.Blocks.Exports.receiptReencodeExport,
    "(fork: str, receipt: bytes) -> bytes",
    [`EthLib.Serialization.Rlp.RlpError, `EthLib.Execution.Blocks.ReceiptError], some "BlockError"⟩,
  ⟨"block_make_receipts", `EthLib.Execution.Blocks.Exports.makeReceiptsExport,
    "(fork: str, results: bytes) -> tuple[bytes, list[bytes]]",
    [`EthLib.Serialization.Rlp.RlpError], some "BlockError"⟩,
  ⟨"receipt_logs_bloom", `EthLib.Execution.Blocks.Exports.receiptLogsBloomExport,
    "(fork: str, receipt: bytes) -> bytes",
    [`EthLib.Serialization.Rlp.RlpError, `EthLib.Execution.Blocks.ReceiptError], some "BlockError"⟩,
  ⟨"tx_type", `EthLib.Execution.Transactions.Exports.typeExport,
    "(fork: str, tx: bytes) -> int",
    [`EthLib.Execution.Transactions.TransactionError], some "TransactionError"⟩,
  ⟨"tx_hash", `EthLib.Execution.Transactions.transactionHash,
    "(fork: str, tx: bytes) -> bytes",
    [`EthLib.Execution.Transactions.TransactionError], some "TransactionError"⟩,
  ⟨"personal_digest", `EthLib.Execution.Transactions.personalDigest,
    "(message: bytes) -> bytes",
    [], none⟩,
  ⟨"tx_recover_sender", `EthLib.Execution.Transactions.recoverSender,
    "(fork: str, tx: bytes) -> bytes",
    [`EthLib.Execution.Transactions.TransactionError], some "TransactionError"⟩,
  ⟨"tx_intrinsic_gas", `EthLib.Execution.Transactions.Exports.intrinsicGasExport,
    "(fork: str, tx: bytes) -> int",
    [`EthLib.Execution.Transactions.TransactionError], some "TransactionError"⟩,
  ⟨"tx_check", `EthLib.Execution.Transactions.Exports.checkExport,
    "(fork: str, chain_id: int, tx: bytes) -> tuple[bytes, int]",
    [`EthLib.Execution.Transactions.TransactionError], some "TransactionError"⟩,
  ⟨"tx_check_in_block", `EthLib.Execution.Transactions.checkInclusion,
    "(fork: str, chain_id: int, tx: bytes, state: bytes, gas_limit: int, gas_used: int, " ++
      "blob_gas_used: int, base_fee: int, excess_blob_gas: int) -> tuple[bytes, int, int]",
    [`EthLib.Execution.Transactions.InclusionError], some "TransactionError"⟩,
  ⟨"tx_admit_to_pool", `EthLib.Execution.Network.admitToPool,
    "(fork: str, chain_id: int, tx: bytes, state: bytes) -> tuple[bytes, bool]",
    [`EthLib.Execution.Transactions.InclusionError], some "TransactionError"⟩,
  ⟨"tx_settle", `EthLib.Execution.Transactions.Exports.settleExport,
    "(fork: str, tx: bytes, base_fee: int, gas_left: int, refund_counter: int) -> " ++
      "tuple[int, int, int, int]",
    [`EthLib.Execution.Transactions.TransactionError], some "TransactionError"⟩,
  ⟨"tx_run", `EthLib.Execution.Transactions.Exports.runExport,
    "(fork: str, chain_id: int, tx: bytes, state: bytes, env: bytes) -> " ++
      "tuple[bytes, bytes, int, bool, list[tuple[bytes, int, int, bytes, " ++
      "list[tuple[bytes, int]]]]]",
    [`EthLib.Execution.Transactions.InclusionError, `EthLib.Execution.State.StateError],
    some "TransactionError"⟩,
  ⟨"tx_trace_eip3155", `EthLib.Execution.Transactions.Exports.traceEip3155Export,
    "(fork: str, chain_id: int, tx: bytes, state: bytes, env: bytes) -> list[str]",
    [`EthLib.Execution.Transactions.InclusionError, `EthLib.Execution.State.StateError],
    some "TransactionError"⟩,
  ⟨"state_test", `EthLib.Execution.Transactions.Exports.stateTestExport,
    "(text: str, trace: bool) -> tuple[list[str], str, bool]", [], some "TransactionError"⟩,
  ⟨"t8n", `EthLib.Execution.Transactions.Exports.t8nExport,
    "(fork: str, chain_id: str, alloc: str, env: str, txs: str, reward: str) " ++
      "-> tuple[str, str, str]", [],
    some "TransactionError"⟩,
  ⟨"tx_network_check", `EthLib.Execution.Transactions.Exports.networkCheckExport,
    "(fork: str, network: bytes) -> bytes",
    [`EthLib.Execution.Transactions.NetworkError], some "TransactionError"⟩,
  ⟨"tx_elided_check", `EthLib.Execution.Transactions.Exports.elidedCheckExport,
    "(fork: str, network: bytes) -> bytes",
    [`EthLib.Execution.Transactions.NetworkError], some "TransactionError"⟩,
  ⟨"rlpx_make_auth", `EthLib.Networking.Rlpx.Exports.makeAuthExport,
    "(static_key: bytes, ephemeral_key: bytes, nonce: bytes, recipient: bytes, " ++
      "r: bytes, iv: bytes, padding: bytes) -> bytes",
    [`EthLib.Networking.Rlpx.HandshakeError,
      `EthLib.Networking.Rlpx.Ecies.EciesError], some "RlpxError"⟩,
  ⟨"rlpx_respond", `EthLib.Networking.Rlpx.Exports.respondExport,
    "(static_key: bytes, ephemeral_key: bytes, nonce: bytes, r: bytes, iv: bytes, " ++
      "padding: bytes, auth: bytes, probe: bytes) -> tuple[bytes, bytes, bytes]",
    [`EthLib.Networking.Rlpx.HandshakeError,
      `EthLib.Networking.Rlpx.Ecies.EciesError], some "RlpxError"⟩,
  ⟨"rlpx_recipient_secrets", `EthLib.Networking.Rlpx.Exports.recipientSecretsExport,
    "(static_key: bytes, ephemeral_key: bytes, nonce: bytes, auth: bytes, ack: bytes, " ++
      "probe: bytes) -> bytes",
    [`EthLib.Networking.Rlpx.HandshakeError,
      `EthLib.Networking.Rlpx.Ecies.EciesError], some "RlpxError"⟩,
  ⟨"rlpx_finish", `EthLib.Networking.Rlpx.Exports.finishExport,
    "(static_key: bytes, ephemeral_key: bytes, nonce: bytes, auth: bytes, ack: bytes, " ++
      "probe: bytes) -> bytes",
    [`EthLib.Networking.Rlpx.HandshakeError,
      `EthLib.Networking.Rlpx.Ecies.EciesError], some "RlpxError"⟩,
  ⟨"rlpx_write_frames", `EthLib.Networking.Rlpx.Exports.writeFramesExport,
    "(aes_secret: bytes, mac_secret: bytes, mac_init: bytes, frames: bytes) -> bytes",
    [`EthLib.Networking.Rlpx.FrameError], some "RlpxError"⟩,
  ⟨"rlpx_read_frames", `EthLib.Networking.Rlpx.Exports.readFramesExport,
    "(aes_secret: bytes, mac_secret: bytes, mac_init: bytes, input: bytes) -> bytes",
    [`EthLib.Networking.Rlpx.FrameError], some "RlpxError"⟩,
  ⟨"block_validate_header", `EthLib.Execution.Blocks.Exports.validateHeaderExport,
    "(parent_fork: str, fork: str, parent: bytes, header: bytes, " ++
      "blob_schedules: list[tuple[int, int, int, int]]) -> None",
    [`EthLib.Serialization.Rlp.RlpError, `EthLib.Execution.Blocks.BlockError], some "BlockError"⟩,
  ⟨"block_check_header", `EthLib.Execution.Blocks.Exports.checkHeaderExport,
    "(parent_fork: str, fork: str, parent: bytes, header: bytes, " ++
      "blob_schedules: list[tuple[int, int, int, int]]) -> None",
    [`EthLib.Serialization.Rlp.RlpError, `EthLib.Execution.Blocks.BlockError], some "BlockError"⟩,
  ⟨"block_dao_extra_data_valid", `EthLib.Execution.Blocks.Exports.daoExtraDataValidExport,
    "(dao_block: int, fork: str, header: bytes) -> bool",
    [`EthLib.Serialization.Rlp.RlpError], some "BlockError"⟩,
  ⟨"state_transition", `EthLib.Execution.Blocks.Exports.stateTransitionExport,
    "(config: dict[str, Any], state: bytes, recent: list[tuple[str, bytes, list[bytes]]], " ++
      "fork: str, block: bytes, check_seal: bool) -> tuple[bytes, bytes]",
    [`EthLib.Execution.Blocks.BlockError], some "BlockError"⟩,
  ⟨"apply_block_access_list", `EthLib.Execution.Blocks.Exports.applyBlockAccessListExport,
    "(state: bytes, block_access_list: bytes) -> tuple[bytes, bytes]",
    [`EthLib.Serialization.Rlp.RlpError], some "BlockError"⟩,
  ⟨"genesis_block", `EthLib.Execution.Blocks.Exports.genesisExport,
    "(fork: str, params: tuple[bytes, int, int, int, bytes, bytes, bytes, int, int, int], " ++
      "state: bytes) -> bytes",
    [`EthLib.Execution.Blocks.BlockError], some "BlockError"⟩,
  ⟨"genesis_block_of_file", `EthLib.Execution.Blocks.Exports.genesisOfFileExport,
    "(fork: str, file: dict[str, Any]) -> bytes",
    [`EthLib.Execution.Blocks.BlockError], some "BlockError"⟩,
  ⟨"precompile_run", `EthLib.Execution.Evm.Precompiles.Exports.runExport,
    "(fork: str, address: int, data: bytes, gas: int) -> bytes",
    [`EthLib.Execution.Evm.Precompiles.PrecompileError], some "PrecompileError"⟩,
  ⟨"precompile_price", `EthLib.Execution.Evm.Precompiles.Exports.priceExport,
    "(fork: str, address: int, data: bytes) -> int",
    [], some "PrecompileError"⟩,
  ⟨"state_root", `EthLib.Execution.State.Exports.stateRootExport,
    "(state: bytes) -> bytes",
    [`EthLib.Execution.State.StateInputError], some "StateError"⟩,
  ⟨"state_withdrawals_root", `EthLib.Execution.State.Exports.withdrawalsRootExport,
    "(fork: str, state: bytes, block: bytes) -> bytes",
    [`EthLib.Execution.State.StateInputError, `EthLib.Execution.State.StateError],
    some "StateError"⟩,
  ⟨"state_dao_fork_root", `EthLib.Execution.State.Exports.daoForkRootExport,
    "(state: bytes) -> bytes",
    [`EthLib.Execution.State.StateInputError, `EthLib.Execution.State.StateError],
    some "StateError"⟩,
  ⟨"state_rewards_root", `EthLib.Execution.State.Exports.rewardsRootExport,
    "(forks: bytes, state: bytes, block: bytes) -> bytes",
    [`EthLib.Execution.State.StateInputError, `EthLib.Execution.State.StateError],
    some "StateError"⟩,
  ⟨"mainnet_active_fork", `EthLib.Base.ChainConfig.Exports.mainnetActiveForkExport,
    "(number: int, timestamp: int) -> str | None",
    [], some "ChainError"⟩,
  ⟨"hoodi_active_fork", `EthLib.Base.ChainConfig.Exports.hoodiActiveForkExport,
    "(number: int, timestamp: int) -> str | None",
    [], some "ChainError"⟩,
  ⟨"sepolia_active_fork", `EthLib.Base.ChainConfig.Exports.sepoliaActiveForkExport,
    "(number: int, timestamp: int) -> str | None",
    [], some "ChainError"⟩,
  ⟨"chain_config", `EthLib.Base.ChainConfig.Exports.chainConfigExport,
    "(name: str) -> dict[str, Any]",
    [], some "ChainError"⟩,
  ⟨"active_fork", `EthLib.Base.ChainConfig.Exports.activeForkExport,
    "(config: dict[str, Any], number: int, timestamp: int) -> str | None",
    [], some "ChainError"⟩,
  ⟨"execution_blob_schedule", `EthLib.Base.ChainConfig.Exports.executionBlobScheduleExport,
    "(base: dict[str, Any], config: dict[str, Any], number: int, timestamp: int) -> " ++
      "tuple[int, int, int] | None",
    [`EthLib.Base.ChainConfig.File.Error], some "ChainError"⟩,
  ⟨"write_execution_config", `EthLib.Base.ChainConfig.Exports.writeExecutionConfigExport,
    "(config: dict[str, Any]) -> dict[str, Any]",
    [], some "ChainError"⟩,
  ⟨"engine_new_payload", `EthLib.Engine.Exports.newPayloadExport,
    "(config: dict[str, Any], request: dict[str, Any]) -> dict[str, Any]",
    [`EthLib.Engine.EngineError], some "EngineError"⟩,
  ⟨"engine_jwt_build", `EthLib.Engine.Exports.jwtBuildExport,
    "(secret: bytes, issued_at: int) -> str",
    [`EthLib.Engine.Jwt.JwtError], some "JwtError"⟩,
  ⟨"engine_jwt_check", `EthLib.Engine.Exports.jwtCheckExport,
    "(secret: bytes, token: str, clock: int) -> bool", [], some "JwtError"⟩,
  ⟨"engine_new_payload_on_chain", `EthLib.Engine.Exports.newPayloadOnChainExport,
    "(config: dict[str, Any], state: bytes, recent: list[tuple[str, bytes, list[bytes]]], " ++
      "terminal_total_difficulty: int, total_difficulty: int, " ++
      "request: dict[str, Any]) -> tuple[dict[str, Any], bytes, bytes] | " ++
      "tuple[dict[str, Any], None, None]",
    [`EthLib.Engine.EngineError], some "EngineError"⟩,
  ⟨"engine_build_payload", `EthLib.Engine.Exports.buildPayloadExport,
    "(config: dict[str, Any], state: bytes, recent: list[tuple[str, bytes, list[bytes]]], " ++
      "method: str, attributes: dict[str, Any], fee_recipient: bytes, extra_data: bytes, " ++
      "target_gas_limit: int, transactions: list[bytes]) -> tuple[bytes, bytes, list[bytes], int]",
    [`EthLib.Engine.EngineError, `EthLib.Engine.PayloadError,
      `EthLib.Execution.Blocks.BlockError], some "EngineError"⟩,
  ⟨"engine_forkchoice_updated", `EthLib.Engine.Exports.forkchoiceUpdatedExport,
    "(config: dict[str, Any], tree: list[dict[str, Any]], finalized: str | None, " ++
      "terminal_total_difficulty: int, request: dict[str, Any]) -> dict[str, Any]",
    [`EthLib.Engine.EngineError], some "EngineError"⟩,
  ⟨"engine_get_blobs", `EthLib.Engine.Exports.getBlobsExport,
    "(pool: list[tuple[bytes, bytes | None, bytes | None, " ++
      "list[tuple[bytes, bytes] | None] | None]], serving: bool, max_request: int, " ++
      "fork: str, request: dict[str, Any]) -> list[dict[str, Any] | None] | None",
    [`EthLib.Engine.EngineError], some "EngineError"⟩,
  ⟨"engine_get_payload", `EthLib.Engine.Exports.getPayloadExport,
    "(config: dict[str, Any], store: list[tuple[bytes, str, bytes, bytes, list[bytes], int, " ++
      "list[bytes], bool, bytes | None]], request: dict[str, Any]) -> dict[str, Any]",
    [`EthLib.Engine.EngineError], some "EngineError"⟩,
  ⟨"engine_get_payload_bodies", `EthLib.Engine.Exports.payloadBodiesExport,
    "(store: list[tuple[bytes, int | None, str, list[bytes], " ++
      "list[tuple[int, int, bytes, int]] | None, bytes | None]], latest: int, " ++
      "max_request: int, request: dict[str, Any]) -> list[dict[str, Any] | None]",
    [`EthLib.Engine.EngineError], some "EngineError"⟩,
  ⟨"engine_new_payload_routes", `EthLib.Engine.Exports.newPayloadRoutesExport,
    "(config: dict[str, Any], preset: str, fork: str, request: bytes) -> " ++
      "tuple[list[Any] | None, str | None, int | None, bool]",
    [], some "EngineError"⟩,
  ⟨"engine_read_payload_status", `EthLib.Engine.Exports.readPayloadStatusExport,
    "(status: dict[str, Any]) -> tuple[PayloadStatusName, bytes | None, str | None]",
    [`EthLib.Engine.EngineError], some "EngineError"⟩,
  ⟨"engine_read_forkchoice_response", `EthLib.Engine.Exports.readForkchoiceResponseExport,
    "(response: dict[str, Any]) -> " ++
      "tuple[ForkchoiceStatusName, bytes | None, str | None, bytes | None]",
    [`EthLib.Engine.EngineError], some "EngineError"⟩,
  ⟨"engine_read_get_payload_result", `EthLib.Engine.Exports.readGetPayloadResultExport,
    "(method: str, fork: str, result: dict[str, Any]) -> dict[str, Any]",
    [`EthLib.Engine.EngineError], some "EngineError"⟩,
  ⟨"engine_read_payload_bodies_result", `EthLib.Engine.Exports.readPayloadBodiesResultExport,
    "(method: str, result: Any) -> list[dict[str, Any] | None]",
    [`EthLib.Engine.EngineError], some "EngineError"⟩,
  ⟨"engine_read_get_blobs_result", `EthLib.Engine.Exports.readGetBlobsResultExport,
    "(method: str, result: Any) -> list[dict[str, Any] | None] | None",
    [`EthLib.Engine.EngineError], some "EngineError"⟩,
  ⟨"engine_exchange_transition_configuration",
    `EthLib.Engine.Exports.exchangeTransitionConfigurationExport,
    "(terminal_total_difficulty: int, terminal_block_hash: bytes, terminal_block_number: int, " ++
      "request: dict[str, Any]) -> dict[str, Any]",
    [`EthLib.Engine.EngineError], some "EngineError"⟩,
  ⟨"engine_run_node", `EthLib.Engine.Exports.runNodeExport,
    "(config: dict[str, Any], state: bytes, anchor: tuple[str, bytes, list[bytes]], " ++
      "terminal_total_difficulty: int, total_difficulty: int, requests: list[dict[str, Any]]) " ++
      "-> list[dict[str, Any]]",
    [`EthLib.Engine.EngineError], some "EngineError"⟩,
  ⟨"engine_exchange_capabilities", `EthLib.Engine.Exports.exchangeCapabilitiesExport,
    "(request: dict[str, Any]) -> list[str]",
    [`EthLib.Engine.EngineError], some "EngineError"⟩,
  ⟨"engine_get_client_version", `EthLib.Engine.Exports.getClientVersionExport,
    "(code: str, name: str, version: str, commit: bytes, request: dict[str, Any]) " ++
      "-> list[dict[str, str]]",
    [`EthLib.Engine.EngineError], some "EngineError"⟩,
  ⟨"engine_error_object", `EthLib.Engine.Exports.errorObjectExport,
    "(code: int) -> str",
    [], some "EngineError"⟩,
  ⟨"engine_rewrite_params", `EthLib.Engine.Exports.rewriteParamsExport,
    "(method: str, params: list[Any]) -> list[Any]",
    [`EthLib.Engine.EngineError], some "EngineError"⟩,
  ⟨"engine_prepare_execution_payload", `EthLib.Engine.Exports.prepareExecutionPayloadExport,
    "(name: str, fork: str, state: bytes, config: dict[str, Any] | None, " ++
      "safe_block_hash: bytes, finalized_block_hash: bytes, suggested_fee_recipient: bytes, " ++
      "pow_chain: list[bytes]) -> dict[str, Any] | None",
    [`EthLib.Consensus.ProposerError], some "ProposerError"⟩,
  ⟨"engine_prepare_execution_payload_gloas",
    `EthLib.Engine.Exports.prepareExecutionPayloadGloasExport,
    "(name: str, fork: str, anchor_state: bytes, anchor_block: bytes, " ++
      "steps: list[ForkChoiceStep], head_root: bytes, head_status: int, state: bytes, " ++
      "safe_block_hash: bytes, suggested_fee_recipient: bytes, target_gas_limit: int, " ++
      "custody_columns: bytes | None, verify: bool, config: dict[str, Any] | None) " ++
      "-> dict[str, Any]",
    [`EthLib.Consensus.ProposerError], some "ProposerError"⟩,
  ⟨"engine_payload_attributes_event", `EthLib.Engine.Exports.payloadAttributesEventExport,
    "(name: str, fork: str, state: bytes, config: dict[str, Any] | None, " ++
      "safe_block_hash: bytes, finalized_block_hash: bytes, suggested_fee_recipient: bytes, " ++
      "pow_chain: list[bytes], terminal_number: int) -> tuple[str, str] | None",
    [`EthLib.Consensus.ProposerError], some "ProposerError"⟩,
  ⟨"engine_payload_attributes_event_gloas",
    `EthLib.Engine.Exports.payloadAttributesEventGloasExport,
    "(name: str, fork: str, anchor_state: bytes, anchor_block: bytes, " ++
      "steps: list[ForkChoiceStep], head_root: bytes, head_status: int, state: bytes, " ++
      "safe_block_hash: bytes, suggested_fee_recipient: bytes, target_gas_limit: int, " ++
      "verify: bool, config: dict[str, Any] | None) -> tuple[str, str]",
    [`EthLib.Consensus.ProposerError], some "ProposerError"⟩,
  ⟨"engine_finalized_execution_block_hash",
    `EthLib.Engine.Exports.finalizedExecutionBlockHashExport,
    "(name: str, fork: str, anchor_state: bytes, anchor_block: bytes, " ++
      "steps: list[ForkChoiceStep], verify: bool, config: dict[str, Any] | None) -> bytes",
    [`EthLib.Consensus.ForkChoiceError], some "ForkChoiceError"⟩,
  ⟨"rpc_read_param", `EthLib.Execution.Rpc.Exports.readParamExport,
    "(schema: str, value: object) -> int | bytes | BlockParam",
    [], some "RpcError"⟩,
  ⟨"rpc_error_groups", `EthLib.Execution.Rpc.Exports.errorGroupsExport,
    "() -> list[tuple[str, tuple[SignedCode, SignedCode] | None, " ++
      "list[tuple[SignedCode, str]]]]",
    [], some "RpcError"⟩,
  ⟨"rpc_pruned_history_unavailable",
    `EthLib.Execution.Rpc.Exports.prunedHistoryUnavailableExport,
    "() -> tuple[SignedCode, str]",
    [], some "RpcError"⟩,
  ⟨"rpc_serve", `EthLib.Execution.Rpc.Exports.serveExport,
    "(view: tuple[dict[str, Any], bytes, list[tuple[str, bytes]], tuple[bytes, bytes, bytes], " ++
      "int, bool], numbers: list[int], requests: list[str]) -> list[str | None]",
    [`EthLib.Execution.Blocks.BlockError], some "RpcError"⟩,
  ⟨"rpc_serve_filters", `EthLib.Execution.Rpc.Exports.serveFiltersExport,
    "(steps: list[tuple[tuple[dict[str, Any], bytes, list[tuple[str, bytes]], " ++
      "tuple[bytes, bytes, bytes], int, bool], list[bytes], list[str]]]) -> " ++
      "list[list[str | None]]",
    [`EthLib.Execution.Blocks.BlockError], some "RpcError"⟩,
  ⟨"rpc_serve_testing", `EthLib.Engine.Exports.serveTestingExport,
    "(view: tuple[dict[str, Any], bytes, list[tuple[str, bytes]], tuple[bytes, bytes, bytes], " ++
      "int, bool], pruned: list[int], requests: list[str]) -> list[str | None]",
    [`EthLib.Execution.Blocks.BlockError], some "RpcError"⟩,
  ⟨"rpc_serve_subscriptions", `EthLib.Execution.Rpc.Exports.serveSubscriptionsExport,
    "(steps: list[tuple[tuple[dict[str, Any], bytes, list[tuple[str, bytes]], " ++
      "tuple[bytes, bytes, bytes], int, bool], list[str], list[str]]]) -> " ++
      "list[tuple[list[str], list[str | None]]]",
    [`EthLib.Execution.Blocks.BlockError], some "RpcError"⟩,
  ⟨"rpc_encode_block_access_list", `EthLib.Execution.Rpc.Exports.encodeBlockAccessListExport,
    "(value: object) -> bytes", [], some "RpcError"⟩,
  ⟨"rpc_apply_overrides", `EthLib.Execution.Rpc.Exports.applyOverridesExport,
    "(state: bytes, overrides: object) -> bytes",
    [`EthLib.Execution.State.StateInputError], some "RpcError"⟩,
  ⟨"rpc_serve_pool", `EthLib.Execution.Rpc.Exports.servePoolExport,
    "(view: tuple[dict[str, Any], bytes, list[tuple[str, bytes]], tuple[bytes, bytes, bytes], " ++
      "int, bool], pool: list[str], requests: list[str]) -> list[str | None]",
    [`EthLib.Execution.Blocks.BlockError], some "RpcError"⟩,
  ⟨"pyvalue_echo", `EthLib.Exports.pyValueEcho,
    "(value: object) -> object",
    [], some "BindingError"⟩
]

/-- The table as plain data, which the generator reads without the structure.

Each entry is the method, the operation, the signature, the error types and the error class. -/
def bindingsData : List (String × String × String × List String × Option String) :=
  bindings.map fun b =>
    (b.method, b.operation.toString, b.signature, b.errors.map (·.toString), b.errorClass)

end EthLib.Exports
