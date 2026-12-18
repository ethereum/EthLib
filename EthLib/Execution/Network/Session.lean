module

public import EthLib.Base.List
public import EthLib.Execution.Network.Message

/-!
# `Execution.Network.Session`

The rules of an eth session, from [`execution/eth.md`][eth], and when snap may run beside it.

[eth]: https://github.com/ethereum/devp2p/blob/9a2eb4d5b9f652063eb28e55753fb877a311e07d/execution/eth.md

The ban on the broadcast of a blob transaction comes from [EIP-4844][eip-4844].

[eip-4844]: https://eips.ethereum.org/EIPS/eip-4844#networking

The source leaves some reactions open, and the session decides none of them:

- a second Status from the peer gets its own error;
- a response that answers no pending request gets its own error;
- a snap message on a connection without eth is only flagged, by the check of shared capabilities;
- a peer that sends a transaction twice, or back to this node, is accepted;
- a peer that sends a blob transaction in Transactions, against that ban, is accepted.

The session also turns a should of Transaction Exchange into a rule.

No Transactions message holds a transaction that the peer announced before it.
-/

@[expose] public section

namespace EthLib.Execution.Network

open EthLib.Base
open EthLib.Networking.Devp2p
open EthLib.Serialization.Rlp

/-- What this node knows of an eth session with one peer.

The session reads every message, sent or received, as one of its negotiated version.

The decoder of that version gives such messages, and the session does not check it again. -/
structure EthSession where
  /-- The negotiated version. -/
  version : EthVersion
  /-- The Status of the peer, none until it arrives. -/
  remoteStatus : Option Status
  /-- Whether this node has sent its own Status. -/
  statusSent : Bool
  /-- The requests this node sent that no response has answered yet, oldest first.

  A response repeats the request ID of a request of this node.

  The section Protocol Messages says so. -/
  pendingRequests : List Message
  /-- The hashes of the transactions this node sent in Transactions or PooledTransactions.

  A node must not send a transaction twice to one peer, nor back to the peer it came from.

  The section Transactions (0x02) states this rule.

  So the session keeps the hashes it sends and receives. -/
  sentTxs : List Hash32
  /-- The hashes of the transactions the peer sent in Transactions or PooledTransactions. -/
  receivedTxs : List Hash32
  /-- The hashes of the transactions the peer announced in NewPooledTransactionHashes.

  A node should never send a transaction back to a peer that it can determine already knows of it.

  The section Transaction Exchange recommends this, and an announcement shows that knowledge.

  The session keeps every announced hash; the source says a node usually remembers recent ones.
  -/
  announcedTxs : List Hash32

/-- The session at its start, before any message, on a negotiated version. -/
def EthSession.init (version : EthVersion) : EthSession :=
  ⟨version, none, false, [], [], [], []⟩

/-- The hashes that this node sent, and that the peer sent or announced.

The hashes that this node announced are not among them.

They sit in a search tree, so each test costs a logarithm. -/
def EthSession.knownTxs (session : EthSession) : Std.TreeSet Hash32 :=
  Std.TreeSet.ofList (session.sentTxs ++ session.receivedTxs ++ session.announcedTxs)

/-- What a node does with a message that the session accepts. -/
inductive EthVerdict where
  /-- The node handles the message. -/
  | accept
  /-- The node drops the message, as the source asks of NewBlockHashes and NewBlock. -/
  | discard
  deriving DecidableEq, Repr

/-- Every way the session rejects a received message. -/
inductive EthSessionError where
  /-- The message with ID `id`, not a Status, came before the peer's Status. -/
  | beforeStatus (id : Nat)
  /-- The peer's Status fails the checks of a Status. -/
  | badStatus (error : StatusError)
  /-- A second Status came in an active session.

  The source fixes no reaction to it. -/
  | secondStatus
  /-- A response repeats a request ID that no pending request of the same type has.

  The source fixes no reaction to it in general.

  The section Cells (0x15) asks to disconnect a peer that sends elements it was not asked for. -/
  | unsolicited (requestId : UInt64)
  /-- A BlockRangeUpdate announces a range that starts after it ends. -/
  | badRange (earliest latest : Nat)
  deriving DecidableEq, Repr

/-- The stable code of an error, one per constructor, for the C exports.

A refused Status carries the code of its own error, from 101.

The other codes start at 701, above every code of the other errors of the eth messages.

Code 705 stays unused, so that no code takes another meaning.

A new constructor takes a new code, so that each code keeps its meaning. -/
def EthSessionError.code : EthSessionError → UInt32
  | .beforeStatus _ => 701
  | .badStatus e => e.code
  | .secondStatus => 702
  | .unsolicited _ => 703
  | .badRange .. => 704

namespace Message

/-- The request ID of a response, and none for every other message. -/
def responseId? : Message → Option UInt64
  | blockHeaders i _ | blockBodies i _ | pooledTransactions i _ | receipts i _ _
  | blockAccessLists i _ | cells i _ _ _ => some i
  | _ => none

/-- Whether a message is a request, which asks the peer for a response. -/
def isRequest : Message → Bool
  | getBlockHeaders .. | getBlockBodies .. | getPooledTransactions .. | getReceipts ..
  | getBlockAccessLists .. | getCells .. => true
  | _ => false

/-- The hashes of the transactions that a Transactions or PooledTransactions message holds.

They are the hashes at the fork `fork`.

Every other message holds none. -/
def transactionHashes (fork : Fork) : Message → List Hash32
  | transactions txs | pooledTransactions _ txs => txs.map (wireHash fork)
  | _ => []

/-- The hashes that a NewPooledTransactionHashes message announces.

Every other message announces none. -/
def announcedHashes : Message → List Hash32
  | newPooledTransactionHashes a => a.lists.2.2
  | _ => []

end Message

/--
The session after the peer sends the message `m`, and what to do with the message.

The node has the schedule `s`, and its head has a block number, a timestamp and the fork `fork`.

The transactions are read at the fork of the head, EthLib's choice, since the source names none.

The content of a response is checked apart, by the checks of each message.
-/
def receiveEth (s : ForkSchedule) (number timestamp : Nat) (fork : Fork) (session : EthSession)
    (m : Message) : Except EthSessionError (EthSession × EthVerdict) := do
  match session.remoteStatus with
  -- The section Basic Operation asks each side to send Status first.
  --
  -- Basic Operation: before the peer's Status, only a Status that passes its checks.
  | none =>
    let .status status := m | throw (.beforeStatus m.id)
    (checkStatus session.version s number timestamp status).mapError .badStatus
    return ({ session with remoteStatus := some status }, .accept)
  -- The session is active once the peer's Status has arrived, and any other message may then come.
  | some _ =>
    match m with
    -- A second Status gets its own error; the source fixes no reaction to it.
    | .status _ => throw .secondStatus
    -- The sections NewBlockHashes and NewBlock ask a proof-of-stake node to discard them.
    --
    -- The session is that of a proof-of-stake network.
    --
    -- EIP-3675: past the merge, which the session assumes, NewBlockHashes and NewBlock are dropped.
    --
    -- eth.md asks to disconnect a peer that keeps sending them, but sets no count.
    --
    -- So the session only discards each such message.
    | .newBlockHashes _ | .newBlock .. => return (session, .discard)
    -- BlockRangeUpdate: a peer with `earliest > latest` should be disconnected.
    --
    -- A node must also take care not to drop all syncing peers for their BlockRangeUpdate alone.
    --
    -- EthLib takes a syncing peer to announce a range in order that does not reach the head.
    --
    -- The session rejects only a range out of order, so it drops no peer for how far it reaches.
    | .blockRangeUpdate r =>
      if r.Valid then return (session, .accept) else throw (.badRange r.earliest r.latest)
    | _ =>
      -- A response repeats the request ID of a pending request of its type.
      --
      -- The oldest request it answers leaves the list.
      let pendingRequests ← match m.responseId? with
        | none => pure session.pendingRequests
        | some i =>
          if session.pendingRequests.any (Message.answers · m) then
            pure (session.pendingRequests.eraseP (Message.answers · m))
          else throw (.unsolicited i)
      -- The transactions that the peer sent join the received ones.
      --
      -- The hashes that the peer announced join the announced ones.
      return ({ session with
          pendingRequests
          receivedTxs := session.receivedTxs ++ m.transactionHashes fork
          announcedTxs := session.announcedTxs ++ m.announcedHashes }, .accept)

/--
The session after this node sends the message `m`, or none when the session refuses the send.

The head of this node is at the fork `fork`.

The session does not track the requests of the peer, so it does not check what a response answers.
-/
def sendEth (fork : Fork) (session : EthSession) (m : Message) : Option EthSession :=
  -- Basic Operation: Status goes first, and other messages only once the peer's Status has come.
  --
  -- This node also waits until it has sent its own.
  match m, session.statusSent && session.remoteStatus.isSome with
  -- A Status is never refused, since the source fixes no rule on a second one.
  | .status _, _ => some { session with statusSent := true }
  -- Before both Status messages, nothing else may be sent.
  | _, false => none
  -- Transactions (0x02): at least one new transaction, no resend, no relay back and no blob.
  --
  -- Transaction Exchange: none that the peer announced either; the source says should here.
  --
  -- A hash twice in one message counts as a resend; the hashes then count as sent.
  | .transactions txs, true =>
    let hashes := m.transactionHashes fork
    -- The hashes sent, received and announced so far.
    let known := session.knownTxs
    -- The message is checked for a repeat in one pass.
    if hashes ≠ [] ∧ (firstRepeated hashes).isNone ∧ hashes.all (!known.contains ·) ∧
        -- EIP-4844: a node must not automatically broadcast a blob transaction.
        --
        -- It only announces one, and sends it whole when a peer requests it.
        txs.all (mayBroadcastWire fork) then
      some { session with sentTxs := session.sentTxs ++ hashes }
    else none
  -- PooledTransactions answers a request, so a resend is not refused; its hashes count as sent.
  | .pooledTransactions .., true =>
    some { session with sentTxs := session.sentTxs ++ m.transactionHashes fork }
  -- A request joins the pending ones; any other message passes, NewBlock and NewBlockHashes too.
  --
  -- NewPooledTransactionHashes passes too, even with a hash that the peer knows.
  --
  -- The source prefers more hashes to a nonce gap, and fixes no set of hashes to leave out.
  | _, true =>
    if m.isRequest then some { session with pendingRequests := session.pendingRequests ++ [m] }
    else some session

/-- Whether these shared capabilities, with their first IDs, meet the eth requirement of snap.

`execution/snap.md` calls snap a dependent satellite of eth, in [Relation to eth][rel].

So snap needs some version of eth among the shared capabilities.

[rel]: https://github.com/ethereum/devp2p/blob/9a2eb4d5b9f652063eb28e55753fb877a311e07d/execution/snap.md#relation-to-eth
-/
def snapAllowed (offsets : List (Capability × Nat)) : Bool :=
  offsets.any fun entry => entry.1.name == ETH_NAME

/-- A message of an eth session, sent by this node or received from the peer. -/
inductive EthEvent where
  /-- This node sends the message. -/
  | sent (m : Message)
  /-- The peer sends the message. -/
  | received (m : Message)

/-- The hashes at the fork `fork` of the transactions that an event records as sent.

A sent Transactions or PooledTransactions message records its hashes, and every other event none.
-/
def EthEvent.sentHashes (fork : Fork) : EthEvent → List Hash32
  | .sent m => m.transactionHashes fork
  | .received _ => []

/-- The hashes at the fork `fork` of the transactions that an event brings from the peer. -/
def EthEvent.receivedHashes (fork : Fork) : EthEvent → List Hash32
  | .sent _ => []
  | .received m => m.transactionHashes fork

/-- The hashes that the peer announces in an event; a sent event announces none. -/
def EthEvent.announcedHashes : EthEvent → List Hash32
  | .sent _ => []
  | .received m => m.announcedHashes

/-- The session after the events in turn, or none when one is refused or rejected.

The node's head has a block number, a timestamp and the fork `fork`, under the fork schedule `s`. -/
def EthSession.run (s : ForkSchedule) (number timestamp : Nat) (fork : Fork) (session : EthSession)
    (events : List EthEvent) : Option EthSession :=
  events.foldlM (init := session) fun session event =>
    match event with
    | .sent m => sendEth fork session m
    | .received m => ((receiveEth s number timestamp fork session m).toOption).map (·.1)

end EthLib.Execution.Network
