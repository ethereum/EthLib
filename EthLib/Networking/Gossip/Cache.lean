module

public import EthLib.Base.Bytes
public import EthLib.Networking.Gossip.Rpc
public import Std.Data.ExtTreeMap

/-!
# `Networking.Gossip.Cache`

The two caches of a gossipsub router: the message cache and the seen cache.

The source is [gossipsub v1.0, section Message Cache][mcache].

[mcache]: https://github.com/libp2p/specs/blob/dbb98ec63ed3e371e56151dfea694319ab65ed87/pubsub/gossipsub/gossipsub-v1.0.md#message-cache
-/

@[expose] public section

namespace EthLib.Networking.Gossip

/-- The ID of a message on the consensus layer: 20 bytes. -/
abbrev MessageId := Vector UInt8 20

/-- The bytes of a message ID, as the IHAVE and IWANT messages carry them. -/
def MessageId.toBytes (id : MessageId) : ByteArray :=
  Base.bytesOfVector id

/-- The message ID of some bytes, if there are exactly 20 of them. -/
def MessageId.ofBytes? (bytes : ByteArray) : Option MessageId :=
  Base.exactBytes? 20 bytes

/-- The message cache: its history windows, one per heartbeat, and the messages they hold.

It keeps whole messages, each under its ID, with lookups logarithmic in the size of the cache. -/
structure MessageCache where
  /-- The windows, the newest first; each lists the IDs put into it, with their topics. -/
  windows : List (List (MessageId × String)) := [[]]
  /-- The number of shifts so far, which numbers the current window. -/
  shifts : Nat := 0
  /-- The newest message of each ID, with the number of the window it was put into. -/
  messages : Std.ExtTreeMap MessageId (Message × Nat) compare := ∅
  deriving DecidableEq

/-- The cache keeps every ID of a window in its map, with a window number no older than it.

The window at position `p`, the newest at 0, is numbered `shifts - p` when the router built it.

The rule covers gossip; it does not bound the map by the windows.

The default cache has it, and `put` and `shift` keep it. -/
def MessageCache.WellFormed (cache : MessageCache) : Prop :=
  ∀ p w, cache.windows[p]? = some w → ∀ e ∈ w,
    ∃ v, cache.messages[e.1]? = some v ∧ cache.shifts ≤ v.2 + p

/-- The cache with a message added to the current window. -/
def MessageCache.put (cache : MessageCache) (id : MessageId) (m : Message) : MessageCache :=
  -- Message Cache, put: the message joins the current window, the newest one.
  --
  -- A later put of the same ID replaces its message.
  { cache with
    windows := match cache.windows with
      | [] => [[(id, m.topic)]]
      | window :: older => ((id, m.topic) :: window) :: older
    messages := cache.messages.insert id (m, cache.shifts) }

/-- The newest message of an ID in the cache, if any. -/
def MessageCache.get (cache : MessageCache) (id : MessageId) : Option Message :=
  -- Message Cache, get: the message of the ID, if it is still in a window.
  (cache.messages[id]?).map (·.1)

/-- The IDs of the messages of a topic in the newest windows, at most the gossip count of them. -/
def MessageCache.gossipIds (cache : MessageCache) (gossip : Nat) (topic : String) :
    List MessageId :=
  -- Message Cache, gossip IDs: the IDs of the topic in the gossip count of newest windows.
  --
  -- So a message is told of in gossip only while fewer shifts ran than the gossip count.
  --
  -- EthLib tells only of IDs whose message the cache still holds.
  --
  -- A well-formed cache holds every ID of its windows, so this drops none there.
  ((cache.windows.take gossip).flatten.filter fun e =>
    e.2 = topic && (cache.messages[e.1]?).isSome).map (·.1)

/-- The cache with a new empty window, keeping at most the history length of windows. -/
def MessageCache.shift (cache : MessageCache) (len : Nat) : MessageCache :=
  -- Message Cache, shift: a new current window, and the windows past the history length go.
  --
  -- So a message stays as many heartbeats as the history length.
  --
  -- A message put into window `n` stays while `n + len` is above the new window number.
  let shifts := cache.shifts + 1
  { windows := ([] :: cache.windows).take len
    shifts
    messages := cache.messages.filter fun _ e => shifts < e.2 + len }

/-- The seen cache: for each message ID seen, the time in milliseconds when it was last inserted.

It keeps each ID until a lifetime ends, with lookups logarithmic in the size of the cache.

A caller passes the seen-cache parameter, in seconds, times 1000 as the lifetime.

The source calls it a timed least-recently-used cache, and does not say if a lookup refreshes it. -/
structure SeenCache where
  /-- The latest time of insertion of each ID. -/
  times : Std.ExtTreeMap MessageId Nat compare := ∅
  deriving DecidableEq

/-- Whether the cache holds an ID whose latest insertion is at a time or later. -/
def SeenCache.Holds (cache : SeenCache) (id : MessageId) (t : Nat) : Prop :=
  ∃ u, cache.times[id]? = some u ∧ t ≤ u

/-- Whether an ID was inserted less than the lifetime before now, both in milliseconds. -/
def SeenCache.contains (cache : SeenCache) (now ttlMs : Nat) (id : MessageId) : Bool :=
  -- Seen recently: inserted at a time `t` with `now < t + ttl`, for the lifetime `ttl`.
  --
  -- The latest insertion decides, since a later time keeps the ID longer.
  match cache.times[id]? with
  | some t => now < t + ttlMs
  | none => false

/-- The cache with an ID inserted now. -/
def SeenCache.insert (cache : SeenCache) (now : Nat) (id : MessageId) : SeenCache :=
  -- The entry keeps the latest time of its insertions; EthLib never refreshes it on a lookup.
  ⟨cache.times.insert id (max ((cache.times[id]?).getD now) now)⟩

/-- The cache without the entries inserted at least the lifetime before now. -/
def SeenCache.expire (cache : SeenCache) (now ttlMs : Nat) : SeenCache :=
  -- An entry inserted at `t` stays while `now < t + ttl`, as a lookup reads it.
  ⟨cache.times.filter fun _ t => now < t + ttlMs⟩

end EthLib.Networking.Gossip
