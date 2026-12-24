module

public import EthLib.Networking.Discv5.Distance
public import EthLib.Serialization.Rlp.Codec

/-!
# `Networking.Discv5.Table`

The node table of discv5: 256 k-buckets, one for each logarithmic distance from 1 to 256.

The sources are the sections Node Table and Table Maintenance In Practice of [the theory spec].

All 256 buckets are kept, and the strongly recommended replacement cache is not modelled.

[the theory spec]: https://github.com/ethereum/devp2p/blob/9a2eb4d5b9f652063eb28e55753fb877a311e07d/discovery/discv5/discv5-theory.md#node-table
-/

@[expose] public section

namespace EthLib.Networking.Discv5

open EthLib.Serialization.Rlp

/-- The number of entries that a k-bucket holds at most, `k = 16` of [§Node Table][table].

[table]: https://github.com/ethereum/devp2p/blob/9a2eb4d5b9f652063eb28e55753fb877a311e07d/discovery/discv5/discv5-theory.md#node-table -/
def K_BUCKET_SIZE : Nat := 16

/-- The number of k-buckets, one for each `0 ≤ i < 256` of [§Node Table][table].

[table]: https://github.com/ethereum/devp2p/blob/9a2eb4d5b9f652063eb28e55753fb877a311e07d/discovery/discv5/discv5-theory.md#node-table -/
def BUCKET_COUNT : Nat := 256

/-- The bucket of a node ID in the table of the node `self`, or none for `self` itself. -/
def bucketIndex (self id : NodeId) : Option (Fin BUCKET_COUNT) :=
  let d := logDistance self id
  -- The source keeps a bucket `i` for the nodes at logarithmic distance `i`, for `0 ≤ i < 256`.
  --
  -- Not in the source: EthLib's logarithmic distance is a bit length, from 1 to 256.
  --
  -- Read with it, bucket 0 would hold only the own ID and distance 256 would have no bucket.
  --
  -- So bucket `i` holds the nodes at logarithmic distance `i + 1`.
  --
  -- The own ID is at distance 0 and has no bucket.
  --
  -- A logarithmic distance is at most 256, so the upper bound holds for every other ID.
  if h : 0 < d ∧ d ≤ BUCKET_COUNT then some ⟨d - 1, by omega⟩ else none

/-- A node of the table: its ID, its record and its liveness flag. -/
structure Entry where
  /-- The node ID. -/
  id : NodeId
  /-- The node record, as the RLP item that a NODES message carries. -/
  record : Item
  /-- Whether the node has ever successfully responded to a PING request.

  It is the flag of [§Table Maintenance In Practice][maintenance], which FINDNODE answers read.

  [maintenance]: https://github.com/ethereum/devp2p/blob/9a2eb4d5b9f652063eb28e55753fb877a311e07d/discovery/discv5/discv5-theory.md#table-maintenance-in-practice -/
  verified : Bool
  deriving DecidableEq

/-- A k-bucket: at most 16 entries, from the least recently seen to the most recently seen.

The spec adds a new node "as the first entry", yet puts the most recently seen at the tail.

EthLib follows the order of the entries, so a new node goes to the tail. -/
structure Bucket where
  /-- The entries, the least recently seen first. -/
  entries : List Entry
  /-- A k-bucket contains up to 16 node entries. -/
  length_le : entries.length ≤ K_BUCKET_SIZE

/-- What an insertion gives: the new bucket or table, or the entry to revalidate. -/
inductive InsertResult (α : Type) where
  /-- The bucket or table once the node is seen; for the own ID, the table is unchanged. -/
  | updated (result : α)
  /-- The bucket is full, so the least recently seen entry must answer a PING first. -/
  | full (oldest : Entry)

/-- The same result, with the bucket or table transformed. -/
def InsertResult.map {α β : Type} (f : α → β) : InsertResult α → InsertResult β
  | .updated result => .updated (f result)
  | .full oldest => .full oldest

namespace Bucket

/-- The bucket with no entry. -/
def empty : Bucket := { entries := [], length_le := Nat.zero_le _ }

/-- The bucket without the entries of a node ID. -/
def remove (b : Bucket) (id : NodeId) : Bucket :=
  { entries := b.entries.filter (·.id != id),
    length_le := Nat.le_trans (List.length_filter_le _ _) b.length_le }

/-- The bucket after a node is seen: added at the tail when there is room.

A full bucket stays, and gives back its least recently seen entry, which must be revalidated. -/
def insert (b : Bucket) (e : Entry) : InsertResult Bucket :=
  -- A node seen again is now the most recently seen, so it leaves its place.
  let previous := b.entries.find? (·.id == e.id)
  let rest := b.remove e.id
  -- With less than `k` entries, the node is added at the tail, the source's "first entry".
  if h : rest.entries.length < K_BUCKET_SIZE then
    -- Not in the source: the record seen last replaces the stored one, with no check of `seq`.
    --
    -- A node that has ever responded to a PING keeps its flag.
    let entry := { e with verified := previous.any (·.verified) || e.verified }
    .updated { entries := rest.entries ++ [entry], length_le := by simp; omega }
  -- With `k` entries, the least recently seen node, at the head, needs to be revalidated.
  else .full (rest.entries.head fun hnil => by simp [hnil, K_BUCKET_SIZE] at h)

/-- The bucket after a dead node is dropped and a new node is seen.

The spec does not fix how a node is found dead, so the dead node is an argument. -/
def evict (b : Bucket) (dead : NodeId) (e : Entry) : Bucket :=
  -- If no reply is received from the least recently seen node, it is removed.
  --
  -- Not in the source: any node of the bucket found dead may be dropped, not only that one.
  --
  -- A dead node that is also the new node comes back without its flag.
  let rest := b.remove dead
  -- The new node is then added at the tail, the source's "front of the bucket".
  match rest.insert e with
  | .updated result => result
  -- Not in the source: a bucket still full without the dead node and the new node stays.
  | .full _ => rest

end Bucket

/-- The node table of the node `self`: bucket `i` holds the nodes at logarithmic distance `i + 1`.
-/
structure Table where
  /-- The node ID of the node that keeps the table. -/
  self : NodeId
  /-- The k-buckets, by index. -/
  buckets : Vector Bucket BUCKET_COUNT

namespace Table

/-- The table of the node `self` with no entry. -/
def empty (self : NodeId) : Table :=
  { self, buckets := Vector.replicate BUCKET_COUNT Bucket.empty }

/-- The table after a node is seen, or the entry to revalidate when its bucket is full. -/
def insert (t : Table) (e : Entry) : InsertResult Table :=
  match bucketIndex t.self e.id with
  -- Not in the source: the own ID has no bucket, so the table stays.
  | none => .updated t
  -- The node goes to the bucket of its distance.
  | some i => (t.buckets[i].insert e).map fun b => { t with buckets := t.buckets.set i b }

/-- The table after a dead node is dropped from the bucket of a new node, and the new node seen.
-/
def evict (t : Table) (dead : NodeId) (e : Entry) : Table :=
  match bucketIndex t.self e.id with
  -- Not in the source: the own ID has no bucket, so the table stays.
  | none => t
  -- The dead node is looked for in the bucket of the new node.
  | some i => { t with buckets := t.buckets.set i (t.buckets[i].evict dead e) }

end Table

end EthLib.Networking.Discv5
