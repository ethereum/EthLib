module

public import EthLib.Networking.Discv5.Exchange
public import EthLib.Networking.Proofs.Discv5.Identity
public import EthLib.Networking.Proofs.Discv5.Table

/-!
# `Networking.Proofs.Discv5.Exchange`

Properties of the rules that relate a discv5 answer to its request.
-/

@[expose] public section

namespace EthLib.Networking.Discv5

open EthLib.Serialization.Rlp
open EthLib.Networking.Proofs.Discv5.Identity

/-- With distance 0 alone, each record of a matching answer has the node ID of the recipient. -/
theorem nodesMatch_zero {recipient : NodeId} {records : List Item}
    (h : nodesMatch recipient [0] records = true) {item : Item} (member : item ∈ records) :
    recordNodeId item = some recipient := by
  unfold nodesMatch at h
  have hitem := List.all_eq_true.mp h item member
  split at hitem
  · rename_i id hid
    -- Only equal IDs are at logarithmic distance 0.
    simp only [List.contains_cons, List.contains_nil, Bool.or_false, beq_iff_eq] at hitem
    rw [hid, logDistance_eq_zero_iff.mp hitem]
  · cases hitem

/-- Two parts of a NODES answer match exactly when each part matches.

So an answer is checked piece by piece. -/
theorem nodesMatch_append (recipient : NodeId) (distances : List Nat) (first second : List Item) :
    nodesMatch recipient distances (first ++ second) =
      (nodesMatch recipient distances first && nodesMatch recipient distances second) := by
  simp [nodesMatch, List.all_append]

/-- Every message that a node keeps answers its request. -/
theorem answersRequest_of_mem_acceptNodes {limit : Nat} {request m : Message}
    {received : List Message} (member : m ∈ acceptNodes limit request received) :
    answersRequest request m = true := by
  unfold acceptNodes at member
  dsimp only at member
  cases h : received.filter (answersRequest request) with
  | nil => simp [h] at member
  | cons first rest =>
    rw [h] at member
    -- The kept messages are a prefix of the answers, which the filter keeps.
    have kept : m ∈ received.filter (answersRequest request) := by
      rw [h]
      cases first <;> simp only at member <;>
        first | cases member | exact List.mem_of_mem_take member
    exact (List.mem_filter.mp kept).2

/-- A node keeps at most as many NODES answers as its limit. -/
theorem length_acceptNodes_le (limit : Nat) (request : Message) (received : List Message) :
    (acceptNodes limit request received).length ≤ limit := by
  unfold acceptNodes
  dsimp only
  split
  · simp only [List.length_take]
    omega
  · simp

/-- A node keeps at most `total` NODES answers, as the first answer gives it. -/
theorem length_acceptNodes_le_total {limit : Nat} {request : Message} {received : List Message}
    {id : ByteArray} {total : UInt64} {records : List Item}
    (first : (received.filter (answersRequest request)).head? = some (.nodes id total records)) :
    (acceptNodes limit request received).length ≤ total.toNat := by
  unfold acceptNodes
  dsimp only
  cases h : received.filter (answersRequest request) with
  | nil => simp [h] at first
  | cons m rest =>
    simp only [h, List.head?_cons, Option.some.injEq] at first
    subst first
    simp only [List.length_take]
    omega

/-- The answers to a FINDNODE are the NODES messages with its request ID. -/
theorem answersRequest_findnode_iff {id : ByteArray} {distances : List Nat} {m : Message} :
    answersRequest (.findnode id distances) m = true ↔
      ∃ total records, m = .nodes id total records := by
  constructor
  · intro answers
    cases m with
    | nodes requestId total records =>
      -- A NODES message passes when its request ID is that of the request.
      obtain rfl : id = requestId := by
        simpa [answersRequest, Message.answerType, Message.type, Message.requestId] using answers
      exact ⟨total, records, rfl⟩
    -- Every other message has the wrong type.
    | _ => simp [answersRequest, Message.answerType, Message.type] at answers
  · rintro ⟨total, records, rfl⟩
    simp [answersRequest, Message.answerType, Message.type, Message.requestId]

/-- After the first NODES answer, later answers fill only the space left under both bounds. -/
theorem acceptNodes_append {limit : Nat} {request : Message} {received : List Message}
    -- The request ID, the total and the records of the first answer.
    {id : ByteArray} {total : UInt64} {records : List Item}
    -- The first received message that answers the request is a NODES message with `total`.
    (first : (received.filter (answersRequest request)).head? = some (.nodes id total records))
    -- The messages that arrive later.
    (more : List Message) :
    -- The answers kept from all messages start with those kept from `received`.
    acceptNodes limit request (received ++ more) =
      acceptNodes limit request received ++
        -- Then come the later answers in order, as many as `total` and `limit` leave room for.
        (more.filter (answersRequest request)).take
          (min total.toNat limit - (acceptNodes limit request received).length) := by
  unfold acceptNodes
  dsimp only
  rw [List.filter_append]
  cases h : received.filter (answersRequest request) with
  | nil => simp [h] at first
  | cons m rest =>
    simp only [h, List.head?_cons, Option.some.injEq] at first
    subst m
    dsimp only
    -- The first answer fixes the bound for both lists.
    rw [List.length_take, ← Nat.sub_eq_sub_min]
    exact List.take_append

/-- No later message changes the answers kept for a FINDNODE exactly when a bound is reached. -/
theorem acceptNodes_append_eq_self_iff (limit : Nat) (id : ByteArray)
    -- The distances of the FINDNODE, and the messages received so far.
    (distances : List Nat) (received : List Message) :
    -- No list of later messages changes the answers kept for the FINDNODE.
    (∀ more, acceptNodes limit (.findnode id distances) (received ++ more) =
        acceptNodes limit (.findnode id distances) received) ↔
      -- Exactly when the node keeps `limit` answers.
      (acceptNodes limit (.findnode id distances) received).length = limit ∨
        -- Or the first answer gives some `total` and records.
        ∃ total records,
          -- The first matching message is a NODES message with `total`, even when it is zero.
          (received.filter (answersRequest (.findnode id distances))).head? =
            some (.nodes id total records) ∧
          -- The node keeps `total` answers.
          (acceptNodes limit (.findnode id distances) received).length = total.toNat := by
  -- A matching NODES message may carry an empty list of records.
  have one (n : UInt64) :
      [Message.nodes id n []].filter (answersRequest (.findnode id distances)) =
        [.nodes id n []] := by
    simp [answersRequest_findnode_iff.mpr ⟨n, [], rfl⟩]
  cases h : received.filter (answersRequest (.findnode id distances)) with
  | nil =>
    have empty : acceptNodes limit (.findnode id distances) received = [] := by
      simp [acceptNodes, h]
    rw [empty]
    simp only [List.length_nil, List.head?_nil, reduceCtorEq, false_and, exists_false, or_false]
    constructor
    · intro fixed
      -- With no answer yet, a first answer changes the result unless the limit is zero.
      have test := fixed [.nodes id 1 []]
      cases limit with
      | zero => rfl
      | succ limit => simp [acceptNodes, List.filter_append, h, one] at test
    · rintro rfl more
      exact List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero (length_acceptNodes_le _ _ _))
  | cons m rest =>
    -- Only a NODES message with the request ID can pass the filter.
    obtain ⟨total, records, rfl⟩ := answersRequest_findnode_iff.mp
      (List.mem_filter.mp (show m ∈ received.filter _ by rw [h]; simp)).2
    have first : (received.filter (answersRequest (.findnode id distances))).head? =
        some (.nodes id total records) := by rw [h]; rfl
    have localBound := length_acceptNodes_le limit (.findnode id distances) received
    have totalBound := length_acceptNodes_le_total (limit := limit) first
    simp only [List.head?_cons, Option.some.injEq, Message.nodes.injEq, true_and,
      and_assoc, exists_and_left, exists_eq_left']
    constructor
    · intro fixed
      -- If space remains, one more matching answer changes the length.
      have test := fixed [.nodes id total []]
      rw [acceptNodes_append first, one] at test
      have length := congrArg List.length test
      simp only [List.length_append, List.length_take, List.length_cons, List.length_nil] at length
      omega
    · intro full more
      rw [acceptNodes_append first, Nat.sub_eq_zero_of_le (by omega)]
      simp

/-- A TALKREQ for an unknown protocol gets a TALKRESP with its request ID and an empty response.
-/
theorem talkResponse_unknown {handlers : ByteArray → Option (ByteArray → ByteArray)}
    {id protocol request : ByteArray} (unknown : handlers protocol = none) :
    talkResponse handlers (.talkreq id protocol request) = some (.talkresp id .empty) := by
  simp [talkResponse, unknown]

/-- The TALKRESP that a node sends answers the TALKREQ. -/
theorem answersRequest_talkResponse {handlers : ByteArray → Option (ByteArray → ByteArray)}
    {request answer : Message} (h : talkResponse handlers request = some answer) :
    answersRequest request answer = true := by
  cases request <;> simp only [talkResponse, reduceCtorEq] at h
  cases h
  simp [answersRequest, Message.answerType, Message.type, Message.requestId]


/-! ## The FINDNODE result -/

/-- A FINDNODE result holds at most 16 records. -/
theorem length_findnodeResult_le (ownRecord : Item) (table : Table) (distances : List Nat) :
    (findnodeResult ownRecord table distances).length ≤ FINDNODE_RESULT_LIMIT := by
  -- The result is a take of at most the limit.
  unfold findnodeResult
  simp [List.length_take]

/-- When distance 0 is requested, the own record comes first in the FINDNODE result. -/
theorem head?_findnodeResult_of_zero_mem {ownRecord : Item} {table : Table}
    {distances : List Nat} (zero : 0 ∈ distances) :
    (findnodeResult ownRecord table distances).head? = some ownRecord := by
  -- With distance 0 requested, the own record leads the list that is cut.
  unfold findnodeResult
  simp [zero, FINDNODE_RESULT_LIMIT]

/-- Each record of a FINDNODE result is the own record or that of a verified node of the table.

The own record needs distance 0, and a node needs the distance of its bucket. -/
theorem mem_findnodeResult {ownRecord : Item} {table : Table} {distances : List Nat} {item : Item}
    -- The record is in the FINDNODE result.
    (member : item ∈ findnodeResult ownRecord table distances) :
    -- Distance 0 is requested, and the record is the own record.
    (0 ∈ distances ∧ item = ownRecord) ∨
    -- Or the distance `i + 1` of a bucket `i` is requested.
    ∃ i : Fin BUCKET_COUNT, i.val + 1 ∈ distances ∧
      -- And the record is that of a verified entry of that bucket.
      ∃ x ∈ table.buckets[i].entries, x.verified = true ∧ x.record = item := by
  unfold findnodeResult at member
  have member := List.mem_of_mem_take member
  rw [List.mem_append] at member
  rcases member with h | h
  · -- The own record is there only when distance 0 is requested.
    by_cases c : 0 ∈ distances
    · simp [c] at h
      exact Or.inl ⟨c, h⟩
    · simp [c] at h
  · rw [List.mem_flatMap] at h
    obtain ⟨d, hd, h⟩ := h
    have hd := List.mem_eraseDups.mp hd
    by_cases hb : 0 < d ∧ d ≤ BUCKET_COUNT
    · simp only [hb, and_self, dite_true, List.mem_map, List.mem_filter] at h
      obtain ⟨x, ⟨hx, hv⟩, rfl⟩ := h
      refine Or.inr ⟨⟨d - 1, by omega⟩, ?_, x, hx, hv, rfl⟩
      simpa [Nat.sub_add_cancel hb.1] using hd
    · simp [hb] at h

/-- The records of a FINDNODE result pass the check of the requester against its distances.

This needs the own record and the records of the verified nodes to verify with their node IDs. -/
theorem nodesMatch_findnodeResult {ownRecord : Item} {table : Table} {distances : List Nat}
    -- The own record is a "v4" record that verifies, with the node ID of the table.
    (own : recordNodeId ownRecord = some table.self)
    -- Every entry of bucket `i` has bucket index `i`.
    (placed : ∀ i, ∀ x ∈ table.buckets[i].entries, bucketIndex table.self x.id = some i)
    -- The record of each verified entry is a "v4" record that verifies, with the ID of the entry.
    (records : ∀ i : Fin BUCKET_COUNT, ∀ x ∈ table.buckets[i].entries, x.verified = true →
      recordNodeId x.record = some x.id) :
    -- The requester, which sent the FINDNODE to the node of the table, accepts the records.
    nodesMatch table.self distances (findnodeResult ownRecord table distances) = true := by
  -- Every record of the result is the own record or that of a verified entry of a bucket.
  unfold nodesMatch
  rw [List.all_eq_true]
  intro item hitem
  rcases mem_findnodeResult hitem with ⟨h0, rfl⟩ | ⟨i, hi, x, hx, hv, rfl⟩
  · -- The own record is at distance 0 from the node itself.
    simp [own, h0, (logDistance_eq_zero_iff).mpr rfl]
  · -- The entry lies in bucket `i`, at distance `i + 1`.
    have hd := (bucketIndex_eq_some_iff.mp (placed i x hx))
    simp [records i x hx hv, hd, hi]

end EthLib.Networking.Discv5
