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

/-- Equal records forcing equal node IDs preserves uniqueness when mapping entries to records. -/
private theorem nodup_map_record_of_inj {entries : List Entry}
    (ids : (entries.map Entry.id).Nodup)
    (inj : ∀ x ∈ entries, ∀ y ∈ entries, x.record = y.record → x.id = y.id) :
    (entries.map Entry.record).Nodup := by
  induction entries with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons, List.nodup_cons] at ids ⊢
    refine ⟨?_, ?_⟩
    · intro hmem
      rw [List.mem_map] at hmem
      obtain ⟨y, hy, hrec⟩ := hmem
      apply ids.1
      rw [List.mem_map]
      exact ⟨y, hy, inj y (List.mem_cons_of_mem x hy) x (by simp) hrec⟩
    · exact ih ids.2 (fun a ha b hb =>
        inj a (List.mem_cons_of_mem x ha) b (List.mem_cons_of_mem x hb))

/-- A FINDNODE result contains no duplicate records.

Each verified record must match its entry ID, sit in its bucket, and have unique IDs per bucket. -/
theorem findnodeResult_nodup {ownRecord : Item} {table : Table} {distances : List Nat}
    -- The own record is a "v4" record that verifies, with the node ID of the table.
    (own : recordNodeId ownRecord = some table.self)
    -- Every entry of bucket `i` has bucket index `i`.
    (placed : ∀ i : Fin BUCKET_COUNT, ∀ x ∈ table.buckets[i].entries,
      bucketIndex table.self x.id = some i)
    -- The record of each verified entry is a "v4" record that verifies, with the ID of the entry.
    (records : ∀ i : Fin BUCKET_COUNT, ∀ x ∈ table.buckets[i].entries,
      x.verified = true → recordNodeId x.record = some x.id)
    -- Each bucket holds entries with distinct node IDs.
    (nodup : ∀ i : Fin BUCKET_COUNT, (table.buckets[i].entries.map Entry.id).Nodup) :
    -- The FINDNODE result lists every returned record at most once.
    (findnodeResult ownRecord table distances).Nodup := by
  -- The records collected from one requested distance.
  let f : Nat → List Item := fun d =>
    if h : 0 < d ∧ d ≤ BUCKET_COUNT then
      ((table.buckets[d - 1]'(by omega)).entries.filter (·.verified)).map (·.record)
    else []
  have bucket_mem : ∀ {d : Nat} {item : Item}, item ∈ f d →
      ∃ (i : Fin BUCKET_COUNT) (x : Entry), i.val + 1 = d ∧
        x ∈ table.buckets[i].entries ∧ x.verified = true ∧ x.record = item := by
    intro d item hitem
    dsimp only [f] at hitem
    by_cases hd : 0 < d ∧ d ≤ BUCKET_COUNT
    · rw [dite_eq_left hd, List.mem_map] at hitem
      obtain ⟨x, hx, rfl⟩ := hitem
      rw [List.mem_filter] at hx
      exact ⟨⟨d - 1, by omega⟩, x, by show d - 1 + 1 = d; omega, hx.1, hx.2, rfl⟩
    · rw [dite_eq_right hd] at hitem
      simp at hitem
  have each_nodup : ∀ d ∈ distances.eraseDups, (f d).Nodup := by
    intro d _
    dsimp only [f]
    by_cases hd : 0 < d ∧ d ≤ BUCKET_COUNT
    · rw [dite_eq_left hd]
      apply nodup_map_record_of_inj
      · exact List.Nodup.sublist
          (List.Sublist.map Entry.id List.filter_sublist) (nodup ⟨d - 1, by omega⟩)
      · intro x hx y hy hrec
        rw [List.mem_filter] at hx hy
        have h1 := records ⟨d - 1, by omega⟩ x hx.1 hx.2
        have h2 := records ⟨d - 1, by omega⟩ y hy.1 hy.2
        rw [hrec] at h1
        exact Option.some.inj (h1.symm.trans h2)
    · rw [dite_eq_right hd]
      simp
  have disjoint : ∀ d₁ ∈ distances.eraseDups, ∀ d₂ ∈ distances.eraseDups, d₁ ≠ d₂ →
      ∀ x ∈ f d₁, ∀ y ∈ f d₂, x ≠ y := by
    intro d₁ _ d₂ _ hne x hx y hy hxy
    obtain ⟨i₁, x₁, hi₁, hx₁, hv₁, rfl⟩ := bucket_mem hx
    obtain ⟨i₂, x₂, hi₂, hx₂, hv₂, rfl⟩ := bucket_mem hy
    have h1 := records i₁ x₁ hx₁ hv₁
    have h2 := records i₂ x₂ hx₂ hv₂
    rw [hxy] at h1
    have hid : x₁.id = x₂.id := Option.some.inj (h1.symm.trans h2)
    have hp1 := placed i₁ x₁ hx₁
    have hp2 := placed i₂ x₂ hx₂
    rw [hid] at hp1
    have hii : i₁ = i₂ := Option.some.inj (hp1.symm.trans hp2)
    apply hne
    have hval := congrArg Fin.val hii
    omega
  have collected_nodup : (distances.eraseDups.flatMap f).Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨each_nodup, ?_⟩
    exact List.nodup_eraseDups.imp_of_mem fun {d₁ d₂} h₁ h₂ hne =>
      fun x hx hy => disjoint d₁ h₁ d₂ h₂ hne x hx x hy rfl
  have own_not_mem : ownRecord ∉ distances.eraseDups.flatMap f := by
    intro hmem
    rw [List.mem_flatMap] at hmem
    obtain ⟨d, _, hd⟩ := hmem
    obtain ⟨i, x, _, hx, hv, hrec⟩ := bucket_mem hd
    have h1 := records i x hx hv
    rw [hrec] at h1
    have hid : x.id = table.self := Option.some.inj (h1.symm.trans own)
    have hp := placed i x hx
    rw [hid] at hp
    have hnone : bucketIndex table.self table.self = none := by
      simp [bucketIndex, logDistance, distance]
    rw [hnone] at hp
    simp at hp
  unfold findnodeResult
  apply List.Nodup.sublist (List.take_sublist _ _)
  rw [List.nodup_append]
  refine ⟨?_, collected_nodup, ?_⟩
  · by_cases h0 : 0 ∈ distances <;> simp [h0]
  · intro a ha b hb hab
    by_cases h0 : 0 ∈ distances
    · simp [h0] at ha
      subst ha
      exact own_not_mem (hab ▸ hb)
    · simp [h0] at ha

/-! ## NODES messages for a result -/

/-- The groups of records, joined, are the records. -/
theorem flatten_splitRecords (perMessage : Nat) (positive : 0 < perMessage)
    (records : List Item) : (splitRecords perMessage positive records).flatten = records := by
  induction records using splitRecords.induct perMessage positive with
  | case1 records h => rw [splitRecords]; simp only [h, ↓reduceIte]; simp
  | case2 records h ih =>
    rw [splitRecords]; simp only [h, ↓reduceIte]
    simp [ih]

/-- Each group holds at most `perMessage` records. -/
theorem length_le_of_mem_splitRecords {perMessage : Nat} {positive : 0 < perMessage}
    {records group : List Item} (member : group ∈ splitRecords perMessage positive records) :
    group.length ≤ perMessage := by
  induction records using splitRecords.induct perMessage positive with
  | case1 records h =>
    rw [splitRecords] at member; simp only [h, ↓reduceIte] at member
    simp at member
    subst member; exact h
  | case2 records h ih =>
    rw [splitRecords] at member; simp only [h, ↓reduceIte] at member
    rcases List.mem_cons.mp member with rfl | member
    · simp
    · exact ih member

/-- Every group but the last holds exactly `perMessage` records. -/
theorem length_eq_of_mem_dropLast_splitRecords {perMessage : Nat} {positive : 0 < perMessage}
    {records group : List Item}
    (member : group ∈ (splitRecords perMessage positive records).dropLast) :
    group.length = perMessage := by
  induction records using splitRecords.induct perMessage positive with
  | case1 records h =>
    rw [splitRecords] at member; simp only [h, ↓reduceIte] at member
    simp at member
  | case2 records h ih =>
    rw [splitRecords] at member; simp only [h, ↓reduceIte] at member
    -- The tail is never empty, so the last group is not the first one.
    have tail : splitRecords perMessage positive (records.drop perMessage) ≠ [] := by
      rw [splitRecords]; split <;> simp
    rw [List.dropLast_cons_of_ne_nil tail] at member
    rcases List.mem_cons.mp member with rfl | member
    · simp; omega
    · exact ih member

/-- There are `ceil(n / perMessage)` NODES messages for `n` records, and one for no record. -/
theorem length_splitNodes (requestId : ByteArray) (records : List Item) (perMessage : Nat)
    (positive : 0 < perMessage) :
    (splitNodes requestId records perMessage positive).length =
      max 1 ((records.length + perMessage - 1) / perMessage) := by
  simp only [splitNodes, List.length_map]
  induction records using splitRecords.induct perMessage positive with
  | case1 records h =>
    rw [splitRecords]; simp only [h, ↓reduceIte]
    have : (records.length + perMessage - 1) / perMessage ≤ 1 := by
      rw [Nat.div_le_iff_le_mul_add_pred positive]; omega
    simp; omega
  | case2 records h ih =>
    rw [splitRecords]; simp only [h, ↓reduceIte, List.length_cons, ih]
    have a : records.length - perMessage + perMessage - 1 = (records.length - 1 - perMessage) +
        perMessage := by omega
    have b : records.length + perMessage - 1 = (records.length - 1 - perMessage) +
        perMessage + perMessage := by omega
    -- Both quotients are those of `records.length - 1 - perMessage`, plus one or two.
    simp only [List.length_drop, a, b, Nat.add_div_right _ positive]
    generalize (records.length - 1 - perMessage) / perMessage = x
    omega

/-- Each message is a NODES message with the request ID, the message count and one group. -/
theorem mem_splitNodes_iff {requestId : ByteArray} {records : List Item}
    -- A positive number of records per message, and a message.
    {perMessage : Nat} {positive : 0 < perMessage} {m : Message} :
    -- The message is one of those for the records.
    m ∈ splitNodes requestId records perMessage positive ↔
      -- It carries a group of the records.
      ∃ group ∈ splitRecords perMessage positive records,
        -- With the request ID, and the number of groups as the total.
        m = .nodes requestId (splitRecords perMessage positive records).length.toUInt64 group := by
  simp only [splitNodes, List.mem_map]
  exact ⟨fun ⟨g, h, e⟩ => ⟨g, h, e.symm⟩, fun ⟨g, h, e⟩ => ⟨g, h, e.symm⟩⟩

/-- With a request ID of at most 8 bytes, every NODES message for a result is well formed. -/
theorem valid_of_mem_splitNodes {requestId : ByteArray} {records : List Item} {perMessage : Nat}
    {positive : 0 < perMessage} {m : Message}
    -- The request ID has at most 8 bytes, as the request that it mirrors.
    (short : requestId.size ≤ MAX_REQUEST_ID_SIZE)
    -- The message is one of those for the records.
    (member : m ∈ splitNodes requestId records perMessage positive) :
    m.valid = true := by
  obtain ⟨g, -, rfl⟩ := mem_splitNodes_iff.mp member
  simp [Message.valid, Message.requestId, short]

/-- A requester whose limit covers the number of messages keeps every NODES message of a result.

With the groups joining back to the records, it receives every record. -/
theorem acceptNodes_splitNodes {limit : Nat} {requestId : ByteArray} {distances : List Nat}
    -- The records, sent with a positive number of records per message.
    {records : List Item} {perMessage : Nat} {positive : 0 < perMessage}
    -- The requester accepts at least as many messages as there are.
    (enough : (splitNodes requestId records perMessage positive).length ≤ limit)
    -- There are fewer than `2^64` records, so the number of messages fits in the 64-bit total.
    (small : records.length < 2 ^ 64) :
    -- The requester of the FINDNODE keeps all of them, in order.
    acceptNodes limit (.findnode requestId distances)
        (splitNodes requestId records perMessage positive) =
      splitNodes requestId records perMessage positive := by
  -- Every message is a NODES message with the request ID, so the filter keeps all of them.
  have keep : (splitNodes requestId records perMessage positive).filter
      (answersRequest (.findnode requestId distances)) =
      splitNodes requestId records perMessage positive := by
    rw [List.filter_eq_self]
    intro m hm
    obtain ⟨g, -, rfl⟩ := mem_splitNodes_iff.mp hm
    simp [answersRequest, Message.answerType, Message.type, Message.requestId]
  -- The list is nonempty: its length is at least one.
  have nonempty : splitNodes requestId records perMessage positive ≠ [] := by
    intro h
    have := length_splitNodes requestId records perMessage positive
    rw [h] at this
    simp at this
    omega
  obtain ⟨m, rest, h⟩ := List.exists_cons_of_ne_nil nonempty
  obtain ⟨g, -, hm⟩ := mem_splitNodes_iff.mp (show m ∈ splitNodes requestId records perMessage
    positive by rw [h]; simp)
  -- The number of messages is the number of groups, and it fits in 64 bits.
  have hlen : (splitNodes requestId records perMessage positive).length =
      (splitRecords perMessage positive records).length := by simp [splitNodes]
  have fits : (splitRecords perMessage positive records).length < 2 ^ 64 := by
    rw [← hlen, length_splitNodes]
    have : (records.length + perMessage - 1) / perMessage ≤ records.length := by
      rw [Nat.div_le_iff_le_mul_add_pred positive]
      have := Nat.le_mul_of_pos_left records.length positive
      omega
    omega
  unfold acceptNodes
  rw [keep]
  generalize splitRecords perMessage positive records = G at *
  generalize splitNodes requestId records perMessage positive = S at *
  subst h hm
  have toNat : G.length.toUInt64.toNat = G.length := by simp; omega
  simp only [toNat, List.take_eq_self_iff, List.length_cons] at hlen enough ⊢
  omega
end EthLib.Networking.Discv5
