module

public import EthLib.Networking.Discv5.Node
public import EthLib.Networking.Proofs.Discv5.Handshake
public import EthLib.Networking.Proofs.Discv5.Session
import EthLib.Base.Proofs.ByteOrder

/-!
# `Networking.Proofs.Discv5.Node`

Properties of the session states of a discv5 node.

- While a challenge is pending, a message that does not open gets the same WHOAREYOU again.
- Without a session and a challenge at an endpoint, a message gets a new WHOAREYOU there.
- A challenge expires after the handshake timeout, and then answers no handshake.
- The session cache and the store of challenges stay within their bounds.
- A WHOAREYOU that mirrors no pending request changes nothing and gets no answer.
- A handshake packet with no stored challenge changes nothing.
- A handshake that opens removes its challenge, so the same packet sent again at once is ignored.
- After a handshake run by both nodes, each opens what the other seals.
- Two packets sealed at two counters of a session carry two different nonces.
- Along messages sealed one after another, message `i` takes the first counter plus `i`.
-/

@[expose] public section

namespace EthLib.Networking.Discv5

open EthLib.Cryptography.Secp256k1

/-! ## The stores of a node -/

/-- The order of endpoints is transitive, as an order by IP address and then by port. -/
instance : Std.TransOrd Endpoint := inferInstanceAs (Std.TransCmp (compareLex _ _))

/-- Two endpoints that compare equal are equal. -/
instance : Std.LawfulEqOrd Endpoint where
  eq_of_compare {a b} h := by
    obtain ⟨⟨a⟩, p⟩ := a
    obtain ⟨⟨b⟩, q⟩ := b
    change compareLex _ _ _ _ = .eq at h
    rw [compareLex, Ordering.then_eq_eq, compareOn, compareOn, Std.LawfulEqCmp.compare_eq_iff_eq,
      Std.LawfulEqCmp.compare_eq_iff_eq] at h
    simp_all
  compare_self := Std.ReflCmp.compare_self (cmp := compareLex _ _)

/-- The order of session keys is transitive, as an order by node ID and then by endpoint. -/
instance : Std.TransOrd SessionCacheKey :=
  inferInstanceAs
    (Std.TransCmp (compareLex (compareOn SessionCacheKey.nodeId)
      (compareOn SessionCacheKey.endpoint)))

/-- Two session keys that compare equal are equal. -/
instance : Std.LawfulEqOrd SessionCacheKey where
  eq_of_compare {a b} h := by
    obtain ⟨i, e⟩ := a
    obtain ⟨j, f⟩ := b
    change compareLex _ _ _ _ = .eq at h
    rw [compareLex, Ordering.then_eq_eq, compareOn, compareOn, Std.LawfulEqCmp.compare_eq_iff_eq,
      Std.LawfulEqCmp.compare_eq_iff_eq] at h
    simp_all
  compare_self :=
    Std.ReflCmp.compare_self
      (cmp := compareLex (compareOn SessionCacheKey.nodeId) (compareOn SessionCacheKey.endpoint))

/-- The fold of the oldest step over a list ends on the start or on an entry of the list.

Its time is at most the time of every entry, and at most the time of the start. -/
private theorem oldest_fold {κ α : Type} (time : α → Nat) :
    ∀ (entries : List (κ × α)) (start : Option (κ × Nat)) {last : κ × Nat},
      entries.foldl (fun best entry => oldestStep time best entry.1 entry.2) start = some last →
        (start = some last ∨ ∃ v, (last.1, v) ∈ entries ∧ time v = last.2) ∧
          (∀ entry ∈ entries, last.2 ≤ time entry.2) ∧ (∀ p, start = some p → last.2 ≤ p.2)
  | [], start, last, h => by
    simp only [List.foldl_nil] at h
    exact ⟨.inl h, by simp, fun p hp => by rw [h] at hp; cases hp; exact Nat.le_refl _⟩
  | entry :: rest, start, last, h => by
    rw [List.foldl_cons] at h
    obtain ⟨origin, below, first⟩ := oldest_fold time rest _ h
    -- The step keeps the start, or takes the entry when its time is smaller.
    have step : (oldestStep time start entry.1 entry.2 = start ∧
        ∀ p, start = some p → p.2 ≤ time entry.2) ∨
        (oldestStep time start entry.1 entry.2 = some (entry.1, time entry.2) ∧
          ∀ p, start = some p → time entry.2 ≤ p.2) := by
      cases start with
      | none => exact .inr ⟨rfl, by simp⟩
      | some q =>
        obtain ⟨k, t⟩ := q
        simp only [oldestStep]
        split
        · exact .inr ⟨rfl, by simp; omega⟩
        · exact .inl ⟨rfl, by simp; omega⟩
    rcases step with ⟨keep, le⟩ | ⟨take, le⟩
    · rw [keep] at origin first
      refine ⟨origin.imp_right fun ⟨v, hv, ht⟩ => ⟨v, List.mem_cons_of_mem _ hv, ht⟩, ?_, first⟩
      intro e he
      rcases List.mem_cons.mp he with rfl | he
      · cases start with
        | none => simp [oldestStep] at keep
        | some p => exact Nat.le_trans (first p rfl) (le p rfl)
      · exact below e he
    · rw [take] at origin first
      refine ⟨?_, ?_, fun p hp => Nat.le_trans (first _ rfl) (le p hp)⟩
      · rcases origin with h | ⟨v, hv, ht⟩
        · cases h
          exact .inr ⟨entry.2, List.mem_cons_self .., rfl⟩
        · exact .inr ⟨v, List.mem_cons_of_mem _ hv, ht⟩
      · intro e he
        rcases List.mem_cons.mp he with rfl | he
        · exact first _ rfl
        · exact below e he

/-- The fold of the oldest step ends on something, over a list that is not empty or from something.
-/
private theorem oldest_fold_isSome {κ α : Type} (time : α → Nat) :
    ∀ (entries : List (κ × α)) (start : Option (κ × Nat)),
      entries ≠ [] ∨ start.isSome →
      (entries.foldl (fun best entry => oldestStep time best entry.1 entry.2) start).isSome
  | [], start, h => by simpa using h
  | entry :: rest, start, _ => by
    rw [List.foldl_cons]
    apply oldest_fold_isSome time rest
    right
    cases start with
    | none => rfl
    | some q => simp only [oldestStep]; split <;> rfl

/-- A map that holds an entry has an oldest key: the map holds it, and no time is smaller. -/
theorem oldest_spec {κ α : Type} [Ord κ] [Std.TransOrd κ] [Std.LawfulEqOrd κ]
    {map : Std.TreeMap κ α} {time : α → Nat} (nonempty : map.size ≠ 0) :
    ∃ old value, oldest map time = some old ∧ map[old]? = some value ∧
      ∀ (key : κ) (other : α), map[key]? = some other → time value ≤ time other := by
  unfold oldest
  rw [Std.TreeMap.foldl_eq_foldl_toList]
  have listed : map.toList ≠ [] := by
    intro h
    apply nonempty
    rw [← Std.TreeMap.length_toList, h, List.length_nil]
  obtain ⟨last, hl⟩ := Option.isSome_iff_exists.mp
    (oldest_fold_isSome time map.toList none (.inl listed))
  obtain ⟨origin, below, -⟩ := oldest_fold time map.toList none hl
  rcases origin with h | ⟨v, hv, ht⟩
  · cases h
  refine ⟨last.1, v, by rw [hl]; rfl, Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp hv, ?_⟩
  intro key other h
  rw [ht]
  exact below (key, other) (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr h)

/-- A session stored in the cache is there right after, with the time it was used. -/
theorem getElem?_putSession_self (sessions : Std.TreeMap SessionCacheKey (Session × Nat))
    (now : Nat)
    (key : SessionCacheKey) (session : Session) :
    (putSession sessions now key session)[key]? = some (session, now) := by
  unfold putSession
  split
  · exact Std.TreeMap.getElem?_insert_self
  · split <;> exact Std.TreeMap.getElem?_insert_self

/-- The session cache never holds more than `MAX_SESSIONS` sessions. -/
theorem size_putSession_le {sessions : Std.TreeMap SessionCacheKey (Session × Nat)} {now : Nat}
    {key : SessionCacheKey} {session : Session} (bounded : sessions.size ≤ MAX_SESSIONS) :
    (putSession sessions now key session).size ≤ MAX_SESSIONS := by
  unfold putSession
  split
  · rename_i room
    rw [Std.TreeMap.size_insert]
    split
    · exact bounded
    · rename_i absent
      rcases room with present | below
      · exact absurd (Std.TreeMap.contains_iff_mem.mpr present) absent
      · omega
  · rename_i full
    simp only [not_or, Nat.not_lt] at full
    have cap : MAX_SESSIONS = 1024 := rfl
    obtain ⟨old, value, hold, mem', -⟩ :=
      oldest_spec (map := sessions) (time := (·.2)) (by omega)
    have mem : old ∈ sessions := Std.TreeMap.mem_iff_isSome_getElem?.mpr (by simp [mem'])
    rw [hold]
    simp only
    rw [Std.TreeMap.size_insert, Std.TreeMap.size_erase]
    have : (sessions.erase old).contains key = false := by
      rw [Std.TreeMap.contains_erase]
      simp only [Bool.and_eq_false_iff]
      right
      exact Bool.eq_false_iff.mpr fun h => full.1 (Std.TreeMap.contains_iff_mem.mp h)
    simp only [this, Std.TreeMap.contains_iff_mem.mpr mem]
    simp
    omega

/-- A new key in a full cache evicts the least recently used session.

No session of the cache has an earlier time of use. -/
theorem putSession_full {sessions : Std.TreeMap SessionCacheKey (Session × Nat)} {now : Nat}
    {key : SessionCacheKey} {session : Session} (absent : key ∉ sessions)
    (full : MAX_SESSIONS ≤ sessions.size) :
    ∃ old used, sessions[old]? = some used ∧
      (∀ (other : SessionCacheKey) (entry : Session × Nat), sessions[other]? = some entry →
        used.2 ≤ entry.2) ∧
      putSession sessions now key session = (sessions.erase old).insert key (session, now) := by
  have cap : MAX_SESSIONS = 1024 := rfl
  obtain ⟨old, used, hold, stored, least⟩ :=
    oldest_spec (map := sessions) (time := (·.2)) (by omega)
  refine ⟨old, used, stored, least, ?_⟩
  unfold putSession
  rw [ite_eq_right (by simp only [not_or, Nat.not_lt]; exact ⟨absent, full⟩), hold]

/-- A new challenge, once stored, is the challenge of its peer at its endpoint. -/
theorem getElem?_putChallenge_self (challenges : Std.TreeMap SessionCacheKey SentChallenge)
    (key : SessionCacheKey) (challenge : SentChallenge) :
    (putChallenge challenges key challenge)[key]? = some challenge := by
  unfold putChallenge
  split
  · exact Std.TreeMap.getElem?_insert_self
  · split <;> exact Std.TreeMap.getElem?_insert_self

/-- The store of challenges never holds more than `MAX_CHALLENGES` challenges. -/
theorem size_putChallenge_le {challenges : Std.TreeMap SessionCacheKey SentChallenge}
    {key : SessionCacheKey} {challenge : SentChallenge}
    (bounded : challenges.size ≤ MAX_CHALLENGES) :
    (putChallenge challenges key challenge).size ≤ MAX_CHALLENGES := by
  have cap : MAX_CHALLENGES = 1024 := rfl
  unfold putChallenge
  split
  · rename_i room
    rw [Std.TreeMap.size_insert]
    split
    · exact bounded
    · rename_i absent
      rcases room with present | below
      · exact absurd (Std.TreeMap.contains_iff_mem.mpr present) absent
      · omega
  · rename_i full
    simp only [not_or, Nat.not_lt] at full
    obtain ⟨old, value, hold, stored, -⟩ :=
      oldest_spec (map := challenges) (time := SentChallenge.sentAt) (by omega)
    rw [hold]
    simp only
    have hm : challenges.contains old = true := by
      rw [Std.TreeMap.contains_eq_isSome_getElem?, stored]; rfl
    have : (challenges.erase old).contains key = false := by
      rw [Std.TreeMap.contains_erase]
      simp only [Bool.and_eq_false_iff]
      right
      exact Bool.eq_false_iff.mpr fun h => full.1 (Std.TreeMap.contains_iff_mem.mp h)
    rw [Std.TreeMap.size_insert, this, Std.TreeMap.size_erase, ite_eq_left hm]
    simp only [Bool.false_eq_true, ↓reduceIte]
    omega

/-- Storing a challenge keeps the challenge of every other peer, unless the store was full.

So a packet with a forged node ID can take the place of another peer's challenge only by eviction.
-/
theorem getElem?_putChallenge_of_ne {challenges : Std.TreeMap SessionCacheKey SentChallenge}
    {key other : SessionCacheKey} {challenge : SentChallenge} (differ : other ≠ key)
    (room : challenges.size < MAX_CHALLENGES) :
    (putChallenge challenges key challenge)[other]? = challenges[other]? := by
  unfold putChallenge
  rw [ite_eq_left (.inr room), Std.TreeMap.getElem?_insert]
  simp [Std.LawfulEqCmp.compare_eq_iff_eq, Ne.symm differ]

/-- A new key in a full challenge store evicts a challenge with the least send time. -/
theorem putChallenge_full {challenges : Std.TreeMap SessionCacheKey SentChallenge}
    {key : SessionCacheKey} {challenge : SentChallenge}
    -- The incoming key has no entry in the store.
    (absent : key ∉ challenges)
    -- The store is already at capacity.
    (full : MAX_CHALLENGES ≤ challenges.size) :
    -- Some key `old` holds a challenge `sent` in the store.
    ∃ old sent, challenges[old]? = some sent ∧
      -- No stored challenge was sent before `sent`.
      (∀ (other : SessionCacheKey) (entry : SentChallenge), challenges[other]? = some entry →
        sent.sentAt ≤ entry.sentAt) ∧
      -- The new store drops `old`, then stores the new challenge.
      putChallenge challenges key challenge = (challenges.erase old).insert key challenge := by
  have cap : MAX_CHALLENGES = 1024 := rfl
  obtain ⟨old, sent, hold, stored, least⟩ :=
    oldest_spec (map := challenges) (time := SentChallenge.sentAt) (by omega)
  refine ⟨old, sent, stored, least, ?_⟩
  unfold putChallenge
  rw [ite_eq_right (by simp only [not_or, Nat.not_lt]; exact ⟨absent, full⟩), hold]

/-- A new key in a full challenge store drops the strictly earliest challenge, even if pending. -/
theorem getElem?_putChallenge_earliest
    {challenges : Std.TreeMap SessionCacheKey SentChallenge} {earliestKey fresh : SessionCacheKey}
    {earliestChallenge new : SentChallenge}
    -- The store holds a challenge for `earliestKey`.
    (stored : challenges[earliestKey]? = some earliestChallenge)
    -- Every other stored challenge was sent strictly later.
    (earliest : ∀ key other, challenges[key]? = some other → key ≠ earliestKey →
      earliestChallenge.sentAt < other.sentAt)
    -- No challenge is stored for the new key.
    (absent : fresh ∉ challenges)
    -- The store is already at capacity.
    (full : MAX_CHALLENGES ≤ challenges.size) :
    -- After the new challenge is stored, the store holds nothing for `earliestKey`.
    (putChallenge challenges fresh new)[earliestKey]? = none := by
  have differ : fresh ≠ earliestKey := by
    rintro rfl
    exact absent (Std.TreeMap.mem_iff_isSome_getElem?.mpr (by simp [stored]))
  obtain ⟨old, sent, found, least, evict⟩ := putChallenge_full (challenge := new) absent full
  obtain rfl : old = earliestKey := by
    by_contra other
    have := least earliestKey earliestChallenge stored
    have := earliest old sent found other
    omega
  simp [evict, Std.LawfulEqCmp.compare_eq_iff_eq, differ]

/-- A pending challenge is the one stored for its peer at its endpoint, and it has not expired. -/
theorem challenge?_eq_some {state : NodeState} {now : Nat} {key : SessionCacheKey}
    {challenge : SentChallenge} :
    state.challenge? now key = some challenge ↔
      state.challenges[key]? = some challenge ∧ challenge.live now = true := by
  unfold NodeState.challenge?
  split
  · rename_i c stored
    rw [stored]
    by_cases hl : c.live now = true
    · simp only [hl, ↓reduceIte, Option.some.injEq]
      exact ⟨fun h => ⟨h, h ▸ hl⟩, And.left⟩
    · simp only [hl, Bool.false_eq_true, ↓reduceIte, reduceCtorEq, false_iff, not_and,
        Option.some.injEq]
      intro h
      subst h
      simpa using hl
  · rename_i none_
    simp [none_]

/-- An expired challenge is not pending. -/
theorem challenge?_expired {state : NodeState} {now : Nat} {key : SessionCacheKey}
    {challenge : SentChallenge} (stored : state.challenges[key]? = some challenge)
    (expired : challenge.sentAt + HANDSHAKE_TIMEOUT ≤ now) :
    state.challenge? now key = none := by
  simp [NodeState.challenge?, stored, SentChallenge.live, Nat.not_lt.mpr expired]

/-- Sealing in a session gives the same session with its counter raised by one. -/
theorem sealInSession_next {node : LocalNode} {rand : Randoms} {peer : NodeId}
    {session next : Session} {plaintext bytes : ByteArray}
    (h : sealInSession node rand peer session plaintext = .ok (bytes, next)) :
    next = { session with counter := session.counter + 1 } := by
  unfold sealInSession at h
  cases hs : sealMessage session.outgoingKey node.nodeId peer rand.maskingIv
    (counterNonce session.counter rand.nonceTail) plaintext with
  | error e => simp [hs, bind, Except.bind] at h
  | ok b =>
    simp only [hs, bind, Except.bind, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    exact h.2.symm

/-- Answering in a session keeps the keys of the session stored under that key, and its side. -/
theorem answerIn_keys (node : LocalNode) (rand : Randoms) (now : Nat) (state : NodeState)
    (key : SessionCacheKey) (session : Session) (plaintext : ByteArray)
    (stored : state.session? key = some session) :
    ((answerIn node rand now state key session plaintext).1.session? key).map
        (fun s => (s.incomingKey, s.outgoingKey)) =
      some (session.incomingKey, session.outgoingKey) := by
  unfold answerIn
  split
  · simp [stored]
  · split
    · rename_i bytes next sealed
      simp [NodeState.session?, sealInSession_next sealed, getElem?_putSession_self,
        Session.incomingKey, Session.outgoingKey]
    · simp [stored]

/-! ## Decoding what a node sends -/

/-- A WHOAREYOU packet decodes back to its header, with an empty message. -/
theorem decode_makeWhoareyou {nodeId : NodeId} {maskingIv : Vector UInt8 16}
    {nonce : Vector UInt8 12} {idNonce : Vector UInt8 16} {enrSeq : UInt64}
    {bytes challengeData : ByteArray}
    -- The node makes the WHOAREYOU packet `bytes`, with its challenge data.
    (h : makeWhoareyou nodeId maskingIv nonce idNonce enrSeq = .ok (bytes, challengeData)) :
    -- The packet decodes to its masking IV, its nonce and its WHOAREYOU data, with no message.
    Packet.decode nodeId bytes =
      .ok { maskingIv
            header := { nonce, authdata := .whoareyou idNonce enrSeq }
            message := .empty } := by
  unfold makeWhoareyou at h
  cases ha : (Packet.messageAd ⟨maskingIv, ⟨nonce, .whoareyou idNonce enrSeq⟩, .empty⟩) with
  | error err => simp [ha, Except.mapError, bind, Except.bind] at h
  | ok ad =>
    cases hb : Packet.encode nodeId ⟨maskingIv, ⟨nonce, .whoareyou idNonce enrSeq⟩, .empty⟩ with
    | error err => simp [ha, hb, Except.mapError, bind, Except.bind] at h
    | ok b =>
      simp only [ha, hb, Except.mapError, bind, Except.bind, pure, Except.pure, Except.ok.injEq,
        Prod.mk.injEq] at h
      rw [← h.1]
      exact Proofs.Discv5.Packet.Packet.decode_encode hb

/-- A handshake packet decodes back to a header with the source ID, the nonce and the record. -/
theorem decode_sealHandshake {e a : Fn} {challengeData : ByteArray} {nodeIdA nodeIdB : NodeId}
    {destKey : Point} {maskingIv : Vector UInt8 16} {nonce : Vector UInt8 12}
    {record plaintext bytes : ByteArray} {keys : SessionKeys}
    -- Node A seals the handshake packet `bytes` for node B, with the session keys `keys`.
    (h : sealHandshake e a challengeData nodeIdA nodeIdB destKey maskingIv nonce record
      plaintext = .ok (bytes, keys)) :
    -- It decodes to its masking IV and nonce, A's ID and record, and a signature, key and message.
    ∃ signature ephemeral message, Packet.decode nodeIdB bytes =
      .ok { maskingIv
            header := { nonce, authdata := .handshake nodeIdA signature ephemeral record }
            message } := by
  unfold sealHandshake at h
  cases hi : initiateHandshake e a challengeData nodeIdA nodeIdB destKey with
  | error err => simp [hi, bind, Except.bind] at h
  | ok init =>
    simp only [hi, bind, Except.bind] at h
    cases hs : sealPacket HandshakeError.packet HandshakeError.encryption
        (sessionKey init.keys.initiatorKey) nodeIdB maskingIv
        ⟨nonce, .handshake nodeIdA init.idSignature init.ephemeralPubkey record⟩ plaintext with
    | error err => simp [hs] at h
    | ok b =>
      simp only [hs, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      rw [← h.1]
      obtain ⟨message, hdec, -⟩ := Proofs.Discv5.Packet.openPacket_sealPacket
        (decryptionError := HandshakeError.encryption) hs
      exact ⟨_, _, message, hdec⟩

/-- A message sealed in a session decodes back to a header with the nonce of its counter. -/
theorem decode_sealInSession {node : LocalNode} {rand : Randoms} {peer : NodeId}
    {session next : Session} {plaintext bytes : ByteArray}
    -- The node seals the message packet `bytes` in the session.
    (h : sealInSession node rand peer session plaintext = .ok (bytes, next)) :
    -- The packet decodes to the masking IV, the nonce of the counter, the node ID and a message.
    ∃ message, Packet.decode peer bytes =
      .ok { maskingIv := rand.maskingIv
            header :=
              { nonce := counterNonce session.counter rand.nonceTail
                authdata := .message node.nodeId }
            message } := by
  unfold sealInSession at h
  cases hs : sealMessage session.outgoingKey node.nodeId peer rand.maskingIv
    (counterNonce session.counter rand.nonceTail) plaintext with
  | error e => simp [hs, bind, Except.bind] at h
  | ok b =>
    simp only [hs, bind, Except.bind, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    rw [← h.1]
    unfold sealMessage at hs
    obtain ⟨message, hdec, -⟩ := Proofs.Discv5.Packet.openPacket_sealPacket
      (decryptionError := SessionError.decryption) hs
    exact ⟨message, hdec⟩

/-! ## Challenges -/

/-- No session of a peer at an endpoint opens a packet: there is none, or its key fails. -/
def NoOpen (state : NodeState) (key : SessionCacheKey) (packet : Packet) : Prop :=
  ∀ session, state.session? key = some session →
    (openPacket SessionError.packet SessionError.decryption session.incomingKey packet).toOption =
      none

/-- While a challenge is pending and no session opens a message, it gets that WHOAREYOU again. -/
theorem receiveMessage_pending {node : LocalNode} {rand : Randoms} {now : Nat} {state : NodeState}
    {key : SessionCacheKey} {nonce : Vector UInt8 12} {packet : Packet} {challenge : SentChallenge}
    (noOpen : NoOpen state key packet)
    (pending : state.challenge? now key = some challenge) :
    receiveMessage node rand now state key nonce packet = (state, [challenge.packet]) := by
  cases hs : state.session? key with
  | none => simp [receiveMessage, hs, pending]
  | some session => simp [receiveMessage, hs, noOpen session hs, pending]

/-- A message that no session opens, with no pending challenge, gets a new WHOAREYOU. -/
theorem receiveMessage_new {node : LocalNode} {rand : Randoms} {now : Nat} {state : NodeState}
    -- The peer at an endpoint, the nonce and the packet of the message.
    {key : SessionCacheKey} {nonce : Vector UInt8 12} {packet : Packet}
    -- The new WHOAREYOU and its challenge data.
    {whoareyou challengeData : ByteArray}
    -- No session of the peer at this endpoint opens the packet, whatever other endpoints hold.
    (noOpen : NoOpen state key packet)
    -- No challenge for the peer at this endpoint is pending at `now`.
    (noChallenge : state.challenge? now key = none)
    -- The WHOAREYOU for the peer, which mirrors the nonce, is `whoareyou` with `challengeData`.
    (made : makeWhoareyou key.nodeId rand.maskingIv nonce rand.idNonce (node.knownSeq key.nodeId) =
      .ok (whoareyou, challengeData)) :
    -- The node stores the challenge for the peer at this endpoint, sent now.
    receiveMessage node rand now state key nonce packet =
      ({ state with
          challenges := putChallenge state.challenges key
            { packet := whoareyou, challengeData, sentAt := now } },
        -- The node sends the new WHOAREYOU.
        [whoareyou]) := by
  cases hs : state.session? key with
  | none => simp [receiveMessage, hs, noChallenge, made]
  | some session => simp [receiveMessage, hs, noOpen session hs, noChallenge, made]

/-- A second message that does not open, before the challenge expires, gets the same WHOAREYOU. -/
theorem receiveMessage_resend {node : LocalNode} {rand rand' : Randoms} {now later : Nat}
    -- The states before and after the first step, the peer at an endpoint, and two nonces.
    {state state' : NodeState} {key : SessionCacheKey} {nonce nonce' : Vector UInt8 12}
    -- The two packets, and the WHOAREYOU of the first step.
    {packet packet' : Packet} {whoareyou : ByteArray}
    -- No session of the peer at this endpoint, in the first state, opens the first packet.
    (noOpen : NoOpen state key packet)
    -- No session of the peer at this endpoint, in the first state, opens the second packet.
    (noOpen' : NoOpen state key packet')
    -- No challenge for the peer at this endpoint is pending at `now`.
    (noChallenge : state.challenge? now key = none)
    -- The time `later` is less than the handshake timeout after `now`.
    (soon : later < now + HANDSHAKE_TIMEOUT)
    -- The first step, at `now`, gives the state `state'` and sends the one packet `whoareyou`.
    (first : receiveMessage node rand now state key nonce packet = (state', [whoareyou])) :
    -- The second step, with any random values and nonce, keeps `state'` and resends `whoareyou`.
    receiveMessage node rand' later state' key nonce' packet' = (state', [whoareyou]) := by
  cases hm : makeWhoareyou key.nodeId rand.maskingIv nonce rand.idNonce
    (node.knownSeq key.nodeId) with
  | error e =>
    -- A WHOAREYOU that cannot be made sends nothing, unlike the first step.
    have silent : receiveMessage node rand now state key nonce packet = (state, []) := by
      cases hs : state.session? key with
      | none => simp [receiveMessage, hs, noChallenge, hm]
      | some session => simp [receiveMessage, hs, noOpen session hs, noChallenge, hm]
    rw [first] at silent
    simp at silent
  | ok made =>
    obtain ⟨bytes, challengeData⟩ := made
    rw [receiveMessage_new noOpen noChallenge hm] at first
    simp only [Prod.mk.injEq, List.cons.injEq, and_true] at first
    obtain ⟨rfl, rfl⟩ := first
    exact receiveMessage_pending (challenge := ⟨bytes, challengeData, now⟩) noOpen'
      (challenge?_eq_some.mpr
        ⟨getElem?_putChallenge_self _ _ _, by simpa [SentChallenge.live] using soon⟩)

/-- A WHOAREYOU from an endpoint with no pending request changes nothing and gets no answer. -/
theorem receiveWhoareyou_unsolicited {node : LocalNode} {rand : Randoms} {now : Nat}
    {state : NodeState} {endpoint : Endpoint} {bytes : ByteArray}
    (noRequest : state.requests[endpoint]? = none) :
    receiveWhoareyou node rand now state endpoint bytes = (state, []) := by
  simp [receiveWhoareyou, noRequest]

/-- A WHOAREYOU that mirrors another nonce than that of the pending request changes nothing. -/
theorem receiveWhoareyou_other_nonce {node : LocalNode} {rand : Randoms} {now : Nat}
    {state : NodeState} {endpoint : Endpoint} {bytes : ByteArray} {request : Request}
    {challenge : Challenge}
    (pending : state.requests[endpoint]? = some request)
    (read : readWhoareyou node.nodeId bytes = .ok challenge)
    (other : challenge.nonce ≠ request.nonce) :
    receiveWhoareyou node rand now state endpoint bytes = (state, []) := by
  simp [receiveWhoareyou, pending, read, other]

/-- A handshake packet from a peer with no pending challenge changes nothing and gets no answer.

So a handshake packet sent again, while no new challenge is stored, opens nothing. -/
theorem receiveHandshake_unchallenged {node : LocalNode} {rand : Randoms} {now : Nat}
    {state : NodeState} {key : SessionCacheKey} {record bytes : ByteArray}
    (noChallenge : state.challenge? now key = none) :
    receiveHandshake node rand now state key record bytes = (state, []) := by
  simp [receiveHandshake, noChallenge]

/-- A handshake packet that comes once the challenge of its endpoint has expired is ignored. -/
theorem receiveHandshake_expired {node : LocalNode} {rand : Randoms} {now : Nat}
    {state : NodeState} {key : SessionCacheKey} {record bytes : ByteArray}
    {challenge : SentChallenge}
    (stored : state.challenges[key]? = some challenge)
    (expired : challenge.sentAt + HANDSHAKE_TIMEOUT ≤ now) :
    receiveHandshake node rand now state key record bytes = (state, []) :=
  receiveHandshake_unchallenged (challenge?_expired stored expired)

/-- Answering in a session keeps the stored challenges. -/
theorem answerIn_challenges (node : LocalNode) (rand : Randoms) (now : Nat) (state : NodeState)
    (key : SessionCacheKey) (session : Session) (plaintext : ByteArray) :
    (answerIn node rand now state key session plaintext).1.challenges = state.challenges := by
  simp only [answerIn]
  split <;> (try split) <;> rfl

/-- A handshake that opens removes the challenge it answers from the store. -/
theorem getElem?_challenges_receiveHandshake {node : LocalNode} {rand : Randoms} {now : Nat}
    -- The state, the peer at an endpoint, and the record and bytes of the handshake packet.
    {state : NodeState} {key : SessionCacheKey} {record bytes : ByteArray}
    -- The pending challenge, the peer's public key, and what the node reads from the packet.
    {challenge : SentChallenge} {srcKey : Point} {received : HandshakeReceived}
    -- The challenge `challenge` is pending for the peer at this endpoint at `now`.
    (stored : state.challenge? now key = some challenge)
    -- The record of the packet, if any, verifies and gives `srcKey`; else the node holds `srcKey`.
    (known : handshakeKey node key.nodeId record = some srcKey)
    -- The packet opens under the challenge data and `srcKey`, and gives `received`.
    (opens : openHandshake node.staticKey challenge.challengeData node.nodeId srcKey bytes =
      .ok received) :
    -- After the step, the store holds no challenge for the peer at this endpoint.
    (receiveHandshake node rand now state key record bytes).1.challenges[key]? = none := by
  simp only [receiveHandshake, stored, known, opens]
  rw [answerIn_challenges]
  exact Std.TreeMap.getElem?_erase_self

/-- Right after a handshake opens, any handshake packet under its key changes nothing. -/
theorem receiveHandshake_replay {node : LocalNode} {rand rand' : Randoms} {now later : Nat}
    -- The state, the peer at an endpoint, and the records and bytes of two handshake packets.
    {state : NodeState} {key : SessionCacheKey} {record bytes record' bytes' : ByteArray}
    -- The pending challenge, the peer's public key, and what the node reads from the first packet.
    {challenge : SentChallenge} {srcKey : Point} {received : HandshakeReceived}
    -- The challenge `challenge` is pending for the peer at this endpoint at `now`.
    (stored : state.challenge? now key = some challenge)
    -- The record of the packet, if any, verifies and gives `srcKey`; else the node holds `srcKey`.
    (known : handshakeKey node key.nodeId record = some srcKey)
    -- The packet opens under the challenge data and `srcKey`, and gives `received`.
    (opens : openHandshake node.staticKey challenge.challengeData node.nodeId srcKey bytes =
      .ok received) :
    -- The state `next` follows the step that opens the handshake.
    let next := (receiveHandshake node rand now state key record bytes).1
    -- A next handshake packet, even the same one, at any time, keeps `next` and gets no answer.
    receiveHandshake node rand' later next key record' bytes' = (next, []) := by
  intro next
  apply receiveHandshake_unchallenged
  simp [NodeState.challenge?, next, getElem?_challenges_receiveHandshake stored known opens]

/-- With a pending challenge and the peer's key, a handshake changes nothing exactly when it fails.

So a replay after a new challenge is ignored exactly when it fails to open under that challenge. -/
theorem receiveHandshake_eq_self_iff {node : LocalNode} {rand : Randoms} {now : Nat}
    -- The state, the peer at an endpoint, and the record and bytes of the handshake packet.
    {state : NodeState} {key : SessionCacheKey} {record bytes : ByteArray}
    -- The pending challenge and the peer's public key.
    {challenge : SentChallenge} {srcKey : Point}
    -- The challenge `challenge` is pending for the peer at this endpoint at `now`.
    (stored : state.challenge? now key = some challenge)
    -- The record of the packet, if any, verifies and gives `srcKey`; else the node holds `srcKey`.
    (known : handshakeKey node key.nodeId record = some srcKey) :
    -- The step keeps the state and sends nothing exactly when the packet fails to open.
    receiveHandshake node rand now state key record bytes = (state, []) ↔
      ∃ error, openHandshake node.staticKey challenge.challengeData node.nodeId srcKey bytes =
        .error error := by
  constructor
  · intro same
    cases opens : openHandshake node.staticKey challenge.challengeData node.nodeId srcKey bytes with
    | error error => exact ⟨error, rfl⟩
    | ok received =>
      -- An opened packet removes the challenge, which the state still holds.
      have gone := getElem?_challenges_receiveHandshake (rand := rand) stored known opens
      rw [same, (challenge?_eq_some.mp stored).1] at gone
      cases gone
  · rintro ⟨error, fails⟩
    simp only [receiveHandshake, stored, known, fails]

/-! ## Steps -/

/-- While a challenge is pending, a message packet that no session opens gets that WHOAREYOU. -/
theorem receivePacket_resend {node : LocalNode} {rand : Randoms} {now : Nat} {state : NodeState}
    -- The endpoint, the bytes, the packet that they decode to, and its source ID.
    {endpoint : Endpoint} {bytes : ByteArray} {packet : Packet} {srcId : NodeId}
    -- The pending challenge.
    {challenge : SentChallenge}
    -- The bytes decode, at the node's ID, to `packet`.
    (decoded : Packet.decode node.nodeId bytes = .ok packet)
    -- The packet is an ordinary message packet from `srcId`.
    (message : packet.header.authdata = .message srcId)
    -- No session of `srcId` at this endpoint opens the packet.
    (noOpen : NoOpen state { nodeId := srcId, endpoint } packet)
    -- The challenge `challenge` is pending for `srcId` at this endpoint at `now`.
    (pending : state.challenge? now { nodeId := srcId, endpoint } = some challenge) :
    -- The state stays, and the node sends the WHOAREYOU of that challenge again.
    receivePacket node rand now state endpoint bytes = (state, [challenge.packet]) := by
  simp only [receivePacket, decoded, message]
  exact receiveMessage_pending noOpen pending

/-- A message packet from an endpoint where the peer has no session gets a new WHOAREYOU. -/
theorem receivePacket_endpoint {node : LocalNode} {rand : Randoms} {now : Nat} {state : NodeState}
    -- The endpoint, the bytes, the packet that they decode to, and its source ID.
    {endpoint : Endpoint} {bytes : ByteArray} {packet : Packet} {srcId : NodeId}
    -- The new WHOAREYOU and its challenge data.
    {whoareyou challengeData : ByteArray}
    -- The bytes decode, at the node's ID, to `packet`.
    (decoded : Packet.decode node.nodeId bytes = .ok packet)
    -- The packet is an ordinary message packet from `srcId`.
    (message : packet.header.authdata = .message srcId)
    -- The peer `srcId` has no session at this endpoint, whatever it holds at other endpoints.
    (noSession : state.session? { nodeId := srcId, endpoint } = none)
    -- No challenge for `srcId` at this endpoint is pending at `now`.
    (noChallenge : state.challenge? now { nodeId := srcId, endpoint } = none)
    -- The WHOAREYOU for `srcId`, which mirrors the packet's nonce, is `whoareyou` with its data.
    (made : makeWhoareyou srcId rand.maskingIv packet.header.nonce rand.idNonce
      (node.knownSeq srcId) = .ok (whoareyou, challengeData)) :
    -- The node stores the challenge for `srcId` at this endpoint, sent now.
    receivePacket node rand now state endpoint bytes =
      ({ state with
          challenges :=
            putChallenge state.challenges { nodeId := srcId, endpoint }
                { packet := whoareyou, challengeData, sentAt := now } },
        -- The node sends the new WHOAREYOU.
        [whoareyou]) := by
  simp only [receivePacket, decoded, message]
  refine receiveMessage_new (fun session h => ?_) noChallenge made
  simp [noSession] at h

/-- A WHOAREYOU packet from an endpoint with no pending request changes nothing. -/
theorem receivePacket_whoareyou_unsolicited {node : LocalNode} {rand : Randoms} {now : Nat}
    {state : NodeState} {endpoint : Endpoint} {bytes : ByteArray} {packet : Packet}
    {idNonce : Vector UInt8 16} {enrSeq : UInt64}
    (decoded : Packet.decode node.nodeId bytes = .ok packet)
    (isWhoareyou : packet.header.authdata = .whoareyou idNonce enrSeq)
    (noRequest : state.requests[endpoint]? = none) :
    receivePacket node rand now state endpoint bytes = (state, []) := by
  simp only [receivePacket, decoded, isWhoareyou]
  exact receiveWhoareyou_unsolicited noRequest

/-! ## Bounds -/

/-- Answering in a session keeps the session cache within `MAX_SESSIONS`. -/
theorem size_answerIn_le {node : LocalNode} {rand : Randoms} {now : Nat} {state : NodeState}
    {key : SessionCacheKey} {session : Session} {plaintext : ByteArray}
    (bounded : state.sessions.size ≤ MAX_SESSIONS) :
    (answerIn node rand now state key session plaintext).1.sessions.size ≤ MAX_SESSIONS := by
  unfold answerIn
  split
  · exact bounded
  · split
    · exact size_putSession_le bounded
    · exact bounded

/-- A received packet keeps the session cache and the store of challenges within their bounds. -/
theorem size_receivePacket_le {node : LocalNode} {rand : Randoms} {now : Nat} {state : NodeState}
    {endpoint : Endpoint} {bytes : ByteArray}
    (sessions : state.sessions.size ≤ MAX_SESSIONS)
    (challenges : state.challenges.size ≤ MAX_CHALLENGES) :
    (receivePacket node rand now state endpoint bytes).1.sessions.size ≤ MAX_SESSIONS ∧
      (receivePacket node rand now state endpoint bytes).1.challenges.size ≤ MAX_CHALLENGES := by
  -- Each branch keeps a store, stores one session, stores one challenge, or erases one.
  unfold receivePacket receiveMessage receiveWhoareyou receiveHandshake
  dsimp only
  repeat' split
  all_goals first
    | exact ⟨sessions, challenges⟩
    | exact ⟨size_putSession_le sessions, challenges⟩
    | exact ⟨sessions, size_putChallenge_le challenges⟩
    | exact ⟨size_answerIn_le (size_putSession_le sessions),
        by rw [answerIn_challenges]; exact challenges⟩
    | exact ⟨size_answerIn_le (size_putSession_le sessions),
        by rw [answerIn_challenges]; exact Nat.le_trans Std.TreeMap.size_erase_le challenges⟩

/-- A request keeps the session cache within `MAX_SESSIONS` and leaves the challenges as they are.
-/
theorem size_sendRequest_le {node : LocalNode} {rand : Randoms} {now : Nat} {state : NodeState}
    {key : SessionCacheKey} {unknownKey : Cryptography.Aes.Key .aes128} {plaintext : ByteArray}
    (sessions : state.sessions.size ≤ MAX_SESSIONS) :
    (sendRequest node rand now state key unknownKey plaintext).1.sessions.size ≤ MAX_SESSIONS ∧
      (sendRequest node rand now state key unknownKey plaintext).1.challenges =
        state.challenges := by
  unfold sendRequest
  dsimp only
  repeat' split
  all_goals first
    | exact ⟨sessions, rfl⟩
    | exact ⟨size_putSession_le sessions, rfl⟩

/-! ## The handshake -/

/-- A packet with the record of node A or none is checked under the key that node B holds of A. -/
theorem handshakeKey_eq {node : LocalNode} {srcId : NodeId} {record recordOfSrc : ByteArray}
    {srcKey : Point}
    -- Node B holds the key of the source.
    (held : node.publicKeyOf srcId = some srcKey)
    -- The record of the source verifies, and gives the same key.
    (verifies : recordKey srcId recordOfSrc = some srcKey)
    -- The record of the packet is the record of the source, or is empty.
    (sent : record = recordOfSrc ∨ record.isEmpty = true) :
    -- The packet is checked under that key.
    handshakeKey node srcId record = some srcKey := by
  unfold handshakeKey
  split
  · exact held
  · rcases sent with rfl | h
    · exact verifies
    · simp_all

/-- After a handshake run by both nodes, node B opens what node A seals, and the other way. -/
theorem handshake_agree {nodeA nodeB : LocalNode} {randA randB : Randoms} {nowA nowB sentAt : Nat}
    -- The states of both nodes before and after their steps, and the endpoints of the nodes.
    {stateA stateA' stateB stateB' : NodeState} {endpointA endpointB : Endpoint}
    -- The pending request, and the masking IV, ID nonce and sequence number of the WHOAREYOU.
    {request : Request} {maskingIv : Vector UInt8 16} {idNonce : Vector UInt8 16} {seq : UInt64}
    -- The WHOAREYOU, its challenge data, the handshake packet and the replies of node B.
    {whoareyou challengeData handshake : ByteArray} {replies : List ByteArray}
    -- The session of node A.
    {session : Session}
    -- Node A has the public key of node B.
    (keyOfB : nodeA.publicKeyOf nodeB.nodeId = some (Point.mul nodeB.staticKey Point.generator))
    -- Node B has the public key of node A.
    (keyOfA : nodeB.publicKeyOf nodeA.nodeId = some (Point.mul nodeA.staticKey Point.generator))
    -- The record of node A verifies, and gives its node ID and public key.
    (recordOfA :
      recordKey nodeA.nodeId nodeA.record = some (Point.mul nodeA.staticKey Point.generator))
    -- Node A has the request `request` pending at the endpoint `endpointB`.
    (pending : stateA.requests[endpointB]? = some request)
    -- The request goes to node B.
    (toB : request.id = nodeB.nodeId)
    -- The WHOAREYOU for node A, which mirrors the nonce of the request, is `whoareyou`.
    (made : makeWhoareyou nodeA.nodeId maskingIv request.nonce idNonce seq =
      .ok (whoareyou, challengeData))
    -- Node B still has that challenge pending for node A at `endpointA` at `nowB`.
    (kept : stateB.challenge? nowB { nodeId := nodeA.nodeId, endpoint := endpointA } =
      some { packet := whoareyou, challengeData, sentAt })
    -- Node A steps on the WHOAREYOU and sends the one handshake packet `handshake`.
    (stepA : receivePacket nodeA randA nowA stateA endpointB whoareyou = (stateA', [handshake]))
    -- Node B steps on the handshake packet.
    (stepB : receivePacket nodeB randB nowB stateB endpointA handshake = (stateB', replies))
    -- After its step, node A holds the session `session` with node B at `endpointB`.
    (sessionA : stateA'.session? { nodeId := nodeB.nodeId, endpoint := endpointB } = some session) :
    -- After its step, node B holds a session with node A at `endpointA`.
    (stateB'.session? { nodeId := nodeA.nodeId, endpoint := endpointA }).map
        (fun s => (s.incomingKey, s.outgoingKey)) =
      -- Node B opens under the key that node A seals with, and seals under the one A opens with.
      some (session.outgoingKey, session.incomingKey) := by
  obtain ⟨-, readA⟩ := Proofs.Discv5.Session.readWhoareyou_makeWhoareyou made
  simp only [receivePacket, decode_makeWhoareyou made] at stepA
  simp only [receiveWhoareyou, pending, readA, ite_true, toB, keyOfB] at stepA
  split at stepA
  · rename_i packet keys sealed
    simp only [Prod.mk.injEq, List.cons.injEq, and_true] at stepA
    obtain ⟨rfl, rfl⟩ := stepA
    simp only [NodeState.session?, getElem?_putSession_self, Option.map_some,
      Option.some.injEq] at sessionA
    subst sessionA
    obtain ⟨signature, ephemeral, message, decodedB⟩ := decode_sealHandshake sealed
    have opened := Proofs.Discv5.Handshake.openHandshake_sealHandshake sealed
    -- The record in the handshake of node A is its record or none, and either gives its key.
    have known : handshakeKey nodeB nodeA.nodeId
        (if seq = 0 ∨ seq < nodeA.enrSeq then nodeA.record else .empty) =
          some (Point.mul nodeA.staticKey Point.generator) :=
      handshakeKey_eq keyOfA recordOfA
        (by by_cases c : seq = 0 ∨ seq < nodeA.enrSeq <;> simp [c, ByteArray.isEmpty])
    simp only [receivePacket, decodedB, receiveHandshake, kept, known, opened] at stepB
    let keyA : SessionCacheKey := ⟨nodeA.nodeId, endpointA⟩
    have answered := answerIn_keys nodeB randB nowB
      { stateB with
        sessions := putSession stateB.sessions nowB keyA ⟨keys, false, 0⟩
        challenges := stateB.challenges.erase keyA }
      keyA ⟨keys, false, 0⟩ request.plaintext
      (by simp [NodeState.session?, getElem?_putSession_self])
    rw [stepB] at answered
    simpa [Session.incomingKey, Session.outgoingKey] using answered
  · simp at stepA

/-! ## Nonces -/

/-- Each of the first 4 bytes of a nonce is one big-endian byte of its counter. -/
theorem counterNonce_getElem (c : UInt32) (t : Vector UInt8 8) (i : Nat) (hi : i < 4) :
    (counterNonce c t)[i].toNat = c.toNat / 256 ^ (3 - i) % 256 := by
  rw [counterNonce, Vector.getElem_append_left hi]
  simp [Base.ByteOrder.getElem_toBE hi]

/-- Two nonces with different counters differ, whatever their last 8 bytes. -/
theorem counterNonce_ne {c1 c2 : UInt32} (differ : c1 ≠ c2) (t1 t2 : Vector UInt8 8) :
    counterNonce c1 t1 ≠ counterNonce c2 t2 := by
  intro h
  apply differ
  have byte (i : Nat) (hi : i < 4) :
      c1.toNat / 256 ^ (3 - i) % 256 = c2.toNat / 256 ^ (3 - i) % 256 := by
    rw [← counterNonce_getElem c1 t1 i hi, ← counterNonce_getElem c2 t2 i hi, h]
  have h0 := byte 0 (by decide)
  have h1 := byte 1 (by decide)
  have h2 := byte 2 (by decide)
  have h3 := byte 3 (by decide)
  simp only [Nat.reduceSub, Nat.reducePow, Nat.pow_zero, Nat.div_one] at h0 h1 h2 h3
  have b1 := c1.toNat_lt
  have b2 := c2.toNat_lt
  apply UInt32.toNat_inj.mp
  omega

/-- Two nonces are equal exactly when their counters and their last 8 bytes are. -/
theorem counterNonce_eq_iff {c1 c2 : UInt32} {t1 t2 : Vector UInt8 8} :
    counterNonce c1 t1 = counterNonce c2 t2 ↔ c1 = c2 ∧ t1 = t2 := by
  constructor
  · intro h
    by_cases hc : c1 = c2
    · exact ⟨hc, (Vector.append_inj h).2⟩
    · exact absurd h (counterNonce_ne hc t1 t2)
  · rintro ⟨rfl, rfl⟩
    rfl

/-- Sealing a message raises the counter of the session by one. -/
theorem counter_sealInSession {node : LocalNode} {rand : Randoms} {peer : NodeId}
    {session next : Session} {plaintext bytes : ByteArray}
    (h : sealInSession node rand peer session plaintext = .ok (bytes, next)) :
    next.counter = session.counter + 1 := by
  rw [sealInSession_next h]

/-- The counters `c + i` and `c + j` are equal exactly when `i` and `j` agree modulo `2^32`. -/
theorem counter_add_eq_iff (c : UInt32) (i j : Nat) :
    c + UInt32.ofNat i = c + UInt32.ofNat j ↔ i % 2 ^ 32 = j % 2 ^ 32 := by
  rw [UInt32.add_right_inj, ← UInt32.toNat_inj]
  simp [UInt32.toNat_ofNat']

/-- The counters of messages sealed one after another differ while fewer than `2^32` are sealed. -/
theorem counter_add_ne {c : UInt32} {i j : Nat} (hi : i < 2 ^ 32) (hj : j < 2 ^ 32)
    (differ : i ≠ j) : c + UInt32.ofNat i ≠ c + UInt32.ofNat j := by
  rw [ne_eq, counter_add_eq_iff, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj]
  exact differ

/-- Along messages sealed one after another, the counter of session `i` is the first plus `i`. -/
theorem counter_sealInSession_run {node : LocalNode} {peer : NodeId} {n : Nat}
    {rand : Nat → Randoms} {plaintext : Nat → ByteArray} {session : Nat → Session}
    {bytes : Nat → ByteArray}
    -- Message `i` is sealed in session `i`, which gives session `i + 1`.
    (run : ∀ i < n, sealInSession node (rand i) peer (session i) (plaintext i) =
      .ok (bytes i, session (i + 1)))
    -- Take one of the sessions of the run, the last one included.
    {i : Nat} (hi : i ≤ n) :
    -- Its counter is the first counter plus `i`.
    (session i).counter = (session 0).counter + UInt32.ofNat i := by
  induction i with
  | zero => simp
  | succ k ih =>
    rw [counter_sealInSession (run k (by omega)), ih (by omega), UInt32.add_assoc]
    congr 1
    apply UInt32.toNat_inj.mp
    simp [UInt32.toNat_ofNat', UInt32.toNat_add]

/-- Of `n` messages sealed one after another, packet `i` has the first counter plus `i`. -/
theorem decode_sealInSession_run {node : LocalNode} {peer : NodeId} {n : Nat}
    {rand : Nat → Randoms} {plaintext : Nat → ByteArray} {session : Nat → Session}
    {bytes : Nat → ByteArray}
    -- Message `i` is sealed in session `i`, which gives session `i + 1`.
    (run : ∀ i < n, sealInSession node (rand i) peer (session i) (plaintext i) =
      .ok (bytes i, session (i + 1)))
    -- Take one of the messages.
    {i : Nat} (hi : i < n) :
    -- Its nonce holds the first counter plus `i`, and its own random bytes.
    ∃ message, Packet.decode peer (bytes i) =
      .ok { maskingIv := (rand i).maskingIv
            header :=
              { nonce := counterNonce ((session 0).counter + UInt32.ofNat i) (rand i).nonceTail
                authdata := .message node.nodeId }
            message } := by
  rw [← counter_sealInSession_run run (Nat.le_of_lt hi)]
  exact decode_sealInSession (run i hi)

/-- Two packets sealed from two session states with different counters carry different nonces.

The counters of messages sealed one after another differ for `2^32` messages.

So the nonces of those messages differ too. -/
theorem seal_nonce_distinct {node : LocalNode} {rand1 rand2 : Randoms} {peer : NodeId}
    {session1 session2 next1 next2 : Session} {plaintext1 plaintext2 bytes1 bytes2 : ByteArray}
    (sealed1 : sealInSession node rand1 peer session1 plaintext1 = .ok (bytes1, next1))
    (sealed2 : sealInSession node rand2 peer session2 plaintext2 = .ok (bytes2, next2))
    (differ : session1.counter ≠ session2.counter) :
    (Packet.decode peer bytes1).map (·.header.nonce) ≠
      (Packet.decode peer bytes2).map (·.header.nonce) := by
  obtain ⟨m1, d1⟩ := decode_sealInSession sealed1
  obtain ⟨m2, d2⟩ := decode_sealInSession sealed2
  rw [d1, d2]
  intro h
  simp only [Except.map, Except.ok.injEq] at h
  exact counterNonce_ne differ _ _ h


/-! ## Size of unsolicited replies -/

/-- A WHOAREYOU packet made by a node is 63 bytes long. -/
theorem size_makeWhoareyou {nodeId : NodeId} {maskingIv : Vector UInt8 16}
    {nonce : Vector UInt8 12} {idNonce : Vector UInt8 16} {enrSeq : UInt64}
    {bytes challengeData : ByteArray}
    -- The node builds the WHOAREYOU packet `bytes` and its challenge data.
    (made : makeWhoareyou nodeId maskingIv nonce idNonce enrSeq = .ok (bytes, challengeData)) :
    -- The masking IV (16), static header (23) and WHOAREYOU authdata (24) total 63 bytes.
    bytes.size = 63 := by
  unfold makeWhoareyou at made
  obtain ⟨_, -, made⟩ := Base.bind_ok_iff.mp made
  obtain ⟨raw, hraw, made⟩ := Base.bind_ok_iff.mp made
  cases made
  rw [Proofs.Discv5.Packet.Packet.size_encode (Base.mapError_ok_iff.mp hraw)]
  change 39 + (idNonce.toList ++ (Base.ByteOrder.toBE 8 enrSeq.toNat).toList).length + 0 = 63
  rw [List.length_append, Vector.length_toList, Vector.length_toList]

/-- A WHOAREYOU header always encodes to 47 bytes. -/
private theorem header_encode_whoareyou (nonce : Vector UInt8 12) (idNonce : Vector UInt8 16)
    (enrSeq : UInt64) :
    ∃ hb, Header.encode { nonce, authdata := .whoareyou idNonce enrSeq } = .ok hb ∧
      hb.length = 47 := by
  have len : (Authdata.whoareyou idNonce enrSeq).encode.length = 24 := by
    change (idNonce.toList ++ (Base.ByteOrder.toBE 8 enrSeq.toNat).toList).length = 24
    rw [List.length_append, Vector.length_toList, Vector.length_toList]
  unfold Header.encode
  dsimp only
  rw [ite_eq_left (by rw [len]; rfl)]
  refine ⟨_, rfl, ?_⟩
  simp only [List.length_append, Vector.length_toList, List.length_cons, List.length_nil, len]
  rfl

/-- Building a WHOAREYOU packet always succeeds. -/
private theorem exists_makeWhoareyou (nodeId : NodeId) (maskingIv : Vector UInt8 16)
    (nonce : Vector UInt8 12) (idNonce : Vector UInt8 16) (enrSeq : UInt64) :
    ∃ bytes challengeData,
      makeWhoareyou nodeId maskingIv nonce idNonce enrSeq = .ok (bytes, challengeData) := by
  obtain ⟨hb, hh, hl⟩ := header_encode_whoareyou nonce idNonce enrSeq
  have ad : Packet.messageAd
      { maskingIv, header := { nonce, authdata := .whoareyou idNonce enrSeq }, message := .empty } =
      .ok ⟨(maskingIv.toList ++ hb).toArray⟩ := by
    unfold Packet.messageAd
    exact Base.bind_ok_iff.mpr ⟨hb, hh, rfl⟩
  have enc : Packet.encode nodeId
      { maskingIv, header := { nonce, authdata := .whoareyou idNonce enrSeq }, message := .empty } =
      .ok ⟨(maskingIv.toList ++ mask nodeId maskingIv hb ++
        ByteArray.empty.data.toList).toArray⟩ := by
    unfold Packet.encode
    refine Base.bind_ok_iff.mpr ⟨hb, hh, ?_⟩
    dsimp only
    have sz : (ByteArray.mk (maskingIv.toList ++ mask nodeId maskingIv hb ++
        ByteArray.empty.data.toList).toArray).size = 63 := by
      change (maskingIv.toList ++ mask nodeId maskingIv hb ++
        ByteArray.empty.data.toList).toArray.size = 63
      simp only [List.size_toArray, List.length_append, Vector.length_toList,
        Proofs.Discv5.Packet.length_mask, hl]
      rfl
    rw [ite_eq_right (by simp), ite_eq_right (by rw [sz]; decide)]
    rfl
  exact ⟨_, _, by
    unfold makeWhoareyou
    exact Base.bind_ok_iff.mpr ⟨_, Base.mapError_ok_iff.mpr ad,
      Base.bind_ok_iff.mpr ⟨_, Base.mapError_ok_iff.mpr enc, rfl⟩⟩⟩

/-- Every entry remaining after storing a challenge is either the new one or a previous entry. -/
private theorem getElem?_putChallenge_of_some {m : Std.TreeMap SessionCacheKey SentChallenge}
    {k k' : SessionCacheKey} {c c' : SentChallenge}
    (h : (putChallenge m k c)[k']? = some c') : c' = c ∨ m[k']? = some c' := by
  have ins : ∀ m : Std.TreeMap SessionCacheKey SentChallenge,
      (m.insert k c)[k']? = some c' → c' = c ∨ m[k']? = some c' := by
    intro m h
    rw [Std.TreeMap.getElem?_insert] at h
    split at h
    · exact Or.inl (Option.some.inj h).symm
    · exact Or.inr h
  unfold putChallenge at h
  split at h
  · exact ins m h
  · cases ho : oldest m SentChallenge.sentAt with
    | none =>
      rw [ho] at h
      exact ins m h
    | some old =>
      rw [ho] at h
      rcases ins _ h with e | e
      · exact Or.inl e
      · right
        rw [Std.TreeMap.getElem?_erase] at e
        split at e
        · cases e
        · exact e

/-- Every entry remaining after erasing a key was already present. -/
private theorem getElem?_erase_of_some {m : Std.TreeMap SessionCacheKey SentChallenge}
    {k k' : SessionCacheKey} {c : SentChallenge}
    (h : (m.erase k)[k']? = some c) : m[k']? = some c := by
  rw [Std.TreeMap.getElem?_erase] at h
  split at h
  · cases h
  · exact h

/-- Receiving a message packet keeps every stored challenge at 63 bytes. -/
private theorem challenges_size_of_receiveMessage {node : LocalNode} {rand : Randoms} {now : Nat}
    {state : NodeState} {key : SessionCacheKey} {nonce : Vector UInt8 12} {packet : Packet}
    (sized : ∀ (k : SessionCacheKey) (c : SentChallenge),
      state.challenges[k]? = some c → c.packet.size = 63) :
    ∀ (k : SessionCacheKey) (c : SentChallenge),
      (receiveMessage node rand now state key nonce packet).1.challenges[k]? = some c →
      c.packet.size = 63 := by
  by_cases hopen : ∃ session pt, state.session? key = some session ∧
      openPacket SessionError.packet SessionError.decryption session.incomingKey packet = .ok pt
  · obtain ⟨session, pt, hs, ho⟩ := hopen
    have step : receiveMessage node rand now state key nonce packet =
        answerIn node rand now { state with
          sessions := putSession state.sessions now key session
          requests := if (match state.requests[key.endpoint]? with
              | some request => decide (request.id = key.nodeId)
              | none => false) then state.requests.erase key.endpoint else state.requests }
          key session pt := by
      unfold receiveMessage
      rw [hs]
      dsimp only
      rw [ho]
      rfl
    rw [step]
    intro k c hk
    rw [answerIn_challenges] at hk
    exact sized k c hk
  · have noOpen : NoOpen state key packet := fun session hs => by
      cases ho : openPacket SessionError.packet SessionError.decryption session.incomingKey
          packet with
      | error _ => rfl
      | ok pt => exact absurd ⟨session, pt, hs, ho⟩ hopen
    cases hc : state.challenge? now key with
    | some c =>
      rw [receiveMessage_pending noOpen hc]
      exact sized
    | none =>
      obtain ⟨w, cd, hm⟩ :=
        exists_makeWhoareyou key.nodeId rand.maskingIv nonce rand.idNonce (node.knownSeq key.nodeId)
      rw [receiveMessage_new noOpen hc hm]
      intro k c hk
      rcases getElem?_putChallenge_of_some hk with rfl | prev
      · exact size_makeWhoareyou hm
      · exact sized k c prev

/-- Receiving a handshake packet keeps every stored challenge at 63 bytes. -/
private theorem challenges_size_of_receiveHandshake {node : LocalNode} {rand : Randoms} {now : Nat}
    {state : NodeState} {key : SessionCacheKey} {record bytes : ByteArray}
    (sized : ∀ (k : SessionCacheKey) (c : SentChallenge),
      state.challenges[k]? = some c → c.packet.size = 63) :
    ∀ (k : SessionCacheKey) (c : SentChallenge),
      (receiveHandshake node rand now state key record bytes).1.challenges[k]? = some c →
      c.packet.size = 63 := by
  unfold receiveHandshake
  cases hc : state.challenge? now key with
  | none => exact sized
  | some c =>
    cases hk : handshakeKey node key.nodeId record with
    | none => exact sized
    | some srcKey =>
      dsimp only
      cases ho : openHandshake node.staticKey c.challengeData node.nodeId srcKey bytes with
      | error _ => exact sized
      | ok received =>
        dsimp only
        intro k c' hk'
        rw [answerIn_challenges] at hk'
        exact sized k c' (getElem?_erase_of_some hk')

/-- Receiving a WHOAREYOU packet keeps every stored challenge at 63 bytes. -/
private theorem challenges_size_of_receiveWhoareyou {node : LocalNode} {rand : Randoms} {now : Nat}
    {state : NodeState} {endpoint : Endpoint} {bytes : ByteArray}
    (sized : ∀ (k : SessionCacheKey) (c : SentChallenge),
      state.challenges[k]? = some c → c.packet.size = 63) :
    ∀ (k : SessionCacheKey) (c : SentChallenge),
      (receiveWhoareyou node rand now state endpoint bytes).1.challenges[k]? = some c →
      c.packet.size = 63 := by
  unfold receiveWhoareyou
  cases hreq : state.requests[endpoint]? with
  | none => exact sized
  | some request =>
    cases hread : readWhoareyou node.nodeId bytes with
    | error _ => exact sized
    | ok ch =>
      dsimp only
      split
      · cases hkey : node.publicKeyOf request.id with
        | none => exact sized
        | some destKey =>
          dsimp only
          cases hseal : sealHandshake rand.ephemeralKey node.staticKey ch.challengeData
              node.nodeId request.id destKey rand.maskingIv (counterNonce 0 rand.nonceTail)
              (if ch.enrSeq = 0 ∨ ch.enrSeq < node.enrSeq then node.record else .empty)
              request.plaintext with
          | error _ => exact sized
          | ok sealed => exact sized
      · exact sized

/-- Receiving any packet keeps every stored challenge at 63 bytes. -/
theorem challenges_size_of_receivePacket {node : LocalNode} {rand : Randoms} {now : Nat}
    {state : NodeState} {endpoint : Endpoint} {bytes : ByteArray}
    -- Every challenge already stored in `state` is 63 bytes long.
    (sized : ∀ (k : SessionCacheKey) (c : SentChallenge),
      state.challenges[k]? = some c → c.packet.size = 63) :
    -- Every challenge stored after receiving `bytes` is still 63 bytes long.
    ∀ (k : SessionCacheKey) (c : SentChallenge),
      (receivePacket node rand now state endpoint bytes).1.challenges[k]? = some c →
      c.packet.size = 63 := by
  unfold receivePacket
  cases hd : Packet.decode node.nodeId bytes with
  | error _ => exact sized
  | ok packet =>
    dsimp only
    cases ha : packet.header.authdata with
    | message srcId => exact challenges_size_of_receiveMessage sized
    | whoareyou idn seq => exact challenges_size_of_receiveWhoareyou sized
    | handshake srcId sig eph record => exact challenges_size_of_receiveHandshake sized

/-- Sending a request keeps every stored challenge at 63 bytes. -/
theorem challenges_size_of_sendRequest {node : LocalNode} {rand : Randoms} {now : Nat}
    {state : NodeState} {key : SessionCacheKey} {unknownKey : Cryptography.Aes.Key .aes128}
    {plaintext : ByteArray}
    -- Every challenge already stored in `state` is 63 bytes long.
    (sized : ∀ (k : SessionCacheKey) (c : SentChallenge),
      state.challenges[k]? = some c → c.packet.size = 63) :
    -- Every challenge stored after sending a request is still 63 bytes long.
    ∀ (k : SessionCacheKey) (c : SentChallenge),
      (sendRequest node rand now state key unknownKey plaintext).1.challenges[k]? = some c →
      c.packet.size = 63 := by
  unfold sendRequest
  cases hs : state.session? key with
  | some session =>
    dsimp only
    cases hseal : sealInSession node rand key.nodeId session plaintext with
    | error _ => exact sized
    | ok sealed => exact sized
  | none =>
    dsimp only
    cases hseal : sealMessage unknownKey node.nodeId key.nodeId rand.maskingIv
        (counterNonce 0 rand.nonceTail) plaintext with
    | error _ => exact sized
    | ok sealed => exact sized

/-- A decoded message packet is at least 71 bytes long. -/
private theorem size_of_decode_message {destId : NodeId} {bytes : ByteArray} {packet : Packet}
    {srcId : NodeId}
    (hd : Packet.decode destId bytes = .ok packet)
    (ha : packet.header.authdata = .message srcId) :
    71 ≤ bytes.size := by
  have sz :=
    Proofs.Discv5.Packet.Packet.size_encode (Proofs.Discv5.Packet.Packet.encode_of_decode hd)
  rw [ha] at sz
  have len : (Authdata.message srcId).encode.length = 32 := Vector.length_toList
  omega

/-- To an endpoint with no pending request, an unopened packet gets at most one 63-byte reply.

Any reply is at least 8 bytes shorter than the datagram unless the node's keys open the packet. -/
theorem receivePacket_unsolicited_reply {node : LocalNode} {rand : Randoms} {now : Nat}
    {state : NodeState} {endpoint : Endpoint} {bytes reply : ByteArray}
    -- Every stored challenge is a 63-byte WHOAREYOU packet.
    (sized : ∀ (k : SessionCacheKey) (c : SentChallenge),
      state.challenges[k]? = some c → c.packet.size = 63)
    -- The node has no request pending to `endpoint`.
    (unsolicited : state.requests[endpoint]? = none)
    -- The node sends `reply` back on receiving `bytes` from `endpoint`.
    (sent : reply ∈ (receivePacket node rand now state endpoint bytes).2) :
    -- Either `reply` is the sole reply, 63 bytes long and at least 8 bytes shorter than `bytes`,
    ((receivePacket node rand now state endpoint bytes).2 = [reply] ∧ reply.size = 63 ∧
        reply.size + 8 ≤ bytes.size) ∨
      -- or `bytes` decodes to a packet that opens under a session or challenge for `endpoint`.
      ∃ packet, Packet.decode node.nodeId bytes = .ok packet ∧
        ((∃ srcId session plaintext, packet.header.authdata = .message srcId ∧
            state.session? { nodeId := srcId, endpoint } = some session ∧
            openPacket SessionError.packet SessionError.decryption session.incomingKey packet =
              .ok plaintext) ∨
         (∃ srcId signature ephemeral record challenge key received,
            packet.header.authdata = .handshake srcId signature ephemeral record ∧
            state.challenge? now { nodeId := srcId, endpoint } = some challenge ∧
            openHandshake node.staticKey challenge.challengeData node.nodeId key bytes =
              .ok received)) := by
  cases hd : Packet.decode node.nodeId bytes with
  | error _ =>
    have step : receivePacket node rand now state endpoint bytes = (state, []) := by
      unfold receivePacket
      rw [hd]
    rw [step] at sent
    exact absurd sent List.not_mem_nil
  | ok packet =>
    cases ha : packet.header.authdata with
    | whoareyou idn seq =>
      have step : receivePacket node rand now state endpoint bytes =
          receiveWhoareyou node rand now state endpoint bytes := by
        unfold receivePacket
        rw [hd]
        dsimp only
        rw [ha]
      rw [step, receiveWhoareyou_unsolicited unsolicited] at sent
      exact absurd sent List.not_mem_nil
    | handshake srcId sig eph record =>
      have step : receivePacket node rand now state endpoint bytes =
          receiveHandshake node rand now state { nodeId := srcId, endpoint } record bytes := by
        unfold receivePacket
        rw [hd]
        dsimp only
        rw [ha]
      rw [step] at sent
      cases hc : state.challenge? now { nodeId := srcId, endpoint } with
      | none =>
        rw [receiveHandshake_unchallenged hc] at sent
        exact absurd sent List.not_mem_nil
      | some c =>
        by_cases ho : ∃ key received,
            openHandshake node.staticKey c.challengeData node.nodeId key bytes = .ok received
        · obtain ⟨key, received, ho⟩ := ho
          exact Or.inr ⟨packet, rfl, Or.inr ⟨srcId, sig, eph, record, c, key, received, ha, hc, ho⟩⟩
        · have noneSent :
              receiveHandshake node rand now state { nodeId := srcId, endpoint } record bytes =
                (state, []) := by
            unfold receiveHandshake
            rw [hc]
            cases hk : handshakeKey node srcId record with
            | none => rfl
            | some key =>
              cases ho' : openHandshake node.staticKey c.challengeData node.nodeId key bytes with
              | error _ => simp [ho']
              | ok r => exact absurd ⟨key, r, ho'⟩ ho
          rw [noneSent] at sent
          exact absurd sent List.not_mem_nil
    | message srcId =>
      have step : receivePacket node rand now state endpoint bytes =
          receiveMessage node rand now state { nodeId := srcId, endpoint }
            packet.header.nonce packet := by
        unfold receivePacket
        rw [hd]
        dsimp only
        rw [ha]
      have minSize := size_of_decode_message hd ha
      by_cases hopen : ∃ session pt,
          state.session? { nodeId := srcId, endpoint } = some session ∧
          openPacket SessionError.packet SessionError.decryption session.incomingKey packet = .ok pt
      · obtain ⟨session, pt, hs, ho⟩ := hopen
        exact Or.inr ⟨packet, rfl, Or.inl ⟨srcId, session, pt, ha, hs, ho⟩⟩
      · have noOpen : NoOpen state { nodeId := srcId, endpoint } packet := fun session hs => by
          cases ho : openPacket SessionError.packet SessionError.decryption session.incomingKey
              packet with
          | error _ => rfl
          | ok pt => exact absurd ⟨session, pt, hs, ho⟩ hopen
        left
        cases hc : state.challenge? now { nodeId := srcId, endpoint } with
        | some c =>
          rw [step, receiveMessage_pending noOpen hc] at sent ⊢
          have r := List.mem_singleton.mp sent
          have sz := sized _ _ (challenge?_eq_some.mp hc).1
          subst r
          exact ⟨rfl, sz, by omega⟩
        | none =>
          obtain ⟨w, cd, hm⟩ := exists_makeWhoareyou srcId rand.maskingIv packet.header.nonce
            rand.idNonce (node.knownSeq srcId)
          rw [step, receiveMessage_new noOpen hc hm] at sent ⊢
          have r := List.mem_singleton.mp sent
          have sz := size_makeWhoareyou hm
          subst r
          exact ⟨rfl, sz, by omega⟩

/-- An empty message packet has 71 bytes, and a fresh node answers it with one 63-byte reply. -/
theorem receivePacket_empty_message_whoareyou {node : LocalNode} {rand : Randoms} {now : Nat}
    {endpoint : Endpoint} {maskingIv : Vector UInt8 16} {nonce : Vector UInt8 12}
    {srcId : NodeId} {bytes : ByteArray}
    -- `bytes` is the encoding of a message packet with an empty payload.
    (encoded : Packet.encode node.nodeId
      { maskingIv, header := { nonce, authdata := .message srcId }, message := .empty } =
      .ok bytes) :
    -- The packet is 71 bytes long, and the empty node answers with one 63-byte WHOAREYOU packet.
    bytes.size = 71 ∧
      ∃ reply, (receivePacket node rand now NodeState.empty endpoint bytes).2 = [reply] ∧
        reply.size = 63 := by
  have sz := Proofs.Discv5.Packet.Packet.size_encode encoded
  refine ⟨by rw [sz]; change 39 + srcId.toList.length + 0 = 71; rw [Vector.length_toList], ?_⟩
  have hd := Proofs.Discv5.Packet.Packet.decode_encode encoded
  obtain ⟨w, cd, hm⟩ :=
    exists_makeWhoareyou srcId rand.maskingIv nonce rand.idNonce (node.knownSeq srcId)
  refine ⟨w, ?_, size_makeWhoareyou hm⟩
  have noS : NodeState.empty.session? { nodeId := srcId, endpoint } = none := by
    simp [NodeState.session?, NodeState.empty]
  have noC : NodeState.empty.challenge? now { nodeId := srcId, endpoint } = none := by
    simp [NodeState.challenge?, NodeState.empty]
  rw [receivePacket_endpoint hd rfl noS noC hm]

end EthLib.Networking.Discv5
