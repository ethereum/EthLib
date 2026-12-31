module

public import EthLib.Base.Except
public import EthLib.Execution.Network.Session
import EthLib.Base.Proofs.List
import Std.Data.TreeSet.Lemmas

/-!
# Proofs: the eth session

Before the peer's Status, a session rejects every message other than Status.

Before both Status messages, this node sends nothing but Status.

After the peer's Status, a response must answer a pending request.

Along any run of a session, a Transactions message sends no transaction that went out before.

Nor does it send one that came from the peer, or one that the peer announced.

Once the peer's Status has arrived, sends can move ahead of receives without changing a run's end.
-/

@[expose] public section

namespace EthLib.Execution.Network

open EthLib.Base
open EthLib.Networking.Devp2p
open EthLib.Serialization.Rlp

/-- Before the peer's Status, every message other than Status is rejected. -/
theorem receiveEth_beforeStatus (s : ForkSchedule) (number timestamp : Nat) (session : EthSession)
    (m : Message) (h : session.remoteStatus = none) (hm : ∀ st, m ≠ .status st) :
    receiveEth s number timestamp session m = .error (.beforeStatus m.id) := by
  cases m <;> simp_all [receiveEth] <;> rfl

/-- Before the peer's Status, a Status is accepted exactly when it passes the checks of Status.

It then records the Status and changes nothing else. -/
theorem receiveEth_status_iff (s : ForkSchedule) (number timestamp : Nat) (session : EthSession)
    (st : Status) (h : session.remoteStatus = none) (next : EthSession) (v : EthVerdict) :
    receiveEth s number timestamp session (.status st) = .ok (next, v) ↔
      checkStatus session.version s number timestamp st = .ok () ∧
        next = { session with remoteStatus := some st } ∧ v = .accept := by
  unfold receiveEth
  rw [h]
  simp only [bind_ok_iff, Except.mapError]
  cases checkStatus session.version s number timestamp st with
  | error e => simp
  | ok u => cases u; simp [pure, Except.pure, eq_comm]

/-- In an active session, a response either answers a pending request or is unsolicited. -/
private theorem receiveEth_active_response (s : ForkSchedule) (number timestamp : Nat)
    -- Take the session, the Status of the peer, the message and its request ID.
    (session : EthSession) (st : Status) (m : Message) (i : UInt64)
    -- The peer's Status has arrived.
    (hs : session.remoteStatus = some st)
    -- The message is a response with the request ID `i`.
    (hi : m.responseId? = some i) :
    -- The session receives the message as follows.
    receiveEth s number timestamp session m =
      -- If it answers a pending request, the oldest one goes and the message's hashes are recorded.
      if session.pendingRequests.any (Message.answers · m) = true then
        .ok ({ session with
              pendingRequests := session.pendingRequests.eraseP (Message.answers · m)
              receivedTxs := session.receivedTxs ++ m.transactionHashes
              announcedTxs := session.announcedTxs ++ m.announcedHashes }, .accept)
      -- Otherwise it is rejected as unsolicited.
      else .error (.unsolicited i) := by
  cases m <;> simp_all [receiveEth, Message.responseId?] <;> split <;> rfl

/-- An accepted response removes exactly one pending request, the oldest one it answers. -/
theorem receiveEth_response (s : ForkSchedule) (number timestamp : Nat)
    (session next : EthSession) (v : EthVerdict) (m : Message) (hr : m.responseId?.isSome)
    (h : receiveEth s number timestamp session m = .ok (next, v)) :
    ∃ before q after, session.pendingRequests = before ++ q :: after ∧
      next.pendingRequests = before ++ after ∧ Message.answers q m = true ∧
      ∀ q' ∈ before, Message.answers q' m = false := by
  obtain ⟨st, hs⟩ : ∃ st, session.remoteStatus = some st := by
    cases hs : session.remoteStatus with
    | some st => exact ⟨st, rfl⟩
    | none =>
      have hm : ∀ st, m ≠ .status st := by
        rintro st rfl
        simp [Message.responseId?] at hr
      rw [receiveEth_beforeStatus s number timestamp session m hs hm] at h
      cases h
  obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp hr
  rw [receiveEth_active_response s number timestamp session st m i hs hi] at h
  split at h
  · rename_i hany
    obtain ⟨q, hq, hqa⟩ := List.any_eq_true.mp hany
    obtain ⟨a, l1, l2, hb, hpa, hl, he⟩ := List.exists_of_eraseP (p := (Message.answers · m)) hq hqa
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨l1, a, l2, hl, by simp [he], hpa, fun q' hq' => by simpa using hb q' hq'⟩
  · simp at h

/-- In an active session, a response that answers no pending request is rejected. -/
theorem receiveEth_unsolicited (s : ForkSchedule) (number timestamp : Nat) (session : EthSession)
    (st : Status) (m : Message) (i : UInt64) (h : session.remoteStatus = some st)
    (hr : m.responseId? = some i)
    (hn : ∀ q ∈ session.pendingRequests, Message.answers q m = false) :
    receiveEth s number timestamp session m = .error (.unsolicited i) := by
  rw [receiveEth_active_response s number timestamp session st m i h hr]
  split
  · rename_i hany
    obtain ⟨q, hq, hqa⟩ := List.any_eq_true.mp hany
    rw [hn q hq] at hqa
    cases hqa
  · rfl

/-- One receive leaves the hashes sent alone and appends those of the message received.

It appends the hashes that the message announces too. -/
private theorem receiveEth_txs (s : ForkSchedule) (number timestamp : Nat)
    (session next : EthSession) (v : EthVerdict) (m : Message)
    (h : receiveEth s number timestamp session m = .ok (next, v)) :
    next.sentTxs = session.sentTxs ∧
      next.receivedTxs = session.receivedTxs ++ m.transactionHashes ∧
      next.announcedTxs = session.announcedTxs ++ m.announcedHashes := by
  unfold receiveEth at h
  cases hs : session.remoteStatus with
  | none =>
    rw [hs] at h
    dsimp only at h
    split at h
    · rename_i st
      simp only [bind_ok_iff] at h
      obtain ⟨-, -, rfl, -⟩ := h
      simp [Message.transactionHashes, Message.announcedHashes]
    · simp at h
  | some st =>
    rw [hs] at h
    dsimp only at h
    split at h
    · simp at h
    · obtain ⟨rfl, -⟩ := Prod.mk.inj (Except.ok.inj h)
      simp [Message.transactionHashes, Message.announcedHashes]
    · obtain ⟨rfl, -⟩ := Prod.mk.inj (Except.ok.inj h)
      simp [Message.transactionHashes, Message.announcedHashes]
    · split at h
      · obtain ⟨rfl, -⟩ := Prod.mk.inj (Except.ok.inj h)
        simp [Message.transactionHashes, Message.announcedHashes]
      · simp at h
    · split at h <;> (try split at h) <;>
        simp [bind_ok_iff, pure, Except.pure] at h <;>
        (obtain ⟨rfl, -⟩ := h; simp)

/-- A received message leaves the hashes sent alone. -/
theorem receiveEth_sentTxs (s : ForkSchedule) (number timestamp : Nat) (session next : EthSession)
    (v : EthVerdict) (m : Message)
    (h : receiveEth s number timestamp session m = .ok (next, v)) :
    next.sentTxs = session.sentTxs :=
  (receiveEth_txs s number timestamp session next v m h).1

/-- A received message appends to the hashes received exactly those of the transactions it holds.
-/
theorem receiveEth_receivedTxs (s : ForkSchedule) (number timestamp : Nat)
    (session next : EthSession) (v : EthVerdict) (m : Message)
    (h : receiveEth s number timestamp session m = .ok (next, v)) :
    next.receivedTxs = session.receivedTxs ++ m.transactionHashes :=
  (receiveEth_txs s number timestamp session next v m h).2.1

/-- A received message appends to the hashes announced exactly those that it announces. -/
theorem receiveEth_announcedTxs (s : ForkSchedule) (number timestamp : Nat)
    (session next : EthSession) (v : EthVerdict) (m : Message)
    (h : receiveEth s number timestamp session m = .ok (next, v)) :
    next.announcedTxs = session.announcedTxs ++ m.announcedHashes :=
  (receiveEth_txs s number timestamp session next v m h).2.2

/-- A sent message adds itself to the pending requests exactly when it is a request. -/
theorem sendEth_pendingRequests (session next : EthSession) (m : Message)
    (h : sendEth session m = some next) :
    next.pendingRequests =
      if m.isRequest then session.pendingRequests ++ [m] else session.pendingRequests := by
  cases m <;> cases hb : session.statusSent && session.remoteStatus.isSome <;>
    simp [sendEth, hb, Message.isRequest, Message.transactionHashes] at h ⊢
  all_goals (obtain ⟨_, _, _, rfl⟩ := h; rfl)

/-- One send records the hashes of its message as sent, and keeps the hashes received.

It keeps the hashes announced too. -/
private theorem sendEth_step (session next : EthSession) (m : Message)
    (h : sendEth session m = some next) :
    next.sentTxs = session.sentTxs ++ (EthEvent.sent m).sentHashes ∧
      next.receivedTxs = session.receivedTxs ∧ next.announcedTxs = session.announcedTxs := by
  cases m <;> cases hb : session.statusSent && session.remoteStatus.isSome <;>
    simp [sendEth, hb, EthEvent.sentHashes, Message.transactionHashes, Message.isRequest] at h ⊢
  all_goals (obtain ⟨_, rfl⟩ := h; simp)

/-- One send of a Transactions message keeps its hashes fresh. -/
private theorem sendEth_transactions (session next : EthSession) (txs : List Encoded)
    (h : sendEth session (.transactions txs) = some next) :
    txs.map wireHash ≠ [] ∧ (txs.map wireHash).Nodup ∧
      ∀ x ∈ txs.map wireHash,
        x ∉ session.sentTxs ∧ x ∉ session.receivedTxs ∧ x ∉ session.announcedTxs := by
  cases hb : session.statusSent && session.remoteStatus.isSome <;>
    simp only [sendEth, hb] at h
  · cases h
  · -- The send goes through only when the hashes are fresh.
    split at h
    · rename_i fresh
      obtain ⟨hne, hscan, hall, -⟩ := fresh
      refine ⟨hne, ?_, fun x hx => ?_⟩
      · simpa [Message.transactionHashes] using hscan
      -- A hash outside the search tree is in none of the lists.
      · have hx' := List.all_eq_true.mp hall x hx
        simp only [EthSession.knownTxs, Std.TreeSet.contains_ofList, Bool.not_eq_true',
          List.contains_eq_mem, decide_eq_false_iff_not, List.mem_append, not_or] at hx'
        exact ⟨hx'.1.1, hx'.1.2, hx'.2⟩
    · cases h

/-- This node never sends a Transactions message that holds a transaction it may not send whole. -/
theorem sendEth_blob (session : EthSession) {txs : List Encoded} {tx : Encoded}
    (hmem : tx ∈ txs) (hblob : mayBroadcastWire tx = false) :
    sendEth session (.transactions txs) = none := by
  cases hb : session.statusSent && session.remoteStatus.isSome <;>
    simp only [sendEth, hb]
  -- The send needs every transaction to be one that may go whole, and `tx` is not.
  · split
    · rename_i fresh
      obtain ⟨-, -, -, hall⟩ := fresh
      simpa [hblob] using List.all_eq_true.mp hall tx hmem
    · rfl

/-- This node never sends a Transactions message that holds a transaction the peer announced. -/
theorem sendEth_announced (session : EthSession) {txs : List Encoded} {tx : Encoded}
    (hmem : tx ∈ txs) (hann : wireHash tx ∈ session.announcedTxs) :
    sendEth session (.transactions txs) = none := by
  cases h : sendEth session (.transactions txs) with
  | none => rfl
  | some next =>
    -- A send that goes through holds no hash that the peer announced.
    exact absurd hann
      ((sendEth_transactions session next txs h).2.2 _ (List.mem_map_of_mem hmem)).2.2

/-- Once both Status messages have passed, this node sends a Transactions message of new hashes. -/
theorem sendEth_transactions_of_fresh (session : EthSession) (txs : List Encoded)
    -- This node has sent its Status.
    (sent : session.statusSent = true)
    -- The peer's Status has arrived.
    (active : session.remoteStatus.isSome = true)
    -- The message holds at least one transaction.
    (hne : txs ≠ [])
    -- No hash appears twice.
    (hnd : (txs.map wireHash).Nodup)
    -- No hash was sent to the peer, received from it, or announced by it.
    (hfresh : ∀ x ∈ txs.map wireHash,
      x ∉ session.sentTxs ∧ x ∉ session.receivedTxs ∧ x ∉ session.announcedTxs)
    -- Each transaction may be sent whole, so none is a blob transaction.
    (hblob : ∀ tx ∈ txs, mayBroadcastWire tx = true) :
    -- The send goes through, its hashes count as sent, and nothing else changes.
    sendEth session (.transactions txs) =
      some { session with sentTxs := session.sentTxs ++ txs.map wireHash } := by
  -- No hash is in the search tree of the known hashes.
  have hall : (txs.map wireHash).all (fun x => !session.knownTxs.contains x) = true := by
    rw [List.all_eq_true]
    intro x hx
    obtain ⟨a, b, c⟩ := hfresh x hx
    simp [EthSession.knownTxs, Std.TreeSet.contains_ofList, a, b, c]
  have hb : txs.all mayBroadcastWire = true := List.all_eq_true.mpr hblob
  simp [sendEth, sent, active, Message.transactionHashes, hne, hnd, hb] at hall ⊢
  intro x hx
  have := hall x hx
  rw [← Std.TreeSet.contains_iff_mem]; simp [this]

/-- Once both Status messages have passed, this node sends any answer of PooledTransactions.

It does so whatever the peer knows.

Its hashes then count as sent, and nothing else changes. -/
theorem sendEth_pooledTransactions (session : EthSession) (requestId : UInt64)
    (txs : List Encoded) (sent : session.statusSent = true)
    (active : session.remoteStatus.isSome = true) :
    sendEth session (.pooledTransactions requestId txs) =
      some { session with sentTxs := session.sentTxs ++ txs.map wireHash } := by
  simp [sendEth, sent, active, Message.transactionHashes]

/-- Once both Status messages have passed, this node sends any NewPooledTransactionHashes.

It does so even when the peer knows a hash that it announces, and nothing changes. -/
theorem sendEth_newPooledTransactionHashes (session : EthSession) (a : Announcement)
    (sent : session.statusSent = true) (active : session.remoteStatus.isSome = true) :
    sendEth session (.newPooledTransactionHashes a) = some session := by
  simp [sendEth, sent, active, Message.isRequest]

/-- Before the peer's Status, this node may send nothing but Status. -/
theorem sendEth_beforeStatus (session : EthSession) (m : Message)
    (h : session.remoteStatus = none) (hm : ∀ st, m ≠ .status st) :
    sendEth session m = none := by
  cases m <;> simp_all [sendEth]

/-- Before this node sends its own Status, it may send nothing else. -/
theorem sendEth_beforeOwnStatus (session : EthSession) (m : Message)
    (h : session.statusSent = false) (hm : ∀ st, m ≠ .status st) :
    sendEth session m = none := by
  cases m <;> simp_all [sendEth]

/-- In an active session, NewBlockHashes and NewBlock are discarded and change nothing. -/
theorem receiveEth_discard (s : ForkSchedule) (number timestamp : Nat) (session : EthSession)
    (st : Status) (m : Message) (h : session.remoteStatus = some st)
    (hm : (∃ blocks, m = .newBlockHashes blocks) ∨ ∃ block td, m = .newBlock block td) :
    receiveEth s number timestamp session m = .ok (session, .discard) := by
  rcases hm with ⟨b, rfl⟩ | ⟨b, td, rfl⟩ <;> simp [receiveEth, h] <;> rfl

/-- In an active session, a BlockRangeUpdate is rejected exactly when its range is out of order.

A range in order is accepted and changes nothing, however far it reaches. -/
theorem receiveEth_blockRangeUpdate (s : ForkSchedule) (number timestamp : Nat)
    (session : EthSession) (st : Status) (r : BlockRange) (h : session.remoteStatus = some st) :
    receiveEth s number timestamp session (.blockRangeUpdate r) =
      if r.Valid then .ok (session, .accept) else .error (.badRange r.earliest r.latest) := by
  simp only [receiveEth, h]
  split <;> rfl

/-- In an active session, a second Status is rejected. -/
theorem receiveEth_secondStatus (s : ForkSchedule) (number timestamp : Nat) (session : EthSession)
    (st st' : Status) (h : session.remoteStatus = some st) :
    receiveEth s number timestamp session (.status st') = .error .secondStatus := by
  simp [receiveEth, h]
  rfl

/-- One event moves a session to the next one, which a run chains. -/
private def EthSession.step (s : ForkSchedule) (number timestamp : Nat) (session : EthSession)
    (event : EthEvent) : Option EthSession :=
  match event with
  | .sent m => sendEth session m
  | .received m => ((receiveEth s number timestamp session m).toOption).map (·.1)

/-- A run on an event followed by more events runs the rest from the session after the event. -/
private theorem run_cons (s : ForkSchedule) (number timestamp : Nat) (session : EthSession)
    (e : EthEvent) (es : List EthEvent) :
    session.run s number timestamp (e :: es) =
      (EthSession.step s number timestamp session e).bind fun s' =>
        s'.run s number timestamp es := by
  simp only [EthSession.run, List.foldlM_cons]
  rfl

/-- A run on two lists of events runs the second from the session after the first. -/
private theorem run_append (s : ForkSchedule) (number timestamp : Nat) (session : EthSession)
    (a b : List EthEvent) :
    session.run s number timestamp (a ++ b) =
      (session.run s number timestamp a).bind fun s1 => s1.run s number timestamp b := by
  simp only [EthSession.run, List.foldlM_append]
  rfl

/-- One event records the hashes it sends, and appends the hashes it receives and announces. -/
private theorem step_tracks (s : ForkSchedule) (number timestamp : Nat) (session next : EthSession)
    (event : EthEvent) (h : EthSession.step s number timestamp session event = some next) :
    next.sentTxs = session.sentTxs ++ event.sentHashes ∧
      next.receivedTxs = session.receivedTxs ++ event.receivedHashes ∧
      next.announcedTxs = session.announcedTxs ++ event.announcedHashes := by
  cases event with
  | sent m =>
    obtain ⟨h1, h2, h3⟩ := sendEth_step session next m h
    simp [EthEvent.receivedHashes, EthEvent.announcedHashes, h1, h2, h3]
  | received m =>
    simp only [EthSession.step] at h
    cases hr : receiveEth s number timestamp session m with
    | error e => simp [hr, Except.toOption] at h
    | ok r =>
      obtain ⟨next', v⟩ := r
      simp [hr, Except.toOption] at h
      subst h
      obtain ⟨hs, hr2, ha⟩ := receiveEth_txs s number timestamp session next' v m hr
      simp [EthEvent.sentHashes, EthEvent.receivedHashes, EthEvent.announcedHashes, hs, hr2, ha]

/-- A run records the hashes of its events, in order. -/
private theorem run_tracks (s : ForkSchedule) (number timestamp : Nat) (events : List EthEvent) :
    ∀ (session next : EthSession), session.run s number timestamp events = some next →
      next.sentTxs = session.sentTxs ++ events.flatMap EthEvent.sentHashes ∧
        next.receivedTxs = session.receivedTxs ++ events.flatMap EthEvent.receivedHashes ∧
        next.announcedTxs = session.announcedTxs ++ events.flatMap EthEvent.announcedHashes := by
  induction events with
  | nil =>
    intro session next h
    simp [EthSession.run] at h
    subst h
    simp
  | cons e es ih =>
    intro session next h
    rw [run_cons] at h
    obtain ⟨s1, h1, h2⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨a1, a2, a3⟩ := step_tracks s number timestamp session s1 e h1
    obtain ⟨b1, b2, b3⟩ := ih s1 next h2
    simp [b1, b2, b3, a1, a2, a3]

/-- A run appends to the hashes sent those of each Transactions and PooledTransactions it sends.
-/
theorem run_sentTxs (s : ForkSchedule) (number timestamp : Nat) (session next : EthSession)
    (events : List EthEvent) (h : session.run s number timestamp events = some next) :
    next.sentTxs = session.sentTxs ++ events.flatMap EthEvent.sentHashes :=
  (run_tracks s number timestamp events session next h).1

/-- A run appends to the hashes announced those of each NewPooledTransactionHashes it receives. -/
theorem run_announcedTxs (s : ForkSchedule) (number timestamp : Nat) (session next : EthSession)
    (events : List EthEvent) (h : session.run s number timestamp events = some next) :
    next.announcedTxs = session.announcedTxs ++ events.flatMap EthEvent.announcedHashes :=
  (run_tracks s number timestamp events session next h).2.2

/-- Each Transactions message of a run holds new transactions, at least one and none twice. -/
theorem run_no_resend (s : ForkSchedule) (number timestamp : Nat) (session next : EthSession)
    -- Take the events of the run, split around one Transactions message `txs` that this node sends.
    (events before after : List EthEvent) (txs : List Encoded)
    -- The run of the events goes through, from `session` to `next`.
    (h : session.run s number timestamp events = some next)
    -- The events are `before`, then the send of `txs`, then `after`.
    (hev : events = before ++ .sent (.transactions txs) :: after) :
    -- The message holds at least one transaction.
    (txs.map wireHash) ≠ [] ∧
      -- No hash appears twice.
      (txs.map wireHash).Nodup ∧
      -- Each of its hashes meets the six conditions below.
      ∀ x ∈ txs.map wireHash,
        -- It was not sent to the peer before the run.
        x ∉ session.sentTxs ∧
        -- It was not sent to the peer earlier in the run.
        x ∉ before.flatMap EthEvent.sentHashes ∧
        -- It was not received from the peer before the run.
        x ∉ session.receivedTxs ∧
        -- It was not received from the peer earlier in the run.
        x ∉ before.flatMap EthEvent.receivedHashes ∧
        -- It was not announced by the peer before the run.
        x ∉ session.announcedTxs ∧
        -- It was not announced by the peer earlier in the run.
        x ∉ before.flatMap EthEvent.announcedHashes := by
  subst hev
  rw [run_append] at h
  obtain ⟨s1, hr, h2⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨t1, t2, t3⟩ := run_tracks s number timestamp before session s1 hr
  rw [run_cons] at h2
  obtain ⟨s2, h3, -⟩ := Option.bind_eq_some_iff.mp h2
  have h3 : sendEth s1 (.transactions txs) = some s2 := h3
  obtain ⟨hne, hnd, hf⟩ := sendEth_transactions s1 s2 txs h3
  refine ⟨hne, hnd, fun x hx => ?_⟩
  obtain ⟨c1, c2, c3⟩ := hf x hx
  rw [t1] at c1
  rw [t2] at c2
  rw [t3] at c3
  simp only [List.mem_append, not_or] at c1 c2 c3
  exact ⟨c1.1, c1.2, c2.1, c2.2, c3.1, c3.2⟩

/-- Each transaction of each Transactions message of a run is one that may go whole. -/
theorem run_no_blob (s : ForkSchedule) (number timestamp : Nat) (session next : EthSession)
    (events before after : List EthEvent) (txs : List Encoded)
    (h : session.run s number timestamp events = some next)
    (hev : events = before ++ .sent (.transactions txs) :: after) :
    ∀ tx ∈ txs, mayBroadcastWire tx = true := by
  subst hev
  rw [run_append] at h
  obtain ⟨s1, -, h2⟩ := Option.bind_eq_some_iff.mp h
  rw [run_cons] at h2
  obtain ⟨s2, h3, -⟩ := Option.bind_eq_some_iff.mp h2
  have h3 : sendEth s1 (.transactions txs) = some s2 := h3
  intro tx hmem
  -- A transaction that may not go whole would make the send fail.
  cases hw : mayBroadcastWire tx
  · rw [sendEth_blob s1 hmem hw] at h3
    cases h3
  · rfl

/-- The eth requirement of snap holds exactly when some shared capability is named eth. -/
theorem snapAllowed_iff (offsets : List (Capability × Nat)) :
    snapAllowed offsets = true ↔ ∃ c n, (c, n) ∈ offsets ∧ c.name = ETH_NAME := by
  simp only [snapAllowed, List.any_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨⟨c, n⟩, hm, hc⟩
    exact ⟨c, n, hm, hc⟩
  · rintro ⟨c, n, hm, hc⟩
    exact ⟨(c, n), hm, hc⟩

/-! ## Reordering sent and received events -/

/-- The events of a run that this node sends, in order. -/
def sentEvents (events : List EthEvent) : List EthEvent :=
  events.filter fun | .sent _ => true | .received _ => false

/-- The events of a run that the peer sends, in order. -/
def receivedEvents (events : List EthEvent) : List EthEvent :=
  events.filter fun | .sent _ => false | .received _ => true

/-- The session with its own Status flag set, and outgoing requests and hashes appended. -/
private def pushOutgoing (session : EthSession) (requests : List Message) (hashes : List Hash32) :
    EthSession :=
  { session with
    statusSent := true
    pendingRequests := session.pendingRequests ++ requests
    sentTxs := session.sentTxs ++ hashes }

/-- In an active session, a receive keeps both Status fields and commutes with outgoing changes. -/
private theorem receiveEth_pushOutgoing {s : ForkSchedule} {number timestamp : Nat}
    {session next : EthSession} {m : Message} {st : Status} {verdict : EthVerdict}
    -- The peer's Status has arrived.
    (active : session.remoteStatus = some st)
    -- The session receives `m`.
    (h : receiveEth s number timestamp session m = .ok (next, verdict)) :
    -- The peer's Status stays.
    next.remoteStatus = some st ∧
      -- This node's Status flag stays.
      next.statusSent = session.statusSent ∧
      -- Receiving `m` after outgoing changes gives the same changes after the receive.
      ∀ requests hashes, receiveEth s number timestamp (pushOutgoing session requests hashes) m =
        .ok (pushOutgoing next requests hashes, verdict) := by
  obtain ⟨version, remote, ownSent, pending, sentTxs, receivedTxs, announcedTxs⟩ := session
  change remote = some st at active
  subst remote
  cases m <;> simp only [receiveEth, Message.responseId?, bind, Except.bind,
      pure, Except.pure] at h
  all_goals try contradiction
  all_goals try (cases h; exact ⟨rfl, rfl, fun _ _ => rfl⟩)
  all_goals
    split at h
    · rename_i answered
      cases h
      refine ⟨rfl, rfl, fun requests hashes => ?_⟩
      simp only [receiveEth, pushOutgoing, Message.responseId?, List.any_append, answered,
        Bool.true_or, ↓reduceIte, bind, Except.bind, pure, Except.pure, List.eraseP_append]
    · contradiction

/-- A send that succeeds after a receive also succeeds before it, with the same changes. -/
private theorem sendEth_before_receive {s : ForkSchedule} {number timestamp : Nat}
    {session middle next : EthSession} {received sent : Message} {st : Status}
    {verdict : EthVerdict}
    -- The peer's Status has arrived.
    (active : session.remoteStatus = some st)
    -- The session receives a message.
    (h : receiveEth s number timestamp session received = .ok (middle, verdict))
    -- Then it sends one.
    (g : sendEth middle sent = some next) :
    -- The send makes the same outgoing changes before the receive as after it.
    ∃ requests hashes, sendEth session sent = some (pushOutgoing session requests hashes) ∧
      next = pushOutgoing middle requests hashes := by
  obtain ⟨middleActive, sameSent, -⟩ := receiveEth_pushOutgoing active h
  obtain ⟨sameSentTxs, receivedTxs, announcedTxs⟩ := receiveEth_txs s number timestamp session
    middle verdict received h
  -- Every send that goes through leaves this node's Status flag set.
  refine ⟨if sent.isRequest then [sent] else [], sent.transactionHashes, ?_⟩
  cases ownSent : session.statusSent
  -- Before this node's Status, only a Status goes through, on both sides of the receive.
  · cases sent <;> simp_all [sendEth, pushOutgoing, Message.isRequest, Message.transactionHashes]
  -- After it, every message passes the same gate on both sides of the receive.
  cases sent <;> simp only [sendEth, sameSent, middleActive, ownSent, active, Option.isSome_some,
    Bool.and_self, Message.isRequest, Bool.false_eq_true, ↓reduceIte] at g ⊢
  all_goals try
    (cases g
     cases session
     cases middle
     simp_all [pushOutgoing, Message.transactionHashes]
     done)
  rename_i txs
  split at g
  · rename_i fresh
    obtain ⟨nonempty, noRepeat, unknown, broadcast⟩ := fresh
    -- Every hash unknown after the receive was unknown before it.
    have unknownBefore : (Message.transactionHashes (.transactions txs)).all
        (fun hash => !session.knownTxs.contains hash) = true := by
      apply List.all_eq_true.mpr
      intro hash mem
      have absent := List.all_eq_true.mp unknown hash mem
      simp only [EthSession.knownTxs, Std.TreeSet.contains_ofList, Bool.not_eq_true',
        List.contains_eq_mem, decide_eq_false_iff_not, sameSentTxs, receivedTxs, announcedTxs,
        List.mem_append, not_or] at absent ⊢
      exact ⟨⟨absent.1.1, absent.1.2.1⟩, absent.2.1⟩
    cases g
    rw [ite_eq_left ⟨nonempty, noRepeat, unknownBefore, broadcast⟩]
    simp_all [pushOutgoing]
  · contradiction

/-- A successful receive step comes with the verdict of the receive. -/
private theorem receiveEth_of_step {s : ForkSchedule} {number timestamp : Nat}
    {session next : EthSession} {m : Message}
    (h : EthSession.step s number timestamp session (.received m) = some next) :
    ∃ verdict, receiveEth s number timestamp session m = .ok (next, verdict) := by
  cases eq : receiveEth s number timestamp session m with
  | error e => simp [EthSession.step, eq, Except.toOption] at h
  | ok result =>
    simp only [EthSession.step, eq, Except.toOption, Option.map_some, Option.some.injEq] at h
    exact ⟨result.2, by rw [← h]⟩

/-- Every step of an active session keeps the peer's Status. -/
private theorem step_remoteStatus {s : ForkSchedule} {number timestamp : Nat}
    {session next : EthSession} {st : Status} {event : EthEvent}
    (active : session.remoteStatus = some st)
    (h : EthSession.step s number timestamp session event = some next) :
    next.remoteStatus = some st := by
  cases event with
  | received m =>
    obtain ⟨verdict, received⟩ := receiveEth_of_step h
    exact (receiveEth_pushOutgoing active received).1
  | sent m =>
    cases m <;> cases hgate : session.statusSent && session.remoteStatus.isSome <;>
      simp only [EthSession.step, sendEth, hgate] at h
    all_goals first | cases h | (split at h <;> cases h)
    all_goals exact active

/-- In an active session, a send right after a receive can go first, to the same end. -/
private theorem run_swap {s : ForkSchedule} {number timestamp : Nat} {session last : EthSession}
    {received sent : Message} {st : Status} {events : List EthEvent}
    (active : session.remoteStatus = some st)
    (h : session.run s number timestamp (.received received :: .sent sent :: events) = some last) :
    session.run s number timestamp (.sent sent :: .received received :: events) = some last := by
  rw [run_cons, Option.bind_eq_some_iff] at h
  obtain ⟨middle, receiveStep, h⟩ := h
  obtain ⟨verdict, receive⟩ := receiveEth_of_step receiveStep
  rw [run_cons, Option.bind_eq_some_iff] at h
  obtain ⟨next, sendStep, rest⟩ := h
  obtain ⟨requests, hashes, send, rfl⟩ := sendEth_before_receive active receive sendStep
  have commute := (receiveEth_pushOutgoing active receive).2.2 requests hashes
  rw [run_cons, Option.bind_eq_some_iff]
  refine ⟨_, send, ?_⟩
  rw [run_cons, Option.bind_eq_some_iff]
  exact ⟨_, by simp [EthSession.step, Except.toOption, commute], rest⟩

/-- In an active session, a send can move before the received events of a list, to the same end. -/
private theorem run_send_first {s : ForkSchedule} {number timestamp : Nat}
    {session last : EthSession} {sent : Message} {st : Status} (before : List EthEvent)
    {events : List EthEvent} (active : session.remoteStatus = some st)
    (h : session.run s number timestamp
      (receivedEvents before ++ .sent sent :: events) = some last) :
    session.run s number timestamp
      (.sent sent :: (receivedEvents before ++ events)) = some last := by
  induction before generalizing session with
  | nil => exact h
  | cons event before ih =>
    cases event with
    | sent m => exact ih active (by simpa [receivedEvents] using h)
    | received m =>
      simp only [receivedEvents, List.filter_cons, ↓reduceIte, List.cons_append] at h ⊢
      rw [run_cons, Option.bind_eq_some_iff] at h
      obtain ⟨middle, step, rest⟩ := h
      apply run_swap active
      rw [run_cons, Option.bind_eq_some_iff]
      exact ⟨middle, step, ih (step_remoteStatus active step) rest⟩

/-- In an active session, a receive can move past the sent events of a list, to the same end. -/
private theorem run_receive_last {s : ForkSchedule} {number timestamp : Nat}
    {session last : EthSession} {received : Message} {st : Status} (before : List EthEvent)
    {events : List EthEvent} (active : session.remoteStatus = some st)
    (h : session.run s number timestamp
      (.received received :: (sentEvents before ++ events)) = some last) :
    session.run s number timestamp
      (sentEvents before ++ .received received :: events) = some last := by
  induction before generalizing session with
  | nil => exact h
  | cons event before ih =>
    cases event with
    | received m => exact ih active (by simpa [sentEvents] using h)
    | sent m =>
      simp only [sentEvents, List.filter_cons, ↓reduceIte, List.cons_append] at h ⊢
      have swapped := run_swap active h
      rw [run_cons, Option.bind_eq_some_iff] at swapped
      obtain ⟨middle, step, rest⟩ := swapped
      rw [run_cons, Option.bind_eq_some_iff]
      exact ⟨middle, step, ih (step_remoteStatus active step) rest⟩

/-- In an active session, receiving first implies the listed order, which implies sending first. -/
private theorem run_reorder {s : ForkSchedule} {number timestamp : Nat}
    {session last : EthSession} {st : Status}
    -- The peer's Status has arrived.
    (active : session.remoteStatus = some st) (events : List EthEvent) :
    -- Receiving first reaches `last` only if the listed order does.
    (session.run s number timestamp (receivedEvents events ++ sentEvents events) = some last →
        session.run s number timestamp events = some last) ∧
      -- The listed order reaches `last` only if sending first does.
      (session.run s number timestamp events = some last →
        session.run s number timestamp (sentEvents events ++ receivedEvents events) =
          some last) := by
  induction events generalizing session with
  | nil => exact ⟨id, id⟩
  | cons event events ih =>
    cases event <;> simp only [sentEvents, receivedEvents, List.filter_cons, ↓reduceIte,
      Bool.false_eq_true, List.cons_append] at ih ⊢
    · constructor
      · intro h
        have slid := run_send_first _ active h
        rw [run_cons, Option.bind_eq_some_iff] at slid ⊢
        obtain ⟨middle, step, rest⟩ := slid
        exact ⟨middle, step, (ih (step_remoteStatus active step)).1 rest⟩
      · intro h
        rw [run_cons, Option.bind_eq_some_iff] at h ⊢
        obtain ⟨middle, step, rest⟩ := h
        exact ⟨middle, step, (ih (step_remoteStatus active step)).2 rest⟩
    · constructor
      · intro h
        rw [run_cons, Option.bind_eq_some_iff] at h ⊢
        obtain ⟨middle, step, rest⟩ := h
        exact ⟨middle, step, (ih (step_remoteStatus active step)).1 rest⟩
      · intro h
        rw [run_cons, Option.bind_eq_some_iff] at h
        obtain ⟨middle, step, rest⟩ := h
        apply run_receive_last _ active
        rw [run_cons, Option.bind_eq_some_iff]
        exact ⟨middle, step, (ih (step_remoteStatus active step)).2 rest⟩
/-- Once the peer's Status has arrived, receiving first reaches what the events as listed reach. -/
theorem run_of_run_received_append_sent (s : ForkSchedule) (number timestamp : Nat)
    (session next : EthSession) (events : List EthEvent)
    -- The peer's Status has arrived.
    (active : session.remoteStatus.isSome)
    -- Receiving all the received messages first, then sending the others, reaches `next`.
    (h : session.run s number timestamp (receivedEvents events ++ sentEvents events) = some next) :
    -- Then the events as listed reach `next` too.
    session.run s number timestamp events = some next := by
  obtain ⟨st, remote⟩ := Option.isSome_iff_exists.mp active
  exact (run_reorder remote events).1 h

/-- Once the peer's Status has arrived, a run that goes through also goes through sending first. -/
theorem run_sent_append_received_of_run (s : ForkSchedule) (number timestamp : Nat)
    (session next : EthSession) (events : List EthEvent)
    -- The peer's Status has arrived.
    (active : session.remoteStatus.isSome)
    -- The events as listed reach `next`.
    (h : session.run s number timestamp events = some next) :
    -- Then sending all the sent messages first, then receiving the others, reaches `next`.
    session.run s number timestamp (sentEvents events ++ receivedEvents events) = some next := by
  obtain ⟨st, remote⟩ := Option.isSome_iff_exists.mp active
  exact (run_reorder remote events).2 h

end EthLib.Execution.Network
