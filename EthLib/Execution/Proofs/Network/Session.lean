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

Nor does it send one back to the peer it came from.
-/

@[expose] public section

namespace EthLib.Execution.Network

open EthLib.Base
open EthLib.Networking.Devp2p
open EthLib.Serialization.Rlp

/-- Two byte arrays compare equal exactly when they are equal. -/
private theorem byteArray_beq_iff (a b : ByteArray) : (a == b) = true ↔ a = b := by
  show (a.data == b.data) = true ↔ a = b
  rw [beq_iff_eq, ByteArray.ext_iff]

/-- Before the peer's Status, every message other than Status is rejected. -/
theorem receiveEth_beforeStatus (s : Schedule) (number timestamp : Nat) (fork : Fork)
    (session : EthSession)
    (m : Message) (h : session.remoteStatus = none) (hm : ∀ st, m ≠ .status st) :
    receiveEth s number timestamp fork session m = .error (.beforeStatus m.id) := by
  cases m <;> simp_all [receiveEth] <;> rfl

/-- Before the peer's Status, a Status is accepted exactly when it passes the checks of Status.

It then records the Status and changes nothing else. -/
theorem receiveEth_status_iff (s : Schedule) (number timestamp : Nat) (fork : Fork)
    (session : EthSession)
    (st : Status) (h : session.remoteStatus = none) (next : EthSession) (v : EthVerdict) :
    receiveEth s number timestamp fork session (.status st) = .ok (next, v) ↔
      checkStatus session.version s number timestamp st = .ok () ∧
        next = { session with remoteStatus := some st } ∧ v = .accept := by
  unfold receiveEth
  rw [h]
  simp only [bind_ok_iff, Except.mapError]
  cases checkStatus session.version s number timestamp st with
  | error e => simp
  | ok u => cases u; simp [pure, Except.pure, eq_comm]

/-- In an active session, a response either answers a pending request or is unsolicited. -/
private theorem receiveEth_active_response (s : Schedule) (number timestamp : Nat) (fork : Fork)
    (session : EthSession) (st : Status) (m : Message) (i : UInt64)
    (hs : session.remoteStatus = some st) (hi : m.responseId? = some i) :
    receiveEth s number timestamp fork session m =
      if session.pending.any (Message.answers · m) = true then
        .ok ({ session with
              pending := session.pending.eraseP (Message.answers · m)
              receivedTxs := session.receivedTxs ++ m.transactionHashes fork }, .accept)
      else .error (.unsolicited i) := by
  cases m <;> simp_all [receiveEth, Message.responseId?] <;> split <;> rfl

/-- An accepted response removes exactly one pending request, the oldest one it answers. -/
theorem receiveEth_response (s : Schedule) (number timestamp : Nat) (fork : Fork)
    (session next : EthSession)
    (v : EthVerdict) (m : Message) (hr : m.responseId?.isSome)
    (h : receiveEth s number timestamp fork session m = .ok (next, v)) :
    ∃ before q after, session.pending = before ++ q :: after ∧
      next.pending = before ++ after ∧ Message.answers q m = true ∧
      ∀ q' ∈ before, Message.answers q' m = false := by
  obtain ⟨st, hs⟩ : ∃ st, session.remoteStatus = some st := by
    cases hs : session.remoteStatus with
    | some st => exact ⟨st, rfl⟩
    | none =>
      have hm : ∀ st, m ≠ .status st := by
        rintro st rfl
        simp [Message.responseId?] at hr
      rw [receiveEth_beforeStatus s number timestamp fork session m hs hm] at h
      cases h
  obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp hr
  rw [receiveEth_active_response s number timestamp fork session st m i hs hi] at h
  split at h
  · rename_i hany
    obtain ⟨q, hq, hqa⟩ := List.any_eq_true.mp hany
    obtain ⟨a, l1, l2, hb, hpa, hl, he⟩ := List.exists_of_eraseP (p := (Message.answers · m)) hq hqa
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨l1, a, l2, hl, by simp [he], hpa, fun q' hq' => by simpa using hb q' hq'⟩
  · simp at h

/-- In an active session, a response that answers no pending request is rejected. -/
theorem receiveEth_unsolicited (s : Schedule) (number timestamp : Nat) (fork : Fork)
    (session : EthSession)
    (st : Status) (m : Message) (i : UInt64) (h : session.remoteStatus = some st)
    (hr : m.responseId? = some i) (hn : ∀ q ∈ session.pending, Message.answers q m = false) :
    receiveEth s number timestamp fork session m = .error (.unsolicited i) := by
  rw [receiveEth_active_response s number timestamp fork session st m i h hr]
  split
  · rename_i hany
    obtain ⟨q, hq, hqa⟩ := List.any_eq_true.mp hany
    rw [hn q hq] at hqa
    cases hqa
  · rfl

/-- One receive leaves the hashes sent alone and appends those of the message received. -/
private theorem receiveEth_txs (s : Schedule) (number timestamp : Nat) (fork : Fork)
    (session next : EthSession)
    (v : EthVerdict) (m : Message)
    (h : receiveEth s number timestamp fork session m = .ok (next, v)) :
    next.sentTxs = session.sentTxs ∧
      next.receivedTxs = session.receivedTxs ++ m.transactionHashes fork := by
  unfold receiveEth at h
  cases hs : session.remoteStatus with
  | none =>
    rw [hs] at h
    dsimp only at h
    split at h
    · rename_i st
      simp only [bind_ok_iff] at h
      obtain ⟨-, -, rfl, -⟩ := h
      simp [Message.transactionHashes]
    · simp at h
  | some st =>
    rw [hs] at h
    dsimp only at h
    split at h
    · simp at h
    · obtain ⟨rfl, -⟩ := Prod.mk.inj (Except.ok.inj h)
      simp [Message.transactionHashes]
    · obtain ⟨rfl, -⟩ := Prod.mk.inj (Except.ok.inj h)
      simp [Message.transactionHashes]
    · split at h
      · obtain ⟨rfl, -⟩ := Prod.mk.inj (Except.ok.inj h)
        simp [Message.transactionHashes]
      · simp at h
    · split at h <;> (try split at h) <;>
        simp [bind_ok_iff, pure, Except.pure] at h <;>
        (obtain ⟨rfl, -⟩ := h; simp)

/-- A received message leaves the hashes sent alone. -/
theorem receiveEth_sentTxs (s : Schedule) (number timestamp : Nat) (fork : Fork)
    (session next : EthSession)
    (v : EthVerdict) (m : Message)
    (h : receiveEth s number timestamp fork session m = .ok (next, v)) :
    next.sentTxs = session.sentTxs :=
  (receiveEth_txs s number timestamp fork session next v m h).1

/-- A received message appends to the hashes received exactly those of the transactions it holds.
-/
theorem receiveEth_receivedTxs (s : Schedule) (number timestamp : Nat) (fork : Fork)
    (session next : EthSession) (v : EthVerdict) (m : Message)
    (h : receiveEth s number timestamp fork session m = .ok (next, v)) :
    next.receivedTxs = session.receivedTxs ++ m.transactionHashes fork :=
  (receiveEth_txs s number timestamp fork session next v m h).2

/-- A sent message adds itself to the pending requests exactly when it is a request. -/
theorem sendEth_pending (fork : Fork) (session next : EthSession) (m : Message)
    (h : sendEth fork session m = some next) :
    next.pending = if m.isRequest then session.pending ++ [m] else session.pending := by
  cases m <;> cases hb : session.statusSent && session.remoteStatus.isSome <;>
    simp [sendEth, hb, Message.isRequest, Message.transactionHashes] at h ⊢
  all_goals first | (obtain ⟨_, _, _, rfl⟩ := h; rfl) | (subst h; rfl)

/-- One send records the hashes of its message as sent, and keeps the hashes received. -/
private theorem sendEth_step (fork : Fork) (session next : EthSession) (m : Message)
    (h : sendEth fork session m = some next) :
    next.sentTxs = session.sentTxs ++ (EthEvent.sent m).sentHashes fork ∧
      next.receivedTxs = session.receivedTxs := by
  cases m <;> cases hb : session.statusSent && session.remoteStatus.isSome <;>
    simp [sendEth, hb, EthEvent.sentHashes, Message.transactionHashes, Message.isRequest] at h ⊢
  all_goals first
    | (obtain ⟨_, rfl⟩ := h; simp)
    | (obtain ⟨_, ha, _, rfl⟩ := h; simp [ha])
    | (obtain ⟨_, ha, rfl⟩ := h; simp [ha])
    | (subst h; simp)

/-- One send of a Transactions message keeps its hashes fresh. -/
private theorem sendEth_transactions (fork : Fork) (session next : EthSession) (txs : List Encoded)
    (h : sendEth fork session (.transactions txs) = some next) :
    txs.map (wireHash fork) ≠ [] ∧ (txs.map (wireHash fork)).Nodup ∧
      ∀ x ∈ txs.map (wireHash fork), x ∉ session.sentTxs ∧ x ∉ session.receivedTxs := by
  cases hb : session.statusSent && session.remoteStatus.isSome <;>
    simp only [sendEth, hb] at h
  · cases h
  · -- The send goes through only when the hashes are fresh.
    split at h
    · rename_i fresh
      obtain ⟨hne, hscan, hall, -⟩ := fresh
      refine ⟨hne, ?_, fun x hx => ?_⟩
      · simpa [Message.transactionHashes] using hscan
      -- A hash outside the search tree is in neither list.
      · have hx' := List.all_eq_true.mp hall x hx
        simp only [Std.TreeSet.contains_ofList, Bool.not_eq_true', List.contains_eq_mem,
          decide_eq_false_iff_not, List.mem_append, not_or] at hx'
        exact hx'
    · cases h

/-- This node never sends a Transactions message that holds a transaction it may not send whole. -/
theorem sendEth_blob (fork : Fork) (session : EthSession) {txs : List Encoded} {tx : Encoded}
    (hmem : tx ∈ txs) (hblob : mayBroadcastWire fork tx = false) :
    sendEth fork session (.transactions txs) = none := by
  cases hb : session.statusSent && session.remoteStatus.isSome <;>
    simp only [sendEth, hb]
  -- The send needs every transaction to be one that may go whole, and `tx` is not.
  · split
    · rename_i fresh
      obtain ⟨-, -, -, hall⟩ := fresh
      simpa [hblob] using List.all_eq_true.mp hall tx hmem
    · rfl

/-- Before the peer's Status, this node may send nothing but Status. -/
theorem sendEth_beforeStatus (fork : Fork) (session : EthSession) (m : Message)
    (h : session.remoteStatus = none) (hm : ∀ st, m ≠ .status st) :
    sendEth fork session m = none := by
  cases m <;> simp_all [sendEth]

/-- Before this node sends its own Status, it may send nothing else. -/
theorem sendEth_beforeOwnStatus (fork : Fork) (session : EthSession) (m : Message)
    (h : session.statusSent = false) (hm : ∀ st, m ≠ .status st) :
    sendEth fork session m = none := by
  cases m <;> simp_all [sendEth]

/-- In an active session, NewBlockHashes and NewBlock are discarded and change nothing. -/
theorem receiveEth_discard (s : Schedule) (number timestamp : Nat) (fork : Fork)
    (session : EthSession)
    (st : Status) (m : Message) (h : session.remoteStatus = some st)
    (hm : (∃ blocks, m = .newBlockHashes blocks) ∨ ∃ block td, m = .newBlock block td) :
    receiveEth s number timestamp fork session m = .ok (session, .discard) := by
  rcases hm with ⟨b, rfl⟩ | ⟨b, td, rfl⟩ <;> simp [receiveEth, h] <;> rfl

/-- In an active session, a BlockRangeUpdate is rejected exactly when its range is out of order.

A range in order is accepted and changes nothing, however far it reaches. -/
theorem receiveEth_blockRangeUpdate (s : Schedule) (number timestamp : Nat) (fork : Fork)
    (session : EthSession)
    (st : Status) (r : BlockRange) (h : session.remoteStatus = some st) :
    receiveEth s number timestamp fork session (.blockRangeUpdate r) =
      if r.Valid then .ok (session, .accept) else .error (.badRange r.earliest r.latest) := by
  simp only [receiveEth, h]
  split <;> rfl

/-- In an active session, a second Status is rejected. -/
theorem receiveEth_secondStatus (s : Schedule) (number timestamp : Nat) (fork : Fork)
    (session : EthSession)
    (st st' : Status) (h : session.remoteStatus = some st) :
    receiveEth s number timestamp fork session (.status st') = .error .secondStatus := by
  simp [receiveEth, h]
  rfl

/-- One event moves a session to the next one, which a run chains. -/
private def EthSession.step (s : Schedule) (number timestamp : Nat) (fork : Fork)
    (session : EthSession)
    (event : EthEvent) : Option EthSession :=
  match event with
  | .sent m => sendEth fork session m
  | .received m => ((receiveEth s number timestamp fork session m).toOption).map (·.1)

/-- A run on an event followed by more events runs the rest from the session after the event. -/
private theorem run_cons (s : Schedule) (number timestamp : Nat) (fork : Fork)
    (session : EthSession)
    (e : EthEvent) (es : List EthEvent) :
    session.run s number timestamp fork (e :: es) =
      (EthSession.step s number timestamp fork session e).bind fun s' =>
        s'.run s number timestamp fork es := by
  simp only [EthSession.run, List.foldlM_cons]
  rfl

/-- A run on two lists of events runs the second from the session after the first. -/
private theorem run_append (s : Schedule) (number timestamp : Nat) (fork : Fork)
    (session : EthSession)
    (a b : List EthEvent) :
    session.run s number timestamp fork (a ++ b) =
      (session.run s number timestamp fork a).bind fun s1 => s1.run s number timestamp fork b := by
  simp only [EthSession.run, List.foldlM_append]
  rfl

/-- One event records the hashes it sends, and appends the hashes it receives. -/
private theorem step_tracks (s : Schedule) (number timestamp : Nat) (fork : Fork)
    (session next : EthSession)
    (event : EthEvent) (h : EthSession.step s number timestamp fork session event = some next) :
    next.sentTxs = session.sentTxs ++ event.sentHashes fork ∧
      next.receivedTxs = session.receivedTxs ++ event.receivedHashes fork := by
  cases event with
  | sent m =>
    obtain ⟨h1, h2⟩ := sendEth_step fork session next m h
    simp [EthEvent.receivedHashes, h1, h2]
  | received m =>
    simp only [EthSession.step] at h
    cases hr : receiveEth s number timestamp fork session m with
    | error e => simp [hr, Except.toOption] at h
    | ok r =>
      obtain ⟨next', v⟩ := r
      simp [hr, Except.toOption] at h
      subst h
      obtain ⟨hs, hr2⟩ := receiveEth_txs s number timestamp fork session next' v m hr
      simp [EthEvent.sentHashes, EthEvent.receivedHashes, hs, hr2]

/-- A run records the hashes of its events, in order. -/
private theorem run_tracks (s : Schedule) (number timestamp : Nat) (fork : Fork)
    (events : List EthEvent) :
    ∀ (session next : EthSession), session.run s number timestamp fork events = some next →
      next.sentTxs = session.sentTxs ++ events.flatMap (EthEvent.sentHashes fork) ∧
        next.receivedTxs =
          session.receivedTxs ++ events.flatMap (EthEvent.receivedHashes fork) := by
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
    obtain ⟨a1, a2⟩ := step_tracks s number timestamp fork session s1 e h1
    obtain ⟨b1, b2⟩ := ih s1 next h2
    simp [b1, b2, a1, a2]

/-- A run appends to the hashes sent those of each Transactions and PooledTransactions it sends.
-/
theorem run_sentTxs (s : Schedule) (number timestamp : Nat) (fork : Fork)
    (session next : EthSession)
    (events : List EthEvent) (h : session.run s number timestamp fork events = some next) :
    next.sentTxs = session.sentTxs ++ events.flatMap (EthEvent.sentHashes fork) :=
  (run_tracks s number timestamp fork events session next h).1

/-- Each Transactions message of a run holds at least one transaction, and none twice.

None of its transactions went to the peer before, in the run or before the run.

None came from the peer before, in the run or before the run. -/
theorem run_no_resend (s : Schedule) (number timestamp : Nat) (fork : Fork)
    (session next : EthSession)
    (events before after : List EthEvent) (txs : List Encoded)
    (h : session.run s number timestamp fork events = some next)
    (hev : events = before ++ .sent (.transactions txs) :: after) :
    (txs.map (wireHash fork)) ≠ [] ∧ (txs.map (wireHash fork)).Nodup ∧
      ∀ x ∈ txs.map (wireHash fork), x ∉ session.sentTxs ∧
        x ∉ before.flatMap (EthEvent.sentHashes fork) ∧ x ∉ session.receivedTxs ∧
        x ∉ before.flatMap (EthEvent.receivedHashes fork) := by
  subst hev
  rw [run_append] at h
  obtain ⟨s1, hr, h2⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨t1, t2⟩ := run_tracks s number timestamp fork before session s1 hr
  rw [run_cons] at h2
  obtain ⟨s2, h3, -⟩ := Option.bind_eq_some_iff.mp h2
  have h3 : sendEth fork s1 (.transactions txs) = some s2 := h3
  obtain ⟨hne, hnd, hf⟩ := sendEth_transactions fork s1 s2 txs h3
  refine ⟨hne, hnd, fun x hx => ?_⟩
  obtain ⟨c1, c2⟩ := hf x hx
  rw [t1] at c1
  rw [t2] at c2
  simp only [List.mem_append, not_or] at c1 c2
  exact ⟨c1.1, c1.2, c2.1, c2.2⟩

/-- Each transaction of each Transactions message of a run is one that may go whole. -/
theorem run_no_blob (s : Schedule) (number timestamp : Nat) (fork : Fork)
    (session next : EthSession)
    (events before after : List EthEvent) (txs : List Encoded)
    (h : session.run s number timestamp fork events = some next)
    (hev : events = before ++ .sent (.transactions txs) :: after) :
    ∀ tx ∈ txs, mayBroadcastWire fork tx = true := by
  subst hev
  rw [run_append] at h
  obtain ⟨s1, -, h2⟩ := Option.bind_eq_some_iff.mp h
  rw [run_cons] at h2
  obtain ⟨s2, h3, -⟩ := Option.bind_eq_some_iff.mp h2
  have h3 : sendEth fork s1 (.transactions txs) = some s2 := h3
  intro tx hmem
  -- A transaction that may not go whole would make the send fail.
  cases hw : mayBroadcastWire fork tx
  · rw [sendEth_blob fork s1 hmem hw] at h3
    cases h3
  · rfl

/-- The eth requirement of snap holds exactly when some shared capability is named eth. -/
theorem snapAllowed_iff (offsets : List (Capability × Nat)) :
    snapAllowed offsets = true ↔ ∃ c n, (c, n) ∈ offsets ∧ c.name = ETH_NAME := by
  simp only [snapAllowed, List.any_eq_true, byteArray_beq_iff]
  constructor
  · rintro ⟨⟨c, n⟩, hm, hc⟩
    exact ⟨c, n, hm, hc⟩
  · rintro ⟨c, n, hm, hc⟩
    exact ⟨(c, n), hm, hc⟩

end EthLib.Execution.Network
