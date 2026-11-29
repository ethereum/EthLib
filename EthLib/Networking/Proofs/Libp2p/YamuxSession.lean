module

public import EthLib.Base.Proofs.List
public import EthLib.Networking.Libp2p.YamuxSession
import EthLib.Base.Proofs.CodeInjective

/-!
# Proofs: the streams of a yamux session

- A Ping with SYN gets exactly one reply, a Ping with ACK and the same value.
- Along accepted frames from an empty session, every stream has a nonzero ID of its opener's parity.
- The data that a side sends on a stream stays within the first window and the deltas it received.
- A stream is closed iff each side sent FIN, and no frame among the events carried RST.
- The streams that the peer opened and that wait for an answer stay within the ACK backlog.
-/

@[expose] public section

namespace EthLib.Networking.Proofs.Libp2p.YamuxSession

open EthLib.Networking.Libp2p.Yamux

/-- Setting a stream makes the table report that stream for its ID. -/
theorem find?_set_self (session : Session) (id : UInt32) (s : Stream) :
    (session.set id s).find? id = some s :=
  Base.lookup_replaceKey_self session.streams id s

/-- Setting a stream leaves the table as it was for every other ID. -/
theorem find?_set_of_ne (session : Session) {id id' : UInt32} (s : Stream)
    (h : id' ≠ id) : (session.set id s).find? id' = session.find? id' :=
  Base.lookup_replaceKey_of_ne session.streams s h

/-- Setting a stream keeps the side of the session. -/
theorem isClient_set (session : Session) (id : UInt32) (s : Stream) :
    (session.set id s).isClient = session.isClient := rfl

/-- One Data or Window Update frame changes the flags of a stream only as its own flags say.

The flags only turn on, and each turns on only for its own side and frame flag. -/
private theorem apply_spec {remote : Bool} {id : UInt32} {s s' : Stream} {frame : Frame}
    (hkind : frame.kind = .data ∨ frame.kind = .windowUpdate)
    (h : s.apply remote id frame = .ok s') :
    s'.localOpened = s.localOpened ∧
    (s.localClosed = true → s'.localClosed = true) ∧
    (s.remoteClosed = true → s'.remoteClosed = true) ∧
    (s.localReset = true → s'.localReset = true) ∧
    (s.remoteReset = true → s'.remoteReset = true) ∧
    (s'.localClosed = true → s.localClosed = true ∨ (remote = false ∧ frame.hasFlag fin = true)) ∧
    (s'.remoteClosed = true → s.remoteClosed = true ∨ (remote = true ∧ frame.hasFlag fin = true)) ∧
    (s'.localReset = true → s.localReset = true ∨ (remote = false ∧ frame.hasFlag rst = true)) ∧
    (s'.remoteReset = true → s.remoteReset = true ∨ (remote = true ∧ frame.hasFlag rst = true)) ∧
    (remote = false → frame.hasFlag fin = true → s'.localClosed = true) ∧
    (remote = true → frame.hasFlag fin = true → s'.remoteClosed = true) ∧
    (remote = false → frame.hasFlag rst = true → s'.localReset = true) ∧
    (remote = true → frame.hasFlag rst = true → s'.remoteReset = true) ∧
    s'.sendWindow + (if remote = false ∧ frame.kind = .data then frame.length.toNat else 0) ≤
      s.sendWindow + (if remote = true ∧ frame.kind = .windowUpdate then frame.length.toNat
        else 0) := by
  unfold Stream.apply at h
  cases remote <;> by_cases hk : frame.kind = .data <;> by_cases ha : frame.hasFlag ack = true <;>
    by_cases hf : frame.hasFlag fin = true <;> by_cases hr : frame.hasFlag rst = true <;>
    simp [ha, hf, hr, hk, bind, Except.bind, pure, Except.pure, throw, throwThe,
      MonadExceptOf.throw] at h ⊢ <;>
    (repeat' split at h) <;>
    first
    | (cases h; done)
    | (cases h; simp_all; try omega)

/-- One Data or Window Update frame keeps the refusal of a stream, and an ACK seen stays seen. -/
private theorem apply_keep {remote : Bool} {id : UInt32} {s s' : Stream} {frame : Frame}
    (h : s.apply remote id frame = .ok s') :
    s'.refused = s.refused ∧ (s.acked = true → s'.acked = true) := by
  unfold Stream.apply at h
  cases remote <;> by_cases hk : frame.kind = .data <;> by_cases ha : frame.hasFlag ack = true <;>
    by_cases hf : frame.hasFlag fin = true <;> by_cases hr : frame.hasFlag rst = true <;>
    simp [ha, hf, hr, hk, bind, Except.bind, pure, Except.pure, throw, throwThe,
      MonadExceptOf.throw] at h ⊢ <;>
    (repeat' split at h) <;>
    first
    | (cases h; done)
    | (cases h; simp_all)

/-- An accepted frame leaves the side alone.

It either leaves the streams as they were, or sets one stream that the frame names.

That stream is an existing one, named without SYN.

Or it is a new one that a SYN opens with the parity of its writer.

A new stream that the peer opens past the backlog is set refused. -/
private theorem step_spec {remote : Bool} {session after : Session} {frame : Frame}
    (h : step remote session frame = .ok after) :
    after.isClient = session.isClient ∧
    (((frame.kind = .ping ∨ frame.kind = .goAway) ∧ after.streams = session.streams) ∨
    (∃ s, session.find? frame.streamId = some s ∧ (s.localReset = true ∨ s.refused = true) ∧
      remote = true ∧ (frame.kind = .data ∨ frame.kind = .windowUpdate) ∧ after = session) ∨
    (∃ s0 s', frame.streamId ≠ 0 ∧ (frame.kind = .data ∨ frame.kind = .windowUpdate) ∧
      ((session.find? frame.streamId = some s0 ∧ frame.hasFlag syn = false) ∨
        (session.find? frame.streamId = none ∧ frame.hasFlag syn = true ∧
          session.ownsId frame.streamId ≠ remote ∧ s0 = { localOpened := !remote })) ∧
      s0.remoteReset = false ∧ (remote = false → s0.localReset = false) ∧ s0.refused = false ∧
      s0.apply remote frame.streamId frame = .ok s' ∧
      ((after = session.set frame.streamId s' ∧ (remote = true → session.refuses frame = false)) ∨
        (remote = true ∧ session.refuses frame = true ∧
          after = session.set frame.streamId { s' with refused := true })))) := by
  unfold step at h
  by_cases hd : frame.kind = .data ∨ frame.kind = .windowUpdate
  · have hm : (frame.kind = .data ∨ frame.kind = .windowUpdate) := hd
    rcases hd with hk | hk <;> simp only [hk] at h <;>
    simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h <;>
    repeat' split at h
    all_goals first | (cases h; done) | (cases h; simp_all; done) | skip
    all_goals
      first
      | (rename_i hid hsyn hnf hpar _ _ _ v hap hr
         cases h
         have hr' : remote = true ∧ session.refuses frame = true := by simpa using hr
         exact ⟨rfl, Or.inr (Or.inr ⟨{ localOpened := !remote }, v, hid, hm,
           Or.inr ⟨by simpa using hnf, hsyn, by simpa using hpar, rfl⟩, rfl,
           fun _ => rfl, rfl, hap, Or.inr ⟨hr'.1, hr'.2, rfl⟩⟩)⟩)
      | (rename_i hid hsyn hnf hpar _ _ _ v hap hr
         cases h
         exact ⟨rfl, Or.inr (Or.inr ⟨{ localOpened := !remote }, v, hid, hm,
           Or.inr ⟨by simpa using hnf, hsyn, by simpa using hpar, rfl⟩, rfl,
           fun _ => rfl, rfl, hap, Or.inl ⟨rfl, by simpa using hr⟩⟩)⟩)
      | (rename_i hid hsyn _ s hfind h1 h2 _ v hap hr
         cases h
         have hr' : remote = true ∧ session.refuses frame = true := by simpa using hr
         refine ⟨rfl, Or.inr (Or.inr ⟨s, v, hid, hm, Or.inl ⟨hfind, by simpa using hsyn⟩,
           ?_, ?_, ?_, hap, Or.inr ⟨hr'.1, hr'.2, rfl⟩⟩)⟩ <;>
         cases remote <;> simp_all)
      | (rename_i hid hsyn _ s hfind h1 h2 _ v hap hr
         cases h
         refine ⟨rfl, Or.inr (Or.inr ⟨s, v, hid, hm, Or.inl ⟨hfind, by simpa using hsyn⟩,
           ?_, ?_, ?_, hap, Or.inl ⟨rfl, by simpa using hr⟩⟩)⟩ <;>
         cases remote <;> simp_all)
  · have hk : frame.kind = .ping ∨ frame.kind = .goAway := by
      cases hk : frame.kind <;> simp_all
    rcases hk with hk | hk
    · simp only [hk] at h
      simp only [pure, Except.pure] at h
      cases h
      exact ⟨rfl, Or.inl ⟨Or.inl hk, rfl⟩⟩
    · simp only [hk] at h
      simp only [pure, Except.pure] at h
      split at h <;> (cases h; exact ⟨rfl, Or.inl ⟨Or.inr hk, rfl⟩⟩)

/-- An accepted frame leaves the send window of a stream at most its old value plus a delta.

The delta is that of a Window Update that this side receives on the stream.

The bytes of a Data frame that this side sends on the stream count against the window.

A stream that the table lacks counts as one with the first window. -/
theorem step_window {remote : Bool} {session after : Session} {frame : Frame}
    (h : step remote session frame = .ok after) (id : UInt32) :
    ((after.find? id).map Stream.sendWindow).getD initialWindow +
        (if remote = false ∧ frame.kind = .data ∧ frame.streamId = id then frame.length.toNat
          else 0) ≤
      ((session.find? id).map Stream.sendWindow).getD initialWindow +
        (if remote = true ∧ frame.kind = .windowUpdate ∧ frame.streamId = id then
          frame.length.toNat else 0) := by
  obtain ⟨_, hcase⟩ := step_spec h
  rcases hcase with ⟨hk, hstr⟩ | ⟨s, _, _, rfl, _, rfl⟩ |
      ⟨s0, s', _, hkind, hs0, _, _, _, hap, hset⟩
  · have hsame : after.find? id = session.find? id := by simp [Session.find?, hstr]
    rw [hsame]
    rcases hk with hk | hk <;> simp [hk]
  · simp
  · have hw := (apply_spec hkind hap).2.2.2.2.2.2.2.2.2.2.2.2.2
    rcases hset with ⟨rfl, _⟩ | ⟨_, _, rfl⟩ <;>
    · by_cases hid : id = frame.streamId
      · subst hid
        rw [find?_set_self]
        rcases hs0 with ⟨hf, _⟩ | ⟨hn, _, _, rfl⟩
        · simpa [hf] using hw
        · simpa [hn, initialWindow] using hw
      · rw [find?_set_of_ne _ _ hid]
        have : frame.streamId ≠ id := fun h => hid h.symm
        simp [this]

/-- A run of no frames returns the session. -/
theorem run_nil (session : Session) : run session [] = .ok session := rfl

/-- A run that accepts a first frame goes through the session after that frame. -/
theorem run_cons {session after : Session} {e : Bool × Frame} {t : List (Bool × Frame)}
    (h : run session (e :: t) = .ok after) :
    ∃ s1, step e.1 session e.2 = .ok s1 ∧ run s1 t = .ok after := by
  obtain ⟨remote, frame⟩ := e
  simp only [run, List.foldlM] at h
  cases hs : step remote session frame with
  | error err =>
    rw [hs] at h
    exact absurd h (by simp [bind, Except.bind])
  | ok s1 =>
    rw [hs] at h
    exact ⟨s1, rfl, h⟩

/-- An accepted frame keeps the nonzero IDs and the opener of every stream. -/
theorem step_parity {remote : Bool} {session after : Session} {frame : Frame}
    (h : step remote session frame = .ok after)
    (hinv : ∀ id s, session.find? id = some s → id ≠ 0 ∧ s.localOpened = session.ownsId id) :
    ∀ id s, after.find? id = some s → id ≠ 0 ∧ s.localOpened = after.ownsId id := by
  obtain ⟨hc, hcase⟩ := step_spec h
  have hown : ∀ id, after.ownsId id = session.ownsId id := by
    intro id; simp [Session.ownsId, hc]
  intro id s hs
  rw [hown]
  rcases hcase with ⟨_, hstr⟩ | ⟨_, _, _, _, _, rfl⟩ |
      ⟨s0, s', hz, hkind, hs0, _, _, _, hap, hset⟩
  · have hsame : after.find? id = session.find? id := by simp [Session.find?, hstr]
    rw [hsame] at hs; exact hinv id s hs
  · exact hinv id s hs
  · have hlo := (apply_spec hkind hap).1
    rcases hset with ⟨rfl, _⟩ | ⟨_, _, rfl⟩ <;>
    · by_cases hid : id = frame.streamId
      · subst hid
        rw [find?_set_self] at hs
        cases hs
        refine ⟨hz, ?_⟩
        simp only [hlo]
        rcases hs0 with ⟨hf, _⟩ | ⟨_, _, hp, rfl⟩
        · exact (hinv _ _ hf).2
        · cases hh : session.ownsId frame.streamId <;> cases remote <;> simp_all
      · rw [find?_set_of_ne _ _ hid] at hs
        exact hinv id s hs

/-- A run of accepted frames keeps the side of the session. -/
theorem run_isClient (events : List (Bool × Frame)) :
    ∀ {session after : Session}, run session events = .ok after →
    after.isClient = session.isClient := by
  induction events with
  | nil =>
    intro session after h
    rw [run_nil] at h
    cases h
    rfl
  | cons e t ih =>
    intro session after h
    obtain ⟨s1, hs1, ht⟩ := run_cons h
    rw [ih ht]
    exact (step_spec hs1).1

/-- A run of accepted frames keeps the nonzero IDs and the opener of every stream. -/
theorem run_parity_aux (events : List (Bool × Frame)) :
    ∀ {session after : Session}, run session events = .ok after →
    (∀ id s, session.find? id = some s → id ≠ 0 ∧ s.localOpened = session.ownsId id) →
    ∀ id s, after.find? id = some s → id ≠ 0 ∧ s.localOpened = after.ownsId id := by
  induction events with
  | nil =>
    intro session after h hinv
    rw [run_nil] at h
    cases h
    exact hinv
  | cons e t ih =>
    intro session after h hinv
    obtain ⟨s1, hs1, ht⟩ := run_cons h
    exact ih ht (step_parity hs1 hinv)

/-- A Ping with SYN changes nothing, and gets a Ping with ACK, stream 0 and the same value. -/
theorem receive_ping (session : Session) (frame : Frame) (hkind : frame.kind = .ping)
    (hsyn : frame.hasFlag syn = true) :
    receive session frame = .ok (session,
      [{ kind := .ping, flags := ack, streamId := 0, length := frame.length,
         data := .empty }]) := by
  simp [receive, step, reply, hkind, hsyn]
  rfl

/-- After accepted frames from an empty session, every stream has a nonzero ID.

Its ID has the parity of this side iff this side opened it. -/
theorem run_parity {isClient : Bool} {events : List (Bool × Frame)} {after : Session}
    (h : run { isClient } events = .ok after) {id : UInt32} {s : Stream}
    (hs : after.find? id = some s) :
    id ≠ 0 ∧ s.localOpened = ({ isClient } : Session).ownsId id := by
  have hr := run_parity_aux events h (session := { isClient }) (by
    intro id s hs
    simp [Session.find?] at hs) id s hs
  have hc : after.isClient = isClient := run_isClient events h
  simpa [Session.ownsId, hc] using hr

/-- A Data or Window Update frame on a stream. -/
def OnStream (id : UInt32) (frame : Frame) : Prop :=
  (frame.kind = .data ∨ frame.kind = .windowUpdate) ∧ frame.streamId = id

instance (id : UInt32) (frame : Frame) : Decidable (OnStream id frame) := by
  unfold OnStream; infer_instance

/-- The lengths of the Data frames that this side sends on a stream. -/
def sentData (id : UInt32) (events : List (Bool × Frame)) : Nat :=
  ((events.filter fun e => !e.1 && e.2.kind = .data && e.2.streamId = id).map
    (·.2.length.toNat)).sum

/-- The deltas of the Window Update frames that this side receives on a stream. -/
def receivedDeltas (id : UInt32) (events : List (Bool × Frame)) : Nat :=
  ((events.filter fun e => e.1 && e.2.kind = .windowUpdate && e.2.streamId = id).map
    (·.2.length.toNat)).sum

/-- The data sent by a list of events is that of the first event plus that of the rest. -/
theorem sentData_cons (id : UInt32) (e : Bool × Frame) (t : List (Bool × Frame)) :
    sentData id (e :: t) =
      (if e.1 = false ∧ e.2.kind = .data ∧ e.2.streamId = id then e.2.length.toNat else 0) +
        sentData id t := by
  obtain ⟨r, f⟩ := e
  unfold sentData
  cases r <;> by_cases hk : f.kind = .data <;> by_cases hi : f.streamId = id <;>
    simp [hk, hi]

/-- The deltas received by a list of events.

They are those of the first event plus those of the rest. -/
theorem receivedDeltas_cons (id : UInt32) (e : Bool × Frame) (t : List (Bool × Frame)) :
    receivedDeltas id (e :: t) =
      (if e.1 = true ∧ e.2.kind = .windowUpdate ∧ e.2.streamId = id then e.2.length.toNat
        else 0) + receivedDeltas id t := by
  obtain ⟨r, f⟩ := e
  unfold receivedDeltas
  cases r <;> by_cases hk : f.kind = .windowUpdate <;> by_cases hi : f.streamId = id <;>
    simp [hk, hi]

/-- Along accepted frames, the data sent plus the window left is bounded.

The bound is the window at the start plus the deltas received. -/
theorem run_window (events : List (Bool × Frame)) (id : UInt32) :
    ∀ {session after : Session}, run session events = .ok after →
    ((after.find? id).map Stream.sendWindow).getD initialWindow + sentData id events ≤
      ((session.find? id).map Stream.sendWindow).getD initialWindow +
        receivedDeltas id events := by
  induction events with
  | nil =>
    intro session after h
    rw [run_nil] at h
    cases h
    simp [sentData, receivedDeltas]
  | cons e t ih =>
    intro session after h
    obtain ⟨s1, hs1, ht⟩ := run_cons h
    have h1 := step_window hs1 id
    have h2 := ih ht
    rw [sentData_cons, receivedDeltas_cons]
    omega

/-- After accepted frames from an empty session, the data sent on a stream is within its windows.

It is at most the first window plus the deltas of the Window Updates received on the stream. -/
theorem send_window {isClient : Bool} {events : List (Bool × Frame)} {after : Session}
    (h : run { isClient } events = .ok after) (id : UInt32) :
    sentData id events ≤ initialWindow + receivedDeltas id events := by
  have h1 := run_window events id h
  simp only [Session.find?, List.lookup, Option.map_none, Option.getD_none] at h1
  omega

/-- How the flags of one stream change along one accepted frame. -/
def FlagStep (remote : Bool) (session after : Session) (frame : Frame) (id : UInt32) : Prop :=
  -- The flags that are on stay on.
  (∀ s, session.find? id = some s → ∃ s', after.find? id = some s' ∧
    (s.localClosed = true → s'.localClosed = true) ∧
    (s.remoteClosed = true → s'.remoteClosed = true) ∧
    (s.localReset = true → s'.localReset = true) ∧
    (s.remoteReset = true → s'.remoteReset = true) ∧
    (s.refused = true → s'.refused = true)) ∧
  -- Each flag turns on only by its own frame flag from its own side.
  (∀ s', after.find? id = some s' →
    (s'.localClosed = true → (∃ s, session.find? id = some s ∧ s.localClosed = true) ∨
      (remote = false ∧ OnStream id frame ∧ frame.hasFlag fin = true)) ∧
    (s'.remoteClosed = true → (∃ s, session.find? id = some s ∧ s.remoteClosed = true) ∨
      (remote = true ∧ OnStream id frame ∧ frame.hasFlag fin = true)) ∧
    ((s'.localReset = true ∨ s'.remoteReset = true) →
      (∃ s, session.find? id = some s ∧ (s.localReset = true ∨ s.remoteReset = true)) ∨
        (OnStream id frame ∧ frame.hasFlag rst = true))) ∧
  -- FIN from this side turns on its closed flag.
  (remote = false → OnStream id frame → frame.hasFlag fin = true →
    ∃ s', after.find? id = some s' ∧ s'.localClosed = true) ∧
  -- FIN from the peer turns on its closed flag.
  --
  -- The exception is a frame from the peer that this side drops after its own reset or refusal.
  (remote = true → OnStream id frame → frame.hasFlag fin = true →
    (∃ s', after.find? id = some s' ∧ s'.remoteClosed = true) ∨
      ∃ s, session.find? id = some s ∧ (s.localReset = true ∨ s.refused = true)) ∧
  -- RST turns on a reset flag, unless this side dropped it on a stream that it refused.
  (OnStream id frame → frame.hasFlag rst = true →
    ∃ s', after.find? id = some s' ∧
      (s'.localReset = true ∨ s'.remoteReset = true ∨ s'.refused = true))

/-- A frame that does not touch a stream leaves its flags as they were. -/
theorem flagStep_of_same {remote : Bool} {session after : Session} {frame : Frame} {id : UInt32}
    (hs : after.find? id = session.find? id) (hno : ¬ OnStream id frame) :
    FlagStep remote session after frame id := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro s h
    exact ⟨s, hs.trans h, fun x => x, fun x => x, fun x => x, fun x => x, fun x => x⟩
  · intro s' h
    rw [hs] at h
    exact ⟨fun hl => Or.inl ⟨s', h, hl⟩, fun hl => Or.inl ⟨s', h, hl⟩,
      fun hl => Or.inl ⟨s', h, hl⟩⟩
  · intro _ hon; exact absurd hon hno
  · intro _ hon; exact absurd hon hno
  · intro hon; exact absurd hon hno

/-- An accepted frame changes the flags of each stream as the frame step says. -/
theorem step_flags {remote : Bool} {session after : Session} {frame : Frame}
    (h : step remote session frame = .ok after) (id : UInt32) :
    FlagStep remote session after frame id := by
  obtain ⟨_, hcase⟩ := step_spec h
  rcases hcase with ⟨hk, hstr⟩ | ⟨s, hs, hl, hr, hkind, rfl⟩ |
      ⟨s0, s', hz, hkind, hs0, _, _, hrf, hap, hset⟩
  · have hsame : after.find? id = session.find? id := by simp [Session.find?, hstr]
    refine flagStep_of_same hsame ?_
    rintro ⟨hon, _⟩
    rcases hk with hk | hk <;> rcases hon with hon | hon <;> simp_all
  · by_cases hid : id = frame.streamId
    · subst hid
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro s2 h2
        exact ⟨s2, h2, fun x => x, fun x => x, fun x => x, fun x => x, fun x => x⟩
      · intro s' h2
        exact ⟨fun hl => Or.inl ⟨s', h2, hl⟩, fun hl => Or.inl ⟨s', h2, hl⟩,
          fun hl => Or.inl ⟨s', h2, hl⟩⟩
      · intro hr' _; simp_all
      · intro _ _ _; exact Or.inr ⟨s, hs, hl⟩
      · intro _ _
        refine ⟨s, hs, ?_⟩
        rcases hl with hl | hl
        · exact Or.inl hl
        · exact Or.inr (Or.inr hl)
    · exact flagStep_of_same rfl (fun hon => hid hon.2.symm)
  · obtain ⟨_, m1, m2, m3, m4, p1, p2, p3, p4, f1, f2, r1, r2, _⟩ := apply_spec hkind hap
    rcases hset with ⟨rfl, _⟩ | ⟨_, _, rfl⟩ <;>
    · by_cases hid : id = frame.streamId
      · subst hid
        have hold : ∀ s, session.find? frame.streamId = some s → s = s0 := by
          intro s hs
          rcases hs0 with ⟨hf, _⟩ | ⟨hn, _⟩
          · rw [hf] at hs; exact (Option.some.inj hs).symm
          · rw [hn] at hs; cases hs
        have hfound : ∀ f : Stream → Bool, f ({ localOpened := !remote } : Stream) = false →
            f s0 = true → ∃ s, session.find? frame.streamId = some s ∧ f s = true := by
          intro f hf0 hf
          rcases hs0 with ⟨hf', _⟩ | ⟨_, _, _, rfl⟩
          · exact ⟨s0, hf', hf⟩
          · rw [hf0] at hf; cases hf
        have hon : OnStream frame.streamId frame := ⟨hkind, rfl⟩
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · intro s hs
          obtain rfl := hold s hs
          exact ⟨_, find?_set_self _ _ _, m1, m2, m3, m4, fun h => by simp [hrf] at h⟩
        · intro s'' h2
          rw [find?_set_self] at h2
          obtain rfl := Option.some.inj h2
          refine ⟨fun hl => ?_, fun hl => ?_, fun hl => ?_⟩
          · rcases p1 hl with h3 | h3
            · exact Or.inl (hfound (·.localClosed) rfl h3)
            · exact Or.inr ⟨h3.1, hon, h3.2⟩
          · rcases p2 hl with h3 | h3
            · exact Or.inl (hfound (·.remoteClosed) rfl h3)
            · exact Or.inr ⟨h3.1, hon, h3.2⟩
          · rcases hl with hl | hl
            · rcases p3 hl with h3 | h3
              · obtain ⟨s2, hs2, h4⟩ := hfound (·.localReset) rfl h3
                exact Or.inl ⟨s2, hs2, Or.inl h4⟩
              · exact Or.inr ⟨hon, h3.2⟩
            · rcases p4 hl with h3 | h3
              · obtain ⟨s2, hs2, h4⟩ := hfound (·.remoteReset) rfl h3
                exact Or.inl ⟨s2, hs2, Or.inr h4⟩
              · exact Or.inr ⟨hon, h3.2⟩
        · intro hr _ hf
          exact ⟨_, find?_set_self _ _ _, f1 hr hf⟩
        · intro hr _ hf
          exact Or.inl ⟨_, find?_set_self _ _ _, f2 hr hf⟩
        · intro _ hr
          refine ⟨_, find?_set_self _ _ _, ?_⟩
          cases remote
          · exact Or.inl (r1 rfl hr)
          · exact Or.inr (Or.inl (r2 rfl hr))
      · exact flagStep_of_same (find?_set_of_ne _ _ hid) (fun hon => hid hon.2.symm)

/-- Along accepted frames, the flags that a stream has on stay on. -/
theorem run_mono (events : List (Bool × Frame)) (id : UInt32) :
    ∀ {session after : Session}, run session events = .ok after →
    ∀ s, session.find? id = some s → ∃ s', after.find? id = some s' ∧
      (s.localClosed = true → s'.localClosed = true) ∧
      (s.remoteClosed = true → s'.remoteClosed = true) ∧
      (s.localReset = true → s'.localReset = true) ∧
      (s.remoteReset = true → s'.remoteReset = true) ∧
      (s.refused = true → s'.refused = true) := by
  induction events with
  | nil =>
    intro session after h s hs
    rw [run_nil] at h
    cases h
    exact ⟨s, hs, fun x => x, fun x => x, fun x => x, fun x => x, fun x => x⟩
  | cons e t ih =>
    intro session after h s hs
    obtain ⟨s1, hs1, ht⟩ := run_cons h
    obtain ⟨s2, h2, a1, a2, a3, a4, a5⟩ := (step_flags hs1 id).1 s hs
    obtain ⟨s3, h3, b1, b2, b3, b4, b5⟩ := ih ht s2 h2
    exact ⟨s3, h3, fun x => b1 (a1 x), fun x => b2 (a2 x), fun x => b3 (a3 x),
      fun x => b4 (a4 x), fun x => b5 (a5 x)⟩

/-- Along accepted frames, a flag of a stream is on only for a reason.

Either it was on at the start.

Or a frame with the matching flag, from the matching side, named the stream. -/
theorem run_prov (events : List (Bool × Frame)) (id : UInt32) :
    ∀ {session after : Session}, run session events = .ok after →
    ∀ s', after.find? id = some s' →
      (s'.localClosed = true → (∃ s, session.find? id = some s ∧ s.localClosed = true) ∨
        ∃ f, (false, f) ∈ events ∧ OnStream id f ∧ f.hasFlag fin = true) ∧
      (s'.remoteClosed = true → (∃ s, session.find? id = some s ∧ s.remoteClosed = true) ∨
        ∃ f, (true, f) ∈ events ∧ OnStream id f ∧ f.hasFlag fin = true) ∧
      ((s'.localReset = true ∨ s'.remoteReset = true) →
        (∃ s, session.find? id = some s ∧ (s.localReset = true ∨ s.remoteReset = true)) ∨
          ∃ e ∈ events, OnStream id e.2 ∧ e.2.hasFlag rst = true) := by
  induction events with
  | nil =>
    intro session after h s' hs'
    rw [run_nil] at h
    cases h
    exact ⟨fun hl => Or.inl ⟨s', hs', hl⟩, fun hl => Or.inl ⟨s', hs', hl⟩,
      fun hl => Or.inl ⟨s', hs', hl⟩⟩
  | cons e t ih =>
    intro session after h s' hs'
    obtain ⟨r, f⟩ := e
    obtain ⟨s1, hs1, ht⟩ := run_cons h
    obtain ⟨c1, c2, c3⟩ := ih ht s' hs'
    refine ⟨fun hl => ?_, fun hl => ?_, fun hl => ?_⟩
    · rcases c1 hl with ⟨s2, h2, h3⟩ | ⟨f', hm, hon, hf⟩
      · rcases ((step_flags hs1 id).2.1 s2 h2).1 h3 with h4 | ⟨h4, hon, hf⟩
        · exact Or.inl h4
        · refine Or.inr ⟨f, ?_, hon, hf⟩
          simp_all
      · exact Or.inr ⟨f', List.mem_cons_of_mem _ hm, hon, hf⟩
    · rcases c2 hl with ⟨s2, h2, h3⟩ | ⟨f', hm, hon, hf⟩
      · rcases ((step_flags hs1 id).2.1 s2 h2).2.1 h3 with h4 | ⟨h4, hon, hf⟩
        · exact Or.inl h4
        · refine Or.inr ⟨f, ?_, hon, hf⟩
          simp_all
      · exact Or.inr ⟨f', List.mem_cons_of_mem _ hm, hon, hf⟩
    · rcases c3 hl with ⟨s2, h2, h3⟩ | ⟨e', hm, hon, hf⟩
      · rcases ((step_flags hs1 id).2.1 s2 h2).2.2 h3 with h4 | ⟨hon, hf⟩
        · exact Or.inl h4
        · exact Or.inr ⟨(r, f), List.mem_cons_self .., hon, hf⟩
      · exact Or.inr ⟨e', List.mem_cons_of_mem _ hm, hon, hf⟩

/-- A frame with RST on a stream, once accepted, leaves the stream reset or refused. -/
theorem run_rst (events : List (Bool × Frame)) (id : UInt32) :
    ∀ {session after : Session}, run session events = .ok after →
    (∃ e ∈ events, OnStream id e.2 ∧ e.2.hasFlag rst = true) →
    ∃ s', after.find? id = some s' ∧
      (s'.localReset = true ∨ s'.remoteReset = true ∨ s'.refused = true) := by
  induction events with
  | nil => intro session after h hex; simp at hex
  | cons e t ih =>
    intro session after h hex
    obtain ⟨r, f⟩ := e
    obtain ⟨s1, hs1, ht⟩ := run_cons h
    by_cases hf : OnStream id f ∧ f.hasFlag rst = true
    · obtain ⟨s2, h2, h3⟩ := (step_flags hs1 id).2.2.2.2 hf.1 hf.2
      obtain ⟨s3, h3', b1, b2, b3, b4, b5⟩ := run_mono t id ht s2 h2
      rcases h3 with h3 | h3 | h3
      · exact ⟨s3, h3', Or.inl (b3 h3)⟩
      · exact ⟨s3, h3', Or.inr (Or.inl (b4 h3))⟩
      · exact ⟨s3, h3', Or.inr (Or.inr (b5 h3))⟩
    · refine ih ht ?_
      obtain ⟨e', hm, hon, hr⟩ := hex
      rcases List.mem_cons.1 hm with rfl | hm
      · exact absurd ⟨hon, hr⟩ hf
      · exact ⟨e', hm, hon, hr⟩

/-- A frame with FIN that this side sends on a stream, once accepted, leaves it closed.

It is closed on this side. -/
theorem run_fin_sent (events : List (Bool × Frame)) (id : UInt32) :
    ∀ {session after : Session}, run session events = .ok after →
    (∃ f, (false, f) ∈ events ∧ OnStream id f ∧ f.hasFlag fin = true) →
    ∃ s', after.find? id = some s' ∧ s'.localClosed = true := by
  induction events with
  | nil => intro session after h hex; simp at hex
  | cons e t ih =>
    intro session after h hex
    obtain ⟨r, f⟩ := e
    obtain ⟨s1, hs1, ht⟩ := run_cons h
    obtain ⟨f', hm, hon, hf⟩ := hex
    by_cases hh : r = false ∧ f' = f
    · obtain ⟨rfl, rfl⟩ := hh
      obtain ⟨s2, h2, h3⟩ := (step_flags hs1 id).2.2.1 rfl hon hf
      obtain ⟨s3, h3', b1, _⟩ := run_mono t id ht s2 h2
      exact ⟨s3, h3', b1 h3⟩
    · refine ih ht ⟨f', ?_, hon, hf⟩
      rcases List.mem_cons.1 hm with h' | h'
      · simp only [Prod.mk.injEq] at h'
        exact absurd ⟨h'.1.symm, h'.2⟩ hh
      · exact h'

/-- A frame with FIN that the peer sends on a stream, once accepted, leaves it closed.

It is closed on the peer side.

This holds if no frame on this stream carries RST.

It also needs that this stream neither starts reset nor ends refused. -/
theorem run_fin_recv (events : List (Bool × Frame)) (id : UInt32) :
    ∀ {session after : Session}, run session events = .ok after →
    (∃ f, (true, f) ∈ events ∧ OnStream id f ∧ f.hasFlag fin = true) →
    (∀ e ∈ events, OnStream id e.2 → e.2.hasFlag rst = false) →
    (∀ s, session.find? id = some s →
      s.localReset = false ∧ s.remoteReset = false ∧ s.refused = false) →
    (∀ s', after.find? id = some s' → s'.refused = false) →
    ∃ s', after.find? id = some s' ∧ s'.remoteClosed = true := by
  induction events with
  | nil => intro session after h hex; simp at hex
  | cons e t ih =>
    intro session after h hex hno hstart hend
    obtain ⟨r, f⟩ := e
    obtain ⟨s1, hs1, ht⟩ := run_cons h
    -- A stream refused after this frame would stay refused to the end.
    have hnref : ∀ s2, s1.find? id = some s2 → s2.refused = false := by
      intro s2 h2
      cases hc : s2.refused
      · rfl
      · obtain ⟨s3, h3, _, _, _, _, b5⟩ := run_mono t id ht s2 h2
        have := hend s3 h3
        simp_all
    obtain ⟨f', hm, hon, hf⟩ := hex
    by_cases hh : r = true ∧ f' = f
    · obtain ⟨rfl, rfl⟩ := hh
      rcases (step_flags hs1 id).2.2.2.1 rfl hon hf with ⟨s2, h2, h3⟩ | ⟨s2, h2, h3⟩
      · obtain ⟨s3, h3', _, b2, _⟩ := run_mono t id ht s2 h2
        exact ⟨s3, h3', b2 h3⟩
      · have := hstart s2 h2
        simp_all
    · refine ih ht ⟨f', ?_, hon, hf⟩ (fun e' hm' => hno e' (List.mem_cons_of_mem _ hm')) ?_ hend
      · rcases List.mem_cons.1 hm with h' | h'
        · simp only [Prod.mk.injEq] at h'
          exact absurd ⟨h'.1.symm, h'.2⟩ hh
        · exact h'
      · intro s2 h2
        have h3 := ((step_flags hs1 id).2.1 s2 h2).2.2
        have h4 : ¬ (s2.localReset = true ∨ s2.remoteReset = true) := by
          intro hc
          rcases h3 hc with ⟨s4, h4, h5⟩ | ⟨hon', hr'⟩
          · have := hstart s4 h4
            simp_all
          · have := hno (r, f) (List.mem_cons_self ..) hon'
            simp_all
        have h5 : s2.localReset = false ∧ s2.remoteReset = false := by simpa using h4
        exact ⟨h5.1, h5.2, hnref s2 h2⟩

/-- A stream is closed iff both sides sent FIN, none sent RST, and this side did not refuse it. -/
theorem state_eq_closed_iff (s : Stream) :
    s.state = .closed ↔ s.localReset = false ∧ s.remoteReset = false ∧ s.refused = false ∧
      s.localClosed = true ∧ s.remoteClosed = true := by
  unfold Stream.state
  cases h1 : s.localReset <;> cases h2 : s.remoteReset <;> cases h5 : s.refused <;>
    cases h3 : s.localClosed <;> cases h4 : s.remoteClosed <;> cases s.acked <;>
    cases s.localOpened <;> simp

/-- An accepted frame keeps every refused stream open on this side. -/
private theorem step_refused_open {remote : Bool} {session after : Session} {frame : Frame}
    (h : step remote session frame = .ok after)
    (hinv : ∀ id s, session.find? id = some s → s.refused = true → s.localClosed = false) :
    ∀ id s, after.find? id = some s → s.refused = true → s.localClosed = false := by
  obtain ⟨_, hcase⟩ := step_spec h
  intro id s hs hr
  rcases hcase with ⟨_, hstr⟩ | ⟨_, _, _, _, _, rfl⟩ |
      ⟨s0, s', _, hkind, hs0, _, _, hrf, hap, hset⟩
  · have hsame : after.find? id = session.find? id := by simp [Session.find?, hstr]
    rw [hsame] at hs; exact hinv id s hs hr
  · exact hinv id s hs hr
  · have hp1 := (apply_spec hkind hap).2.2.2.2.2.1
    have hkeep := (apply_keep hap).1
    by_cases hid : id = frame.streamId
    · subst hid
      rcases hset with ⟨rfl, _⟩ | ⟨hrem, hrefuses, rfl⟩
      · rw [find?_set_self] at hs
        cases hs
        simp_all
      · rw [find?_set_self] at hs
        cases hs
        have hsyn : frame.hasFlag syn = true := by
          simp only [Session.refuses, Bool.and_eq_true] at hrefuses
          exact hrefuses.1.1
        show s'.localClosed = false
        rcases hs0 with ⟨_, hns⟩ | ⟨_, _, _, rfl⟩
        · simp_all
        · cases hc : s'.localClosed
          · rfl
          · rcases hp1 hc with h1 | h1
            · simp at h1
            · simp_all
    · rcases hset with ⟨rfl, _⟩ | ⟨_, _, rfl⟩ <;>
      · rw [find?_set_of_ne _ _ hid] at hs
        exact hinv id s hs hr

/-- A run of accepted frames keeps every refused stream open on this side. -/
private theorem run_refused_open (events : List (Bool × Frame)) :
    ∀ {session after : Session}, run session events = .ok after →
    (∀ id s, session.find? id = some s → s.refused = true → s.localClosed = false) →
    ∀ id s, after.find? id = some s → s.refused = true → s.localClosed = false := by
  induction events with
  | nil =>
    intro session after h hinv
    rw [run_nil] at h
    cases h
    exact hinv
  | cons e t ih =>
    intro session after h hinv
    obtain ⟨s1, hs1, ht⟩ := run_cons h
    exact ih ht (step_refused_open hs1 hinv)

/-- The table of a new session has no stream. -/
theorem find?_empty (isClient : Bool) (id : UInt32) :
    ({ isClient } : Session).find? id = none := by
  simp [Session.find?]

/-- After accepted frames from an empty session, take a stream in the table.

It is closed iff this side sent FIN on it, it received FIN on it, and no frame on it carried RST.
-/
theorem closed_iff {isClient : Bool} {events : List (Bool × Frame)} {after : Session}
    (h : run { isClient } events = .ok after) (id : UInt32) :
    (after.find? id).map Stream.state = some .closed ↔
      (∃ f, (false, f) ∈ events ∧ OnStream id f ∧ f.hasFlag fin = true) ∧
      (∃ f, (true, f) ∈ events ∧ OnStream id f ∧ f.hasFlag fin = true) ∧
      ∀ e ∈ events, OnStream id e.2 → e.2.hasFlag rst = false := by
  have hstart := find?_empty isClient
  constructor
  · intro hmap
    obtain ⟨s', hs', hst⟩ : ∃ s', after.find? id = some s' ∧ s'.state = .closed := by
      cases hf : after.find? id with
      | none => simp [hf] at hmap
      | some s' => exact ⟨s', rfl, by simpa [hf] using hmap⟩
    obtain ⟨hlr, hrr, hrf, hlc, hrc⟩ := (state_eq_closed_iff s').1 hst
    obtain ⟨c1, c2, _⟩ := run_prov events id h s' hs'
    refine ⟨?_, ?_, ?_⟩
    · rcases c1 hlc with ⟨s, hs, _⟩ | hex
      · rw [find?_empty] at hs; cases hs
      · exact hex
    · rcases c2 hrc with ⟨s, hs, _⟩ | hex
      · rw [find?_empty] at hs; cases hs
      · exact hex
    · intro e he hon
      cases hr : e.2.hasFlag rst with
      | false => rfl
      | true =>
        obtain ⟨s'', hs'', hc⟩ := run_rst events id h ⟨e, he, hon, hr⟩
        rw [hs'] at hs''
        obtain rfl := Option.some.inj hs''
        rcases hc with hc | hc | hc <;> simp_all
  · rintro ⟨hsent, hrecv, hno⟩
    obtain ⟨sa, hsa, hlc⟩ := run_fin_sent events id h hsent
    have hopen := run_refused_open events h (by
      intro id s hs
      rw [find?_empty] at hs; cases hs)
    have hrf : sa.refused = false := by
      cases hc : sa.refused
      · rfl
      · have := hopen id sa hsa hc
        simp_all
    obtain ⟨sb, hsb, hrc⟩ := run_fin_recv events id h hrecv hno (by
      intro s hs
      rw [find?_empty] at hs; cases hs) (by
      intro s' hs'
      rw [hsa] at hs'
      obtain rfl := Option.some.inj hs'
      exact hrf)
    rw [hsa] at hsb
    obtain rfl := Option.some.inj hsb
    have hnr : ¬ (sa.localReset = true ∨ sa.remoteReset = true) := by
      intro hc
      rcases (run_prov events id h sa hsa).2.2 hc with ⟨s, hs, _⟩ | ⟨e, he, hon, hr⟩
      · rw [find?_empty] at hs; cases hs
      · have := hno e he hon
        simp_all
    rw [hsa]
    simp only [Option.map_some, Option.some.injEq]
    exact (state_eq_closed_iff sa).2 ⟨by simp_all, by simp_all, hrf, hlc, hrc⟩

/-- A table that lacks a key gains it at its end. -/
private theorem replaceKey_of_lookup_none {α : Type} {l : List (UInt32 × α)} {k : UInt32}
    (x : α) (h : l.lookup k = none) : Base.replaceKey l k x = l ++ [(k, x)] := by
  have hany : l.any (·.1 == k) = false := by
    rw [List.lookup_eq_none_iff] at h
    rw [List.any_eq_false]
    intro e he
    have := h e he
    simp only [bne_iff_ne, ne_eq] at this
    simpa using Ne.symm this
  simp [Base.replaceKey, hany]

/-- A table that has a key sets it in place, at every entry of that key. -/
private theorem replaceKey_of_lookup_some {α : Type} {l : List (UInt32 × α)} {k : UInt32}
    {v : α} (x : α) (h : l.lookup k = some v) :
    Base.replaceKey l k x = l.map fun e => if e.1 == k then (k, x) else e := by
  have hany : l.any (·.1 == k) = true := by
    have hs : (l.lookup k).isSome := by rw [h]; rfl
    rw [List.lookup_isSome_iff] at hs
    obtain ⟨p, hp, hk⟩ := hs
    rw [List.any_eq_true]
    exact ⟨p, hp, by rw [beq_iff_eq] at hk ⊢; exact hk.symm⟩
  simp [Base.replaceKey, hany]

/-- Setting a key in place keeps the keys of the table. -/
private theorem keys_map_replace {α : Type} (l : List (UInt32 × α)) (k : UInt32) (x : α) :
    (l.map fun e => if e.1 == k then (k, x) else e).map Prod.fst = l.map Prod.fst := by
  rw [List.map_map]
  apply List.map_congr_left
  intro e _
  by_cases he : e.1 = k <;> simp [he]

/-- In a table with distinct keys, a value set in place counts at most as the old one did. -/
private theorem countP_map_replace_le {α : Type} {l : List (UInt32 × α)} {k : UInt32} {v x : α}
    (p : α → Bool) (hnd : (l.map Prod.fst).Nodup) (h : l.lookup k = some v)
    (hp : p x = true → p v = true) :
    (l.map fun e => if e.1 == k then (k, x) else e).countP (fun e => p e.2) ≤
      l.countP (fun e => p e.2) := by
  induction l with
  | nil => simp at h
  | cons e t ih =>
    obtain ⟨a, b⟩ := e
    simp only [List.map_cons, List.nodup_cons] at hnd
    by_cases hak : a = k
    · subst hak
      have hv : b = v := by simpa [List.lookup] using h
      subst hv
      have hid : (t.map fun e => if e.1 == a then (a, x) else e) = t := by
        rw [List.map_congr_left (g := id), List.map_id]
        intro e he
        have hne : e.1 ≠ a := fun h' => hnd.1 (h' ▸ List.mem_map_of_mem he)
        simp [hne]
      simp only [List.map_cons, beq_self_eq_true, ↓reduceIte, hid, List.countP_cons]
      cases hx : p x <;> cases hb : p b <;> simp_all
    · have hka : (k == a) = false := by simpa using Ne.symm hak
      have h' : t.lookup k = some v := by simpa [List.lookup, hka] using h
      have := ih hnd.2 h'
      have hak' : (a == k) = false := by simpa using hak
      simp only [List.map_cons, hak', Bool.false_eq_true, ↓reduceIte, List.countP_cons]
      omega

/-- An accepted frame keeps the keys of the table distinct, and the backlog within its bound. -/
private theorem step_backlog {remote : Bool} {session after : Session} {frame : Frame}
    (h : step remote session frame = .ok after) (keys : (session.streams.map Prod.fst).Nodup)
    (start : session.backlog ≤ ackBacklog) :
    (after.streams.map Prod.fst).Nodup ∧ after.backlog ≤ ackBacklog := by
  obtain ⟨_, hcase⟩ := step_spec h
  rcases hcase with ⟨_, hstr⟩ | ⟨_, _, _, _, _, rfl⟩ |
      ⟨s0, s', _, hkind, hs0, _, _, _, hap, hset⟩
  · simp only [Session.backlog, hstr]
    exact ⟨keys, start⟩
  · exact ⟨keys, start⟩
  · obtain ⟨hlo, _, _, m3, m4, _, _, _, _, _, _, _, r2, _⟩ := apply_spec hkind hap
    obtain ⟨hkr, hka⟩ := apply_keep hap
    rcases hs0 with ⟨hf, hns⟩ | ⟨hn, hsyn, _, rfl⟩
    · -- An existing stream that was answered never waits for an answer again.
      have hp : s'.pending = true → s0.pending = true := by
        intro hp
        simp only [Stream.pending, Bool.and_eq_true, Bool.not_eq_true'] at hp ⊢
        obtain ⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩ := hp
        refine ⟨⟨⟨⟨hlo ▸ a1, ?_⟩, ?_⟩, ?_⟩, hkr ▸ a5⟩
        · cases hc : s0.acked
          · rfl
          · simp [hka hc] at a2
        · cases hc : s0.localReset
          · rfl
          · simp [m3 hc] at a3
        · cases hc : s0.remoteReset
          · rfl
          · simp [m4 hc] at a4
      rcases hset with ⟨rfl, _⟩ | ⟨_, hrefuses, rfl⟩
      · have hrep := replaceKey_of_lookup_some s' hf
        refine ⟨?_, ?_⟩
        · show ((Base.replaceKey session.streams frame.streamId s').map Prod.fst).Nodup
          rw [hrep, keys_map_replace]
          exact keys
        · show (Base.replaceKey session.streams frame.streamId s').countP (·.2.pending) ≤
            ackBacklog
          rw [hrep]
          exact Nat.le_trans (countP_map_replace_le Stream.pending keys hf hp) start
      · simp [Session.refuses, hns] at hrefuses
    · have hrep := fun x => replaceKey_of_lookup_none (l := session.streams) x hn
      have hkeys : ∀ x : Stream,
          ((Base.replaceKey session.streams frame.streamId x).map Prod.fst).Nodup := by
        intro x
        rw [hrep, List.map_append, List.nodup_append]
        refine ⟨keys, by simp, ?_⟩
        intro a ha b hb
        simp only [List.map_cons, List.map_nil, List.mem_singleton] at hb
        subst hb
        rw [Session.find?, List.lookup_eq_none_iff] at hn
        obtain ⟨e, he, rfl⟩ := List.mem_map.1 ha
        have := hn e he
        simp only [bne_iff_ne, ne_eq] at this
        exact fun h' => this h'.symm
      rcases hset with ⟨rfl, hnr⟩ | ⟨_, _, rfl⟩
      · refine ⟨hkeys s', ?_⟩
        show (Base.replaceKey session.streams frame.streamId s').countP (·.2.pending) ≤
          ackBacklog
        rw [hrep, List.countP_append]
        have start' : session.streams.countP (·.2.pending) ≤ ackBacklog := start
        cases hps : s'.pending
        · simpa [hps] using start'
        · -- A stream that waits for an answer was opened by the peer, without RST.
          have hp' := hps
          simp only [Stream.pending, Bool.and_eq_true, Bool.not_eq_true'] at hp'
          obtain ⟨⟨⟨⟨a1, _⟩, _⟩, a4⟩, _⟩ := hp'
          have hrem : remote = true := by
            cases remote
            · simp [a1] at hlo
            · rfl
          have hnrst : frame.hasFlag rst = false := by
            cases hc : frame.hasFlag rst
            · rfl
            · simp [r2 hrem hc] at a4
          have hlt := hnr hrem
          simp [Session.refuses, Session.backlog, hsyn, hnrst] at hlt
          have hlt' := of_decide_eq_false hlt
          simp [hps]
          omega
      · refine ⟨hkeys _, ?_⟩
        show (Base.replaceKey session.streams frame.streamId _).countP (·.2.pending) ≤
          ackBacklog
        rw [hrep, List.countP_append]
        have start' : session.streams.countP (·.2.pending) ≤ ackBacklog := start
        simpa [Stream.pending] using start'

/-- A run of accepted frames keeps the keys distinct, and the backlog within its bound. -/
private theorem run_backlog_aux (events : List (Bool × Frame)) :
    ∀ {session after : Session}, run session events = .ok after →
    (session.streams.map Prod.fst).Nodup → session.backlog ≤ ackBacklog →
    (after.streams.map Prod.fst).Nodup ∧ after.backlog ≤ ackBacklog := by
  induction events with
  | nil =>
    intro session after h keys start
    rw [run_nil] at h
    cases h
    exact ⟨keys, start⟩
  | cons e t ih =>
    intro session after h keys start
    obtain ⟨s1, hs1, ht⟩ := run_cons h
    obtain ⟨k1, b1⟩ := step_backlog hs1 keys start
    exact ih ht k1 b1

/-- Along accepted frames, the streams that the peer opened and that wait stay within the backlog.

The table at the start holds each stream ID once, as every table from an empty session does. -/
theorem run_backlog {session after : Session} {events : List (Bool × Frame)}
    (h : run session events = .ok after) (keys : (session.streams.map Prod.fst).Nodup)
    (start : session.backlog ≤ ackBacklog) : after.backlog ≤ ackBacklog :=
  (run_backlog_aux events h keys start).2

/-- Along accepted frames from an empty session, the table holds each stream ID once. -/
theorem run_keys {isClient : Bool} {events : List (Bool × Frame)} {after : Session}
    (h : run { isClient } events = .ok after) : (after.streams.map Prod.fst).Nodup :=
  (run_backlog_aux events h (by simp) (by simp [Session.backlog, ackBacklog])).1

/-- Along accepted frames from an empty session, the backlog stays at most 256. -/
theorem run_backlog_empty {isClient : Bool} {events : List (Bool × Frame)} {after : Session}
    (h : run { isClient } events = .ok after) : after.backlog ≤ ackBacklog :=
  run_backlog h (by simp) (by simp [Session.backlog, ackBacklog])

/-- Two errors with one code come from one constructor. -/
theorem _root_.EthLib.Networking.Libp2p.Yamux.YamuxSessionError.code_injective
    (e₁ e₂ : YamuxSessionError) (h : e₁.code = e₂.code) : e₁.ctorIdx = e₂.ctorIdx := by
  code_injective YamuxSessionError.code

end EthLib.Networking.Proofs.Libp2p.YamuxSession
