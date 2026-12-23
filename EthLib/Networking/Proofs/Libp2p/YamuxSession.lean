module

public import EthLib.Base.Proofs.List
public import EthLib.Networking.Libp2p.YamuxSession
import EthLib.Base.Proofs.CodeInjective

/-!
# Proofs: the streams of a yamux session

- A Ping with SYN gets exactly one reply, a Ping with ACK and the same value.
- A Data frame with FIN, or with ACK and FIN, takes its data, then closes the peer's direction.
- Along accepted frames from an empty session, every stream has a nonzero ID of its opener's parity.
- The data that a side sends on a stream stays within the first window and the deltas it received.
- Data frames without flags from this side spend their total from the send window, if it fits.
- Two sides on one stream both accept a causal log iff each writer stays within its window.
- Their windows count the frames in flight; once both receive those, in any order, they mirror.
- A stream is closed once each side sent FIN on it, or once a frame on it carried RST.
- A nonzero ID is closed iff it is out of the table and a SYN of its parity reached it.
- The backlog counts the streams that the peer opened and that wait for an answer.
- That backlog stays within the bound of 256.
-/

@[expose] public section

namespace EthLib.Networking.Proofs.Libp2p.YamuxSession

open EthLib.Networking.Libp2p.Yamux

/-- The number of streams of a table that wait for an answer. -/
def pendingCount (t : Std.TreeMap UInt32 Stream) : Nat :=
  t.toList.countP fun e => e.2.pending

/-- One if a stream, when there is one, waits for an answer, else zero. -/
def pendingOne (s : Option Stream) : Nat :=
  if (s.map Stream.pending).getD false then 1 else 0

/-- Adding a stream under a new ID counts it once more if it waits. -/
private theorem pendingCount_insert_of_none {t : Std.TreeMap UInt32 Stream} {k : UInt32}
    (v : Stream) (h : t[k]? = none) :
    pendingCount (t.insert k v) = pendingCount t + pendingOne (some v) := by
  unfold pendingCount
  rw [(Std.TreeMap.toList_insert_perm (k := k) (v := v)).countP_eq, List.filter_eq_self.2]
  · cases hv : v.pending <;> simp [pendingOne, hv]
  · intro e he
    have := Std.TreeMap.mem_toList_iff_getElem?_eq_some.1 he
    simp only [decide_eq_true_eq, beq_iff_eq]
    rintro rfl
    simp_all

/-- Two tables with the same stream for each ID count the same streams. -/
private theorem pendingCount_congr {t₁ t₂ : Std.TreeMap UInt32 Stream}
    (h : ∀ k : UInt32, t₁[k]? = t₂[k]?) : pendingCount t₁ = pendingCount t₂ :=
  (Std.TreeMap.equiv_iff_toList_perm.1 (Std.TreeMap.Equiv.of_forall_constGet?_eq h)).countP_eq _

/-- Removing a stream counts it once less if it waited. -/
theorem pendingCount_erase (t : Std.TreeMap UInt32 Stream) (k : UInt32) :
    pendingCount (t.erase k) + pendingOne t[k]? = pendingCount t := by
  cases hk : t[k]? with
  | none =>
    rw [pendingCount_congr (t₂ := t)]
    · simp [pendingOne]
    · intro a
      rw [Std.TreeMap.getElem?_erase]
      split
      · rename_i he
        rw [Std.LawfulEqCmp.compare_eq_iff_eq.1 he] at hk
        exact hk.symm
      · rfl
  | some v =>
    rw [← pendingCount_insert_of_none v Std.TreeMap.getElem?_erase_self]
    apply pendingCount_congr
    intro a
    rw [Std.TreeMap.getElem?_insert, Std.TreeMap.getElem?_erase]
    split
    · rename_i he
      rw [Std.LawfulEqCmp.compare_eq_iff_eq.1 he] at hk
      exact hk.symm
    · rfl

/-- Setting a stream counts the old one once less and the new one once more. -/
theorem pendingCount_insert (t : Std.TreeMap UInt32 Stream) (k : UInt32) (v : Stream) :
    pendingCount (t.insert k v) + pendingOne t[k]? = pendingCount t + pendingOne (some v) := by
  rw [← pendingCount_erase t k, pendingCount_congr (t₂ := (t.erase k).insert k v),
    pendingCount_insert_of_none v Std.TreeMap.getElem?_erase_self]
  · omega
  · intro a
    rw [Std.TreeMap.getElem?_insert, Std.TreeMap.getElem?_insert, Std.TreeMap.getElem?_erase]
    split <;> rfl

/-- The streams of the table of a session wait for an answer as many as its backlog says. -/
def _root_.EthLib.Networking.Libp2p.Yamux.Session.Counted (session : Session) : Prop :=
  session.backlog = pendingCount session.streams

/-- Putting a stream sets or erases it in the table, and changes the backlog by its count. -/
theorem put_eq (session : Session) (id : UInt32) (old : Option Stream) (s : Stream) :
    session.put id old s = { session with
      streams := if s.finished then session.streams.erase id else session.streams.insert id s
      backlog :=
        session.backlog - pendingOne old + if !s.finished && s.pending then 1 else 0 } := by
  cases h : s.finished <;> simp [Session.put, pendingOne, h]

/-- Putting a stream makes the table report it for its ID, unless it is finished. -/
theorem find?_put_self (session : Session) (id : UInt32) (old : Option Stream) (s : Stream) :
    (session.put id old s).find? id = if s.finished then none else some s := by
  rw [put_eq]
  unfold Session.find?
  split <;> simp [*]

/-- Putting a stream leaves the table as it was for every other ID. -/
theorem find?_put_of_ne (session : Session) {id id' : UInt32} (old : Option Stream) (s : Stream)
    (h : id' ≠ id) : (session.put id old s).find? id' = session.find? id' := by
  have hc : compare id id' ≠ .eq := fun he => h (Std.LawfulEqCmp.compare_eq_iff_eq.1 he).symm
  rw [put_eq]
  unfold Session.find?
  split
  · simp only [Std.TreeMap.getElem?_erase, hc, ite_false]
  · simp only [Std.TreeMap.getElem?_insert, hc, ite_false]

/-- Putting a stream keeps the side of the session. -/
theorem isClient_put (session : Session) (id : UInt32) (old : Option Stream) (s : Stream) :
    (session.put id old s).isClient = session.isClient := by
  rw [put_eq]

/-- Putting a stream keeps the highest IDs that each side opened. -/
theorem mark_put (session : Session) (id id' : UInt32) (old : Option Stream) (s : Stream) :
    (session.put id old s).mark id' = session.mark id' := by
  rw [put_eq]; rfl

/-- Putting a stream in place of the one of its ID keeps the backlog counted. -/
theorem Counted.put {session : Session} (h : session.Counted) (id : UInt32) (s : Stream) :
    (session.put id (session.find? id) s).Counted := by
  unfold Session.Counted at h ⊢
  have he := pendingCount_erase session.streams id
  have hi := pendingCount_insert session.streams id s
  rw [put_eq]
  simp only [Session.find?]
  generalize pendingOne session.streams[id]? = b at he hi
  have hp : pendingOne (some s) = if s.pending then 1 else 0 := by simp [pendingOne]
  rw [h]
  cases hf : s.finished <;> cases hq : s.pending <;> simp only [hp, hq] at hi <;>
    simp at hi ⊢ <;> omega

/-- One Data or Window Update frame changes the flags of a stream only as its own flags say. -/
private theorem apply_spec
    -- `remote` says whether the peer wrote `frame`, and `s` and `s'` are a stream before and after.
    {remote : Bool} {id : UInt32} {s s' : Stream} {frame : Frame}
    -- The frame is a Data or Window Update frame.
    (hkind : frame.kind = .data ∨ frame.kind = .windowUpdate)
    -- The stream takes the frame and becomes `s'`.
    (h : s.apply remote id frame = .ok s') :
    -- The side that opened the stream stays.
    s'.localOpened = s.localOpened ∧
    -- A FIN that this side sent stays sent.
    (s.localClosed = true → s'.localClosed = true) ∧
    -- A FIN that this side received stays received.
    (s.remoteClosed = true → s'.remoteClosed = true) ∧
    -- A RST that this side sent stays sent.
    (s.localReset = true → s'.localReset = true) ∧
    -- A RST that this side received stays received.
    (s.remoteReset = true → s'.remoteReset = true) ∧
    -- If FIN is marked sent after the frame, it was before, or this side's frame carries FIN.
    (s'.localClosed = true → s.localClosed = true ∨ (remote = false ∧ frame.hasFlag fin = true)) ∧
    -- If FIN is marked received after the frame, it was before, or the peer's frame carries FIN.
    (s'.remoteClosed = true → s.remoteClosed = true ∨ (remote = true ∧ frame.hasFlag fin = true)) ∧
    -- If RST is marked sent after the frame, it was before, or this side's frame carries RST.
    (s'.localReset = true → s.localReset = true ∨ (remote = false ∧ frame.hasFlag rst = true)) ∧
    -- If RST is marked received after the frame, it was before, or the peer's frame carries RST.
    (s'.remoteReset = true → s.remoteReset = true ∨ (remote = true ∧ frame.hasFlag rst = true)) ∧
    -- A frame of this side with FIN marks the FIN as sent.
    (remote = false → frame.hasFlag fin = true → s'.localClosed = true) ∧
    -- A frame of the peer with FIN marks the FIN as received.
    (remote = true → frame.hasFlag fin = true → s'.remoteClosed = true) ∧
    -- A frame of this side with RST marks the RST as sent.
    (remote = false → frame.hasFlag rst = true → s'.localReset = true) ∧
    -- A frame of the peer with RST marks the RST as received.
    (remote = true → frame.hasFlag rst = true → s'.remoteReset = true) ∧
    -- The new send window plus the data that this side sends in the frame is at most a bound.
    s'.sendWindow + (if remote = false ∧ frame.kind = .data then frame.length.toNat else 0) ≤
      -- The bound is the old send window plus the delta of a received Window Update without RST.
      s.sendWindow + (if remote = true ∧ frame.kind = .windowUpdate ∧ frame.hasFlag rst = false
        then frame.length.toNat else 0) := by
  unfold Stream.apply at h
  cases remote <;> by_cases hk : frame.kind = .data <;> by_cases ha : frame.hasFlag ack = true <;>
    by_cases hf : frame.hasFlag fin = true <;> by_cases hr : frame.hasFlag rst = true <;>
    simp [ha, hf, hr, hk, bind, Except.bind, pure, Except.pure, throw, throwThe,
      MonadExceptOf.throw] at h ⊢ <;>
    (repeat' split at h) <;>
    first
    | (cases h; done)
    | (cases h; simp_all; try omega)

/-- One Data or Window Update frame keeps an ACK seen. -/
private theorem apply_acked {remote : Bool} {id : UInt32} {s s' : Stream} {frame : Frame}
    (h : s.apply remote id frame = .ok s') : s.acked = true → s'.acked = true := by
  unfold Stream.apply at h
  cases remote <;> by_cases hk : frame.kind = .data <;> by_cases ha : frame.hasFlag ack = true <;>
    by_cases hf : frame.hasFlag fin = true <;> by_cases hr : frame.hasFlag rst = true <;>
    simp [ha, hf, hr, hk, bind, Except.bind, pure, Except.pure, throw, throwThe,
      MonadExceptOf.throw] at h ⊢ <;>
    (repeat' split at h) <;>
    first
    | (cases h; done)
    | (cases h; simp_all)

/-- The session after a new stream: the highest ID of its opener is its ID. -/
def opened (session : Session) (remote : Bool) (id : UInt32) : Session :=
  if remote then { session with remoteMax := id } else { session with localMax := id }

/-- An accepted frame leaves the side alone, and falls in one of three cases. -/
private theorem step_spec
    -- `remote` says whether the peer wrote `frame`, and `session` and `after` are any sessions.
    {remote : Bool} {session after : Session} {frame : Frame}
    -- The session accepts the frame and becomes `after`.
    (h : step remote session frame = .ok after) :
    -- The side stays the client or the server.
    after.isClient = session.isClient ∧
    -- In the first case, the streams stay.
    ((after.streams = session.streams ∧
      -- The marks of both sides stay.
      after.localMax = session.localMax ∧ after.remoteMax = session.remoteMax ∧
      -- The backlog stays.
      after.backlog = session.backlog ∧
      -- The frame is a Ping or a Go Away.
      ((frame.kind = .ping ∨ frame.kind = .goAway) ∨
        -- Or the peer wrote the frame.
        (remote = true ∧
          -- The frame is a Data or Window Update frame.
          (frame.kind = .data ∨ frame.kind = .windowUpdate) ∧
          -- Its ID is nonzero and out of the table.
          frame.streamId ≠ 0 ∧ session.find? frame.streamId = none ∧
          -- It carries no SYN.
          frame.hasFlag syn = false ∧
          -- Its ID is at most the mark of its opener, so the frame is dropped.
          frame.streamId ≤ session.mark frame.streamId))) ∨
    -- In the second case, for streams `s` and `s'`, the frame is a Data or Window Update frame.
    (∃ s s', (frame.kind = .data ∨ frame.kind = .windowUpdate) ∧
      -- Its ID is nonzero.
      frame.streamId ≠ 0 ∧
      -- The table holds `s` at that ID.
      session.find? frame.streamId = some s ∧
      -- The frame carries no SYN.
      frame.hasFlag syn = false ∧
      -- The stream `s` takes the frame and becomes `s'`.
      s.apply remote frame.streamId frame = .ok s' ∧
      -- The session puts `s'` in place of `s`.
      after = session.put frame.streamId (some s) s') ∨
    -- In the third case, for a stream `s'`, the frame is a Data or Window Update frame.
    (∃ s', (frame.kind = .data ∨ frame.kind = .windowUpdate) ∧
      -- Its ID is nonzero.
      frame.streamId ≠ 0 ∧
      -- The table lacks that ID.
      session.find? frame.streamId = none ∧
      -- The frame carries SYN.
      frame.hasFlag syn = true ∧
      -- The ID has the parity of the side that wrote the frame.
      session.ownsId frame.streamId = !remote ∧
      -- The ID is above the mark of that side.
      session.mark frame.streamId < frame.streamId ∧
      -- A new stream, opened by the writer of the frame, takes the frame and becomes `s'`.
      ({ localOpened := !remote } : Stream).apply remote frame.streamId frame = .ok s' ∧
      -- The peer wrote the frame, and this side refuses the stream past the ACK backlog.
      ((remote = true ∧ session.refuses frame = true ∧
          -- The session only raises the mark of the writer to the ID.
          after = opened session remote frame.streamId) ∨
        -- Or this side wrote the frame, or it does not refuse the stream.
        ((remote = true → session.refuses frame = false) ∧
          -- The session raises the mark of the writer to the ID and puts `s'` there.
          after = (opened session remote frame.streamId).put frame.streamId none s')))) := by
  have hopened : (opened session remote frame.streamId).refuses frame = session.refuses frame := by
    unfold opened; cases remote <;> rfl
  unfold step at h
  by_cases hm : frame.kind = .data ∨ frame.kind = .windowUpdate
  · have hm' := hm
    rcases hm' with hk | hk <;>
      simp only [hk, bind, Except.bind, pure, Except.pure, throw, throwThe,
        MonadExceptOf.throw] at h
    all_goals
      have hz : frame.streamId ≠ 0 := by
        intro hz; simp [hz] at h
      simp only [hz, ↓reduceIte] at h
      cases hf : session.find? frame.streamId with
      | some s =>
        rw [hf] at h
        have hsyn : frame.hasFlag syn = false := by
          cases hs : frame.hasFlag syn
          · rfl
          · simp [hs] at h
        simp only [hsyn, Bool.false_eq_true, ite_false] at h
        cases ha : s.apply remote frame.streamId frame with
        | error e => simp [ha] at h
        | ok v =>
          simp only [ha, Except.ok.injEq] at h
          subst h
          exact ⟨isClient_put .., Or.inr (Or.inl ⟨s, v, hm, hz, rfl, hsyn, ha, rfl⟩)⟩
      | none =>
        rw [hf] at h
        cases hsyn : frame.hasFlag syn
        · simp only [hsyn, Bool.false_eq_true, ite_false] at h
          by_cases hle : frame.streamId ≤ session.mark frame.streamId
          · simp only [hle, ite_true] at h
            cases remote
            · simp at h
            · simp only [ite_true, Except.ok.injEq] at h
              subst h
              exact ⟨rfl, Or.inl ⟨rfl, rfl, rfl, rfl, Or.inr ⟨rfl, hm, hz, rfl, rfl, hle⟩⟩⟩
          · simp [hle] at h
        · simp only [hsyn, ite_true] at h
          have hpar : session.ownsId frame.streamId = !remote := by
            cases ho : session.ownsId frame.streamId <;> cases remote <;> simp_all
          have hne : (session.ownsId frame.streamId == remote) = false := by
            rw [hpar]; cases remote <;> rfl
          simp only [hne, Bool.false_eq_true, ite_false] at h
          by_cases hle : frame.streamId ≤ session.mark frame.streamId
          · simp [hle] at h
          simp only [hle, ite_false] at h
          have hlt : session.mark frame.streamId < frame.streamId := by
            rw [UInt32.lt_iff_toNat_lt]; rw [UInt32.le_iff_toNat_le] at hle; omega
          cases ha : Stream.apply remote frame.streamId { localOpened := !remote } frame with
          | error e => simp [ha] at h
          | ok v =>
            simp only [ha] at h
            have hr := hopened
            unfold opened at hr
            rw [hr] at h
            split at h
            · rename_i hrf
              simp only [Except.ok.injEq] at h
              subst h
              have hrf' : remote = true ∧ session.refuses frame = true := by simpa using hrf
              refine ⟨by cases remote <;> rfl, Or.inr (Or.inr ⟨v, hm, hz, rfl, rfl, hpar, hlt, rfl,
                Or.inl ⟨hrf'.1, hrf'.2, rfl⟩⟩)⟩
            · rename_i hrf
              simp only [Except.ok.injEq] at h
              subst h
              refine ⟨by rw [isClient_put]; cases remote <;> rfl, Or.inr (Or.inr ⟨v, hm, hz, rfl,
                rfl, hpar, hlt, rfl, Or.inr ⟨fun hr => by simpa [hr] using hrf, rfl⟩⟩)⟩
  · have hk : frame.kind = .ping ∨ frame.kind = .goAway := by
      cases hk : frame.kind <;> simp_all
    rcases hk with hk | hk <;> simp only [hk, pure, Except.pure] at h
    · cases h
      exact ⟨rfl, Or.inl ⟨rfl, rfl, rfl, rfl, Or.inl (Or.inl hk)⟩⟩
    · split at h <;> (cases h; exact ⟨rfl, Or.inl ⟨rfl, rfl, rfl, rfl, Or.inl (Or.inr hk)⟩⟩)

/-- A new stream changes neither the table, nor the backlog, nor the side. -/
theorem opened_fields (session : Session) (remote : Bool) (id : UInt32) :
    (opened session remote id).isClient = session.isClient ∧
    (opened session remote id).streams = session.streams ∧
    (opened session remote id).backlog = session.backlog := by
  unfold opened; cases remote <;> exact ⟨rfl, rfl, rfl⟩

/-- A new stream changes no stream of the table. -/
theorem find?_opened (session : Session) (remote : Bool) (id id' : UInt32) :
    (opened session remote id).find? id' = session.find? id' := by
  unfold opened; cases remote <;> rfl

/-- Two IDs have one opener iff they have one parity. -/
theorem ownsId_eq_iff (session : Session) (a b : UInt32) :
    session.ownsId a = session.ownsId b ↔ a.toNat % 2 = b.toNat % 2 := by
  unfold Session.ownsId
  constructor
  · intro h
    have ha := Nat.mod_two_eq_zero_or_one a.toNat
    have hb := Nat.mod_two_eq_zero_or_one b.toNat
    cases session.isClient <;> rcases ha with ha | ha <;> rcases hb with hb | hb <;>
      simp_all
  · intro h; rw [h]

/-- A new stream makes its ID the mark of its opener, and leaves the other mark. -/
theorem mark_opened {session : Session} {remote : Bool} {id : UInt32}
    (hpar : session.ownsId id = !remote) (x : UInt32) :
    (opened session remote id).mark x =
      if session.ownsId x = session.ownsId id then id else session.mark x := by
  unfold opened Session.mark Session.ownsId at *
  cases remote <;> cases hx : ((x.toNat % 2 == 1) == session.isClient) <;> simp_all

/-- An accepted frame keeps the side, and only raises the highest IDs that each side opened. -/
theorem step_maxes {remote : Bool} {session after : Session} {frame : Frame}
    (h : step remote session frame = .ok after) :
    after.isClient = session.isClient ∧ session.localMax ≤ after.localMax ∧
      session.remoteMax ≤ after.remoteMax := by
  obtain ⟨hc, hcase⟩ := step_spec h
  refine ⟨hc, ?_⟩
  rcases hcase with ⟨_, hl, hr, _⟩ | ⟨s, s', _, _, _, _, _, rfl⟩ |
      ⟨s', _, _, _, _, hpar, hlt, _, hset⟩
  · rw [hl, hr]; exact ⟨UInt32.le_refl _, UInt32.le_refl _⟩
  · rw [put_eq]; exact ⟨UInt32.le_refl _, UInt32.le_refl _⟩
  · have hle : session.mark frame.streamId ≤ frame.streamId := UInt32.le_of_lt hlt
    have hmk : session.mark frame.streamId = if remote then session.remoteMax
        else session.localMax := by
      unfold Session.mark; rw [hpar]; cases remote <;> rfl
    rw [hmk] at hle
    rcases hset with ⟨_, _, rfl⟩ | ⟨_, rfl⟩ <;> (try rw [put_eq]) <;>
      unfold opened <;> cases remote <;> simp_all

/-- An accepted frame only raises the mark of every ID. -/
theorem step_mark {remote : Bool} {session after : Session} {frame : Frame}
    (h : step remote session frame = .ok after) (x : UInt32) :
    session.mark x ≤ after.mark x := by
  obtain ⟨hc, hl, hr⟩ := step_maxes h
  unfold Session.mark Session.ownsId
  rw [hc]
  split <;> assumption

/-- An accepted frame changes no stream but the one that it names. -/
theorem step_find?_of_ne {remote : Bool} {session after : Session} {frame : Frame}
    (h : step remote session frame = .ok after) {x : UInt32} (hx : x ≠ frame.streamId) :
    after.find? x = session.find? x := by
  rcases (step_spec h).2 with ⟨hstr, _⟩ | ⟨s, s', _, _, _, _, _, rfl⟩ |
      ⟨s', _, _, _, _, _, _, _, ⟨_, _, rfl⟩ | ⟨_, rfl⟩⟩
  · simp [Session.find?, hstr]
  · exact find?_put_of_ne _ _ _ hx
  · exact find?_opened ..
  · rw [find?_put_of_ne _ _ _ hx, find?_opened]

/-- An accepted frame keeps every stream of the table open, with a nonzero ID up to its mark. -/
theorem step_open {remote : Bool} {session after : Session} {frame : Frame}
    (h : step remote session frame = .ok after)
    (hinv : ∀ id s, session.find? id = some s →
      s.finished = false ∧ id ≠ 0 ∧ id ≤ session.mark id) :
    ∀ id s, after.find? id = some s → s.finished = false ∧ id ≠ 0 ∧ id ≤ after.mark id := by
  intro x st hx
  by_cases hne : x ≠ frame.streamId
  · rw [step_find?_of_ne h hne] at hx
    obtain ⟨h1, h2, h3⟩ := hinv x st hx
    exact ⟨h1, h2, UInt32.le_trans h3 (step_mark h x)⟩
  rw [Classical.not_not] at hne
  subst hne
  rcases (step_spec h).2 with ⟨hstr, hl, hr, _⟩ | ⟨s, s', _, hz, hf, _, _, rfl⟩ |
      ⟨s', _, hz, hf, _, hpar, _, _, ⟨_, _, rfl⟩ | ⟨_, rfl⟩⟩
  · have hsame : after.find? frame.streamId = session.find? frame.streamId := by
      simp [Session.find?, hstr]
    rw [hsame] at hx
    obtain ⟨h1, h2, h3⟩ := hinv _ st hx
    exact ⟨h1, h2, UInt32.le_trans h3 (step_mark h _)⟩
  · rw [find?_put_self] at hx
    split at hx
    · cases hx
    · rename_i hfin
      cases hx
      refine ⟨by simpa using hfin, hz, ?_⟩
      rw [mark_put]
      exact (hinv _ s hf).2.2
  · rw [find?_opened, hf] at hx; cases hx
  · rw [find?_put_self] at hx
    split at hx
    · cases hx
    · rename_i hfin
      cases hx
      refine ⟨by simpa using hfin, hz, ?_⟩
      rw [mark_put, mark_opened hpar]
      simp

/-- Two sessions of one side agree on the opener of every ID. -/
theorem ownsId_congr {a b : Session} (h : a.isClient = b.isClient) (x : UInt32) :
    a.ownsId x = b.ownsId x := by
  simp [Session.ownsId, h]

/-- An accepted frame keeps the nonzero IDs and the opener of every stream. -/
theorem step_parity {remote : Bool} {session after : Session} {frame : Frame}
    (h : step remote session frame = .ok after)
    (hinv : ∀ id s, session.find? id = some s → id ≠ 0 ∧ s.localOpened = session.ownsId id) :
    ∀ id s, after.find? id = some s → id ≠ 0 ∧ s.localOpened = after.ownsId id := by
  obtain ⟨hc, hcase⟩ := step_spec h
  intro x st hx
  rw [ownsId_congr hc]
  by_cases hne : x ≠ frame.streamId
  · rw [step_find?_of_ne h hne] at hx
    exact hinv x st hx
  rw [Classical.not_not] at hne
  subst hne
  rcases hcase with ⟨hstr, _⟩ | ⟨s, s', hkind, hz, hf, _, hap, rfl⟩ |
      ⟨s', hkind, hz, hf, _, hpar, _, hap, ⟨_, _, rfl⟩ | ⟨_, rfl⟩⟩
  · have hsame : after.find? frame.streamId = session.find? frame.streamId := by
      simp [Session.find?, hstr]
    rw [hsame] at hx
    exact hinv _ st hx
  · rw [find?_put_self] at hx
    split at hx
    · cases hx
    · cases hx
      rw [(apply_spec hkind hap).1]
      exact hinv _ s hf
  · rw [find?_opened, hf] at hx; cases hx
  · rw [find?_put_self] at hx
    split at hx
    · cases hx
    · cases hx
      rw [(apply_spec hkind hap).1, hpar]
      exact ⟨hz, rfl⟩

/-- An accepted frame keeps the backlog counted. -/
theorem step_counted {remote : Bool} {session after : Session} {frame : Frame}
    (h : step remote session frame = .ok after) (hc : session.Counted) : after.Counted := by
  rcases (step_spec h).2 with ⟨hstr, _, _, hb, _⟩ | ⟨s, s', _, _, hf, _, _, rfl⟩ |
      ⟨s', _, _, hf, _, _, _, _, ⟨_, _, rfl⟩ | ⟨_, rfl⟩⟩
  · unfold Session.Counted at hc ⊢
    rw [hstr, hb]; exact hc
  · have := Counted.put hc frame.streamId s'
    rwa [hf] at this
  · unfold Session.Counted at hc ⊢
    rw [(opened_fields ..).2.1, (opened_fields ..).2.2]; exact hc
  · have ho : (opened session remote frame.streamId).Counted := by
      unfold Session.Counted at hc ⊢
      rw [(opened_fields ..).2.1, (opened_fields ..).2.2]; exact hc
    have := Counted.put ho frame.streamId s'
    rwa [find?_opened, hf] at this

/-- A stream that waits for an answer after a frame waited before it. -/
private theorem pending_of_apply {remote : Bool} {id : UInt32} {s s' : Stream} {frame : Frame}
    (hkind : frame.kind = .data ∨ frame.kind = .windowUpdate)
    (h : s.apply remote id frame = .ok s') (hp : s'.pending = true) : s.pending = true := by
  obtain ⟨hlo, _, _, m3, m4, _⟩ := apply_spec hkind h
  have ha := apply_acked h
  simp only [Stream.pending, Bool.and_eq_true, Bool.not_eq_true'] at hp ⊢
  obtain ⟨⟨⟨a1, a2⟩, a3⟩, a4⟩ := hp
  refine ⟨⟨⟨hlo ▸ a1, ?_⟩, ?_⟩, ?_⟩
  · cases hc : s.acked
    · rfl
    · simp [ha hc] at a2
  · cases hc : s.localReset
    · rfl
    · simp [m3 hc] at a3
  · cases hc : s.remoteReset
    · rfl
    · simp [m4 hc] at a4

/-- An accepted frame keeps the backlog within its bound. -/
theorem step_backlog {remote : Bool} {session after : Session} {frame : Frame}
    (h : step remote session frame = .ok after) (hb : session.backlog ≤ maxAckBacklog) :
    after.backlog ≤ maxAckBacklog := by
  rcases (step_spec h).2 with ⟨_, _, _, hb', _⟩ | ⟨s, s', hkind, _, _, _, hap, rfl⟩ |
      ⟨s', hkind, _, _, hsyn, _, _, hap, ⟨_, _, rfl⟩ | ⟨hnr, rfl⟩⟩
  · rw [hb']; exact hb
  · rw [put_eq]
    show session.backlog - pendingOne (some s) + _ ≤ maxAckBacklog
    have hmono := pending_of_apply hkind hap
    unfold pendingOne
    cases hp : s'.pending
    · simp; omega
    · simp [hmono hp, maxAckBacklog] at hb ⊢; split <;> omega
  · rw [(opened_fields ..).2.2]; exact hb
  · rw [put_eq, (opened_fields ..).2.2]
    show session.backlog - pendingOne none + _ ≤ maxAckBacklog
    cases hp : s'.pending
    · simp [pendingOne]; omega
    · -- A stream that waits for an answer was opened by the peer, without RST.
      have hp' := hp
      obtain ⟨hlo, _, _, _, _, _, _, _, _, _, _, _, r2, _⟩ := apply_spec hkind hap
      simp only [Stream.pending, Bool.and_eq_true, Bool.not_eq_true'] at hp'
      obtain ⟨⟨⟨a1, _⟩, _⟩, a4⟩ := hp'
      have hrem : remote = true := by
        cases remote
        · simp [a1] at hlo
        · rfl
      have hnrst : frame.hasFlag rst = false := by
        cases hc : frame.hasFlag rst
        · rfl
        · simp [r2 hrem hc] at a4
      have hlt := hnr hrem
      simp [Session.refuses, hsyn, hnrst] at hlt
      simp [pendingOne]
      split <;> omega

/-- A stream is closed iff its ID is nonzero, out of the table, and at most its mark. -/
theorem isClosedId_eq_true {session : Session} {id : UInt32} :
    session.isClosedId id = true ↔ id ≠ 0 ∧ session.find? id = none ∧ id ≤ session.mark id := by
  unfold Session.isClosedId Session.find?
  rw [Std.TreeMap.contains_eq_isSome_getElem?]
  cases session.streams[id]? <;> simp

/-- A finished stream put under a nonzero ID at most its mark is closed. -/
theorem isClosedId_put_of_finished {session : Session} {id : UInt32} {old : Option Stream}
    {s : Stream} (hz : id ≠ 0) (hle : id ≤ session.mark id) (hfin : s.finished = true) :
    (session.put id old s).isClosedId id = true := by
  rw [isClosedId_eq_true, find?_put_self, mark_put, hfin]
  exact ⟨hz, rfl, hle⟩

/-- Every stream of the table is unfinished, with a nonzero ID at most its mark. -/
def TableOpen (session : Session) : Prop :=
  ∀ id s, session.find? id = some s → s.finished = false ∧ id ≠ 0 ∧ id ≤ session.mark id

/-- An accepted frame keeps every closed stream closed. -/
theorem step_isClosedId {remote : Bool} {session after : Session} {frame : Frame}
    (h : step remote session frame = .ok after) {id : UInt32} (hc : session.isClosedId id = true) :
    after.isClosedId id = true := by
  obtain ⟨hz, hn, hle⟩ := isClosedId_eq_true.1 hc
  refine isClosedId_eq_true.2 ⟨hz, ?_, UInt32.le_trans hle (step_mark h id)⟩
  by_cases hne : id ≠ frame.streamId
  · rw [step_find?_of_ne h hne, hn]
  rw [Classical.not_not] at hne
  subst hne
  rcases (step_spec h).2 with ⟨hstr, _⟩ | ⟨s, s', _, _, hf, _⟩ |
      ⟨s', _, _, _, _, _, hlt, _⟩
  · simp [Session.find?, hstr] at hn ⊢; exact hn
  · rw [hn] at hf; cases hf
  · rw [UInt32.lt_iff_toNat_lt] at hlt; rw [UInt32.le_iff_toNat_le] at hle; omega

/-- An accepted frame on a stream either closes it, or leaves it in the table, unfinished.

Then the frame took the stream of the table, or a new one that it opened. -/
theorem step_on {remote : Bool} {session after : Session} {frame : Frame} {id : UInt32}
    (h : step remote session frame = .ok after) (hinv : TableOpen session)
    (hon : (frame.kind = .data ∨ frame.kind = .windowUpdate) ∧ frame.streamId = id) :
    after.isClosedId id = true ∨ ∃ s0 s', (session.find? id = some s0 ∨
      (session.find? id = none ∧ s0 = { localOpened := !remote })) ∧
      s0.apply remote id frame = .ok s' ∧ s'.finished = false ∧ after.find? id = some s' := by
  obtain ⟨hkind, rfl⟩ := hon
  rcases (step_spec h).2 with ⟨hstr, hl, hr, _, hk | ⟨_, _, hz, hf, _, hle⟩⟩ |
      ⟨s, s', _, hz, hf, _, hap, rfl⟩ |
      ⟨s', _, hz, hf, _, hpar, _, hap, ⟨_, _, rfl⟩ | ⟨_, rfl⟩⟩
  · rcases hk with hk | hk <;> rcases hkind with hk' | hk' <;> rw [hk] at hk' <;> cases hk'
  · left
    have hc : after.isClient = session.isClient := (step_spec h).1
    have hmark : after.mark frame.streamId = session.mark frame.streamId := by
      simp [Session.mark, Session.ownsId, hc, hl, hr]
    refine isClosedId_eq_true.2 ⟨hz, ?_, hmark ▸ hle⟩
    simp [Session.find?, hstr] at hf ⊢; exact hf
  · cases hfin : s'.finished
    · right
      refine ⟨s, s', Or.inl hf, hap, hfin, ?_⟩
      rw [find?_put_self, hfin]; rfl
    · exact Or.inl (isClosedId_put_of_finished hz (hinv _ s hf).2.2 hfin)
  · left
    refine isClosedId_eq_true.2 ⟨hz, by rw [find?_opened, hf], ?_⟩
    rw [mark_opened hpar]; simp
  · cases hfin : s'.finished
    · right
      refine ⟨_, s', Or.inr ⟨hf, rfl⟩, hap, hfin, ?_⟩
      rw [find?_put_self, hfin]; rfl
    · refine Or.inl (isClosedId_put_of_finished hz ?_ hfin)
      rw [mark_opened hpar]; simp

/-- An accepted frame that is not on a stream leaves that stream as it was. -/
theorem step_find?_of_not_on {remote : Bool} {session after : Session} {frame : Frame}
    {id : UInt32} (h : step remote session frame = .ok after)
    (hon : ¬ ((frame.kind = .data ∨ frame.kind = .windowUpdate) ∧ frame.streamId = id)) :
    after.find? id = session.find? id := by
  by_cases hne : id ≠ frame.streamId
  · exact step_find?_of_ne h hne
  rw [Classical.not_not] at hne
  subst hne
  rcases (step_spec h).2 with ⟨hstr, _⟩ | ⟨s, s', hk, _⟩ | ⟨s', hk, _⟩
  · simp [Session.find?, hstr]
  · exact absurd ⟨hk, rfl⟩ hon
  · exact absurd ⟨hk, rfl⟩ hon

/-- An accepted frame with RST on a stream leaves it closed. -/
theorem step_rst {remote : Bool} {session after : Session} {frame : Frame} {id : UInt32}
    (h : step remote session frame = .ok after) (hinv : TableOpen session)
    (hon : (frame.kind = .data ∨ frame.kind = .windowUpdate) ∧ frame.streamId = id)
    (hr : frame.hasFlag rst = true) : after.isClosedId id = true := by
  rcases step_on h hinv hon with hc | ⟨s0, s', _, hap, hfin, _⟩
  · exact hc
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, r1, r2, _⟩ := apply_spec hon.1 hap
    cases remote
    · simp [Stream.finished, r1 rfl hr] at hfin
    · simp [Stream.finished, r2 rfl hr] at hfin

/-- An accepted frame keeps a stream closed, or in the table with a flag that only turns on. -/
theorem step_flag_keep {remote : Bool} {session after : Session} {frame : Frame} {id : UInt32}
    (h : step remote session frame = .ok after) (hinv : TableOpen session)
    (flag : Stream → Bool)
    (hmono : (frame.kind = .data ∨ frame.kind = .windowUpdate) →
      ∀ s s', s.apply remote id frame = .ok s' → flag s = true → flag s' = true)
    (hs : session.isClosedId id = true ∨ ∃ s, session.find? id = some s ∧ flag s = true) :
    after.isClosedId id = true ∨ ∃ s, after.find? id = some s ∧ flag s = true := by
  rcases hs with hc | ⟨s, hf, hfl⟩
  · exact Or.inl (step_isClosedId h hc)
  by_cases hon : (frame.kind = .data ∨ frame.kind = .windowUpdate) ∧ frame.streamId = id
  · rcases step_on h hinv hon with hc | ⟨s0, s', hs0, hap, _, hf'⟩
    · exact Or.inl hc
    · rcases hs0 with hs0 | ⟨hn, _⟩
      · rw [hf] at hs0; cases hs0
        exact Or.inr ⟨s', hf', hmono hon.1 _ _ hap hfl⟩
      · rw [hf] at hn; cases hn
  · exact Or.inr ⟨s, by rw [step_find?_of_not_on h hon, hf], hfl⟩

/-- The bytes that this side may still send on a stream.

A stream out of the table counts with the first window, or with none once it is closed. -/
def sendRoom (session : Session) (id : UInt32) : Nat :=
  match session.find? id with
  | some s => s.sendWindow
  | none => if session.isClosedId id then 0 else initialWindow

/-- A frame that leaves a stream as it was leaves at most the room it had. -/
private theorem sendRoom_le_of_find? {remote : Bool} {session after : Session} {frame : Frame}
    (h : step remote session frame = .ok after) {id : UInt32}
    (hs : after.find? id = session.find? id) : sendRoom after id ≤ sendRoom session id := by
  unfold sendRoom
  rw [hs]
  cases session.find? id with
  | some s => exact Nat.le_refl _
  | none =>
    cases hc : session.isClosedId id
    · simp only [Bool.false_eq_true, ite_false]; split <;> simp [initialWindow]
    · simp [step_isClosedId h hc]

/-- An accepted frame leaves the room of a stream at most its old value plus a delta. -/
theorem step_window
    -- `remote` says whether the peer wrote `frame`, and `session` and `after` are any sessions.
    {remote : Bool} {session after : Session} {frame : Frame}
    -- The session accepts the frame and becomes `after`.
    (h : step remote session frame = .ok after)
    -- Every stream of the table is unfinished, with a nonzero ID at most its mark.
    (hinv : TableOpen session)
    -- `id` is the ID of any stream.
    (id : UInt32) :
    -- The first term is the room that this side has on the stream after the frame.
    sendRoom after id +
        -- The second term is the bytes of a Data frame that this side sends on the stream.
        (if remote = false ∧ frame.kind = .data ∧ frame.streamId = id then frame.length.toNat
          else 0) ≤
      -- The sum is at most the room before the frame.
      sendRoom session id +
        -- The right side adds the delta of a Window Update without RST that this side receives.
        (if remote = true ∧ frame.kind = .windowUpdate ∧ frame.streamId = id ∧
            -- The delta counts only when the frame carries no RST flag.
            frame.hasFlag rst = false then frame.length.toNat else 0) := by
  by_cases hne : id ≠ frame.streamId
  · have := sendRoom_le_of_find? h (step_find?_of_ne h hne)
    have h1 : ¬ (frame.streamId = id) := fun e => hne e.symm
    simp [h1]; omega
  rw [Classical.not_not] at hne
  subst hne
  rcases (step_spec h).2 with ⟨hstr, _, _, _, hk | ⟨hrem, _⟩⟩ |
      ⟨s, s', hkind, hz, hf, _, hap, rfl⟩ |
      ⟨s', hkind, hz, hf, _, hpar, hlt, hap, ⟨hrem, _, rfl⟩ | ⟨_, rfl⟩⟩
  · have := sendRoom_le_of_find? h (id := frame.streamId) (by simp [Session.find?, hstr])
    rcases hk with hk | hk <;> simp [hk] <;> omega
  · have := sendRoom_le_of_find? h (id := frame.streamId) (by simp [Session.find?, hstr])
    simp [hrem]; omega
  · have hw := (apply_spec hkind hap).2.2.2.2.2.2.2.2.2.2.2.2.2
    have hb : sendRoom session frame.streamId = s.sendWindow := by simp [sendRoom, hf]
    have ha : sendRoom (session.put frame.streamId (some s) s') frame.streamId ≤ s'.sendWindow := by
      unfold sendRoom
      rw [find?_put_self]
      cases hfin : s'.finished
      · simp
      · simp [isClosedId_put_of_finished hz (hinv _ s hf).2.2 hfin]
    rw [hb]
    simp only [and_true, true_and] at hw ⊢
    omega
  · have ha : sendRoom (opened session remote frame.streamId) frame.streamId = 0 := by
      have hc : (opened session remote frame.streamId).isClosedId frame.streamId = true :=
        isClosedId_eq_true.2 ⟨hz, by rw [find?_opened, hf], by rw [mark_opened hpar]; simp⟩
      simp [sendRoom, find?_opened, hf, hc]
    rw [ha, hrem]
    simp
  · have hw := (apply_spec hkind hap).2.2.2.2.2.2.2.2.2.2.2.2.2
    have hb : sendRoom session frame.streamId = initialWindow := by
      have hc : session.isClosedId frame.streamId = false := by
        cases hc : session.isClosedId frame.streamId
        · rfl
        · obtain ⟨_, _, hle⟩ := isClosedId_eq_true.1 hc
          rw [UInt32.lt_iff_toNat_lt] at hlt; rw [UInt32.le_iff_toNat_le] at hle; omega
      simp [sendRoom, hf, hc]
    have ha : sendRoom ((opened session remote frame.streamId).put frame.streamId none s')
        frame.streamId ≤ s'.sendWindow := by
      unfold sendRoom
      rw [find?_put_self]
      cases hfin : s'.finished
      · simp
      · have hle :
            frame.streamId ≤ (opened session remote frame.streamId).mark frame.streamId := by
          rw [mark_opened hpar]; simp
        simp [isClosedId_put_of_finished hz hle hfin]
    rw [hb]
    simp only [and_true, true_and] at hw ⊢
    simp only [initialWindow] at hw ⊢
    omega

/-- The closed flag of one side of a stream: the peer's when the first argument is true. -/
def finFlag (remote : Bool) (s : Stream) : Bool :=
  if remote then s.remoteClosed else s.localClosed

/-- An accepted frame with FIN on a stream closes the stream, or the direction of its writer. -/
theorem step_fin {remote : Bool} {session after : Session} {frame : Frame} {id : UInt32}
    (h : step remote session frame = .ok after) (hinv : TableOpen session)
    (hon : (frame.kind = .data ∨ frame.kind = .windowUpdate) ∧ frame.streamId = id)
    (hf : frame.hasFlag fin = true) :
    after.isClosedId id = true ∨ ∃ s, after.find? id = some s ∧ finFlag remote s = true := by
  rcases step_on h hinv hon with hc | ⟨s0, s', _, hap, _, hs'⟩
  · exact Or.inl hc
  · obtain ⟨_, _, _, _, _, _, _, _, _, f1, f2, _⟩ := apply_spec hon.1 hap
    refine Or.inr ⟨s', hs', ?_⟩
    cases remote
    · exact f1 rfl hf
    · exact f2 rfl hf

/-- One Data or Window Update frame keeps the closed flag of each side on. -/
private theorem finFlag_mono (side : Bool) {remote : Bool} {id : UInt32} {frame : Frame}
    (hkind : frame.kind = .data ∨ frame.kind = .windowUpdate) (s s' : Stream)
    (h : s.apply remote id frame = .ok s') (hs : finFlag side s = true) :
    finFlag side s' = true := by
  obtain ⟨_, m1, m2, _⟩ := apply_spec hkind h
  cases side
  · exact m1 hs
  · exact m2 hs

/-- An accepted frame with SYN raises the mark of its ID to that ID at least. -/
theorem step_syn_mark {remote : Bool} {session after : Session} {frame : Frame}
    (h : step remote session frame = .ok after)
    (hkind : frame.kind = .data ∨ frame.kind = .windowUpdate) (hsyn : frame.hasFlag syn = true) :
    frame.streamId ≤ after.mark frame.streamId := by
  rcases (step_spec h).2 with ⟨_, _, _, _, hk | ⟨_, _, _, _, hs, _⟩⟩ |
      ⟨s, s', _, _, _, hs, _⟩ |
      ⟨s', _, _, _, _, hpar, _, _, ⟨_, _, rfl⟩ | ⟨_, rfl⟩⟩
  · rcases hk with hk | hk <;> rcases hkind with hk' | hk' <;> rw [hk] at hk' <;> cases hk'
  · rw [hsyn] at hs; cases hs
  · rw [hsyn] at hs; cases hs
  · rw [mark_opened hpar]; simp
  · rw [mark_put, mark_opened hpar]; simp

/-- After an accepted frame, a mark is the old one, or the ID of a SYN of the same parity. -/
theorem step_mark_witness {remote : Bool} {session after : Session} {frame : Frame}
    (h : step remote session frame = .ok after) (x : UInt32) :
    after.mark x = session.mark x ∨ ((frame.kind = .data ∨ frame.kind = .windowUpdate) ∧
      frame.hasFlag syn = true ∧ frame.streamId = after.mark x ∧
      frame.streamId.toNat % 2 = x.toNat % 2) := by
  obtain ⟨hc, hcase⟩ := step_spec h
  rcases hcase with ⟨_, hl, hr, _⟩ | ⟨s, s', _, _, _, _, _, rfl⟩ |
      ⟨s', hkind, _, _, hsyn, hpar, _, _, ⟨_, _, rfl⟩ | ⟨_, rfl⟩⟩
  · left; simp [Session.mark, Session.ownsId, hc, hl, hr]
  · left; exact mark_put ..
  all_goals
    try rw [mark_put]
    rw [mark_opened hpar]
    split
    · rename_i ho
      exact Or.inr ⟨hkind, hsyn, rfl, ((ownsId_eq_iff _ _ _).1 ho).symm⟩
    · exact Or.inl rfl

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

/-- A property that every accepted frame keeps holds after a run of accepted frames. -/
theorem run_induct (P : Session → Prop)
    (hstep : ∀ remote session after frame, step remote session frame = .ok after →
      P session → P after) (events : List (Bool × Frame)) :
    ∀ {session after : Session}, run session events = .ok after → P session → P after := by
  induction events with
  | nil =>
    intro session after h hp
    rw [run_nil] at h
    cases h
    exact hp
  | cons e t ih =>
    intro session after h hp
    obtain ⟨s1, hs1, ht⟩ := run_cons h
    exact ih ht (hstep _ _ _ _ hs1 hp)

/-- A run of accepted frames keeps the side of the session. -/
theorem run_isClient (events : List (Bool × Frame)) :
    ∀ {session after : Session}, run session events = .ok after →
    after.isClient = session.isClient := by
  intro session after h
  exact (run_induct (fun s => s.isClient = session.isClient)
    (fun _ _ _ _ hs hp => (step_maxes hs).1.trans hp) events h rfl)

/-- Along accepted frames, the highest IDs that each side opened never decrease. -/
theorem run_marks_mono (events : List (Bool × Frame)) :
    ∀ {session after : Session}, run session events = .ok after →
    session.localMax ≤ after.localMax ∧ session.remoteMax ≤ after.remoteMax := by
  intro session after h
  exact run_induct (fun s => session.localMax ≤ s.localMax ∧ session.remoteMax ≤ s.remoteMax)
    (fun _ _ _ _ hs hp => ⟨UInt32.le_trans hp.1 (step_maxes hs).2.1,
      UInt32.le_trans hp.2 (step_maxes hs).2.2⟩) events h
    ⟨UInt32.le_refl _, UInt32.le_refl _⟩

/-- Along accepted frames, the mark of every ID never decreases. -/
theorem run_mark (events : List (Bool × Frame)) :
    ∀ {session after : Session}, run session events = .ok after →
    ∀ x, session.mark x ≤ after.mark x := by
  intro session after h x
  exact run_induct (fun s => session.mark x ≤ s.mark x)
    (fun _ _ _ _ hs hp => UInt32.le_trans hp (step_mark hs x)) events h (UInt32.le_refl _)

/-- A run of accepted frames keeps every stream of the table open, with an ID up to its mark. -/
theorem run_tableOpen (events : List (Bool × Frame)) :
    ∀ {session after : Session}, run session events = .ok after →
    TableOpen session → TableOpen after :=
  run_induct TableOpen (fun _ _ _ _ hs hp => step_open hs hp) events

/-- A run of accepted frames keeps the nonzero IDs and the opener of every stream. -/
theorem run_parity_aux (events : List (Bool × Frame)) :
    ∀ {session after : Session}, run session events = .ok after →
    (∀ id s, session.find? id = some s → id ≠ 0 ∧ s.localOpened = session.ownsId id) →
    ∀ id s, after.find? id = some s → id ≠ 0 ∧ s.localOpened = after.ownsId id :=
  run_induct _ (fun _ _ _ _ hs hp => step_parity hs hp) events

/-- A run of accepted frames keeps the backlog counted. -/
theorem run_counted (events : List (Bool × Frame)) :
    ∀ {session after : Session}, run session events = .ok after →
    session.Counted → after.Counted :=
  run_induct _ (fun _ _ _ _ hs hp => step_counted hs hp) events

/-- A run of accepted frames keeps every closed stream closed. -/
theorem run_isClosedId (events : List (Bool × Frame)) {id : UInt32} :
    ∀ {session after : Session}, run session events = .ok after →
    session.isClosedId id = true → after.isClosedId id = true :=
  run_induct _ (fun _ _ _ _ hs hp => step_isClosedId hs hp) events

/-- The table of a new session has no stream. -/
theorem find?_empty (isClient : Bool) (id : UInt32) :
    ({ isClient } : Session).find? id = none := by
  simp [Session.find?]

/-- A new session has every stream of its table open, since it has none. -/
theorem tableOpen_empty (isClient : Bool) : TableOpen { isClient } := by
  intro id s hs
  rw [find?_empty] at hs
  cases hs

/-- A new session counts its backlog. -/
theorem counted_empty (isClient : Bool) : ({ isClient } : Session).Counted := rfl

/-- A new session has no closed stream. -/
theorem isClosedId_empty (isClient : Bool) (id : UInt32) :
    ({ isClient } : Session).isClosedId id = false := by
  cases hc : ({ isClient } : Session).isClosedId id
  · rfl
  · obtain ⟨hz, _, hle⟩ := isClosedId_eq_true.1 hc
    have h0 : ({ isClient } : Session).mark id = 0 := by
      unfold Session.mark; split <;> rfl
    rw [h0, UInt32.le_iff_toNat_le] at hle
    exact absurd (UInt32.toNat_inj.1 (by simp at hle ⊢; omega)) hz

/-- After accepted frames from an empty session, every stream is unfinished.

Its ID is nonzero, and at most the highest ID that its opener has opened. -/
theorem run_open {isClient : Bool} {events : List (Bool × Frame)} {after : Session}
    (h : run { isClient } events = .ok after) :
    ∀ id s, after.find? id = some s → s.finished = false ∧ id ≠ 0 ∧ id ≤ after.mark id :=
  run_tableOpen events h (tableOpen_empty isClient)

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

/-- A Ping with SYN changes nothing, and gets a Ping with ACK, stream 0 and the same value. -/
theorem receive_ping (session : Session) (frame : Frame) (hkind : frame.kind = .ping)
    (hsyn : frame.hasFlag syn = true) :
    receive session frame = .ok (session,
      [{ kind := .ping, flags := ack, streamId := 0, length := frame.length,
         data := .empty }]) := by
  simp [receive, step, reply, hkind, hsyn]
  rfl

/-- A Data or Window Update frame on a stream. -/
def OnStream (id : UInt32) (frame : Frame) : Prop :=
  (frame.kind = .data ∨ frame.kind = .windowUpdate) ∧ frame.streamId = id

instance (id : UInt32) (frame : Frame) : Decidable (OnStream id frame) := by
  unfold OnStream; infer_instance

/-- The lengths of the Data frames that this side sends on a stream. -/
def sentData (id : UInt32) (events : List (Bool × Frame)) : Nat :=
  ((events.filter fun e => !e.1 && e.2.kind = .data && e.2.streamId = id).map
    (·.2.length.toNat)).sum

/-- The deltas of the Window Update frames that this side receives on a stream.

A Window Update with RST carries an error code, not a delta, so it is left out. -/
def receivedDeltas (id : UInt32) (events : List (Bool × Frame)) : Nat :=
  ((events.filter fun e =>
      e.1 && e.2.kind = .windowUpdate && e.2.streamId = id && !e.2.hasFlag rst).map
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
      (if e.1 = true ∧ e.2.kind = .windowUpdate ∧ e.2.streamId = id ∧ e.2.hasFlag rst = false
        then e.2.length.toNat else 0) + receivedDeltas id t := by
  obtain ⟨r, f⟩ := e
  unfold receivedDeltas
  cases r <;> by_cases hk : f.kind = .windowUpdate <;> by_cases hi : f.streamId = id <;>
    by_cases hr : f.hasFlag rst = true <;> simp [hk, hi, hr]

/-- Along accepted frames, the data sent plus the room left is bounded.

The bound is the room at the start plus the deltas received. -/
theorem run_window (events : List (Bool × Frame)) (id : UInt32) :
    ∀ {session after : Session}, run session events = .ok after → TableOpen session →
    sendRoom after id + sentData id events ≤ sendRoom session id + receivedDeltas id events := by
  induction events with
  | nil =>
    intro session after h _
    rw [run_nil] at h
    cases h
    simp [sentData, receivedDeltas]
  | cons e t ih =>
    intro session after h hinv
    obtain ⟨s1, hs1, ht⟩ := run_cons h
    have h1 := step_window hs1 hinv id
    have h2 := ih ht (step_open hs1 hinv)
    rw [sentData_cons, receivedDeltas_cons]
    omega

/-- After accepted frames from an empty session, the data sent on a stream is within its windows.

It is at most the first window plus the deltas of the Window Updates without RST received on it. -/
theorem send_window {isClient : Bool} {events : List (Bool × Frame)} {after : Session}
    (h : run { isClient } events = .ok after) (id : UInt32) :
    sentData id events ≤ initialWindow + receivedDeltas id events := by
  have h1 := run_window events id h (tableOpen_empty isClient)
  have h0 : sendRoom { isClient } id = initialWindow := by
    simp [sendRoom, find?_empty, isClosedId_empty]
  omega

/-- Along accepted frames from an empty session, a frame with RST on a stream leaves it closed. -/
theorem isClosedId_of_rst {isClient : Bool} {events : List (Bool × Frame)} {after : Session}
    (h : run { isClient } events = .ok after) {id : UInt32}
    (hex : ∃ e ∈ events, OnStream id e.2 ∧ e.2.hasFlag rst = true) :
    after.isClosedId id = true := by
  suffices ∀ (events : List (Bool × Frame)) (session : Session), run session events = .ok after →
      TableOpen session → (∃ e ∈ events, OnStream id e.2 ∧ e.2.hasFlag rst = true) →
      after.isClosedId id = true from this events _ h (tableOpen_empty isClient) hex
  intro events
  induction events with
  | nil => intro _ _ _ hex; simp at hex
  | cons e t ih =>
    intro session h hinv hex
    obtain ⟨s1, hs1, ht⟩ := run_cons h
    by_cases hf : OnStream id e.2 ∧ e.2.hasFlag rst = true
    · exact run_isClosedId t ht (step_rst hs1 hinv hf.1 hf.2)
    · refine ih s1 ht (step_open hs1 hinv) ?_
      obtain ⟨e', hm, hon, hr⟩ := hex
      rcases List.mem_cons.1 hm with rfl | hm
      · exact absurd ⟨hon, hr⟩ hf
      · exact ⟨e', hm, hon, hr⟩

/-- Along accepted frames, a FIN from one side on a stream closes it or its direction. -/
theorem run_fin (side : Bool) (events : List (Bool × Frame)) {id : UInt32} :
    ∀ {session after : Session}, run session events = .ok after → TableOpen session →
    (∃ f, (side, f) ∈ events ∧ OnStream id f ∧ f.hasFlag fin = true) →
    after.isClosedId id = true ∨ ∃ s, after.find? id = some s ∧ finFlag side s = true := by
  induction events with
  | nil => intro _ _ _ _ hex; simp at hex
  | cons e t ih =>
    intro session after h hinv hex
    obtain ⟨r, f⟩ := e
    obtain ⟨s1, hs1, ht⟩ := run_cons h
    obtain ⟨f', hm, hon, hf⟩ := hex
    by_cases hh : r = side ∧ f' = f
    · obtain ⟨rfl, rfl⟩ := hh
      have hstart := step_fin hs1 hinv hon hf
      exact run_induct (fun s => TableOpen s ∧ (s.isClosedId id = true ∨
          ∃ st, s.find? id = some st ∧ finFlag r st = true))
        (fun _ _ _ _ hs hp => ⟨step_open hs hp.1,
          step_flag_keep hs hp.1 (finFlag r) (fun hk => finFlag_mono r hk) hp.2⟩)
        t ht ⟨step_open hs1 hinv, hstart⟩ |>.2
    · refine ih ht (step_open hs1 hinv) ⟨f', ?_, hon, hf⟩
      rcases List.mem_cons.1 hm with h' | h'
      · simp only [Prod.mk.injEq] at h'
        exact absurd ⟨h'.1.symm, h'.2⟩ hh
      · exact h'

/-- Along accepted frames from an empty session, a stream with FIN from both sides is closed. -/
theorem isClosedId_of_fin {isClient : Bool} {events : List (Bool × Frame)} {after : Session}
    (h : run { isClient } events = .ok after) {id : UInt32}
    (hsent : ∃ f, (false, f) ∈ events ∧ OnStream id f ∧ f.hasFlag fin = true)
    (hrecv : ∃ f, (true, f) ∈ events ∧ OnStream id f ∧ f.hasFlag fin = true) :
    after.isClosedId id = true := by
  rcases run_fin false events h (tableOpen_empty isClient) hsent with hc | ⟨s, hs, hl⟩
  · exact hc
  rcases run_fin true events h (tableOpen_empty isClient) hrecv with hc | ⟨s2, hs2, hr⟩
  · exact hc
  rw [hs] at hs2
  cases hs2
  have hfin := (run_open h id s hs).1
  simp [finFlag] at hl hr
  simp [Stream.finished, hl, hr] at hfin

/-- Along accepted frames, a mark is the one at the start, or the ID of an accepted SYN.

That SYN has the parity of the ID of the mark. -/
theorem run_mark_witness (events : List (Bool × Frame)) (x : UInt32) :
    ∀ {session after : Session}, run session events = .ok after →
    after.mark x = session.mark x ∨ ∃ e ∈ events, (e.2.kind = .data ∨ e.2.kind = .windowUpdate) ∧
      e.2.hasFlag syn = true ∧ e.2.streamId = after.mark x ∧
      e.2.streamId.toNat % 2 = x.toNat % 2 := by
  induction events with
  | nil =>
    intro session after h
    rw [run_nil] at h
    cases h
    exact Or.inl rfl
  | cons e t ih =>
    intro session after h
    obtain ⟨s1, hs1, ht⟩ := run_cons h
    rcases ih ht with h1 | ⟨e', hm, he⟩
    · rcases step_mark_witness hs1 x with h2 | ⟨hk, hs, hid, hp⟩
      · exact Or.inl (h1.trans h2)
      · exact Or.inr ⟨e, List.mem_cons_self .., hk, hs, hid.trans h1.symm, hp⟩
    · exact Or.inr ⟨e', List.mem_cons_of_mem _ hm, he⟩

/-- Along accepted frames, every accepted SYN leaves the mark of its ID at least that ID. -/
theorem run_syn_mark (events : List (Bool × Frame)) :
    ∀ {session after : Session}, run session events = .ok after →
    ∀ e ∈ events, (e.2.kind = .data ∨ e.2.kind = .windowUpdate) → e.2.hasFlag syn = true →
      e.2.streamId ≤ after.mark e.2.streamId := by
  induction events with
  | nil => intro _ _ _ e he; simp at he
  | cons e t ih =>
    intro session after h e' he hk hs
    obtain ⟨s1, hs1, ht⟩ := run_cons h
    rcases List.mem_cons.1 he with rfl | he
    · exact UInt32.le_trans (step_syn_mark hs1 hk hs) (run_mark t ht _)
    · exact ih ht e' he hk hs

/-- After accepted frames from an empty session, the closed streams are exactly these.

Each has a nonzero ID out of the table, at most the ID of a SYN of its parity among the events. -/
theorem isClosedId_iff {isClient : Bool} {events : List (Bool × Frame)} {after : Session}
    (h : run { isClient } events = .ok after) (id : UInt32) :
    after.isClosedId id = true ↔ id ≠ 0 ∧ after.find? id = none ∧
      ∃ e ∈ events, (e.2.kind = .data ∨ e.2.kind = .windowUpdate) ∧ e.2.hasFlag syn = true ∧
        e.2.streamId.toNat % 2 = id.toNat % 2 ∧ id ≤ e.2.streamId := by
  constructor
  · intro hcl
    obtain ⟨hz, hn, hle⟩ := isClosedId_eq_true.1 hcl
    refine ⟨hz, hn, ?_⟩
    rcases run_mark_witness events id h with h0 | ⟨e, he, hk, hs, hid, hp⟩
    · have hm0 : ({ isClient } : Session).mark id = 0 := by
        unfold Session.mark; split <;> rfl
      rw [h0, hm0, UInt32.le_iff_toNat_le] at hle
      exact absurd (UInt32.toNat_inj.1 (by simp at hle ⊢; omega)) hz
    · exact ⟨e, he, hk, hs, hp, hid ▸ hle⟩
  · rintro ⟨hz, hn, e, he, hk, hs, hp, hle⟩
    refine isClosedId_eq_true.2 ⟨hz, hn, ?_⟩
    have h1 := run_syn_mark events h e he hk hs
    have hsame : after.mark e.2.streamId = after.mark id := by
      unfold Session.mark
      rw [(ownsId_eq_iff after _ _).2 hp]
    exact UInt32.le_trans hle (hsame ▸ h1)

/-- Along accepted frames, the backlog stays within its bound.

The backlog need not count the streams of the table at the start. -/
theorem run_backlog {session after : Session} {events : List (Bool × Frame)}
    (h : run session events = .ok after) (start : session.backlog ≤ maxAckBacklog) :
    after.backlog ≤ maxAckBacklog :=
  run_induct (fun s => s.backlog ≤ maxAckBacklog) (fun _ _ _ _ hs hp => step_backlog hs hp)
    events h start

/-- Along accepted frames from an empty session, the backlog stays at most 256. -/
theorem run_backlog_empty {isClient : Bool} {events : List (Bool × Frame)} {after : Session}
    (h : run { isClient } events = .ok after) : after.backlog ≤ maxAckBacklog :=
  run_backlog h (by simp [maxAckBacklog])

/-- After accepted frames from an empty session, the backlog counts the waiting streams. -/
theorem backlog_eq {isClient : Bool} {events : List (Bool × Frame)} {after : Session}
    (h : run { isClient } events = .ok after) :
    after.backlog = after.streams.toList.countP fun e => e.2.pending :=
  run_counted events h (counted_empty isClient)

/-- Two errors with one code come from one constructor. -/
theorem _root_.EthLib.Networking.Libp2p.Yamux.YamuxSessionError.code_injective
    (e₁ e₂ : YamuxSessionError) (h : e₁.code = e₂.code) : e₁.ctorIdx = e₂.ctorIdx := by
  code_injective YamuxSessionError.code

/-- A Data frame of the peer with FIN alone takes its data, then closes the peer's direction.

The stream is one that the peer opened, or that is acknowledged.

The data spends the window of the peer's direction, which it does not exceed.

The stream leaves the table when this side had closed its direction too. -/
theorem step_data_fin {session : Session} {frame : Frame} {s : Stream}
    (hk : frame.kind = .data) (hflags : frame.flags = fin) (hz : frame.streamId ≠ 0)
    (hs : session.find? frame.streamId = some s) (hacked : s.acked = true ∨ s.localOpened = false)
    (hopen : s.remoteClosed = false) (hlen : frame.length.toNat ≤ s.recvWindow) :
    step true session frame = .ok (session.put frame.streamId (some s)
      { s with recvWindow := s.recvWindow - frame.length.toNat, remoteClosed := true }) := by
  have hsyn : frame.hasFlag syn = false := by simp [Frame.hasFlag, hflags]; decide
  have hack : frame.hasFlag ack = false := by simp [Frame.hasFlag, hflags]; decide
  have hfin : frame.hasFlag fin = true := by simp [Frame.hasFlag, hflags]; decide
  have hrst : frame.hasFlag rst = false := by simp [Frame.hasFlag, hflags]; decide
  have hw : ¬ s.recvWindow < frame.length.toNat := Nat.not_lt.2 hlen
  rcases hacked with hacked | hacked <;>
    simp [step, hk, hz, hs, hsyn, Stream.apply, hack, hfin, hrst, hacked, hopen, hw, bind,
      Except.bind, pure, Except.pure]

/-- A Data frame of the peer with ACK and FIN alone, on a stream this side opened, is accepted. -/
theorem step_ack_fin
    -- The session, the frame and the stream `s` are any.
    {session : Session} {frame : Frame} {s : Stream}
    -- The frame is a Data frame.
    (hk : frame.kind = .data)
    -- Its flags are ACK and FIN alone.
    (hflags : frame.flags = ack ||| fin)
    -- Its ID is nonzero.
    (hz : frame.streamId ≠ 0)
    -- The table holds the stream `s` at that ID.
    (hs : session.find? frame.streamId = some s)
    -- This side opened the stream.
    (hlocal : s.localOpened = true)
    -- No ACK has arrived on the stream.
    (hacked : s.acked = false)
    -- This side has not received FIN on the stream.
    (hopen : s.remoteClosed = false)
    -- The data fits in the window that this side still accepts.
    (hlen : frame.length.toNat ≤ s.recvWindow) :
    -- The frame is accepted, and the stream leaves the table if this side had sent FIN too.
    step true session frame = .ok (session.put frame.streamId (some s)
      { s with
        -- The stream is acknowledged.
        acked := true
        -- The data spends the window that this side accepts.
        recvWindow := s.recvWindow - frame.length.toNat
        -- The direction of the peer is closed.
        remoteClosed := true }) := by
  have hsyn : frame.hasFlag syn = false := by simp [Frame.hasFlag, hflags]; decide
  have hack : frame.hasFlag ack = true := by simp [Frame.hasFlag, hflags]; decide
  have hfin : frame.hasFlag fin = true := by simp [Frame.hasFlag, hflags]; decide
  have hrst : frame.hasFlag rst = false := by simp [Frame.hasFlag, hflags]; decide
  have hw : ¬ s.recvWindow < frame.length.toNat := Nat.not_lt.2 hlen
  simp [step, hk, hz, hs, hsyn, Stream.apply, hack, hfin, hrst, hacked, hlocal, hopen, hw, bind,
    Except.bind, pure, Except.pure]

/-- A Data frame without flags from this side takes its length from the stream's send window.

The stream is one that this side opened, or that is acknowledged, and this side has not sent FIN.

The stream leaves the table if a side had reset it.

When the length exceeds the send window, the step fails with a window-exceeded error. -/
theorem step_send_data
    -- The session, the stream ID, the stream `s` and the outgoing frame are any.
    {session : Session} {id : UInt32} {s : Stream} {frame : Frame}
    -- The table holds `s` at `id`.
    (live : session.find? id = some s)
    -- The stream ID is nonzero.
    (nonzero : id ≠ 0)
    -- The stream is acknowledged, or this side opened it and may send before the ACK.
    (mayWrite : s.acked = true ∨ s.localOpened = true)
    -- This side has not closed its write direction.
    (openWrite : s.localClosed = false)
    -- The frame is a Data frame.
    (isData : frame.kind = .data)
    -- The frame carries no flags.
    (noFlags : frame.flags = 0)
    -- The frame addresses stream `id`.
    (onStream : frame.streamId = id) :
    -- The step deducts the frame's length when it fits the send window, else fails.
    step false session frame =
      if frame.length.toNat ≤ s.sendWindow then
        .ok (session.put id (some s)
          { s with sendWindow := s.sendWindow - frame.length.toNat })
      else .error (.windowExceeded id frame.length.toNat s.sendWindow) := by
  have notSyn : frame.hasFlag syn = false := by simp [Frame.hasFlag, noFlags]
  have notAck : frame.hasFlag ack = false := by simp [Frame.hasFlag, noFlags]
  have notFin : frame.hasFlag fin = false := by simp [Frame.hasFlag, noFlags]
  have notRst : frame.hasFlag rst = false := by simp [Frame.hasFlag, noFlags]
  by_cases enough : frame.length.toNat ≤ s.sendWindow
  · rcases mayWrite with mayWrite | mayWrite <;>
      simp [step, Stream.apply, live, nonzero, mayWrite, openWrite, isData, onStream, notSyn,
        notAck, notFin, notRst, enough, Nat.not_lt.mpr enough, bind, Except.bind, pure,
        Except.pure]
  · have beyond : s.sendWindow < frame.length.toNat := by omega
    rcases mayWrite with mayWrite | mayWrite <;>
      simp [step, Stream.apply, live, nonzero, mayWrite, openWrite, isData, onStream, notSyn,
        notAck, notRst, enough, beyond, bind, Except.bind, pure, Except.pure, throw, throwThe,
        MonadExceptOf.throw]

/-- Both outcomes of Data frames without flags that this side sends on one stream. -/
private theorem run_send_data_outcomes
    -- The session, the stream ID, the stream `s` and the outgoing frames are any.
    {session : Session} {id : UInt32} {s : Stream} {frames : List Frame}
    -- The table holds `s` at `id`.
    (live : session.find? id = some s)
    -- The stream ID is nonzero.
    (nonzero : id ≠ 0)
    -- The stream is acknowledged, or this side opened it and may send before the ACK.
    (mayWrite : s.acked = true ∨ s.localOpened = true)
    -- This side has not closed its write direction.
    (openWrite : s.localClosed = false)
    -- No side has reset the stream, so it stays in the table.
    (unfinished : s.finished = false)
    -- Every frame is a Data frame without flags on stream `id`.
    (plain : ∀ f ∈ frames, f.kind = .data ∧ f.flags = 0 ∧ f.streamId = id) :
    -- If the total length fits in the send window, the run succeeds.
    ((frames.map (·.length.toNat)).sum ≤ s.sendWindow →
      ∃ final, run session (frames.map (false, ·)) = .ok final ∧
        -- Stream `id` keeps the send window minus the total length.
        final.find? id = some { s with
          sendWindow := s.sendWindow - (frames.map (·.length.toNat)).sum } ∧
        -- Every other stream entry is unchanged.
        (∀ other, other ≠ id → final.find? other = session.find? other) ∧
        -- The side, the backlog, the two high marks and the Go Away mark are unchanged.
        final.isClient = session.isClient ∧ final.backlog = session.backlog ∧
        final.localMax = session.localMax ∧ final.remoteMax = session.remoteMax ∧
        final.goneAway = session.goneAway) ∧
    -- If the total length exceeds the send window, the run fails on a frame `f`.
    (s.sendWindow < (frames.map (·.length.toNat)).sum →
      ∃ before f after, frames = before ++ f :: after ∧
        -- The frames before `f` fit in the send window.
        (before.map (·.length.toNat)).sum ≤ s.sendWindow ∧
        -- The frame `f` is longer than the window that they leave.
        s.sendWindow - (before.map (·.length.toNat)).sum < f.length.toNat ∧
        -- The error names the stream, the length of `f` and that window.
        run session (frames.map (false, ·)) = .error (.windowExceeded id f.length.toNat
          (s.sendWindow - (before.map (·.length.toNat)).sum))) := by
  induction frames generalizing session s with
  | nil =>
    refine ⟨fun _ => ⟨session, rfl, by simpa using live, fun _ _ => rfl, rfl, rfl, rfl, rfl,
      rfl⟩, fun beyond => ?_⟩
    simp at beyond
  | cons head tail ih =>
    obtain ⟨isData, noFlags, onStream⟩ := plain head (by simp)
    have tailPlain : ∀ f ∈ tail, f.kind = .data ∧ f.flags = 0 ∧ f.streamId = id :=
      fun f hf => plain f (List.mem_cons_of_mem _ hf)
    have stepHead := step_send_data live nonzero mayWrite openWrite isData noFlags onStream
    simp only [List.map_cons, List.sum_cons]
    by_cases enough : head.length.toNat ≤ s.sendWindow
    · let remaining := { s with sendWindow := s.sendWindow - head.length.toNat }
      let intermediate := session.put id (some s) remaining
      have stillLive : intermediate.find? id = some remaining := by
        rw [find?_put_self, show remaining.finished = s.finished from rfl, unfinished]
        rfl
      have stillOther (other : UInt32) (ne : other ≠ id) :
          intermediate.find? other = session.find? other :=
        find?_put_of_ne session (some s) remaining ne
      -- The stream waits for no answer, so the backlog does not move.
      have notPending : s.pending = false := by
        rcases mayWrite with mayWrite | mayWrite <;> simp [Stream.pending, mayWrite]
      have counters : intermediate.isClient = session.isClient ∧
          intermediate.backlog = session.backlog ∧
          intermediate.localMax = session.localMax ∧
          intermediate.remoteMax = session.remoteMax ∧
          intermediate.goneAway = session.goneAway := by
        have : remaining.pending = false := notPending
        have : remaining.finished = false := unfinished
        simp_all [intermediate, Session.put]
      obtain ⟨fits, exceeds⟩ := ih stillLive mayWrite openWrite unfinished tailPlain
      have go :
          run session ((false, head) :: tail.map (false, ·)) =
            run intermediate (tail.map (false, ·)) := by
        simp [run, List.foldlM_cons, stepHead, enough, intermediate, remaining, bind, Except.bind]
      rw [go]
      constructor
      · intro total
        obtain ⟨final, ran, result, others, isClient, backlog, localMax, remoteMax, goneAway⟩ :=
          fits (by dsimp [remaining]; omega)
        have subtract :
            s.sendWindow - (head.length.toNat + (tail.map (·.length.toNat)).sum) =
              remaining.sendWindow - (tail.map (·.length.toNat)).sum := by
          dsimp [remaining]
          omega
        exact ⟨final, ran, by simpa [remaining, subtract] using result,
          fun other ne => (others other ne).trans (stillOther other ne),
          isClient.trans counters.1, backlog.trans counters.2.1, localMax.trans counters.2.2.1,
          remoteMax.trans counters.2.2.2.1, goneAway.trans counters.2.2.2.2⟩
      · intro total
        obtain ⟨before, f, after, split, fit, over, failed⟩ :=
          exceeds (by dsimp [remaining]; omega)
        have left : remaining.sendWindow - (before.map (·.length.toNat)).sum =
            s.sendWindow - (head.length.toNat + (before.map (·.length.toNat)).sum) := by
          dsimp [remaining]
          omega
        refine ⟨head :: before, f, after, by simp [split], ?_, ?_, ?_⟩
        · simp only [List.map_cons, List.sum_cons]
          dsimp [remaining] at fit
          omega
        · simp only [List.map_cons, List.sum_cons]
          omega
        · simpa only [List.map_cons, List.sum_cons, left] using failed
    · refine ⟨fun total => absurd (by omega) enough, fun _ => ?_⟩
      refine ⟨[], head, tail, rfl, by simp, by simpa using Nat.lt_of_not_le enough, ?_⟩
      simp [run, List.foldlM_cons, stepHead, enough, bind, Except.bind]

/-- Data frames without flags that this side sends on one stream spend their total from its window.

When their total length fits, the run succeeds and keeps the rest of the session. -/
theorem run_send_data_ok
    -- The session, the stream ID, the stream `s` and the outgoing frames are any.
    {session : Session} {id : UInt32} {s : Stream} {frames : List Frame}
    -- The table holds `s` at `id`.
    (live : session.find? id = some s)
    -- The stream ID is nonzero.
    (nonzero : id ≠ 0)
    -- The stream is acknowledged, or this side opened it and may send before the ACK.
    (mayWrite : s.acked = true ∨ s.localOpened = true)
    -- This side has not closed its write direction.
    (openWrite : s.localClosed = false)
    -- No side has reset the stream, so it stays in the table.
    (unfinished : s.finished = false)
    -- Every frame is a Data frame without flags on stream `id`.
    (plain : ∀ f ∈ frames, f.kind = .data ∧ f.flags = 0 ∧ f.streamId = id)
    -- The total length fits in the send window.
    (fits : (frames.map (·.length.toNat)).sum ≤ s.sendWindow) :
    -- The run succeeds.
      ∃ final, run session (frames.map (false, ·)) = .ok final ∧
        -- Stream `id` keeps the send window minus the total length.
        final.find? id = some { s with
          sendWindow := s.sendWindow - (frames.map (·.length.toNat)).sum } ∧
        -- Every other stream entry is unchanged.
        (∀ other, other ≠ id → final.find? other = session.find? other) ∧
        -- The side, the backlog, the two high marks and the Go Away mark are unchanged.
        final.isClient = session.isClient ∧ final.backlog = session.backlog ∧
        final.localMax = session.localMax ∧ final.remoteMax = session.remoteMax ∧
        final.goneAway = session.goneAway :=
  (run_send_data_outcomes live nonzero mayWrite openWrite unfinished plain).1 fits

/-- Data frames without flags that this side sends on one stream, past its window, fail.

The run fails on the first frame longer than the window left before it. -/
theorem run_send_data_error
    -- The session, the stream ID, the stream `s` and the outgoing frames are any.
    {session : Session} {id : UInt32} {s : Stream} {frames : List Frame}
    -- The table holds `s` at `id`.
    (live : session.find? id = some s)
    -- The stream ID is nonzero.
    (nonzero : id ≠ 0)
    -- The stream is acknowledged, or this side opened it and may send before the ACK.
    (mayWrite : s.acked = true ∨ s.localOpened = true)
    -- This side has not closed its write direction.
    (openWrite : s.localClosed = false)
    -- No side has reset the stream, so it stays in the table.
    (unfinished : s.finished = false)
    -- Every frame is a Data frame without flags on stream `id`.
    (plain : ∀ f ∈ frames, f.kind = .data ∧ f.flags = 0 ∧ f.streamId = id)
    -- The total length exceeds the send window.
    (exceeds : s.sendWindow < (frames.map (·.length.toNat)).sum) :
    -- The run fails on a frame `f`.
      ∃ before f after, frames = before ++ f :: after ∧
        -- The frames before `f` fit in the send window.
        (before.map (·.length.toNat)).sum ≤ s.sendWindow ∧
        -- The frame `f` is longer than the window that they leave.
        s.sendWindow - (before.map (·.length.toNat)).sum < f.length.toNat ∧
        -- The error names the stream, the length of `f` and that window.
        run session (frames.map (false, ·)) = .error (.windowExceeded id f.length.toNat
          (s.sendWindow - (before.map (·.length.toNat)).sum)) :=
  (run_send_data_outcomes live nonzero mayWrite openWrite unfinished plain).2 exceeds

/-- The local events of one side in a joint two-sided log of `(side, received, frame)` entries. -/
def sideEvents (side : Bool) (log : List (Bool × Bool × Frame)) : List (Bool × Frame) :=
  (log.filter fun entry => entry.1 == side).map Prod.snd

/-- The frames received (`true`) or sent (`false`) among the events of one side. -/
def eventFrames (received : Bool) (events : List (Bool × Frame)) : List Frame :=
  (events.filter fun event => event.1 == received).map Prod.snd

/-- The frames sent (`false`) or received (`true`) by one side in a joint log. -/
def sideFrames (received side : Bool) (log : List (Bool × Bool × Frame)) : List Frame :=
  eventFrames received (sideEvents side log)

/-- The sum of the length fields of the frames of one kind in a list.

It counts bytes for Data, and the window increase for Window Update. -/
def kindBytes (kind : Kind) (frames : List Frame) : Nat :=
  (frames.map fun frame => if frame.kind = kind then frame.length.toNat else 0).sum

/-- The frames written by one side that its peer has not yet received.

It drops as many frames as the peer received, so it means this only on a causal log. -/
def inFlight (side : Bool) (log : List (Bool × Bool × Frame)) : List Frame :=
  (sideFrames false side log).drop (sideFrames true (!side) log).length

/-- The send window left for one side after the Window Updates it received and the data it sent.

The subtraction stops at zero, so it is exact only when the side stayed within its window. -/
def remainingSendWindow (window : Bool → Nat) (side : Bool)
    (log : List (Bool × Bool × Frame)) : Nat :=
  window side + kindBytes .windowUpdate (sideFrames true side log) -
    kindBytes .data (sideFrames false side log)

/-- At every prefix of a joint log, each side receives a prefix of its peer's writes. -/
def CausalLog (log : List (Bool × Bool × Frame)) : Prop :=
  ∀ prefixLog, prefixLog <+: log →
    ∀ side, sideFrames true side prefixLog <+: sideFrames false (!side) prefixLog

/-- At every prefix of a joint log, each side's sent data fits its window plus received updates. -/
def WithinSendWindow (window : Bool → Nat) (log : List (Bool × Bool × Frame)) : Prop :=
  ∀ prefixLog, prefixLog <+: log → ∀ side,
    kindBytes .data (sideFrames false side prefixLog) ≤
      window side + kindBytes .windowUpdate (sideFrames true side prefixLog)

-- The window at `false` is the send window, and the one at `true` the receive window.
private def openStream (localOpened : Bool) (windows : Bool → Nat) : Stream :=
  { localOpened := localOpened
    acked := true
    sendWindow := windows false
    recvWindow := windows true }

private def traceDebit (dir : Bool) (events : List (Bool × Frame)) : Nat :=
  kindBytes .data (eventFrames dir events)

private def traceGrant (dir : Bool) (events : List (Bool × Frame)) : Nat :=
  kindBytes .windowUpdate (eventFrames (!dir) events)

private def traceFits (windows : Bool → Nat) (events : List (Bool × Frame)) : Prop :=
  ∀ dir, traceDebit dir events ≤ windows dir + traceGrant dir events

private def traceSafe (windows : Bool → Nat) (events : List (Bool × Frame)) : Prop :=
  ∀ prefixEvents, prefixEvents <+: events → traceFits windows prefixEvents

private def traceWindows (windows : Bool → Nat) (events : List (Bool × Frame)) : Bool → Nat :=
  fun dir => windows dir + traceGrant dir events - traceDebit dir events

private theorem eventFrames_append (received : Bool) (left right : List (Bool × Frame)) :
    eventFrames received (left ++ right) =
      eventFrames received left ++ eventFrames received right := by
  simp [eventFrames]

private theorem kindBytes_append (kind : Kind) (left right : List Frame) :
    kindBytes kind (left ++ right) = kindBytes kind left + kindBytes kind right := by
  simp [kindBytes]

private theorem traceDebit_cons (dir : Bool) (event : Bool × Frame)
    (events : List (Bool × Frame)) :
    traceDebit dir (event :: events) = traceDebit dir [event] + traceDebit dir events := by
  change traceDebit dir ([event] ++ events) = _
  rw [traceDebit, eventFrames_append, kindBytes_append]
  rfl

private theorem traceGrant_cons (dir : Bool) (event : Bool × Frame)
    (events : List (Bool × Frame)) :
    traceGrant dir (event :: events) = traceGrant dir [event] + traceGrant dir events := by
  change traceGrant dir ([event] ++ events) = _
  rw [traceGrant, eventFrames_append, kindBytes_append]
  rfl

private theorem traceWindows_cons {windows : Bool → Nat} {event : Bool × Frame}
    (fits : traceFits windows [event]) (events : List (Bool × Frame)) :
    traceWindows windows (event :: events) =
      traceWindows (traceWindows windows [event]) events := by
  funext dir
  have hdir := fits dir
  unfold traceWindows
  rw [traceDebit_cons, traceGrant_cons]
  omega

private theorem traceSafe_cons (windows : Bool → Nat) (event : Bool × Frame)
    (events : List (Bool × Frame)) :
    traceSafe windows (event :: events) ↔
      traceFits windows [event] ∧ traceSafe (traceWindows windows [event]) events := by
  have shift (fits : traceFits windows [event]) (prefixEvents : List (Bool × Frame)) :
      traceFits windows (event :: prefixEvents) ↔
        traceFits (traceWindows windows [event]) prefixEvents := by
    apply forall_congr'
    intro dir
    have hdir := fits dir
    unfold traceWindows
    rw [traceDebit_cons, traceGrant_cons]
    omega
  constructor
  · intro ok
    have headFits : traceFits windows [event] := ok [event] ⟨events, rfl⟩
    refine ⟨headFits, ?_⟩
    rintro prefixEvents ⟨tail, rfl⟩
    exact (shift headFits prefixEvents).mp (ok (event :: prefixEvents) ⟨tail, rfl⟩)
  · rintro ⟨headFits, tailSafe⟩ prefixEvents ⟨tail, eq⟩
    cases prefixEvents with
    | nil => simp [traceFits, traceDebit, traceGrant, eventFrames, kindBytes]
    | cons head rest =>
      obtain ⟨rfl, rfl⟩ := List.cons.inj eq
      exact (shift headFits rest).mpr (tailSafe rest ⟨tail, rfl⟩)

private theorem step_plainFlow {id : UInt32} (nonzero : id ≠ 0) {session : Session}
    {localOpened : Bool} {windows : Bool → Nat}
    -- The stream is open and acknowledged with the given windows.
    (live : session.find? id = some (openStream localOpened windows))
    -- The event carries a plain Data or Window Update frame on stream `id`.
    {event : Bool × Frame} (plain : OnStream id event.2 ∧ event.2.flags = 0) :
    -- The step succeeds exactly when the frame fits, updating the windows.
    match step event.1 session event.2 with
    | .ok next => traceFits windows [event] ∧
        next.find? id = some (openStream localOpened (traceWindows windows [event]))
    | .error _ => ¬ traceFits windows [event] := by
  obtain ⟨received, frame⟩ := event
  change OnStream id frame ∧ frame.flags = 0 at plain
  obtain ⟨⟨isData | isUpdate, sameId⟩, noFlags⟩ := plain
  · by_cases over : windows received < frame.length.toNat <;> cases received <;>
      simp [step, Stream.apply, isData, sameId, noFlags, Frame.hasFlag, live, nonzero,
        openStream, bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw,
        traceFits, traceWindows, traceDebit, traceGrant, eventFrames, kindBytes,
        Bool.forall_bool, over, find?_put_self, Stream.finished] <;> omega
  · cases received <;>
      simp [step, Stream.apply, isUpdate, sameId, noFlags, Frame.hasFlag, live, nonzero,
        openStream, bind, Except.bind, pure, Except.pure, traceFits, traceWindows, traceDebit,
        traceGrant, eventFrames, kindBytes, find?_put_self, Stream.finished, Bool.forall_bool]

private theorem run_plainFlow {id : UInt32} (nonzero : id ≠ 0) {session : Session}
    {localOpened : Bool} {windows : Bool → Nat}
    -- The stream is open and acknowledged with the given windows.
    (live : session.find? id = some (openStream localOpened windows))
    -- The trace of local events is any.
    (events : List (Bool × Frame))
    -- Every event in the trace carries a plain Data or Window Update frame on stream `id`.
    (plain : ∀ event ∈ events, OnStream id event.2 ∧ event.2.flags = 0) :
    -- The run succeeds exactly when every prefix fits, updating the windows.
    match run session events with
    | .ok last => traceSafe windows events ∧
        last.find? id = some (openStream localOpened (traceWindows windows events))
    | .error _ => ¬ traceSafe windows events := by
  induction events generalizing session windows with
  | nil =>
    rw [run_nil]
    change traceSafe windows [] ∧
      session.find? id = some (openStream localOpened (traceWindows windows []))
    constructor
    · rintro prefixEvents ⟨tail, eq⟩
      have isNil := (List.append_eq_nil_iff.mp eq).1
      simp [isNil, traceFits, traceDebit, traceGrant, eventFrames, kindBytes]
    · have unchanged : traceWindows windows [] = windows := by
        funext dir
        simp [traceWindows, traceDebit, traceGrant, eventFrames, kindBytes]
      rwa [unchanged]
  | cons event rest ih =>
    have first := step_plainFlow nonzero live (plain event (by simp))
    have stepRun : run session (event :: rest) = (step event.1 session event.2 >>= fun next =>
        run next rest) := by
      cases event
      rfl
    rw [stepRun]
    cases hstep : step event.1 session event.2 with
    | error err =>
      rw [hstep] at first
      exact fun ok => first ((traceSafe_cons windows event rest).mp ok).1
    | ok next =>
      rw [hstep] at first
      obtain ⟨fits, nextLive⟩ := first
      have tailRes := ih nextLive (fun item hmem => plain item (List.mem_cons_of_mem _ hmem))
      simp only [bind, Except.bind]
      cases hrest : run next rest with
      | error err =>
        rw [hrest] at tailRes
        exact fun ok => tailRes ((traceSafe_cons windows event rest).mp ok).2
      | ok last =>
        rw [hrest] at tailRes
        exact ⟨(traceSafe_cons windows event rest).mpr ⟨fits, tailRes.1⟩,
          (traceWindows_cons fits rest).symm ▸ tailRes.2⟩

private theorem run_plainFlow_ok {id : UInt32} (nonzero : id ≠ 0) {session : Session}
    {localOpened : Bool} {windows : Bool → Nat}
    -- The stream is open and acknowledged with the given windows.
    (live : session.find? id = some (openStream localOpened windows))
    {events : List (Bool × Frame)}
    -- Every event in the trace carries a plain Data or Window Update frame on stream `id`.
    (plain : ∀ event ∈ events, OnStream id event.2 ∧ event.2.flags = 0)
    -- Every prefix of the trace fits its windows.
    (safe : traceSafe windows events) :
    -- The run succeeds and leaves the windows of the whole trace.
    ∃ last, run session events = .ok last ∧
      last.find? id = some (openStream localOpened (traceWindows windows events)) := by
  have outcome := run_plainFlow nonzero live events plain
  cases hrun : run session events with
  | error _ =>
    rw [hrun] at outcome
    exact False.elim (outcome safe)
  | ok last =>
    rw [hrun] at outcome
    exact ⟨last, rfl, outcome.2⟩

private theorem traceSafe_of_run_ok {id : UInt32} (nonzero : id ≠ 0) {session : Session}
    {localOpened : Bool} {windows : Bool → Nat}
    (live : session.find? id = some (openStream localOpened windows))
    {events : List (Bool × Frame)}
    (plain : ∀ event ∈ events, OnStream id event.2 ∧ event.2.flags = 0)
    {last : Session} (ok : run session events = .ok last) :
    traceSafe windows events := by
  have outcome := run_plainFlow nonzero live events plain
  rw [ok] at outcome
  exact outcome.1

private theorem kindBytes_mono {xs ys : List Frame} (pref : xs <+: ys) (kind : Kind) :
    kindBytes kind xs ≤ kindBytes kind ys := by
  obtain ⟨tail, rfl⟩ := pref
  rw [kindBytes_append]
  omega

private theorem kindBytes_perm {xs ys : List Frame} (perm : xs.Perm ys) (kind : Kind) :
    kindBytes kind xs = kindBytes kind ys :=
  (perm.map _).sum_nat

private theorem sideEvents_prefix {xs ys : List (Bool × Bool × Frame)} (pref : xs <+: ys)
    (side : Bool) : sideEvents side xs <+: sideEvents side ys :=
  (pref.filter _).map _

private theorem sideEvents_plain {id : UInt32} {log : List (Bool × Bool × Frame)}
    (plain : ∀ entry ∈ log, OnStream id entry.2.2 ∧ entry.2.2.flags = 0) (side : Bool) :
    ∀ event ∈ sideEvents side log, OnStream id event.2 ∧ event.2.flags = 0 := by
  intro event hmem
  obtain ⟨entry, hentry, rfl⟩ := List.mem_map.mp hmem
  exact plain entry (List.mem_filter.mp hentry).1

private theorem exists_prefix_sideEvents {side : Bool} {log : List (Bool × Bool × Frame)}
    {prefixEvents : List (Bool × Frame)} (pref : prefixEvents <+: sideEvents side log) :
    ∃ prefixLog, prefixLog <+: log ∧ sideEvents side prefixLog = prefixEvents := by
  obtain ⟨sideLog, sidePref, rfl⟩ := List.prefix_map_iff.mp pref
  obtain ⟨prefixLog, prefLog, rfl⟩ := List.prefix_filter_iff.mp sidePref
  exact ⟨prefixLog, prefLog, rfl⟩

-- One side's send window and its peer's, as its send (`false`) and receive (`true`) windows.
private def mirrorWindows (window : Bool → Nat) (side : Bool) : Bool → Nat :=
  fun dir => if dir then window (!side) else window side

private theorem local_traceSafe {log : List (Bool × Bool × Frame)} {window : Bool → Nat}
    (causal : CausalLog log) (within : WithinSendWindow window log) (side : Bool) :
    traceSafe (mirrorWindows window side) (sideEvents side log) := by
  intro prefixEvents pref dir
  obtain ⟨prefixLog, prefLog, rfl⟩ := exists_prefix_sideEvents pref
  cases dir with
  | false => exact within prefixLog prefLog side
  | true =>
    have dataLe := kindBytes_mono (causal prefixLog prefLog side) .data
    have grantLe := kindBytes_mono (causal prefixLog prefLog (!side)) .windowUpdate
    rw [Bool.not_not] at grantLe
    exact Nat.le_trans dataLe
      (Nat.le_trans (within prefixLog prefLog (!side)) (Nat.add_le_add_left grantLe _))

private theorem sideFrames_sent_split {log : List (Bool × Bool × Frame)} (causal : CausalLog log)
    (side : Bool) :
    sideFrames false side log = sideFrames true (!side) log ++ inFlight side log := by
  have pref := causal log List.prefix_rfl (!side)
  rw [Bool.not_not] at pref
  have takeEq := List.prefix_iff_eq_take.mp pref
  unfold inFlight
  conv => rhs; lhs; rw [takeEq]
  exact (List.take_append_drop _ _).symm

private theorem inFlight_plain {log : List (Bool × Bool × Frame)} {id : UInt32}
    (causal : CausalLog log) (plain : ∀ entry ∈ log, OnStream id entry.2.2 ∧ entry.2.2.flags = 0)
    (side : Bool) :
    ∀ frame ∈ inFlight side log, OnStream id frame ∧ frame.flags = 0 := by
  intro frame hmem
  have inSent : frame ∈ sideFrames false side log := by
    rw [sideFrames_sent_split causal]
    exact List.mem_append_right _ hmem
  obtain ⟨event, hevent, rfl⟩ := List.mem_map.mp inSent
  exact sideEvents_plain plain side event (List.mem_filter.mp hevent).1

private def activeWindows (window : Bool → Nat) (log : List (Bool × Bool × Frame))
    (side : Bool) : Bool → Nat :=
  fun dir => if dir then
    remainingSendWindow window (!side) log + kindBytes .data (inFlight (!side) log) +
      kindBytes .windowUpdate (inFlight side log)
  else
    remainingSendWindow window side log

private theorem traceWindows_eq_active {log : List (Bool × Bool × Frame)} {window : Bool → Nat}
    (causal : CausalLog log) (within : WithinSendWindow window log) (side : Bool) :
    traceWindows (mirrorWindows window side) (sideEvents side log) =
      activeWindows window log side := by
  funext dir
  cases dir with
  | false => rfl
  | true =>
    have peerWithin := within log List.prefix_rfl (!side)
    rw [sideFrames_sent_split causal (!side), Bool.not_not, kindBytes_append] at peerWithin
    change window (!side) + kindBytes .windowUpdate (sideFrames false side log) -
      kindBytes .data (sideFrames true side log) =
      window (!side) + kindBytes .windowUpdate (sideFrames true (!side) log) -
        kindBytes .data (sideFrames false (!side) log) +
        kindBytes .data (inFlight (!side) log) + kindBytes .windowUpdate (inFlight side log)
    rw [sideFrames_sent_split causal side, sideFrames_sent_split causal (!side), Bool.not_not,
      kindBytes_append, kindBytes_append]
    omega

private theorem eventFrames_receiveAll (frames : List Frame) :
    eventFrames false (frames.map (true, ·)) = [] ∧
      eventFrames true (frames.map (true, ·)) = frames := by
  induction frames with
  | nil => exact ⟨rfl, rfl⟩
  | cons frame rest ih =>
    change eventFrames false ((true, frame) :: rest.map (true, ·)) = [] ∧
      eventFrames true ((true, frame) :: rest.map (true, ·)) = frame :: rest
    exact ⟨ih.1, congrArg (List.cons frame) ih.2⟩

private theorem traceSafe_receiveAll {frames : List Frame} {windows : Bool → Nat}
    (fits : kindBytes .data frames ≤ windows true) :
    traceSafe windows (frames.map (true, ·)) := by
  intro prefixEvents pref dir
  have framePref : eventFrames dir prefixEvents <+: eventFrames dir (frames.map (true, ·)) :=
    (pref.filter _).map _
  have dataLe := kindBytes_mono framePref .data
  unfold traceDebit
  cases dir with
  | false =>
    rw [(eventFrames_receiveAll frames).1, show kindBytes .data [] = 0 from rfl] at dataLe
    omega
  | true =>
    rw [(eventFrames_receiveAll frames).2] at dataLe
    omega

private def settledWindow (window : Bool → Nat) (log : List (Bool × Bool × Frame))
    (side : Bool) : Nat :=
  remainingSendWindow window side log + kindBytes .windowUpdate (inFlight (!side) log)

private theorem traceWindows_drain {frames : List Frame} {log : List (Bool × Bool × Frame)}
    {side : Bool} (perm : frames.Perm (inFlight (!side) log)) (window : Bool → Nat) :
    traceWindows (activeWindows window log side) (frames.map (true, ·)) =
      mirrorWindows (settledWindow window log) side := by
  funext dir
  unfold traceWindows traceDebit traceGrant
  cases dir <;> simp [(eventFrames_receiveAll frames).1, (eventFrames_receiveAll frames).2,
    kindBytes_perm perm, activeWindows, settledWindow, mirrorWindows,
    show ∀ k, kindBytes k [] = 0 from fun _ => rfl]
  omega

/-- Both sides' runs of a causal joint log succeed exactly when each stays within its send window.

Each side starts with mirrored send and receive windows on one acknowledged stream. -/
theorem run_both_ok_iff {id : UInt32} {opener : Bool} {initial : Bool → Session}
    {window : Bool → Nat}
    {log : List (Bool × Bool × Frame)}
    -- The stream ID is nonzero.
    (nonzero : id ≠ 0)
    -- The side `opener` opened the acknowledged stream; each receive window is the peer's send one.
    (initialStreams : ∀ side, (initial side).find? id = some
      { localOpened := side == opener
        acked := true
        sendWindow := window side
        recvWindow := window (!side) })
    -- Every frame is a Data or Window Update frame without flags on stream `id`.
    (plainFrames : ∀ entry ∈ log, OnStream id entry.2.2 ∧ entry.2.2.flags = 0)
    -- At every prefix, each side has received only a prefix of what its peer wrote.
    (causal : CausalLog log) :
    -- Both runs succeed exactly when every writer stays within its send window at every prefix.
    (∀ side, ∃ last, run (initial side) (sideEvents side log) = .ok last) ↔
      WithinSendWindow window log := by
  have live : ∀ side, (initial side).find? id =
      some (openStream (side == opener) (mirrorWindows window side)) := initialStreams
  constructor
  · intro accepted prefixLog prefLog side
    obtain ⟨last, ok⟩ := accepted side
    have safe := traceSafe_of_run_ok nonzero (live side) (sideEvents_plain plainFrames side) ok
    exact safe _ (sideEvents_prefix prefLog side) false
  · intro within side
    obtain ⟨last, ok, _⟩ := run_plainFlow_ok nonzero (live side)
      (sideEvents_plain plainFrames side) (local_traceSafe causal within side)
    exact ⟨last, ok⟩

/-- When each side stays within its send window, the run of one side leaves exact windows.

Its send window is its first window plus the updates it received, minus the data it sent.

Its receive window is the peer's remaining send window plus the peer's in-flight Data.

It also counts the Window Updates that this side sent and the peer has not received. -/
theorem run_sideEvents_windows {id : UInt32} {opener : Bool} {initial : Bool → Session}
    {window : Bool → Nat}
    {log : List (Bool × Bool × Frame)}
    -- The stream ID is nonzero.
    (nonzero : id ≠ 0)
    -- The side `opener` opened the acknowledged stream; each receive window is the peer's send one.
    (initialStreams : ∀ side, (initial side).find? id = some
      { localOpened := side == opener
        acked := true
        sendWindow := window side
        recvWindow := window (!side) })
    -- Every frame is a Data or Window Update frame without flags on stream `id`.
    (plainFrames : ∀ entry ∈ log, OnStream id entry.2.2 ∧ entry.2.2.flags = 0)
    -- At every prefix, each side has received only a prefix of what its peer wrote.
    (causal : CausalLog log)
    -- Every writer stays within its send window at every prefix.
    (within : WithinSendWindow window log)
    -- The side whose run is inspected.
    (side : Bool) :
    -- That side's run succeeds and leaves exact send and receive windows.
    ∃ last, run (initial side) (sideEvents side log) = .ok last ∧
      last.find? id = some
        { localOpened := side == opener
          acked := true
          sendWindow := remainingSendWindow window side log
          recvWindow := remainingSendWindow window (!side) log +
            kindBytes .data (inFlight (!side) log) +
            kindBytes .windowUpdate (inFlight side log) } := by
  have live : (initial side).find? id =
      some (openStream (side == opener) (mirrorWindows window side)) := initialStreams side
  obtain ⟨last, ok, state⟩ := run_plainFlow_ok nonzero live
    (sideEvents_plain plainFrames side) (local_traceSafe causal within side)
  rw [traceWindows_eq_active causal within] at state
  exact ⟨last, ok, state⟩

/-- Receiving the peer's in-flight frames in any order succeeds.

The windows that it gives mirror the peer's, once the peer has drained in turn. -/
theorem run_drain_inFlight {id : UInt32} {opener : Bool} {initial : Bool → Session}
    {window : Bool → Nat}
    {log : List (Bool × Bool × Frame)} {last : Session} {frames : List Frame}
    -- The stream ID is nonzero.
    (nonzero : id ≠ 0)
    -- The side `opener` opened the acknowledged stream; each receive window is the peer's send one.
    (initialStreams : ∀ side, (initial side).find? id = some
      { localOpened := side == opener
        acked := true
        sendWindow := window side
        recvWindow := window (!side) })
    -- Every frame is a Data or Window Update frame without flags on stream `id`.
    (plainFrames : ∀ entry ∈ log, OnStream id entry.2.2 ∧ entry.2.2.flags = 0)
    -- At every prefix, each side has received only a prefix of what its peer wrote.
    (causal : CausalLog log)
    -- Every writer stays within its send window at every prefix.
    (within : WithinSendWindow window log)
    -- The side receiving its peer's in-flight frames.
    (side : Bool)
    -- That side has already run its local events of the joint log.
    (ran : run (initial side) (sideEvents side log) = .ok last)
    -- The frames to deliver are any permutation of the peer's in-flight writes.
    (perm : frames.Perm (inFlight (!side) log)) :
    -- It succeeds; the send window gains the in-flight updates, the receive one spends the Data.
    ∃ final, run last (frames.map (true, ·)) = .ok final ∧
      final.find? id = some
        { localOpened := side == opener
          acked := true
          sendWindow := remainingSendWindow window side log +
            kindBytes .windowUpdate (inFlight (!side) log)
          recvWindow := remainingSendWindow window (!side) log +
            kindBytes .windowUpdate (inFlight side log) } := by
  obtain ⟨last', ok', state⟩ :=
    run_sideEvents_windows nonzero initialStreams plainFrames causal within side
  rw [ran, Except.ok.injEq] at ok'
  subst ok'
  have plainIn : ∀ event ∈ frames.map (true, ·), OnStream id event.2 ∧ event.2.flags = 0 := by
    intro event hmem
    obtain ⟨frame, hframe, rfl⟩ := List.mem_map.mp hmem
    exact inFlight_plain causal plainFrames (!side) frame (perm.mem_iff.mp hframe)
  have fits : kindBytes .data frames ≤ activeWindows window log side true := by
    rw [kindBytes_perm perm]
    simp only [activeWindows, ↓reduceIte]
    omega
  obtain ⟨final, hfinal, hstate⟩ :=
    run_plainFlow_ok nonzero state plainIn (traceSafe_receiveAll fits)
  rw [traceWindows_drain perm] at hstate
  simp only [openStream, mirrorWindows, settledWindow, Bool.not_not] at hstate
  exact ⟨final, hfinal, hstate⟩

/-! ## Remote SYN bursts -/

/-- A remote zero-delta Window Update frame carrying only SYN for one stream ID. -/
def remoteSynEvent (id : UInt32) : Bool × Frame :=
  (true, { kind := .windowUpdate, flags := syn, streamId := id, length := 0, data := .empty })

/-- The session after one accepted remote zero-delta SYN frame. -/
private def nextRemoteSyn (session : Session) (id : UInt32) : Session :=
  if maxAckBacklog ≤ session.backlog then
    { session with remoteMax := id }
  else
    { session with
      remoteMax := id
      backlog := session.backlog + 1
      streams := session.streams.insert id { localOpened := false } }

/-- No stream entry sits above the remote high-water mark. -/
private def ClearedAboveRemoteMax (session : Session) : Prop :=
  ∀ id, session.remoteMax < id → session.find? id = none

/-- One remote zero-delta SYN frame succeeds iff the ID is fresh and remote-owned. -/
private theorem step_remoteSyn_iff (session : Session) (id : UInt32)
    (cleared : ClearedAboveRemoteMax session) (after : Session) :
    step true session (remoteSynEvent id).2 = .ok after ↔
      session.remoteMax < id ∧ session.ownsId id = false ∧ after = nextRemoteSyn session id := by
  by_cases zero : id = 0
  · subst id
    simp [remoteSynEvent, step, UInt32.lt_iff_toNat_lt, throw, throwThe, MonadExceptOf.throw,
      bind, Except.bind]
  cases old : session.find? id with
  | some _ =>
    have notAbove : ¬ session.remoteMax < id := fun hi => by rw [cleared id hi] at old; cases old
    simp [step, remoteSynEvent, zero, old, Frame.hasFlag, syn, notAbove, throw, throwThe,
      MonadExceptOf.throw, bind, Except.bind]
  | none =>
    cases own : session.ownsId id with
    | true =>
      simp [step, remoteSynEvent, zero, old, Frame.hasFlag, syn, own, throw, throwThe,
        MonadExceptOf.throw, bind, Except.bind]
    | false =>
      by_cases low : id ≤ session.remoteMax
      · simp [step, remoteSynEvent, zero, old, Frame.hasFlag, syn, own, Session.mark, low,
          UInt32.not_lt.mpr low, throw, throwThe, MonadExceptOf.throw, bind, Except.bind]
      · have hi : session.remoteMax < id := UInt32.not_le.mp low
        have f1 : (syn &&& ack) = 0 := by decide
        have f2 : (syn &&& rst) = 0 := by decide
        have f3 : (syn &&& fin) = 0 := by decide
        have f4 : syn ≠ 0 := by decide
        by_cases full : maxAckBacklog ≤ session.backlog <;>
          simp [step, remoteSynEvent, zero, old, Frame.hasFlag, own, Session.mark, low, hi,
            bind, Except.bind, pure, Except.pure, Stream.apply, f1, f2, f3, f4,
            Session.refuses, full, nextRemoteSyn, Session.put, Stream.pending, Stream.finished] <;>
          exact eq_comm

/-- Advancing by one remote zero-delta SYN keeps the invariant and updates backlog and table. -/
private theorem nextRemoteSyn_facts (session : Session) (id : UInt32)
    -- The new ID exceeds the remote high-water mark.
    (above : session.remoteMax < id)
    -- No stream entry sits above the remote high-water mark.
    (cleared : ClearedAboveRemoteMax session) :
    -- The invariant holds after the step, with updated mark, backlog, and stream table.
    ClearedAboveRemoteMax (nextRemoteSyn session id) ∧
    (nextRemoteSyn session id).remoteMax = id ∧
    (nextRemoteSyn session id).isClient = session.isClient ∧
    (nextRemoteSyn session id).backlog =
      session.backlog + min 1 (maxAckBacklog - session.backlog) ∧
    (∀ j, (nextRemoteSyn session id).find? j =
      if j = id ∧ session.backlog < maxAckBacklog then
        some { localOpened := false }
      else
        session.find? j) := by
  unfold nextRemoteSyn
  split
  · rename_i full
    refine ⟨fun j hj => cleared j (UInt32.lt_trans above hj), rfl, rfl, ?_, ?_⟩
    · dsimp; omega
    · intro j
      simp [Nat.not_lt.mpr full, Session.find?]
  · rename_i room
    have table (j : UInt32) :
        (session.streams.insert id { localOpened := false })[j]? =
          if j = id then some { localOpened := false } else session.find? j := by
      simp only [Std.TreeMap.getElem?_insert, Std.LawfulEqCmp.compare_eq_iff_eq]
      simp [Session.find?, eq_comm]
    refine ⟨?_, rfl, rfl, ?_, ?_⟩
    · intro j hj
      change id < j at hj
      unfold Session.find?
      rw [table, ite_eq_right (Ne.symm (UInt32.ne_of_lt hj)), cleared j (UInt32.lt_trans above hj)]
    · dsimp; omega
    · intro j
      simp [Nat.lt_of_not_ge room, Session.find?, table j]

/-- Running a non-empty remote SYN burst splits at its first frame. -/
private theorem run_remoteSyn_cons_iff (session after : Session) (id : UInt32)
    (ids : List UInt32) :
    run session ((id :: ids).map remoteSynEvent) = .ok after ↔
      ∃ mid, step true session (remoteSynEvent id).2 = .ok mid ∧
        run mid (ids.map remoteSynEvent) = .ok after := by
  rw [List.map_cons, run, List.foldlM_cons]
  change (step true session (remoteSynEvent id).2 >>= fun mid =>
    run mid (ids.map remoteSynEvent)) = .ok after ↔ _
  cases step true session (remoteSynEvent id).2 <;> simp [bind, Except.bind]

/-- A burst of remote zero-delta SYNs succeeds iff IDs rise past the mark and are peer-owned. -/
theorem run_remoteSyn_exists_ok_iff (session : Session) (ids : List UInt32)
    -- No stream entry sits above the initial remote high-water mark.
    (cleared : ∀ id, session.remoteMax < id → session.find? id = none) :
    -- The burst succeeds iff the IDs strictly increase past `remoteMax` and are peer-owned.
    (∃ after, run session (ids.map remoteSynEvent) = .ok after) ↔
      (session.remoteMax :: ids).Pairwise (· < ·) ∧ (∀ id ∈ ids, session.ownsId id = false) := by
  induction ids generalizing session with
  | nil => simp [run, pure, Except.pure]
  | cons id ids ih =>
    constructor
    · rintro ⟨after, ok⟩
      obtain ⟨mid, stepOk, restOk⟩ := (run_remoteSyn_cons_iff session after id ids).mp ok
      obtain ⟨above, peer, rfl⟩ := (step_remoteSyn_iff session id cleared mid).mp stepOk
      obtain ⟨clearedNext, mark, client, _⟩ := nextRemoteSyn_facts session id above cleared
      obtain ⟨ordered, parity⟩ := (ih _ clearedNext).mp ⟨after, restOk⟩
      rw [mark] at ordered
      refine ⟨List.pairwise_cons.mpr ⟨?_, ordered⟩, ?_⟩
      · intro j mem
        rcases List.mem_cons.mp mem with rfl | tail
        · exact above
        · exact UInt32.lt_trans above ((List.pairwise_cons.mp ordered).1 j tail)
      · simp only [Session.ownsId, client] at parity
        exact List.forall_mem_cons.mpr ⟨peer, parity⟩
    · rintro ⟨ordered, parity⟩
      obtain ⟨head, tail⟩ := List.pairwise_cons.mp ordered
      have above := head id List.mem_cons_self
      obtain ⟨clearedNext, mark, client, _⟩ := nextRemoteSyn_facts session id above cleared
      obtain ⟨peer, restParity⟩ := List.forall_mem_cons.mp parity
      obtain ⟨after, restOk⟩ := (ih _ clearedNext).mpr
        ⟨by rwa [mark], by simpa only [Session.ownsId, client] using restParity⟩
      exact ⟨after, (run_remoteSyn_cons_iff session after id ids).mpr
        ⟨_, (step_remoteSyn_iff session id cleared _).mpr ⟨above, peer, rfl⟩, restOk⟩⟩

/-- Backlog, high-water mark, and stream table after a successful remote SYN burst. -/
private theorem run_remoteSyn_facts (ids : List UInt32) (session after : Session)
    -- No stream entry sits above the initial remote high-water mark.
    (cleared : ClearedAboveRemoteMax session)
    -- The burst succeeds from `session` to `after`.
    (ok : run session (ids.map remoteSynEvent) = .ok after) :
    -- The backlog, remote high-water mark, and stream table match the admitted prefix.
    after.backlog = session.backlog + min ids.length (maxAckBacklog - session.backlog) ∧
    after.remoteMax = ids.getLast?.getD session.remoteMax ∧
    ∀ id, after.find? id =
      if id ∈ ids.take (maxAckBacklog - session.backlog) then
        some { localOpened := false }
      else
        session.find? id := by
  induction ids generalizing session with
  | nil =>
    change Except.ok session = (Except.ok after : Except YamuxSessionError Session) at ok
    cases ok
    simp
  | cons id ids ih =>
    obtain ⟨mid, stepOk, restOk⟩ := (run_remoteSyn_cons_iff session after id ids).mp ok
    obtain ⟨above, _, rfl⟩ := (step_remoteSyn_iff session id cleared mid).mp stepOk
    obtain ⟨clearedNext, mark, _, count, table⟩ := nextRemoteSyn_facts session id above cleared
    obtain ⟨backlogEq, lastEq, lookupEq⟩ := ih _ clearedNext restOk
    rw [count] at backlogEq lookupEq
    refine ⟨by rw [List.length_cons]; omega, ?_, ?_⟩
    · rw [lastEq, mark]
      cases ids <;> simp [List.getLast?_cons]
    · intro j
      rw [lookupEq, table]
      cases cap : maxAckBacklog - session.backlog with
      | zero =>
        have full : ¬ session.backlog < maxAckBacklog := by omega
        simp [full, cap]
      | succ n =>
        have room : session.backlog < maxAckBacklog := by omega
        have sub : maxAckBacklog - (session.backlog + min 1 (n + 1)) = n := by omega
        rw [sub, List.take_succ_cons]
        by_cases mem : j ∈ ids.take n <;> simp [room, mem]

/-- A successful remote zero-delta SYN burst fills the backlog up to the cap. -/
theorem run_remoteSyn_backlog {session after : Session} {ids : List UInt32}
    -- No stream entry sits above the initial remote high-water mark.
    (cleared : ∀ id, session.remoteMax < id → session.find? id = none)
    -- The burst succeeds from `session` to `after`.
    (ok : run session (ids.map remoteSynEvent) = .ok after) :
    -- The backlog grows by the burst length, capped at `maxAckBacklog`.
    after.backlog = session.backlog + min ids.length (maxAckBacklog - session.backlog) :=
  (run_remoteSyn_facts ids session after cleared ok).1

/-- A successful remote zero-delta SYN burst advances the high-water mark to the last ID. -/
theorem run_remoteSyn_remoteMax {session after : Session} {ids : List UInt32}
    -- No stream entry sits above the initial remote high-water mark.
    (cleared : ∀ id, session.remoteMax < id → session.find? id = none)
    -- The burst succeeds from `session` to `after`.
    (ok : run session (ids.map remoteSynEvent) = .ok after) :
    -- The remote high-water mark is the last ID in the burst, or the initial mark if empty.
    after.remoteMax = ids.getLast?.getD session.remoteMax :=
  (run_remoteSyn_facts ids session after cleared ok).2.1

/-- A successful remote zero-delta SYN burst admits only the prefix fitting in the backlog. -/
theorem run_remoteSyn_find? {session after : Session} {ids : List UInt32}
    -- No stream entry sits above the initial remote high-water mark.
    (cleared : ∀ id, session.remoteMax < id → session.find? id = none)
    -- The burst succeeds from `session` to `after`.
    (ok : run session (ids.map remoteSynEvent) = .ok after) (id : UInt32) :
    -- Only IDs within the available backlog capacity are added to the stream table.
    after.find? id =
      if id ∈ ids.take (maxAckBacklog - session.backlog) then
        some { localOpened := false }
      else
        session.find? id :=
  (run_remoteSyn_facts ids session after cleared ok).2.2 id

/-- A session with its remote high-water mark zeroed, for comparing all other fields. -/
private def stripRemoteMax (session : Session) : Session :=
  { session with remoteMax := 0 }

/-- Everything outside `remoteMax` depends only on the admitted prefix of the burst. -/
private theorem stripRemoteMax_of_run_remoteSyn (ids : List UInt32) (session after : Session)
    (cleared : ClearedAboveRemoteMax session)
    (ok : run session (ids.map remoteSynEvent) = .ok after) :
    stripRemoteMax after =
      stripRemoteMax
        ((ids.take (maxAckBacklog - session.backlog)).foldl nextRemoteSyn session) := by
  induction ids generalizing session with
  | nil =>
    change Except.ok session = (Except.ok after : Except YamuxSessionError Session) at ok
    cases ok
    simp
  | cons id ids ih =>
    obtain ⟨mid, stepOk, restOk⟩ := (run_remoteSyn_cons_iff session after id ids).mp ok
    obtain ⟨above, _, rfl⟩ := (step_remoteSyn_iff session id cleared mid).mp stepOk
    obtain ⟨clearedNext, _, _, count, _⟩ := nextRemoteSyn_facts session id above cleared
    rw [ih _ clearedNext restOk, count]
    cases cap : maxAckBacklog - session.backlog with
    | zero =>
      have full : maxAckBacklog ≤ session.backlog := by omega
      simp [nextRemoteSyn, full, stripRemoteMax, cap]
    | succ n =>
      have sub : maxAckBacklog - (session.backlog + min 1 (n + 1)) = n := by omega
      rw [sub, List.take_succ_cons, List.foldl_cons]

/-- The admitted prefix consists of exactly the IDs whose table entry changed. -/
private theorem mem_take_iff_find?_ne (ids : List UInt32) (session after : Session)
    (cleared : ClearedAboveRemoteMax session)
    (ok : run session (ids.map remoteSynEvent) = .ok after) (id : UInt32) :
    id ∈ ids.take (maxAckBacklog - session.backlog) ↔ after.find? id ≠ session.find? id := by
  rw [(run_remoteSyn_facts ids session after cleared ok).2.2 id]
  by_cases mem : id ∈ ids.take (maxAckBacklog - session.backlog)
  · have above := (List.pairwise_cons.mp
      ((run_remoteSyn_exists_ok_iff session ids cleared).mp ⟨after, ok⟩).1).1 id
      (List.mem_of_mem_take mem)
    simp [mem, cleared id above]
  · simp [mem]

/-- Two successful remote SYN bursts leave identical sessions iff prefixes and final marks agree. -/
theorem run_remoteSyn_eq_iff {session left right : Session} {first second : List UInt32}
    -- No stream entry sits above the initial remote high-water mark.
    (cleared : ∀ id, session.remoteMax < id → session.find? id = none)
    -- The first burst succeeds from `session` to `left`.
    (firstOk : run session (first.map remoteSynEvent) = .ok left)
    -- The second burst succeeds from `session` to `right`.
    (secondOk : run session (second.map remoteSynEvent) = .ok right) :
    -- The resulting sessions are equal iff both admitted prefixes and final marks match.
    left = right ↔
      first.take (maxAckBacklog - session.backlog) =
        second.take (maxAckBacklog - session.backlog) ∧
      first.getLast?.getD session.remoteMax = second.getLast?.getD session.remoteMax := by
  rw [← run_remoteSyn_remoteMax cleared firstOk, ← run_remoteSyn_remoteMax cleared secondOk]
  constructor
  · rintro rfl
    refine ⟨?_, rfl⟩
    have ordFirst := (List.pairwise_cons.mp
      ((run_remoteSyn_exists_ok_iff session first cleared).mp ⟨_, firstOk⟩).1).2.take
      (i := maxAckBacklog - session.backlog)
    have ordSecond := (List.pairwise_cons.mp
      ((run_remoteSyn_exists_ok_iff session second cleared).mp ⟨_, secondOk⟩).1).2.take
      (i := maxAckBacklog - session.backlog)
    refine List.Perm.eq_of_pairwise (fun _ _ _ _ h g => False.elim (UInt32.lt_asymm h g))
      ordFirst ordSecond ?_
    apply (List.perm_ext_iff_of_nodup (ordFirst.imp UInt32.ne_of_lt)
      (ordSecond.imp UInt32.ne_of_lt)).mpr
    intro id
    rw [mem_take_iff_find?_ne first session _ cleared firstOk,
      mem_take_iff_find?_ne second session _ cleared secondOk]
  · rintro ⟨prefixEq, markEq⟩
    have rest : stripRemoteMax left = stripRemoteMax right := by
      rw [stripRemoteMax_of_run_remoteSyn first session left cleared firstOk,
        stripRemoteMax_of_run_remoteSyn second session right cleared secondOk, prefixEq]
    cases left
    cases right
    simp [stripRemoteMax] at rest
    simp_all only

end EthLib.Networking.Proofs.Libp2p.YamuxSession
