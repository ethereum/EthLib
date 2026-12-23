module

public import EthLib.Networking.Proofs.Libp2p.MplexSession

/-!
# Proofs: ordered delivery and two-endpoint agreement for mplex

Source: libp2p mplex protocol specification.

When two endpoints start empty with pending suffixes, each suffix can be delivered in order.

Once both sides drain, their allocation cursors and stream tables agree under endpoint reflection.

Any two valid histories with the same sent and received frame sets leave the same cursors and table.
-/

@[expose] public section

namespace EthLib.Networking.Proofs.Libp2p.MplexSession

open EthLib.Networking.Libp2p.Mplex

/-- Frames transmitted (`remote = false`) or received (`remote = true`) in an event log. -/
def directionFrames (remote : Bool) (events : List (Bool × Frame)) : List Frame :=
  (events.filter fun e => e.1 == remote).map Prod.snd

/-- Swap local and remote flags of a stream state to view it from the peer's side. -/
def StreamState.swapSides (s : StreamState) : StreamState :=
  { localClosed := s.remoteClosed
    remoteClosed := s.localClosed
    localReset := s.remoteReset
    remoteReset := s.localReset }

private theorem directionFrames_append (remote : Bool) (a b : List (Bool × Frame)) :
    directionFrames remote (a ++ b) = directionFrames remote a ++ directionFrames remote b := by
  simp [directionFrames]

private theorem mem_directionFrames {remote : Bool} {events : List (Bool × Frame)} {f : Frame} :
    f ∈ directionFrames remote events ↔ (remote, f) ∈ events := by
  simp only [directionFrames, List.mem_map, List.mem_filter, beq_iff_eq]
  constructor
  · rintro ⟨⟨u, v⟩, ⟨hm, hu⟩, hv⟩
    change u = remote at hu
    change v = f at hv
    exact hu ▸ hv ▸ hm
  · intro h
    exact ⟨(remote, f), ⟨h, rfl⟩, rfl⟩

private theorem run_cut {a b : List (Bool × Frame)} {s t : Streams}
    (h : run s (a ++ b) = .ok t) : ∃ u, run s a = .ok u ∧ run u b = .ok t := by
  rw [run_append] at h
  cases h1 : run s a with
  | ok u => rw [h1] at h; exact ⟨u, rfl, h⟩
  | error _ => rw [h1] at h; cases h

private theorem run_single (s : Streams) (r : Bool) (f : Frame) :
    run s [(r, f)] = step r s f := by
  rw [run_cons]
  cases step r s f <;> rfl

private theorem run_snoc {events : List (Bool × Frame)} {r : Bool} {f : Frame} {s : Streams}
    (h : run {} (events ++ [(r, f)]) = .ok s) :
    ∃ t, run {} events = .ok t ∧ step r t f = .ok s := by
  obtain ⟨t, hleft, hright⟩ := run_cut h
  rw [run_single] at hright
  exact ⟨t, hleft, hright⟩

/-- Locate a sent frame in a mixed event log while retaining the preceding sends. -/
private theorem split_at_send {a : List (Bool × Frame)} {pre post : List Frame} {f : Frame}
    (h : directionFrames false a = pre ++ f :: post) :
    ∃ p t : List (Bool × Frame), a = p ++ (false, f) :: t ∧ directionFrames false p = pre := by
  induction a generalizing pre with
  | nil => simp [directionFrames] at h
  | cons e xs ih =>
    obtain ⟨r, g⟩ := e
    cases r with
    | true =>
      change directionFrames false xs = _ at h
      obtain ⟨p, t, hsplit, hp⟩ := ih h
      exact ⟨(true, g) :: p, t, congrArg (List.cons _) hsplit, hp⟩
    | false =>
      change g :: directionFrames false xs = _ at h
      cases pre with
      | nil =>
        have hg : g = f := (List.cons.inj h).1
        subst g
        exact ⟨[], xs, rfl, rfl⟩
      | cons x pre =>
        obtain ⟨rfl, hrest⟩ := List.cons.inj h
        obtain ⟨p, t, hsplit, hp⟩ := ih hrest
        exact ⟨(false, g) :: p, t, congrArg (List.cons _) hsplit, congrArg (List.cons _) hp⟩

private theorem snoc_induction {P : List (Bool × Frame) → Prop} (xs : List (Bool × Frame))
    (nil : P []) (snoc : ∀ l e, P l → P (l ++ [e])) : P xs := by
  suffices h : ∀ ys : List (Bool × Frame), P ys.reverse by
    simpa only [List.reverse_reverse] using h xs.reverse
  intro ys
  induction ys with
  | nil => exact nil
  | cons x t ih => rw [List.reverse_cons]; exact snoc _ _ ih

private theorem step_newStream_spec {s t : Streams} {r : Bool} {f : Frame}
    (hopen : f.flag = .newStream) (h : step r s f = .ok t) :
    s.next (!r) ≤ f.streamId ∧ t = s.start (f.streamId, !r) := by
  unfold step at h
  have hk : streamKey r f = (f.streamId, !r) := by
    cases r <;> simp [streamKey, hopen, Flag.initiator]
  simp only [hk, hopen] at h
  cases hlook : s.find? (f.streamId, !r) with
  | some _ => rw [hlook] at h; cases h
  | none =>
    rw [hlook] at h
    dsimp only at h
    split at h
    · cases h
    · next hle => exact ⟨Nat.le_of_not_gt hle, (Except.ok.inj h).symm⟩

private theorem step_next_eq_of_ne_newStream {s t : Streams} {r : Bool} {f : Frame}
    (hne : f.flag ≠ .newStream) (h : step r s f = .ok t) (o : Bool) :
    t.next o = s.next o := by
  unfold step at h
  generalize streamKey r f = k at h
  cases hf : f.flag
  · exact (hne hf).elim
  all_goals
    cases hlook : s.find? k <;> simp only [hf, hlook] at h <;>
      (try split at h) <;> (try split at h) <;>
      cases h <;> first | rfl | exact next_set _ _ _ _

private def Covered (xs : List (Bool × Frame)) (o : Bool) (i : Nat) : Prop :=
  ∃ f ∈ directionFrames (!o) xs, f.flag = .newStream ∧ i ≤ f.streamId

private theorem lt_next_step_iff {s t : Streams} {r : Bool} {f : Frame}
    (h : step r s f = .ok t) (o : Bool) (i : Nat) :
    i < t.next o ↔ i < s.next o ∨ (r = !o ∧ f.flag = .newStream ∧ i ≤ f.streamId) := by
  by_cases he : f.flag = .newStream
  · obtain ⟨hle, rfl⟩ := step_newStream_spec he h
    rw [next_start]
    by_cases ho : o = !r
    · subst o
      simp [he]
      omega
    · have hne : r ≠ !o := fun hr => ho (by rw [hr, Bool.not_not])
      simp [ho, hne]
  · simp [step_next_eq_of_ne_newStream he h, he]

private theorem lt_next_iff_covered {s : Streams} {xs : List (Bool × Frame)}
    (h : run {} xs = .ok s) (o : Bool) (i : Nat) :
    i < s.next o ↔ Covered xs o i := by
  induction xs using snoc_induction generalizing s with
  | nil =>
    have he : s = {} := (Except.ok.inj h).symm
    subst s
    cases o <;> simp [Covered, directionFrames, Streams.next]
  | snoc xs e ih =>
    obtain ⟨r, f⟩ := e
    obtain ⟨u, hold, hlast⟩ := run_snoc h
    rw [lt_next_step_iff hlast, ih hold]
    unfold Covered
    by_cases ho : r = !o
    · subst r
      rw [directionFrames_append]
      have hright : directionFrames (!o) [(!o, f)] = [f] := by simp [directionFrames]
      rw [hright]
      simp only [List.mem_append, List.mem_singleton]
      symm
      constructor
      · rintro ⟨g, hm, hval⟩
        rcases hm with hm | rfl
        · exact Or.inl ⟨g, hm, hval⟩
        · exact Or.inr ⟨True.intro, hval⟩
      · rintro (⟨g, hm, hval⟩ | ⟨_, hval⟩)
        · exact ⟨g, .inl hm, hval⟩
        · exact ⟨f, .inr rfl, hval⟩
    · rw [directionFrames_append]
      have hright : directionFrames (!o) [(r, f)] = [] := by simp [directionFrames, ho]
      simp [hright, ho]

private def atKey (k : StreamKey) (e : Bool × Frame) : Bool := streamKey e.1 e.2 == k
private def closeFlag (f : Flag) : Bool := f == .closeReceiver || f == .closeInitiator
private def resetFlag (f : Flag) : Bool := f == .resetReceiver || f == .resetInitiator

private structure Marks where
  made : Bool := false
  localFin : Bool := false
  remoteFin : Bool := false
  gone : Bool := false

private def eventMarks (r : Bool) (g : Flag) : Marks :=
  { made := g == .newStream
    localFin := !r && closeFlag g
    remoteFin := r && closeFlag g
    gone := resetFlag g }

private def tagMarks (k : StreamKey) (e : Bool × Frame) : Marks :=
  if atKey k e then eventMarks e.1 e.2.flag else {}

private def logMarks (k : StreamKey) (xs : List (Bool × Frame)) : Marks :=
  { made := xs.any fun e => (tagMarks k e).made
    localFin := xs.any fun e => (tagMarks k e).localFin
    remoteFin := xs.any fun e => (tagMarks k e).remoteFin
    gone := xs.any fun e => (tagMarks k e).gone }

private def Marks.join (a b : Marks) : Marks :=
  { made := a.made || b.made
    localFin := a.localFin || b.localFin
    remoteFin := a.remoteFin || b.remoteFin
    gone := a.gone || b.gone }

private def Marks.value (a : Marks) : Option StreamState :=
  if a.made && !a.gone && !(a.localFin && a.remoteFin) then
    some { localClosed := a.localFin, remoteClosed := a.remoteFin,
           localReset := false, remoteReset := false }
  else none

private theorem logMarks_snoc (xs : List (Bool × Frame)) (e : Bool × Frame) (k : StreamKey) :
    logMarks k (xs ++ [e]) = (logMarks k xs).join (tagMarks k e) := by
  simp [logMarks, Marks.join]

private theorem Marks.join_value_none {a b : Marks} (hv : a.value = none) (hn : b.made = false) :
    (a.join b).value = none := by
  cases ha : a.made with
  | false => simp [Marks.join, Marks.value, ha, hn]
  | true =>
    cases hg : a.gone with
    | true => simp [Marks.join, Marks.value, hg]
    | false =>
      have hboth : a.localFin = true ∧ a.remoteFin = true := by
        simpa [Marks.value, ha, hg] using hv
      simp [Marks.value, Marks.join, hboth.1, hboth.2]

private theorem Marks.of_value_some {a : Marks} {st : StreamState} (hv : a.value = some st) :
    a.made = true ∧ a.gone = false ∧
      st = { localClosed := a.localFin, remoteClosed := a.remoteFin,
             localReset := false, remoteReset := false } := by
  unfold Marks.value at hv
  split at hv
  · next hlive =>
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hlive
    exact ⟨hlive.1.1, hlive.1.2, (Option.some.inj hv).symm⟩
  · cases hv

private theorem Marks.join_empty (a : Marks) : a.join {} = a := by
  simp [Marks.join]

private theorem step_find?_none_eq_marks {s t : Streams} {r : Bool} {f : Frame} {a : Marks}
    (hne : f.flag ≠ .newStream) (hdead : a.value = none)
    (hlost : s.find? (streamKey r f) = none) (h : step r s f = .ok t) :
    t.find? (streamKey r f) = (a.join (eventMarks r f.flag)).value := by
  rw [Marks.join_value_none hdead (by simp [eventMarks, hne])]
  unfold step at h
  generalize streamKey r f = k at h hlost ⊢
  cases hf : f.flag <;> simp only [hf, hlost] at h <;>
    (try split at h) <;> (try split at h) <;> cases h <;>
    first | exact (hne hf).elim | exact hlost

private theorem step_find?_some_eq_marks {s t : Streams} {r : Bool} {f : Frame} {a : Marks}
    {st : StreamState} (hlive : a.value = some st)
    (hfound : s.find? (streamKey r f) = some st) (h : step r s f = .ok t) :
    t.find? (streamKey r f) = (a.join (eventMarks r f.flag)).value := by
  obtain ⟨hmade, hng, rfl⟩ := Marks.of_value_some hlive
  unfold step at h
  generalize streamKey r f = k at h hfound ⊢
  have hunchanged (msg : Marks) (hm : msg = {}) :
      s.find? k = (a.join msg).value := by
    rw [hm, Marks.join_empty, hlive, hfound]
  have hclose (remote : Bool) :
      (s.set k { localClosed := a.localFin || !remote, remoteClosed := a.remoteFin || remote,
                 localReset := false, remoteReset := false }).find? k =
        (a.join { made := false, localFin := !remote, remoteFin := remote,
                  gone := false }).value := by
    rw [find?_set_self]
    cases remote <;> cases hl : a.localFin <;> cases hr : a.remoteFin <;>
      simp [Marks.join, Marks.value, StreamState.finished, hmade, hng, hl, hr]
  have hreset (remote : Bool) :
      (s.set k { localClosed := a.localFin, remoteClosed := a.remoteFin,
                 localReset := !remote, remoteReset := remote }).find? k =
        (a.join { made := false, localFin := false, remoteFin := false, gone := true }).value := by
    rw [find?_set_self]
    cases remote <;> simp [Marks.join, Marks.value, StreamState.finished]
  have hremote := hclose true
  have hlocal := hclose false
  simp only [Bool.not_true, Bool.not_false, Bool.or_false, Bool.or_true] at hremote hlocal
  cases hf : f.flag <;> cases r <;> simp only [hf, hfound, Bool.false_eq_true, ↓reduceIte] at h
  · cases h
  · cases h
  · split at h <;> cases h; exact hunchanged _ rfl
  · split at h <;> cases h; exact hunchanged _ rfl
  · split at h <;> cases h; exact hunchanged _ rfl
  · split at h <;> cases h; exact hunchanged _ rfl
  · split at h <;> cases h; exact hlocal
  · split at h <;> cases h; exact hremote
  · split at h <;> cases h; exact hlocal
  · split at h <;> cases h; exact hremote
  · split at h <;> cases h; exact hreset false
  · cases h; exact hreset true
  · split at h <;> cases h; exact hreset false
  · cases h; exact hreset true

private theorem step_error_of_unopened {r : Bool} {t : Streams} {f : Frame}
    (hne : f.flag ≠ .newStream) (hnone : t.find? (streamKey r f) = none)
    (hle : t.next (streamKey r f).2 ≤ f.streamId) :
    ∀ s, step r t f ≠ .ok s := by
  intro s h
  unfold step at h
  cases hf : f.flag <;> simp only [hf, hnone] at h
  · exact hne hf
  all_goals
    cases r <;>
      (simp only [streamKey, hf, Flag.initiator] at hle h;
       have hnotlt : ¬ f.streamId < t.next _ := Nat.not_lt_of_ge hle;
       simp only [hnotlt, ↓reduceIte] at h;
       cases h)

private theorem run_marks_and_clear {xs : List (Bool × Frame)} {s : Streams}
    (h : run {} xs = .ok s) (k : StreamKey) :
    s.find? k = (logMarks k xs).value ∧ (s.next k.2 ≤ k.1 → logMarks k xs = {}) := by
  induction xs using snoc_induction generalizing s with
  | nil =>
    have he : s = {} := (Except.ok.inj h).symm
    subst s
    refine ⟨?_, fun _ => rfl⟩
    cases k.2 <;> simp [Streams.find?, logMarks, Marks.value]
  | snoc xs e ih =>
    obtain ⟨r, f⟩ := e
    obtain ⟨t, hprev, hcur⟩ := run_snoc h
    obtain ⟨hold, hclear⟩ := ih hprev
    rw [logMarks_snoc]
    by_cases hhit : k = streamKey r f
    · subst k
      have htag : tagMarks (streamKey r f) (r, f) = eventMarks r f.flag := by
        simp [tagMarks, atKey]
      rw [htag]
      by_cases hbirth : f.flag = .newStream
      · obtain ⟨hle, rfl⟩ := step_newStream_spec hbirth hcur
        have hkey : streamKey r f = (f.streamId, !r) := by
          cases r <;> simp [streamKey, hbirth, Flag.initiator]
        rw [hkey] at hclear ⊢
        rw [find?_start_self, hclear hle, hbirth, next_start]
        refine ⟨?_, by simp; omega⟩
        cases r <;> rfl
      · constructor
        · cases hv : t.find? (streamKey r f) with
          | none => exact step_find?_none_eq_marks hbirth (hold.symm.trans hv) hv hcur
          | some st => exact step_find?_some_eq_marks (hold.symm.trans hv) hv hcur
        · intro hhigh
          have hle := Nat.le_trans (step_next_le hcur _) hhigh
          rw [hclear hle] at hold
          exact (step_error_of_unopened hbirth hold hle _ hcur).elim
    · have hempty : tagMarks k (r, f) = {} := by simp [tagMarks, atKey, Ne.symm hhit]
      rw [step_find?_of_ne hcur hhit, hempty, Marks.join_empty]
      exact ⟨hold, fun hhigh => hclear (Nat.le_trans (step_next_le hcur _) hhigh)⟩

private theorem find?_eq_logMarks {xs : List (Bool × Frame)} {s : Streams}
    (h : run {} xs = .ok s) (k : StreamKey) :
    s.find? k = (logMarks k xs).value := (run_marks_and_clear h k).1

private theorem active_stream_bounds {xs : List (Bool × Frame)} {s : Streams}
    {k : StreamKey} {x : StreamState} (h : run {} xs = .ok s) (hseen : s.find? k = some x) :
    x.remoteReset = false ∧ k.1 < s.next k.2 := by
  obtain ⟨hread, hclear⟩ := run_marks_and_clear h k
  rw [hread] at hseen
  refine ⟨?_, Nat.lt_of_not_ge ?_⟩
  · rw [(Marks.of_value_some hseen).2.2]
  · intro hhigh
    rw [hclear hhigh] at hseen
    cases hseen

private def flipKey (k : StreamKey) : StreamKey := (k.1, !k.2)

private theorem flipKey_flipKey (k : StreamKey) : flipKey (flipKey k) = k := by
  simp [flipKey]

private theorem streamKey_true_eq_flip (f : Frame) :
    streamKey true f = flipKey (streamKey false f) := by
  cases h : f.flag.initiator <;> simp [streamKey, flipKey, h]

private def Marks.swap (m : Marks) : Marks :=
  { made := m.made, localFin := m.remoteFin, remoteFin := m.localFin, gone := m.gone }

private theorem tagMarks_true_eq_swap (k : StreamKey) (f : Frame) :
    tagMarks k (true, f) = (tagMarks (flipKey k) (false, f)).swap := by
  have hrel : streamKey true f = k ↔ streamKey false f = flipKey k := by
    rw [streamKey_true_eq_flip]
    constructor
    · intro h; rw [← h, flipKey_flipKey]
    · intro h; rw [h, flipKey_flipKey]
  by_cases he : streamKey true f = k
  · simp only [tagMarks, atKey, beq_iff_eq, he, hrel.mp he, ↓reduceIte]
    rfl
  · have hne := mt hrel.mpr he
    simp [tagMarks, atKey, he, hne, Marks.swap]

private theorem any_split_directions (p : Bool × Frame → Bool) (xs : List (Bool × Frame)) :
    xs.any p = ((directionFrames false xs).any (fun f => p (false, f)) ||
      (directionFrames true xs).any (fun f => p (true, f))) := by
  induction xs with
  | nil => rfl
  | cons e xs ih =>
    obtain ⟨r, f⟩ := e
    cases r
    · rw [List.any_cons, ih]
      exact (Bool.or_assoc _ _ _).symm
    · rw [List.any_cons, ih]
      exact Bool.or_left_comm _ _ _

private def outgoingMarks (k : StreamKey) (fs : List Frame) : Marks :=
  { made := fs.any fun f => (tagMarks k (false, f)).made
    localFin := fs.any fun f => (tagMarks k (false, f)).localFin
    remoteFin := false
    gone := fs.any fun f => (tagMarks k (false, f)).gone }

private theorem outgoing_remoteFin_false (k : StreamKey) (fs : List Frame) :
    fs.any (fun f => (tagMarks k (false, f)).remoteFin) = false := by
  apply Bool.eq_false_iff.mpr
  intro hyes
  obtain ⟨f, _, hf⟩ := List.any_eq_true.mp hyes
  unfold tagMarks at hf
  split at hf <;> cases hf

private theorem logMarks_eq_join_directions (k : StreamKey) (xs : List (Bool × Frame)) :
    logMarks k xs = (outgoingMarks k (directionFrames false xs)).join
      (outgoingMarks (flipKey k) (directionFrames true xs)).swap := by
  unfold logMarks
  rw [any_split_directions, any_split_directions, any_split_directions, any_split_directions]
  simp only [tagMarks_true_eq_swap, Marks.swap, outgoingMarks, Marks.join,
    outgoing_remoteFin_false]

private theorem localClosed_eq_peer_remoteClosed {a b : List (Bool × Frame)} {s t : Streams}
    (ha : run {} a = .ok s) (hb : run {} b = .ok t)
    (hsame : directionFrames false a = directionFrames true b)
    {k : StreamKey} {x y : StreamState}
    (hx : s.find? k = some x) (hy : t.find? (flipKey k) = some y) :
    x.localClosed = y.remoteClosed := by
  rw [find?_eq_logMarks ha] at hx
  rw [find?_eq_logMarks hb] at hy
  rw [(Marks.of_value_some hx).2.2, (Marks.of_value_some hy).2.2,
    logMarks_eq_join_directions, logMarks_eq_join_directions, flipKey_flipKey, hsame]
  simp [Marks.join, Marks.swap, outgoingMarks]

private theorem logMarks_flip_eq_swap {a b : List (Bool × Frame)}
    (hab : directionFrames false a = directionFrames true b)
    (hba : directionFrames false b = directionFrames true a) (k : StreamKey) :
    logMarks (flipKey k) b = (logMarks k a).swap := by
  rw [logMarks_eq_join_directions, logMarks_eq_join_directions, flipKey_flipKey, hab, hba]
  simp only [Marks.join, Marks.swap, Bool.or_comm]

private theorem Marks.swap_value (m : Marks) :
    m.swap.value = m.value.map StreamState.swapSides := by
  unfold Marks.value
  simp only [Marks.swap, Bool.and_comm]
  split <;> rfl

private theorem next_le_peer_next {a b : List (Bool × Frame)} {s t : Streams}
    (ha : run {} a = .ok s) (hb : run {} b = .ok t) (o : Bool)
    (hsent : ∀ f ∈ directionFrames (!o) a, f ∈ directionFrames o b) :
    s.next o ≤ t.next (!o) := by
  apply Nat.le_of_not_gt
  intro hgt
  obtain ⟨f, hm, hop, hle⟩ := (lt_next_iff_covered ha o _).mp hgt
  have hlt := (lt_next_iff_covered hb (!o) (t.next (!o))).mpr
    ⟨f, by rw [Bool.not_not]; exact hsent f hm, hop, hle⟩
  exact Nat.lt_irrefl _ hlt

private theorem next_eq_peer_next {a b : List (Bool × Frame)} {s t : Streams}
    (ha : run {} a = .ok s) (hb : run {} b = .ok t) (o : Bool)
    (hsame : directionFrames (!o) a = directionFrames o b) :
    s.next o = t.next (!o) := by
  apply Nat.le_antisymm (next_le_peer_next ha hb o (by rw [hsame]; exact fun _ h => h))
  have hrev := next_le_peer_next hb ha (!o) (by rw [Bool.not_not, hsame]; exact fun _ h => h)
  rw [Bool.not_not] at hrev
  exact hrev

/-- A frame accepted for sending can be received once prior sends arrived and receives match. -/
private theorem step_receive_ok_of_send {a b : List (Bool × Frame)} {s t u : Streams} {f : Frame}
    (ha : run {} a = .ok s) (hb : run {} b = .ok t)
    (hab : directionFrames false a = directionFrames true b)
    (hba : ∀ g ∈ directionFrames true a, g ∈ directionFrames false b)
    (hok : step false s f = .ok u) : ∃ v, step true t f = .ok v := by
  have hupper : s.next true = t.next false := next_eq_peer_next ha hb true hab
  have hoffset (o : Bool) : s.next o ≤ t.next (!o) := by
    cases o
    · exact next_le_peer_next ha hb false hba
    · exact Nat.le_of_eq hupper
  cases hrx : step true t f with
  | ok v => exact ⟨v, rfl⟩
  | error err =>
    exfalso
    by_cases hop : f.flag = .newStream
    · have hk : streamKey true f = (f.streamId, false) := by
        simp [streamKey, hop, Flag.initiator]
      have hge : t.next false ≤ f.streamId := hupper ▸ (step_newStream_spec hop hok).1
      have hnotlt : ¬ f.streamId < t.next false := Nat.not_lt_of_ge hge
      have hempty : t.find? (f.streamId, false) = none := by
        cases he : t.find? (f.streamId, false) with
        | none => rfl
        | some x => exact (hnotlt (active_stream_bounds hb he).2).elim
      unfold step at hrx
      simp only [hk, hop, hempty, hnotlt, ↓reduceIte] at hrx
      cases hrx
    · cases hs : s.find? (streamKey false f) with
      | none =>
        unfold step at hok
        cases hf : f.flag <;> simp only [hf, hs] at hok
        · exact hop hf
        all_goals
          split at hok
          · simp at hok
          · cases hok
      | some x =>
        have hlt : f.streamId < t.next (streamKey true f).2 := by
          rw [streamKey_true_eq_flip]
          exact Nat.lt_of_lt_of_le (active_stream_bounds ha hs).2 (hoffset _)
        cases ht : t.find? (streamKey true f) with
        | none =>
          unfold step at hrx
          cases hf : f.flag <;> simp only [hf, ht] at hrx
          · exact hop hf
          all_goals
            split at hrx
            · cases hrx
            · exact absurd hlt ‹_›
        | some y =>
          have hclosed := localClosed_eq_peer_remoteClosed ha hb hab hs
            ((streamKey_true_eq_flip f) ▸ ht)
          have hnr := (active_stream_bounds hb ht).1
          unfold step at hrx hok
          cases hf : f.flag <;> simp only [hf, ht, hs, hnr, hclosed, Bool.false_eq_true,
            Bool.or_false, ↓reduceIte] at hrx hok
          · exact hop hf
          all_goals
            (try split at hrx) <;> (try split at hok) <;> (try cases hrx) <;> (try cases hok)
            all_goals
              rename_i h1 h2
              simp [h1] at h2

private def incomingEvents (fs : List Frame) : List (Bool × Frame) :=
  fs.map fun f => (true, f)

private theorem directionFrames_true_incoming (fs : List Frame) :
    directionFrames true (incomingEvents fs) = fs := by
  induction fs with
  | nil => rfl
  | cons f fs ih => exact congrArg (List.cons f) ih

private theorem directionFrames_false_incoming (fs : List Frame) :
    directionFrames false (incomingEvents fs) = [] := by
  induction fs with
  | nil => rfl
  | cons f fs ih => exact ih

private theorem run_follow {a b : List (Bool × Frame)} {s u : Streams}
    (ha : run {} a = .ok s) (hb : run s b = .ok u) : run {} (a ++ b) = .ok u := by
  rw [run_append, ha]
  exact hb

private theorem step_ok_of_run_cons {a : List (Bool × Frame)} {s u : Streams}
    {r : Bool} {f : Frame} (hok : run s ((r, f) :: a) = .ok u) :
    ∃ v, step r s f = .ok v := by
  rw [run_cons] at hok
  cases h : step r s f with
  | ok v => exact ⟨v, rfl⟩
  | error _ => simp only [h] at hok; cases hok

/-- Deliver every pending in-flight frame from `a` to `b` in send order. -/
theorem run_drain_of_flight
    -- Event logs and resulting stream tables of both endpoints from empty tables.
    {a b : List (Bool × Frame)} {s t : Streams}
    -- The first endpoint runs `a` from empty to `s`.
    (ha : run {} a = .ok s)
    -- The second endpoint runs `b` from empty to `t`.
    (hb : run {} b = .ok t)
    -- Pending frames sent by each side that have not yet arrived at the peer.
    {p q : List Frame}
    -- The first endpoint's sends are the second's receives followed by `p`.
    (hab : directionFrames false a = directionFrames true b ++ p)
    -- The second endpoint's sends are the first's receives followed by `q`.
    (hba : directionFrames false b = directionFrames true a ++ q) :
    -- The peer can receive its pending suffix `p` in order without error.
    ∃ v, run t (p.map fun f => (true, f)) = .ok v := by
  induction p generalizing b t with
  | nil => exact ⟨t, rfl⟩
  | cons f fs ih =>
    obtain ⟨l, r, hleft, hsame⟩ := split_at_send hab
    have hcut := ha
    rw [hleft] at hcut
    obtain ⟨x, hnow, hrest⟩ := run_cut hcut
    obtain ⟨u, hgood⟩ := step_ok_of_run_cons hrest
    have hheard (g : Frame) (hm : g ∈ directionFrames true l) : g ∈ directionFrames false b := by
      rw [hba, hleft, directionFrames_append]
      exact List.mem_append_left _ (List.mem_append_left _ hm)
    obtain ⟨y, hfirst⟩ := step_receive_ok_of_send hnow hb hsame hheard hgood
    have hb' : run {} (b ++ [(true, f)]) = .ok y :=
      run_follow hb (by rw [run_single]; exact hfirst)
    have hab' : directionFrames false a = directionFrames true (b ++ [(true, f)]) ++ fs := by
      rw [directionFrames_append, List.append_assoc, hab]
      rfl
    have hba' : directionFrames false (b ++ [(true, f)]) = directionFrames true a ++ q := by
      rw [directionFrames_append, hba]
      exact List.append_nil _
    obtain ⟨v, hlast⟩ := ih hb' hab' hba'
    refine ⟨v, ?_⟩
    change run t ((true, f) :: incomingEvents fs) = .ok v
    rw [run_cons]
    simp only [hfirst]
    exact hlast

/-- Two drained endpoints with matched sent and received traffic share opposite cursors. -/
theorem next_eq_of_paired
    -- Event logs and resulting stream tables of both endpoints from empty tables.
    {a b : List (Bool × Frame)} {s t : Streams}
    -- The first endpoint runs `a` from empty to `s`.
    (ha : run {} a = .ok s)
    -- The second endpoint runs `b` from empty to `t`.
    (hb : run {} b = .ok t)
    -- The first endpoint's sends match the second's receives.
    (hab : directionFrames false a = directionFrames true b)
    -- The second endpoint's sends match the first's receives.
    (hba : directionFrames false b = directionFrames true a)
    -- Opener side to query.
    (o : Bool) :
    -- Allocation cursors match across opposite opener flags.
    s.next o = t.next (!o) := by
  refine next_eq_peer_next ha hb o ?_
  cases o
  · exact hba.symm
  · exact hab

/-- Two drained endpoints with matched sent and received traffic have reflected stream tables. -/
theorem find?_eq_of_paired
    -- Event logs and resulting stream tables of both endpoints from empty tables.
    {a b : List (Bool × Frame)} {s t : Streams}
    -- The first endpoint runs `a` from empty to `s`.
    (ha : run {} a = .ok s)
    -- The second endpoint runs `b` from empty to `t`.
    (hb : run {} b = .ok t)
    -- The first endpoint's sends match the second's receives.
    (hab : directionFrames false a = directionFrames true b)
    -- The second endpoint's sends match the first's receives.
    (hba : directionFrames false b = directionFrames true a)
    -- Stream ID and opener side to query.
    (i : Nat) (o : Bool) :
    -- Stream lookup equals the peer's lookup with local and remote flags swapped.
    s.find? (i, o) = (t.find? (i, !o)).map StreamState.swapSides := by
  rw [find?_eq_logMarks ha, find?_eq_logMarks hb]
  have hdual : logMarks (i, o) a = (logMarks (i, !o) b).swap := by
    simpa only [flipKey, Bool.not_not] using logMarks_flip_eq_swap hba hab (i, !o)
  rw [hdual, Marks.swap_value]

private theorem logMarks_eq_of_mem_iff {a b : List (Bool × Frame)}
    (hmem : ∀ e, e ∈ a ↔ e ∈ b) (k : StreamKey) :
    logMarks k a = logMarks k b := by
  have heq (p : Bool × Frame → Bool) : a.any p = b.any p := by
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true, hmem]
  unfold logMarks
  rw [heq, heq, heq, heq]

/-- Two valid runs with the same sent and received frame sets leave the same allocation cursors. -/
theorem next_eq_of_mem_iff
    -- Two valid event logs and their resulting stream tables from empty tables.
    {a b : List (Bool × Frame)} {s t : Streams}
    -- The first run produces `s`.
    (ha : run {} a = .ok s)
    -- The second run produces `t`.
    (hb : run {} b = .ok t)
    -- Both logs contain the same frames in each direction, regardless of order or multiplicity.
    (hsame : ∀ r f, (r, f) ∈ a ↔ (r, f) ∈ b)
    -- Opener side to query.
    (o : Bool) :
    -- Both runs reach the same allocation cursor.
    s.next o = t.next o := by
  have hlt (i : Nat) : i < s.next o ↔ i < t.next o := by
    rw [lt_next_iff_covered ha, lt_next_iff_covered hb]
    simp only [Covered, mem_directionFrames, hsame]
  exact Nat.le_antisymm
    (Nat.le_of_not_gt (mt (hlt _).mp (Nat.lt_irrefl _)))
    (Nat.le_of_not_gt (mt (hlt _).mpr (Nat.lt_irrefl _)))

/-- Two valid runs with the same sent and received frame sets leave the same stream table. -/
theorem find?_eq_of_mem_iff
    -- Two valid event logs and their resulting stream tables from empty tables.
    {a b : List (Bool × Frame)} {s t : Streams}
    -- The first run produces `s`.
    (ha : run {} a = .ok s)
    -- The second run produces `t`.
    (hb : run {} b = .ok t)
    -- Both logs contain the same frames in each direction, regardless of order or multiplicity.
    (hsame : ∀ r f, (r, f) ∈ a ↔ (r, f) ∈ b)
    -- Stream key to query.
    (k : StreamKey) :
    -- Both runs leave the same state at `k`.
    s.find? k = t.find? k := by
  rw [find?_eq_logMarks ha, find?_eq_logMarks hb]
  rw [logMarks_eq_of_mem_iff (fun e => hsame e.1 e.2)]

end EthLib.Networking.Proofs.Libp2p.MplexSession
