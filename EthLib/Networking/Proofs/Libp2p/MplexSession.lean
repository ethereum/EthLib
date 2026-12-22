module

public import EthLib.Base.Proofs.List
public import EthLib.Networking.Libp2p.MplexSession
import EthLib.Base.Proofs.CodeInjective

/-!
# Proofs: the streams of an mplex connection

- A frame changes the state of its own stream only.
- The next ID of each side never decreases.
- From an empty table, every stream in the table is not finished, and its ID is below the next.
- A stream that has left the table stays out, so its ID never opens again.
- A reset on a stream, or a close each way, takes it out of the table.
- After a close or reset of the peer, its later data is refused, or dropped once the stream left.
-/

@[expose] public section

namespace EthLib.Networking.Proofs.Libp2p.MplexSession

open EthLib.Networking.Libp2p.Mplex

/-- Setting a stream makes the table report that state for it, unless the stream is finished. -/
theorem find?_set_self (streams : Streams) (key : StreamKey) (s : StreamState) :
    (streams.set key s).find? key = if s.finished then none else some s := by
  unfold Streams.set Streams.find?
  cases key.2 <;> cases s.finished <;> simp

/-- Setting a stream leaves every other stream as it was. -/
theorem find?_set_of_ne (streams : Streams) {key key' : StreamKey} (s : StreamState)
    (h : key' ≠ key) : (streams.set key s).find? key' = streams.find? key' := by
  obtain ⟨i, o⟩ := key
  obtain ⟨i', o'⟩ := key'
  unfold Streams.set Streams.find?
  by_cases ho : o' = o
  · subst ho
    have hi : compare i i' ≠ .eq := fun he => h (by rw [Std.LawfulEqCmp.compare_eq_iff_eq.1 he])
    cases o' <;> cases s.finished <;>
      simp [Std.TreeMap.getElem?_erase, Std.TreeMap.getElem?_insert, hi]
  · cases o <;> cases o' <;> cases s.finished <;> simp_all

/-- Setting a stream keeps the next ID of each side. -/
theorem next_set (streams : Streams) (key : StreamKey) (s : StreamState) (o : Bool) :
    (streams.set key s).next o = streams.next o := by
  unfold Streams.set Streams.next
  cases key.2 <;> cases o <;> rfl

/-- Opening a stream puts it in the table, with no close and no reset. -/
theorem find?_start_self (streams : Streams) (key : StreamKey) :
    (streams.start key).find? key = some {} := by
  unfold Streams.start
  rw [find?_set_self]
  rfl

/-- Opening a stream leaves every other stream as it was. -/
theorem find?_start_of_ne (streams : Streams) {key key' : StreamKey} (h : key' ≠ key) :
    (streams.start key).find? key' = streams.find? key' := by
  unfold Streams.start
  rw [find?_set_of_ne _ _ h]
  unfold Streams.find?
  split <;> split <;> rfl

/-- Opening a stream raises the next ID of its opener past its ID, and keeps the other one. -/
theorem next_start (streams : Streams) (key : StreamKey) (o : Bool) :
    (streams.start key).next o = if o = key.2 then key.1 + 1 else streams.next o := by
  obtain ⟨i, o'⟩ := key
  unfold Streams.start
  rw [next_set]
  unfold Streams.next
  cases o <;> cases o' <;> rfl

/-- Opening a stream at or past the next ID of its opener keeps every next ID or raises it. -/
theorem next_le_start {streams : Streams} {key : StreamKey} (hk : streams.next key.2 ≤ key.1)
    (o : Bool) : streams.next o ≤ (streams.start key).next o := by
  rw [next_start]
  split
  · subst o
    omega
  · exact Nat.le_refl _

/-- An accepted frame leaves the state of every other stream unchanged.

So the two streams that share an ID, one opened by each side, never affect each other. -/
theorem step_find?_of_ne {remote : Bool} {streams after : Streams} {frame : Frame}
    {key : StreamKey} (h : step remote streams frame = .ok after)
    (hkey : key ≠ streamKey remote frame) : after.find? key = streams.find? key := by
  unfold step at h
  generalize hk : streamKey remote frame = k at h hkey
  rcases hf : frame.flag <;> rcases hs : streams.find? k with _ | st <;>
    (try (cases st <;> try (rename_i b; cases b))) <;>
    simp only [hf, hs] at h <;>
    (try split at h) <;> (try split at h) <;>
    first
    | (cases h; done)
    | (cases h; rfl)
    | (cases h; exact find?_set_of_ne _ _ hkey)
    | (cases h; exact find?_start_of_ne _ hkey)

/-- An accepted frame never lowers the next ID of a side. -/
theorem step_next_le {remote : Bool} {streams after : Streams} {frame : Frame}
    (h : step remote streams frame = .ok after) (o : Bool) : streams.next o ≤ after.next o := by
  unfold step at h
  generalize streamKey remote frame = k at h
  rcases hf : frame.flag <;> rcases hs : streams.find? k with _ | st <;>
    simp only [hf, hs] at h <;>
    (try split at h) <;> (try split at h) <;>
    first
    | (cases h; done)
    | (cases h; exact Nat.le_refl _)
    | (cases h; exact Nat.le_of_eq (next_set _ _ _ _).symm)
    | (cases h; exact next_le_start (by omega) o)

/-- A run of no frames leaves the table as it is. -/
theorem run_nil (streams : Streams) : run streams [] = .ok streams := rfl

/-- A run takes its first frame, then the rest. -/
theorem run_cons (streams : Streams) (e : Bool × Frame) (t : List (Bool × Frame)) :
    run streams (e :: t) = (step e.1 streams e.2).bind fun s => run s t := by
  simp only [run, List.foldlM_cons]
  rfl

/-- A run takes its first frames, then the others. -/
theorem run_append (streams : Streams) (a b : List (Bool × Frame)) :
    run streams (a ++ b) = (run streams a).bind fun s => run s b := by
  simp only [run, List.foldlM_append]
  rfl

/-- A property that every accepted frame keeps holds after every accepted run. -/
theorem run_preserve {P : Streams → Prop}
    (hstep : ∀ {remote : Bool} {streams after : Streams} {frame : Frame},
      step remote streams frame = .ok after → P streams → P after) :
    ∀ {events : List (Bool × Frame)} {streams after : Streams},
      run streams events = .ok after → P streams → P after
  | [], _, _, h, hp => by
    rw [run_nil] at h
    cases h
    exact hp
  | e :: t, streams, _, h, hp => by
    rw [run_cons] at h
    cases hs : step e.1 streams e.2 with
    | error _ => rw [hs] at h; cases h
    | ok s => rw [hs] at h; exact run_preserve hstep h (hstep hs hp)

/-- An accepted run accepts each of its events, from the table that the run reached there. -/
theorem run_of_mem {streams after : Streams} {events : List (Bool × Frame)} {e : Bool × Frame}
    (h : run streams events = .ok after) (he : e ∈ events) :
    ∃ pre post s₁ s₂, run streams pre = .ok s₁ ∧ step e.1 s₁ e.2 = .ok s₂ ∧
      run s₂ post = .ok after := by
  obtain ⟨pre, post, rfl⟩ := List.append_of_mem he
  rw [run_append] at h
  cases h₁ : run streams pre with
  | error _ => rw [h₁] at h; cases h
  | ok s₁ =>
    rw [h₁] at h
    change run s₁ (e :: post) = .ok after at h
    rw [run_cons] at h
    cases h₂ : step e.1 s₁ e.2 with
    | error _ => rw [h₂] at h; cases h
    | ok s₂ => rw [h₂] at h; exact ⟨pre, post, s₁, s₂, h₁, h₂, h⟩

/-- Along an accepted run, the next ID of each side never decreases. -/
theorem run_next_mono {streams after : Streams} {events : List (Bool × Frame)}
    (h : run streams events = .ok after) (o : Bool) : streams.next o ≤ after.next o :=
  run_preserve (P := fun s => streams.next o ≤ s.next o)
    (fun hs hp => Nat.le_trans hp (step_next_le hs o)) h (Nat.le_refl _)

/-- An accepted frame keeps a closed stream closed. -/
theorem closed_step {remote : Bool} {streams after : Streams} {frame : Frame} {key : StreamKey}
    (h : step remote streams frame = .ok after) (hc : streams.closed key = true) :
    after.closed key = true := by
  unfold Streams.closed at hc ⊢
  simp only [Bool.and_eq_true, Option.isNone_iff_eq_none, decide_eq_true_eq] at hc ⊢
  obtain ⟨hf, hn⟩ := hc
  by_cases hk : key = streamKey remote frame
  · subst hk
    unfold step at h
    generalize streamKey remote frame = k at h hf hn ⊢
    rcases hfl : frame.flag <;> simp only [hfl, hf] at h <;>
      (try split at h) <;> (try split at h) <;>
      first
      | (cases h; done)
      | (cases h; exact ⟨hf, hn⟩)
      | omega
  · exact ⟨(step_find?_of_ne h hk).trans hf, Nat.lt_of_lt_of_le hn (step_next_le h _)⟩

/-- Along an accepted run, a closed stream stays closed, so its ID never opens again. -/
theorem run_closed_stays {streams after : Streams} {events : List (Bool × Frame)}
    {key : StreamKey} (h : run streams events = .ok after) (hc : streams.closed key = true) :
    after.closed key = true :=
  run_preserve (P := fun s => s.closed key = true) (fun hs hp => closed_step hs hp) h hc

/-- Every stream in the table is not finished, and its ID is below the next of its opener. -/
def Opened (streams : Streams) : Prop :=
  ∀ key s, streams.find? key = some s → s.finished = false ∧ key.1 < streams.next key.2

/-- The empty table has no stream. -/
theorem opened_empty : Opened {} := by
  intro key s hs
  unfold Streams.find? at hs
  split at hs <;> simp at hs

/-- Setting a stream that is in the table keeps it below the next ID of its opener. -/
theorem opened_set_self {streams : Streams} {key : StreamKey} {old s s' : StreamState}
    (ho : Opened streams) (hf : streams.find? key = some old)
    (hs : (streams.set key s').find? key = some s) :
    s.finished = false ∧ key.1 < (streams.set key s').next key.2 := by
  rw [find?_set_self] at hs
  split at hs
  · cases hs
  · cases hs
    rename_i hfin
    exact ⟨by simpa using hfin, (next_set _ _ _ _).symm ▸ (ho _ _ hf).2⟩

/-- A stream just opened is not finished, and its ID is below the next of its opener. -/
theorem opened_start_self {streams : Streams} {key : StreamKey} {s : StreamState}
    (hs : (streams.start key).find? key = some s) :
    s.finished = false ∧ key.1 < (streams.start key).next key.2 := by
  rw [find?_start_self] at hs
  cases hs
  refine ⟨rfl, ?_⟩
  rw [next_start]
  simp

/-- An accepted frame keeps every stream in the table unfinished and below its next ID. -/
theorem opened_step {remote : Bool} {streams after : Streams} {frame : Frame}
    (h : step remote streams frame = .ok after) (ho : Opened streams) : Opened after := by
  intro key s hs
  by_cases hk : key = streamKey remote frame
  · subst hk
    unfold step at h
    generalize streamKey remote frame = k at h hs ⊢
    rcases hfl : frame.flag <;> rcases hf : streams.find? k with _ | st <;>
      simp only [hfl, hf] at h <;>
      (try split at h) <;> (try split at h) <;>
      first
      | (cases h; done)
      | (cases h; exact ho _ _ hs)
      | (cases h; exact opened_set_self ho hf hs)
      | (cases h; exact opened_start_self hs)
  · rw [step_find?_of_ne h hk] at hs
    obtain ⟨hfin, hn⟩ := ho _ _ hs
    exact ⟨hfin, Nat.lt_of_lt_of_le hn (step_next_le h _)⟩

/-- From the empty table, every stream of an accepted run is not finished.

Its ID is also below the next ID of its opener. -/
theorem run_open {events : List (Bool × Frame)} {after : Streams} {key : StreamKey}
    {s : StreamState} (h : run {} events = .ok after) (hs : after.find? key = some s) :
    s.finished = false ∧ key.1 < after.next key.2 :=
  run_preserve (P := Opened) (fun hs ho => opened_step hs ho) h opened_empty key s hs

/-- Along an accepted run, every table keeps its streams unfinished and below their next IDs. -/
theorem opened_run {streams after : Streams} {events : List (Bool × Frame)}
    (h : run streams events = .ok after) (ho : Opened streams) : Opened after :=
  run_preserve (P := Opened) (fun hs ho => opened_step hs ho) h ho

/-- Setting a finished stream that was in the table closes it. -/
theorem closed_set_finished {streams : Streams} {key : StreamKey} {old s : StreamState}
    (ho : Opened streams) (hf : streams.find? key = some old) (hfin : s.finished = true) :
    (streams.set key s).closed key = true := by
  unfold Streams.closed
  rw [find?_set_self, next_set, hfin]
  simpa using (ho _ _ hf).2

/-- An accepted reset closes its stream. -/
theorem closed_step_reset {remote : Bool} {streams after : Streams} {frame : Frame}
    (ho : Opened streams) (hr : frame.flag = .resetReceiver ∨ frame.flag = .resetInitiator)
    (h : step remote streams frame = .ok after) : after.closed (streamKey remote frame) = true := by
  unfold step at h
  generalize streamKey remote frame = k at h ⊢
  rcases hr with hr | hr <;> rcases hf : streams.find? k with _ | st <;>
    simp only [hr, hf] at h <;>
    (try split at h) <;> (try split at h) <;>
    first
    | (cases h; done)
    | (cases h; exact closed_set_finished ho hf (by simp [StreamState.finished]))
    | (cases h; unfold Streams.closed; simp_all)

/-- From the empty table, a reset in an accepted run leaves its stream closed. -/
theorem closed_of_reset {events : List (Bool × Frame)} {after : Streams} {remote : Bool}
    {reset : Frame} (hr : reset.flag = .resetReceiver ∨ reset.flag = .resetInitiator)
    (hmem : (remote, reset) ∈ events) (h : run {} events = .ok after) :
    after.closed (streamKey remote reset) = true := by
  obtain ⟨_, _, s₁, s₂, h₁, h₂, h₃⟩ := run_of_mem h hmem
  exact run_closed_stays h₃ (closed_step_reset (opened_run h₁ opened_empty) hr h₂)

/-- A side has closed a stream for its writing, or the stream has left the table. -/
def Ended (remote : Bool) (key : StreamKey) (streams : Streams) : Prop :=
  streams.closed key = true ∨
    ∃ s, streams.find? key = some s ∧ (if remote then s.remoteClosed else s.localClosed) = true

/-- Setting a stream that was in the table, with a close of a side, keeps that close. -/
theorem ended_set {remote : Bool} {streams : Streams} {key : StreamKey} {old s : StreamState}
    (ho : Opened streams) (hf : streams.find? key = some old)
    (hs : (if remote then s.remoteClosed else s.localClosed) = true) :
    Ended remote key (streams.set key s) := by
  cases hfin : s.finished
  · exact .inr ⟨s, by rw [find?_set_self, hfin]; rfl, hs⟩
  · exact .inl (closed_set_finished ho hf hfin)

/-- An accepted frame keeps the close of a side on a stream. -/
theorem ended_step {r remote : Bool} {streams after : Streams} {frame : Frame} {key : StreamKey}
    (ho : Opened streams) (h : step remote streams frame = .ok after)
    (he : Ended r key streams) : Ended r key after := by
  rcases he with hc | ⟨s, hs, hw⟩
  · exact .inl (closed_step h hc)
  by_cases hk : key = streamKey remote frame
  · subst hk
    unfold step at h
    generalize streamKey remote frame = k at h hs ⊢
    rcases hfl : frame.flag <;> simp only [hfl, hs] at h <;>
      (try split at h) <;> (try split at h) <;>
      first
      | (cases h; done)
      | (cases h; exact .inr ⟨s, hs, hw⟩)
      | (cases h; refine ended_set ho hs ?_; cases r <;> simp_all; done)
  · exact .inr ⟨s, (step_find?_of_ne h hk).trans hs, hw⟩

/-- An accepted close or reset closes its stream for the writing of its writer. -/
theorem ended_of_end {remote : Bool} {streams after : Streams} {ending : Frame}
    (ho : Opened streams)
    (hend : ending.flag ∈
      [Flag.closeReceiver, Flag.closeInitiator, Flag.resetReceiver, Flag.resetInitiator])
    (h : step remote streams ending = .ok after) :
    Ended remote (streamKey remote ending) after := by
  unfold step at h
  generalize streamKey remote ending = k at h ⊢
  rcases hf : streams.find? k with _ | st <;>
    rcases hfl : ending.flag <;> simp only [hfl, hf, List.mem_cons] at h hend <;>
    (try split at h) <;> (try split at h) <;>
    first
    | (exfalso; simp at hend; done)
    | (cases h; done)
    | (cases h; refine .inl (closed_set_finished ho hf ?_); simp [StreamState.finished]; done)
    | (cases h; refine ended_set ho hf ?_; simp_all; done)
    | (cases h; refine .inl ?_; unfold Streams.closed; simp_all; done)

/-- From the empty table, the close or reset of a side holds after every later accepted frame. -/
theorem ended_run {events : List (Bool × Frame)} {after : Streams} {remote : Bool}
    {ending : Frame}
    (hend : ending.flag ∈
      [Flag.closeReceiver, Flag.closeInitiator, Flag.resetReceiver, Flag.resetInitiator])
    (hmem : (remote, ending) ∈ events) (h : run {} events = .ok after) :
    Ended remote (streamKey remote ending) after := by
  obtain ⟨_, _, s₁, s₂, h₁, h₂, h₃⟩ := run_of_mem h hmem
  have ho₁ := opened_run h₁ opened_empty
  exact (run_preserve (P := fun s => Opened s ∧ Ended remote (streamKey remote ending) s)
    (fun hs hp => ⟨opened_step hs hp.1, ended_step hp.1 hs hp.2⟩) h₃
    ⟨opened_step h₂ ho₁, ended_of_end ho₁ hend h₂⟩).2

/-- From the empty table, a close sent and a close received on a stream leave it closed. -/
theorem closed_of_closes {events : List (Bool × Frame)} {after : Streams}
    {received sent : Frame}
    (hr : received.flag = .closeReceiver ∨ received.flag = .closeInitiator)
    (hs : sent.flag = .closeReceiver ∨ sent.flag = .closeInitiator)
    (hkey : streamKey false sent = streamKey true received)
    (hmr : (true, received) ∈ events) (hms : (false, sent) ∈ events)
    (h : run {} events = .ok after) : after.closed (streamKey true received) = true := by
  have hr' := ended_run (by rcases hr with hr | hr <;> simp [hr]) hmr h
  have hs' := ended_run (by rcases hs with hs | hs <;> simp [hs]) hms h
  rw [hkey] at hs'
  rcases hr' with hc | ⟨s, hf, hw⟩
  · exact hc
  rcases hs' with hc | ⟨s', hf', hw'⟩
  · exact hc
  rw [hf] at hf'
  cases hf'
  have := (run_open h hf).1
  simp_all [StreamState.finished]

/-- After a received close or reset on a stream, a later received data frame on it is refused. -/
theorem run_receive_writeAfterClose
    -- `after` is the table after the run, and `pre` and `mid` are the frames around `ending`.
    {after : Streams} {pre mid : List (Bool × Frame)}
    -- `ending` and `message` are two frames.
    {ending message : Frame}
    -- The ending frame is a close or a reset, from either side of the stream.
    (hend : ending.flag ∈
      [Flag.closeReceiver, Flag.closeInitiator, Flag.resetReceiver, Flag.resetInitiator])
    -- The message frame carries data, from either side of the stream.
    (hmsg : message.flag = .messageReceiver ∨ message.flag = .messageInitiator)
    -- Both frames, as received, are on the same stream.
    (hkey : streamKey true message = streamKey true ending)
    -- From the empty table, the side accepts any frames, then the received ending, then any frames.
    (h : run {} (pre ++ (true, ending) :: mid) = .ok after) :
    -- Receiving the message is refused as a write after a close.
    receive after message =
        .error (.writeAfterClose message.streamId (streamKey true message).2) ∨
      -- Or the stream is out of the table, with an ID below the next of its opener.
      (after.closed (streamKey true message) = true ∧
      -- And receiving the message drops it and leaves the table unchanged.
      receive after message = .ok after) := by
  have he := ended_run hend (List.mem_append_right _ List.mem_cons_self) h
  rw [← hkey] at he
  unfold receive step
  generalize hk : streamKey true message = k at he ⊢
  have hid : k.1 = message.streamId := by rw [← hk]; rfl
  rcases he with hc | ⟨s, hf, hw⟩
  · have hc' := hc
    unfold Streams.closed at hc'
    simp only [Bool.and_eq_true, Option.isNone_iff_eq_none, decide_eq_true_eq] at hc'
    rcases hmsg with hm | hm <;> simp [hm, hc'.1, hc'.2, hc]
  · rcases hmsg with hm | hm <;> simp_all

/-- The frames refused for a closed stream are exactly those this side sends, except NewStream. -/
theorem step_eq_error_closedStream_iff {remote : Bool} {streams : Streams} {frame : Frame}
    {id : Nat} {opened : Bool} :
    -- The step refuses the frame for a closed stream, with this ID and opener.
    step remote streams frame = .error (.closedStream id opened) ↔
      -- This side sends the frame; a received frame is never refused for a closed stream.
      remote = false ∧
      -- The frame is not a NewStream, which is refused as a reused ID instead.
      frame.flag ≠ .newStream ∧
      -- The error names the stream of the frame, as this side sees it.
      streamKey false frame = (id, opened) ∧
      -- The stream is out of the table, with an ID below the next of its opener.
      streams.closed (id, opened) = true := by
  unfold step Streams.closed
  rcases hk : streamKey remote frame with ⟨kId, kOpen⟩
  cases remote <;> simp only [hk] <;> cases hf : frame.flag <;>
    cases hs : streams.find? (kId, kOpen) <;> grind

/-- Two errors with one code come from one constructor. -/
theorem _root_.EthLib.Networking.Libp2p.Mplex.MplexSessionError.code_injective
    (e₁ e₂ : MplexSessionError) (h : e₁.code = e₂.code) : e₁.ctorIdx = e₂.ctorIdx := by
  code_injective MplexSessionError.code


/-! ## Opener-schedule serializability -/

/-- Combine the local-opened streams of one table with the remote-opened streams of another. -/
private def joinStreams (a b : Streams) : Streams :=
  { ours := a.ours, theirs := b.theirs, ourNext := a.ourNext, theirNext := b.theirNext }

/-- Whether an event acts on a stream opened by this side. -/
private def isLocalEvent (e : Bool × Frame) : Bool := (streamKey e.1 e.2).2

/-- Whether an event acts on a stream opened by the peer. -/
private def isRemoteEvent (e : Bool × Frame) : Bool := !isLocalEvent e

/-- A local-opened event updates only the local-opened side of a combined table. -/
private theorem step_join_local (a b : Streams) (e : Bool × Frame) (h : isLocalEvent e = true) :
    step e.1 (joinStreams a b) e.2 = (step e.1 a e.2).map (fun x => joinStreams x b) := by
  rcases e with ⟨r, i, f, d⟩
  cases r <;> cases f <;>
    simp [isLocalEvent, step, streamKey, Flag.initiator, Streams.find?, Streams.next,
      joinStreams] at h ⊢
  all_goals
    cases a.ours[i]? <;> simp [Streams.start, Streams.set, Except.map] <;>
      split <;> simp

/-- A remote-opened event updates only the remote-opened side of a combined table. -/
private theorem step_join_remote (a b : Streams) (e : Bool × Frame) (h : isLocalEvent e = false) :
    step e.1 (joinStreams a b) e.2 = (step e.1 b e.2).map (joinStreams a) := by
  rcases e with ⟨r, i, f, d⟩
  cases r <;> cases f <;>
    simp [isLocalEvent, step, streamKey, Flag.initiator, Streams.find?, Streams.next,
      joinStreams] at h ⊢
  all_goals
    cases b.theirs[i]? <;> simp [Streams.start, Streams.set, joinStreams, Except.map] <;>
      split <;> simp

/-- Combine two outcomes by running the local-opened side first. -/
private def runLocalFirst (x y : Except MplexSessionError Streams) :
    Except MplexSessionError Streams :=
  x.bind fun a => y.map (joinStreams a)

/-- Combine two outcomes by running the remote-opened side first. -/
private def runRemoteFirst (x y : Except MplexSessionError Streams) :
    Except MplexSessionError Streams :=
  y.bind fun b => x.map (fun a => joinStreams a b)

/-- Running any trace on a combined table matches either the local-first or remote-first order. -/
private theorem run_join_eq_serial (events : List (Bool × Frame)) (a b : Streams) :
    run (joinStreams a b) events =
        runLocalFirst (run a (events.filter isLocalEvent))
          (run b (events.filter isRemoteEvent)) ∨
      run (joinStreams a b) events =
        runRemoteFirst (run a (events.filter isLocalEvent))
          (run b (events.filter isRemoteEvent)) := by
  induction events generalizing a b with
  | nil => exact Or.inl rfl
  | cons e t ih =>
    rw [run_cons]
    cases h : isLocalEvent e with
    | true =>
      rw [step_join_local a b e h]
      simp only [List.filter_cons, isRemoteEvent, h, Bool.not_true, Bool.false_eq_true,
        ↓reduceIte, run_cons]
      cases step e.1 a e.2 with
      | error => exact Or.inl rfl
      | ok x => exact ih x b
    | false =>
      rw [step_join_remote a b e h]
      simp only [List.filter_cons, isRemoteEvent, h, Bool.not_false, Bool.false_eq_true,
        ↓reduceIte, run_cons]
      cases step e.1 b e.2 with
      | error => exact Or.inr rfl
      | ok x => exact ih a x

/-- Filtering an event list by opener is idempotent and separates local from remote events. -/
private theorem filter_opener_parts (events : List (Bool × Frame)) :
    (events.filter isLocalEvent).filter isLocalEvent = events.filter isLocalEvent ∧
      (events.filter isLocalEvent).filter isRemoteEvent = [] ∧
      (events.filter isRemoteEvent).filter isLocalEvent = [] ∧
      (events.filter isRemoteEvent).filter isRemoteEvent = events.filter isRemoteEvent := by
  induction events with
  | nil => exact ⟨rfl, rfl, rfl, rfl⟩
  | cons e t ih =>
    rcases ih with ⟨p, q, r, s⟩
    cases h : isLocalEvent e <;>
      simp [show isRemoteEvent e = !isLocalEvent e from rfl, h, p, q, r, s]

/-- Running only local-opened events updates the local-opened half of a combined table. -/
private theorem run_join_local_only (events : List (Bool × Frame)) (a b : Streams) :
    run (joinStreams a b) (events.filter isLocalEvent) =
      (run a (events.filter isLocalEvent)).map (fun x => joinStreams x b) := by
  have h := run_join_eq_serial (events.filter isLocalEvent) a b
  rw [(filter_opener_parts events).1, (filter_opener_parts events).2.1] at h
  cases ha : run a (events.filter isLocalEvent) <;> rw [ha] at h <;> exact h.elim id id

/-- Running only remote-opened events updates the remote-opened half of a combined table. -/
private theorem run_join_remote_only (events : List (Bool × Frame)) (a b : Streams) :
    run (joinStreams a b) (events.filter isRemoteEvent) =
      (run b (events.filter isRemoteEvent)).map (joinStreams a) := by
  have h := run_join_eq_serial (events.filter isRemoteEvent) a b
  rw [(filter_opener_parts events).2.2.1, (filter_opener_parts events).2.2.2] at h
  cases hb : run b (events.filter isRemoteEvent) <;> rw [hb] at h <;> exact h.elim id id

/-- The two serial schedules compute the local-first and remote-first combinations. -/
private theorem run_serial_orders (events : List (Bool × Frame)) (streams : Streams) :
    run streams (events.filter isLocalEvent ++ events.filter isRemoteEvent) =
        runLocalFirst (run streams (events.filter isLocalEvent))
          (run streams (events.filter isRemoteEvent)) ∧
      run streams (events.filter isRemoteEvent ++ events.filter isLocalEvent) =
        runRemoteFirst (run streams (events.filter isLocalEvent))
          (run streams (events.filter isRemoteEvent)) := by
  constructor
  · rw [run_append, show run streams (events.filter isLocalEvent) =
        (run streams (events.filter isLocalEvent)).map (fun x => joinStreams x streams) from
      run_join_local_only events streams streams]
    cases run streams (events.filter isLocalEvent) with
    | error => rfl
    | ok x => exact run_join_remote_only events x streams
  · rw [run_append, show run streams (events.filter isRemoteEvent) =
        (run streams (events.filter isRemoteEvent)).map (joinStreams streams) from
      run_join_remote_only events streams streams]
    cases run streams (events.filter isRemoteEvent) with
    | error => rfl
    | ok x => exact run_join_local_only events streams x

/-- Every outcome reachable by preserving both opener orders is one of the two serial outcomes. -/
theorem exists_run_eq_iff_serial (streams : Streams) (events : List (Bool × Frame))
    (out : Except MplexSessionError Streams) :
    -- Some schedule with the same local and remote subsequences produces this outcome.
    (∃ other : List (Bool × Frame),
        other.filter (fun e => (streamKey e.1 e.2).2) =
          events.filter (fun e => (streamKey e.1 e.2).2) ∧
        other.filter (fun e => !(streamKey e.1 e.2).2) =
          events.filter (fun e => !(streamKey e.1 e.2).2) ∧
        run streams other = out) ↔
      -- Running all local-opened events before all remote-opened events produces it.
      run streams
          (events.filter (fun e => (streamKey e.1 e.2).2) ++
            events.filter (fun e => !(streamKey e.1 e.2).2)) = out ∨
      -- Or running all remote-opened events before all local-opened events produces it.
      run streams
          (events.filter (fun e => !(streamKey e.1 e.2).2) ++
            events.filter (fun e => (streamKey e.1 e.2).2)) = out := by
  change (∃ other : List (Bool × Frame),
      other.filter isLocalEvent = events.filter isLocalEvent ∧
      other.filter isRemoteEvent = events.filter isRemoteEvent ∧
      run streams other = out) ↔
    run streams (events.filter isLocalEvent ++ events.filter isRemoteEvent) = out ∨
    run streams (events.filter isRemoteEvent ++ events.filter isLocalEvent) = out
  constructor
  · rintro ⟨other, hlocal, hremote, rfl⟩
    have h := run_join_eq_serial other streams streams
    rw [hlocal, hremote] at h
    rw [(run_serial_orders events streams).1, (run_serial_orders events streams).2]
    exact h.imp Eq.symm Eq.symm
  · rcases filter_opener_parts events with ⟨a, b, c, d⟩
    rintro (h | h)
    · exact ⟨_, by simp only [List.filter_append, a, c, List.append_nil],
        by simp only [List.filter_append, b, d, List.nil_append], h⟩
    · exact ⟨_, by simp only [List.filter_append, c, a, List.nil_append],
        by simp only [List.filter_append, d, b, List.append_nil], h⟩

/-- A run succeeds with a table exactly when both opener subsequences succeed and recombine. -/
theorem run_eq_ok_iff_opener_parts (streams : Streams) (events : List (Bool × Frame))
    (after : Streams) :
    -- The full run succeeds with this final stream table.
    run streams events = .ok after ↔
      ∃ localAfter remoteAfter,
        -- Running only the local-opened subsequence succeeds.
        run streams (events.filter (fun e => (streamKey e.1 e.2).2)) = .ok localAfter ∧
        -- Running only the remote-opened subsequence succeeds.
        run streams (events.filter (fun e => !(streamKey e.1 e.2).2)) = .ok remoteAfter ∧
        -- The final table takes the local half of the first run and the remote half of the second.
        after = {
          ours := localAfter.ours
          theirs := remoteAfter.theirs
          ourNext := localAfter.ourNext
          theirNext := remoteAfter.theirNext } := by
  change run streams events = .ok after ↔
    ∃ localAfter remoteAfter,
      run streams (events.filter isLocalEvent) = .ok localAfter ∧
      run streams (events.filter isRemoteEvent) = .ok remoteAfter ∧
      after = joinStreams localAfter remoteAfter
  have h := run_join_eq_serial events streams streams
  change run streams events = _ ∨ run streams events = _ at h
  rcases h with h | h <;> rw [h] <;>
    cases run streams (events.filter isLocalEvent) <;>
    cases run streams (events.filter isRemoteEvent) <;>
    simp [runLocalFirst, runRemoteFirst, Except.bind, Except.map, eq_comm]

end EthLib.Networking.Proofs.Libp2p.MplexSession
