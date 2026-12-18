module

public import EthLib.Consensus.Proofs.Models.Stake

/-!
# A partially synchronous network of honest and Byzantine validators

The model has validators with views, executions of a protocol among them, and partial synchrony.

The model follows the system model of the fast confirmation rule.

That model is §2 of [arXiv 2405.00549v4](https://arxiv.org/abs/2405.00549v4).
-/

@[expose] public section

namespace EthLib.Consensus.Models.Network

/-- A protocol that validators run over the network.

An honest validator sends and moves only as the protocol allows, but need not act.

A duty to act is a further condition on executions.

Both choices may read the time, the view and the state of the validator. -/
structure Protocol (ν μ σ κ : Type*) where
  /-- The statements that a message carries, each with the validator that signed it. -/
  signed : μ → Set (ν × κ)
  /-- The messages that an honest validator may send. -/
  Sends : ν → ℕ → Set μ → σ → μ → Prop
  /-- The states that an honest validator may move to. -/
  Moves : ν → ℕ → Set μ → σ → σ → Prop

/-- The network at one moment.

Each validator is a node with a view: the set of messages that it has received. -/
structure World (ν μ σ : Type*) where
  /-- The time, shared by the clocks of the honest validators.

  Time counts milliseconds, the unit of the clock of the fork choice. -/
  time : ℕ
  /-- The messages sent so far, by any validator. -/
  sent : Set μ
  /-- The messages that each validator has received. -/
  view : ν → Set μ
  /-- The state of each validator; only the states of honest validators matter. -/
  state : ν → σ

/-- An event of the network. -/
inductive Event (ν μ σ : Type*)
  /-- The time moves on to the given time. -/
  | wait (time : ℕ)
  /-- A validator sends a message, which enters its own view. -/
  | send (sender : ν) (message : μ)
  /-- Each validator receives the given messages. -/
  | deliver (received : ν → Set μ)
  /-- A validator moves to a new state. -/
  | move (validator : ν) (state : σ)

variable {ν μ σ κ : Type*} [DecidableEq ν]

namespace World

/-- The world after an event. -/
def apply (w : World ν μ σ) : Event ν μ σ → World ν μ σ
  | .wait time => { w with time }
  | .send sender message =>
    { w with
      sent := insert message w.sent
      view := Function.update w.view sender (insert message (w.view sender)) }
  | .deliver received => { w with view := fun v => w.view v ∪ received v }
  | .move validator state => { w with state := Function.update w.state validator state }

/-- The world at a time, before any message: every view is empty. -/
def initial (time : ℕ) (state : ν → σ) : World ν μ σ :=
  { time, sent := ∅, view := fun _ => ∅, state }

end World

/-- Whether an event may happen in a world, for a protocol and a set `J` of honest validators. -/
def Allowed (P : Protocol ν μ σ κ) (J : Set ν) (w : World ν μ σ) : Event ν μ σ → Prop
  -- Time never goes back.
  | .wait time => w.time ≤ time
  -- Honest validators follow a protocol, and Byzantine validators send what they like.
  | .send sender message =>
    -- A sender may carry the statement of another honest validator only if a sent message had it.
    (∀ x ∈ P.signed message, x.1 ∈ J → x.1 ≠ sender → ∃ m ∈ w.sent, x ∈ P.signed m) ∧
      -- An honest sender also follows the protocol.
      (sender ∈ J → P.Sends sender w.time (w.view sender) (w.state sender) message)
  -- Only sent messages are received.
  | .deliver received => ∀ v, received v ⊆ w.sent
  -- Only honest validators move, as the protocol allows.
  | .move validator state =>
    validator ∈ J ∧ P.Moves validator w.time (w.view validator) (w.state validator) state

/-- The world after the first `n` events of a sequence. -/
def worldAt (init : World ν μ σ) (events : ℕ → Event ν μ σ) : ℕ → World ν μ σ
  | 0 => init
  | n + 1 => (worldAt init events n).apply (events n)

/-- An execution of a protocol, with the set `J` of honest validators.

It starts at a time with a state for each validator, and with nothing sent or received.

Each event is allowed in the world before it. -/
structure Execution (P : Protocol ν μ σ κ) (J : Set ν) where
  /-- The time at the start. -/
  startTime : ℕ
  /-- The state of each validator at the start. -/
  start : ν → σ
  /-- The events, in order. -/
  events : ℕ → Event ν μ σ
  /-- Each event is allowed in the world before it. -/
  allowed : ∀ n, Allowed P J (worldAt (World.initial startTime start) events n) (events n)

variable {P : Protocol ν μ σ κ} {J : Set ν}

namespace Execution

/-- The world after the first `n` events. -/
def world (e : Execution P J) (n : ℕ) : World ν μ σ :=
  worldAt (World.initial e.startTime e.start) e.events n

/-- Partial synchrony with a stabilisation time `GST` and a delay `Δ`.

It bounds the delay after the global stabilisation time. -/
def PartiallySynchronous (e : Execution P J) (GST Δ : ℕ) : Prop :=
  -- The delay is positive, since a send and a delivery are two events.
  --
  -- Time grows without bound, so that GST comes.
  0 < Δ ∧ (∀ T, ∃ n, T ≤ (e.world n).time) ∧
    -- Take a message in the view of an honest validator at time `t`.
    --
    -- At each time from `max t GST + Δ` on, it is in the view of every honest validator.
    --
    -- It follows from the network rule of §2 and its assumption that honest validators gossip.
    --
    -- It is weaker, since §2 also delivers each message that a Byzantine validator sends.
    --
    -- So a result proved here holds under §2, if time grows without bound and `Δ` is positive.
    --
    -- A message that no honest validator holds may never be delivered.
    --
    -- A Byzantine sender may keep it.
    --
    -- Footnote 1 of §2 compares the rule with the partial synchrony of Dwork, Lynch and Stockmeyer.
    --
    -- Their paper is [doi:10.1145/42282.42283](https://doi.org/10.1145/42282.42283).
    ∀ n k, n ≤ k → ∀ v ∈ J, ∀ u ∈ J, ∀ m ∈ (e.world n).view v,
      max (e.world n).time GST + Δ ≤ (e.world k).time → m ∈ (e.world k).view u

/-- Synchrony with a delay `Δ`: partial synchrony from time zero, where GST is zero. -/
def Synchronous (e : Execution P J) (Δ : ℕ) : Prop :=
  e.PartiallySynchronous 0 Δ

variable (e : Execution P J)

theorem world_zero : e.world 0 = World.initial e.startTime e.start :=
  rfl

theorem world_succ (n : ℕ) : e.world (n + 1) = (e.world n).apply (e.events n) :=
  rfl

theorem allowed_world (n : ℕ) : Allowed P J (e.world n) (e.events n) :=
  e.allowed n

/-- Time never goes back. -/
theorem monotone_time : Monotone fun n => (e.world n).time := by
  refine monotone_nat_of_le_succ fun n => ?_
  have allowed := e.allowed_world n
  simp only [world_succ]
  cases events : e.events n <;> rw [events] at allowed <;> simp [World.apply, Allowed] at *
  exact allowed

/-- The sent messages only grow. -/
theorem monotone_sent : Monotone fun n => (e.world n).sent := by
  refine monotone_nat_of_le_succ fun n => ?_
  simp only [world_succ]
  cases e.events n <;> simp [World.apply, Set.subset_insert]

/-- The view of each validator only grows. -/
theorem monotone_view (v : ν) : Monotone fun n => (e.world n).view v := by
  refine monotone_nat_of_le_succ fun n => ?_
  simp only [world_succ]
  cases e.events n with
  | send sender message =>
    by_cases same : v = sender
    · subst same
      simp [World.apply, Set.subset_insert]
    · simp [World.apply, Function.update_of_ne same]
  | _ => simp [World.apply]

/-- A validator receives only sent messages. -/
theorem view_subset_sent (n : ℕ) (v : ν) : (e.world n).view v ⊆ (e.world n).sent := by
  induction n generalizing v with
  | zero => simp [world_zero, World.initial]
  | succ n ih =>
    have allowed := e.allowed_world n
    rw [world_succ]
    cases events : e.events n with
    | wait time => exact ih v
    | send sender message =>
      by_cases same : v = sender
      · subst same
        simpa [World.apply] using Set.insert_subset_insert (ih v)
      · simpa [World.apply, Function.update_of_ne same] using (ih v).trans (Set.subset_insert _ _)
    | deliver received =>
      rw [events] at allowed
      exact Set.union_subset (ih v) (allowed v)
    | move validator state => exact ih v

/-- An honest signed statement was first sent by its signer, with no earlier copy. -/
theorem exists_first_send_of_signed {n : ℕ} {m : μ}
    (sent : m ∈ (e.world n).sent) {x : ν × κ} (signed : x ∈ P.signed m) (honest : x.1 ∈ J) :
    ∃ k < n, ∃ first, e.events k = .send x.1 first ∧ x ∈ P.signed first ∧
      ∀ earlier ∈ (e.world k).sent, x ∉ P.signed earlier := by
  classical
  induction n generalizing m with
  | zero => simp [Execution.world_zero, World.initial] at sent
  | succ n ih =>
    by_cases prior : ∃ earlier ∈ (e.world n).sent, x ∈ P.signed earlier
    · obtain ⟨earlier, member, signs⟩ := prior
      obtain ⟨k, before, first, sends, signsFirst, earliest⟩ := ih member signs
      exact ⟨k, Nat.lt_succ_of_lt before, first, sends, signsFirst, earliest⟩
    · have absent : ∀ earlier ∈ (e.world n).sent, x ∉ P.signed earlier := by
        intro earlier member signs
        exact prior ⟨earlier, member, signs⟩
      rw [Execution.world_succ] at sent
      cases event : e.events n with
      | send sender message =>
        rw [event] at sent
        rcases Set.mem_insert_iff.mp sent with same | earlier
        · subst m
          have own : x.1 = sender := by
            by_contra other
            have allowed := e.allowed_world n
            rw [event] at allowed
            exact prior (allowed.1 x signed honest other)
          exact ⟨n, Nat.lt_succ_self n, message, own ▸ event, signed, absent⟩
        · exact (absent m earlier signed).elim
      | wait time =>
        rw [event] at sent
        exact (absent m sent signed).elim
      | deliver received =>
        rw [event] at sent
        exact (absent m sent signed).elim
      | move validator state =>
        rw [event] at sent
        exact (absent m sent signed).elim

/-- A statement of an honest validator in a sent message is in a message of its own view.

Another sender may carry it only after a sent message had it.

A send enters the view of its sender. -/
theorem signed_mem_view (n : ℕ) {v : ν} (honest : v ∈ J) {m : μ} (sent : m ∈ (e.world n).sent)
    {x : ν × κ} (signs : x ∈ P.signed m) (signer : x.1 = v) :
    ∃ m' ∈ (e.world n).view v, x ∈ P.signed m' := by
  obtain ⟨k, before, first, sends, signsFirst, _⟩ :=
    e.exists_first_send_of_signed sent signs (signer ▸ honest)
  refine ⟨first, e.monotone_view v before ?_, signsFirst⟩
  simp [world_succ, sends, signer, World.apply]

/-- Only honest validators change their state, and each change follows the protocol. -/
theorem state_succ (n : ℕ) (v : ν) : (e.world (n + 1)).state v = (e.world n).state v ∨
    v ∈ J ∧ P.Moves v (e.world n).time ((e.world n).view v) ((e.world n).state v)
      ((e.world (n + 1)).state v) := by
  have allowed := e.allowed_world n
  rw [world_succ]
  cases events : e.events n with
  | move validator state =>
    rw [events] at allowed
    by_cases same : v = validator
    · subst same
      exact .inr (by simpa [World.apply, Allowed] using allowed)
    · exact .inl (by simp [World.apply, Function.update_of_ne same])
  | _ => exact .inl rfl

/-- A property of states that holds at the start and that every move keeps holds throughout.

It holds for the state of each honest validator, in every world. -/
theorem state_induction {I : ν → σ → Prop} (start : ∀ v ∈ J, I v (e.start v))
    (moves : ∀ v ∈ J, ∀ time view s s', I v s → P.Moves v time view s s' → I v s') (n : ℕ) :
    ∀ v ∈ J, I v ((e.world n).state v) := by
  induction n with
  | zero => exact start
  | succ n ih =>
    intro v honest
    rcases e.state_succ n v with same | ⟨-, moved⟩
    · exact same ▸ ih v honest
    · exact moves v honest _ _ _ _ (ih v honest) moved

/-- After GST, a message that an honest validator sends reaches every honest validator.

It is in their views at each time from the later of its sending time and GST, plus `Δ`, on. -/
theorem mem_view_of_send {GST Δ : ℕ} (sync : e.PartiallySynchronous GST Δ) {n k : ℕ} {v u : ν}
    {m : μ} (sends : e.events n = .send v m) (honest : v ∈ J) (receiver : u ∈ J)
    (late : max (e.world n).time GST + Δ ≤ (e.world k).time) : m ∈ (e.world k).view u := by
  have own : m ∈ (e.world (n + 1)).view v := by
    simp [world_succ, sends, World.apply]
  have same : (e.world (n + 1)).time = (e.world n).time := by
    simp [world_succ, sends, World.apply]
  -- The bound lies after the time of sending, so the later world comes after the send.
  have after : n + 1 ≤ k := by
    by_contra! before
    have earlier : (e.world k).time ≤ (e.world n).time :=
      e.monotone_time (Nat.le_of_lt_succ before)
    have := sync.1
    omega
  exact sync.2.2 (n + 1) k after v honest u receiver m own (same ▸ late)

end Execution

/-! ## An execution that delivers a message -/

/-- The events of the witness: a validator sends a message, all receive it, then time goes on. -/
private def floodEvents (time : ℕ) (v : ν) (m : μ) : ℕ → Event ν μ σ
  | 0 => .send v m
  | 1 => .deliver fun _ => {m}
  | n + 2 => .wait (time + n + 1)

private theorem worldAt_flood {time : ℕ} {state : ν → σ} {v : ν} {m : μ} (n : ℕ) :
    worldAt (World.initial time state) (floodEvents (σ := σ) time v m) (n + 2) =
      { time := time + n, sent := {m}, view := fun _ => {m}, state } := by
  induction n with
  | zero =>
    simp only [worldAt, floodEvents, World.initial, World.apply, Nat.add_zero]
    congr 1
    · simp
    · funext u
      by_cases same : u = v
      · subst same
        simp
      · simp [Function.update_of_ne same]
  | succ n ih =>
    rw [worldAt, ih]
    simp [floodEvents, World.apply]
    omega

private theorem worldAt_flood_one {time : ℕ} {state : ν → σ} {v : ν} {m : μ} :
    worldAt (World.initial time state) (floodEvents (σ := σ) time v m) 1 =
      { time, sent := {m}, view := Function.update (fun _ => ∅) v {m}, state } := by
  simp [worldAt, floodEvents, World.initial, World.apply]

/-- A protocol has an execution where an honest message reaches every validator in time. -/
theorem exists_partiallySynchronous {time : ℕ} {state : ν → σ} {v : ν} {m : μ}
    -- The validator `v` is honest.
    (honest : v ∈ J)
    -- The protocol allows `v` to send `m` at time `time` from an empty view and its start state.
    (sends : P.Sends v time ∅ (state v) m)
    -- The message carries no statement of another honest validator.
    (own : ∀ x ∈ P.signed m, x.1 ∈ J → x.1 = v)
    -- The delay `Δ` is positive.
    {Δ : ℕ} (positive : 0 < Δ) :
    -- Some execution starts at time `time` with the states `state`.
    ∃ e : Execution P J, e.startTime = time ∧ e.start = state ∧
      -- Its first event is the send of `m` by `v`.
      e.events 0 = .send v m ∧
      -- Two events later the time is still the start time.
      (e.world 2).time = time ∧
      -- Two events later the states are still the start states.
      (e.world 2).state = state ∧
      -- Two events later every validator has `m` in its view.
      (∀ u, m ∈ (e.world 2).view u) ∧
      -- The execution is partially synchronous for every GST and the delay `Δ`.
      ∀ GST, e.PartiallySynchronous GST Δ := by
  let e : Execution P J :=
    { startTime := time
      start := state
      events := floodEvents time v m
      allowed := fun n => by
        match n with
        | 0 =>
          refine ⟨fun x signs honestSigner other => (other (own x signs honestSigner)).elim,
            fun _ => ?_⟩
          simpa [worldAt, World.initial] using sends
        | 1 =>
          intro u
          simp [worldAt_flood_one]
        | n + 2 =>
          simp only [floodEvents, Allowed, worldAt_flood]
          omega }
  have later : ∀ n, 2 ≤ n → e.world n = ⟨time + (n - 2), {m}, fun _ => {m}, state⟩ := by
    intro n le
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' le
    rw [show n + 2 - 2 = n by omega]
    exact worldAt_flood n
  -- Before the third world the time is the start time, after it the time is later.
  have early : ∀ n, n < 2 → (e.world n).time = time := by
    intro n lt
    match n, lt with
    | 0, _ => rfl
    | 1, _ => exact congrArg World.time worldAt_flood_one
  refine ⟨e, rfl, rfl, rfl, by simp [later 2 le_rfl], by simp [later 2 le_rfl],
    fun u => by simp [later 2 le_rfl],
    fun GST => ⟨positive, fun T => ?_, ?_⟩⟩
  · refine ⟨T + 2, ?_⟩
    simp [later (T + 2) (by omega)]
  · intro n k _ w _ u _ m' member bound
    -- The view at `n` is empty before the send, so `n` is past it.
    have past : 1 ≤ n := by
      rcases Nat.eq_zero_or_pos n with zero | pos
      · subst zero
        simp [Execution.world_zero, e, World.initial] at member
      · exact pos
    have sentIt : m' = m := by
      rcases Nat.lt_or_ge n 2 with lt | le
      · have one : n = 1 := by omega
        subst one
        simp only [Execution.world, worldAt_flood_one, e] at member
        by_cases same : w = v
        · subst same
          simpa using member
        · simp [Function.update_of_ne same] at member
      · simpa [later n le] using member
    subst sentIt
    have startTime : time ≤ (e.world n).time := by
      rcases Nat.lt_or_ge n 2 with lt | le
      · exact (early n lt).ge
      · simp [later n le]
    rcases Nat.lt_or_ge k 2 with lt | le
    · rw [early k lt] at bound
      omega
    · simp [later k le]

end EthLib.Consensus.Models.Network
