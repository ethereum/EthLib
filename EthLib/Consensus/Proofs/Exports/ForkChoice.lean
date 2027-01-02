module

public import EthLib.Consensus.Exports.ForkChoice
import all EthLib.Consensus.Exports.ForkChoice
import EthLib.Base.Proofs.Except

/-!
# Fork choice replay during the pause of standalone attester slashings

EIP-8560 at ac34b0a5761332f33805f910d6aab52ccc495954, §Activation and End.

Its §Attester Slashings Outside Blocks forbids running the handler during the pause.
-/

public section

namespace EthLib.Consensus.Exports

open Base
open EthLib.Exports (Result)

variable {preset : Preset} {fork : Fork}
  {config : Config} {checks : SignatureChecks}
  {anchor : BeaconState preset fork} {block : BeaconBlock preset fork}
  {adjust : BlockSources preset fork → BlockSources preset fork}
  {store : Store preset fork} {epoch : Epoch}
  {data : ByteArray} {slashing : AttesterSlashing preset fork}
  {steps : List ForkChoiceStep} {outcomes : List (List StepOutcome)}

/-- A decoded standalone slashing succeeds without changing a store in the pause. -/
theorem runForkChoiceStep_standalone_of_paused
    -- The sources can include a node's sampling choices.
    (sources : BlockSources preset fork)
    -- The pause applies from Fulu.
    (fulu : .fusaka ≤ fork)
    -- The input decodes as an attester slashing.
    (decoded : decodeInput (AttesterSlashing preset fork) data = .ok slashing)
    -- The store clock reads an epoch.
    (clock : store.getCurrentStoreEpoch config = .ok epoch)
    -- The store has reached activation.
    (paused : config.ATTESTER_SLASHINGS_DISABLED_EPOCH ≤ epoch) :
    -- The step keeps the whole store, including every earlier exclusion.
    runForkChoiceStep config checks sources store (.standaloneAttesterSlashing data) =
      .ok (.ok (store, none)) := by
  simp [runForkChoiceStep, decoded, standaloneSlashingsOpen, fulu, clock,
    UInt64.not_lt.mpr paused, bind, Except.bind, pure, Except.pure]

private theorem advanceReplay_standalone_of_paused
    -- The setup and the entire state at this step.
    (setup : Cryptography.Kzg.TrustedSetup) (s : ReplayState preset fork)
    -- The pause applies from Fulu.
    (fulu : .fusaka ≤ fork)
    -- The input decodes as an attester slashing.
    (decoded : decodeInput (AttesterSlashing preset fork) data = .ok slashing)
    -- The store clock reads an epoch.
    (clock : s.store.getCurrentStoreEpoch config = .ok epoch)
    -- The store has reached activation.
    (paused : config.ATTESTER_SLASHINGS_DISABLED_EPOCH ≤ epoch) :
    -- No pending verdict, PoW block or fast confirmation changes either.
    advanceReplay config checks adjust setup s (.standaloneAttesterSlashing data) =
      .ok (s, [.ok none]) := by
  simp only [advanceReplay, pure_eq_ok, ok_bind,
    runForkChoiceStep_standalone_of_paused _ fulu decoded clock paused]
  rfl

private abbrev Advance (preset : Preset) (fork : Fork) :=
  ReplayState preset fork → ForkChoiceStep → Result (ReplayState preset fork × List StepOutcome)

variable {α : Type}

/-- Read the store at `n` again at `n + 1`, then add one to each later count. -/
@[expose] def repeatStoreRead (n : Nat) (read : α → Nat → Store preset fork → Result α)
    (a : α) (i : Nat) (s : Store preset fork) : Result α :=
  if i < n then read a i s
  else if i = n then read a i s >>= fun b => read b (i + 1) s
  else read a (i + 1) s

private def insertOutcome (prior : List (List StepOutcome))
    (result : α × Store preset fork × Option (Store preset fork × FastConfirmationStore) ×
      List (List StepOutcome)) :=
  let (a, s, last, all) := result
  (a, s, last, prior ++ [Except.ok none] :: all.drop prior.length)

private theorem replayFrom_shift
    -- Both runs start the remaining steps with the same state and reading.
    (advance : Advance preset fork) (read : α → Nat → Store preset fork → Result α)
    (s : ReplayState preset fork) (a : α) (rest : List ForkChoiceStep)
    -- The outcome arrays of the original and extended replays.
    (before after : Array (List StepOutcome))
    -- Both replays have processed at least one later step.
    (past : outcomes.length < before.size)
    -- The insertion adds one position.
    (size : after.size = before.size + 1)
    -- The extra position holds a single success.
    (inserted : after.toList = outcomes ++ [.ok none] :: before.toList.drop outcomes.length) :
    -- The insertion changes only the outcomes on success and preserves any later error.
    replayFrom advance read s a after rest =
      insertOutcome outcomes <$>
        replayFrom advance (repeatStoreRead outcomes.length read) s a before rest := by
  -- After the insertion both runs pass the same state to every remaining step.
  induction rest generalizing s a before after with
  | nil =>
    simp only [replayFrom, size, repeatStoreRead, ite_eq_right (Nat.not_lt.mpr (Nat.le_of_lt past)),
      ite_eq_right (Nat.ne_of_gt past)]
    cases read a (before.size + 1) s.store <;>
      simp [insertOutcome, inserted, bind, Except.bind, Functor.map, Except.map, pure, Except.pure]
  | cons step rest ih =>
    rw [replayFrom]
    conv => rhs; arg 2; rw [replayFrom]
    simp only [size, repeatStoreRead, ite_eq_right (Nat.not_lt.mpr (Nat.le_of_lt past)),
      ite_eq_right (Nat.ne_of_gt past)]
    cases read a (before.size + 1) s.store with
    | error => rfl
    | ok b =>
      simp only [ok_bind]
      cases advance s step with
      | error => rfl
      | ok pair =>
        obtain ⟨next, results⟩ := pair
        simp only [ok_bind]
        apply ih
        · simpa using Nat.lt_succ_of_lt past
        · simp [size]
        · rw [Array.toList_push, Array.toList_push, inserted,
            List.drop_append_of_le_length (by simpa using (Nat.le_of_lt past))]
          simp

private theorem replayFrom_insert {β : Type} {advance : Advance preset fork}
    -- Observer and initial reading for the successful prefix.
    {observe : β → Nat → Store preset fork → Result β} {start finish : β}
    {s : ReplayState preset fork} {seen : Array (List StepOutcome)}
    {last : Option (Store preset fork × FastConfirmationStore)}
    -- The prefix succeeds at the given store.
    (run : replayFrom advance observe s start seen steps = .ok (finish, store, last, outcomes))
    -- The inserted input leaves the entire replay state unchanged at that store.
    (skip : ∀ current : ReplayState preset fork, current.store = store →
      advance current (.standaloneAttesterSlashing data) = .ok (current, [.ok none]))
    -- Another observer can read any continuation.
    (read : α → Nat → Store preset fork → Result α) (a : α) (rest : List ForkChoiceStep) :
    -- The prefix adds one list per step.
    outcomes.length = seen.size + steps.length ∧
    -- Reading at both counts is equivalent to inserting the step.
    replayFrom advance read s a seen (steps ++ .standaloneAttesterSlashing data :: rest) =
      insertOutcome outcomes <$>
        replayFrom advance (repeatStoreRead outcomes.length read) s a seen (steps ++ rest) := by
  -- Follow the successful prefix, allowing the new observer to fail at any read.
  induction steps generalizing s start seen a with
  | nil =>
    rw [replayFrom] at run
    obtain ⟨_, _, success⟩ := bind_ok_iff.mp run
    rw [pure_eq_ok] at success
    cases success
    refine ⟨by simp, ?_⟩
    -- At the insertion the observer reads once before the step and once after it.
    simp only [List.nil_append, Array.length_toList]
    rw [replayFrom]
    conv => rhs; arg 2; rw [replayFrom]
    simp only [repeatStoreRead, Nat.lt_irrefl, ↓reduceIte, skip s rfl]
    cases read a seen.size s.store with
    | error => rfl
    | ok b =>
      simp only [ok_bind]
      rw [replayFrom]
      simp only [Array.size_push]
      cases read b (seen.size + 1) s.store with
      | error => rfl
      | ok c =>
        cases rest with
        | nil => simp [insertOutcome, bind, Except.bind, pure, Except.pure,
            Functor.map, Except.map]
        | cons step rest =>
          simp only [ok_bind]
          cases advance s step with
          | error => rfl
          | ok pair =>
            obtain ⟨next, results⟩ := pair
            simp only [ok_bind]
            -- From here on every later read has its original count plus one.
            apply replayFrom_shift
            · simp
            · simp
            · simp
  | cons step steps ih =>
    rw [replayFrom] at run
    obtain ⟨b, _, run⟩ := bind_ok_iff.mp run
    obtain ⟨⟨next, results⟩, moved, run⟩ := bind_ok_iff.mp run
    have len := (ih run a).1
    simp only [Array.size_push] at len
    have early : seen.size < outcomes.length := by omega
    refine ⟨by rw [List.length_cons]; omega, ?_⟩
    simp only [List.cons_append]
    rw [replayFrom]
    conv => rhs; arg 2; rw [replayFrom]
    simp only [repeatStoreRead, early, ↓reduceIte, moved]
    cases read a seen.size s.store with
    | error => rfl
    | ok v => exact (ih run v).2

/-- Recording the last successful fast confirmation preserves replay success in both directions. -/
theorem replayForkChoice_ok_iff :
    replayForkChoice config checks anchor block steps adjust = .ok (store, outcomes) ↔
      ∃ last, replayForkChoiceConfirming config checks anchor block steps adjust =
        .ok (store, last, outcomes) := by
  unfold replayForkChoice
  constructor
  · intro run
    obtain ⟨⟨_, last, _⟩, found, ok⟩ := bind_ok_iff.mp run
    cases ok
    exact ⟨last, found⟩
  · rintro ⟨_, found⟩
    rw [found]
    rfl

-- The local observer of the prefix replay, named here for use in the induction.
private def keepStore (first : Option Nat) (earlier : Option (Store preset fork))
    (count : Nat) (current : Store preset fork) : Result (Option (Store preset fork)) :=
  pure (if first == some count then some current else earlier)

private theorem prefix_run
    (run : replayForkChoice config checks anchor block steps adjust = .ok (store, outcomes)) :
    ∃ earlier last, foldForkChoice config checks anchor block steps none (keepStore none) adjust =
      .ok (earlier, store, last, outcomes) := by
  obtain ⟨_, run⟩ := replayForkChoice_ok_iff.mp run
  unfold replayForkChoiceConfirming replayForkChoiceWithPrefix at run
  obtain ⟨⟨_, _, _, _⟩, run, ok'⟩ := bind_ok_iff.mp run
  obtain ⟨⟨_, _, _, _⟩, run, ok''⟩ := bind_ok_iff.mp run
  cases ok'
  cases ok''
  exact ⟨_, _, run⟩

/-- A paused slashing repeats one store read and adds one success before any further inputs. -/
theorem foldForkChoice_insert_of_paused
    -- The prefix succeeds with this store and these outcomes.
    (run : replayForkChoice config checks anchor block steps adjust = .ok (store, outcomes))
    -- The pause applies from Fulu.
    (fulu : .fusaka ≤ fork)
    -- The standalone slashing decodes.
    (decoded : decodeInput (AttesterSlashing preset fork) data = .ok slashing)
    -- The store epoch reads successfully.
    (clock : store.getCurrentStoreEpoch config = .ok epoch)
    -- The epoch has reached activation.
    (paused : config.ATTESTER_SLASHINGS_DISABLED_EPOCH ≤ epoch)
    -- The observer and remaining inputs are arbitrary.
    (init : α) (read : α → Nat → Store preset fork → Result α) (rest : List ForkChoiceStep) :
    -- The outcome count is the step count.
    outcomes.length = steps.length ∧
    -- The observer reads the same store at both counts, with later counts shifted by one.
    foldForkChoice config checks anchor block
      (steps ++ .standaloneAttesterSlashing data :: rest) init read adjust =
      (fun (a, s, last, all) => (a, s, last, outcomes ++ [Except.ok none] :: all.drop steps.length))
        <$> foldForkChoice config checks anchor block (steps ++ rest) init
          (repeatStoreRead steps.length read) adjust := by
  obtain ⟨_, _, prefixRun⟩ := prefix_run run
  -- Prefix success supplies the same anchor and setup for either continuation.
  unfold foldForkChoice at prefixRun ⊢
  obtain ⟨initial, anchored, prefixRun⟩ := bind_ok_iff.mp prefixRun
  obtain ⟨setup, loaded, prefixRun⟩ := bind_ok_iff.mp prefixRun
  simp only [anchored, ok_bind, loaded]
  have skip (s : ReplayState preset fork) (atStore : s.store = store) :=
    advanceReplay_standalone_of_paused (checks := checks) (adjust := adjust) setup s
      fulu decoded (atStore.symm ▸ clock) paused
  obtain ⟨size, inserted⟩ := replayFrom_insert prefixRun skip read init rest
  simp only [Array.size_empty, Nat.zero_add] at size
  rw [← size]
  exact ⟨rfl, inserted⟩

/-! ## The store and outcomes returned to replay callers -/

private theorem repeatStoreRead_keep (n : Nat) (first : Option Nat) :
    repeatStoreRead (preset := preset) (fork := fork) n
      (keepStore (first.map fun k => n + 1 + k)) =
    keepStore (first.map fun k => n + k) := by
  funext a i s
  cases first with
  | none => simp [repeatStoreRead, keepStore, pure_eq_ok, ok_bind]
  | some k =>
    simp [repeatStoreRead, keepStore, pure_eq_ok, ok_bind]
    repeat' split
    all_goals first | rfl | omega

/-- A prefix read at or after the inserted step gives the original reading one count earlier. -/
theorem replayForkChoiceWithPrefix_insert_of_paused
    -- The prefix succeeds with this store and these outcomes.
    (run : replayForkChoice config checks anchor block steps adjust = .ok (store, outcomes))
    -- The pause applies from Fulu.
    (fulu : .fusaka ≤ fork)
    -- The standalone slashing decodes.
    (decoded : decodeInput (AttesterSlashing preset fork) data = .ok slashing)
    -- The store epoch reads successfully.
    (clock : store.getCurrentStoreEpoch config = .ok epoch)
    -- The epoch has reached activation.
    (paused : config.ATTESTER_SLASHINGS_DISABLED_EPOCH ≤ epoch)
    -- An offset selects a later count, or none selects the final store.
    (rest : List ForkChoiceStep) (offset : Option Nat) :
    -- Only the inserted outcome changes, even if the remaining steps change the store.
    replayForkChoiceWithPrefix config checks anchor block
      (steps ++ .standaloneAttesterSlashing data :: rest)
      (offset.map fun k => steps.length + 1 + k) adjust =
      (fun (a, s, last, all) => (a, s, last, outcomes ++ [Except.ok none] :: all.drop steps.length))
        <$> replayForkChoiceWithPrefix config checks anchor block (steps ++ rest)
          (offset.map fun k => steps.length + k) adjust := by
  have inserted := (foldForkChoice_insert_of_paused run fulu decoded clock paused none
    (keepStore (offset.map fun k => steps.length + 1 + k)) rest).2
  rw [repeatStoreRead_keep] at inserted
  unfold replayForkChoiceWithPrefix
  dsimp only
  unfold keepStore at inserted
  rw [inserted]
  simp only [map_eq_pure_bind, bind_assoc, pure_bind]

/-- Later outcomes stay in order after a paused slashing, and later errors still propagate. -/
theorem replayForkChoice_insert_of_paused
    -- The prefix succeeds with this store and these outcomes.
    (run : replayForkChoice config checks anchor block steps adjust = .ok (store, outcomes))
    -- The pause applies from Fulu.
    (fulu : .fusaka ≤ fork)
    -- The standalone slashing decodes.
    (decoded : decodeInput (AttesterSlashing preset fork) data = .ok slashing)
    -- The store epoch reads successfully.
    (clock : store.getCurrentStoreEpoch config = .ok epoch)
    -- The epoch has reached activation.
    (paused : config.ATTESTER_SLASHINGS_DISABLED_EPOCH ≤ epoch)
    -- Any inputs can follow the inserted step.
    (rest : List ForkChoiceStep) :
    -- The extra position leaves the final store and every later outcome unchanged.
    replayForkChoice config checks anchor block
      (steps ++ .standaloneAttesterSlashing data :: rest) adjust =
      (fun (s, all) => (s, outcomes ++ [Except.ok none] :: all.drop steps.length)) <$>
        replayForkChoice config checks anchor block (steps ++ rest) adjust := by
  have inserted :=
    replayForkChoiceWithPrefix_insert_of_paused run fulu decoded clock paused rest none
  simp only [Option.map_none] at inserted
  unfold replayForkChoice replayForkChoiceConfirming
  rw [inserted]
  simp only [map_eq_pure_bind, bind_assoc, pure_bind]

/-- A paused standalone slashing keeps the prefix store and appends exactly one success. -/
theorem replayForkChoice_append_of_paused
    -- The prefix succeeds with this store and these outcomes.
    (run : replayForkChoice config checks anchor block steps adjust = .ok (store, outcomes))
    -- The pause applies from Fulu.
    (fulu : .fusaka ≤ fork)
    -- The standalone slashing decodes.
    (decoded : decodeInput (AttesterSlashing preset fork) data = .ok slashing)
    -- The store epoch reads successfully.
    (clock : store.getCurrentStoreEpoch config = .ok epoch)
    -- The epoch has reached activation.
    (paused : config.ATTESTER_SLASHINGS_DISABLED_EPOCH ≤ epoch) :
    -- The new position is exactly the number of preceding steps.
    outcomes.length = steps.length ∧
    -- The store retains every earlier exclusion.
    replayForkChoice config checks anchor block (steps ++ [.standaloneAttesterSlashing data])
      adjust = .ok (store, outcomes ++ [[.ok none]]) := by
  have size := (foldForkChoice_insert_of_paused run fulu decoded clock paused none
    (keepStore none) []).1
  have inserted := replayForkChoice_insert_of_paused run fulu decoded clock paused []
  rw [List.append_nil, run, map_ok, ← size] at inserted
  exact ⟨size, by simpa using inserted⟩

/-! ## Reading a prefix of a longer replay -/

private theorem replayFrom_kept {advance : Advance preset fork} {n : Nat}
    -- The state and recorded outcomes at the start of the remaining steps.
    (s : ReplayState preset fork) (seen : Array (List StepOutcome)) (rest : List ForkChoiceStep)
    -- The observer may already hold a store.
    (saved : Option (Store preset fork))
    -- The requested count has just been reached or has already passed.
    (atCount : n = seen.size ∧ s.store = store ∨ n < seen.size ∧ saved = some store) :
    -- No later step can replace that store.
    replayFrom advance (keepStore (some n)) s saved seen rest =
      (fun (_, final, last, all) => (some store, final, last, all)) <$>
        replayFrom advance (keepStore none) s none seen rest := by
  induction rest generalizing s saved seen with
  | nil =>
    rcases atCount with ⟨rfl, rfl⟩ | ⟨lt, rfl⟩
    · simp [replayFrom, keepStore, pure_eq_ok, ok_bind, map_ok]
    · simp [replayFrom, keepStore, Nat.ne_of_lt lt, pure_eq_ok, ok_bind, map_ok]
  | cons step rest ih =>
    have read : keepStore (some n) saved seen.size s.store = .ok (some store) := by
      rcases atCount with ⟨rfl, rfl⟩ | ⟨lt, rfl⟩
      · simp [keepStore, pure_eq_ok]
      · simp [keepStore, pure_eq_ok, Nat.ne_of_lt lt]
    rw [replayFrom]
    conv => rhs; arg 2; rw [replayFrom]
    rw [read]
    simp only [keepStore, pure_eq_ok, ok_bind]
    cases advance s step with
    | error => rfl
    | ok pair =>
      obtain ⟨next, results⟩ := pair
      exact ih next (seen.push results) (some store) (.inr ⟨by rw [Array.size_push]; omega, rfl⟩)

private theorem replayFrom_prefix {advance : Advance preset fork}
    -- The state and outcomes at the start of the prefix.
    {s : ReplayState preset fork} {seen : Array (List StepOutcome)}
    {earlier : Option (Store preset fork)}
    {last : Option (Store preset fork × FastConfirmationStore)}
    -- The prefix reaches the given store.
    (run : replayFrom advance (keepStore none) s none seen steps =
      .ok (earlier, store, last, outcomes))
    -- The continuation can include any steps.
    (rest : List ForkChoiceStep) :
    -- Asking for the prefix length selects exactly that store, even on a longer replay.
    replayFrom advance (keepStore (some (seen.size + steps.length))) s none seen (steps ++ rest) =
      (fun (_, final, last, all) => (some store, final, last, all)) <$>
        replayFrom advance (keepStore none) s none seen (steps ++ rest) := by
  induction steps generalizing s seen with
  | nil =>
    rw [replayFrom] at run
    obtain ⟨_, _, success⟩ := bind_ok_iff.mp run
    rw [pure_eq_ok] at success
    cases success
    exact replayFrom_kept _ _ _ _ (.inl ⟨rfl, rfl⟩)
  | cons step steps ih =>
    rw [replayFrom] at run
    simp only [keepStore, pure_eq_ok, ok_bind] at run
    obtain ⟨⟨next, results⟩, moved, run⟩ := bind_ok_iff.mp run
    simp only [List.cons_append, List.length_cons]
    rw [replayFrom]
    conv => rhs; arg 2; rw [replayFrom]
    simp [keepStore, pure_eq_ok, ok_bind, moved]
    simpa [Array.size_push, Nat.succ_add, Nat.add_assoc, keepStore] using ih run

/-- A successful prefix determines the earlier store even when later steps change the head. -/
theorem replayForkChoiceWithPrefix_append
    -- The prefix succeeds with this store and these outcomes.
    (run : replayForkChoice config checks anchor block steps adjust = .ok (store, outcomes))
    -- Any steps can follow the prefix.
    (rest : List ForkChoiceStep) :
    -- A successful continuation reports this store as its earlier store.
    replayForkChoiceWithPrefix config checks anchor block (steps ++ rest) (some steps.length)
      adjust = (fun (final, last, all) => (store, final, last, all)) <$>
        replayForkChoiceConfirming config checks anchor block (steps ++ rest) adjust := by
  obtain ⟨earlier, last, prefixRun⟩ := prefix_run run
  unfold foldForkChoice at prefixRun
  obtain ⟨initial, anchored, prefixRun⟩ := bind_ok_iff.mp prefixRun
  obtain ⟨setup, loaded, prefixRun⟩ := bind_ok_iff.mp prefixRun
  have selected := replayFrom_prefix prefixRun rest
  simp only [Array.size_empty, Nat.zero_add] at selected
  unfold replayForkChoiceConfirming replayForkChoiceWithPrefix foldForkChoice
  simp only [anchored, ok_bind, loaded]
  unfold keepStore at selected
  rw [selected]
  simp only [map_eq_pure_bind, bind_assoc, pure_bind, Option.getD_some]

end EthLib.Consensus.Exports
