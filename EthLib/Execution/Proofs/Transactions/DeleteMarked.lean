module

public import EthLib.Base.Proofs.MapM
public import EthLib.Execution.Proofs.State.Tracker
public import EthLib.Execution.Transactions.Process

/-!
# Proofs: the deletion of the accounts that SELFDESTRUCT marked

A transaction and a frame transaction both end with this deletion.

From Glamsterdam it clears each marked account and keeps its balance, by [EIP-8246][eip8246].

Before, it deletes each one.

[eip8246]: https://github.com/ethereum/EIPs/blob/d44d2fd4d748a6b5620529e377349d865e9fc7f0/EIPS/eip-8246.md#specification
-/

@[expose] public section

namespace EthLib.Execution.Transactions

open EthLib.Base

variable {fork : Fork}

/-- The deletion of the marked accounts keeps a relation that each deletion of one keeps.

The relation must be reflexive and transitive. -/
theorem deleteMarkedAccounts_rel {R : State.TransactionState → State.TransactionState → Prop}
    (refl : ∀ s, R s s) (trans : ∀ {a b c}, R a b → R b c → R a c)
    {marked : Std.ExtTreeSet Address}
    -- From Glamsterdam, a marked account is cleared.
    (clear : ∀ {s s'} address, address ∈ marked → .glamsterdam ≤ fork →
      s.clearAccountPreservingBalance fork address = .ok s' → R s s')
    -- Before, a marked account is deleted.
    (destroy : ∀ s address, address ∈ marked → fork < .glamsterdam →
      R s (s.destroyAccount address))
    {state state' : State.TransactionState}
    (h : deleteMarkedAccounts fork state marked = .ok state') : R state state' := by
  have fold : ∀ (l : List Address), (∀ a ∈ l, a ∈ marked) →
      ∀ (init final : State.TransactionState), l.foldlM (fun state address =>
        if fork ≥ .glamsterdam then state.clearAccountPreservingBalance fork address
        else pure (state.destroyAccount address)) init = .ok final → R init final := by
    intro l
    induction l with
    | nil =>
      intro _ init final h
      cases h
      exact refl _
    | cons address rest ih =>
      intro hl init final h
      obtain ⟨mid, hmid, h⟩ := bind_ok_iff.mp h
      have first : R init mid := by
        split at hmid
        · exact clear address (hl address List.mem_cons_self) ‹_› hmid
        · cases hmid
          exact destroy _ address (hl address List.mem_cons_self) (Nat.lt_of_not_le ‹_›)
      exact trans first (ih (fun a ha => hl a (List.mem_cons_of_mem _ ha)) mid final h)
  unfold deleteMarkedAccounts at h
  rw [Std.ExtTreeSet.foldlM_eq_foldlM_toList] at h
  exact fold _ (fun a ha => Std.ExtTreeSet.mem_toList.mp ha) _ _ h

/-- The deletion of the marked accounts never fails. -/
theorem deleteMarkedAccounts_ne_error (state : State.TransactionState)
    (marked : Std.ExtTreeSet Address) (e : State.StateError) :
    deleteMarkedAccounts fork state marked ≠ .error e := by
  intro h
  unfold deleteMarkedAccounts at h
  rw [Std.ExtTreeSet.foldlM_eq_foldlM_toList] at h
  refine foldlM_ne_error_of_step (fun _ _ h => ?_) _ _ h
  split at h
  · cases State.TransactionState.modifyState_eq_error.mp h
  · cases h

/-- Clearing the transient storage commutes with the deletion of the marked accounts. -/
theorem deleteMarkedAccounts_clearTransient (state : State.TransactionState)
    (marked : Std.ExtTreeSet Address) :
    (fun tx : State.TransactionState => { tx with transientStorage := ∅ }) <$>
        deleteMarkedAccounts fork state marked =
      deleteMarkedAccounts fork { state with transientStorage := ∅ } marked := by
  unfold deleteMarkedAccounts
  rw [Std.ExtTreeSet.foldlM_eq_foldlM_toList, Std.ExtTreeSet.foldlM_eq_foldlM_toList]
  induction marked.toList generalizing state with
  | nil => rfl
  | cons address rest ih =>
    rw [List.foldlM_cons, List.foldlM_cons, map_bind]
    simp only [ih]
    -- Each step commutes with the clearing, so the clearing moves to the start.
    by_cases h : fork ≥ .glamsterdam
    · rw [ite_eq_left h, ite_eq_left h,
        ← State.TransactionState.clearAccountPreservingBalance_clearTransient, bind_map_left]
    · rw [ite_eq_right h, ite_eq_right h, pure_bind, pure_bind]
      rfl

end EthLib.Execution.Transactions
