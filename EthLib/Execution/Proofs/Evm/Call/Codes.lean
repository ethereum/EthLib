module

public import EthLib.Execution.Proofs.Evm.Call.CodeOrigin
public import EthLib.Execution.Proofs.State.CodeAvailability

/-!
# Proofs: every message keeps the code of each account available

The code of an account is available when the state holds the code under its code hash.

A state that keeps the origin of the code hashes of an earlier state keeps the code available.

So every call and creation keeps the code of each account available.

The same holds for the accounts before the transaction, whose code hashes stay.
-/

@[expose] public section

namespace EthLib.Execution.Evm

open EthLib.Base (Address Fork)
open EthLib.Execution.State (EMPTY_CODE_HASH TransactionState)
open EthLib.Execution.Transactions (HasCodes HasPreCodes)

variable {fork : Fork} {Meter : Type} [GasMeter Meter]

/-! ## The origin of the code hashes -/

/-- A state that keeps the origin of the code hashes of an earlier state keeps each code available.

Lookup succeeds at each code hash, but it may return a code other than the earlier one. -/
theorem KeepsCodeOrigin.availability {a b : TransactionState}
    -- The state `b` keeps the block state and the written codes of `a`.
    --
    -- Each account of `b` has no code, a code that `b` wrote, or its code hash in `a`.
    (h : KeepsCodeOrigin a b) :
    -- If `a` holds the code of every account, so does `b`.
    (HasCodes a → HasCodes b) ∧
      -- If `a` holds the code of every account before the transaction, so does `b`.
      (HasPreCodes a → HasPreCodes b) := by
  have code : ∀ hash, (hash ∈ b.codeWrites ∨ ∃ code, a.getCode hash = .ok code) →
      ∃ code, b.getCode hash = .ok code := by
    intro hash available
    by_cases empty : hash = EMPTY_CODE_HASH
    · exact ⟨.empty, by simp [TransactionState.getCode, empty]⟩
    cases hb : b.codeWrites[hash]? with
    | some written => exact ⟨written, by simp [TransactionState.getCode, empty, hb]⟩
    | none =>
      have absent : hash ∉ b.codeWrites := by
        simp [Std.ExtTreeMap.mem_iff_isSome_getElem?, hb]
      obtain ⟨code, ha⟩ := available.resolve_left absent
      have hna : a.codeWrites[hash]? = none :=
        Std.ExtTreeMap.getElem?_eq_none fun hm => absent (h.2.1 hash hm)
      exact ⟨code, by simpa [TransactionState.getCode, empty, hb, hna, h.1] using ha⟩
  refine ⟨fun available x => ?_, fun available x => ?_⟩
  · rcases h.2.2 x with empty | written | same
    · exact ⟨.empty, by simp [TransactionState.getCode, empty]⟩
    · exact code _ (.inl written)
    · rw [same]
      exact code _ (.inr (available x))
  · have account : b.getPreStateAccount x = a.getPreStateAccount x := by
      simp only [TransactionState.getPreStateAccount, TransactionState.getPreStateAccountOptional,
        h.1]
    rw [account]
    exact code _ (.inr (available x))

/-! ## A step -/

/-- A pair of states that keeps the origin of the code hashes keeps the block state and the code. -/
private theorem keepsCodeOrigin_hasCodes {a b : TransactionState} (h : KeepsCodeOrigin a b) :
    b.blockState = a.blockState ∧ (HasCodes a → HasCodes b) ∧ (HasPreCodes a → HasPreCodes b) :=
  ⟨h.1, h.availability⟩

/-- Each part of a step keeps the block state, and keeps the code of each account available.

That holds for the accounts of the state and for those before the transaction. -/
theorem stepRules_hasCodes :
    StepRules fork (fun a b : Evm fork Meter => b.state.blockState = a.state.blockState ∧
      (HasCodes a.state → HasCodes b.state) ∧ (HasPreCodes a.state → HasPreCodes b.state)) :=
  let k := stepRules_keepsCodeOrigin (fork := fork) (Meter := Meter)
  { trans := fun hab hbc => ⟨hbc.1.trans hab.1, fun h => hbc.2.1 (hab.2.1 h),
      fun h => hbc.2.2 (hab.2.2 h)⟩
    static := fun h => keepsCodeOrigin_hasCodes (k.static h)
    sstore := fun _ _ _ _ h => keepsCodeOrigin_hasCodes (k.sstore _ _ _ _ h)
    tstore := fun _ _ _ _ => keepsCodeOrigin_hasCodes (k.tstore _ _ _ _)
    log := fun log hs hsub hm hc => keepsCodeOrigin_hasCodes (k.log log hs hsub hm hc)
    selfdestruct := fun beneficiary refund h =>
      keepsCodeOrigin_hasCodes (k.selfdestruct beneficiary refund h)
    incrementNonce := fun _ _ hn h => keepsCodeOrigin_hasCodes (k.incrementNonce _ _ hn h)
    incorporate := fun h => by
      rw [state_incorporateChild]
      exact h }

/-! ## Messages -/

/-- The state that a message enters keeps the code of each account of the state it is sent from.

That holds for the accounts of the state and for those before the transaction. -/
theorem hasCodes_entered {message : Message fork} {state entry : TransactionState}
    {substate entrySubstate : Substate}
    (h : Entered fork message state substate entry entrySubstate) :
    (HasCodes state → HasCodes entry) ∧ (HasPreCodes state → HasPreCodes entry) :=
  (keepsCodeOrigin_entered h).availability

/-- The preparation of a creation keeps the code of each account available.

That holds for the accounts of the state and for those before the transaction. -/
theorem hasCodes_prepareCreation {state prepared : TransactionState} {address : Address}
    (h : prepareCreation fork state address = .ok prepared) :
    (HasCodes state → HasCodes prepared) ∧ (HasPreCodes state → HasPreCodes prepared) :=
  (keepsCodeOrigin_prepareCreation h).availability

/-- Every successful call and creation keeps the code of each account available. -/
theorem processMessage_hasCodes [LawfulGasMeter Meter]
    -- The gas of the message, at any fork.
    (n : Nat) :
    -- The first part covers every call, with any message, state, substate and meter.
    (∀ (message : Message fork) (state : TransactionState) (substate : Substate) (meter : Meter)
      -- The meter holds at most the gas of the message.
      (held : GasMeter.gasHeld meter ≤ message.gas),
      -- The message has the gas `n`.
      message.gas = n →
      -- The call succeeds and ends with `ended`.
      ∀ ended, processMessage fork message state substate meter held = .ok ended →
        -- If the state holds the code of every account, so does the state at the end.
        (HasCodes state → HasCodes ended.val.state) ∧
          -- If it holds the code of every account before the transaction, so does the end.
          (HasPreCodes state → HasPreCodes ended.val.state)) ∧
    -- The second part covers every creation, with any message, state, substate and meter.
    (∀ (message : Message fork) (state : TransactionState) (substate : Substate) (meter : Meter)
      -- The meter holds at most the gas of the message.
      (held : GasMeter.gasHeld meter ≤ message.gas),
      -- The message has the gas `n`.
      message.gas = n →
      -- The creation succeeds and ends with `ended`.
      ∀ ended, processCreateMessage fork message state substate meter held = .ok ended →
        -- If the state holds the code of every account, so does the state at the end.
        (HasCodes state → HasCodes ended.val.state) ∧
          -- If it holds the code of every account before the transaction, so does the end.
          (HasPreCodes state → HasPreCodes ended.val.state)) :=
  -- Both parts follow from the origin of the code hashes, which each call and creation keeps.
  ⟨fun _ _ _ _ _ _ _ h => (keepsCodeOrigin_processMessage h).availability,
    fun _ _ _ _ _ _ _ h => (keepsCodeOrigin_processCreateMessage h).availability⟩

/-- A successful call keeps the code of each account available. -/
theorem hasCodes_processMessage [LawfulGasMeter Meter] {message : Message fork}
    {state : TransactionState} {substate : Substate} {meter : Meter}
    {held : GasMeter.gasHeld meter ≤ message.gas} {ended}
    (h : processMessage fork message state substate meter held = .ok ended)
    (available : HasCodes state) : HasCodes ended.val.state :=
  ((processMessage_hasCodes message.gas).1 message state substate meter held rfl ended h).1
    available

/-- A successful call keeps the code of each account before the transaction available. -/
theorem hasPreCodes_processMessage [LawfulGasMeter Meter] {message : Message fork}
    {state : TransactionState} {substate : Substate} {meter : Meter}
    {held : GasMeter.gasHeld meter ≤ message.gas} {ended}
    (h : processMessage fork message state substate meter held = .ok ended)
    (available : HasPreCodes state) : HasPreCodes ended.val.state :=
  ((processMessage_hasCodes message.gas).1 message state substate meter held rfl ended h).2
    available

/-- A successful creation keeps the code of each account available. -/
theorem hasCodes_processCreateMessage [LawfulGasMeter Meter] {message : Message fork}
    {state : TransactionState} {substate : Substate} {meter : Meter}
    {held : GasMeter.gasHeld meter ≤ message.gas} {ended}
    (h : processCreateMessage fork message state substate meter held = .ok ended)
    (available : HasCodes state) : HasCodes ended.val.state :=
  ((processMessage_hasCodes message.gas).2 message state substate meter held rfl ended h).1
    available

/-- A successful creation keeps the code of each account before the transaction available. -/
theorem hasPreCodes_processCreateMessage [LawfulGasMeter Meter] {message : Message fork}
    {state : TransactionState} {substate : Substate} {meter : Meter}
    {held : GasMeter.gasHeld meter ≤ message.gas} {ended}
    (h : processCreateMessage fork message state substate meter held = .ok ended)
    (available : HasPreCodes state) : HasPreCodes ended.val.state :=
  ((processMessage_hasCodes message.gas).2 message state substate meter held rfl ended h).2
    available

end EthLib.Execution.Evm
