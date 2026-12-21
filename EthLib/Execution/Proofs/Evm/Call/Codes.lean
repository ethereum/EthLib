module

public import EthLib.Execution.Proofs.Evm.Call.CodeOrigin
public import EthLib.Execution.Proofs.State.CodeAvailability

/-!
# Proofs: every message keeps the code of each account available

The code of an account is available when the state holds the code under its code hash.

A state that keeps the origin of the code hashes of an earlier state keeps the code available.

So every call and creation keeps the code of each account available.

The same holds for the accounts before the transaction, since the block state stays.
-/

@[expose] public section

namespace EthLib.Execution.Evm

open EthLib.Base (Address Fork Hash32)
open EthLib.Execution.State (EMPTY_CODE_HASH TransactionState)
open EthLib.Execution.Transactions (HasCodes HasPreCodes)

variable {fork : Fork} {Meter : Type} [GasMeter Meter]

/-! ## The origin of the code hashes -/

/-- A state that keeps the origin of the code hashes of an earlier state finds some of its codes.

It finds the code of each hash that it wrote or whose code the earlier state finds. -/
private theorem KeepsCodeOrigin.getCode {a b : TransactionState} (h : KeepsCodeOrigin a b)
    {hash : Hash32} (available : hash ∈ b.codeWrites ∨ ∃ code, a.getCode hash = .ok code) :
    ∃ code, b.getCode hash = .ok code := by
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

/-- A state that keeps the origin of the code hashes of a state that holds every code holds it. -/
theorem KeepsCodeOrigin.hasCodes {a b : TransactionState}
    -- The state `b` keeps the block state, the written code hashes and the code origin of `a`.
    (h : KeepsCodeOrigin a b)
    -- The state `a` holds the code of every account.
    (available : HasCodes a) :
    -- So does `b`.
    HasCodes b := by
  intro x
  rcases h.2.2 x with empty | written | same
  · exact ⟨.empty, by simp [TransactionState.getCode, empty]⟩
  · exact h.getCode (.inl written)
  · rw [same]
    exact h.getCode (.inr (available x))

/-- A state that keeps the origin of the code hashes keeps every code before the transaction. -/
theorem KeepsCodeOrigin.hasPreCodes {a b : TransactionState}
    -- The state `b` keeps the block state, the written code hashes and the code origin of `a`.
    (h : KeepsCodeOrigin a b)
    -- The state `a` holds the code of every account before the transaction.
    (available : HasPreCodes a) :
    -- So does `b`.
    HasPreCodes b := by
  intro x
  have account : b.getPreStateAccount x = a.getPreStateAccount x := by
    simp only [TransactionState.getPreStateAccount, TransactionState.getPreStateAccountOptional,
      h.1]
  rw [account]
  exact h.getCode (.inr (available x))

/-! ## A step -/

/-- Keeping the origin of the code hashes keeps the block state and code availability. -/
private theorem keepsCodeOrigin_hasCodes {a b : TransactionState} (h : KeepsCodeOrigin a b) :
    b.blockState = a.blockState ∧ (HasCodes a → HasCodes b) ∧ (HasPreCodes a → HasPreCodes b) :=
  ⟨h.1, h.hasCodes, h.hasPreCodes⟩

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
  have keeps := keepsCodeOrigin_entered h
  ⟨keeps.hasCodes, keeps.hasPreCodes⟩

/-- The preparation of a creation keeps the code of each account available.

That holds for the accounts of the state and for those before the transaction. -/
theorem hasCodes_prepareCreation {state prepared : TransactionState} {address : Address}
    (h : prepareCreation fork state address = .ok prepared) :
    (HasCodes state → HasCodes prepared) ∧ (HasPreCodes state → HasPreCodes prepared) :=
  have keeps := keepsCodeOrigin_prepareCreation h
  ⟨keeps.hasCodes, keeps.hasPreCodes⟩

/-- A successful call keeps the code of each account available. -/
theorem hasCodes_processMessage [LawfulGasMeter Meter] {message : Message fork}
    {state : TransactionState} {substate : Substate} {meter : Meter}
    {held : GasMeter.gasHeld meter ≤ message.gas} {ended}
    (h : processMessage fork message state substate meter held = .ok ended)
    (available : HasCodes state) : HasCodes ended.val.state :=
  (keepsCodeOrigin_processMessage h).hasCodes available

/-- A successful call keeps the code of each account before the transaction available. -/
theorem hasPreCodes_processMessage [LawfulGasMeter Meter] {message : Message fork}
    {state : TransactionState} {substate : Substate} {meter : Meter}
    {held : GasMeter.gasHeld meter ≤ message.gas} {ended}
    (h : processMessage fork message state substate meter held = .ok ended)
    (available : HasPreCodes state) : HasPreCodes ended.val.state :=
  (keepsCodeOrigin_processMessage h).hasPreCodes available

/-- A successful creation keeps the code of each account available. -/
theorem hasCodes_processCreateMessage [LawfulGasMeter Meter] {message : Message fork}
    {state : TransactionState} {substate : Substate} {meter : Meter}
    {held : GasMeter.gasHeld meter ≤ message.gas} {ended}
    (h : processCreateMessage fork message state substate meter held = .ok ended)
    (available : HasCodes state) : HasCodes ended.val.state :=
  (keepsCodeOrigin_processCreateMessage h).hasCodes available

/-- A successful creation keeps the code of each account before the transaction available. -/
theorem hasPreCodes_processCreateMessage [LawfulGasMeter Meter] {message : Message fork}
    {state : TransactionState} {substate : Substate} {meter : Meter}
    {held : GasMeter.gasHeld meter ≤ message.gas} {ended}
    (h : processCreateMessage fork message state substate meter held = .ok ended)
    (available : HasPreCodes state) : HasPreCodes ended.val.state :=
  (keepsCodeOrigin_processCreateMessage h).hasPreCodes available

end EthLib.Execution.Evm
