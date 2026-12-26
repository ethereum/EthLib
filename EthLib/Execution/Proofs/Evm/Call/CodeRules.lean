module

public import EthLib.Execution.Proofs.Evm.Call.CodeOrigin

/-!
# Proofs: a message writes only code that meets the rules of its fork

From Spurious Dragon, a creation deploys at most the code-size cap of its fork ([EIP-170][eip170]).

[EIP-7954][eip7954] raises that cap at Glamsterdam.

From London, a creation never deploys code that starts with the byte `0xEF`, by [EIP-3541][eip3541].

From Hegotá, SETSELFDELEGATE writes an indicator of [EIP-7851][eip7851], which starts with `0xEF`.

Each code that a call or a creation writes was written before it, or meets the rules of its fork.

From Hegotá, it may also be such an indicator.

[eip170]: https://eips.ethereum.org/EIPS/eip-170#specification
[eip3541]: https://eips.ethereum.org/EIPS/eip-3541#specification
[eip7954]: https://github.com/ethereum/EIPs/blob/255a0b123e449404e1fa8c732cd14a5afda3ca2b/EIPS/eip-7954.md#specification
[eip7851]: https://github.com/ethereum/EIPs/blob/870c91f28b184b0d2202b796a16a3b32ec56d355/EIPS/eip-7851.md#setselfdelegate
-/

@[expose] public section

namespace EthLib.Execution.Evm

open EthLib.Base (Address Fork Hash32)
open EthLib.Cryptography.Hash.Keccak (keccak256)
open EthLib.Execution.State (TransactionState)

variable {fork : Fork} {Meter : Type} [GasMeter Meter]

/-! ## The rules and a relation of states -/

/-- A code meets the rules of a deployed code at `fork`.

From Spurious Dragon, it holds at most the code-size cap of the fork.

From London, it does not start with the byte `0xEF`. -/
def CodeRules (fork : Fork) (code : ByteArray) : Prop :=
  (∀ cap, maxCodeSize fork = some cap → code.size ≤ cap) ∧
    (.london ≤ fork → code[0]? ≠ some 0xef)

/-- A code that a message may write at `fork`.

It meets the rules of a deployed code, or from Hegotá it is an indicator of EIP-7851.

Its delegate is not the zero address, for which SETSELFDELEGATE halts. -/
def MessageCodeRules (fork : Fork) (code : ByteArray) : Prop :=
  CodeRules fork code ∨ (.hegota ≤ fork ∧
    ∃ delegate, delegate ≠ NULL_ADDRESS ∧ code = ecdsaDisabledIndicator delegate)

/-- Each code that the second state has written is written in the first, or meets `P`. -/
def KeepsCodeRules (P : ByteArray → Prop) (tx tx' : TransactionState) : Prop :=
  ∀ (codeHash : Hash32) (code : ByteArray), tx'.codeWrites[codeHash]? = some code →
    tx.codeWrites[codeHash]? = some code ∨ P code

namespace KeepsCodeRules

variable {P : ByteArray → Prop}

/-- Two states with the same written codes keep the rules. -/
theorem of_codeWrites {tx tx' : TransactionState} (h : tx'.codeWrites = tx.codeWrites) :
    KeepsCodeRules P tx tx' :=
  fun _ _ hc => .inl (h ▸ hc)

/-- A state keeps the rules of its own written codes. -/
theorem refl (tx : TransactionState) : KeepsCodeRules P tx tx :=
  of_codeWrites rfl

/-- Two states in a row that each keep the rules keep them together. -/
theorem trans {a b c : TransactionState} (hab : KeepsCodeRules P a b)
    (hbc : KeepsCodeRules P b c) : KeepsCodeRules P a c := by
  intro codeHash code hc
  rcases hbc codeHash code hc with hb | hp
  · exact hab codeHash code hb
  · exact .inr hp

/-- A weaker predicate is kept wherever a stronger one is. -/
theorem mono {Q : ByteArray → Prop} (hPQ : ∀ code, P code → Q code) {tx tx' : TransactionState}
    (h : KeepsCodeRules P tx tx') : KeepsCodeRules Q tx tx' :=
  fun codeHash code hc => (h codeHash code hc).imp_right (hPQ code)

/-- A write of a code that meets the predicate keeps it. -/
theorem setCode {tx tx' : TransactionState} {address : Address} {code : ByteArray}
    (hP : P code) (h : tx.setCode fork address code = .ok tx') : KeepsCodeRules P tx tx' := by
  rcases codeWrites_setCode h with hw | ⟨_, hw⟩
  · exact of_codeWrites hw
  intro codeHash written hc
  rw [hw, Std.ExtTreeMap.getElem?_insert] at hc
  split at hc
  · cases hc
    exact .inr hP
  · exact .inl hc

/-- A store of a code that meets the predicate keeps it. -/
theorem storeCode {code : ByteArray} (hP : P code) (tx : TransactionState) :
    KeepsCodeRules P tx (tx.storeCode code) := by
  intro codeHash written hc
  dsimp only [TransactionState.storeCode] at hc
  -- Naming the hash at the key type of the code map lets the insert lemma match it.
  obtain ⟨k, hk⟩ : ∃ k : Hash32, k = keccak256 code := ⟨_, rfl⟩
  rw [← hk] at hc
  split at hc
  · exact .inl hc
  · rw [Std.ExtTreeMap.getElem?_insert] at hc
    split at hc
    · cases hc
      exact .inr hP
    · exact .inl hc

/-- The record of an indicator of EIP-7851 keeps a predicate that the indicator meets. -/
theorem selfDelegate {authority delegate : Address}
    (hP : P (ecdsaDisabledIndicator delegate)) (tx : TransactionState) :
    KeepsCodeRules P tx (selfDelegateState tx authority delegate) := by
  intro codeHash written hc
  rw [codeWrites_selfDelegateState] at hc
  exact storeCode hP tx codeHash written hc

end KeepsCodeRules

/-! ## Steps of a frame -/

/-- The move of the balance of a self-destructing account keeps the written codes. -/
theorem codeWrites_selfdestructTransfer {tx tx' : TransactionState}
    {originator beneficiary : Address}
    (h : selfdestructTransfer fork tx originator beneficiary = .ok tx') :
    tx'.codeWrites = tx.codeWrites := by
  rcases selfdestructTransfer_eq_ok h with ⟨-, mid, h1, ⟨-, h⟩ | ⟨-, rfl⟩⟩ | ⟨-, mid, h1, h⟩
  · exact (codeWrites_modifyState h).trans
      (codeWrites_moveEther h1)
  · exact codeWrites_moveEther h1
  · exact (codeWrites_modifyState h).trans
      (codeWrites_modifyState h1)

/-- Each write of a step keeps the rules of the written codes.

From Hegotá, the predicate must hold of every indicator of EIP-7851 of a nonzero delegate. -/
theorem stepRules_keepsCodeRules (P : ByteArray → Prop)
    (indicators : .hegota ≤ fork → ∀ delegate, delegate ≠ NULL_ADDRESS →
      P (ecdsaDisabledIndicator delegate)) :
    StepRules fork (fun a b : Evm fork Meter => KeepsCodeRules P a.state b.state) where
  trans := KeepsCodeRules.trans
  static h := by
    refine .of_codeWrites ?_
    rw [h.tracker.rest]
    rfl
  sstore _ _ _ _ h _ := .of_codeWrites (codeWrites_setStorage h)
  tstore _ _ _ := .of_codeWrites rfl
  vouch _ _ _ := .of_codeWrites rfl
  log _ hs _ _ _ := by rw [hs]; exact .refl _
  selfdestruct _ _ h := by
    obtain ⟨run, rfl⟩ := finishSelfdestruct_steps h
    exact .of_codeWrites (codeWrites_selfdestructTransfer run.stateOk)
  incrementNonce _ _ _ h := .of_codeWrites (codeWrites_modifyState h)
  selfDelegate hf _ delegate _ _ _ hz := .selfDelegate (indicators hf delegate hz) _
  incorporate h := by rw [state_incorporateChild]; exact h

/-- A successful APPROVE writes no code, so it keeps the rules of the written codes. -/
theorem keepsCodeRules_approveStep {evm after : Evm fork Meter}
    (h : approveStep evm = .ok after) : KeepsCodeRules P evm.state after.state :=
  rel_approveStep (P := KeepsCodeRules P) (fun _ => .refl _) KeepsCodeRules.trans
    (fun h => .of_codeWrites (codeWrites_modifyState h))
    (fun h => .of_codeWrites (codeWrites_modifyState h)) h

/-! ## Messages -/

/-- The state that a message enters has the written codes of its sender state. -/
private theorem codeWrites_entered {message : Message fork}
    {state entry : TransactionState} {substate entrySubstate : Substate}
    (hentry : Entered fork message state substate entry entrySubstate) :
    entry.codeWrites = state.codeWrites := by
  have hstart : (startState fork message state).codeWrites = state.codeWrites := by
    rcases startState_cases message state with ⟨-, hs⟩ | ⟨-, hs⟩ <;> rw [hs]
    · exact codeWrites_touchAccount state message.currentTarget
  rcases hentry with ⟨-, rfl, -⟩ | ⟨-, hm, -⟩
  · exact hstart
  · exact (codeWrites_moveEther hm).trans hstart

/-- A rollback on error keeps the rules, when the frame keeps them. -/
private theorem keepsCodeRules_rollbackOnError {P : ByteArray → Prop}
    {snapshot : TransactionState} {ended : Evm fork Meter}
    (hk : KeepsCodeRules P snapshot ended.state) :
    KeepsCodeRules P snapshot (rollbackOnError snapshot ended).state := by
  rcases rollbackOnError_cases snapshot ended with ⟨-, hr⟩ | ⟨-, hr⟩ <;> rw [hr]
  -- A rollback puts back the written codes of a snapshot, so it writes no new code.
  · exact .of_codeWrites (sameWrites_restoreTxState ended.state snapshot).codeWrites
  · exact hk

/-- The preparation of a creation keeps the written codes. -/
private theorem codeWrites_prepareCreation {state prepared : TransactionState}
    {address : Address} (hp : prepareCreation fork state address = .ok prepared) :
    prepared.codeWrites = state.codeWrites := by
  rcases prepareCreation_eq_ok hp with ⟨-, hn⟩ | ⟨-, rfl⟩
  · unfold TransactionState.incrementNonce at hn
    exact (codeWrites_modifyState hn).trans rfl
  · rfl

/-- A deposit of code puts back the state before the creation, keeps the state, or writes code.

It writes only an output that meets the rules of its fork.

From Hegotá, it may instead point the account to a pending indicator, and write no code. -/
theorem depositCode_cases_rules {snapshot : TransactionState}
    -- The deposit succeeded.
    {evm after : Evm fork Meter} (h : depositCode fork snapshot evm = .ok after) :
    -- The state is the snapshot restored, or the state of the init code.
    after.state = evm.state.restoreTxState snapshot ∨ after.state = evm.state ∨
      -- Or the output meets the code rules and is written as code.
      (CodeRules fork evm.output ∧
        evm.state.setCode fork evm.message.currentTarget evm.output = .ok after.state) ∨
      -- Or the account takes the pending indicator, which is then cleared.
      ∃ codeHash, pendingIndicator fork evm = some codeHash ∧
        after.state = (evm.state.adoptCode evm.message.currentTarget codeHash).clearPendingCode
          evm.message.currentTarget := by
  unfold depositCode at h
  dsimp only at h
  split at h
  · cases h
    exact .inl rfl
  split at h
  · rename_i codeHash hp
    cases h
    rcases (depositIndicator_cases snapshot evm codeHash).2.2 with hs | hs
    · exact .inl hs
    · exact .inr (.inr (.inr ⟨codeHash, hp, hs⟩))
  split at h
  · cases h
    exact .inl rfl
  rename_i hprefix
  split at h
  · cases h
    exact .inl rfl
  split at h
  · cases h
    split
    · exact .inl rfl
    · exact .inr (.inl rfl)
  rename_i hsize
  split at h
  · cases h
    exact .inl rfl
  rename_i hcap
  obtain ⟨st, hst, h⟩ := Base.bind_ok_iff.mp h
  cases h
  refine .inr (.inr (.inl ⟨⟨fun cap hm => ?_, fun hl hb => hprefix ⟨hl, hb⟩⟩,
    Base.mapError_ok_iff.mp hst⟩))
  rw [hm] at hcap
  simpa using hcap

/-- A deposit of code keeps the rules from the state before the creation. -/
private theorem keepsCodeRules_depositCode {state prepared : TransactionState}
    {address : Address} {evm after : Evm fork Meter}
    (hp : prepareCreation fork state address = .ok prepared)
    (hk : KeepsCodeRules (MessageCodeRules fork) prepared evm.state)
    (hd : depositCode fork state evm = .ok after) :
    KeepsCodeRules (MessageCodeRules fork) state after.state := by
  have hprep : KeepsCodeRules (MessageCodeRules fork) state prepared :=
    .of_codeWrites (codeWrites_prepareCreation hp)
  rcases depositCode_cases_rules hd with hs | hs | ⟨hrules, hs⟩ | ⟨codeHash, -, hs⟩
  · rw [hs]
    exact .of_codeWrites (sameWrites_restoreTxState evm.state state).codeWrites
  · rw [hs]
    exact hprep.trans hk
  -- A message writes code only when a creation deploys it, and the deposit checks the rules first.
  · exact (hprep.trans hk).trans (.setCode (.inl hrules) hs)
  -- An indicator is deposited by its hash, which writes no code.
  · rw [hs]
    exact (hprep.trans hk).trans (.of_codeWrites (codeWrites_adoptCode _ _ _))

/-- By induction on gas, calls and creations keep the rules of the written codes. -/
private theorem keepsCodeRules_induction [LawfulGasMeter Meter]
    -- The gas of the message.
    (n : Nat) :
    -- The first part covers every call, with any message, state, substate and meter.
    (∀ (message : Message fork) (state : TransactionState) (substate : Substate) (meter : Meter)
      -- The meter holds at most the gas of the message.
      (held : GasMeter.gasHeld meter ≤ message.gas),
      -- The message has the gas `n`.
      message.gas = n →
      -- The call ends with `ended`.
      ∀ ended, processMessage fork message state substate meter held = .ok ended →
        -- Each code written at the end was written before, or meets the rules of the fork.
        KeepsCodeRules (MessageCodeRules fork) state ended.val.state) ∧
    -- The second part covers every creation, with any message, state, substate and meter.
    (∀ (message : Message fork) (state : TransactionState) (substate : Substate) (meter : Meter)
      -- The meter holds at most the gas of the message.
      (held : GasMeter.gasHeld meter ≤ message.gas),
      -- The message has the gas `n`.
      message.gas = n →
      -- The creation ends with `ended`.
      ∀ ended, processCreateMessage fork message state substate meter held = .ok ended →
        -- Each code written at the end was written before, or meets the rules of the fork.
        KeepsCodeRules (MessageCodeRules fork) state ended.val.state) :=
  (stepRules_keepsCodeRules (MessageCodeRules fork) fun hf delegate hz =>
      .inr ⟨hf, delegate, hz, rfl⟩).processMessage_of_approve
    keepsCodeRules_approveStep
    (M := fun _ state _ _ ended => KeepsCodeRules (MessageCodeRules fork) state ended.state)
    (fun hentry hrun => keepsCodeRules_rollbackOnError
      ((KeepsCodeRules.of_codeWrites (codeWrites_entered hentry)).trans hrun))
    (fun hp hm hd => keepsCodeRules_depositCode hp hm hd)
    (fun h => h) n

/-- Each code that a call writes was written before it, or meets the rules of its fork.

From Hegotá, it may also be an indicator of EIP-7851. -/
theorem keepsCodeRules_processMessage [LawfulGasMeter Meter] {message : Message fork}
    {state : TransactionState} {substate : Substate} {meter : Meter}
    {held : GasMeter.gasHeld meter ≤ message.gas}
    {ended : { evm : Evm fork Meter // GasMeter.gasHeld evm.gas ≤ message.gas }}
    (h : processMessage fork message state substate meter held = .ok ended) :
    KeepsCodeRules (MessageCodeRules fork) state ended.val.state :=
  (keepsCodeRules_induction message.gas).1 message state substate meter held rfl ended h

/-- Each code that a creation writes was written before it, or meets the rules of its fork.

From Hegotá, it may also be an indicator of EIP-7851. -/
theorem keepsCodeRules_processCreateMessage [LawfulGasMeter Meter] {message : Message fork}
    {state : TransactionState} {substate : Substate} {meter : Meter}
    {held : GasMeter.gasHeld meter ≤ message.gas}
    {ended : { evm : Evm fork Meter // GasMeter.gasHeld evm.gas ≤ message.gas }}
    (h : processCreateMessage fork message state substate meter held = .ok ended) :
    KeepsCodeRules (MessageCodeRules fork) state ended.val.state :=
  (keepsCodeRules_induction message.gas).2 message state substate meter held rfl ended h

end EthLib.Execution.Evm
