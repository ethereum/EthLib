module

public import EthLib.Execution.Proofs.Evm.Call.Codes
public import EthLib.Execution.Proofs.Evm.Call.NonceOrCode

/-!
# Proofs: every message keeps each account at an indicator of EIP-7851

An account holds an indicator when its code hash is the hash of an indicator of EIP-7851.

The state must also hold a code under that hash.

A message changes the code hash only of an account that it creates.

A creation goes only to an account with no code, so not to one that holds an indicator.

SETSELFDELEGATE changes no account.

SETSELFDELEGATE may change the delegate of such an account, never its marker.

The write of the pending code hashes gives only hashes of indicators.

So every call and every creation keeps each account that holds an indicator.

That holds whether or not the message ends with an error.

No indicator may have the hash of the empty code.

[EIP-7851][eip7851] makes a disabled key final.

[eip7851]: https://github.com/ethereum/EIPs/blob/870c91f28b184b0d2202b796a16a3b32ec56d355/EIPS/eip-7851.md#specification
-/

@[expose] public section

namespace EthLib.Execution.Evm

open EthLib.Base (Address Fork Hash32)
open EthLib.Cryptography.Hash.Keccak (keccak256)
open EthLib.Execution.State (Account EMPTY_CODE_HASH StateError TransactionState)
open EthLib.Execution.Transactions (IndicatorsNotEmpty PendingCodesValid)

variable {fork : Fork} {Meter : Type} [GasMeter Meter]

/-! ## Accounts that hold an indicator -/

/-- The account at `address` has the code hash of an indicator of EIP-7851.

The state holds a code under that hash. -/
def HoldsIndicator (tx : TransactionState) (address : Address) : Prop :=
  ∃ delegate, (tx.getAccount address).codeHash = keccak256 (ecdsaDisabledIndicator delegate) ∧
    ∃ code, tx.getCode (keccak256 (ecdsaDisabledIndicator delegate)) = .ok code

/-- Each account that holds an indicator in `tx` holds one in `tx'`. -/
def KeepsIndicators (tx tx' : TransactionState) : Prop :=
  ∀ address, HoldsIndicator tx address → HoldsIndicator tx' address

/-- Every state keeps its own indicators. -/
theorem KeepsIndicators.refl (tx : TransactionState) : KeepsIndicators tx tx :=
  fun _ h => h

/-- Two changes that keep the indicators keep them together. -/
theorem KeepsIndicators.trans {a b c : TransactionState} (hab : KeepsIndicators a b)
    (hbc : KeepsIndicators b c) : KeepsIndicators a c :=
  fun address h => hbc address (hab address h)

/-! ## States with the same code hashes -/

/-- Each account of `tx'` has its code hash in `tx`, and each code of `tx` stays in `tx'`. -/
private def SameCodes (tx tx' : TransactionState) : Prop :=
  (∀ address, (tx'.getAccount address).codeHash = (tx.getAccount address).codeHash) ∧
    ∀ hash code, tx.getCode hash = .ok code → ∃ code', tx'.getCode hash = .ok code'

/-- Every state has its own code hashes. -/
private theorem SameCodes.refl (tx : TransactionState) : SameCodes tx tx :=
  ⟨fun _ => rfl, fun _ code h => ⟨code, h⟩⟩

/-- Two changes that keep the code hashes keep them together. -/
private theorem SameCodes.trans {a b c : TransactionState} (hab : SameCodes a b)
    (hbc : SameCodes b c) : SameCodes a c :=
  ⟨fun address => (hbc.1 address).trans (hab.1 address), fun hash code h =>
    let ⟨code', h'⟩ := hab.2 hash code h
    hbc.2 hash code' h'⟩

/-- A change that keeps the code hashes keeps each indicator. -/
private theorem SameCodes.keeps {tx tx' : TransactionState} (h : SameCodes tx tx') :
    KeepsIndicators tx tx' := fun address ⟨delegate, hhash, code, hcode⟩ =>
  ⟨delegate, (h.1 address).trans hhash, h.2 _ code hcode⟩

/-- A state with the same accounts and codes keeps the code hashes. -/
private theorem sameCodes_of_eq {tx tx' : TransactionState}
    (hacc : ∀ address, tx'.getAccount address = tx.getAccount address)
    (hcode : ∀ hash, tx'.getCode hash = tx.getCode hash) : SameCodes tx tx' :=
  ⟨fun address => by rw [hacc], fun hash code h => ⟨code, (hcode hash).trans h⟩⟩

/-- A change of an account that keeps its code hash keeps every code hash. -/
private theorem sameCodes_modifyState {tx tx' : TransactionState} {address : Address}
    {f : Account → Except StateError Account}
    (hf : ∀ account account', f account = .ok account' → account'.codeHash = account.codeHash)
    (h : tx.modifyState fork address f = .ok tx') : SameCodes tx tx' := by
  obtain ⟨account, hfa, hself, hother⟩ := TransactionState.modifyState_eq_ok h
  refine ⟨fun other => ?_, fun hash code hc => ⟨code, ?_⟩⟩
  · by_cases ho : other = address
    · subst ho
      rw [hself, hf _ _ hfa]
    · rw [hother other ho]
  · rw [TransactionState.getCode_modifyState h]
    exact hc

/-- A move of ether keeps every code hash. -/
private theorem sameCodes_moveEther {tx tx' : TransactionState} {sender recipient : Address}
    {amount : Base.U256} (h : tx.moveEther fork sender recipient amount = .ok tx') :
    SameCodes tx tx' := by
  unfold TransactionState.moveEther at h
  obtain ⟨mid, h1, h2⟩ := Base.bind_ok_iff.mp h
  exact (sameCodes_modifyState (fun _ _ hd => by rw [Account.debit_frame hd]) h1).trans
    (sameCodes_modifyState (fun _ _ hc => by rw [Account.credit_frame hc]) h2)

/-- New ether keeps every code hash. -/
private theorem sameCodes_createEther {tx tx' : TransactionState} {address : Address}
    {amount : Base.U256} (h : tx.createEther fork address amount = .ok tx') : SameCodes tx tx' :=
  sameCodes_modifyState (fun _ _ hc => by rw [Account.credit_frame hc]) h

/-- A new balance keeps every code hash. -/
private theorem sameCodes_setAccountBalance {tx tx' : TransactionState} {address : Address}
    {amount : Base.U256} (h : tx.setAccountBalance fork address amount = .ok tx') :
    SameCodes tx tx' :=
  sameCodes_modifyState (fun _ _ hc => by cases hc; rfl) h

/-- A rise of a nonce keeps every code hash. -/
private theorem sameCodes_incrementNonce {tx tx' : TransactionState} {address : Address}
    (h : tx.incrementNonce fork address = .ok tx') : SameCodes tx tx' :=
  sameCodes_modifyState (fun _ _ hc => by cases hc; rfl) h

/-- A write of storage keeps every code hash. -/
private theorem sameCodes_setStorage {tx tx' : TransactionState} {address : Address}
    {key : Base.Bytes32} {value : Base.U256} (h : tx.setStorage address key value = .ok tx') :
    SameCodes tx tx' :=
  sameCodes_of_eq
    (fun _ => by simp only [TransactionState.getAccount,
      TransactionState.getAccountOptional_setStorage h])
    (TransactionState.getCode_setStorage h)

/-- A successful move of the balance of a destroyed account keeps every code hash. -/
private theorem sameCodes_selfdestructTransfer {tx tx' : TransactionState}
    {originator beneficiary : Address}
    (h : selfdestructTransfer fork tx originator beneficiary = .ok tx') : SameCodes tx tx' := by
  unfold selfdestructTransfer at h
  split at h
  · obtain ⟨mid, h1, h⟩ := Base.bind_ok_iff.mp h
    split at h
    · exact (sameCodes_moveEther h1).trans (sameCodes_setAccountBalance h)
    · cases h
      exact sameCodes_moveEther h1
  · obtain ⟨mid, h1, h⟩ := Base.bind_ok_iff.mp h
    exact (sameCodes_createEther h1).trans (sameCodes_setAccountBalance h)

/-- The record of an indicator of EIP-7851 keeps every code hash.

It changes no account, and stores the indicator under its hash. -/
private theorem sameCodes_selfDelegateState (tx : TransactionState) (authority delegate : Address) :
    SameCodes tx (selfDelegateState tx authority delegate) := by
  refine ⟨fun address => by rw [getAccount_selfDelegateState], fun hash code hc => ?_⟩
  rcases getCode_selfDelegateState tx authority delegate hash with he | ⟨-, -, he⟩
  · exact ⟨code, he.trans hc⟩
  · exact ⟨_, he⟩

/-- A rollback to a snapshot of the same block has the code hashes of the snapshot. -/
private theorem sameCodes_restoreTxState {tx snapshot : TransactionState}
    (hparent : tx.blockState = snapshot.blockState) :
    SameCodes snapshot (tx.restoreTxState snapshot) :=
  sameCodes_of_eq
    (fun _ => by simp only [TransactionState.getAccount,
      TransactionState.getAccountOptional_restoreTxState hparent])
    (TransactionState.getCode_restoreTxState hparent)

/-- The state that a message enters keeps every code hash.

A touch gives only an account with the hash of the empty code, where there was none. -/
private theorem sameCodes_entered {message : Message fork} {state entry : TransactionState}
    {substate entrySubstate : Substate}
    (h : Entered fork message state substate entry entrySubstate) : SameCodes state entry := by
  have start : SameCodes state (startState fork message state) := by
    unfold startState
    split
    · refine sameCodes_of_eq (fun address => ?_)
        (TransactionState.getCode_touchAccount state message.currentTarget)
      by_cases ho : address = message.currentTarget
      · subst ho
        exact TransactionState.getAccount_touchAccount_self state _
      · exact TransactionState.getAccount_touchAccount ho
    · exact .refl _
  rcases h with ⟨-, rfl, -⟩ | ⟨-, moved, -⟩
  · exact start
  · exact start.trans (sameCodes_moveEther moved)

/-- The preparation of a creation keeps every code hash. -/
private theorem sameCodes_prepareCreation {state prepared : TransactionState} {target : Address}
    (h : prepareCreation fork state target = .ok prepared) : SameCodes state prepared := by
  have wipe : SameCodes state ((state.destroyStorage target).markAccountCreated target) :=
    sameCodes_of_eq (fun _ => rfl) (fun _ => rfl)
  unfold prepareCreation at h
  split at h
  · exact wipe.trans (sameCodes_incrementNonce (Base.mapError_ok_iff.mp h))
  · cases h
    exact wipe

/-- A successful APPROVE keeps every code hash: it raises a nonce and sets a balance. -/
private theorem sameCodes_approveStep {evm after : Evm fork Meter}
    (h : approveStep evm = .ok after) : SameCodes evm.state after.state :=
  rel_approveStep SameCodes.refl SameCodes.trans sameCodes_incrementNonce
    sameCodes_setAccountBalance h

/-! ## A step -/

/-- Each write of a step keeps every code hash and every code. -/
private theorem stepRules_sameCodes :
    StepRules fork (fun a b : Evm fork Meter => SameCodes a.state b.state) where
  trans := SameCodes.trans
  static h := sameCodes_of_eq (getAccount_of_staticStep h) h.tracker.getCode
  sstore _ _ _ _ h _ := sameCodes_setStorage h
  tstore _ _ _ := sameCodes_of_eq (fun _ => rfl) (fun _ => rfl)
  vouch _ _ _ := sameCodes_of_eq (fun _ => rfl) (fun _ => rfl)
  log _ hs _ _ _ := by rw [hs]; exact .refl _
  selfdestruct _ _ h := by
    obtain ⟨⟨-, st, hst⟩, rfl⟩ := finishSelfdestruct_steps h
    exact sameCodes_selfdestructTransfer hst
  incrementNonce _ _ _ h := sameCodes_incrementNonce h
  selfDelegate _ evm delegate _ _ _ _ := sameCodes_selfDelegateState evm.state _ delegate
  incorporate h := by rw [state_incorporateChild]; exact h

/-- Each write of a step keeps each indicator. -/
private theorem stepRules_keepsIndicators :
    StepRules fork (fun a b : Evm fork Meter => KeepsIndicators a.state b.state) where
  trans := KeepsIndicators.trans
  static h := (stepRules_sameCodes.static h).keeps
  sstore e k v st h hr := (stepRules_sameCodes.sstore e k v st h hr).keeps
  tstore e k v := (stepRules_sameCodes.tstore e k v).keeps
  vouch e k v := (stepRules_sameCodes.vouch e k v).keeps
  log l hs hsub hm hc := (stepRules_sameCodes.log l hs hsub hm hc).keeps
  selfdestruct b r h := (stepRules_sameCodes.selfdestruct b r h).keeps
  incrementNonce e st hn h := (stepRules_sameCodes.incrementNonce e st hn h).keeps
  selfDelegate hf e d c hc hd hz := (stepRules_sameCodes.selfDelegate hf e d c hc hd hz).keeps
  incorporate h := by rw [state_incorporateChild]; exact h

/-! ## Messages -/

/-- A frame that keeps each indicator and the block, with its message and code. -/
private abbrev IndicatorsFrame (a b : Evm fork Meter) : Prop :=
  (KeepsIndicators a.state b.state ∧ b.state.blockState = a.state.blockState) ∧
    b.message = a.message ∧ b.code = a.code

/-- A call that keeps each indicator and the block, and ends with its own message. -/
private abbrev IndicatorsCall (message : Message fork) (state : TransactionState) (_ : Substate)
    (_ : Meter) (ended : Evm fork Meter) : Prop :=
  (KeepsIndicators state ended.state ∧ ended.state.blockState = state.blockState) ∧
    ended.message = message

/-- A creation that keeps the block, and each indicator when its address holds none. -/
private abbrev IndicatorsCreate (message : Message fork) (state : TransactionState) (_ : Substate)
    (_ : Meter) (ended : Evm fork Meter) : Prop :=
  ended.state.blockState = state.blockState ∧
    (¬HoldsIndicator state message.currentTarget → KeepsIndicators state ended.state)

/-- Each write of a step keeps each indicator and the block, with the message and the code. -/
private theorem stepRules_indicatorsFrame :
    StepRules fork (IndicatorsFrame (fork := fork) (Meter := Meter)) :=
  (stepRules_keepsIndicators.and stepRules_blockState).and stepRules_messageCode

/-- An address with the hash of the empty code holds no indicator. -/
private theorem not_holdsIndicator_of_empty (nonempty : IndicatorsNotEmpty)
    {tx : TransactionState} {address : Address}
    (h : (tx.getAccount address).codeHash = EMPTY_CODE_HASH) : ¬HoldsIndicator tx address :=
  fun ⟨delegate, hhash, _⟩ => nonempty delegate (hhash.symm.trans h)

/-- Each step keeps each indicator and the block, with the message and the code.

The address of a creation that the step sends holds no indicator, since it has no code. -/
private theorem indicatorsFrame_step (nonempty : IndicatorsNotEmpty) {evm : Evm fork Meter}
    {result : StepResult fork Meter} (h : step fork evm = .ok result) :
    StepResult.Keeps IndicatorsFrame (ChildRelByKind IndicatorsCall IndicatorsCreate) evm
      result := by
  have r := stepRules_indicatorsFrame.step_of_approve (fun _ ha =>
    ⟨⟨(sameCodes_approveStep ha).keeps, blockState_approveStep ha⟩, (approveStep_eq_ok ha).2.1,
      (approveStep_eq_ok ha).2.2.1⟩) h
  cases result with
  | next after => exact r
  | child caller message resume =>
    refine ⟨r.1, fun child after resumed hc => ?_⟩
    -- The step before the message keeps every code hash.
    have s : SameCodes evm.state caller.state :=
      (stepRules_sameCodes.step_of_approve (fun _ ha => sameCodes_approveStep ha) h).1
    have kc : KeepsIndicators caller.state child.state ∧
        child.state.blockState = caller.state.blockState := by
      unfold ChildRelByKind ChildRel at hc
      split at hc
      · exact hc.1
      · rename_i create
        refine ⟨hc.2 (not_holdsIndicator_of_empty nonempty ?_), hc.1⟩
        -- The address of a creation has no code before the step, so none after it.
        have hd := step_eq_child_deployable h create
        unfold TransactionState.accountDeployable at hd
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hd
        rw [s.1]
        exact hd.2
    have same := sameContext_of_step_eq_child h resumed
    have hs : after.state = child.state := same.state.trans (state_incorporateChild caller child)
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · rw [hs]
      exact r.1.1.1.trans kc.1
    · rw [hs]
      exact kc.2.trans r.1.1.2
    · rw [same.message, message_incorporateChild]
      exact r.1.2.1
    · rw [same.code, code_incorporateChild]
      exact r.1.2.2

/-- A call keeps each indicator and the block after its rollback, and ends with its message. -/
private theorem indicatorsCall_rollbackOnError {message : Message fork}
    {state entry : TransactionState} {substate entrySubstate : Substate} {meter : Meter}
    {ended : Evm fork Meter} (hentry : Entered fork message state substate entry entrySubstate)
    (hrun : IndicatorsFrame (startFrame message entry entrySubstate meter) ended) :
    IndicatorsCall message state substate meter (rollbackOnError state ended) := by
  have hparent : ended.state.blockState = state.blockState :=
    hrun.1.2.trans (blockState_entered hentry)
  refine ⟨⟨?_, (blockState_rollbackOnError state ended).trans hparent⟩,
    (message_rollbackOnError state ended).trans hrun.2.1⟩
  unfold rollbackOnError
  split
  · exact (sameCodes_restoreTxState hparent).keeps
  · exact (sameCodes_entered hentry).keeps.trans hrun.1.1

/-- A creation keeps the block after its deposit, and each indicator when its address holds none.

No indicator may have the hash of the empty code. -/
private theorem indicatorsCreate_depositCode (nonempty : IndicatorsNotEmpty)
    {message : Message fork} {state prepared : TransactionState} {substate : Substate}
    {meter : Meter} {evm after : Evm fork Meter}
    (hp : prepareCreation fork state message.currentTarget = .ok prepared)
    (hm : IndicatorsCall message prepared substate meter evm)
    (hd : depositCode fork state evm = .ok after) :
    IndicatorsCreate message state substate meter after := by
  have hparent : evm.state.blockState = state.blockState :=
    hm.1.2.trans (blockState_prepareCreation hp)
  refine ⟨(blockState_depositCode hd).trans hparent, fun target address hold => ?_⟩
  have hne : address ≠ message.currentTarget := fun he => target (he ▸ hold)
  have hold' : HoldsIndicator evm.state address :=
    hm.1.1 address ((sameCodes_prepareCreation hp).keeps address hold)
  rcases (depositCode_cases hd).2.2 with hs | hs | hs | ⟨codeHash, -, hs⟩
  · rw [hs]
    exact (sameCodes_restoreTxState hparent).keeps address hold
  · rw [hs]
    exact hold'
  · -- The deposit writes the account of the creation only, and stores one more code.
    rw [hm.2] at hs
    obtain ⟨delegate, hhash, code, hcode⟩ := hold'
    obtain ⟨-, hother⟩ := TransactionState.getAccount_setCode hs
    refine ⟨delegate, ?_, ?_⟩
    · simp only [TransactionState.getAccount, hother address hne]
      exact hhash
    · by_cases hk : keccak256 (ecdsaDisabledIndicator delegate) = keccak256 evm.output
      · rw [hk]
        refine ⟨_, TransactionState.getCode_setCode_self hs ?_⟩
        rw [← hk]
        exact nonempty delegate
      · exact ⟨code, (TransactionState.getCode_setCode_of_ne hs hk).trans hcode⟩
  · -- The deposit of an indicator points the account of the creation only, and stores no code.
    rw [hs, hm.2]
    obtain ⟨delegate, hhash, code, hcode⟩ := hold'
    refine ⟨delegate, ?_, code, ?_⟩
    · show ((evm.state.adoptCode message.currentTarget codeHash).getAccount address).codeHash = _
      unfold TransactionState.getAccount
      rw [TransactionState.getAccountOptional_adoptCode_of_ne _ _ hne]
      exact hhash
    · exact (Transactions.getCode_adoptCode _ _ _ _).trans hcode

/-- Every call and creation keeps each indicator, by strong induction on the gas of the message.

A creation must go to an address that holds no indicator. -/
private theorem processMessage_indicators_induction [LawfulGasMeter Meter]
    (nonempty : IndicatorsNotEmpty) (n : Nat) :
    (∀ (message : Message fork) (state : TransactionState) (substate : Substate) (meter : Meter)
      (held : GasMeter.gasHeld meter ≤ message.gas), message.gas = n →
      ∀ ended, processMessage fork message state substate meter held = .ok ended →
        IndicatorsCall message state substate meter ended.val) ∧
    (∀ (message : Message fork) (state : TransactionState) (substate : Substate) (meter : Meter)
      (held : GasMeter.gasHeld meter ≤ message.gas), message.gas = n →
      ∀ ended, processCreateMessage fork message state substate meter held = .ok ended →
        IndicatorsCreate message state substate meter ended.val) := by
  have T := stepRules_indicatorsFrame (fork := fork) (Meter := Meter)
  exact processMessage_rel_byKind (fork := fork) (Meter := Meter)
    (R := IndicatorsFrame) (Inv := fun _ => True) (Mcall := IndicatorsCall)
    (Mcreate := IndicatorsCreate)
    T.refl T.trans (fun _ _ => trivial)
    (fun evm error _ => T.static (staticStep_exceptionalHalt evm error))
    (fun _ h => indicatorsFrame_step nonempty h)
    (fun _ _ => T.sameContext ⟨rfl, rfl, rfl, rfl⟩)
    (fun h _ => T.static (staticStep_runPrecompile h))
    (fun hentry hrun => indicatorsCall_rollbackOnError hentry (hrun trivial))
    (fun hp hm hd => indicatorsCreate_depositCode nonempty hp hm hd)
    n

/-! ## The write of the pending code hashes -/

/-- The write of the pending code hashes keeps each account at an indicator.

Each pending hash is the hash of an indicator, and the state holds a code under it. -/
theorem keepsIndicators_writePendingCode {tx : TransactionState} (valid : PendingCodesValid tx) :
    KeepsIndicators tx (tx.writePendingCode fork) := by
  -- Each adoption keeps every code, and gives the hash of an indicator that the state holds.
  refine (TransactionState.writePendingCode_induction
    (P := fun t => (∀ hash, t.getCode hash = tx.getCode hash) ∧ KeepsIndicators tx t) fork
    ⟨fun _ => rfl, .refl tx⟩ (fun t address codeHash pending ⟨hcode, hkeep⟩ => ?_)
    (fun t ⟨hcode, hkeep⟩ => ⟨hcode, hkeep⟩)).2
  have hcode' : ∀ hash, (t.adoptCode address codeHash).getCode hash = tx.getCode hash := by
    intro hash
    obtain ⟨h1, -, h3, -⟩ := TransactionState.adoptCode_fields t address codeHash
    rw [← hcode hash]
    simp only [TransactionState.getCode, h1, h3]
  refine ⟨hcode', fun other hold => ?_⟩
  rcases TransactionState.adoptCode_cases t address codeHash with he | ⟨account, hacc, -, he⟩
  · rw [he]
    exact hkeep other hold
  by_cases ho : other = address
  · -- The adopted hash is the hash of an indicator that the state holds.
    subst ho
    obtain ⟨⟨delegate, rfl⟩, code, hc⟩ := valid other codeHash pending
    refine ⟨delegate, ?_, code, (hcode' _).trans hc⟩
    rw [he]
    rw [TransactionState.getAccount, TransactionState.getAccountOptional_setAccount_self]
    rfl
  · obtain ⟨delegate, hhash, code, hc⟩ := hkeep other hold
    refine ⟨delegate, ?_, code, (hcode' _).trans ((hcode _).symm.trans hc)⟩
    rw [he]
    simp only [TransactionState.getAccount,
      TransactionState.getAccountOptional_setAccount_of_ne _ _ ho]
    exact hhash

/-! ## Messages -/

/-- A call keeps each account at an indicator, whether or not it ends with an error.

No indicator may have the hash of the empty code. -/
theorem keepsIndicators_processMessage [LawfulGasMeter Meter] (nonempty : IndicatorsNotEmpty)
    {message : Message fork} {state : TransactionState} {substate : Substate} {meter : Meter}
    {held : GasMeter.gasHeld meter ≤ message.gas} {ended}
    (h : processMessage fork message state substate meter held = .ok ended) :
    KeepsIndicators state ended.val.state :=
  ((processMessage_indicators_induction nonempty message.gas).1 message state substate meter held
    rfl ended h).1.1

/-- A creation keeps each account at an indicator, whether or not it ends with an error.

Its address must hold no indicator, as an address with no code does.

No indicator may have the hash of the empty code. -/
theorem keepsIndicators_processCreateMessage [LawfulGasMeter Meter] (nonempty : IndicatorsNotEmpty)
    {message : Message fork} {state : TransactionState} {substate : Substate} {meter : Meter}
    {held : GasMeter.gasHeld meter ≤ message.gas} {ended}
    (target : ¬HoldsIndicator state message.currentTarget)
    (h : processCreateMessage fork message state substate meter held = .ok ended) :
    KeepsIndicators state ended.val.state :=
  ((processMessage_indicators_induction nonempty message.gas).2 message state substate meter held
    rfl ended h).2 target

end EthLib.Execution.Evm
