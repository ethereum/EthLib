module

public import EthLib.Execution.Proofs.Evm.Call.BurnRun
public import EthLib.Execution.Proofs.Evm.Call.StorageAt

/-!
# Proofs: an invariant of the storage of a contract holds over every message

Take an account that holds a given code, and an invariant of its storage.

If each call that runs that code there keeps the invariant, so does every message.

The message must start from the invariant, and run that code when it goes to the account.

No frame of its run may output another code with the Keccak-256 hash of the given code.
-/

@[expose] public section

namespace EthLib.Execution.Evm

open EthLib.Base (Address Bytes32 Fork U256)
open EthLib.Execution.State (Account EMPTY_ACCOUNT EMPTY_CODE_HASH StateError TransactionState)
open EthLib.Execution.State.TransactionState
open Cryptography.Hash.Keccak (keccak256)

variable {fork : Fork} {Meter : Type} [GasMeter Meter]

/-! ## The code of the account -/

/-- The account at `address` holds `code`.

Its code hash is the hash of `code`, and the state keeps `code` under that hash. -/
def HoldsCode (address : Address) (code : ByteArray) (tx : TransactionState) : Prop :=
  (tx.getAccount address).codeHash = keccak256 code ∧ tx.getCode (keccak256 code) = .ok code

/-- What the proofs ask of the code of the contract.

Its hash is not that of the empty code, and it names no delegate. -/
structure CodeHyp (code : ByteArray) : Prop where
  /-- The hash of the code is not the hash of the empty code. -/
  hash_ne : keccak256 code ≠ EMPTY_CODE_HASH
  /-- The code is no delegation indicator, at any fork. -/
  noDelegate : ∀ fork, delegatedAddress fork code = none

/-- `other` is a code other than `code` with the Keccak-256 hash of `code`: a collision. -/
def Collides (code other : ByteArray) : Prop :=
  other ≠ code ∧ keccak256 other = keccak256 code

/-- No indicator of EIP-7851 collides with `code`.

It is an assumption on Keccak-256: it fails only for an explicit collision.

From Hegotá, SETSELFDELEGATE of EIP-7851 stores such an indicator under its hash. -/
def IndicatorsApartFrom (code : ByteArray) : Prop :=
  ∀ delegate, ¬Collides code (ecdsaDisabledIndicator delegate)

/-- A frame outputs no code that collides with `code`.

It fails only for an explicit collision of Keccak-256. -/
def FrameApart (code : ByteArray) (reached : Evm fork Meter) : Prop :=
  ¬Collides code reached.output

/-- No frame that a run from `start` reaches outputs a code that collides with `code`.

Each code that a creation deposits is the output of such a frame. -/
def NoCollision (code : ByteArray) (start : BurnStart fork Meter) : Prop :=
  ReachesAll (FrameApart code) start

/-- The code names no delegate at any fork. -/
theorem CodeHyp.noDelegateAt {code : ByteArray} (hyp : CodeHyp code) :
    (if fork ≥ .pectra then delegatedAddress fork code else none) = none := by
  split
  · exact hyp.noDelegate fork
  · rfl

/-- The code is not empty. -/
theorem CodeHyp.size_ne {code : ByteArray} (hyp : CodeHyp code) : code.size ≠ 0 := by
  intro h
  apply hyp.hash_ne
  have : code = .empty := by
    cases code with
    | mk data =>
      simp only [ByteArray.size] at h
      rw [Array.size_eq_zero_iff] at h
      subst h
      rfl
  rw [this]
  rfl

/-- The empty code, which an exceptional halt outputs, does not collide with the code. -/
theorem CodeHyp.not_collides_empty {code : ByteArray} (hyp : CodeHyp code) :
    ¬Collides code .empty := fun h =>
  hyp.hash_ne (h.2.symm.trans rfl)

/-- The code is no delegation indicator. -/
theorem CodeHyp.not_valid {code : ByteArray} (hyp : CodeHyp code) :
    isValidDelegation code = false := by
  have h := hyp.noDelegate .frontier
  unfold delegatedAddress at h
  split at h
  · cases h
  · have hn := ‹¬isDelegation .frontier code = true›
    simp only [isDelegation, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, not_or] at hn
    simpa using hn.1

/-- A change keeps the code of `address` and its storage, when the account holds `code`. -/
def KeepsAt (address : Address) (code : ByteArray) (tx tx' : TransactionState) : Prop :=
  HoldsCode address code tx →
    HoldsCode address code tx' ∧ tx'.getStorage address = tx.getStorage address

namespace KeepsAt

variable {address : Address} {code : ByteArray} {tx tx' tx'' : TransactionState}

/-- A state keeps itself. -/
theorem refl (tx : TransactionState) : KeepsAt address code tx tx :=
  fun h => ⟨h, rfl⟩

/-- Two changes that keep the account keep it together. -/
theorem trans (h : KeepsAt address code tx tx') (h' : KeepsAt address code tx' tx'') :
    KeepsAt address code tx tx'' := fun hold =>
  let ⟨hold', hs⟩ := h hold
  let ⟨hold'', hs'⟩ := h' hold'
  ⟨hold'', hs'.trans hs⟩

/-- A state with the same account, codes and storage at `address` keeps it. -/
theorem of_eq (hacc : tx'.getAccount address = tx.getAccount address)
    (hcode : ∀ codeHash, tx'.getCode codeHash = tx.getCode codeHash)
    (hstorage : tx'.getStorage address = tx.getStorage address) : KeepsAt address code tx tx' :=
  fun ⟨h1, h2⟩ => ⟨⟨hacc ▸ h1, (hcode _).trans h2⟩, hstorage⟩

end KeepsAt

variable {address : Address} {code : ByteArray} {tx tx' : TransactionState}

/-- A change of an account that keeps its code hash keeps the account that holds `code`.

It may delete an account only when it leaves it empty, and an account with code is never empty. -/
theorem keepsAt_modifyState (hyp : CodeHyp code) {other : Address}
    {f : Account → Except StateError Account}
    (hf : ∀ account account', f account = .ok account' → account'.codeHash = account.codeHash)
    (h : tx.modifyState fork other f = .ok tx') : KeepsAt address code tx tx' := by
  intro ⟨hhash, hcode⟩
  obtain ⟨account, hacc, hself, hother⟩ := modifyState_eq_ok h
  have hhash' : (tx'.getAccount address).codeHash = keccak256 code := by
    by_cases ho : address = other
    · subst ho
      rw [hself, hf _ _ hacc, hhash]
    · rw [hother address ho, hhash]
  refine ⟨⟨hhash', by rw [getCode_modifyState h]; exact hcode⟩, funext fun key => ?_⟩
  rw [getStorage_modifyState h]
  -- The account at `address` stays, since it holds code.
  rw [ite_eq_right]
  rintro ⟨rfl, hnone⟩
  have : (tx'.getAccount address).codeHash = EMPTY_CODE_HASH := by
    simp [getAccount, hnone, EMPTY_ACCOUNT]
  exact hyp.hash_ne (hhash'.symm.trans this)

/-- A move of ether keeps the account that holds `code`. -/
theorem keepsAt_moveEther (hyp : CodeHyp code) {sender recipient : Address} {amount : U256}
    (h : tx.moveEther fork sender recipient amount = .ok tx') : KeepsAt address code tx tx' := by
  unfold moveEther at h
  obtain ⟨mid, h1, h2⟩ := Base.bind_ok_iff.mp h
  exact (keepsAt_modifyState hyp (fun _ _ hd => by rw [Account.debit_frame hd]) h1).trans
    (keepsAt_modifyState hyp (fun _ _ hc => by rw [Account.credit_frame hc]) h2)

/-- New ether keeps the account that holds `code`. -/
theorem keepsAt_createEther (hyp : CodeHyp code) {other : Address} {amount : U256}
    (h : tx.createEther fork other amount = .ok tx') : KeepsAt address code tx tx' :=
  keepsAt_modifyState hyp (fun _ _ hc => by rw [Account.credit_frame hc]) h

/-- A new balance keeps the account that holds `code`. -/
theorem keepsAt_setAccountBalance (hyp : CodeHyp code) {other : Address} {amount : U256}
    (h : tx.setAccountBalance fork other amount = .ok tx') : KeepsAt address code tx tx' :=
  keepsAt_modifyState hyp (fun _ _ hc => by cases hc; rfl) h

/-- A rise of a nonce keeps the account that holds `code`. -/
theorem keepsAt_incrementNonce (hyp : CodeHyp code) {other : Address}
    (h : tx.incrementNonce fork other = .ok tx') : KeepsAt address code tx tx' :=
  keepsAt_modifyState hyp (fun _ _ hc => by cases hc; rfl) h

/-- A write of storage at another address keeps the account that holds `code`. -/
theorem keepsAt_setStorage {other : Address} {key : Bytes32} {value : U256}
    (h : tx.setStorage other key value = .ok tx') (hne : address ≠ other) :
    KeepsAt address code tx tx' :=
  .of_eq (by simp only [getAccount, getAccountOptional_setStorage h]) (getCode_setStorage h)
    (funext fun _ => getStorage_setStorage_of_ne h (.inl hne))

/-- An adoption of code at another address keeps the account that holds `code`. -/
theorem keepsAt_adoptCode {other : Address} {codeHash : EthLib.Base.Hash32}
    (hne : address ≠ other) : KeepsAt address code tx (tx.adoptCode other codeHash) :=
  .of_eq (by simp only [getAccount, getAccountOptional_adoptCode_of_ne tx codeHash hne])
    (fun _ => by
      obtain ⟨h1, -, h3, -⟩ := adoptCode_fields tx other codeHash
      simp only [getCode, h1, h3])
    (getStorage_adoptCode tx other codeHash address)

/-- New code at another address keeps the account that holds `code`, if they do not collide.

A code with the hash of `code` is then `code`. -/
theorem keepsAt_setCode (hyp : CodeHyp code) {other : Address} {code' : ByteArray}
    (h : tx.setCode fork other code' = .ok tx') (hne : address ≠ other)
    (apart : ¬Collides code code') : KeepsAt address code tx tx' := by
  intro ⟨hhash, hcode⟩
  obtain ⟨-, hother⟩ := getAccount_setCode h
  refine ⟨⟨by simp only [getAccount, hother address hne]; exact hhash, ?_⟩, ?_⟩
  · by_cases hk : keccak256 code = keccak256 code'
    · have hsame : code' = code := Classical.byContradiction fun hc => apart ⟨hc, hk.symm⟩
      rw [hsame] at h
      exact getCode_setCode_self h hyp.hash_ne
    · rw [getCode_setCode_of_ne h hk]
      exact hcode
  · -- The new code changes only the account at `other`, so it keeps the storage at `address`.
    funext key
    dsimp only [setCode, storeCode] at h
    split at h
    · rw [getStorage_modifyState h, ite_eq_right fun hc => hne hc.1]
    · rw [getStorage_modifyState h, ite_eq_right fun hc => hne hc.1]
      rfl

/-- A successful move of the balance of a destroyed account keeps the account that holds `code`. -/
theorem keepsAt_selfdestructTransfer (hyp : CodeHyp code) {originator beneficiary : Address}
    (h : selfdestructTransfer fork tx originator beneficiary = .ok tx') :
    KeepsAt address code tx tx' := by
  rcases selfdestructTransfer_eq_ok h with ⟨-, mid, h1, ⟨-, h⟩ | ⟨-, rfl⟩⟩ | ⟨-, mid, h1, h⟩
  · exact (keepsAt_moveEther hyp h1).trans (keepsAt_setAccountBalance hyp h)
  · exact keepsAt_moveEther hyp h1
  · exact (keepsAt_createEther hyp h1).trans (keepsAt_setAccountBalance hyp h)

omit [GasMeter Meter] in
/-- A state that only adds reads keeps the account that holds `code`. -/
theorem keepsAt_staticStep {a b : Evm fork Meter} (h : StaticStep a b) :
    KeepsAt address code a.state b.state :=
  .of_eq (getAccount_of_staticStep h address)
    (fun codeHash => by rw [h.tracker.rest]; rfl)
    (funext fun key => (h.state address List.not_mem_nil).2.1 key)

/-- An account that holds code is never the address of a new contract. -/
theorem HoldsCode.not_deployable (hyp : CodeHyp code) (h : HoldsCode address code tx) :
    tx.accountDeployable address = false := by
  unfold accountDeployable
  have : (tx.getAccount address).codeHash ≠ EMPTY_CODE_HASH := by rw [h.1]; exact hyp.hash_ne
  simp [this]

/-- An account that holds code is not empty. -/
theorem HoldsCode.not_empty (hyp : CodeHyp code) {tx : TransactionState}
    (h : HoldsCode address code tx) : tx.accountExistsAndIsEmpty address = false := by
  cases he : tx.accountExistsAndIsEmpty address
  · rfl
  · have hsome := (accountExistsAndIsEmpty_iff_eq_some tx address).mp he
    have : (tx.getAccount address).codeHash = EMPTY_CODE_HASH := by
      simp [getAccount, hsome, EMPTY_ACCOUNT]
    exact absurd (h.1.symm.trans this) hyp.hash_ne

/-- The preparation of a creation at another address keeps the account that holds `code`. -/
theorem keepsAt_prepareCreation (hyp : CodeHyp code) {target : Address}
    (h : prepareCreation fork tx target = .ok tx') (hne : address ≠ target) :
    KeepsAt address code tx tx' := by
  have wipe : KeepsAt address code tx ((tx.destroyStorage target).markAccountCreated target) :=
    .of_eq rfl
      (fun _ => rfl) (funext fun key => getStorage_destroyStorage_of_ne tx hne key)
  rcases prepareCreation_eq_ok h with ⟨-, h⟩ | ⟨-, rfl⟩
  · exact wipe.trans (keepsAt_incrementNonce hyp h)
  · exact wipe

/-- The state that a message enters keeps the account that holds `code`. -/
theorem keepsAt_entered (hyp : CodeHyp code) {message : Message fork}
    {state entry : TransactionState} {substate entrySubstate : Substate}
    (h : Entered fork message state substate entry entrySubstate) :
    KeepsAt address code state entry := by
  -- A touch gives an account only to an address with none, and the account at `address` exists.
  have start : KeepsAt address code state (startState fork message state) := by
    intro hold
    rcases startState_cases message state with ⟨-, hs⟩ | ⟨-, hs⟩ <;> rw [hs]
    · unfold touchAccount
      split
      · exact ⟨hold, rfl⟩
      · rename_i hnot
        refine ⟨⟨?_, hold.2⟩, rfl⟩
        by_cases ho : address = message.currentTarget
        · exfalso
          apply hnot
          rw [← ho]
          have hne : (state.getAccount address).codeHash ≠ EMPTY_CODE_HASH := by
            rw [hold.1]; exact hyp.hash_ne
          unfold accountExists
          cases hacc : state.getAccountOptional address
          · simp [getAccount, hacc, EMPTY_ACCOUNT] at hne
          · simp
        · simp only [getAccount, getAccountOptional_setAccount_of_ne _ _ ho]
          exact hold.1
    · exact ⟨hold, rfl⟩
  rcases h with ⟨-, rfl, -⟩ | ⟨-, moved, -⟩
  · exact start
  · exact start.trans (keepsAt_moveEther hyp moved)

/-- A rollback to a snapshot on the same block state gives back the account and the storage. -/
theorem keepsAt_restoreTxState {tx snapshot : TransactionState}
    (hblockState : tx.blockState = snapshot.blockState) :
    KeepsAt address code snapshot (tx.restoreTxState snapshot) :=
  .of_eq (by simp only [getAccount, getAccountOptional_restoreTxState hblockState])
    (getCode_restoreTxState hblockState) (funext (getStorage_restoreTxState hblockState address))

/-! ## The steps of frames at other accounts -/

/-- The record of an indicator of EIP-7851 keeps the account that holds `code`.

The indicator must not collide with `code`. -/
theorem keepsAt_selfDelegateState (hyp : CodeHyp code) (authority delegate : Address)
    (apart : ¬Collides code (ecdsaDisabledIndicator delegate)) :
    KeepsAt address code tx (selfDelegateState tx authority delegate) := by
  intro ⟨hhash, hcode⟩
  obtain ⟨hp, -, hsw, -, hsc, -, -, -⟩ := selfDelegateState_fields tx authority delegate
  refine ⟨⟨by rw [getAccount_selfDelegateState]; exact hhash, ?_⟩, ?_⟩
  · by_cases hk : keccak256 code = keccak256 (ecdsaDisabledIndicator delegate)
    · have hsame : ecdsaDisabledIndicator delegate = code :=
        Classical.byContradiction fun hc => apart ⟨hc, hk.symm⟩
      have hne := hyp.hash_ne
      rw [hk] at hne ⊢
      rw [getCode_selfDelegateState_self tx authority delegate hne, hsame]
    · rw [getCode_selfDelegateState_of_ne tx authority delegate hk]
      exact hcode
  · funext key
    unfold TransactionState.getStorage
    rw [hsw, hsc, hp]

/-- Each step of a frame at another account keeps the account that holds `code`.

From Hegotá, no indicator of EIP-7851 may collide with `code`. -/
theorem stepRules_keepsAt (hyp : CodeHyp code)
    (indicators : .hegota ≤ fork → IndicatorsApartFrom code) :
    StepRules fork (fun a b : Evm fork Meter => b.message = a.message ∧
      (a.message.currentTarget ≠ address → KeepsAt address code a.state b.state)) where
  trans hab hbc := ⟨hbc.1.trans hab.1, fun hne =>
    (hab.2 hne).trans (hbc.2 (by rw [hab.1]; exact hne))⟩
  static h := ⟨h.message, fun _ => keepsAt_staticStep h⟩
  -- SSTORE writes the storage of the account of the frame, which is another one.
  sstore _ _ _ _ h _ := ⟨rfl, fun hne => keepsAt_setStorage h (Ne.symm hne)⟩
  tstore _ _ _ := ⟨rfl, fun _ => .of_eq rfl (fun _ => rfl) rfl⟩
  vouch _ _ _ := ⟨rfl, fun _ => .of_eq rfl (fun _ => rfl) rfl⟩
  log _ hs _ hm _ := ⟨hm, fun _ => by rw [hs]; exact .refl _⟩
  selfdestruct _ _ h := ⟨message_finishSelfdestruct h, fun _ => by
    obtain ⟨run, rfl⟩ := finishSelfdestruct_steps h
    exact keepsAt_selfdestructTransfer hyp run.stateOk⟩
  incrementNonce _ _ _ h := ⟨rfl, fun _ => keepsAt_incrementNonce hyp h⟩
  selfDelegate hf evm delegate _ _ _ _ :=
    ⟨rfl, fun _ => keepsAt_selfDelegateState hyp _ delegate (indicators hf delegate)⟩
  incorporate h := ⟨message_incorporateChild _ _, fun hne => by
    rw [state_incorporateChild]
    exact h.2 hne⟩

/-- A run of a frame keeps its message, whatever the messages it sends do. -/
theorem message_runFrame [LawfulGasMeter Meter] {bound : Nat}
    {runChild : MessageRunner fork Meter bound} {evm after : Evm fork Meter}
    {within : GasMeter.gasHeld evm.gas ≤ bound}
    (h : runFrame (step fork) (step_decreases fork) bound runChild evm within = .ok after) :
    after.message = evm.message := by
  let T := stepRules_messageCode (fork := fork) (Meter := Meter)
  have r : after.message = evm.message ∧ after.code = evm.code := by
    refine rel_runFrame (Inv := fun _ => True) (C := fun _ _ _ => True)
      (R := fun a b : Evm fork Meter => b.message = a.message ∧ b.code = a.code) T.refl T.trans
      (fun _ _ => trivial) (fun evm error _ => T.static (staticStep_exceptionalHalt evm error))
      (fun {evm result} _ _ hstep => ?_) (fun _ _ _ _ _ _ => trivial) trivial h
    have k := StepRules.step_keepsMessageCode hstep
    cases result with
    | next after => exact k
    | child caller message resume =>
      refine ⟨k.1, fun child after hres _ => ?_⟩
      have same := sameContext_of_step_eq_child hstep hres
      exact ⟨by rw [same.message, message_incorporateChild, k.1.1],
        by rw [same.code, code_incorporateChild, k.1.2]⟩
  exact r.1

/-! ## Frames and messages -/

variable (address code)

/-- The storage of `address` meets `Inv`, and the account at `address` holds `code`. -/
def GoodAt (Inv : (Bytes32 → U256) → Prop) (tx : TransactionState) : Prop :=
  HoldsCode address code tx ∧ Inv (tx.getStorage address)

/-- A message at `address` is a call that runs `code`. -/
def RunsCode (message : Message fork) : Prop :=
  message.currentTarget = address → message.code = code ∧ message.target ≠ none

/-- What a call keeps: its message, the block, and the invariant when it may run there.

It also has a certificate of its run.

It keeps the invariant only when no frame of its run outputs a code that collides with `code`. -/
def CallGood (Inv : (Bytes32 → U256) → Prop) (message : Message fork)
    (state : TransactionState) (substate : Substate) (meter : Meter)
    (ended : Evm fork Meter) : Prop :=
  ended.message = message ∧ ended.state.blockState = state.blockState ∧
    (∃ log, RunBurns fork Meter (.call message state substate meter) ended log) ∧
    (NoCollision code (.call message state substate meter) →
      GoodAt address code Inv state → RunsCode address code message →
      GoodAt address code Inv ended.state)

/-- What a creation keeps: the block, and the invariant when it goes to another address.

It also has a certificate of its run.

It keeps the invariant only when no frame of its run outputs a code that collides with `code`.

It must run the code of no account, as every creation does. -/
def CreateGood (Inv : (Bytes32 → U256) → Prop) (message : Message fork)
    (state : TransactionState) (substate : Substate) (meter : Meter)
    (ended : Evm fork Meter) : Prop :=
  ended.state.blockState = state.blockState ∧
    (∃ log, RunBurns fork Meter (.create message state substate meter) ended log) ∧
    (NoCollision code (.create message state substate meter) →
      message.codeAddress = none → GoodAt address code Inv state →
      message.currentTarget ≠ address → GoodAt address code Inv ended.state)

/-- Each call that runs `code` at `address` keeps `Inv` of its storage, and the code.

It keeps them when it ends with no error, and when its message runs no precompile.

A frame that sends DELEGATECALL or CALLCODE to other code gets nothing from its runner. -/
def FramesKeepCode (fork : Fork) (Meter : Type) [GasMeter Meter] [LawfulGasMeter Meter]
    (Inv : (Bytes32 → U256) → Prop) : Prop :=
  ∀ {bound : Nat} {runChild : MessageRunner fork Meter bound},
    RunnerEnsures (ChildRelByKind (CallGood address code Inv) (CreateGood address code Inv))
      runChild →
    -- The frame is the start frame of a call to `address` that runs `code`.
    --
    -- It starts as a call starts it, from a state where the account holds `code`.
    --
    -- No frame that its run reaches outputs a code that collides with `code`.
    ∀ {message : Message fork} {state : TransactionState} {substate : Substate} {meter : Meter}
      {after : Evm fork Meter} {within : GasMeter.gasHeld meter ≤ bound},
      message.currentTarget = address → message.code = code → message.target ≠ none →
      precompileAddress fork message = none → GoodAt address code Inv state →
      NoCollision code (.frame (startFrame message state substate meter)) →
      runFrame (step fork) (step_decreases fork) bound runChild
        (startFrame message state substate meter) within = .ok after →
      after.error = none → GoodAt address code Inv after.state

variable {address code}

/-- A change that keeps the account keeps the invariant. -/
theorem GoodAt.of_keepsAt {Inv : (Bytes32 → U256) → Prop} {tx tx' : TransactionState}
    (h : GoodAt address code Inv tx) (k : KeepsAt address code tx tx') :
    GoodAt address code Inv tx' :=
  let ⟨hold, hs⟩ := k h.1
  ⟨hold, hs ▸ h.2⟩

/-- An approval keeps the invariant.

It raises the nonce of the sender, then sets the balance of the payer, by EIP-8141. -/
theorem GoodAt.of_attemptApproval {Inv : (Bytes32 → U256) → Prop} (hyp : CodeHyp code)
    {state state' : TransactionState} {view : FrameView} {pool pool' : Nat}
    {st st' : FrameTxState} {scope : Nat}
    (h : attemptApproval fork state view pool st scope = .approved state' pool' st')
    (good : GoodAt address code Inv state) : GoodAt address code Inv state' := by
  rcases attemptApproval_approved h with hs | ⟨mid, target, value, hc, hb, -, -⟩
  · rw [hs]
    exact good
  exact (good.of_keepsAt (keepsAt_incrementNonce hyp hc)).of_keepsAt
    (keepsAt_setAccountBalance hyp hb)

/-- A successful APPROVE keeps the invariant.

It raises a nonce and sets a balance, by EIP-8141. -/
theorem GoodAt.of_approveStep {Inv : (Bytes32 → U256) → Prop} (hyp : CodeHyp code)
    {evm after : Evm fork Meter}
    (h : approveStep evm = .ok after) (good : GoodAt address code Inv evm.state) :
    GoodAt address code Inv after.state := by
  -- APPROVE writes only in the frame transaction of its message.
  rcases (approveStep_writes_view h).2 with ⟨hs, -⟩ | ⟨view, -, _, _, _, -, -, -, ha⟩
  · rw [hs]
    exact good
  exact good.of_attemptApproval hyp ha

variable [LawfulGasMeter Meter] {Inv : (Bytes32 → U256) → Prop}

omit [LawfulGasMeter Meter] in
/-- A message that a runner ends as `CallGood` and `CreateGood` say has a certificate. -/
theorem runBurns_of_childGood {caller child : Evm fork Meter} {message : Message fork}
    (hc : ChildRelByKind (CallGood address code Inv) (CreateGood address code Inv) caller
      message child) :
    ∃ log, RunBurns fork Meter (BurnStart.child caller message) child log := by
  unfold ChildRelByKind ChildRel at hc
  unfold BurnStart.child
  split at hc <;> rename_i htarget <;> simp only [htarget]
  · exact hc.2.2.1
  · exact hc.2.1

/-- A run of a frame at another account keeps the invariant and the code of `address`. -/
theorem goodAt_runFrame
    -- The hash of `code` is not that of the empty code, and `code` names no delegate.
    (hyp : CodeHyp code)
    -- From Hegotá, no indicator of EIP-7851 collides with `code`.
    (indicators : .hegota ≤ fork → IndicatorsApartFrom code)
    -- The runner of the messages that the frame sends.
    {bound : Nat}
    {runChild : MessageRunner fork Meter bound}
    -- Each call and creation that the runner ends meets the relation of a good call or creation.
    (runs : RunnerEnsures (ChildRelByKind (CallGood address code Inv)
      (CreateGood address code Inv)) runChild)
    -- The frame, whose gas is within the bound of the runner, and the frame at the end of its run.
    {evm after : Evm fork Meter} {within : GasMeter.gasHeld evm.gas ≤ bound}
    (hne : evm.message.currentTarget ≠ address) (good : GoodAt address code Inv evm.state)
    (apart : NoCollision code (.frame evm))
    -- The run of the frame ends in `after`.
    (h : runFrame (step fork) (step_decreases fork) bound runChild evm within = .ok after) :
    -- At the end, the account at `address` holds `code`, and its storage meets `Inv`.
    GoodAt address code Inv after.state := by
  let T := stepRules_keepsAt (fork := fork) (Meter := Meter) (address := address) hyp indicators
  -- A frame at another account keeps the invariant, at each step and at APPROVE.
  let G : Evm fork Meter → Evm fork Meter → Prop := fun a b => b.message = a.message ∧
    (a.message.currentTarget ≠ address → GoodAt address code Inv a.state →
      GoodAt address code Inv b.state)
  have conv : ∀ {a b : Evm fork Meter}, (b.message = a.message ∧
      (a.message.currentTarget ≠ address → KeepsAt address code a.state b.state)) → G a b :=
    fun h => ⟨h.1, fun hne g => g.of_keepsAt (h.2 hne)⟩
  have U : StepRules fork G :=
    { trans := fun hab hbc => ⟨hbc.1.trans hab.1, fun hne g =>
        hbc.2 (by rw [hab.1]; exact hne) (hab.2 hne g)⟩
      static := fun h => conv (T.static h)
      sstore := fun e k v st h hr => conv (T.sstore e k v st h hr)
      tstore := fun e k v => conv (T.tstore e k v)
      vouch := fun e k v => conv (T.vouch e k v)
      log := fun l hs hsub hm hc => conv (T.log l hs hsub hm hc)
      incrementNonce := fun e st hn h => conv (T.incrementNonce e st hn h)
      selfDelegate := fun hf e d c hc hd hz => conv (T.selfDelegate hf e d c hc hd hz)
      incorporate := fun h => ⟨message_incorporateChild _ _, fun hne g => by
        rw [state_incorporateChild]
        exact h.2 hne g⟩
      selfdestruct := fun b r h => conv (T.selfdestruct b r h) }
  have steps := fun {e : Evm fork Meter} {result} (hstep : step fork e = .ok result) =>
    U.step_of_approve (fun _ ha => ⟨(approveStep_eq_ok ha).2.1,
      fun _ g => g.of_approveStep hyp ha⟩) hstep
  revert hne good apart h
  refine runFrame_induct
    (motive := fun evm _ r => evm.message.currentTarget ≠ address →
      GoodAt address code Inv evm.state → NoCollision code (.frame evm) → r = .ok after →
      GoodAt address code Inv after.state)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ evm within
  · intro _ _ _ _ _ _ _ _ _ h
    cases h
  · -- An exceptional halt adds only reads.
    intro e _ _ error _ _ hne good _ h
    cases h
    exact good.of_keepsAt ((T.static (staticStep_exceptionalHalt e error)).2 hne)
  · intro e _ running next hstep _ ih hne good apart h
    have k := steps hstep
    exact ih (by rw [k.1]; exact hne) (k.2 hne good)
      (fun r hr => apart r (.next running hstep hr)) h
  · intro _ _ _ _ _ _ _ _ _ _ _ _ _ h
    cases h
  · intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h
    cases h
  · -- A resume that halts adds only reads.
    intro e _ _ _ _ _ _ _ _ _ _ error _ _ hne good _ h
    cases h
    exact good.of_keepsAt ((T.static (staticStep_exceptionalHalt e error)).2 hne)
  · intro e _ running caller message resume hstep _ child _ hran after resumed _ ih hne good
      apart h
    have k := (steps hstep).1
    have gcaller : GoodAt address code Inv caller.state := k.2 hne good
    have hc := runs caller message _ _ hran
    -- No frame of the run of the message outputs a code that collides.
    have childApart : NoCollision code (BurnStart.child caller message) :=
      fun r hr => apart r (.childRun running hstep hr)
    obtain ⟨middle, run⟩ := runBurns_of_childGood hc
    have same := sameContext_of_step_eq_child hstep resumed
    have hstate : after.state = child.state := by rw [same.state, state_incorporateChild]
    have hmessage : after.message = e.message := by
      rw [same.message, message_incorporateChild, k.1]
    refine ih (by rw [hmessage]; exact hne) ?_
      (fun r hr => apart r (.childTail running hstep run resumed hr)) h
    rw [hstate]
    unfold ChildRelByKind ChildRel at hc
    unfold BurnStart.child at childApart
    split at hc <;> rename_i htarget <;> simp only [htarget] at childApart
    · -- A call to `address` from another account runs the code that the account holds.
      refine hc.2.2.2 childApart gcaller fun hat => ⟨?_, by simp [htarget]⟩
      refine step_eq_child_callsCode hstep (by simp [htarget]) (by rw [hat]; exact Ne.symm hne)
        code ?_ hyp.noDelegateAt
      rw [hat, good.1.1]
      exact good.1.2
    · -- A creation never goes to `address`, which holds code.
      refine hc.2.2 childApart (step_eq_child_codeAddress hstep htarget) gcaller
        fun hat => ?_
      have hd := step_eq_child_deployable hstep htarget
      rw [hat, good.1.not_deployable hyp] at hd
      cases hd
  · intro _ _ _ _ good _ h
    cases h
    exact good

omit [LawfulGasMeter Meter] in
/-- A deposit of code at another address keeps the invariant, after an init code that keeps it. -/
theorem goodAt_depositCode
    -- The hash of `code` is not that of the empty code, and `code` names no delegate.
    (hyp : CodeHyp code)
    -- The message, the state before and after its preparation, the substate and the meter.
    {message : Message fork}
    {state prepared : TransactionState} {substate : Substate} {meter : Meter}
    -- The frame that ends the init code, the frame after the deposit, and a log of burns.
    {evm after : Evm fork Meter} {log : BurnLog}
    -- The init code runs from the prepared state to the frame `evm`, with that log.
    (run : RunBurns fork Meter (.call message prepared substate meter) evm log)
    -- The frame `evm` carries the message.
    (hmessage : evm.message = message)
    -- The frame `evm` keeps the block state.
    (hblockState : evm.state.blockState = state.blockState)
    -- No frame that the init code reaches outputs a code that collides with `code`.
    (apart : NoCollision code (.call message prepared substate meter))
    -- The init code runs the code of no account.
    (hcode : message.codeAddress = none)
    -- The creation goes to an address other than `address`.
    (hne : message.currentTarget ≠ address)
    -- Before the preparation, the account at `address` holds `code`, and its storage meets `Inv`.
    (good : GoodAt address code Inv state)
    -- The same holds when the init code ends.
    (hgood : GoodAt address code Inv evm.state)
    -- The deposit of code gives the frame `after`.
    (hd : depositCode fork state evm = .ok after) :
    -- After the deposit, the account at `address` holds `code`, and its storage meets `Inv`.
    GoodAt address code Inv after.state := by
  -- A deposit after an error rolls the state back.
  by_cases herr : evm.error = none
  · rcases (depositCode_cases hd).2.2 with hs | hs | hs | ⟨codeHash, -, hs⟩
    · rw [hs]
      exact good.of_keepsAt (keepsAt_restoreTxState hblockState)
    · rw [hs]
      exact hgood
    -- The code that the deposit writes is `code`, or has another hash.
    · have selected : precompileAddress fork message = none := by
        simp [precompileAddress, hcode]
      have plain : message.codeAddress.filter (isProtocolVerifier fork) = none := by
        simp [hcode]
      have hout := apart evm (run.reaches_of_call selected plain herr)
      rw [hmessage] at hs
      exact hgood.of_keepsAt (keepsAt_setCode hyp hs (Ne.symm hne) hout)
    -- An indicator is deposited by its hash, at another address.
    · rw [hs, hmessage]
      exact hgood.of_keepsAt (keepsAt_adoptCode (Ne.symm hne))
  · have hs : after.state = evm.state.restoreTxState state := by
      unfold depositCode at hd
      have hsome : evm.error.isSome = true := Option.isSome_iff_ne_none.mpr herr
      simp only [hsome, ↓reduceIte] at hd
      cases hd
      rfl
    rw [hs]
    exact good.of_keepsAt (keepsAt_restoreTxState hblockState)

/-- Every call and creation that returns a frame keeps the invariant and the code of `address`.

No frame of the run may output a code that collides with `code`.

From Hegotá, no indicator of EIP-7851 may collide with `code`. -/
theorem goodAt_processMessage_induction (hyp : CodeHyp code)
    (indicators : .hegota ≤ fork → IndicatorsApartFrom code)
    -- A frame that runs `code` at `address` and ends without error keeps `Inv` and the code.
    (frames : FramesKeepCode address code fork Meter Inv)
    -- The gas of the message.
    (n : Nat) :
    -- Every call with gas `n` that returns a frame meets the relation of a good call.
    (∀ (message : Message fork) (state : TransactionState) (substate : Substate) (meter : Meter)
      (held : GasMeter.gasHeld meter ≤ message.gas), message.gas = n →
      ∀ ended, processMessage fork message state substate meter held = .ok ended →
        CallGood address code Inv message state substate meter ended.val) ∧
    -- Every creation with gas `n` that returns a frame meets the relation of a good creation.
    (∀ (message : Message fork) (state : TransactionState) (substate : Substate) (meter : Meter)
      (held : GasMeter.gasHeld meter ≤ message.gas), message.gas = n →
      ∀ ended, processCreateMessage fork message state substate meter held = .ok ended →
        CreateGood address code Inv message state substate meter ended.val) := by
  -- A frame keeps its message and the block, has a certificate, and keeps the invariant.
  --
  -- Only start frames of messages need the invariant, since a call starts its frame there.
  let F : Evm fork Meter → Evm fork Meter → Prop := fun evm after =>
    after.message = evm.message ∧ after.state.blockState = evm.state.blockState ∧
      (∃ log, RunBurns fork Meter (.body evm) after log) ∧
      ∀ (message : Message fork) (entry : TransactionState) (substate : Substate) (meter : Meter),
        evm = startFrame message entry substate meter →
        (precompileAddress fork evm.message = none → NoCollision code (.frame evm)) →
        GoodAt address code Inv entry → RunsCode address code message →
        after.error = none → GoodAt address code Inv after.state
  have kept : ∀ {a b : Evm fork Meter}, StaticStep a b →
      (∃ log, RunBurns fork Meter (.body a) b log) → F a b := fun h burns =>
    ⟨h.message, h.blockState, burns, fun _ _ _ _ he _ good _ _ =>
      (he ▸ good : GoodAt address code Inv _).of_keepsAt (keepsAt_staticStep h)⟩
  refine processMessage_frame_byKind (F := F) (Mcall := CallGood address code Inv)
    (Mcreate := CreateGood address code Inv)
    (fun {bound runChild evm after within} runs hpre hplain h => ?_)
    (fun evm selected plain skipped => kept (.of_sameContext ⟨rfl, rfl, rfl, rfl⟩)
      ⟨_, .skipPrecompile evm _ selected plain skipped⟩)
    (fun selected plain enabled h => kept (staticStep_runPrecompile h)
      ⟨_, .precompile selected plain enabled h⟩)
    (fun evm selected skipped => kept (.of_sameContext ⟨rfl, rfl, rfl, rfl⟩)
      ⟨_, .verifierSkip evm selected skipped⟩)
    (fun evm selected enabled => kept (staticStep_exceptionalHalt evm _)
      ⟨_, .verifierHalt evm selected enabled⟩)
    (fun {message state entry substate entrySubstate meter ended} hentry hrun => ?_)
    (fun {message state prepared substate meter evm after} hp hm hd => ?_) n
  · -- Each message keeps the block state, has a certificate, and keeps the invariant when it may.
    have blockStates : KeepsBlockState runChild := by
      intro caller message lt ended hran
      have hc := runs caller message lt ended hran
      unfold ChildRelByKind ChildRel at hc
      split at hc
      · exact hc.2.1
      · exact hc.1
    obtain ⟨log, run⟩ := runBurns_runFrame
      (fun caller message lt ended hran =>
        runBurns_of_childGood (runs caller message lt ended hran)) h
    refine ⟨message_runFrame h, blockState_runFrame blockStates h,
      ⟨log, .bodyFrame hpre hplain run⟩,
      fun message entry substate meter he apart good hruns herr => ?_⟩
    have apart' := apart hpre
    subst he
    by_cases hat : message.currentTarget = address
    · exact frames runs hat (hruns hat).1 (hruns hat).2 hpre good apart' h herr
    · exact goodAt_runFrame hyp indicators runs hat good apart' h
  · -- A call ends in its frame, or in the state it is sent from after a failure.
    obtain ⟨hmessage, hp, ⟨log, run⟩, hgood⟩ := hrun
    have hblockState : ended.state.blockState = state.blockState := hp.trans
      (blockState_entered hentry)
    refine ⟨(message_rollbackOnError state ended).trans hmessage,
      (blockState_rollbackOnError state ended).trans hblockState, ⟨_, .call hentry run hblockState⟩,
      fun apart good hruns => ?_⟩
    rcases rollbackOnError_cases state ended with ⟨-, hr⟩ | ⟨hok, hr⟩ <;> rw [hr]
    · exact good.of_keepsAt (keepsAt_restoreTxState hblockState)
    · exact hgood message entry entrySubstate meter rfl
        (fun hpre r hr => apart r (.call hentry (.body hpre hr)))
        (good.of_keepsAt (keepsAt_entered hyp hentry)) hruns hok
  · -- A creation at another address prepares it, runs its init code, then deposits the code.
    obtain ⟨hmessage, hp', ⟨log, run⟩, hgood⟩ := hm
    have hblockState : evm.state.blockState = state.blockState := hp'.trans
      (blockState_prepareCreation hp)
    refine ⟨(blockState_depositCode hd).trans hblockState, ?_, fun apart hcode good hne => ?_⟩
    · rcases (depositCode_cases hd).2.2 with rolled | kept | coded | ⟨codeHash, -, adopted⟩
      · exact ⟨_, .createRollback hp run hd rolled hblockState⟩
      · exact ⟨_, .createKeep hp run hd (.inl kept)⟩
      · exact ⟨_, .createKeep hp run hd (.inr (.inl coded))⟩
      · exact ⟨_, .createKeep hp run hd (.inr (.inr ⟨codeHash, adopted⟩))⟩
    have runApart : NoCollision code (.call message prepared substate meter) :=
      fun r hr => apart r (.create hp hr)
    exact goodAt_depositCode hyp run hmessage hblockState runApart hcode hne good
      (hgood runApart (good.of_keepsAt (keepsAt_prepareCreation hyp hp (Ne.symm hne)))
        fun hat => absurd hat hne) hd


/-- A call that returns a frame keeps the invariant and the code of `address`. -/
theorem goodAt_processMessage
    -- The hash of `code` is not that of the empty code, and `code` names no delegate.
    (hyp : CodeHyp code)
    (indicators : .hegota ≤ fork → IndicatorsApartFrom code)
    -- A frame that runs `code` at `address` and ends without error keeps `Inv` and the code.
    (frames : FramesKeepCode address code fork Meter Inv)
    -- The message `message` starts from `state` and `substate`, with the meter `meter`.
    {message : Message fork}
    {state : TransactionState} {substate : Substate} {meter : Meter}
    -- The meter holds at most the gas of the message.
    {held : GasMeter.gasHeld meter ≤ message.gas} {ended}
    -- The call runs to the frame `ended`.
    (h : processMessage fork message state substate meter held = .ok ended)
    -- No frame that the run of the call reaches outputs a code that collides with `code`.
    (apart : NoCollision code (.call message state substate meter))
    -- At the start, the account at `address` holds `code`, and its storage meets `Inv`.
    (good : GoodAt address code Inv state)
    -- A message at `address` is a call that runs `code`.
    (runs : RunsCode address code message) :
    -- At the end, the account at `address` holds `code`, and its storage meets `Inv`.
    GoodAt address code Inv ended.val.state :=
  ((goodAt_processMessage_induction hyp indicators frames message.gas).1 message state substate
    meter held rfl ended h).2.2.2 apart good runs

/-- A creation elsewhere that returns a frame keeps the invariant and the code of `address`. -/
theorem goodAt_processCreateMessage
    -- The hash of `code` is not that of the empty code, and `code` names no delegate.
    (hyp : CodeHyp code)
    (indicators : .hegota ≤ fork → IndicatorsApartFrom code)
    -- A frame that runs `code` at `address` and ends without error keeps `Inv` and the code.
    (frames : FramesKeepCode address code fork Meter Inv)
    -- The message `message` starts from `state` and `substate`, with the meter `meter`.
    {message : Message fork}
    {state : TransactionState} {substate : Substate} {meter : Meter}
    -- The meter holds at most the gas of the message.
    {held : GasMeter.gasHeld meter ≤ message.gas} {ended}
    -- At any fork, the creation runs to the frame `ended`, which may have halted with an error.
    (h : processCreateMessage fork message state substate meter held = .ok ended)
    -- No frame that the run of the creation reaches outputs a code that collides with `code`.
    (apart : NoCollision code (.create message state substate meter))
    -- The creation runs the code of no account.
    (hcode : message.codeAddress = none)
    -- At the start, the account at `address` holds `code`, and its storage meets `Inv`.
    (good : GoodAt address code Inv state)
    -- The creation goes to an address other than `address`.
    (hne : message.currentTarget ≠ address) :
    -- At the end, the account at `address` holds `code`, and its storage meets `Inv`.
    GoodAt address code Inv ended.val.state :=
  ((goodAt_processMessage_induction hyp indicators frames message.gas).2 message state substate
    meter held rfl ended h).2.2 apart hcode good hne

end EthLib.Execution.Evm
