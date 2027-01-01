module

public import EthLib.Execution.Proofs.Blocks.NoEmptyAccount
import EthLib.Execution.Proofs.Blocks.Ommers
import EthLib.Execution.Proofs.Blocks.Rewards
import EthLib.Execution.Proofs.Transactions.Replay

/-!
# Proofs: from Spurious Dragon, no block but a DAO Fork block adds an empty account

From Spurious Dragon, [EIP-161][eip161] deletes the empty touched accounts after each transaction.

So before Paris, a block that passes its transition adds no empty account.

The DAO Fork block is left out: its transfer of [EIP-779][eip779] may leave accounts empty.

From Paris, the same holds of every block, and [EIP-7523][eip7523] allows no empty account.

[eip161]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-161.md#specification
[eip779]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-779.md#specification
[eip7523]: https://github.com/ethereum/EIPs/blob/f47b12ce76f518c65223aa782e7defa3f8bf5e9e/EIPS/eip-7523.md#specification
-/

@[expose] public section

namespace EthLib.Execution.Blocks

open EthLib EthLib.Base EthLib.Execution EthLib.Execution.Blocks EthLib.Execution.Evm
open EthLib.Execution.Transactions
open EthLib.Execution.State (Account BlockState TransactionState State EMPTY_ACCOUNT MAX_NONCE)
open EthLib.Execution.State.TransactionState (AddsNoEmptyAccount SameOutside
  getAccountOptional_ofBlock_incorporateTxIntoBlock sameOutside_modifyState sameOutside_moveEther
  sameOutside_setCode sameOutside_touchAccount)

variable {fork : Fork}

/-! ## Reads of the empty account -/

/-- An address with a positive nonce does not hold the empty account. -/
private theorem ne_empty_of_nonce {tx : TransactionState} {x : Address}
    (h : 1 ≤ (tx.getAccount x).nonce) : tx.getAccountOptional x ≠ some EMPTY_ACCOUNT := by
  intro he
  unfold TransactionState.getAccount at h
  rw [he] at h
  exact absurd h (by decide)

/-- An address with a positive balance does not hold the empty account. -/
private theorem ne_empty_of_balance {tx : TransactionState} {x : Address}
    (h : 0 < (tx.getAccount x).balance.toNat) : tx.getAccountOptional x ≠ some EMPTY_ACCOUNT := by
  intro he
  unfold TransactionState.getAccount at h
  rw [he] at h
  exact Nat.lt_irrefl 0 h

/-- A rise of a nonce below the greatest nonce of EIP-2681 leaves it positive. -/
private theorem one_le_nonce_incrementNonce {tx tx' : TransactionState} {a : Address}
    (guard : (tx.getAccount a).nonce ≠ MAX_NONCE) (h : tx.incrementNonce fork a = .ok tx') :
    1 ≤ (tx'.getAccount a).nonce := by
  rw [UInt64.le_iff_toNat_le, State.TransactionState.nonce_incrementNonce guard h, UInt64.toNat_one]
  omega

/-- A write that touches only listed addresses makes no other address hold the empty account. -/
private theorem empty_or_mem {touched : List Address} {tx tx' : TransactionState} {x : Address}
    (h : SameOutside touched tx tx') (hx : tx'.getAccountOptional x = some EMPTY_ACCOUNT) :
    tx.getAccountOptional x = some EMPTY_ACCOUNT ∨ x ∈ touched := by
  by_cases hm : x ∈ touched
  · exact .inr hm
  · exact .inl ((h x hm).1 ▸ hx)

/-- A change of one account makes no other address hold the empty account. -/
private theorem only_modifyState {tx tx' : TransactionState} {a : Address}
    {f : Account → Except State.StateError Account} (h : tx.modifyState fork a f = .ok tx')
    (x : Address) (hx : tx'.getAccountOptional x = some EMPTY_ACCOUNT) :
    tx.getAccountOptional x = some EMPTY_ACCOUNT ∨ x = a :=
  (empty_or_mem (sameOutside_modifyState h) hx).imp_right List.mem_singleton.mp

/-! ## Frames from Spurious Dragon to before Paris -/

section Frames

variable {Meter : Type} [GasMeter Meter]

/-- Two frames of one message where new empty accounts are touched or the target. -/
private def EmptyTouched (a b : Evm fork Meter) : Prop :=
  b.message = a.message ∧
  (∀ y, y ∈ a.substate.touchedAccounts → y ∈ b.substate.touchedAccounts) ∧
  NonceLe a.state b.state ∧ b.state.blockState = a.state.blockState ∧
  ∀ x, b.state.getAccountOptional x = some EMPTY_ACCOUNT →
    a.state.getAccountOptional x = some EMPTY_ACCOUNT ∨ x ∈ b.substate.touchedAccounts ∨
      x = a.message.currentTarget

/-- A message from `state` that ends in `ended` with the empty-account invariant. -/
private def EmptyTouchedCall (message : Message fork) (state : TransactionState) (_ : Substate)
    (_ : Meter) (ended : Evm fork Meter) : Prop :=
  ended.message.currentTarget = message.currentTarget ∧
  NonceLe state ended.state ∧ ended.state.blockState = state.blockState ∧
  (ended.error.isSome = true →
    ∀ x, ended.state.getAccountOptional x = state.getAccountOptional x) ∧
  ∀ x, ended.state.getAccountOptional x = some EMPTY_ACCOUNT →
    state.getAccountOptional x = some EMPTY_ACCOUNT ∨ x ∈ ended.substate.touchedAccounts ∨
      x = message.currentTarget ∨ (message.shouldTransferValue = true ∧ x = message.caller)

/-- A creation whose target holds the empty account at its end only if it did before. -/
private def EmptyTouchedCreate (message : Message fork) (state : TransactionState)
    (substate : Substate) (meter : Meter) (ended : Evm fork Meter) : Prop :=
  EmptyTouchedCall message state substate meter ended ∧
  (ended.state.getAccountOptional message.currentTarget = some EMPTY_ACCOUNT →
    state.getAccountOptional message.currentTarget = some EMPTY_ACCOUNT)

/-- Each write of a step but SELFDESTRUCT and a child's end touches any new empty account. -/
private theorem frameStepRules_emptyTouched :
    FrameStepRules fork (EmptyTouched (fork := fork) (Meter := Meter)) where
  trans hab hbc := ⟨hbc.1.trans hab.1, fun y hy => hbc.2.1 y (hab.2.1 y hy),
    hab.2.2.1.trans hbc.2.2.1, hbc.2.2.2.1.trans hab.2.2.2.1, fun x hx => by
      rcases hbc.2.2.2.2 x hx with hb | hc | ht
      · rcases hab.2.2.2.2 x hb with ha | hb' | ht'
        · exact .inl ha
        · exact .inr (.inl (hbc.2.1 x hb'))
        · exact .inr (.inr ht')
      · exact .inr (.inl hc)
      · exact .inr (.inr (by rw [ht, hab.1]))⟩
  static h := ⟨h.message, fun y hy => by rw [h.touched]; exact hy, h.nonceLe, h.blockState,
    fun x hx => .inl (by rw [(h.state x List.not_mem_nil).1] at hx; exact hx)⟩
  sstore evm key value state hset :=
    ⟨rfl, fun _ hy => hy, (stepRules_nonceLe (Meter := Meter)).sstore evm key value state hset,
      (stepRules_blockState (Meter := Meter)).sstore evm key value state hset,
      fun x hx => .inl (by
        have hx' : state.getAccountOptional x = some EMPTY_ACCOUNT := hx
        rw [TransactionState.getAccountOptional_setStorage hset] at hx'
        exact hx')⟩
  tstore evm address key value :=
    ⟨rfl, fun _ hy => hy, (stepRules_nonceLe (Meter := Meter)).tstore evm address key value,
      (stepRules_blockState (Meter := Meter)).tstore evm address key value, fun _ hx => .inl hx⟩
  log _ hs hsub hm _ := ⟨hm, fun y hy => by rw [hsub]; exact hy,
    by rw [hs]; exact NonceLe.refl _, by rw [hs],
    fun x hx => .inl (by rw [hs] at hx; exact hx)⟩
  incrementNonce evm state hg hinc := ⟨rfl, fun _ hy => hy, nonceLe_incrementNonce hg hinc,
    TransactionState.blockState_incrementNonce hinc,
    fun x hx => (only_modifyState hinc x hx).elim .inl (fun h => .inr (.inr h))⟩

/-- The end of SELFDESTRUCT touches its beneficiary if that is left empty. -/
private theorem emptyTouched_finishSelfdestruct (hsd : .spuriousDragon ≤ fork)
    (hp : fork < .paris)
    {evm after : Evm fork Meter} {beneficiary : Address} {refund : Nat}
    (h : finishSelfdestruct fork beneficiary refund evm = .ok after) : EmptyTouched evm after := by
  have hn := (stepRules_nonceLe (Meter := Meter)).selfdestruct beneficiary refund h
  have hb := (stepRules_blockState (Meter := Meter)).selfdestruct beneficiary refund h
  obtain ⟨run, rfl⟩ := finishSelfdestruct_steps h
  have mem : ∀ y, y ∈ evm.substate.touchedAccounts →
      y ∈ run.result.substate.touchedAccounts := by
    intro y hy
    show y ∈ (if fork ≥ .spuriousDragon ∧ fork < .paris ∧
        run.state.accountExistsAndIsEmpty beneficiary then
      evm.substate.touchedAccounts.insert beneficiary else evm.substate.touchedAccounts)
    split
    · exact Std.ExtTreeSet.mem_insert.mpr (.inr hy)
    · exact hy
  refine ⟨rfl, mem, hn, hb, fun x hx => ?_⟩
  have hx' : run.state.getAccountOptional x = some EMPTY_ACCOUNT := hx
  have hdencun : ¬fork ≥ .dencun := Nat.not_le_of_lt (Nat.lt_of_lt_of_le hp (by decide))
  rcases selfdestructTransfer_eq_ok run.stateOk with ⟨hd, -⟩ | ⟨-, credited, h1, h2⟩
  · exact absurd hd hdencun
  · rcases only_modifyState h2 x hx' with hc | ho
    · rcases only_modifyState h1 x hc with h0 | hben
      · exact .inl h0
      · right; left
        subst hben
        show x ∈ (if fork ≥ .spuriousDragon ∧ fork < .paris ∧
            run.state.accountExistsAndIsEmpty x then
          evm.substate.touchedAccounts.insert x else evm.substate.touchedAccounts)
        rw [ite_eq_left ⟨hsd, hp, (accountExistsAndIsEmpty_iff_eq_some _ _).mpr hx'⟩]
        exact Std.ExtTreeSet.mem_insert_self
    · exact .inr (.inr ho)

/-- A successful child passes on its touched accounts and its empty target. -/
private theorem mem_incorporateChild_of_ok (hsd : .spuriousDragon ≤ fork) (hp : fork < .paris)
    (caller child : Evm fork Meter) (hok : child.error = none) (x : Address)
    (hx : x ∈ child.substate.touchedAccounts ∨
      (x = child.message.currentTarget ∧ child.state.accountExistsAndIsEmpty x = true)) :
    x ∈ (incorporateChild fork caller child).substate.touchedAccounts := by
  unfold incorporateChild
  rw [ite_eq_left (by rw [hok]; rfl)]
  refine mem_touchedOnSuccess caller child (.inr ⟨hsd, hp, ?_⟩)
  rcases hx with hx | ⟨rfl, he⟩
  · exact .inl hx
  · exact .inr ⟨he, rfl⟩

/-- A caller that takes in a child meeting the call invariant touches every new empty account. -/
private theorem emptyTouched_incorporateChild (hsd : .spuriousDragon ≤ fork) (hp : fork < .paris)
    {caller child : Evm fork Meter} {message : Message fork}
    -- A message that sends value is sent by the account of the caller frame.
    (hcaller : message.shouldTransferValue = true → message.caller = caller.message.currentTarget)
    (hm : EmptyTouchedCall message caller.state caller.substate.child
      (GasMeter.start message.gas message.reservoir) child) :
    EmptyTouched caller (incorporateChild fork caller child) := by
  obtain ⟨hmsg, hn, hb, herr, he⟩ := hm
  refine ⟨message_incorporateChild _ _, subset_incorporateChild caller child, ?_, ?_,
    fun x hx => ?_⟩
  · rw [state_incorporateChild]
    exact hn
  · rw [state_incorporateChild]
    exact hb
  · rw [state_incorporateChild] at hx
    cases hok : child.error with
    | some e =>
      left
      rw [herr (by rw [hok]; rfl) x] at hx
      exact hx
    | none =>
      rcases he x hx with h0 | ht | htar | ⟨hv, hc⟩
      · exact .inl h0
      · exact .inr (.inl (mem_incorporateChild_of_ok hsd hp caller child hok x (.inl ht)))
      · exact .inr (.inl (mem_incorporateChild_of_ok hsd hp caller child hok x
          (.inr ⟨htar.trans hmsg.symm, (accountExistsAndIsEmpty_iff_eq_some _ _).mpr hx⟩)))
      · exact .inr (.inr (hc.trans (hcaller hv)))

/-- A deposit of code that ends with an error puts back the snapshot. -/
private theorem depositCode_error_state {snapshot : TransactionState}
    {evm after : Evm fork Meter} (h : depositCode fork snapshot evm = .ok after)
    (he : after.error.isSome = true) : after.state = evm.state.restoreTxState snapshot := by
  rcases depositCode_cases_error h with ⟨hs, -⟩ | ⟨-, hok, -⟩
  · exact hs
  · rw [hok] at he
    cases he

/-- Any new empty account at frame entry is the target or a value-sending caller. -/
private theorem empty_of_entered (hp : fork < .paris) {message : Message fork}
    {state entry : TransactionState}
    {substate entrySubstate : Substate}
    (hentry : Entered fork message state substate entry entrySubstate) (x : Address)
    (hx : entry.getAccountOptional x = some EMPTY_ACCOUNT) :
    state.getAccountOptional x = some EMPTY_ACCOUNT ∨ x = message.currentTarget ∨
      (message.shouldTransferValue = true ∧ x = message.caller) := by
  have start : ∀ y, (startState fork message state).getAccountOptional y = some EMPTY_ACCOUNT →
      state.getAccountOptional y = some EMPTY_ACCOUNT ∨ y = message.currentTarget := by
    intro y hy
    rcases startState_cases message state with ⟨-, hs⟩ | ⟨hpar, -⟩
    · rw [hs] at hy
      exact (empty_or_mem (sameOutside_touchAccount state _) hy).imp_right List.mem_singleton.mp
    · exact absurd hpar (Nat.not_le_of_lt hp)
  rcases hentry with ⟨-, rfl, -⟩ | ⟨⟨hv, -⟩, hm, -⟩
  · exact (start x hx).elim .inl (fun h => .inr (.inl h))
  · rcases (empty_or_mem (sameOutside_moveEther hm) hx).imp_right (fun hm => by simpa using hm)
      with h0 | hc | ht
    · exact (start x h0).elim .inl (fun h => .inr (.inl h))
    · exact .inr (.inr ⟨hv, hc⟩)
    · exact .inr (.inl ht)

/-- A call whose frame ends related to its start meets the call invariant after its rollback. -/
private theorem emptyTouchedCall_rollbackOnError (hp : fork < .paris) {message : Message fork}
    {state entry : TransactionState}
    {substate entrySubstate : Substate} {meter : Meter} {ended : Evm fork Meter}
    (hentry : Entered fork message state substate entry entrySubstate)
    (hrun : EmptyTouched (startFrame message entry entrySubstate meter) ended) :
    EmptyTouchedCall message state substate meter (rollbackOnError state ended) := by
  obtain ⟨hm, -, hn, hb, he⟩ := hrun
  have hbs : ended.state.blockState = state.blockState := hb.trans (blockState_entered hentry)
  have hnl := nonceLe_rollbackOnError hentry ⟨hn, hb⟩
  refine ⟨by rw [message_rollbackOnError, hm]; rfl, hnl.1, hnl.2, fun herr x => ?_,
    fun x hx => ?_⟩
  · rcases rollbackOnError_cases state ended with ⟨-, hr⟩ | ⟨hok, hr⟩
    · rw [hr]
      exact TransactionState.getAccountOptional_restoreTxState hbs x
    · rw [hr, hok] at herr
      cases herr
  · rcases rollbackOnError_cases state ended with ⟨-, hr⟩ | ⟨-, hr⟩
    · rw [hr] at hx
      rw [TransactionState.getAccountOptional_restoreTxState hbs] at hx
      exact .inl hx
    · rw [hr] at hx ⊢
      rcases he x hx with h0 | ht | htar
      · rcases empty_of_entered hp hentry x h0 with h | h | h
        · exact .inl h
        · exact .inr (.inr (.inl h))
        · exact .inr (.inr (.inr h))
      · exact .inr (.inl ht)
      · exact .inr (.inr (.inl htar))

/-- From Spurious Dragon, a creation leaves its target empty only if it was empty before. -/
private theorem emptyTouchedCreate_depositCode
    -- The fork is Spurious Dragon or later.
    (hsd : .spuriousDragon ≤ fork)
    {message : Message fork} {state prepared : TransactionState} {substate : Substate}
    {meter : Meter} {evm after : Evm fork Meter}
    -- The nonce of the new address is below the greatest nonce.
    (hg : (state.getAccount message.currentTarget).nonce ≠ MAX_NONCE)
    -- The creation prepares the new address, giving `prepared`.
    (hprep : prepareCreation fork state message.currentTarget = .ok prepared)
    -- The init code runs from `prepared` to `evm` under the call invariant.
    (hm : EmptyTouchedCall message prepared substate meter evm)
    -- The deposit of the code gives `after`.
    (hd : depositCode fork state evm = .ok after) :
    -- The creation meets the creation invariant from `state`.
    EmptyTouchedCreate message state substate meter after := by
  obtain ⟨htgt, hn, hb, -, he⟩ := hm
  have hbs : evm.state.blockState = state.blockState := hb.trans (blockState_prepareCreation hprep)
  have hnl := nonceLe_prepareCreation_depositCode hg hprep ⟨hn, hb⟩ hd
  have hone : 1 ≤ (prepared.getAccount message.currentTarget).nonce := by
    rcases prepareCreation_eq_ok hprep with ⟨-, hinc⟩ | ⟨hsd', -⟩
    · refine one_le_nonce_incrementNonce ?_ hinc
      exact hg
    · exact absurd hsd (Nat.not_le_of_lt hsd')
  have hother : ∀ x, prepared.getAccountOptional x = some EMPTY_ACCOUNT →
      state.getAccountOptional x = some EMPTY_ACCOUNT ∨ x = message.currentTarget := by
    intro x hx
    rcases prepareCreation_eq_ok hprep with ⟨-, hinc⟩ | ⟨hsd', -⟩
    · exact only_modifyState hinc x hx
    · exact absurd hsd (Nat.not_le_of_lt hsd')
  have hsub := (depositCode_cases hd).1
  have fromEvm : ∀ x, evm.state.getAccountOptional x = some EMPTY_ACCOUNT →
      state.getAccountOptional x = some EMPTY_ACCOUNT ∨ x ∈ after.substate.touchedAccounts ∨
        x = message.currentTarget ∨
          (message.shouldTransferValue = true ∧ x = message.caller) := by
    intro x hx
    rcases he x hx with h0 | ht | htar | hc
    · exact (hother x h0).elim .inl (fun h => .inr (.inr (.inl h)))
    · exact .inr (.inl (by rw [hsub]; exact ht))
    · exact .inr (.inr (.inl htar))
    · exact .inr (.inr (.inr hc))
  refine ⟨⟨by rw [message_depositCode hd]; exact htgt, hnl.1, hnl.2, fun hE x => ?_,
    fun x hx => ?_⟩, fun hx => ?_⟩
  · rw [depositCode_error_state hd hE]
    exact TransactionState.getAccountOptional_restoreTxState hbs x
  · rcases (depositCode_cases hd).2.2 with hs | hs | hs
    · rw [hs, TransactionState.getAccountOptional_restoreTxState hbs] at hx
      exact .inl hx
    · rw [hs] at hx
      exact fromEvm x hx
    · rcases (empty_or_mem (sameOutside_setCode hs) hx).imp_right List.mem_singleton.mp with
        hx' | hxt
      · exact fromEvm x hx'
      · exact .inr (.inr (.inl (hxt.trans htgt)))
  · rcases (depositCode_cases hd).2.2 with hs | hs | hs
    · rw [hs, TransactionState.getAccountOptional_restoreTxState hbs] at hx
      exact hx
    · rw [hs] at hx
      exact absurd hx (ne_empty_of_nonce (Nat.le_trans hone (hn _)))
    · have hc := (TransactionState.getAccount_setCode hs).1
      rw [htgt] at hc
      exact absurd hx (ne_empty_of_nonce (by rw [hc]; exact Nat.le_trans hone (hn _)))

/-- A child related to its caller by the kind of its message meets the call invariant. -/
private theorem emptyTouchedCall_of_byKind {caller child : Evm fork Meter} {message : Message fork}
    (hc : ChildRelByKind EmptyTouchedCall EmptyTouchedCreate caller message child) :
    ChildRel EmptyTouchedCall caller message child := by
  unfold ChildRelByKind at hc
  revert hc
  cases message.target with
  | some _ => exact id
  | none => exact fun h => h.1

/-- Before Paris, each new empty account after a message is touched, the target or the payer. -/
private theorem processMessage_emptyTouched [LawfulGasMeter Meter]
    -- The fork is Spurious Dragon or later.
    (hsd : .spuriousDragon ≤ fork)
    -- The fork is before Paris, and `n` is the gas of the message.
    (hp : fork < .paris) (n : Nat) :
    -- Every call meets the call invariant.
    (∀ (message : Message fork) (state : TransactionState) (substate : Substate) (meter : Meter)
      (held : GasMeter.gasHeld meter ≤ message.gas), message.gas = n →
      ∀ ended, processMessage fork message state substate meter held = .ok ended →
        EmptyTouchedCall message state substate meter ended.val) ∧
    -- Every creation meets the creation invariant.
    (∀ (message : Message fork) (state : TransactionState) (substate : Substate) (meter : Meter)
      (held : GasMeter.gasHeld meter ≤ message.gas), message.gas = n →
      ∀ ended, processCreateMessage fork message state substate meter held = .ok ended →
        (state.getAccount message.currentTarget).nonce ≠ MAX_NONCE →
        EmptyTouchedCreate message state substate meter ended.val) := by
  have rs := frameStepRules_emptyTouched (fork := fork) (Meter := Meter)
  refine processMessage_rel_guarded_byKind (R := EmptyTouched) (Inv := fun _ => True)
    (Mcall := EmptyTouchedCall) (Mcreate := EmptyTouchedCreate) rs.refl
    (fun hab hbc => rs.trans hab hbc) (fun _ _ => trivial)
    (fun _ _ _ => rs.static (staticStep_exceptionalHalt _ _)) ?_
    (fun _ _ => rs.sameContext ⟨rfl, rfl, rfl, rfl⟩)
    (fun h _ => rs.static (staticStep_runPrecompile h))
    (fun hentry hrun => emptyTouchedCall_rollbackOnError hp hentry (hrun trivial))
    (fun hg hprep hm hd => emptyTouchedCreate_depositCode hsd hg hprep hm hd) n
  intro evm result _ h
  rcases rs.step
      (C := fun caller message child =>
        (message.shouldTransferValue = true → message.caller = caller.message.currentTarget) ∧
          ChildRelByKind EmptyTouchedCall EmptyTouchedCreate caller message child)
      (fun hc => emptyTouched_incorporateChild hsd hp hc.1 (emptyTouchedCall_of_byKind hc.2)) h
    with
    ⟨-, after, rfl, hstep⟩ | ⟨-, keeps⟩
  · exact rs.selfdestructStep (fun _ _ hf => emptyTouched_finishSelfdestruct hsd hp hf) hstep
  · cases result with
    | next after => exact keeps
    | child caller message resume =>
      exact ⟨keeps.1, fun child after hres hc => keeps.2 child after hres
        ⟨fun hv => by rw [keeps.1.1]; exact step_eq_child_caller h hv, hc⟩⟩

end Frames

/-! ## Transactions -/

/-- Creating ether with a positive final balance adds no empty account. -/
private theorem addsNoEmptyAccount_createEther {tx tx' : TransactionState} {a : Address}
    {amount : U256} (h : tx.createEther fork a amount = .ok tx')
    (hpos : 0 < (tx.getAccount a).balance.toNat + amount.toNat) : AddsNoEmptyAccount tx tx' := by
  intro x hx
  rcases only_modifyState h x hx with h0 | rfl
  · exact h0
  · refine absurd hx (ne_empty_of_balance ?_)
    rw [(TransactionState.getAccount_createEther h x).1, ite_eq_left rfl]
    exact hpos

section Meter

variable {Meter : Type} [GasMeter Meter]

/-- Before Paris, an authorization-free message lowers no nonce and touches new empty accounts. -/
private theorem emptyTouched_processMessageCall [LawfulGasMeter Meter]
    -- The fork is Spurious Dragon or later.
    (hsd : .spuriousDragon ≤ fork)
    -- The fork is before Paris.
    (hp : fork < .paris) {chainId : Nat} {message : Message fork} {state : TransactionState}
    {substate : Substate} {auths : List Authorization} {paid : Std.ExtTreeSet Address}
    {output : CallOutput}
    -- Any call target matches the current target.
    (htarget : ∀ t, message.target = some t → message.currentTarget = t)
    -- The caller has a positive nonce.
    (hcaller : 1 ≤ (state.getAccount message.caller).nonce)
    -- The message carries no authorization, as before Pectra.
    (hauths : auths = [])
    -- The message call produces `output`.
    (h : processMessageCall (Meter := Meter) chainId message state substate auths paid =
      .ok output) :
    -- No nonce falls, and every new empty account is touched.
    NonceLe state output.state ∧ ∀ x, output.state.getAccountOptional x = some EMPTY_ACCOUNT →
      state.getAccountOptional x = some EMPTY_ACCOUNT ∨ x ∈ output.touchedAccounts := by
  subst hauths
  rw [processMessageCall_unfold] at h
  rcases hfirst : prepareFirstFrame (Meter := Meter) chainId message state substate [] paid
    with ⟨e, read⟩ | first
  · rw [hfirst] at h
    dsimp only at h
    split at h
    · cases h
    · cases h
      refine ⟨NonceLe.of_sameOutside (State.TransactionState.sameOutside_withReadsOf state read),
        fun x hx => .inl ?_⟩
      have hx' : (state.withReadsOf read).getAccountOptional x = some EMPTY_ACCOUNT := hx
      rw [(State.TransactionState.sameOutside_withReadsOf state read x List.not_mem_nil).1] at hx'
      exact hx'
  rw [hfirst] at h
  dsimp only at h
  have reads := prepareFirstFrame_reads hfirst
  have fc := (transfer_prepareFirstFrame hfirst).1
  have ft := (substate_prepareFirstFrame hfirst).2.2.2
  cases ht : message.target with
  | none =>
    rw [ht] at h reads
    have same : SameOutside [] state first.state := reads.1
    obtain ⟨⟨evm, used⟩, hrun, h⟩ := bind_ok_iff.mp h
    cases h
    obtain ⟨⟨-, hn, -, herr, he⟩, htgt⟩ :=
      (processMessage_emptyTouched (Meter := Meter) hsd hp _).2 _ _ _ _ _ rfl _ hrun
        (by rw [prepareFirstFrame_create_nonce ht hfirst]; decide)
    have hn0 : NonceLe state first.state := NonceLe.of_sameOutside same
    have hs : ∀ x, first.state.getAccountOptional x = state.getAccountOptional x :=
      fun x => (same x List.not_mem_nil).1
    rw [state_ofFrame]
    refine ⟨hn0.trans hn, fun x hx => ?_⟩
    by_cases hE : evm.error.isSome = true
    · left
      rw [← hs x, ← herr hE x]
      exact hx
    · rcases he x hx with h0 | ht' | htar | ⟨-, hc⟩
      · left
        rw [← hs x]
        exact h0
      · right
        rw [ofFrame_of_ok (by simpa using hE)]
        exact ht'
      · left
        rw [← hs x]
        subst htar
        exact htgt hx
      · exfalso
        subst hc
        exact ne_empty_of_nonce (Nat.le_trans (by rw [fc]; exact hcaller) ((hn0.trans hn) _)) hx
  | some target =>
    rw [ht] at h reads
    obtain ⟨done, hdone, -, same, -⟩ := reads
    -- With no authorization, the authorizations leave the state as it is.
    cases hdone
    obtain ⟨⟨evm, used⟩, hrun, h⟩ := bind_ok_iff.mp h
    cases h
    obtain ⟨-, hn, -, herr, he⟩ :=
      (processMessage_emptyTouched (Meter := Meter) hsd hp _).1 _ _ _ _ _ rfl _ hrun
    have hn0 : NonceLe state first.state := NonceLe.of_sameOutside same
    have hk : AddsNoEmptyAccount state first.state :=
      .of_getAccountOptional fun x => (same x List.not_mem_nil).1
    rw [state_ofFrame]
    refine ⟨hn0.trans hn, fun x hx => ?_⟩
    by_cases hE : evm.error.isSome = true
    · left
      rw [herr hE x] at hx
      exact hk x hx
    · rcases he x hx with h0 | ht' | htar | ⟨-, hc⟩
      · exact .inl (hk x h0)
      · right
        rw [ofFrame_of_ok (by simpa using hE)]
        dsimp only
        split
        · exact Std.ExtTreeSet.mem_insert.mpr (.inr ht')
        · exact ht'
      · right
        rw [ofFrame_of_ok (by simpa using hE)]
        dsimp only
        have hxt : x = target := htar.trans (ft.trans (htarget target ht))
        subst hxt
        rw [ite_eq_left ⟨hsd, hp, (accountExistsAndIsEmpty_iff_eq_some _ _).mpr hx⟩]
        exact Std.ExtTreeSet.mem_insert_self
      · exfalso
        subst hc
        exact ne_empty_of_nonce (Nat.le_trans (by rw [fc]; exact hcaller) ((hn0.trans hn) _)) hx

/-- A transaction run between Spurious Dragon and Paris adds no empty account. -/
private theorem runTransaction_addsNoEmptyAccount [LawfulGasMeter Meter]
    -- The fork is Spurious Dragon or later, and before Paris.
    (hsd : .spuriousDragon ≤ fork) (hp : fork < .paris) {env : BlockEnvironment fork}
    {block : BlockState} {included : Included} {tx : Transaction}
    {precompiles : Address → Option Address} {lifted : LiftedRules} {out : TransactionOutput}
    -- The nonce of the sender is below the greatest nonce.
    (guard : ((TransactionState.ofBlock block).getAccount included.sender).nonce ≠ MAX_NONCE)
    -- The transaction holds no authorization.
    (hauths : tx.authorizations = [])
    -- The transaction runs on `block` and gives `out`.
    (h : runTransaction Meter env block included tx precompiles lifted = .ok out) :
    -- Each empty account after it was already empty in the block state.
    AddsNoEmptyAccount (TransactionState.ofBlock block) out.state := by
  rw [runTransaction_unfold] at h
  obtain ⟨target, htarget, h⟩ := bind_ok_iff.mp h
  obtain ⟨bought, hbought, h⟩ := bind_ok_iff.mp h
  have hbought := mapError_ok_iff.mp hbought
  obtain ⟨message, hmessage, h⟩ := bind_ok_iff.mp h
  obtain ⟨output, houtput, h⟩ := bind_ok_iff.mp h
  obtain ⟨⟨settled, gasUsed⟩, hsettle, h⟩ := bind_ok_iff.mp h
  have hsettle := mapError_ok_iff.mp hsettle
  obtain ⟨deleted, hdeleted, h⟩ := bind_ok_iff.mp h
  have hdeleted := mapError_ok_iff.mp hdeleted
  cases h
  rw [transactionMessage_eq] at hmessage
  cases hmessage
  -- The sender buys its gas: its nonce becomes positive.
  unfold buyGas at hbought
  obtain ⟨mid, h1, h2⟩ := bind_ok_iff.mp hbought
  have hone : 1 ≤ (bought.getAccount included.sender).nonce := by
    refine Nat.le_trans (one_le_nonce_incrementNonce guard h1)
      (nonceLe_modifyState (fun a' hf => ?_) h2 _)
    split at hf
    · cases hf
      exact Nat.le_refl _
    · cases hf
  have kb : AddsNoEmptyAccount (TransactionState.ofBlock block) bought := by
    intro x hx
    rcases only_modifyState h2 x hx with hm | hs
    · rcases only_modifyState h1 x hm with h0 | hs
      · exact h0
      · subst hs
        exact absurd hx (ne_empty_of_nonce hone)
    · subst hs
      exact absurd hx (ne_empty_of_nonce hone)
  -- The message.
  have htgt : ∀ t, tx.to = some t → target = t := by
    intro t ht
    unfold messageTarget at htarget
    rw [ht] at htarget
    have e : (Except.ok t : Except EvmError Address) = .ok target := htarget
    cases e
    rfl
  obtain ⟨hnl, hk⟩ :=
    emptyTouched_processMessageCall (Meter := Meter) hsd hp htgt hone hauths houtput
  -- The settlement credits the sender, whose nonce is positive, and the beneficiary.
  obtain ⟨refunded, hr1, hr2, -⟩ := settleGas_eq_ok_iff.mp hsettle
  have kr : AddsNoEmptyAccount output.state refunded := by
    intro x hx
    have hce := (creditEther_eq_ok hr1).2
    rcases only_modifyState hce x hx with h0 | hs
    · exact h0
    · subst hs
      exact absurd hx (ne_empty_of_nonce
        (Nat.le_trans (Nat.le_trans hone (hnl _)) (nonceLe_createEther hce _)))
  have ks : AddsNoEmptyAccount refunded settled := by
    rcases payBeneficiary_eq_ok_iff.mp hr2 with ⟨-, -, -, hs⟩ | ⟨hnot, hc⟩
    · subst hs
      intro x hx
      split at hx
      · rw [TransactionState.getAccountOptional_destroyAccount] at hx
        split at hx
        · cases hx
        · exact hx
      · exact hx
    · obtain ⟨hfit, hce⟩ := creditEther_eq_ok hc
      refine addsNoEmptyAccount_createEther hce ?_
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hfit]
      exact Nat.pos_of_ne_zero (fun h0 => hnot ⟨hsd, hp, h0⟩)
  -- The deletions of EIP-161 remove every touched address that is empty.
  intro x hx
  have hglam : ¬fork ≥ .glamsterdam := Nat.not_le_of_lt (Nat.lt_of_lt_of_le hp (by decide))
  have hx' : deleted.getAccountOptional x = some EMPTY_ACCOUNT := hx
  rw [getAccountOptional_deleteAccounts hdeleted x] at hx'
  split at hx'
  · split at hx'
    · rename_i hg
      exact absurd hg.1 hglam
    · cases hx'
  · split at hx'
    · cases hx'
    · rename_i hnot
      rcases hk x (kr x (ks x hx')) with hb | htouch
      · exact kb x hb
      · exact absurd ⟨hsd, htouch, (accountExistsAndIsEmpty_iff_eq_some _ _).mpr hx'⟩ hnot

end Meter

/-- A transaction between Spurious Dragon and Paris adds no empty account. -/
private theorem processTransaction_addsNoEmptyAccount (hsd : .spuriousDragon ≤ fork)
    (hp : fork < .paris) {env : BlockEnvironment fork} {block : BlockState} {included : Included}
    {tx : Transaction} {out : TransactionOutput}
    (guard : ((TransactionState.ofBlock block).getAccount included.sender).nonce ≠ MAX_NONCE)
    (hauths : tx.authorizations = []) (h : processTransaction env block included tx = .ok out) :
    AddsNoEmptyAccount (TransactionState.ofBlock block) out.state := by
  rw [processTransaction_unfold] at h
  split at h
  all_goals exact runTransaction_addsNoEmptyAccount hsd hp guard hauths h

/-! ## The body of a block -/

/-- Before Paris, the block reward is at least 8 wei, so an eighth of it is positive. -/
private theorem eight_le_blockReward (hp : fork < .paris) : 8 ≤ blockReward fork := by
  unfold blockReward
  repeat' split
  all_goals decide

/-- Before Paris, the reward of an ommer at most six blocks older is positive. -/
private theorem ommerReward_pos (hp : fork < .paris) {age : Nat} (hage : age ≤ 6) :
    0 < ommerReward fork age := by
  have h8 := eight_le_blockReward hp
  have hm : age * (blockReward fork / 8) ≤ 6 * (blockReward fork / 8) :=
    Nat.mul_le_mul_right _ hage
  show 0 < blockReward fork - age * (blockReward fork / 8)
  omega

/-- A state that joins a body adds no empty account to the block state of the body. -/
private theorem addsNoEmptyAccount_joinCall {body body' : BodyState} {tx : TransactionState}
    (h : body.joinCall tx = .ok body') :
    AddsNoEmptyAccount tx (TransactionState.ofBlock body'.blockState) := by
  obtain ⟨_, -, rfl⟩ := BodyState.joinCall_eq_ok h
  exact .of_getAccountOptional (getAccountOptional_ofBlock_incorporateTxIntoBlock _)

/-- A non-DAO block body from Spurious Dragon to before Paris adds no empty account. -/
private theorem addsNoEmptyAccount_applyBody
    -- The fork is Spurious Dragon or later, and before Paris.
    (hsd : .spuriousDragon ≤ fork) (hp : fork < .paris)
    {config : ChainConfig} {env : BlockEnvironment fork} {block : Block fork Transaction}
    {start : BlockState} {output : BlockOutput fork}
    -- The block is not the DAO Fork block of the chain.
    (hdao : daoForkBlock config ≠ some block.header.number)
    -- The block holds at most two ommers.
    (hn : block.ommers.length ≤ 2)
    -- Each ommer is at most six blocks older than the block.
    (hage : ∀ ommer ∈ block.ommers, block.header.number - ommer.2.number ≤ 6)
    -- The body runs from `start` and gives `output`.
    (h : applyBody config env block start = .ok output) :
    -- Each empty account after the body was already empty in `start`.
    AddsNoEmptyAccount (TransactionState.ofBlock start)
      (TransactionState.ofBlock output.block) := by
  have before : ∀ {f : Fork}, .paris ≤ f → ¬f ≤ fork :=
    fun hf hle => Nat.not_le_of_lt hp (Nat.le_trans hf hle)
  -- Before Paris, a credit of 0 wei to an absent account leaves it empty.
  --
  -- The framework of body invariants asks every creation to keep the property, so it does not fit.
  obtain ⟨run, rfl⟩ := applyBody_steps h
  -- The DAO transfer runs only at the DAO Fork block.
  have hT : run.transferred = start := by
    have ht := run.transferredOk
    unfold daoTransfer at ht
    simp only [show ¬(fork < Fork.paris ∧ daoForkBlock config = some block.header.number) from
      fun hd => hdao hd.2, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at ht
    exact ht.symm
  -- Before Dencun and Pectra, no system call runs at the start.
  have kStarted : AddsNoEmptyAccount (TransactionState.ofBlock start)
      (TransactionState.ofBlock run.started.blockState) := by
    obtain ⟨mid, -, hNoFirst, -, hNoSecond⟩ := startSystemCalls_eq_ok run.startedOk
    rw [hNoSecond (before (by decide)), hNoFirst (before (by decide)), hT]
    exact .refl _
  -- Each transaction keeps the empty-account invariant; before Pectra it has no authorization.
  have kTxs : AddsNoEmptyAccount (TransactionState.ofBlock start)
      (TransactionState.ofBlock run.txs.block) :=
    kStarted.trans (applyTransactions_steps
      (fun a b => AddsNoEmptyAccount (TransactionState.ofBlock a.block)
        (TransactionState.ofBlock b.block))
      (fun _ => .refl _)
      (fun ab bc => ab.trans bc)
      (fun hstep => by
        obtain ⟨txRun, rfl⟩ := applyTransaction_steps hstep
        have hauths := authorizations_eq_nil (checkInclusion_type_since_le txRun.includedOk)
          (Nat.lt_of_lt_of_le hp (by decide))
        exact (processTransaction_addsNoEmptyAccount hsd hp
          (checkInclusion_sender_nonce_ne txRun.includedOk) hauths txRun.outOk).trans
          (addsNoEmptyAccount_joinCall txRun.bodyOk))
      run.txsOk).1
  -- Before Shapella, no withdrawal; before Pectra, no request.
  have kRequested : AddsNoEmptyAccount (TransactionState.ofBlock start)
      (TransactionState.ofBlock run.requested.blockState) := by
    obtain ⟨hNoPectra, -⟩ := blockRequests_eq_ok run.requestedOk
    rw [(RequestsOutput.mk.inj (hNoPectra (before (by decide)))).1,
      run.withdrawnBefore (before (by decide))]
    exact kTxs
  -- Before Paris, the rewards are positive.
  obtain ⟨tx, htx, hrew⟩ := runAsTransaction_eq_ok run.rewardedOk
  show AddsNoEmptyAccount _ (TransactionState.ofBlock run.rewarded)
  rw [hrew]
  unfold payRewards at htx
  simp only [show ¬Fork.paris ≤ fork from Nat.not_le_of_lt hp, ↓reduceIte] at htx
  obtain ⟨mined, hmined, hommers⟩ := bind_ok_iff.mp htx
  have kMined : AddsNoEmptyAccount (TransactionState.ofBlock run.requested.blockState) mined := by
    have hlen :
        (block.ommers.map fun ommer => (ommer.2.coinbase, ommer.2.number)).length ≤ 2 := by
      rw [List.length_map]
      exact hn
    refine addsNoEmptyAccount_createEther hmined ?_
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (minerReward_lt hlen)]
    exact Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (by decide) (eight_le_blockReward hp))
      (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_left _ _))
  have kOmmers : AddsNoEmptyAccount mined tx :=
    foldlM_ok_invariant_of_mem (fun t => AddsNoEmptyAccount mined t)
      (fun b y b' mem hb hstep => by
        obtain ⟨ommer, hm, rfl⟩ := List.mem_map.mp mem
        have hs : b.createEther fork ommer.2.coinbase
            (BitVec.ofNat 256 (ommerReward fork (block.header.number - ommer.2.number))) =
            .ok b' := hstep
        refine hb.trans (addsNoEmptyAccount_createEther hs ?_)
        rw [toNat_ommerReward]
        exact Nat.lt_of_lt_of_le (ommerReward_pos hp (hage ommer hm)) (Nat.le_add_left _ _))
      (.refl _) hommers
  exact kRequested.trans (kMined.trans (kOmmers.trans
    (.of_getAccountOptional (getAccountOptional_ofBlock_incorporateTxIntoBlock _))))

/-- From Spurious Dragon, a block that is not a pre-Paris DAO Fork block adds no empty account. -/
theorem emptyAccount_of_stateTransition_of_spuriousDragon {fork : Fork} {chain : BlockChain}
    {block : Block fork Transaction} {checkSeal : Bool} {post : State} {address : Address}
    -- The fork is Spurious Dragon or later.
    (hsd : .spuriousDragon ≤ fork)
    -- Before Paris, the block is not the chain's DAO Fork block.
    (hdao : fork < .paris → daoForkBlock chain.config ≠ some block.header.number)
    -- The block passes the transition, with the state `post` after it.
    (h : stateTransition chain block checkSeal = .ok post)
    -- The address holds an empty account after the block.
    (empty : post.getAccountOptional address = some EMPTY_ACCOUNT) :
    -- It already held one before the block.
    chain.state.getAccountOptional address = some EMPTY_ACCOUNT := by
  by_cases hparis : .paris ≤ fork
  · exact emptyAccount_of_stateTransition hparis h empty
  have hp : fork < .paris := Nat.lt_of_not_le hparis
  obtain ⟨run, rfl⟩ := stateTransition_steps h
  obtain ⟨_, -, hbody, -⟩ := runBody_eq_ok.mp run.bodyOk
  -- A block before Paris holds at most two ommers, each at most six blocks older.
  obtain ⟨-, hn, -, hage⟩ := validateOmmers_spec (checkBlock_validateOmmers hp run.checksOk)
  have done := addsNoEmptyAccount_applyBody hsd hp (hdao hp) hn
    (fun ommer hm => (hage ommer hm).2.2.2.1) hbody
  change run.body.output.block.applyChanges.getAccountOptional address = some EMPTY_ACCOUNT at empty
  rw [State.BlockState.getAccountOptional_applyChanges] at empty
  simpa [TransactionState.ofBlock, TransactionState.getAccountOptional] using done address empty

/-- Along blocks from Spurious Dragon, none a pre-Paris DAO Fork block, no empty account appears. -/
theorem BlockChain.Reaches.emptyAccount_of_spuriousDragon
    {allowed : BlockChain → (fork : Fork) → Block fork Transaction → Prop}
    {chain last : BlockChain} {address : Address}
    -- Each block is from Spurious Dragon and, before Paris, not the chain's DAO Fork block.
    (hallowed : ∀ c f b, allowed c f b → .spuriousDragon ≤ f ∧
      (f < .paris → daoForkBlock c.config ≠ some b.header.number))
    -- Those blocks lead from `chain` to `last`.
    (reaches : chain.Reaches allowed last)
    -- The address holds an empty account in `last`.
    (empty : last.state.getAccountOptional address = some EMPTY_ACCOUNT) :
    -- It already held one in `chain`.
    chain.state.getAccountOptional address = some EMPTY_ACCOUNT :=
  BlockChain.Reaches.invariant
    (P := fun s : State => ∀ a, s.getAccountOptional a = some EMPTY_ACCOUNT →
      chain.state.getAccountOptional a = some EMPTY_ACCOUNT)
    (fun {c f b _ _} ha ht hs a he =>
      hs a (emptyAccount_of_stateTransition_of_spuriousDragon
        (hallowed c f b ha).1 (hallowed c f b ha).2 ht he))
    reaches (fun _ h => h) address empty

/-- A chain with no empty account reaches only such states from Spurious Dragon onward. -/
theorem BlockChain.Reaches.noEmptyAccount_of_spuriousDragon
    {allowed : BlockChain → (fork : Fork) → Block fork Transaction → Prop}
    {chain last : BlockChain}
    -- Each block is from Spurious Dragon and, before Paris, not the chain's DAO Fork block.
    (hallowed : ∀ c f b, allowed c f b → .spuriousDragon ≤ f ∧
      (f < .paris → daoForkBlock c.config ≠ some b.header.number))
    -- Those blocks lead from `chain` to `last`.
    (reaches : chain.Reaches allowed last)
    -- The state of `chain` holds no empty account.
    (noEmpty : chain.state.NoEmptyAccount) :
    -- The state of `last` holds none either.
    last.state.NoEmptyAccount :=
  fun address empty => noEmpty address (reaches.emptyAccount_of_spuriousDragon hallowed empty)

end EthLib.Execution.Blocks
