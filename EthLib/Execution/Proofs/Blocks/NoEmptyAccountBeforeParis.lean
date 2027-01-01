module

public import EthLib.Execution.Proofs.Blocks.NoEmptyAccount
import EthLib.Execution.Proofs.Blocks.SystemCall
import EthLib.Execution.Proofs.Blocks.Unfold
import EthLib.Execution.Proofs.Evm.Call.BlockState
import EthLib.Execution.Proofs.Transactions.Deletion
import EthLib.Execution.Proofs.Transactions.Failed
import EthLib.Execution.Proofs.Transactions.Inclusion
import EthLib.Execution.Proofs.Transactions.Unfold

/-!
# Proofs: from Spurious Dragon to before Paris, no block adds an empty account

From Spurious Dragon, [EIP-161][eip161] deletes empty touched accounts after each transaction.

So a non-DAO block before Paris that passes its transition adds no empty account.

Combined with the post-Paris theorem, a chain from Spurious Dragon adds no empty account.

[eip161]: https://eips.ethereum.org/EIPS/eip-161#specification
-/

@[expose] public section

namespace EthLib.Execution.Blocks

open EthLib EthLib.Base EthLib.Execution EthLib.Execution.Blocks EthLib.Execution.Evm
open EthLib.Execution.Transactions
open EthLib.Execution.State (Account BlockState TransactionState State EMPTY_ACCOUNT
  EMPTY_CODE_HASH MAX_NONCE StateError)

variable {fork : Fork}

/-! ## Reads of the empty account -/

/-- An address that holds the empty account has an account that exists and is empty. -/
private theorem existsEmpty_of {tx : TransactionState} {x : Address}
    (h : tx.getAccountOptional x = some EMPTY_ACCOUNT) : tx.accountExistsAndIsEmpty x = true := by
  unfold TransactionState.accountExistsAndIsEmpty
  rw [h]
  simp [EMPTY_ACCOUNT]

/-- An address that holds the empty account has nonce 0. -/
private theorem nonce_of_empty {tx : TransactionState} {x : Address}
    (h : tx.getAccountOptional x = some EMPTY_ACCOUNT) : (tx.getAccount x).nonce = 0 := by
  unfold TransactionState.getAccount
  rw [h]
  rfl

/-- An address with a positive nonce does not hold the empty account. -/
private theorem ne_empty_of_nonce {tx : TransactionState} {x : Address}
    (h : 1 ≤ (tx.getAccount x).nonce) : tx.getAccountOptional x ≠ some EMPTY_ACCOUNT :=
  fun he => absurd (nonce_of_empty he ▸ h) (by decide)

/-- A nonce below the greatest nonce of EIP-2681 is positive after its rise. -/
private theorem one_le_succ {n : UInt64} (g : n ≠ MAX_NONCE) : 1 ≤ n + 1 := by
  rw [UInt64.le_iff_toNat_le, EthLib.Execution.State.nonce_add_one_toNat g, UInt64.toNat_one]
  omega

/-- The branch of a condition that holds. -/
private theorem ite_of {α : Sort _} {c : Prop} [Decidable c] {a b : α} (h : c) : ite c a b = a := by
  split
  · rfl
  · exact absurd h ‹_›

/-! ## The writes of one state -/

/-- A change of one account makes no other address hold the empty account. -/
private theorem only_modifyState {tx tx' : TransactionState} {a : Address}
    {f : Account → Except StateError Account} (h : tx.modifyState fork a f = .ok tx')
    (x : Address) (hx : tx'.getAccountOptional x = some EMPTY_ACCOUNT) :
    tx.getAccountOptional x = some EMPTY_ACCOUNT ∨ x = a := by
  by_cases hne : x = a
  · exact .inr hne
  · rw [TransactionState.getAccountOptional_modifyState_of_ne h hne] at hx
    exact .inl hx

/-- A touch makes no other address hold the empty account. -/
private theorem only_touchAccount (tx : TransactionState) (a x : Address)
    (hx : (tx.touchAccount a).getAccountOptional x = some EMPTY_ACCOUNT) :
    tx.getAccountOptional x = some EMPTY_ACCOUNT ∨ x = a := by
  by_cases hne : x = a
  · exact .inr hne
  · left
    unfold TransactionState.touchAccount at hx
    split at hx
    · exact hx
    · rwa [TransactionState.getAccountOptional_setAccount_of_ne _ _ hne] at hx

/-- A move of ether makes only its sender or its recipient newly hold the empty account. -/
private theorem only_moveEther {tx tx' : TransactionState} {s r : Address} {v : U256}
    (h : tx.moveEther fork s r v = .ok tx') (x : Address)
    (hx : tx'.getAccountOptional x = some EMPTY_ACCOUNT) :
    tx.getAccountOptional x = some EMPTY_ACCOUNT ∨ x = s ∨ x = r := by
  unfold TransactionState.moveEther at h
  obtain ⟨mid, h1, h2⟩ := bind_ok_iff.mp h
  rcases only_modifyState h2 x hx with hm | hr
  · rcases only_modifyState h1 x hm with h0 | hs
    · exact .inl h0
    · exact .inr (.inl hs)
  · exact .inr (.inr hr)

/-- A new code makes no other address hold the empty account. -/
private theorem only_setCode {tx tx' : TransactionState} {a : Address} {code : ByteArray}
    (h : tx.setCode fork a code = .ok tx') (x : Address)
    (hx : tx'.getAccountOptional x = some EMPTY_ACCOUNT) :
    tx.getAccountOptional x = some EMPTY_ACCOUNT ∨ x = a := by
  unfold TransactionState.setCode at h
  dsimp only at h
  split at h
  · exact only_modifyState h x hx
  · exact only_modifyState h x hx

/-! ## Frames from Spurious Dragon to before Paris -/

section Messages

variable {Meter : Type} [GasMeter Meter]

/-- Two frames of one message where new empty accounts are touched or the target. -/
private def Rel (a b : Evm fork Meter) : Prop :=
  b.message = a.message ∧
  (∀ y, y ∈ a.substate.touchedAccounts → y ∈ b.substate.touchedAccounts) ∧
  NonceLe a.state b.state ∧ b.state.blockState = a.state.blockState ∧
  ∀ x, b.state.getAccountOptional x = some EMPTY_ACCOUNT →
    a.state.getAccountOptional x = some EMPTY_ACCOUNT ∨ x ∈ b.substate.touchedAccounts ∨
      x = a.message.currentTarget

/-- A message from `state` that ends in `ended` with the empty-account invariant. -/
private def Msg (message : Message fork) (state : TransactionState) (_ : Substate) (_ : Meter)
    (ended : Evm fork Meter) : Prop :=
  ended.message.currentTarget = message.currentTarget ∧
  NonceLe state ended.state ∧ ended.state.blockState = state.blockState ∧
  (ended.error.isSome = true →
    ∀ x, ended.state.getAccountOptional x = state.getAccountOptional x) ∧
  ∀ x, ended.state.getAccountOptional x = some EMPTY_ACCOUNT →
    state.getAccountOptional x = some EMPTY_ACCOUNT ∨ x ∈ ended.substate.touchedAccounts ∨
      x = message.currentTarget ∨ (message.shouldTransferValue = true ∧ x = message.caller)

/-- A creation whose target holds the empty account at its end only if it did before. -/
private def MsgCreate (message : Message fork) (state : TransactionState) (substate : Substate)
    (meter : Meter) (ended : Evm fork Meter) : Prop :=
  Msg message state substate meter ended ∧
  (ended.state.getAccountOptional message.currentTarget = some EMPTY_ACCOUNT →
    state.getAccountOptional message.currentTarget = some EMPTY_ACCOUNT)

/-- Each write of a step, other than SELFDESTRUCT and the end of a child, keeps `Rel`. -/
private theorem rules : FrameStepRules fork (Rel (fork := fork) (Meter := Meter)) where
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

/-- The end of SELFDESTRUCT keeps `Rel`: an empty beneficiary is touched. -/
private theorem rel_finishSelfdestruct (hsd : .spuriousDragon ≤ fork) (hp : fork < .paris)
    {evm after : Evm fork Meter} {beneficiary : Address} {refund : Nat}
    (h : finishSelfdestruct fork beneficiary refund evm = .ok after) : Rel evm after := by
  have hn := (stepRules_nonceLe (Meter := Meter)).selfdestruct beneficiary refund h
  have hb := (stepRules_blockState (Meter := Meter)).selfdestruct beneficiary refund h
  obtain ⟨run, rfl⟩ := finishSelfdestruct_steps h
  have mem : ∀ y, y ∈ evm.substate.touchedAccounts → y ∈ run.result.substate.touchedAccounts := by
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
        rw [ite_of ⟨hsd, hp, existsEmpty_of hx'⟩]
        exact Std.ExtTreeSet.mem_insert_self
    · exact .inr (.inr ho)

/-- From Spurious Dragon to Paris, the touched accounts of a caller stay after any child. -/
private theorem mem_incorporate (caller child : Evm fork Meter) (y : Address)
    (hy : y ∈ caller.substate.touchedAccounts) :
    y ∈ (incorporateChild fork caller child).substate.touchedAccounts := by
  rw [incorporateChild_eq]
  dsimp only
  split
  · show y ∈ touchedOnSuccess fork caller child
    unfold touchedOnSuccess
    dsimp only
    split
    · have hm : y ∈ caller.substate.touchedAccounts.insertMany
          child.substate.touchedAccounts.toList :=
        Std.ExtTreeSet.mem_insertMany_list.mpr (.inl hy)
      split
      · exact Std.ExtTreeSet.mem_insert.mpr (.inr hm)
      · exact hm
    · exact hy
  · show y ∈ touchedOnError fork caller child
    unfold touchedOnError
    dsimp only
    split
    · exact Std.ExtTreeSet.mem_insert.mpr (.inr hy)
    · exact hy

/-- A successful child passes on its touched accounts and its empty target. -/
private theorem mem_incorporate_ok (hsd : .spuriousDragon ≤ fork) (hp : fork < .paris)
    (caller child : Evm fork Meter) (hok : child.error = none) (x : Address)
    (hx : x ∈ child.substate.touchedAccounts ∨
      (x = child.message.currentTarget ∧ child.state.accountExistsAndIsEmpty x = true)) :
    x ∈ (incorporateChild fork caller child).substate.touchedAccounts := by
  rw [incorporateChild_eq]
  dsimp only
  rw [ite_of (by rw [hok]; rfl)]
  show x ∈ touchedOnSuccess fork caller child
  unfold touchedOnSuccess
  dsimp only
  rw [ite_of ⟨hsd, hp⟩]
  rcases hx with hx | ⟨rfl, he⟩
  · have hm : x ∈ caller.substate.touchedAccounts.insertMany
        child.substate.touchedAccounts.toList :=
      Std.ExtTreeSet.mem_insertMany_list.mpr (.inr (List.contains_iff_mem.mpr
        (Std.ExtTreeSet.mem_toList.mpr hx)))
    split
    · exact Std.ExtTreeSet.mem_insert.mpr (.inr hm)
    · exact hm
  · rw [ite_of he]
    exact Std.ExtTreeSet.mem_insert_self

/-- A caller that takes in a frame that ends a message under `Msg` is related to itself before.

A message that sends value is sent by the account of the caller frame. -/
private theorem rel_incorporate (hsd : .spuriousDragon ≤ fork) (hp : fork < .paris)
    {caller child : Evm fork Meter} {message : Message fork}
    (hcaller : message.shouldTransferValue = true → message.caller = caller.message.currentTarget)
    (hm : Msg message caller.state caller.substate.child
      (GasMeter.start message.gas message.reservoir) child) :
    Rel caller (incorporateChild fork caller child) := by
  obtain ⟨hmsg, hn, hb, herr, he⟩ := hm
  refine ⟨message_incorporateChild _ _, mem_incorporate caller child, ?_, ?_, fun x hx => ?_⟩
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
      · exact .inr (.inl (mem_incorporate_ok hsd hp caller child hok x (.inl ht)))
      · exact .inr (.inl (mem_incorporate_ok hsd hp caller child hok x
          (.inr ⟨htar.trans hmsg.symm, existsEmpty_of hx⟩)))
      · exact .inr (.inr (hc.trans (hcaller hv)))

/-- A deposit of code that ends with an error puts back the snapshot. -/
private theorem depositCode_error_state {snapshot : TransactionState}
    {evm after : Evm fork Meter} (h : depositCode fork snapshot evm = .ok after)
    (he : after.error.isSome = true) : after.state = evm.state.restoreTxState snapshot := by
  unfold depositCode at h
  split at h
  · cases h
    rfl
  dsimp only at h
  split at h
  · cases h
    rfl
  split at h
  · cases h
    rfl
  rename_i hok _ _
  cases hc : chargeCodeDeposit fork evm.gas evm.output.size with
  | error e =>
    rw [hc] at h
    dsimp only at h
    split at h
    · cases h
      rfl
    · cases h
      exact absurd he hok
  | ok gas =>
    rw [hc] at h
    dsimp only at h
    split at h
    · cases h
      rfl
    · obtain ⟨s, -, h⟩ := bind_ok_iff.mp h
      cases h
      exact absurd he hok

/-- Any new empty account at frame entry is the target or a value-sending caller. -/
private theorem entry_empty (hp : fork < .paris) {message : Message fork}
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
      exact only_touchAccount state _ y hy
    · exact absurd hpar (Nat.not_le_of_lt hp)
  rcases hentry with ⟨-, rfl, -⟩ | ⟨⟨hv, -⟩, hm, -⟩
  · exact (start x hx).elim .inl (fun h => .inr (.inl h))
  · rcases only_moveEther hm x hx with h0 | hc | ht
    · exact (start x h0).elim .inl (fun h => .inr (.inl h))
    · exact .inr (.inr ⟨hv, hc⟩)
    · exact .inr (.inl ht)

/-- A call satisfies `Msg` after its rollback, when its frame ends related to its start. -/
private theorem msg_call (hp : fork < .paris) {message : Message fork}
    {state entry : TransactionState}
    {substate entrySubstate : Substate} {meter : Meter} {ended : Evm fork Meter}
    (hentry : Entered fork message state substate entry entrySubstate)
    (hrun : Rel (startFrame message entry entrySubstate meter) ended) :
    Msg message state substate meter (rollbackOnError state ended) := by
  obtain ⟨hm, -, hn, hb, he⟩ := hrun
  have hbs : ended.state.blockState = state.blockState := hb.trans (blockState_entered hentry)
  have hnl := nonceLe_rollbackOnError hentry ⟨hn, hb⟩
  refine ⟨by rw [message_rollbackOnError, hm]; rfl, hnl.1, hnl.2, fun herr x => ?_, fun x hx => ?_⟩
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
      · rcases entry_empty hp hentry x h0 with h | h | h
        · exact .inl h
        · exact .inr (.inr (.inl h))
        · exact .inr (.inr (.inr h))
      · exact .inr (.inl ht)
      · exact .inr (.inr (.inl htar))

/-- A creation from Spurious Dragon satisfies `MsgCreate` after its deposit. -/
private theorem msg_create (hsd : .spuriousDragon ≤ fork) {message : Message fork}
    {state prepared : TransactionState} {substate : Substate} {meter : Meter}
    {evm after : Evm fork Meter}
    (hg : (state.getAccount message.currentTarget).nonce ≠ MAX_NONCE)
    (hprep : prepareCreation fork state message.currentTarget = .ok prepared)
    (hm : Msg message prepared substate meter evm) (hd : depositCode fork state evm = .ok after) :
    MsgCreate message state substate meter after := by
  obtain ⟨htgt, hn, hb, -, he⟩ := hm
  have hbs : evm.state.blockState = state.blockState := hb.trans (blockState_prepareCreation hprep)
  have hnl := nonceLe_prepareCreation_depositCode hg hprep ⟨hn, hb⟩ hd
  have hone : 1 ≤ (prepared.getAccount message.currentTarget).nonce := by
    rcases prepareCreation_eq_ok hprep with ⟨-, hinc⟩ | ⟨hsd', -⟩
    · rw [(TransactionState.getAccount_incrementNonce hinc).1]
      exact one_le_succ hg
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
        x = message.currentTarget ∨ (message.shouldTransferValue = true ∧ x = message.caller) := by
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
    · rcases only_setCode hs x hx with hx' | hxt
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

/-- A relation of a caller and a child by kind gives `Msg` of the child. -/
private theorem msg_of_byKind {caller child : Evm fork Meter} {message : Message fork}
    (hc : ChildRelByKind Msg MsgCreate caller message child) :
    ChildRel Msg caller message child := by
  unfold ChildRelByKind at hc
  revert hc
  cases message.target with
  | some _ => exact id
  | none => exact fun h => h.1

/-- Every call satisfies `Msg` and every creation satisfies `MsgCreate`. -/
private theorem processMessage_msg [LawfulGasMeter Meter]
    -- The fork is Spurious Dragon or later.
    (hsd : .spuriousDragon ≤ fork)
    -- The fork is before Paris, and `n` is the message gas bound.
    (hp : fork < .paris) (n : Nat) :
    -- Every call message satisfies `Msg`.
    (∀ (message : Message fork) (state : TransactionState) (substate : Substate) (meter : Meter)
      (held : GasMeter.gasHeld meter ≤ message.gas), message.gas = n →
      ∀ ended, processMessage fork message state substate meter held = .ok ended →
        Msg message state substate meter ended.val) ∧
    -- Every creation message satisfies `MsgCreate`.
    (∀ (message : Message fork) (state : TransactionState) (substate : Substate) (meter : Meter)
      (held : GasMeter.gasHeld meter ≤ message.gas), message.gas = n →
      ∀ ended, processCreateMessage fork message state substate meter held = .ok ended →
        (state.getAccount message.currentTarget).nonce ≠ MAX_NONCE →
        MsgCreate message state substate meter ended.val) := by
  have rs := rules (fork := fork) (Meter := Meter)
  refine processMessage_rel_guarded_byKind (R := Rel) (Inv := fun _ => True) (Mcall := Msg)
    (Mcreate := MsgCreate) rs.refl (fun hab hbc => rs.trans hab hbc) (fun _ _ => trivial)
    (fun _ _ _ => rs.static (staticStep_exceptionalHalt _ _)) ?_
    (fun _ _ => rs.sameContext ⟨rfl, rfl, rfl, rfl⟩)
    (fun h _ => rs.static (staticStep_runPrecompile h))
    (fun hentry hrun => msg_call hp hentry (hrun trivial))
    (fun hg hprep hm hd => msg_create hsd hg hprep hm hd) n
  intro evm result _ h
  rcases rs.step
      (C := fun caller message child =>
        (message.shouldTransferValue = true → message.caller = caller.message.currentTarget) ∧
          ChildRelByKind Msg MsgCreate caller message child)
      (fun hc => rel_incorporate hsd hp hc.1 (msg_of_byKind hc.2)) h with
    ⟨-, after, rfl, hstep⟩ | ⟨-, keeps⟩
  · exact rs.selfdestructStep (fun _ _ hf => rel_finishSelfdestruct hsd hp hf) hstep
  · cases result with
    | next after => exact keeps
    | child caller message resume =>
      exact ⟨keeps.1, fun child after hres hc => keeps.2 child after hres
        ⟨fun hv => by rw [keeps.1.1]; exact step_eq_child_caller h hv, hc⟩⟩

end Messages

/-! ## Transactions -/

/-- No new address holds the empty account from `s` to `s'`. -/
private def Keeps (s s' : TransactionState) : Prop :=
  ∀ x, s'.getAccountOptional x = some EMPTY_ACCOUNT → s.getAccountOptional x = some EMPTY_ACCOUNT

private theorem Keeps.trans {s₁ s₂ s₃ : TransactionState} (h₁ : Keeps s₁ s₂) (h₂ : Keeps s₂ s₃) :
    Keeps s₁ s₃ :=
  fun x h => h₁ x (h₂ x h)

/-- An address with a positive balance does not hold the empty account. -/
private theorem ne_empty_of_balance {tx : TransactionState} {x : Address}
    (h : 0 < (tx.getAccount x).balance.toNat) : tx.getAccountOptional x ≠ some EMPTY_ACCOUNT := by
  intro he
  unfold TransactionState.getAccount at h
  rw [he] at h
  exact Nat.lt_irrefl 0 h

/-- Creating ether with a positive final balance adds no empty account. -/
private theorem keep_createEther {tx tx' : TransactionState} {a : Address} {amount : U256}
    (h : tx.createEther fork a amount = .ok tx')
    (hpos : 0 < (tx.getAccount a).balance.toNat + amount.toNat) : Keeps tx tx' := by
  intro x hx
  rcases only_modifyState h x hx with h0 | rfl
  · exact h0
  · refine absurd hx (ne_empty_of_balance ?_)
    rw [(TransactionState.getAccount_createEther h x).1, ite_of rfl]
    exact hpos

/-- The value of a word below `2^256`. -/
private theorem toNat_ofNat_of_lt {n : Nat} (h : n < 2 ^ 256) : (BitVec.ofNat 256 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

/-- A condition with an insertion keeps every member. -/
private theorem mem_ite_insert {c : Prop} [Decidable c] {s : Std.ExtTreeSet Address} {a x : Address}
    (h : x ∈ s) : x ∈ (if c then s.insert a else s) := by
  split
  · exact Std.ExtTreeSet.mem_insert.mpr (.inr h)
  · exact h

section Messages

variable {Meter : Type} [GasMeter Meter]

/-- The output of a frame that succeeds has the touched accounts it is given. -/
private theorem touched_ofFrame_ok {evm : Evm fork Meter} {refund : Nat}
    {touched : Std.ExtTreeSet Address}
    (h : ¬evm.error.isSome = true) :
    (CallOutput.ofFrame evm refund touched).touchedAccounts = touched := by
  unfold CallOutput.ofFrame
  split
  · contradiction
  · rfl

/-- The first frame of a message runs from its caller at its target. -/
private theorem first_message {chainId : Nat} {message : Message fork} {state : TransactionState}
    {substate : Substate} {auths : List Authorization} {paid : Std.ExtTreeSet Address}
    {first : FirstFrame fork Meter}
    (h : prepareFirstFrame (Meter := Meter) chainId message state substate auths paid = .ok first) :
    first.message.caller = message.caller ∧
      first.message.currentTarget = message.currentTarget := by
  cases ht : message.target with
  | none =>
    obtain ⟨run, rfl⟩ := prepareFirstFrame_create_steps ht h
    exact ⟨rfl, rfl⟩
  | some target =>
    obtain ⟨done, -, read, meter, code, -, -, -,
        ⟨-, rfl⟩ | ⟨delegate, meter', code', -, -, -, rfl⟩⟩ :=
      prepareFirstFrame_call_eq_ok ht h
    · exact ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩

/-- An authorization adds no empty account because its authority gets a positive nonce. -/
private theorem keep_applyAuthorization {chainId : Nat} {done done' : Delegations Meter}
    {auth : Authorization} (h : applyAuthorization fork chainId done auth = .ok done') :
    Keeps done.state done'.state := by
  intro x hx
  rcases applyAuthorization_cases h with rfl | ⟨authority, hscope, -, ⟨-, rfl⟩ |
    ⟨haccept, paid, st, refund, hpay, hdelegate, rfl⟩⟩
  · exact hx
  · exact hx
  · obtain ⟨hstate, -, -⟩ := state_payAuthorization hpay
    obtain ⟨coded, hcode, h⟩ := bind_ok_iff.mp hdelegate
    obtain ⟨bumped, hnonce, h⟩ := bind_ok_iff.mp h
    have e := (Prod.mk.inj (Except.ok.inj h)).1
    rw [hstate] at hcode
    have hx' : bumped.getAccountOptional x = some EMPTY_ACCOUNT := by rw [e]; exact hx
    have hg : (coded.getAccount authority).nonce ≠ MAX_NONCE := by
      rw [(TransactionState.getAccount_setCode hcode).1,
        TransactionState.getAccount_recordAccountRead]
      show (done.state.getAccount authority).nonce ≠ MAX_NONCE
      rw [nonce_of_authorityAccepts haccept]
      exact UInt64.ne_of_lt (nonce_lt_of_authorizationInScope hscope)
    have hone : 1 ≤ (bumped.getAccount authority).nonce := by
      rw [(TransactionState.getAccount_incrementNonce hnonce).1]
      exact one_le_succ hg
    rcases only_modifyState hnonce x hx' with h1 | h1
    · rcases only_setCode hcode x h1 with h2 | h2
      · exact h2
      · subst h2
        exact absurd hx' (ne_empty_of_nonce hone)
    · subst h1
      exact absurd hx' (ne_empty_of_nonce hone)

/-- Authorizations that succeed make no address newly hold the empty account. -/
private theorem keep_foldlM_applyAuthorization {chainId : Nat} {auths : List Authorization}
    {start done : Delegations Meter}
    (h : auths.foldlM (applyAuthorization fork chainId) start = .ok done) :
    Keeps start.state done.state :=
  foldlM_ok_rel (fun a b : Delegations Meter => Keeps a.state b.state) (fun _ _ h => h)
    (fun hab hbc => hab.trans hbc) (fun _ _ _ h => keep_applyAuthorization h) h

/-- A transaction message lowers no nonce and leaves any new empty account touched. -/
private theorem keep_processMessageCall [LawfulGasMeter Meter]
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
    -- The message call produces `output`.
    (h : processMessageCall (Meter := Meter) chainId message state substate auths paid =
      .ok output) :
    -- No nonce falls, and every new empty account is touched.
    NonceLe state output.state ∧ ∀ x, output.state.getAccountOptional x = some EMPTY_ACCOUNT →
      state.getAccountOptional x = some EMPTY_ACCOUNT ∨ x ∈ output.touchedAccounts := by
  rw [processMessageCall_unfold] at h
  rcases hfirst : prepareFirstFrame (Meter := Meter) chainId message state substate auths paid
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
  obtain ⟨fc, ft⟩ := first_message hfirst
  cases ht : message.target with
  | none =>
    rw [ht] at h reads
    have same : State.TransactionState.SameOutside [] state first.state := reads.1
    obtain ⟨⟨evm, used⟩, hrun, h⟩ := bind_ok_iff.mp h
    cases h
    obtain ⟨⟨-, hn, -, herr, he⟩, htgt⟩ :=
      (processMessage_msg (Meter := Meter) hsd hp _).2 _ _ _ _ _ rfl _ hrun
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
        rw [touched_ofFrame_ok hE]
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
    obtain ⟨⟨evm, used⟩, hrun, h⟩ := bind_ok_iff.mp h
    cases h
    obtain ⟨-, hn, -, herr, he⟩ :=
      (processMessage_msg (Meter := Meter) hsd hp _).1 _ _ _ _ _ rfl _ hrun
    have hn0 : NonceLe state first.state :=
      (nonceLe_foldlM_applyAuthorization hdone).trans (NonceLe.of_sameOutside same)
    have hk : Keeps state first.state := fun x hx =>
      keep_foldlM_applyAuthorization hdone x (by rw [← (same x List.not_mem_nil).1]; exact hx)
    rw [state_ofFrame]
    refine ⟨hn0.trans hn, fun x hx => ?_⟩
    by_cases hE : evm.error.isSome = true
    · left
      rw [herr hE x] at hx
      exact hk x hx
    · rcases he x hx with h0 | ht' | htar | ⟨-, hc⟩
      · exact .inl (hk x h0)
      · right
        rw [touched_ofFrame_ok hE]
        exact mem_ite_insert ht'
      · right
        rw [touched_ofFrame_ok hE]
        have hxt : x = target := htar.trans (ft.trans (htarget target ht))
        subst hxt
        rw [ite_of ⟨hsd, hp, existsEmpty_of hx⟩]
        exact Std.ExtTreeSet.mem_insert_self
      · exfalso
        subst hc
        exact ne_empty_of_nonce (Nat.le_trans (by rw [fc]; exact hcaller) ((hn0.trans hn) _)) hx

/-- A transaction run between Spurious Dragon and Paris adds no empty account. -/
private theorem keep_runTransaction [LawfulGasMeter Meter] (hsd : .spuriousDragon ≤ fork)
    (hp : fork < .paris) {env : BlockEnvironment fork} {block : BlockState}
    {included : Included} {tx : Transaction} {precompiles : Address → Option Address}
    {lifted : LiftedRules} {out : TransactionOutput}
    (guard : ((TransactionState.ofBlock block).getAccount included.sender).nonce ≠ MAX_NONCE)
    (h : runTransaction Meter env block included tx precompiles lifted = .ok out) :
    Keeps (TransactionState.ofBlock block) out.state := by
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
    have hmid : 1 ≤ (mid.getAccount included.sender).nonce := by
      rw [(TransactionState.getAccount_incrementNonce h1).1]
      exact one_le_succ guard
    refine Nat.le_trans hmid (nonceLe_modifyState (fun a' hf => ?_) h2 _)
    split at hf
    · cases hf
      exact Nat.le_refl _
    · cases hf
  have kb : Keeps (TransactionState.ofBlock block) bought := by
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
  obtain ⟨hnl, hk⟩ := keep_processMessageCall (Meter := Meter) hsd hp htgt hone houtput
  -- The settlement credits the sender, whose nonce is positive, and the beneficiary.
  obtain ⟨refunded, hr1, hr2, -⟩ := settleGas_eq_ok_iff.mp hsettle
  have kr : Keeps output.state refunded := by
    intro x hx
    have hce := (creditEther_eq_ok hr1).2
    rcases only_modifyState hce x hx with h0 | hs
    · exact h0
    · subst hs
      exact absurd hx (ne_empty_of_nonce
        (Nat.le_trans (Nat.le_trans hone (hnl _)) (nonceLe_createEther hce _)))
  have ks : Keeps refunded settled := by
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
      refine keep_createEther hce ?_
      rw [toNat_ofNat_of_lt hfit]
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
      · exact absurd ⟨hsd, htouch, existsEmpty_of hx'⟩ hnot

end Messages

/-- A transaction between Spurious Dragon and Paris adds no empty account. -/
private theorem keep_processTransaction (hsd : .spuriousDragon ≤ fork) (hp : fork < .paris)
    {env : BlockEnvironment fork} {block : BlockState} {included : Included} {tx : Transaction}
    {out : TransactionOutput}
    (guard : ((TransactionState.ofBlock block).getAccount included.sender).nonce ≠ MAX_NONCE)
    (h : processTransaction env block included tx = .ok out) :
    Keeps (TransactionState.ofBlock block) out.state := by
  rw [processTransaction_unfold] at h
  split at h
  · exact keep_runTransaction hsd hp guard h
  · exact keep_runTransaction hsd hp guard h

/-! ## The body of a block -/

/-- The block reward is between 8 wei and 5 ether. -/
private theorem blockReward_bounds (hp : fork < .paris) :
    8 ≤ blockReward fork ∧ blockReward fork ≤ 5000000000000000000 := by
  have e : blockReward fork = if fork < .byzantium then 5 * WEI_PER_ETHER
      else if fork < .constantinople then 3 * WEI_PER_ETHER
      else if fork < .paris then 2 * WEI_PER_ETHER else 0 := rfl
  rw [e]
  split
  · decide
  · split
    · decide
    · decide

/-- The block beneficiary reward with at most two ommers is positive and below `2^256`. -/
private theorem minerReward_bounds (hp : fork < .paris) {n : Nat} (hn : n ≤ 2) :
    0 < minerReward fork n ∧ minerReward fork n < 2 ^ 256 := by
  show 0 < blockReward fork + n * (blockReward fork / 32) ∧
    blockReward fork + n * (blockReward fork / 32) < 2 ^ 256
  obtain ⟨h8, h5⟩ := blockReward_bounds hp
  have hm : n * (blockReward fork / 32) ≤ 2 * blockReward fork :=
    Nat.le_trans (Nat.mul_le_mul_right _ hn) (Nat.mul_le_mul_left _ (Nat.div_le_self _ _))
  omega

/-- The ommer reward for an ommer at most six blocks older is positive and below `2^256`. -/
private theorem ommerReward_bounds (hp : fork < .paris) {age : Nat} (hage : age ≤ 6) :
    0 < ommerReward fork age ∧ ommerReward fork age < 2 ^ 256 := by
  show 0 < blockReward fork - age * (blockReward fork / 8) ∧
    blockReward fork - age * (blockReward fork / 8) < 2 ^ 256
  obtain ⟨h8, h5⟩ := blockReward_bounds hp
  have hm : age * (blockReward fork / 8) ≤ 6 * (blockReward fork / 8) :=
    Nat.mul_le_mul_right _ hage
  omega

/-- A block whose ommers pass their checks holds at most two, each at most six blocks older. -/
private theorem ommers_of_validateOmmers {config : ChainConfig} {checkSeal : Bool}
    {recent : List RecentBlock} {header : Header fork} {ommers : List ((f : Fork) × Header f)}
    (h : validateOmmers config checkSeal recent header ommers = .ok ()) :
    ommers.length ≤ 2 ∧ ∀ ommer ∈ ommers, header.number - ommer.2.number ≤ 6 := by
  unfold validateOmmers at h
  obtain ⟨_, -, h⟩ := bind_ok_iff.mp h
  obtain ⟨_, -, h⟩ := bind_ok_iff.mp h
  obtain ⟨_, -, h⟩ := bind_ok_iff.mp h
  obtain ⟨_, hcount, h⟩ := bind_ok_iff.mp h
  obtain ⟨ommerHashes, hhashes, h⟩ := bind_ok_iff.mp h
  obtain ⟨_, -, h⟩ := bind_ok_iff.mp h
  obtain ⟨_, -, h⟩ := bind_ok_iff.mp h
  obtain ⟨_, -, h⟩ := bind_ok_iff.mp h
  obtain ⟨_, -, h⟩ := bind_ok_iff.mp h
  have hlast := forM_ok_iff.mp h
  have hlen : ommerHashes.length = ommers.length := mapM_ok_length hhashes
  refine ⟨ensure_ok_iff.mp hcount, fun ommer hm => ?_⟩
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hm
  have hpair : (ommers[i], ommerHashes[i]'(hlen ▸ hi)) ∈ ommers.zip ommerHashes := by
    rw [List.mem_iff_getElem]
    exact ⟨i, by simp [hlen, hi], by simp⟩
  have hp := hlast _ hpair
  obtain ⟨_, -, hp⟩ := bind_ok_iff.mp hp
  obtain ⟨_, -, hp⟩ := bind_ok_iff.mp hp
  obtain ⟨_, hage, -⟩ := bind_ok_iff.mp hp
  have hage := ensure_ok_iff.mp hage
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hage
  exact hage.2

/-- A state that joins a body is read by the block state of the body. -/
private theorem keep_joinCall {body body' : BodyState} {tx : TransactionState}
    (h : body.joinCall tx = .ok body') : Keeps tx (TransactionState.ofBlock body'.blockState) := by
  obtain ⟨_, -, rfl⟩ := BodyState.joinCall_eq_ok h
  intro x hx
  rw [TransactionState.getAccountOptional_ofBlock_incorporateTxIntoBlock] at hx
  exact hx

/-- A non-DAO block body between Spurious Dragon and Paris adds no empty account. -/
private theorem keep_applyBody (hsd : .spuriousDragon ≤ fork) (hp : fork < .paris)
    {config : ChainConfig} {env : BlockEnvironment fork} {block : Block fork Transaction}
    {start : BlockState} {output : BlockOutput fork}
    (hdao : daoForkBlock config ≠ some block.header.number) (hn : block.ommers.length ≤ 2)
    (hage : ∀ ommer ∈ block.ommers, block.header.number - ommer.2.number ≤ 6)
    (h : applyBody config env block start = .ok output) :
    Keeps (TransactionState.ofBlock start) (TransactionState.ofBlock output.block) := by
  have before : ∀ {f : Fork}, .paris ≤ f → ¬f ≤ fork :=
    fun hf hle => Nat.not_le_of_lt hp (Nat.le_trans hf hle)
  obtain ⟨run, rfl⟩ := applyBody_steps h
  -- The DAO transfer runs only at the DAO Fork block.
  have hT : run.transferred = start := by
    have ht := run.transferredOk
    unfold daoTransfer at ht
    simp only [show ¬(fork < Fork.paris ∧ daoForkBlock config = some block.header.number) from
      fun hd => hdao hd.2, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at ht
    exact ht.symm
  -- Before Dencun and Pectra, no system call runs at the start.
  have kStarted : Keeps (TransactionState.ofBlock start)
      (TransactionState.ofBlock run.started.blockState) := by
    obtain ⟨mid, -, hNoFirst, -, hNoSecond⟩ := startSystemCalls_eq_ok run.startedOk
    rw [hNoSecond (before (by decide)), hNoFirst (before (by decide)), hT]
    exact fun _ h => h
  -- Each transaction keeps the empty-account invariant.
  have kTxs : Keeps (TransactionState.ofBlock start) (TransactionState.ofBlock run.txs.block) :=
    kStarted.trans (applyTransactions_steps
      (fun a b => Keeps (TransactionState.ofBlock a.block) (TransactionState.ofBlock b.block))
      (fun _ _ h => h)
      (fun ab bc => ab.trans bc)
      (fun hstep => by
        obtain ⟨txRun, rfl⟩ := applyTransaction_steps hstep
        exact (keep_processTransaction hsd hp (checkInclusion_sender_nonce_ne txRun.includedOk)
          txRun.outOk).trans (keep_joinCall txRun.bodyOk))
      run.txsOk).1
  -- Before Shapella, no withdrawal; before Pectra, no request.
  have kRequested : Keeps (TransactionState.ofBlock start)
      (TransactionState.ofBlock run.requested.blockState) := by
    obtain ⟨hNoPectra, -⟩ := blockRequests_eq_ok run.requestedOk
    rw [(RequestsOutput.mk.inj (hNoPectra (before (by decide)))).1,
      run.withdrawnBefore (before (by decide))]
    exact kTxs
  -- Before Paris, the rewards are positive.
  obtain ⟨tx, htx, hrew⟩ := runAsTransaction_eq_ok run.rewardedOk
  show Keeps _ (TransactionState.ofBlock run.rewarded)
  rw [hrew]
  unfold payRewards at htx
  simp only [show ¬Fork.paris ≤ fork from Nat.not_le_of_lt hp, ↓reduceIte] at htx
  obtain ⟨mined, hmined, hommers⟩ := bind_ok_iff.mp htx
  have kMined : Keeps (TransactionState.ofBlock run.requested.blockState) mined := by
    have hb := minerReward_bounds hp
      (n := (block.ommers.map fun ommer => (ommer.2.coinbase, ommer.2.number)).length)
      (by rw [List.length_map]; exact hn)
    refine keep_createEther hmined ?_
    rw [toNat_ofNat_of_lt hb.2]
    exact Nat.lt_of_lt_of_le hb.1 (Nat.le_add_left _ _)
  have kOmmers : Keeps mined tx :=
    foldlM_ok_invariant_of_mem (fun t => Keeps mined t)
      (fun b y b' mem hb hstep => by
        obtain ⟨ommer, hm, rfl⟩ := List.mem_map.mp mem
        have hs : b.createEther fork ommer.2.coinbase
            (BitVec.ofNat 256 (ommerReward fork (block.header.number - ommer.2.number))) =
            .ok b' := hstep
        have hr := ommerReward_bounds hp (hage ommer hm)
        refine hb.trans (keep_createEther hs ?_)
        rw [toNat_ofNat_of_lt hr.2]
        exact Nat.lt_of_lt_of_le hr.1 (Nat.le_add_left _ _))
      (fun _ h => h) hommers
  refine kRequested.trans (kMined.trans (kOmmers.trans fun x hx => ?_))
  rw [TransactionState.getAccountOptional_ofBlock_incorporateTxIntoBlock] at hx
  exact hx


/-- From Spurious Dragon to before Paris, a non-DAO block adds no empty account. -/
theorem emptyAccount_of_stateTransition_before_paris {fork : Fork} {chain : BlockChain}
    {block : Block fork Transaction} {checkSeal : Bool} {post : State} {address : Address}
    -- The fork is Spurious Dragon or later.
    (hsd : .spuriousDragon ≤ fork)
    -- The fork is before Paris.
    (hp : fork < .paris)
    -- The block is not the chain's DAO Fork block.
    (hdao : daoForkBlock chain.config ≠ some block.header.number)
    -- The block passes the transition, with the state `post` after it.
    (h : stateTransition chain block checkSeal = .ok post)
    -- The address holds an empty account after the block.
    (empty : post.getAccountOptional address = some EMPTY_ACCOUNT) :
    -- It already held one before the block.
    chain.state.getAccountOptional address = some EMPTY_ACCOUNT := by
  obtain ⟨run, rfl⟩ := stateTransition_steps h
  obtain ⟨_, -, hbody, -⟩ := runBody_eq_ok.mp run.bodyOk
  obtain ⟨hn, hage⟩ := ommers_of_validateOmmers (checkBlock_validateOmmers hp run.checksOk)
  have done := keep_applyBody hsd hp hdao hn hage hbody
  change run.body.output.block.applyChanges.getAccountOptional address = some EMPTY_ACCOUNT at empty
  rw [State.BlockState.getAccountOptional_applyChanges] at empty
  have := done address empty
  simpa [TransactionState.ofBlock, TransactionState.getAccountOptional] using this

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
  by_cases hp : .paris ≤ fork
  · exact emptyAccount_of_stateTransition hp h empty
  · have hlt : fork < .paris := Nat.lt_of_not_le hp
    exact emptyAccount_of_stateTransition_before_paris hsd hlt (hdao hlt) h empty

/-- Along non-DAO blocks from Spurious Dragon onward, no empty account appears. -/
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
    chain.state.getAccountOptional address = some EMPTY_ACCOUNT := by
  exact BlockChain.Reaches.invariant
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
