module

public import EthLib.Execution.Proofs.Evm.Call.NoEmptyAccount
public import EthLib.Execution.Proofs.Transactions.StorageAt

/-!
# Proofs: from Paris, a transaction adds no empty account

Each of its parts adds none: buying gas, the authorizations, the message, settlement and deletions.

So up to BPO5, an accepted authorization refunds what EIP-7702 says, if its authority was not empty.

Source of the refund: [EIP-7702, Behavior][eip7702], step 7.

[eip7702]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-7702.md#behavior
-/

@[expose] public section

namespace EthLib.Execution.Transactions

open EthLib.Base
open EthLib.Execution.Evm
open EthLib.Execution.State (Account BlockState EMPTY_ACCOUNT TransactionState)
open EthLib.Execution.State.TransactionState (AddsNoEmptyAccount addsNoEmptyAccount_modifyState
  addsNoEmptyAccount_setCode)

variable {fork : Fork} {Meter : Type} [GasMeter Meter]

/-! ## The parts of a transaction -/

/-- From Paris, the purchase of gas adds no empty account. -/
theorem addsNoEmptyAccount_buyGas {env : BlockEnvironment fork} {state bought : TransactionState}
    {sender : Address} {tx : Transaction} {lifted : LiftedRules}
    -- The fork is Paris or later.
    (hfork : .paris ≤ fork)
    -- The purchase of the gas of `tx` gives `bought`.
    (h : buyGas env state sender tx lifted = .ok bought) :
    -- Each empty account of `bought` was already empty in `state`.
    state.AddsNoEmptyAccount bought := by
  unfold buyGas at h
  obtain ⟨raised, hnonce, hdebit⟩ := bind_ok_iff.mp h
  exact (addsNoEmptyAccount_modifyState hfork hnonce).trans
    (addsNoEmptyAccount_modifyState hfork hdebit)

/-- From Paris, a list of authorizations adds no empty account. -/
theorem addsNoEmptyAccount_foldlM_applyAuthorization {chainId : Nat} {auths : List Authorization}
    {start done : Delegations Meter}
    -- The fork is Paris or later.
    (hfork : .paris ≤ fork)
    -- The authorizations `auths`, applied in order from `start`, leave `done`.
    (h : auths.foldlM (applyAuthorization fork chainId) start = .ok done) :
    -- Each empty account of `done` was already empty in `start`.
    start.state.AddsNoEmptyAccount done.state :=
  rel_foldlM_applyAuthorization .refl .trans (fun _ _ => .of_getAccountOptional fun _ => rfl)
    (addsNoEmptyAccount_modifyState hfork) (addsNoEmptyAccount_setCode hfork) h

/-- Up to BPO5, an authority that held no empty account earns what EIP-7702 refunds.

An accepted authorization refunds 25000 - 12500 = 12500 unless its authority is empty (step 7).

EthLib tests whether the authority has an account, and the two agree here.

It assumes Paris or later, and no empty account at the authority before the first authorization. -/
theorem refund_applyAuthorization_of_not_empty {chainId : Nat} {authority : Address}
    -- Take an authorization, those before it in the list, and what they leave.
    {earlier : List Authorization} {auth : Authorization} {start before after : Delegations Meter}
    -- The fork is Paris or later.
    (hparis : .paris ≤ fork)
    -- The fork is before Glamsterdam, so BPO5 or earlier.
    (hglamsterdam : fork < .glamsterdam)
    -- The authority holds no empty account before the first authorization of the list.
    (notEmpty : start.state.getAccountOptional authority ≠ some EMPTY_ACCOUNT)
    -- The earlier authorizations leave `before`.
    (hbefore : earlier.foldlM (applyAuthorization fork chainId) start = .ok before)
    -- The authorization then leaves `after`.
    (hafter : applyAuthorization fork chainId before auth = .ok after)
    -- It names this chain or chain ID 0, with a nonce below 2^64 - 1.
    (hscope : authorizationInScope chainId auth = true)
    -- Its signature recovers to `authority`.
    (hrecover : recoverAuthority auth = some authority)
    -- The authority accepts it: its code is empty or an indicator, and the nonces match.
    (haccept : authorityAccepts before.state authority auth = .ok true) :
    -- The refund grows by 12500, unless the authority reads as nonce 0, balance 0 and no code.
    after.refund = before.refund +
      if before.state.getAccount authority = EMPTY_ACCOUNT then 0 else 12500 := by
  have held := State.TransactionState.accountExists_iff_getAccount_ne_empty
    (Bool.eq_false_iff.mpr fun empty => notEmpty
      (addsNoEmptyAccount_foldlM_applyAuthorization hparis hbefore authority
        ((accountExistsAndIsEmpty_iff_eq_some _ _).mp empty)))
  rw [refund_applyAuthorization_of_accepts hglamsterdam hscope hrecover haccept hafter]
  simp only [held, ne_eq, ite_not]

/-- Without empty accounts at the start, only the first acceptance at an empty authority earns 0. -/
theorem authorizationRefund_eq_of_noEmptyAccount {chainId : Nat}
    -- The state after buying gas and the original authorization list.
    {state : TransactionState} {auths : List Authorization}
    -- None of the recovered authorities holds an empty account.
    (notEmpty : ∀ address ∈ recoveredAuthorities chainId auths,
      state.getAccountOptional address ≠ some EMPTY_ACCOUNT) :
    -- The first acceptance at an empty address creates its account and earns no credit.
    authorizationRefund chainId state auths =
      ((recoveredAuthorities chainId auths).map fun address =>
        12500 * (acceptedCount chainId state auths address -
          if state.getAccount address = EMPTY_ACCOUNT then 1 else 0)).sum := by
  unfold authorizationRefund
  refine congrArg List.sum (List.map_congr_left fun address mem => ?_)
  have held := State.TransactionState.accountExists_iff_getAccount_ne_empty
    (Bool.eq_false_iff.mpr fun empty => notEmpty address mem
      ((accountExistsAndIsEmpty_iff_eq_some _ _).mp empty))
  simp only [held, ne_eq, ite_not]

variable [LawfulGasMeter Meter]

/-- From Paris, a message call adds no empty account, whether its frame fails or not. -/
theorem addsNoEmptyAccount_processMessageCall {chainId : Nat} {message : Message fork}
    {state : TransactionState} {substate : Substate} {auths : List Authorization}
    {paid : Std.ExtTreeSet Address} {output : CallOutput}
    -- The fork is Paris or later.
    (hfork : .paris ≤ fork)
    -- The message call gives `output`, which may record an error.
    (h : processMessageCall (Meter := Meter) chainId message state substate auths paid =
      .ok output) :
    -- Each empty account of the output was already empty in `state`.
    state.AddsNoEmptyAccount output.state := by
  rcases processMessageCall_ok_cases h with ⟨_, _, -, -, rfl⟩ | ⟨first, hfirst, hcase⟩
  · -- A halt before the first frame keeps the state, up to its reads.
    exact .of_getAccountOptional fun _ => rfl
  have start := rel_prepareFirstFrame .refl .trans (fun _ _ => .of_getAccountOptional fun _ => rfl)
    (addsNoEmptyAccount_modifyState hfork) (addsNoEmptyAccount_setCode hfork) hfirst
  rcases hcase with ⟨-, evm, used, hrun, rfl⟩ | ⟨_, -, evm, used, hrun, rfl⟩ <;>
    rw [state_ofFrame]
  · have ran := addsNoEmptyAccount_processCreateMessage hfork hrun
    exact start.trans ran
  · have ran := addsNoEmptyAccount_processMessage hfork hrun
    exact start.trans ran

/-- From Paris, the settlement of gas adds no empty account. -/
private theorem addsNoEmptyAccount_settleGas {env : BlockEnvironment fork}
    {state settled : TransactionState} {sender : Address} {tx : Transaction}
    {gasLeft refundCounter gasUsed : Nat} {lifted : LiftedRules} (hfork : .paris ≤ fork)
    (h : settleGas env state sender tx gasLeft refundCounter lifted = .ok (settled, gasUsed)) :
    state.AddsNoEmptyAccount settled := by
  obtain ⟨refunded, hrefund, hfee, -⟩ := settleGas_eq_ok_iff.mp h
  -- From Paris, the priority fee is a plain credit, like the refund, with no special touch.
  rw [payBeneficiary_of_paris hfork] at hfee
  exact (addsNoEmptyAccount_modifyState hfork (creditEther_eq_ok hrefund).2).trans
    (addsNoEmptyAccount_modifyState hfork (creditEther_eq_ok hfee).2)

/-- At every fork, the deletions at the end of a transaction add no empty account. -/
theorem addsNoEmptyAccount_deleteAccounts {state state' : TransactionState}
    {output : CallOutput}
    -- The deletions after the call `output` give `state'`.
    (h : deleteAccounts fork state output = .ok state') :
    -- Each empty account of `state'` was already empty in `state`.
    state.AddsNoEmptyAccount state' := by
  intro address empty
  rw [getAccountOptional_deleteAccounts h] at empty
  split at empty
  · -- A marked account that stays keeps a balance other than 0, so it is not empty.
    split at empty
    · rename_i kept
      exact absurd (congrArg Account.balance (Option.some.inj empty)) kept.2
    · cases empty
  · split at empty
    · cases empty
    · exact empty

/-- From Paris, a transaction run with any gas meter adds no empty account. -/
private theorem addsNoEmptyAccount_runTransaction {env : BlockEnvironment fork}
    {block : BlockState} {included : Included} {tx : Transaction}
    {precompiles : Address → Option Address} {lifted : LiftedRules} {out : TransactionOutput}
    (hfork : .paris ≤ fork)
    (h : runTransaction Meter env block included tx precompiles lifted = .ok out) :
    (TransactionState.ofBlock block).AddsNoEmptyAccount out.state := by
  rw [runTransaction_unfold] at h
  obtain ⟨target, -, h⟩ := bind_ok_iff.mp h
  obtain ⟨bought, hbought, h⟩ := bind_ok_iff.mp h
  obtain ⟨message, -, h⟩ := bind_ok_iff.mp h
  obtain ⟨output, houtput, h⟩ := bind_ok_iff.mp h
  obtain ⟨⟨settled, used⟩, hsettle, h⟩ := bind_ok_iff.mp h
  obtain ⟨deleted, hdelete, h⟩ := bind_ok_iff.mp h
  cases h
  exact (addsNoEmptyAccount_buyGas hfork (mapError_ok_iff.mp hbought)).trans
    ((addsNoEmptyAccount_processMessageCall hfork houtput).trans
      ((addsNoEmptyAccount_settleGas hfork (mapError_ok_iff.mp hsettle)).trans
        (addsNoEmptyAccount_deleteAccounts (mapError_ok_iff.mp hdelete))))

/-- From Paris, a transaction adds no empty account to the block state that it runs on. -/
theorem addsNoEmptyAccount_processTransaction {env : BlockEnvironment fork}
    {block : BlockState} {included : Included} {tx : Transaction}
    {precompiles : Address → Option Address} {lifted : LiftedRules} {out : TransactionOutput}
    -- The fork is Paris or later.
    (hfork : .paris ≤ fork)
    -- The transaction runs on the block state `block` and gives `out`.
    (h : processTransaction env block included tx precompiles lifted = .ok out) :
    -- Each empty account after the transaction was already empty in the block state.
    (TransactionState.ofBlock block).AddsNoEmptyAccount out.state := by
  rw [processTransaction_unfold] at h
  split at h <;> exact addsNoEmptyAccount_runTransaction hfork h

end EthLib.Execution.Transactions
