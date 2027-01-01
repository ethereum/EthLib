module

public import EthLib.Execution.Proofs.Transactions.Unfold
public import EthLib.Execution.Proofs.Evm.Call.Nonce
public import EthLib.Execution.Proofs.Transactions.Authorization
public import EthLib.Execution.Proofs.Transactions.Process
import Batteries.Data.List.Lemmas
import EthLib.Execution.Proofs.Evm.Call.StateGasRestore
import EthLib.Execution.Proofs.Transactions.FirstFrame

/-!
# Proofs: what a transaction whose message fails leaves

When the message of a transaction fails, every write of the message is undone.

The transaction still leaves the writes that come before and after its message.

The first theorems say only where those writes land.

The later ones say their values.

A halt before the first frame undoes the authorizations, as [EIP-8037][e8037] asks.

A frame that fails keeps each accepted authorization, as [EIP-7702][e7702] asks.

[e7702]: https://eips.ethereum.org/EIPS/eip-7702#behavior
[e8037]: https://github.com/ethereum/EIPs/blob/f47b12ce76f518c65223aa782e7defa3f8bf5e9e/EIPS/eip-8037.md#gas-accounting-for-halts-and-reverts
-/

@[expose] public section

namespace EthLib.Execution.Transactions

open EthLib.Base
open EthLib.Execution.Evm

variable {fork : Fork} {tx : Transaction}

open State.TransactionState (SameOutside)

/-! ## The authorizations -/

section Meter

variable {Meter : Type} [GasMeter Meter]

/-- Applying an authorization changes only the authority that its signature names, if any. -/
theorem sameOutside_applyAuthorization {chainId : Nat} {done done' : Delegations Meter}
    {auth : Authorization} (h : applyAuthorization fork chainId done auth = .ok done') :
    SameOutside (recoverAuthority auth).toList done.state done'.state := by
  rcases applyAuthorization_cases h with rfl | ⟨authority, -, hrecover, ⟨-, rfl⟩ |
    ⟨-, paid, state, refund, hpay, hdelegate, rfl⟩⟩
  · exact SameOutside.refl _ _
  · exact (State.TransactionState.sameOutside_recordAccountRead _ _).mono (by simp)
  · rw [hrecover]
    obtain ⟨hstate, -, -⟩ := state_payAuthorization hpay
    rw [hstate] at hdelegate
    exact (State.TransactionState.sameOutside_recordAccountRead _ _).trans
      (sameOutside_delegate hdelegate).1

/-- Authorizations that succeed change only the authorities that their signatures name. -/
theorem sameOutside_foldlM_applyAuthorization {chainId : Nat} :
    ∀ {auths : List Authorization} {start done : Delegations Meter},
      auths.foldlM (applyAuthorization fork chainId) start = .ok done →
      SameOutside (auths.filterMap recoverAuthority) start.state done.state
  | [], _, _, h => by
    cases h
    exact SameOutside.refl _ _
  | auth :: rest, _, _, h => by
    obtain ⟨next, hnext, h⟩ := bind_ok_iff.mp h
    refine ((sameOutside_applyAuthorization hnext).trans
      (sameOutside_foldlM_applyAuthorization h)).mono ?_
    cases hrecover : recoverAuthority auth <;> simp [hrecover]

/-- Applying an authorization lowers no nonce. -/
theorem nonceLe_applyAuthorization {chainId : Nat} {done done' : Delegations Meter}
    {auth : Authorization} (h : applyAuthorization fork chainId done auth = .ok done') :
    NonceLe done.state done'.state := by
  rcases applyAuthorization_cases h with rfl | ⟨authority, hscope, -, ⟨-, rfl⟩ |
    ⟨haccept, paid, state, refund, hpay, hdelegate, rfl⟩⟩
  · exact NonceLe.refl _
  · exact NonceLe.refl _
  · obtain ⟨hstate, -, -⟩ := state_payAuthorization hpay
    obtain ⟨-, hself, hother⟩ := delegate_eq_ok hdelegate
    -- The authority holds the nonce of the authorization, which is below the greatest nonce.
    have hnonce : (done.state.getAccount authority).nonce = auth.nonce :=
      nonce_of_authorityAccepts haccept
    have guard : auth.nonce ≠ State.MAX_NONCE :=
      UInt64.ne_of_lt (nonce_lt_of_authorizationInScope hscope)
    rw [hstate] at hself hother
    intro address
    by_cases hne : address = authority
    · subst hne
      rw [hself]
      simp only [State.TransactionState.getAccount_recordAccountRead, hnonce]
      rw [UInt64.le_iff_toNat_le, State.nonce_add_one_toNat guard]
      exact Nat.le_succ _
    · unfold State.TransactionState.getAccount
      rw [hother address hne]
      exact UInt64.le_refl _

/-- Applying an authorization keeps the created accounts. -/
theorem createdAccounts_applyAuthorization {chainId : Nat} {done done' : Delegations Meter}
    {auth : Authorization} (h : applyAuthorization fork chainId done auth = .ok done') :
    done'.state.createdAccounts = done.state.createdAccounts := by
  rcases applyAuthorization_cases h with rfl | ⟨authority, -, -, ⟨-, rfl⟩ |
    ⟨-, paid, state, refund, hpay, hdelegate, rfl⟩⟩
  · rfl
  · rfl
  · obtain ⟨hstate, -, -⟩ := state_payAuthorization hpay
    unfold delegate at hdelegate
    obtain ⟨coded, hcode, hdelegate⟩ := bind_ok_iff.mp hdelegate
    obtain ⟨bumped, hnonce, hdelegate⟩ := bind_ok_iff.mp hdelegate
    cases hdelegate
    rw [hstate] at hcode
    rw [State.TransactionState.createdAccounts_modifyState hnonce,
      State.TransactionState.createdAccounts_setCode hcode,
      State.TransactionState.createdAccounts_recordAccountRead]

/-- Authorizations that succeed lower no nonce. -/
theorem nonceLe_foldlM_applyAuthorization {chainId : Nat} :
    ∀ {auths : List Authorization} {start done : Delegations Meter},
      auths.foldlM (applyAuthorization fork chainId) start = .ok done →
      NonceLe start.state done.state :=
  fun {_ _ _} => foldlM_ok_rel (fun a b : Delegations Meter => NonceLe a.state b.state)
    (fun _ => NonceLe.refl _) NonceLe.trans (fun _ _ _ h => nonceLe_applyAuthorization h)

/-- Authorizations that succeed keep the created accounts. -/
theorem createdAccounts_foldlM_applyAuthorization {chainId : Nat} :
    ∀ {auths : List Authorization} {start done : Delegations Meter},
      auths.foldlM (applyAuthorization fork chainId) start = .ok done →
      done.state.createdAccounts = start.state.createdAccounts :=
  fun {_ _ _} => foldlM_ok_rel (fun a b : Delegations Meter =>
      b.state.createdAccounts = a.state.createdAccounts)
    (fun _ => rfl) (fun one two => two.trans one)
    (fun _ _ _ h => createdAccounts_applyAuthorization h)

/-! ## The exact authorization credit to the refund counter, before the cap -/

section Refund

open State.TransactionState (accountExists getAccount)

variable {chainId : Nat} {auths : List Authorization} {start finish : Delegations Meter}

/-- The gas credited for nonce increments after the authority has an account. -/
def refundFromNonces (before after : State.TransactionState) (address : Address) : Nat :=
  -- EIP-7702 step 7 credits `PER_EMPTY_ACCOUNT_COST - PER_AUTH_BASE_COST`, 25000 - 12500 gas.
  12500 * ((after.getAccount address).nonce.toNat - (before.getAccount address).nonce.toNat -
    if before.accountExists address then 0 else 1)

/-- The refund of the remaining list falls by the credit of the next accepted tuple. -/
private theorem refundFromNonces_accept {next : Delegations Meter} {auth : Authorization}
    -- The tuple is in scope on this chain.
    {address : Address} (scope : authorizationInScope chainId auth = true)
    -- The signature names this authority.
    (recovered : recoverAuthority auth = some address)
    -- The authority accepts the tuple.
    (accepts : authorityAccepts start.state address auth = .ok true)
    -- The step succeeds.
    (step : applyAuthorization fork chainId start auth = .ok next)
    -- The rest of the list lowers no nonce.
    (later : NonceLe next.state finish.state) :
    -- Only an authority that already has an account earns the credit.
    refundFromNonces start.state finish.state address =
      refundFromNonces next.state finish.state address +
        if start.state.accountExists address then 12500 else 0 := by
  have guard : (start.state.getAccount address).nonce ≠ State.MAX_NONCE := by
    rw [nonce_of_authorityAccepts accepts]
    exact UInt64.ne_of_lt (nonce_lt_of_authorizationInScope scope)
  have raised : (next.state.getAccount address).nonce.toNat =
      (start.state.getAccount address).nonce.toNat + 1 := by
    rw [authority_applyAuthorization step scope recovered accepts]
    exact State.nonce_add_one_toNat guard
  -- A positive nonce means the account exists even when the tuple cleared the code.
  have existsNow : next.state.accountExists address = true := by
    cases acc : next.state.getAccountOptional address with
    | none => simp [getAccount, acc, State.EMPTY_ACCOUNT] at raised
    | some account => simp [accountExists, acc]
  have le := UInt64.le_iff_toNat_le.mp (later address)
  unfold refundFromNonces
  rw [ite_eq_left existsNow]
  split <;> omega

/-- The refund sums the credits over a list of distinct addresses that holds each raised nonce. -/
theorem refund_foldlM_applyAuthorization
    -- The fork still credits authorizations.
    (pre : fork < .glamsterdam)
    -- Count each address at most once.
    {addresses : List Address} (unique : addresses.Nodup)
    -- Include every address whose nonce the list raises.
    (covers : ∀ address, (start.state.getAccount address).nonce <
      (finish.state.getAccount address).nonce → address ∈ addresses)
    -- The fold succeeds.
    (h : auths.foldlM (applyAuthorization fork chainId) start = .ok finish) :
    -- Add the credits to the initial refund.
    finish.refund = start.refund +
      (addresses.map (refundFromNonces start.state finish.state)).sum := by
  induction auths generalizing start with
  | nil =>
    cases h
    have zero : refundFromNonces finish.state finish.state = fun _ => 0 := by
      funext address
      simp [refundFromNonces]
    rw [zero, List.map_const', List.sum_replicate_nat, Nat.mul_zero, Nat.add_zero]
  | cons auth rest ih =>
    obtain ⟨next, step, tail⟩ := bind_ok_iff.mp h
    have restRefund := ih (fun a ha =>
      covers a (UInt64.lt_of_le_of_lt (nonceLe_applyAuthorization step a) ha)) tail
    rcases applyAuthorization_cases step with rfl | ⟨address, scope, recovered, ⟨-, rfl⟩ |
      ⟨accepts, -⟩⟩
    · exact restRefund
    · exact restRefund
    -- At every other address the term of the sum stays the same.
    have same := sameOutside_applyAuthorization step
    rw [recovered] at same
    have off : ∀ other, other ≠ address →
        refundFromNonces next.state finish.state other =
          refundFromNonces start.state finish.state other := by
      intro other ne
      unfold refundFromNonces getAccount accountExists
      rw [(same other (by simpa using ne)).1]
    -- The tuple raises the nonce of its authority, and the rest of the list lowers none.
    have guard : (start.state.getAccount address).nonce ≠ State.MAX_NONCE := by
      rw [nonce_of_authorityAccepts accepts]
      exact UInt64.ne_of_lt (nonce_lt_of_authorizationInScope scope)
    have raised : (start.state.getAccount address).nonce < (next.state.getAccount address).nonce
        := by
      rw [UInt64.lt_iff_toNat_lt, authority_applyAuthorization step scope recovered accepts,
        State.nonce_add_one_toNat guard]
      exact Nat.lt_succ_self _
    have sum := sum_map_add_eq_of_eq_off off unique (covers address
      (UInt64.lt_of_lt_of_le raised (nonceLe_foldlM_applyAuthorization tail address)))
    rw [refundFromNonces_accept scope recovered accepts step
      (nonceLe_foldlM_applyAuthorization tail)] at sum
    rw [refund_applyAuthorization_of_accepts pre scope recovered accepts step] at restRefund
    omega

/-- A list of authorizations raises a nonce only at an authority of one of its tuples in scope. -/
private theorem mem_recoveredAuthorities_of_nonce_lt :
    ∀ {auths : List Authorization} {start finish : Delegations Meter},
      auths.foldlM (applyAuthorization fork chainId) start = .ok finish →
      ∀ address, (start.state.getAccount address).nonce < (finish.state.getAccount address).nonce →
        address ∈ recoveredAuthorities chainId auths
  | [], _, _, h, _, lt => by
    cases h
    exact absurd lt (UInt64.lt_irrefl _)
  | auth :: rest, start, finish, h, address, lt => by
    obtain ⟨next, step, tail⟩ := bind_ok_iff.mp h
    have mem : ∀ {a : Authorization}, a ∈ auth :: rest → authorizationInScope chainId a = true →
        recoverAuthority a = some address → address ∈ recoveredAuthorities chainId (auth :: rest) :=
      fun ha scope recovered => List.mem_eraseDups.mpr
        (List.mem_filterMap.mpr ⟨_, List.mem_filter.mpr ⟨ha, scope⟩, recovered⟩)
    by_cases moved : (start.state.getAccount address).nonce = (next.state.getAccount address).nonce
    · -- The rest of the list raised the nonce.
      have later := mem_recoveredAuthorities_of_nonce_lt tail address (moved ▸ lt)
      obtain ⟨a, ha, recovered⟩ := List.mem_filterMap.mp (List.mem_eraseDups.mp later)
      obtain ⟨ha, scope⟩ := List.mem_filter.mp ha
      exact mem (List.mem_cons_of_mem _ ha) scope recovered
    · -- This tuple changed the account, so it names the address and is in scope.
      rcases applyAuthorization_cases step with rfl | ⟨authority, scope, recovered, -⟩
      · exact absurd rfl moved
      have same := sameOutside_applyAuthorization step
      rw [recovered] at same
      by_cases e : address = authority
      · subst e
        exact mem List.mem_cons_self scope recovered
      · exact absurd
          (congrArg State.Account.nonce (same.getAccount_eq (by simpa using e))).symm moved

/-- Up to BPO5, the list and the state after buying gas determine the authorization refund. -/
theorem refund_applyAuthorizations {state : State.TransactionState}
    -- The initial accesses, meter and paid writes.
    {accessed paid : Std.ExtTreeSet Address} {meter : Meter}
    -- The fork still credits authorizations.
    (pre : fork < .glamsterdam)
    -- The authorities have readable code and real code stays under its hash.
    (codes : AuthorizationCodes chainId state auths)
    -- The list succeeds.
    (h : applyAuthorizations fork chainId state accessed meter paid auths = .ok finish) :
    -- Each authority earns 12500 per acceptance after it has an account.
    finish.refund = authorizationRefund chainId state auths := by
  have total := refund_foldlM_applyAuthorization pre
    (addresses := recoveredAuthorities chainId auths) List.nodup_eraseDups
    (mem_recoveredAuthorities_of_nonce_lt h) h
  rw [total, Nat.zero_add]
  unfold authorizationRefund
  refine congrArg List.sum (List.map_congr_left fun address mem => ?_)
  unfold refundFromNonces
  rw [nonce_foldlM_applyAuthorization_eq_add_acceptedCount codes h mem, Nat.add_sub_cancel_left]

end Refund

/-! ## The frame -/

/-- A creation that ends with an error reads as the state it is sent from, at every fork.

That holds for each account and each word of storage and transient storage.

It has the code of that state at each code hash. -/
theorem processCreateMessage_reads_of_error [LawfulGasMeter Meter]
    {message : Message fork} {state : State.TransactionState} {substate : Substate}
    {meter : Meter} {held : GasMeter.gasHeld meter ≤ message.gas} {ended}
    (h : processCreateMessage fork message state substate meter held = .ok ended)
    (herr : ended.val.error.isSome = true) :
    State.TransactionState.ReadsAs ended.val.state state := by
  obtain ⟨prepared, ran, hp, hrun, hdeposit⟩ := processCreateMessage_eq_ok_iff.mp h
  have hblockState : ran.val.state.blockState = state.blockState :=
    (blockState_processMessage hrun).trans (blockState_prepareCreation hp)
  generalize ended.val = after at hdeposit herr ⊢
  unfold depositCode at hdeposit
  dsimp only at hdeposit
  -- Each way the deposit fails rolls back to the snapshot, code included.
  --
  -- The one way that writes the code ends with no error.
  have restored := State.TransactionState.readsAs_restoreTxState hblockState
  split at hdeposit
  · cases hdeposit
    exact restored
  rename_i hok
  split at hdeposit
  · cases hdeposit
    exact restored
  split at hdeposit
  · cases hdeposit
    exact restored
  split at hdeposit
  · cases hdeposit
    split
    · exact restored
    · rename_i hfork
      simp only [hfork, ↓reduceIte] at herr
      exact absurd herr hok
  split at hdeposit
  · cases hdeposit
    exact restored
  obtain ⟨_, -, hdeposit⟩ := bind_ok_iff.mp hdeposit
  cases hdeposit
  exact absurd herr hok

/-- A creation that ends with an error reads as the state it is sent from, at every address.

That holds for the account, every word of storage and every word of transient storage.

It holds at every fork, whatever the init code. -/
theorem processCreateMessage_sameOutside_of_error [LawfulGasMeter Meter]
    {message : Message fork} {state : State.TransactionState} {substate : Substate}
    {meter : Meter} {held : GasMeter.gasHeld meter ≤ message.gas} {ended}
    (h : processCreateMessage fork message state substate meter held = .ok ended)
    (herr : ended.val.error.isSome = true) :
    SameOutside [] state ended.val.state :=
  (processCreateMessage_reads_of_error h herr).1

/-- The first frame of a transaction reads as the state before it, but at the authorities.

The authorities are the addresses that the signatures of the authorizations name. -/
theorem prepareFirstFrame_sameOutside {chainId : Nat} {message : Message fork}
    {state : State.TransactionState} {substate : Substate} {auths : List Authorization}
    {paid : Std.ExtTreeSet Address} {first : FirstFrame fork Meter}
    (h : prepareFirstFrame (Meter := Meter) chainId message state substate auths paid =
      .ok first) :
    SameOutside (auths.filterMap recoverAuthority) state first.state :=
  prepareFirstFrame_state_of (P := SameOutside (auths.filterMap recoverAuthority) state)
    (SameOutside.refl _ _) (fun _ hdone => sameOutside_foldlM_applyAuthorization hdone)
    (fun _ address hs =>
      (hs.trans (State.TransactionState.sameOutside_recordAccountRead _ address)).mono (by simp)) h

/-- The state after a message that fails reads as the state before it, but at the authorities.

It also leaves no account to delete and no touched account. -/
theorem processMessageCall_of_error [LawfulGasMeter Meter] {chainId : Nat}
    {message : Message fork} {state : State.TransactionState} {substate : Substate}
    {auths : List Authorization} {paid : Std.ExtTreeSet Address} {output : CallOutput}
    (h : processMessageCall (Meter := Meter) chainId message state substate auths paid =
      .ok output) (failed : output.error.isSome) :
    output.accountsToDelete = ∅ ∧ output.touchedAccounts = ∅ ∧
      SameOutside (auths.filterMap recoverAuthority) state output.state := by
  rw [processMessageCall_unfold] at h
  split at h
  · split at h
    · cases h
    · cases h
      exact ⟨rfl, rfl, (State.TransactionState.sameOutside_withReadsOf _ _).mono (by simp)⟩
  rename_i first hfirst
  have hstart := prepareFirstFrame_sameOutside hfirst
  split at h
  · obtain ⟨⟨evm, used⟩, hrun, h⟩ := bind_ok_iff.mp h
    cases h
    rw [error_ofFrame] at failed
    rw [ofFrame_of_error failed]
    exact ⟨rfl, rfl,
      (hstart.trans (processCreateMessage_sameOutside_of_error hrun failed)).mono (by simp)⟩
  · obtain ⟨⟨evm, used⟩, hrun, h⟩ := bind_ok_iff.mp h
    cases h
    rw [error_ofFrame] at failed
    rw [ofFrame_of_error failed]
    exact ⟨rfl, rfl,
      (hstart.trans (processMessage_sameOutside_of_error hrun failed)).mono (by simp)⟩

end Meter

/-! ## The transaction -/

/-- The purchase of gas changes only the sender. -/
theorem sameOutside_buyGas {env : BlockEnvironment fork} {state state' : State.TransactionState}
    {sender : Address} (h : buyGas env state sender tx = .ok state') :
    SameOutside [sender] state state' := by
  obtain ⟨bumped, hnonce, h⟩ := bind_ok_iff.mp h
  exact ((State.TransactionState.sameOutside_incrementNonce hnonce).trans
    (State.TransactionState.sameOutside_modifyState h)).mono (by simp)

/-- The settlement of gas changes only the sender and the beneficiary. -/
theorem sameOutside_settleGas {env : BlockEnvironment fork}
    {state state' : State.TransactionState} {sender : Address} {gasLeft refund used : Nat}
    (h : settleGas env state sender tx gasLeft refund = .ok (state', used)) :
    SameOutside [sender, env.coinbase] state state' := by
  have credit : ∀ {state state' : State.TransactionState} {address : Address} {amount : Nat},
      creditEther fork state address amount = .ok state' → SameOutside [address] state state' := by
    intro state state' address amount h
    exact State.TransactionState.sameOutside_createEther (creditEther_eq_ok h).2
  obtain ⟨refunded, hrefund, hpay, rfl⟩ := settleGas_eq_ok_iff.mp h
  refine ((credit hrefund).trans (?_ : SameOutside [env.coinbase] refunded state')).mono
    (by simp)
  rcases payBeneficiary_eq_ok_iff.mp hpay with ⟨-, -, -, rfl⟩ | ⟨-, hpay⟩
  · split
    · exact State.TransactionState.sameOutside_destroyAccount _ _
    · exact SameOutside.refl _ _
  · exact credit hpay

/-- A run whose message fails changes only the sender, the beneficiary and the authorities. -/
theorem runTransaction_sameOutside_of_error {Meter : Type} [GasMeter Meter]
    [LawfulGasMeter Meter] {env : BlockEnvironment fork} {block : State.BlockState}
    {included : Included} {out : TransactionOutput}
    (h : runTransaction Meter env block included tx = .ok out) (failed : out.error.isSome) :
    SameOutside (included.sender :: env.coinbase :: tx.authorizations.filterMap recoverAuthority)
      (State.TransactionState.ofBlock block) out.state := by
  rw [runTransaction_unfold] at h
  obtain ⟨target, -, h⟩ := bind_ok_iff.mp h
  obtain ⟨bought, hbought, h⟩ := bind_ok_iff.mp h
  obtain ⟨message, -, h⟩ := bind_ok_iff.mp h
  obtain ⟨output, houtput, h⟩ := bind_ok_iff.mp h
  obtain ⟨⟨settled, used⟩, hsettle, h⟩ := bind_ok_iff.mp h
  obtain ⟨deleted, hdeleted, h⟩ := bind_ok_iff.mp h
  cases h
  obtain ⟨hdelete, htouched, hmessage⟩ := processMessageCall_of_error houtput failed
  have hdeleted : deleted = settled.destroyTouchedEmptyAccounts fork [] := by
    have hnil : (∅ : Std.ExtTreeSet Address).toList = [] :=
      Std.ExtTreeSet.toList_eq_nil_iff.mpr rfl
    rw [mapError_ok_iff] at hdeleted
    simpa [deleteAccounts, hdelete, htouched, Std.ExtTreeSet.foldlM_eq_foldlM_toList, hnil,
      eq_comm, pure, Except.pure, bind, Except.bind] using hdeleted
  subst hdeleted
  exact ((((sameOutside_buyGas (mapError_ok_iff.mp hbought)).trans hmessage).trans
    (sameOutside_settleGas (mapError_ok_iff.mp hsettle))).trans
    (State.TransactionState.sameOutside_destroyTouchedEmptyAccounts fork settled [])).mono
    (by simp)

/-- A transaction whose message fails changes only its sender, beneficiary and authorities. -/
theorem processTransaction_sameOutside_of_error {env : BlockEnvironment fork}
    -- The block state, the included transaction and its output.
    {block : State.BlockState} {included : Included} {out : TransactionOutput}
    -- The transaction is processed with output `out`, so the fork is Glamsterdam or earlier.
    (h : processTransaction env block included tx = .ok out)
    -- Its message fails, in its first frame or before that frame starts.
    (failed : out.error.isSome) :
    -- Each other address keeps its account and every word of its storage and transient storage.
    State.TransactionState.SameOutside
      -- The authorities are the addresses that the signatures of its authorizations name.
      (included.sender :: env.coinbase :: tx.authorizations.filterMap recoverAuthority)
      (State.TransactionState.ofBlock block) out.state := by
  rw [processTransaction_unfold] at h
  split at h
  · exact runTransaction_sameOutside_of_error h failed
  · exact runTransaction_sameOutside_of_error h failed

/-! ## The values -/

open State.TransactionState

/-- The purchase of gas keeps the code hash of the sender.

Every word of storage stays, because the higher nonce keeps the account.

No code changes. -/
theorem buyGas_keeps {env : BlockEnvironment fork} {state state' : State.TransactionState}
    {sender : Address}
    -- The nonce of the sender is not the greatest nonce of EIP-2681.
    (guard : (state.getAccount sender).nonce ≠ State.MAX_NONCE)
    -- The sender buys the gas, which gives the state `state'`.
    (h : buyGas env state sender tx = .ok state') :
    (state'.getAccount sender).codeHash = (state.getAccount sender).codeHash ∧
      (∀ address key, state'.getStorage address key = state.getStorage address key) ∧
      (∀ codeHash, state'.getCode codeHash = state.getCode codeHash) := by
  have hnonce' := (buyGas_sender rfl h).2.2
  obtain ⟨bumped, hnonce, hfee⟩ := bind_ok_iff.mp h
  obtain ⟨hself, -⟩ := getAccount_incrementNonce hnonce
  have hlive : state'.getAccountOptional sender ≠ none := by
    intro hnone
    have h0 : (state'.getAccount sender).nonce = 0 := by
      simp [getAccount, hnone, State.EMPTY_ACCOUNT]
    exact State.nonce_add_one_ne_zero guard (by rw [← hnonce']; exact h0)
  have hbumped : bumped.getAccountOptional sender ≠ none := by
    intro hnone
    have h0 : (bumped.getAccount sender).nonce = 0 := by
      simp [getAccount, hnone, State.EMPTY_ACCOUNT]
    have hn : (bumped.getAccount sender).nonce = (state.getAccount sender).nonce + 1 :=
      congrArg State.Account.nonce hself
    exact State.nonce_add_one_ne_zero guard (by rw [← hn]; exact h0)
  refine ⟨?_, fun address key => ?_, fun codeHash => ?_⟩
  · obtain ⟨account, hf, hread, -⟩ := modifyState_eq_ok hfee
    rw [hself] at hf
    dsimp only at hf
    split at hf
    · cases hf
      rw [hread]
    · cases hf
  · rw [getStorage_modifyState hfee, ite_eq_right_iff.mpr (fun h => absurd h.2 hlive),
      getStorage_modifyState hnonce, ite_eq_right_iff.mpr (fun h => absurd h.2 hbumped)]
  · rw [getCode_modifyState hfee, getCode_modifyState hnonce]

/-- A credit adds the amount to one balance. -/
private theorem creditEther_values {state state' : State.TransactionState} {target : Address}
    -- The amount credited.
    {amount : Nat}
    -- The credit of `amount` to `target` succeeds with `state'`.
    (h : creditEther fork state target amount = .ok state')
    -- The address read.
    (address : Address) :
    -- No nonce changes.
    (state'.getAccount address).nonce = (state.getAccount address).nonce ∧
      -- No code hash changes.
      (state'.getAccount address).codeHash = (state.getAccount address).codeHash ∧
      -- The balance of the target grows by the amount, and every other balance stays.
      (state'.getAccount address).balance.toNat =
        (state.getAccount address).balance.toNat + (if target = address then amount else 0) ∧
      -- From Paris, a credit of 0 deletes an empty target with its storage; other storage stays.
      (∀ key, address ≠ target ∨ state'.getAccountOptional target ≠ none →
        state'.getStorage address key = state.getStorage address key) ∧
      -- No code changes.
      (∀ codeHash, state'.getCode codeHash = state.getCode codeHash) := by
  obtain ⟨-, hbal⟩ := creditEther_balance h address
  replace h := (creditEther_eq_ok h).2
  obtain ⟨-, hnonce, hcode⟩ := getAccount_createEther h address
  refine ⟨hnonce, hcode, hbal, ?_, fun codeHash => by rw [getCode_modifyState h]⟩
  · intro key hkeep
    rw [getStorage_modifyState h]
    refine ite_eq_right_iff.mpr ?_
    rintro ⟨rfl, hnone⟩
    rcases hkeep with hne | hlive
    · exact absurd rfl hne
    · exact absurd hnone hlive

/-- Paying the beneficiary adds the priority fee to its balance. -/
private theorem payBeneficiary_values {state state' : State.TransactionState}
    -- The beneficiary and the fee.
    {coinbase : Address} {fee : Nat}
    -- Paying `fee` to the beneficiary `coinbase` succeeds with `state'`.
    (h : payBeneficiary fork state coinbase fee = .ok state')
    -- The address read.
    (address : Address) :
    -- No nonce or code hash changes.
    (state'.getAccount address).nonce = (state.getAccount address).nonce ∧
      (state'.getAccount address).codeHash = (state.getAccount address).codeHash ∧
      -- The fee adds to the beneficiary's balance, which stays 0 if deleted; no other one changes.
      (state'.getAccount address).balance.toNat =
        (state.getAccount address).balance.toNat + (if coinbase = address then fee else 0) ∧
      -- Storage stays except at a beneficiary that a fee of 0 deletes, from Spurious Dragon.
      (∀ key, address ≠ coinbase ∨ state'.getAccountOptional coinbase ≠ none →
        state'.getStorage address key = state.getStorage address key) ∧
      -- No code changes.
      (∀ codeHash, state'.getCode codeHash = state.getCode codeHash) := by
  rcases payBeneficiary_eq_ok_iff.mp h with ⟨-, -, hcond, rfl⟩ | ⟨-, h⟩
  · have hzero : (state.getAccount coinbase).balance.toNat = 0 ∧ fee = 0 := by omega
    split
    · rename_i hempty
      have hempty' := eq_empty_of_accountExistsAndIsEmpty hempty
      refine ⟨?_, ?_, ?_, ?_, fun _ => rfl⟩
      · by_cases hsame : address = coinbase
        · subst hsame
          rw [getAccount_destroyAccount, ite_eq_left_iff.mpr fun h => absurd rfl h, hempty']
        · rw [getAccount_destroyAccount, ite_eq_right_iff.mpr fun h => absurd h hsame]
      · by_cases hsame : address = coinbase
        · subst hsame
          rw [getAccount_destroyAccount, ite_eq_left_iff.mpr fun h => absurd rfl h, hempty']
        · rw [getAccount_destroyAccount, ite_eq_right_iff.mpr fun h => absurd h hsame]
      · by_cases hsame : address = coinbase
        · subst hsame
          rw [getAccount_destroyAccount, ite_eq_left_iff.mpr fun h => absurd rfl h, hzero.1,
            hzero.2]
          simp [State.EMPTY_ACCOUNT]
        · rw [getAccount_destroyAccount, ite_eq_right_iff.mpr fun h => absurd h hsame]
          simp [Ne.symm hsame]
      · intro key hkeep
        rcases hkeep with hne | hlive
        · rw [getStorage_destroyAccount, ite_eq_right_iff.mpr fun h => absurd h hne]
        · exact absurd (by simp [destroyAccount, getAccountOptional_setAccount_self]) hlive
    · exact ⟨rfl, rfl, by simp [hzero.2], fun _ _ => rfl, fun _ => rfl⟩
  · obtain ⟨hnonce, hcode, hbal, hstorage, hget⟩ := creditEther_values h address
    exact ⟨hnonce, hcode, hbal, hstorage, hget⟩

/-- The settlement reports the gas used, refunds the sender and pays the beneficiary. -/
theorem settleGas_accounts {env : BlockEnvironment fork} {state state' : State.TransactionState}
    -- The sender, the gas left, the refund counter and the gas used.
    {sender : Address} {gasLeft refund used : Nat}
    -- The settlement of gas succeeds with `state'` and the gas used `used`.
    (h : settleGas env state sender tx gasLeft refund = .ok (state', used))
    -- The address read.
    (address : Address) :
    -- The payments `s` of the settlement.
    let s := settlement fork (baseFeeOf env) sender tx gasLeft refund
    -- The settlement reports the gas used.
    used = s.gasUsed ∧
      -- No nonce changes.
      (state'.getAccount address).nonce = (state.getAccount address).nonce ∧
      -- No code hash changes.
      (state'.getAccount address).codeHash = (state.getAccount address).codeHash ∧
      -- The sender gets its refund and the beneficiary the priority fee; other balances stay.
      (state'.getAccount address).balance.toNat = (state.getAccount address).balance.toNat +
        (if sender = address then s.senderRefund else 0) +
        (if env.coinbase = address then s.priorityFee else 0) ∧
      -- Storage stays at the sender if its nonce is not 0, and at the beneficiary unless deleted.
      (∀ key, (address ≠ sender ∨ (state.getAccount sender).nonce ≠ 0) →
        (address ≠ env.coinbase ∨ state'.getAccountOptional env.coinbase ≠ none) →
        state'.getStorage address key = state.getStorage address key) ∧
      -- No code changes.
      (∀ codeHash, state'.getCode codeHash = state.getCode codeHash) := by
  obtain ⟨refunded, hrefund, hpay, rfl⟩ := settleGas_eq_ok_iff.mp h
  rw [paidBaseFee_empty] at hrefund hpay
  dsimp only
  obtain ⟨hnonce, hcode, hbal, hstore, hget⟩ := creditEther_values hrefund address
  obtain ⟨hnonce', hcode', hbal', hstore', hget'⟩ := payBeneficiary_values hpay address
  have hsum : (state'.getAccount address).balance.toNat = (state.getAccount address).balance.toNat +
      (if sender = address then
        (settlement fork (baseFeeOf env) sender tx gasLeft refund).senderRefund else 0) +
      (if env.coinbase = address then
        (settlement fork (baseFeeOf env) sender tx gasLeft refund).priorityFee else 0) := by
    rw [hbal', hbal]
  refine ⟨rfl, by rw [hnonce', hnonce], by rw [hcode', hcode], hsum, ?_,
    fun codeHash => by rw [hget', hget]⟩
  intro key hsender hcoinbase
  have href_keep : address ≠ sender ∨ refunded.getAccountOptional sender ≠ none := by
    rcases hsender with hne | hpos
    · exact .inl hne
    · refine .inr fun hnone => hpos ?_
      obtain ⟨hsn, -, -, -, -⟩ := creditEther_values hrefund sender
      rw [← hsn]
      simp [getAccount, hnone, State.EMPTY_ACCOUNT]
  rw [hstore' key hcoinbase, hstore key href_keep]

/-! ## The authorities -/

section Meter

variable {Meter : Type} [GasMeter Meter]

/-- A failed message halts before its first frame or rolls back to the state of that frame. -/
theorem processMessageCall_reads_of_error [LawfulGasMeter Meter] {chainId : Nat}
    -- The message, its state, its substate, the authorizations, the paid writes and the output.
    {message : Message fork} {state : State.TransactionState} {substate : Substate}
    {auths : List Authorization} {paid : Std.ExtTreeSet Address} {output : CallOutput}
    -- The message call succeeds with `output`.
    (hout : processMessageCall (Meter := Meter) chainId message state substate auths paid =
      .ok output)
    -- The output carries an error.
    (herr : output.error.isSome = true) :
    -- The output has no log.
    output.logs = #[] ∧
      -- It has no account to delete.
      output.accountsToDelete = ∅ ∧
      -- It has no touched account.
      output.touchedAccounts = ∅ ∧
      -- On a halt before the first frame, the state reads as before, with the reads it made.
      ((∃ e read, prepareFirstFrame (Meter := Meter) chainId message state substate auths paid =
          .error (e, read) ∧ output.state = state.withReadsOf read) ∨
        -- On a failed frame, the preparation of the first frame succeeds with `first`.
        ∃ first, prepareFirstFrame (Meter := Meter) chainId message state substate auths paid =
          .ok first ∧
          -- Every account, word and transient word reads as at the start of the first frame.
          SameOutside [] first.state output.state ∧
          -- Every code reads as at the start of the first frame.
          ∀ codeHash, output.state.getCode codeHash = first.state.getCode codeHash) := by
  rw [processMessageCall_unfold] at hout
  split at hout
  · rename_i e read hprep
    split at hout
    · cases hout
    · cases hout
      exact ⟨rfl, rfl, rfl, .inl ⟨e, read, hprep, rfl⟩⟩
  · rename_i first hfirst
    split at hout
    · obtain ⟨⟨evm, used⟩, hrun, h⟩ := bind_ok_iff.mp hout
      cases h
      rw [error_ofFrame] at herr
      rw [ofFrame_of_error herr]
      exact ⟨rfl, rfl, rfl, .inr ⟨first, hfirst, processCreateMessage_reads_of_error hrun herr⟩⟩
    · obtain ⟨⟨evm, used⟩, hrun, h⟩ := bind_ok_iff.mp hout
      cases h
      rw [error_ofFrame] at herr
      rw [ofFrame_of_error herr]
      exact ⟨rfl, rfl, rfl, .inr ⟨first, hfirst, processMessage_reads_of_error hrun herr⟩⟩

/-- The first frame of a message reads as the state before it, or as its authorizations leave it. -/
theorem prepareFirstFrame_reads {chainId : Nat} {message : Message fork}
    -- The state, the substate, the authorizations, the paid writes and the first frame.
    {state : State.TransactionState} {substate : Substate} {auths : List Authorization}
    {paid : Std.ExtTreeSet Address} {first : FirstFrame fork Meter}
    -- The preparation of the first frame succeeds with `first`.
    (h : prepareFirstFrame (Meter := Meter) chainId message state substate auths paid =
      .ok first) :
    -- The result depends on whether the message creates a contract or calls an address.
    match message.target with
    -- For a creation, every address reads as in the state before the frame.
    | none => SameOutside [] state first.state ∧
        -- Every code reads as before too.
        ∀ codeHash, first.state.getCode codeHash = state.getCode codeHash
    -- For a call, the authorizations succeed with a result `done`.
    | some _ => ∃ done : Delegations Meter,
        applyAuthorizations fork chainId state substate.accessedAddresses
        (GasMeter.start message.gas message.reservoir) paid auths = .ok done ∧
        -- The frame takes the refund of the authorizations.
        first.refund = done.refund ∧
        -- Every address reads as the authorizations leave it.
        SameOutside [] done.state first.state ∧
        -- Every code reads as the authorizations leave it.
        ∀ codeHash, first.state.getCode codeHash = done.state.getCode codeHash := by
  cases htarget : message.target with
  | none =>
    obtain ⟨run, rfl⟩ := prepareFirstFrame_create_steps htarget h
    exact ⟨sameOutside_recordAccountRead _ _, fun _ => rfl⟩
  | some target =>
    obtain ⟨run, rfl⟩ := prepareFirstFrame_call_steps htarget h
    have read : ∀ {s : State.TransactionState} (address : Address),
        SameOutside [] run.done.state s →
          SameOutside [] run.done.state (s.recordAccountRead address) :=
      fun address hs => (hs.trans (sameOutside_recordAccountRead _ address)).mono (by simp)
    -- The read of the recipient, if the call makes one, only records a read and keeps every code.
    have base : SameOutside [] run.done.state run.read ∧
        ∀ codeHash, run.read.getCode codeHash = run.done.state.getCode codeHash :=
      run.read_of ⟨sameOutside_recordAccountRead _ _, fun _ => rfl⟩
        ⟨SameOutside.refl _ _, fun _ => rfl⟩
    -- The frame starts from the read of its code: of the recipient, or also of the delegate.
    exact run.result_of (fun _ => ⟨run.done, run.doneOk, rfl, read _ base.1, base.2⟩)
      fun _ _ _ => ⟨run.done, run.doneOk, rfl, read _ (read _ base.1), base.2⟩

/-- Up to BPO5, the first frame of a call carries the credit of its authorization list. -/
theorem refund_prepareFirstFrame {chainId : Nat} {message : Message fork}
    -- The state after buying gas, the substate, the original list and the paid writes.
    {state : State.TransactionState} {substate : Substate} {auths : List Authorization}
    {paid : Std.ExtTreeSet Address} {first : FirstFrame fork Meter} {target : Address}
    -- The fork still credits authorizations.
    (pre : fork < .glamsterdam)
    -- The message calls an address.
    (call : message.target = some target)
    -- The authorities have readable code and real code stays under its hash.
    (codes : AuthorizationCodes chainId state auths)
    -- Preparation gives the first frame.
    (h : prepareFirstFrame (Meter := Meter) chainId message state substate auths paid =
      .ok first) :
    -- The frame takes the sum of the authorities' credits.
    first.refund = authorizationRefund chainId state auths := by
  have reads := prepareFirstFrame_reads h
  rw [call] at reads
  obtain ⟨done, applied, refund, -⟩ := reads
  exact refund.trans (refund_applyAuthorizations pre codes applied)

/-- Up to BPO5, a failed call returns the credit of its authorizations, before the refund cap. -/
theorem refund_processMessageCall_of_error [LawfulGasMeter Meter] {chainId : Nat}
    -- The message, the state after buying gas, the substate, the original list and the output.
    {message : Message fork} {state : State.TransactionState} {substate : Substate}
    {auths : List Authorization} {paid : Std.ExtTreeSet Address} {output : CallOutput}
    {target : Address}
    -- The fork still credits authorizations.
    (pre : fork < .glamsterdam)
    -- The message calls an address.
    (call : message.target = some target)
    -- The authorities have readable code and real code stays under its hash.
    (codes : AuthorizationCodes chainId state auths)
    -- The run returns an output.
    (h : processMessageCall (Meter := Meter) chainId message state substate auths paid =
      .ok output)
    -- Execution failed, for example with REVERT.
    (failed : output.error.isSome = true) :
    -- The failed frame contributes none of its own counter.
    output.refund = authorizationRefund chainId state auths := by
  rcases processMessageCall_ok_cases h with ⟨e, read, halt, returns, -⟩ |
    ⟨first, prepared, ⟨create, -⟩ | ⟨_, _, evm, _, _, rfl⟩⟩
  · -- Before Glamsterdam, failure to prepare a call aborts the run and gives no output.
    rw [aborts_of_prepareFirstFrame_of_lt_glamsterdam pre call halt] at returns
    contradiction
  · rw [call] at create
    contradiction
  · rw [error_ofFrame] at failed
    rw [ofFrame_of_error failed]
    exact refund_prepareFirstFrame pre call codes prepared

/-- The first frame of a transaction lowers no nonce. -/
theorem nonceLe_prepareFirstFrame {chainId : Nat} {message : Message fork}
    {state : State.TransactionState} {substate : Substate} {auths : List Authorization}
    {paid : Std.ExtTreeSet Address} {first : FirstFrame fork Meter}
    (h : prepareFirstFrame (Meter := Meter) chainId message state substate auths paid =
      .ok first) :
    NonceLe state first.state := by
  have reads := prepareFirstFrame_reads h
  intro address
  unfold State.TransactionState.getAccount
  split at reads
  · rw [(reads.1 address List.not_mem_nil).1]
    exact Nat.le_refl _
  · obtain ⟨done, hdone, -, same, -⟩ := reads
    rw [(same address List.not_mem_nil).1]
    exact nonceLe_foldlM_applyAuthorization hdone address

/-- The first frame of a transaction keeps the created accounts. -/
theorem createdAccounts_prepareFirstFrame {chainId : Nat} {message : Message fork}
    {state : State.TransactionState} {substate : Substate} {auths : List Authorization}
    {paid : Std.ExtTreeSet Address} {first : FirstFrame fork Meter}
    (h : prepareFirstFrame (Meter := Meter) chainId message state substate auths paid =
      .ok first) :
    first.state.createdAccounts = state.createdAccounts :=
  prepareFirstFrame_state_of (P := fun s => s.createdAccounts = state.createdAccounts) rfl
    (fun _ hdone => createdAccounts_foldlM_applyAuthorization hdone) (fun _ _ v => v) h

end Meter

/-! ## A failed message call from Glamsterdam -/

section StateGasMeter

variable {chainId : Nat} {message : Message fork} {state : State.TransactionState}
  {substate : Substate} {auths : List Authorization} {paid : Std.ExtTreeSet Address}

/-- The meter rolls back to its grant and has committed nothing, so a rollback uses no state gas. -/
private abbrev RollsBackToGrant (meter : StateGasMeter) : Prop :=
  meter.baseline = meter.grant ∧ meter.committed = 0

/-- A charge for a new account keeps the rollback point and commits nothing. -/
private theorem RollsBackToGrant.chargeNewAccount {charged : Prop} [Decidable charged]
    {meter after : StateGasMeter} {cost : Nat} (start : RollsBackToGrant meter)
    (h : if charged then GasMeter.chargeState meter cost = .ok after else after = meter) :
    RollsBackToGrant after := by
  split at h
  · simp only [GasMeter.chargeState, StateGasMeter.chargeState] at h
    split at h
    · cases h
      exact start
    · split at h
      · cases h
        exact start
      · cases h
  · exact h.symm ▸ start

/-- From Glamsterdam, the first frame has no refund.

Without authorizations, it also rolls back to its grant. -/
private theorem prepareFirstFrame_refund_rollsBack_of_glamsterdam (hGlam : .glamsterdam ≤ fork)
    {first : FirstFrame fork StateGasMeter}
    (h : prepareFirstFrame chainId message state substate auths paid = .ok first) :
    first.refund = 0 ∧ (auths = [] → RollsBackToGrant first.meter) := by
  cases hTarget : message.target with
  | none =>
    obtain ⟨run, rfl⟩ := prepareFirstFrame_create_steps hTarget h
    exact ⟨rfl, fun _ => RollsBackToGrant.chargeNewAccount ⟨rfl, rfl⟩ run.meterOk⟩
  | some target =>
    obtain ⟨done, applied, _, meter, _, -, charged, -, paths⟩ :=
      prepareFirstFrame_call_eq_ok hTarget h
    have hRefund := refund_applyAuthorizations_le applied
    have later : ¬ fork < .glamsterdam := Nat.not_lt.mpr hGlam
    simp only [later, ↓reduceIte, Nat.zero_mul, Nat.le_zero] at hRefund
    -- Without authorizations the charge for the recipient acts on a fresh meter.
    have fresh : auths = [] → RollsBackToGrant meter := by
      intro empty
      subst auths
      cases applied
      exact RollsBackToGrant.chargeNewAccount ⟨rfl, rfl⟩ charged
    rcases paths with ⟨-, rfl⟩ | ⟨_, delegated, _, -, hDelegated, -, rfl⟩
    · exact ⟨hRefund, fresh⟩
    · refine ⟨hRefund, fun empty => ?_⟩
      rw [ite_eq_left hGlam] at hDelegated
      simp only [GasMeter.charge, StateGasMeter.charge] at hDelegated
      split at hDelegated
      · cases hDelegated
      · cases hDelegated
        exact fresh empty

/-- From Glamsterdam, a failed call keeps no refund, and without authorizations no state gas. -/
private theorem processMessageCall_of_error_of_glamsterdam (hGlam : .glamsterdam ≤ fork)
    {output : CallOutput}
    (h : processMessageCall (Meter := StateGasMeter) chainId message state substate auths paid =
      .ok output)
    (failed : output.error.isSome = true) :
    output.refund = 0 ∧ (auths = [] → output.stateGasUsed = 0) := by
  rcases processMessageCall_ok_cases h with ⟨_, _, -, -, rfl⟩ | ⟨first, prepared, paths⟩
  · exact ⟨rfl, fun _ => rfl⟩
  obtain ⟨hRefund, fresh⟩ := prepareFirstFrame_refund_rollsBack_of_glamsterdam hGlam prepared
  -- A frame that fails rolls its meter back to the baseline of the first frame.
  have rollback {meter : StateGasMeter} (grant : meter.grant = first.meter.grant)
      (kept : meter.committed = first.meter.committed)
      (reset : meter.spill = 0 ∧ meter.reservoir = first.meter.baseline) (empty : auths = []) :
      meter.stateGasUsed = 0 := by
    simp [StateGasMeter.stateGasUsed, grant, kept, reset.1, reset.2, (fresh empty).1,
      (fresh empty).2]
  rcases paths with ⟨-, evm, _, run, rfl⟩ | ⟨_, -, evm, _, run, rfl⟩
  · rw [error_ofFrame] at failed
    rw [ofFrame_of_error failed]
    exact ⟨rfl, rollback (StateGasMeter.processCreateMessage_grant run)
      (StateGasMeter.processCreateMessage_committed run)
      (StateGasMeter.processCreateMessage_of_error run (Option.isSome_iff_ne_none.mp failed))⟩
  · rw [error_ofFrame] at failed
    rw [ofFrame_of_error failed]
    exact ⟨hRefund, rollback (StateGasMeter.processMessage_grant run)
      (StateGasMeter.processMessage_committed run)
      (StateGasMeter.processMessage_of_error run (Option.isSome_iff_ne_none.mp failed))⟩

/-- From Glamsterdam, a failed message call returns no refund, as no authorization credits one. -/
theorem refund_processMessageCall_of_error_of_glamsterdam {output : CallOutput}
    -- The fork credits no authorization.
    (hGlam : .glamsterdam ≤ fork)
    -- The run returns an output.
    (h : processMessageCall (Meter := StateGasMeter) chainId message state substate auths paid =
      .ok output)
    -- Execution failed, for example with REVERT.
    (failed : output.error.isSome = true) :
    -- The output carries no refund.
    output.refund = 0 :=
  (processMessageCall_of_error_of_glamsterdam hGlam h failed).1

/-- From Glamsterdam, a failed message call without authorizations uses no state gas.

The rollback undoes every state charge, the one for a new account included. -/
theorem stateGasUsed_processMessageCall_of_error_of_glamsterdam {output : CallOutput}
    -- The fork meters state gas.
    (hGlam : .glamsterdam ≤ fork)
    -- The transaction carries no authorizations.
    (empty : auths = [])
    -- The run returns an output.
    (h : processMessageCall (Meter := StateGasMeter) chainId message state substate auths paid =
      .ok output)
    -- Execution failed, for example with REVERT.
    (failed : output.error.isSome = true) :
    -- The output uses no state gas.
    output.stateGasUsed = 0 :=
  (processMessageCall_of_error_of_glamsterdam hGlam h failed).2 empty

end StateGasMeter

section Values

variable {env : BlockEnvironment fork} {included : Included} {out : TransactionOutput}

/-- The nonce, code hash, balance and storage that settlement leaves, against the message state.

They read a missing account as empty, so they do not say which accounts exist. -/
abbrev SettledAccounts (tx : Transaction) (env : BlockEnvironment fork)
    (included : Included) (out : TransactionOutput) (base : State.TransactionState)
    (gasLeft refund : Nat) : Prop :=
  ∀ address,
    (out.state.getAccount address).nonce = (base.getAccount address).nonce ∧
    (out.state.getAccount address).codeHash = (base.getAccount address).codeHash ∧
    (out.state.getAccount address).balance.toNat = (base.getAccount address).balance.toNat +
      -- The sender gets back the price of the gas it did not use.
      (if included.sender = address then
        (settlement fork (baseFeeOf env) included.sender tx gasLeft refund).senderRefund
      else 0) +
      -- The beneficiary gets the priority fee of the gas that the transaction used.
      (if env.coinbase = address then
        (settlement fork (baseFeeOf env) included.sender tx gasLeft refund).priorityFee
      else 0) ∧
    -- Storage stays at the beneficiary unless the payment deletes it.
    (∀ key, (address ≠ env.coinbase ∨ out.state.getAccountOptional env.coinbase ≠ none) →
      out.state.getStorage address key = base.getStorage address key)

/-- The authorizations of a call that fails, read as the state before settlement. -/
abbrev KeptAuthorizations {Meter : Type} [GasMeter Meter] (tx : Transaction)
    (env : BlockEnvironment fork) (included : Included) (bought base : State.TransactionState)
    (target : Address) (done : Delegations Meter) (refund : Nat) : Prop :=
  applyAuthorizations fork env.chainId.toNat bought
      (startAccessedAddresses fork env.coinbase included.sender target tx)
      (GasMeter.start (allocateGas fork tx included.intrinsicGas).execution
        (allocateGas fork tx included.intrinsicGas).reservoir)
      (paidWrites included.sender target tx) tx.authorizations = .ok done ∧
    SameOutside [] done.state base ∧
    (∀ codeHash, base.getCode codeHash = done.state.getCode codeHash) ∧
    refund = done.refund

/-- The preparation of the first frame of the message of a transaction, after the gas purchase. -/
abbrev transactionFirstFrame (Meter : Type) [GasMeter Meter] (tx : Transaction)
    (env : BlockEnvironment fork) (included : Included) (bought : State.TransactionState)
    (target : Address) (message : Message fork) :
    Except (EvmError × State.TransactionState) (FirstFrame fork Meter) :=
  prepareFirstFrame (Meter := Meter) env.chainId.toNat
    { message with reservoir := (allocateGas fork tx included.intrinsicGas).reservoir } bought
    (startSubstate fork env.coinbase included.sender target tx) tx.authorizations
    (paidWrites included.sender target tx)

/-- The first frame of the message of a transaction never starts: its preparation halts.

The preparation runs after the gas purchase, on the message that the transaction sends. -/
abbrev FirstFrameHalts (Meter : Type) [GasMeter Meter] (tx : Transaction)
    (env : BlockEnvironment fork) (block : State.BlockState) (included : Included) : Prop :=
  let pre := State.TransactionState.ofBlock block
  ∃ target bought message e read,
    messageTarget included.sender (pre.getAccount included.sender).nonce.toNat tx =
      .ok target ∧
    buyGas env pre included.sender tx = .ok bought ∧
    transactionMessage env
      { origin := included.sender, gasPrice := included.gasPrice,
        blobVersionedHashes := fun _ => tx.blobHashes } included.sender target
      (allocateGas fork tx included.intrinsicGas).execution tx = .ok message ∧
    transactionFirstFrame Meter tx env included bought target message = .error (e, read)

/-- What a failed run leaves: it buys the gas, then settles it against the state of the message. -/
abbrev FailedRun (Meter : Type) [GasMeter Meter] [LawfulGasMeter Meter] (tx : Transaction)
    (env : BlockEnvironment fork) (block : State.BlockState) (included : Included)
    (out : TransactionOutput) : Prop :=
  let pre := State.TransactionState.ofBlock block
  ∃ target bought message output base gasLeft refund,
    messageTarget included.sender (pre.getAccount included.sender).nonce.toNat tx =
      .ok target ∧
    -- The sender buys the gas: its nonce grows by one and it pays the fee.
    --
    -- The fee is the gas limit times the price, plus the blob fee.
    buyGas env pre included.sender tx = .ok bought ∧
    transactionMessage env
      { origin := included.sender, gasPrice := included.gasPrice,
        blobVersionedHashes := fun _ => tx.blobHashes } included.sender target
      (allocateGas fork tx included.intrinsicGas).execution tx = .ok message ∧
    processMessageCall (Meter := Meter) env.chainId.toNat
      { message with reservoir := (allocateGas fork tx included.intrinsicGas).reservoir } bought
      (startSubstate fork env.coinbase included.sender target tx) tx.authorizations
      (paidWrites included.sender target tx) = .ok output ∧
    base = output.state ∧ gasLeft = output.gasLeft + output.reservoir ∧ refund = output.refund ∧
    -- No log is kept.
    out.logs = #[] ∧
    out.gasUsed = (settlement fork (baseFeeOf env) included.sender tx gasLeft refund).gasUsed ∧
    SettledAccounts tx env included out base gasLeft refund ∧
    (∀ codeHash, out.state.getCode codeHash = base.getCode codeHash) ∧
    -- For a creation, or a first frame that never starts, no authorization stays.
    (((tx.to = none ∨ ∃ e read,
          transactionFirstFrame Meter tx env included bought target message = .error (e, read)) ∧
        -- The state before settlement then reads as the state after the gas purchase.
        SameOutside [] bought base ∧
        -- Its codes read as after the purchase.
        --
        -- The refund is 0.
        (∀ codeHash, base.getCode codeHash = bought.getCode codeHash) ∧ refund = 0) ∨
      -- When the first frame of a call starts and fails, no authorization is undone.
      --
      -- The state before settlement then reads as the authorizations left it.
      ∃ first, ∃ done : Delegations Meter, tx.to = some target ∧
        transactionFirstFrame Meter tx env included bought target message = .ok first ∧
        KeptAuthorizations tx env included bought base target done refund)

/-- A failed run at one gas meter leaves the fees, the nonce and any committed authorizations. -/
theorem runTransaction_values_of_error {Meter : Type} [GasMeter Meter] [LawfulGasMeter Meter]
    {block : State.BlockState} (h : runTransaction Meter env block included tx = .ok out)
    -- The nonce of the sender is not the greatest nonce of EIP-2681.
    (guard : ((State.TransactionState.ofBlock block).getAccount included.sender).nonce ≠
      State.MAX_NONCE)
    (failed : out.error.isSome = true) : FailedRun Meter tx env block included out := by
  dsimp only [FailedRun]
  rw [runTransaction_unfold] at h
  obtain ⟨target, htarget, h⟩ := bind_ok_iff.mp h
  obtain ⟨bought, hbought, h⟩ := bind_ok_iff.mp h
  obtain ⟨message, hmessage, h⟩ := bind_ok_iff.mp h
  obtain ⟨output, houtput, h⟩ := bind_ok_iff.mp h
  obtain ⟨⟨settled, used⟩, hsettle, h⟩ := bind_ok_iff.mp h
  obtain ⟨deleted, hdeleted, h⟩ := bind_ok_iff.mp h
  cases h
  have hbought' := mapError_ok_iff.mp hbought
  have hsettle' := mapError_ok_iff.mp hsettle
  obtain ⟨hlogs, hdelete, htouched, hcases⟩ := processMessageCall_reads_of_error houtput failed
  have hdeleted_eq : deleted = settled := by
    have hnil : (∅ : Std.ExtTreeSet Address).toList = [] :=
      Std.ExtTreeSet.toList_eq_nil_iff.mpr rfl
    rw [mapError_ok_iff] at hdeleted
    have hd : settled.destroyTouchedEmptyAccounts fork [] = settled := by
      unfold destroyTouchedEmptyAccounts
      split <;> rfl
    simpa [deleteAccounts, hdelete, htouched, Std.ExtTreeSet.foldlM_eq_foldlM_toList, hnil, hd,
      eq_comm, pure, Except.pure, bind, Except.bind] using hdeleted
  subst hdeleted_eq
  have hmsg_target : ({ message with reservoir :=
      (allocateGas fork tx included.intrinsicGas).reservoir }).target = tx.to ∧
      ({ message with reservoir :=
        (allocateGas fork tx included.intrinsicGas).reservoir }).gas =
        (allocateGas fork tx included.intrinsicGas).execution := by
    cases transactionMessage_eq.symm.trans hmessage
    exact ⟨rfl, rfl⟩
  refine ⟨target, bought, message, output, output.state, output.gasLeft + output.reservoir,
    output.refund, htarget, hbought', hmessage, houtput, rfl, rfl, rfl, hlogs,
    (settleGas_accounts hsettle' included.sender).1, fun address => ?_,
    (settleGas_accounts hsettle' included.sender).2.2.2.2.2, ?_⟩
  · -- The gas purchase raised the nonce of the sender, and nothing since lowered it.
    have hsender : (output.state.getAccount included.sender).nonce ≠ 0 := by
      have hbump := (buyGas_sender rfl hbought').2.2
      have hle : (bought.getAccount included.sender).nonce ≤
          (output.state.getAccount included.sender).nonce := by
        rcases hcases with ⟨e, read, -, hstate⟩ | ⟨first, hfirst, hsame, -⟩
        · rw [hstate, (sameOutside_withReadsOf bought read).getAccount_eq
            List.not_mem_nil]
          exact Nat.le_refl _
        · rw [hsame.getAccount_eq List.not_mem_nil]
          exact nonceLe_prepareFirstFrame hfirst _
      exact UInt64.pos_iff_ne_zero.mp (UInt64.lt_of_lt_of_le (UInt64.pos_iff_ne_zero.mpr (by
        rw [hbump]
        exact State.nonce_add_one_ne_zero guard)) hle)
    obtain ⟨-, hnonce, hcode, hbal, hstore, -⟩ := settleGas_accounts hsettle' address
    exact ⟨hnonce, hcode, hbal, fun key hcoinbase => hstore key (.inr hsender) hcoinbase⟩
  · rcases hcases with ⟨e, read, hprep, hstate⟩ | ⟨first, hfirst, hsame, hcode⟩
    · refine .inl ⟨.inr ⟨e, read, hprep⟩, ?_, fun codeHash => by rw [hstate]; rfl, ?_⟩
      · rw [hstate]
        exact sameOutside_withReadsOf _ _
      · have hzero : output.refund = 0 := by
          rw [processMessageCall_unfold] at houtput
          rw [hprep] at houtput
          cases he : e.aborts <;> simp [he] at houtput
          cases houtput
          rfl
        exact hzero
    · have hprep := prepareFirstFrame_reads hfirst
      cases hto : tx.to with
      | none =>
        rw [hmsg_target.1, hto] at hprep
        refine .inl ⟨.inl rfl, (hprep.1.trans hsame).mono (by simp),
          fun codeHash => (hcode codeHash).trans (hprep.2 codeHash), ?_⟩
        rw [processMessageCall_unfold] at houtput
        rw [hfirst, hmsg_target.1, hto] at houtput
        obtain ⟨⟨evm, _⟩, -, houtput⟩ := bind_ok_iff.mp houtput
        cases houtput
        rw [error_ofFrame] at failed
        rw [ofFrame_of_error failed]
      | some to =>
        have htarget_eq : to = target := by
          simpa [messageTarget, hto] using htarget
        subst htarget_eq
        rw [hmsg_target.1, hto] at hprep
        obtain ⟨done, hdone, hrefund, hfirst_same, hfirst_code⟩ := hprep
        rw [hmsg_target.2] at hdone
        refine .inr ⟨first, done, rfl, hfirst, hdone, (hfirst_same.trans hsame).mono (by simp),
          fun codeHash => (hcode codeHash).trans (hfirst_code codeHash), ?_⟩
        rw [processMessageCall_unfold] at houtput
        rw [hfirst, hmsg_target.1, hto] at houtput
        obtain ⟨⟨evm, _⟩, -, houtput⟩ := bind_ok_iff.mp houtput
        cases houtput
        rw [error_ofFrame] at failed
        rw [ofFrame_of_error failed]
        exact hrefund

/-- A transaction whose message fails leaves the fees and the nonce of the sender.

It also leaves the authorizations that its first frame commits.

Up to BPO5 it runs with one counter of gas, and from Glamsterdam with the meter of state gas. -/
theorem processTransaction_values_of_error {block : State.BlockState}
    -- The transaction runs to `out`.
    (h : processTransaction env block included tx = .ok out)
    -- The nonce of the sender is not the greatest nonce of EIP-2681.
    (guard : ((State.TransactionState.ofBlock block).getAccount included.sender).nonce ≠
      State.MAX_NONCE)
    -- The run ends with an error.
    (failed : out.error.isSome = true) :
    (fork < .glamsterdam ∧ FailedRun Nat tx env block included out) ∨
      (.glamsterdam ≤ fork ∧
        FailedRun StateGasMeter tx env block included out) := by
  by_cases hglam : .glamsterdam ≤ fork
  · rw [processTransaction_of_glamsterdam hglam] at h
    exact .inr ⟨hglam, runTransaction_values_of_error h guard failed⟩
  · have hlt_glam : fork < .glamsterdam := Nat.lt_of_not_le hglam
    rw [processTransaction_of_lt_glamsterdam hlt_glam] at h
    exact .inl ⟨hlt_glam, runTransaction_values_of_error h guard failed⟩

/-- A creation holds no authorization. -/
theorem authorizations_eq_nil_of_to_eq_none (h : tx.to = none) : tx.authorizations = [] := by
  cases tx <;> simp_all [Transaction.to, Transaction.authorizations]

/-- The purchase of gas keeps the code hash of every account, and the balance of all but the sender.

It adds one to the nonce of the sender. -/
private theorem buyGas_authority {state bought : State.TransactionState} {sender : Address}
    -- The nonce of the sender is not the greatest nonce of EIP-2681.
    (guard : (state.getAccount sender).nonce ≠ State.MAX_NONCE)
    (hbought : buyGas env state sender tx = .ok bought) (authority : Address) :
    (bought.getAccount authority).codeHash = (state.getAccount authority).codeHash ∧
      (bought.getAccount authority).nonce =
        (state.getAccount authority).nonce + (if authority = sender then (1 : UInt64) else 0) ∧
      (authority ≠ sender →
        (bought.getAccount authority).balance = (state.getAccount authority).balance) := by
  by_cases hs : authority = sender
  · subst hs
    refine ⟨(buyGas_keeps guard hbought).1, ?_, fun hne => absurd rfl hne⟩
    rw [(buyGas_sender rfl hbought).2.2]
    simp
  · rw [(sameOutside_buyGas hbought).getAccount_eq (by simpa using hs)]
    simp [hs]

/-- In a failed run, the settlement changes no nonce or code hash of an authority. -/
private theorem failedRun_settled {authority : Address} {gasLeft refund : Nat}
    -- The state before the settlement.
    {base : State.TransactionState}
    -- The settlement leaves the accounts of `out` from `base`.
    (hsettled : SettledAccounts tx env included out base gasLeft refund) :
    -- The nonce of the authority stays.
    (out.state.getAccount authority).nonce = (base.getAccount authority).nonce ∧
      -- Its code hash stays.
      (out.state.getAccount authority).codeHash = (base.getAccount authority).codeHash ∧
      -- Unless the authority is the sender or the beneficiary, its balance stays.
      (authority ≠ included.sender → authority ≠ env.coinbase →
        (out.state.getAccount authority).balance.toNat =
          (base.getAccount authority).balance.toNat) := by
  obtain ⟨hnonce, hhash, hbal, -⟩ := hsettled authority
  exact ⟨hnonce, hhash, fun hs hc => by simp [hbal, Ne.symm hs, Ne.symm hc]⟩

/-- A failed run whose first frame halts leaves every authority as the gas purchase left it. -/
private theorem failedRun_authority_of_halts {Meter : Type} [GasMeter Meter]
    -- The block state before the transaction.
    [LawfulGasMeter Meter] {block : State.BlockState}
    -- The run of the transaction fails and leaves `out`.
    (hrun : FailedRun Meter tx env block included out)
    -- The nonce of the sender is not the greatest nonce of EIP-2681.
    (guard : ((State.TransactionState.ofBlock block).getAccount included.sender).nonce ≠
      State.MAX_NONCE)
    -- The preparation of its first frame halts.
    (hhalt : FirstFrameHalts Meter tx env block included)
    -- The authority read.
    (authority : Address) :
    -- The state `pre` before the transaction.
    let pre := State.TransactionState.ofBlock block
    -- The nonce of the authority grows by one if it is the sender, and stays otherwise.
    (out.state.getAccount authority).nonce =
        (pre.getAccount authority).nonce +
          (if authority = included.sender then (1 : UInt64) else 0) ∧
      -- Its code hash stays.
      (out.state.getAccount authority).codeHash = (pre.getAccount authority).codeHash ∧
      -- Unless the authority is the sender or the beneficiary, its balance stays.
      (authority ≠ included.sender → authority ≠ env.coinbase →
        (out.state.getAccount authority).balance.toNat =
          (pre.getAccount authority).balance.toNat) := by
  intro pre
  obtain ⟨target, bought, message, output, base, gasLeft, refund, htarget, hbought, hmessage, -,
    rfl, -, -, -, -, hsettled, -, hcases⟩ := hrun
  obtain ⟨target', bought', message', e, read, htarget', hbought', hmessage', hprep⟩ := hhalt
  rw [htarget, Except.ok.injEq] at htarget'
  subst htarget'
  rw [hbought, Except.ok.injEq] at hbought'
  subst hbought'
  rw [hmessage, Except.ok.injEq] at hmessage'
  subst hmessage'
  have hsame : SameOutside [] bought output.state := by
    rcases hcases with ⟨-, hsame, -, -⟩ | ⟨first, -, -, hfirst, -⟩
    · exact hsame
    · rw [hprep] at hfirst
      cases hfirst
  have hbase := hsame.getAccount_eq (address := authority) List.not_mem_nil
  obtain ⟨hnonce, hhash, hbal⟩ :=
    failedRun_settled hsettled (authority := authority)
  obtain ⟨hb_hash, hb_nonce, hb_bal⟩ := buyGas_authority guard hbought authority
  refine ⟨by rw [hnonce, hbase, hb_nonce], by rw [hhash, hbase, hb_hash], fun hs hc => ?_⟩
  rw [hbal hs hc, hbase, hb_bal hs]

/-- A failed run whose first frame starts, or that runs before Glamsterdam, keeps authorizations. -/
private theorem failedRun_authority_of_starts {Meter : Type} [GasMeter Meter]
    -- The block state before the transaction.
    [LawfulGasMeter Meter] {block : State.BlockState}
    -- The run of the transaction fails and leaves `out`.
    (hrun : FailedRun Meter tx env block included out)
    -- The nonce of the sender is not the greatest nonce of EIP-2681.
    (guard : ((State.TransactionState.ofBlock block).getAccount included.sender).nonce ≠
      State.MAX_NONCE)
    -- The fork is before Glamsterdam, or the preparation of the first frame does not halt.
    (hstarts : fork < .glamsterdam ∨ ¬FirstFrameHalts Meter tx env block included)
    -- The authority and its code before the transaction.
    {authority : Address} {code : ByteArray}
    -- The code of the authority before the transaction is `code`.
    (hcode : (State.TransactionState.ofBlock block).getCode
      ((State.TransactionState.ofBlock block).getAccount authority).codeHash = .ok code)
    -- That code is empty or a delegation indicator.
    (hdelegable : (code.size = 0 || isValidDelegation code) = true) :
    -- The state `pre` before the transaction.
    let pre := State.TransactionState.ofBlock block
    -- The nonce `start` of the authority after the gas purchase.
    let start := (pre.getAccount authority).nonce +
      if authority = included.sender then (1 : UInt64) else 0
    -- The authorizations that the authority accepts from that nonce.
    let accepted := acceptedBy env.chainId.toNat authority start tx.authorizations
    -- The nonce grows by one for each accepted authorization.
    (out.state.getAccount authority).nonce = start + .ofNat accepted.length ∧
      -- The code hash is that of the last accepted one's code, or stays if none is accepted.
      (out.state.getAccount authority).codeHash =
        delegatedCodeHash accepted (pre.getAccount authority).codeHash ∧
      -- Unless the authority is the sender or the beneficiary, its balance stays.
      (authority ≠ included.sender → authority ≠ env.coinbase →
        (out.state.getAccount authority).balance.toNat =
          (pre.getAccount authority).balance.toNat) := by
  intro pre start accepted
  obtain ⟨target, bought, message, output, base, gasLeft, refund, htarget0, hbought, hmessage,
    houtput, rfl, -, -, -, -, hsettled, -, hcases⟩ := hrun
  obtain ⟨hnonce, hhash, hbal⟩ :=
    failedRun_settled hsettled (authority := authority)
  obtain ⟨hb_hash, hb_nonce, hb_bal⟩ := buyGas_authority guard hbought authority
  have hb_code : bought.getCode (bought.getAccount authority).codeHash = .ok code := by
    rw [hb_hash, (buyGas_keeps guard hbought).2.2]
    exact hcode
  rcases hcases with ⟨hhalt, hsame, -, -⟩ | ⟨first, done, hto, -, hdone, hsame_done, -, -⟩
  · -- No authorization stays, and none is accepted.
    have hnil : accepted = [] := by
      cases hto : tx.to with
      | none => simp only [accepted, authorizations_eq_nil_of_to_eq_none hto, acceptedBy]
      | some to =>
        rcases hhalt with hnone | ⟨e, read, hprep⟩
        · rw [hto] at hnone
          cases hnone
        rcases hstarts with hlt | hnot
        · -- Up to BPO5, the first frame of a call fails only with an error that aborts the run.
          have htarget : ({ message with reservoir :=
              (allocateGas fork tx included.intrinsicGas).reservoir }).target = some to := by
            rw [← hto]
            exact (target_transactionMessage hmessage).1
          have habort := aborts_of_prepareFirstFrame_of_lt_glamsterdam hlt htarget hprep
          simp only [processMessageCall_unfold, transactionFirstFrame] at houtput hprep
          rw [hprep] at houtput
          simp [habort] at houtput
        · exact absurd ⟨target, bought, message, e, read, htarget0, hbought, hmessage, hprep⟩ hnot
    have hbase := hsame.getAccount_eq (address := authority) List.not_mem_nil
    rw [hnil]
    refine ⟨by
      rw [hnonce, hbase, hb_nonce, List.length_nil, show UInt64.ofNat 0 = 0 from rfl,
        UInt64.add_zero], by rw [hhash, hbase, hb_hash]; rfl,
      fun hs hc => ?_⟩
    rw [hbal hs hc, hbase, hb_bal hs]
  · have hdelegated := foldlM_applyAuthorization_authority hdone hb_code hdelegable
    have hbase := hsame_done.getAccount_eq (address := authority) List.not_mem_nil
    rw [hdelegated] at hbase
    refine ⟨?_, ?_, fun hs hc => ?_⟩
    · rw [hnonce, hbase]
      simp only [hb_nonce, accepted, start, pre]
    · rw [hhash, hbase]
      simp only [hb_nonce, hb_hash, accepted, start, pre]
    · rw [hbal hs hc, hbase, hb_bal hs]

/-- A failed run keeps the account and storage of an authority with real code. -/
private theorem failedRun_authority_keeps {Meter : Type} [GasMeter Meter]
    -- The block state before the transaction.
    [LawfulGasMeter Meter] {block : State.BlockState}
    -- The run of the transaction fails and leaves `out`.
    (hrun : FailedRun Meter tx env block included out)
    -- The nonce of the sender is not the greatest nonce of EIP-2681.
    (guard : ((State.TransactionState.ofBlock block).getAccount included.sender).nonce ≠
      State.MAX_NONCE)
    -- The authority and its code before the transaction.
    {authority : Address} {code : ByteArray}
    -- The code of the authority before the transaction is `code`.
    (hcode : (State.TransactionState.ofBlock block).getCode
      ((State.TransactionState.ofBlock block).getAccount authority).codeHash = .ok code)
    -- That code is not empty.
    (hsize : code.size ≠ 0)
    -- It is not a delegation indicator either, so the authority refuses every authorization.
    (hindicator : isValidDelegation code = false)
    -- By assumption, no authorization sets a code whose hash is the code hash of the authority.
    (hhash : ∀ auth ∈ tx.authorizations, Cryptography.Hash.Keccak.keccak256 (delegationCode auth) ≠
      ((State.TransactionState.ofBlock block).getAccount authority).codeHash) :
    -- The state `pre` before the transaction.
    let pre := State.TransactionState.ofBlock block
    -- The nonce of the authority grows by one if it is the sender, and stays otherwise.
    (out.state.getAccount authority).nonce =
        (pre.getAccount authority).nonce +
          (if authority = included.sender then (1 : UInt64) else 0) ∧
      -- Its code hash stays.
      (out.state.getAccount authority).codeHash = (pre.getAccount authority).codeHash ∧
      -- Unless the authority is the sender or the beneficiary, its balance stays.
      (authority ≠ included.sender → authority ≠ env.coinbase →
        (out.state.getAccount authority).balance.toNat =
          (pre.getAccount authority).balance.toNat) ∧
      -- Its storage stays unless the payment to the beneficiary deletes it.
      (∀ key, (authority ≠ env.coinbase ∨ out.state.getAccountOptional env.coinbase ≠ none) →
        out.state.getStorage authority key = pre.getStorage authority key) := by
  intro pre
  obtain ⟨target, bought, message, output, base, gasLeft, refund, -, hbought, -, -,
    rfl, -, -, -, -, hsettled, -, hcases⟩ := hrun
  obtain ⟨hnonce, hhash', hbal⟩ :=
    failedRun_settled hsettled (authority := authority)
  have hstore := (hsettled authority).2.2.2
  obtain ⟨hb_hash, hb_nonce, hb_bal⟩ := buyGas_authority guard hbought authority
  have hb_store : ∀ key, bought.getStorage authority key = pre.getStorage authority key :=
    fun key => (buyGas_keeps guard hbought).2.1 authority key
  -- The state before settlement reads as after the gas purchase at the authority.
  have hkeep : output.state.getAccount authority = bought.getAccount authority ∧
      ∀ key, output.state.getStorage authority key = bought.getStorage authority key := by
    rcases hcases with ⟨-, hsame, -, -⟩ | ⟨first, done, -, -, hdone, hsame_done, -, -⟩
    · exact ⟨hsame.getAccount_eq List.not_mem_nil, (hsame authority List.not_mem_nil).2.1⟩
    · have hb_code : bought.getCode (bought.getAccount authority).codeHash = .ok code := by
        rw [hb_hash, (buyGas_keeps guard hbought).2.2]
        exact hcode
      obtain ⟨haccount, hstorage, -, -⟩ := foldlM_applyAuthorization_keeps hsize hindicator hdone
        hb_code (fun auth hmem => hb_hash ▸ hhash auth hmem)
      have hdone_acc : done.state.getAccount authority = bought.getAccount authority := by
        unfold getAccount
        rw [haccount]
      exact ⟨(hsame_done.getAccount_eq List.not_mem_nil).trans hdone_acc,
        fun key => ((hsame_done authority List.not_mem_nil).2.1 key).trans (hstorage key)⟩
  refine ⟨by rw [hnonce, hkeep.1, hb_nonce], by rw [hhash', hkeep.1, hb_hash],
    fun hs hc => by rw [hbal hs hc, hkeep.1, hb_bal hs], fun key hcoinbase => ?_⟩
  rw [hstore key hcoinbase, hkeep.2 key, hb_store key]

/-- A failed message leaves each authority what it accepts, by [EIP-7702][e7702].

[e7702]: https://eips.ethereum.org/EIPS/eip-7702#behavior -/
theorem processTransaction_authority_of_error {block : State.BlockState}
    -- The transaction is processed with output `out`.
    (h : processTransaction env block included tx = .ok out)
    -- The nonce of the sender is not the greatest nonce of EIP-2681.
    (guard : ((State.TransactionState.ofBlock block).getAccount included.sender).nonce ≠
      State.MAX_NONCE)
    -- Its message fails.
    (failed : out.error.isSome = true)
    -- From Glamsterdam, the first frame of the call starts.
    (hstarts : .glamsterdam ≤ fork → ¬FirstFrameHalts StateGasMeter tx env block included)
    -- The authority and its code before the transaction.
    {authority : Address} {code : ByteArray}
    -- The code of the authority before the transaction is `code`.
    (hcode : (State.TransactionState.ofBlock block).getCode
      ((State.TransactionState.ofBlock block).getAccount authority).codeHash = .ok code)
    -- That code is empty or a delegation indicator.
    (hdelegable : (code.size = 0 || isValidDelegation code) = true) :
    -- The state `pre` before the transaction.
    let pre := State.TransactionState.ofBlock block
    -- Its nonce starts at its nonce before, or one higher for the sender, who buys the gas.
    let start := (pre.getAccount authority).nonce +
      if authority = included.sender then (1 : UInt64) else 0
    -- The authorizations that the authority accepts from that nonce.
    let accepted := acceptedBy env.chainId.toNat authority start tx.authorizations
    -- From Pectra, each authorization that the authority accepts adds one to its nonce.
    (out.state.getAccount authority).nonce = start + .ofNat accepted.length ∧
      -- The code hash is that of the last accepted one's code, or stays if none is accepted.
      (out.state.getAccount authority).codeHash =
        delegatedCodeHash accepted (pre.getAccount authority).codeHash ∧
      -- Its balance stays unless it is the sender or the beneficiary.
      (authority ≠ included.sender → authority ≠ env.coinbase →
        (out.state.getAccount authority).balance.toNat =
          (pre.getAccount authority).balance.toNat) := by
  rcases processTransaction_values_of_error h guard failed with ⟨hlt, hrun⟩ | ⟨hglam, hrun⟩
  -- Before Glamsterdam, a call halts before its first frame only on a missing code, which aborts.
  · exact failedRun_authority_of_starts hrun guard (.inl hlt) hcode hdelegable
  · exact failedRun_authority_of_starts hrun guard (.inr (hstarts hglam)) hcode hdelegable

/-- From Glamsterdam, a first frame that halts undoes every authorization, by [EIP-8037][e8037].

[e8037]: https://github.com/ethereum/EIPs/blob/f47b12ce76f518c65223aa782e7defa3f8bf5e9e/EIPS/eip-8037.md#gas-accounting-for-halts-and-reverts -/
theorem processTransaction_authority_of_firstFrameHalts {block : State.BlockState}
    -- The transaction is processed with output `out`.
    (h : processTransaction env block included tx = .ok out)
    -- The nonce of the sender is not the greatest nonce of EIP-2681.
    (guard : ((State.TransactionState.ofBlock block).getAccount included.sender).nonce ≠
      State.MAX_NONCE)
    -- Its message fails.
    (failed : out.error.isSome = true)
    -- The fork is Glamsterdam or later.
    (hglam : .glamsterdam ≤ fork)
    -- The preparation of the first frame halts, a failure before the top frame.
    (hhalt : FirstFrameHalts StateGasMeter tx env block included)
    -- The authority read, whatever its code.
    (authority : Address) :
    -- The state `pre` before the transaction.
    let pre := State.TransactionState.ofBlock block
    -- Each authority keeps its nonce, and the sender has one more from the gas purchase.
    (out.state.getAccount authority).nonce =
        (pre.getAccount authority).nonce +
          (if authority = included.sender then (1 : UInt64) else 0) ∧
      -- Each authority keeps its code hash.
      (out.state.getAccount authority).codeHash = (pre.getAccount authority).codeHash ∧
      -- The balance stays unless the account is the sender or the beneficiary.
      (authority ≠ included.sender → authority ≠ env.coinbase →
        (out.state.getAccount authority).balance.toNat =
          (pre.getAccount authority).balance.toNat) := by
  rcases processTransaction_values_of_error h guard failed with ⟨hlt, -⟩ | ⟨-, hrun⟩
  · exact absurd hglam (Nat.not_le_of_lt hlt)
  · exact failedRun_authority_of_halts hrun guard hhalt authority

/-- A transaction whose message fails keeps an authority with real code. -/
theorem processTransaction_authority_keeps_of_error {block : State.BlockState}
    -- The transaction is processed with output `out`.
    (h : processTransaction env block included tx = .ok out)
    -- The nonce of the sender is not the greatest nonce of EIP-2681.
    (guard : ((State.TransactionState.ofBlock block).getAccount included.sender).nonce ≠
      State.MAX_NONCE)
    -- Its message fails.
    (failed : out.error.isSome = true)
    -- The authority and its code before the transaction.
    {authority : Address} {code : ByteArray}
    -- The code of the authority before the transaction is `code`.
    (hcode : (State.TransactionState.ofBlock block).getCode
      ((State.TransactionState.ofBlock block).getAccount authority).codeHash = .ok code)
    -- That code is not empty.
    (hsize : code.size ≠ 0)
    -- It is not a delegation indicator either, so the authority refuses every authorization.
    (hindicator : isValidDelegation code = false)
    -- By assumption, no authorization sets a code whose hash is the code hash of the authority.
    (hhash : ∀ auth ∈ tx.authorizations, Cryptography.Hash.Keccak.keccak256 (delegationCode auth) ≠
      ((State.TransactionState.ofBlock block).getAccount authority).codeHash) :
    -- The state `pre` before the transaction.
    let pre := State.TransactionState.ofBlock block
    -- The authority keeps its nonce, plus one for the sender.
    (out.state.getAccount authority).nonce =
        (pre.getAccount authority).nonce +
          (if authority = included.sender then (1 : UInt64) else 0) ∧
      -- It keeps its code hash.
      (out.state.getAccount authority).codeHash = (pre.getAccount authority).codeHash ∧
      -- Its balance stays unless it is the sender or the beneficiary.
      (authority ≠ included.sender → authority ≠ env.coinbase →
        (out.state.getAccount authority).balance.toNat =
          (pre.getAccount authority).balance.toNat) ∧
      -- Its storage stays unless the payment to the beneficiary deletes it.
      (∀ key, (authority ≠ env.coinbase ∨ out.state.getAccountOptional env.coinbase ≠ none) →
        out.state.getStorage authority key = pre.getStorage authority key) := by
  -- When each code sits under its own hash, only a collision of Keccak-256 breaks the assumption.
  rcases processTransaction_values_of_error h guard failed with ⟨-, hrun⟩ | ⟨-, hrun⟩
  · exact failedRun_authority_keeps hrun guard hcode hsize hindicator hhash
  · exact failedRun_authority_keeps hrun guard hcode hsize hindicator hhash

/-- A failed run keeps the storage of an authority whose code is empty or a delegation indicator.
-/
private theorem failedRun_authority_storage {Meter : Type} [GasMeter Meter]
    -- The block state before the transaction.
    [LawfulGasMeter Meter] {block : State.BlockState}
    -- The run of the transaction fails and leaves `out`.
    (hrun : FailedRun Meter tx env block included out)
    -- The nonce of the sender is not the greatest nonce of EIP-2681.
    (guard : ((State.TransactionState.ofBlock block).getAccount included.sender).nonce ≠
      State.MAX_NONCE)
    -- The authority and its code before the transaction.
    {authority : Address} {code : ByteArray}
    -- The code of the authority before the transaction is `code`.
    (hcode : (State.TransactionState.ofBlock block).getCode
      ((State.TransactionState.ofBlock block).getAccount authority).codeHash = .ok code)
    -- That code is empty or a delegation indicator.
    (hdelegable : (code.size = 0 || isValidDelegation code) = true)
    -- The fork is before Paris, or the first accepted authorization does not empty the account.
    (hkeep : fork < .paris ∨
      -- The deletion needs an authority other than the sender, with a nonce of 0 before.
      ((State.TransactionState.ofBlock block).getAccount authority).nonce +
        (if authority = included.sender then (1 : UInt64) else 0) ≠ 0 ∨
      -- It also needs a balance of 0 before the transaction.
      ((State.TransactionState.ofBlock block).getAccount authority).balance ≠ 0 ∨
      -- It also needs a code set with the empty code hash.
      ∀ first ∈ (acceptedBy env.chainId.toNat authority
          (((State.TransactionState.ofBlock block).getAccount authority).nonce +
            (if authority = included.sender then (1 : UInt64) else 0)) tx.authorizations).head?,
        Cryptography.Hash.Keccak.keccak256 (delegationCode first) ≠ State.EMPTY_CODE_HASH)
    -- A key of the storage of the authority.
    (key : Bytes32)
    -- Storage stays unless the payment to the beneficiary deletes it.
    (hcoinbase : authority ≠ env.coinbase ∨ out.state.getAccountOptional env.coinbase ≠ none) :
    -- The word at that key reads as before the transaction.
    out.state.getStorage authority key =
      (State.TransactionState.ofBlock block).getStorage authority key := by
  obtain ⟨target, bought, message, output, base, gasLeft, refund, -, hbought, -, -,
    rfl, -, -, -, -, hsettled, -, hcases⟩ := hrun
  have hstore := (hsettled authority).2.2.2
  obtain ⟨hb_hash, hb_nonce, hb_bal⟩ := buyGas_authority guard hbought authority
  have hkept : output.state.getStorage authority key = bought.getStorage authority key := by
    rcases hcases with ⟨-, hsame, -, -⟩ | ⟨first, done, -, -, hdone, hsame_done, -, -⟩
    · exact (hsame authority List.not_mem_nil).2.1 key
    · have hb_code : bought.getCode (bought.getAccount authority).codeHash = .ok code := by
        rw [hb_hash, (buyGas_keeps guard hbought).2.2]
        exact hcode
      refine ((hsame_done authority List.not_mem_nil).2.1 key).trans
        (foldlM_applyAuthorization_storage hdone hb_code hdelegable ?_ key)
      rcases hkeep with hp | hs | hb | hf
      · exact .inl hp
      · exact .inr (.inl (by rw [hb_nonce]; exact hs))
      · by_cases hsender : authority = included.sender
        · refine .inr (.inl ?_)
          rw [hb_nonce]
          simp only [hsender, ↓reduceIte]
          exact State.nonce_add_one_ne_zero guard
        · exact .inr (.inr (.inl (by rw [hb_bal hsender]; exact hb)))
      · exact .inr (.inr (.inr (by rw [hb_nonce]; exact hf)))
  rw [hstore key hcoinbase, hkept, (buyGas_keeps guard hbought).2.1 authority key]

/-- A failed message keeps the storage of a delegable authority ([EIP-7702][e7702]).

[e7702]: https://eips.ethereum.org/EIPS/eip-7702#behavior -/
theorem processTransaction_authority_storage_of_error {block : State.BlockState}
    -- The transaction is processed with output `out`.
    (h : processTransaction env block included tx = .ok out)
    -- The nonce of the sender is not the greatest nonce of EIP-2681.
    (guard : ((State.TransactionState.ofBlock block).getAccount included.sender).nonce ≠
      State.MAX_NONCE)
    -- Its message fails.
    (failed : out.error.isSome = true)
    -- The authority and its code before the transaction.
    {authority : Address} {code : ByteArray}
    -- The code of the authority before the transaction is `code`.
    (hcode : (State.TransactionState.ofBlock block).getCode
      ((State.TransactionState.ofBlock block).getAccount authority).codeHash = .ok code)
    -- That code is empty or a delegation indicator.
    (hdelegable : (code.size = 0 || isValidDelegation code) = true)
    -- The fork is before Paris, or the first accepted authorization does not empty the account.
    (hkeep : fork < .paris ∨
      -- The deletion needs an authority other than the sender, with a nonce of 0 before.
      ((State.TransactionState.ofBlock block).getAccount authority).nonce +
        (if authority = included.sender then (1 : UInt64) else 0) ≠ 0 ∨
      -- It also needs a balance of 0 before the transaction.
      ((State.TransactionState.ofBlock block).getAccount authority).balance ≠ 0 ∨
      -- It also needs the empty code, which an authorization to the zero address sets.
      ∀ first ∈ (acceptedBy env.chainId.toNat authority
          (((State.TransactionState.ofBlock block).getAccount authority).nonce +
            (if authority = included.sender then (1 : UInt64) else 0)) tx.authorizations).head?,
        -- Another target's indicator has another hash unless Keccak-256 collides, unproved here.
        Cryptography.Hash.Keccak.keccak256 (delegationCode first) ≠ State.EMPTY_CODE_HASH)
    -- A key of the storage of the authority.
    (key : Bytes32)
    -- The storage also stays unless the payment to the beneficiary deletes it.
    (hcoinbase : authority ≠ env.coinbase ∨ out.state.getAccountOptional env.coinbase ≠ none) :
    -- The word at that key reads as before the transaction.
    out.state.getStorage authority key =
      (State.TransactionState.ofBlock block).getStorage authority key := by
  -- After the first accepted authorization the nonce grows, so no later one deletes the account.
  rcases processTransaction_values_of_error h guard failed with ⟨-, hrun⟩ | ⟨-, hrun⟩
  · exact failedRun_authority_storage hrun guard hcode hdelegable hkeep key hcoinbase
  · exact failedRun_authority_storage hrun guard hcode hdelegable hkeep key hcoinbase

end Values

/-! ## The block -/

/-- The block after a transaction reads as the state that the transaction leaves. -/
theorem block_of_output
    -- Fix the output, the address, the key and the code hash that is read.
    (out : TransactionOutput) (address : Address) (key : Bytes32) (codeHash : Hash32) :
    -- The next transaction starts with the account that the transaction leaves.
    (State.TransactionState.ofBlock out.block).getAccountOptional address =
      out.state.getAccountOptional address ∧
    -- It starts with each word of storage that the transaction leaves.
    (State.TransactionState.ofBlock out.block).getStorage address key =
      out.state.getStorage address key ∧
    -- It starts with each code that the transaction leaves.
    (State.TransactionState.ofBlock out.block).getCode codeHash = out.state.getCode codeHash ∧
    -- Its transient storage is empty.
    (State.TransactionState.ofBlock out.block).getTransientStorage address key = 0 ∧
    -- The block with its changes applied holds the account that the transaction leaves.
    out.block.applyChanges.getAccountOptional address = out.state.getAccountOptional address ∧
    -- It holds each word of storage that the transaction leaves.
    out.block.applyChanges.getStorage address key = out.state.getStorage address key ∧
    -- It holds each code that the transaction leaves.
    out.block.applyChanges.getCode codeHash = out.state.getCode codeHash := by
  have hblockState : State.TransactionState.ofBlock out.block = out.state.incorporateTxIntoBlock :=
    rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hblockState, getAccountOptional_incorporateTxIntoBlock]
  · rw [hblockState, getStorage_incorporateTxIntoBlock]
  · rw [hblockState, getCode_incorporateTxIntoBlock]
  · rw [hblockState, getTransientStorage_incorporateTxIntoBlock]
  · rw [State.BlockState.getAccountOptional_applyChanges, hblockState,
      getAccountOptional_incorporateTxIntoBlock]
  · rw [State.BlockState.getStorage_applyChanges, hblockState, getStorage_incorporateTxIntoBlock]
  · rw [State.BlockState.getCode_applyChanges, hblockState, getCode_incorporateTxIntoBlock]

/-- A transaction whose message fails changes the block only at a few addresses. -/
theorem processTransaction_block_sameOutside_of_error {env : BlockEnvironment fork}
    -- The block state, the included transaction and its output.
    {block : State.BlockState} {included : Included} {out : TransactionOutput}
    -- The transaction is processed with output `out`.
    (h : processTransaction env block included tx = .ok out)
    -- Its message fails.
    (failed : out.error.isSome = true) :
    -- In the block, each other address keeps its account, storage and transient storage.
    State.TransactionState.SameOutside
      -- The few addresses are the sender, the beneficiary and the authorities that signatures name.
      (included.sender :: env.coinbase :: tx.authorizations.filterMap recoverAuthority)
      (State.TransactionState.ofBlock block) (State.TransactionState.ofBlock out.block) := by
  intro address hnot
  obtain ⟨haccount, hstorage, -⟩ := processTransaction_sameOutside_of_error h failed address hnot
  have hblockState : State.TransactionState.ofBlock out.block = out.state.incorporateTxIntoBlock :=
    rfl
  refine ⟨?_, fun key => ?_, fun key => ?_⟩
  · rw [hblockState, getAccountOptional_incorporateTxIntoBlock, haccount]
  · rw [hblockState, getStorage_incorporateTxIntoBlock, hstorage key]
  · rw [hblockState, getTransientStorage_incorporateTxIntoBlock]
    rfl

end EthLib.Execution.Transactions
