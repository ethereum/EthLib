module

public import EthLib.Execution.Proofs.Transactions.Unfold
public import EthLib.Execution.Proofs.Evm.Call.Supply
public import EthLib.Execution.Proofs.Transactions.Deletion

/-!
# Proofs: a transaction creates no ether, and burns its base fee and its blob fee

The supply of a state is the sum of its balances, and a transaction changes it in four steps.

[EIP-1559][e1559] burns the base fee, and [EIP-4844][e4844] burns the fee of the blobs.

Before London the base fee is 0, and before Cancun there are no blobs.

Other sources:

- [EIP-6780][e6780]: from Cancun, ether is burned only at an account created in the transaction.
- [EIP-8246][e8246]: from Glamsterdam, SELFDESTRUCT and the deletion keep the balance.

[e1559]: https://eips.ethereum.org/EIPS/eip-1559#specification
[e4844]: https://eips.ethereum.org/EIPS/eip-4844#gas-accounting
[e6780]: https://eips.ethereum.org/EIPS/eip-6780#specification
[e8246]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-8246.md#specification
-/

@[expose] public section

namespace EthLib.Execution.Transactions

open EthLib.Base
open EthLib.Execution.Evm
open State.TransactionState (supply balanceOf)

variable {fork : Fork} {tx : Transaction}

/-! ## The burned fees -/

/-- The wei that a transaction burns for its gas and its blobs, at `fork`, from its gas used.

It is the base fee per gas times the gas used, plus the base fee per blob gas times the blob gas. -/
def burnedFees (env : BlockEnvironment fork) (tx : Transaction) (gasUsed : Nat) : Nat :=
  gasUsed * baseFeeOf env + calculateTotalBlobGas tx * blobGasPriceOf env

/-! ## The authorizations and the first frame -/

section Meter

variable {Meter : Type} [GasMeter Meter]

/-- An authorization keeps the supply: it only sets a code and raises a nonce. -/
theorem supply_applyAuthorization {chainId : Nat} {done done' : Delegations Meter}
    {auth : Authorization} (h : applyAuthorization fork chainId done auth = .ok done') :
    done'.state.supply = done.state.supply :=
  State.TransactionState.supply_eq_of_balanceOf fun address =>
    congrArg BitVec.toNat (balance_applyAuthorization h address)

/-- Authorizations that succeed keep the supply. -/
theorem supply_foldlM_applyAuthorization {chainId : Nat} :
    ∀ {auths : List Authorization} {start done : Delegations Meter},
      auths.foldlM (applyAuthorization fork chainId) start = .ok done →
      done.state.supply = start.state.supply :=
  fun {_ _ _} => foldlM_ok_rel (fun a b : Delegations Meter => b.state.supply = a.state.supply)
    (fun _ => rfl) (fun one two => two.trans one) (fun _ _ _ h => supply_applyAuthorization h)

/-- The first frame of a transaction starts with every balance of the state before it. -/
theorem balanceOf_prepareFirstFrame {chainId : Nat} {message : Message fork}
    {state : State.TransactionState} {substate : Substate} {auths : List Authorization}
    {paid : Std.ExtTreeSet Address} {first : FirstFrame fork Meter}
    -- The preparation gives the first frame `first`.
    (h : prepareFirstFrame (Meter := Meter) chainId message state substate auths paid =
      .ok first) (address : Address) :
    -- Any address holds the same balance before and after.
    first.state.balanceOf address = state.balanceOf address :=
  prepareFirstFrame_state_of (P := fun s => s.balanceOf address = state.balanceOf address) rfl
    (fun _ hdone => congrArg BitVec.toNat (balance_foldlM_applyAuthorization address hdone))
    (fun _ _ held => held) h

/-- The first frame of a transaction starts with the supply of the state before it. -/
theorem supply_prepareFirstFrame {chainId : Nat} {message : Message fork}
    {state : State.TransactionState} {substate : Substate} {auths : List Authorization}
    {paid : Std.ExtTreeSet Address} {first : FirstFrame fork Meter}
    (h : prepareFirstFrame (Meter := Meter) chainId message state substate auths paid =
      .ok first) :
    first.state.supply = state.supply :=
  State.TransactionState.supply_eq_of_balanceOf (balanceOf_prepareFirstFrame h)

/-- The output of a frame keeps or lowers the supply of the frame, and its created accounts. -/
theorem supplyLe_ofFrame (evm : Evm fork Meter) (refund : Nat) (touched : Std.ExtTreeSet Address) :
    SupplyLe fork evm.state (CallOutput.ofFrame evm refund touched).state := by
  rw [state_ofFrame]
  split
  · exact SupplyLe.refl _
  · exact SupplyLe.of_eq (State.TransactionState.supply_writePendingCode fork _)
      (State.TransactionState.writePendingCode_fields fork _).2.2.2.1

/-- The message of a transaction keeps or lowers the supply, at every fork.

It keeps it from Glamsterdam, and from Cancun when the end state has no created account.

From Hegotá, the message must approve no payment: that debits the payer, by EIP-8141. -/
theorem supplyLe_processMessageCall [LawfulGasMeter Meter] {chainId : Nat}
    {message : Message fork} {state : State.TransactionState} {substate : Substate}
    {auths : List Authorization} {paid : Std.ExtTreeSet Address} {output : CallOutput}
    (h : processMessageCall (Meter := Meter) chainId message state substate auths paid =
      .ok output)
    (hp : fork < .hegota ∨ NoPayment message.txEnv) : SupplyLe fork state output.state := by
  rcases processMessageCall_ok_cases h with
    ⟨_, _, _, _, hs⟩ | ⟨first, hfirst, hcase⟩
  · rw [hs]
    exact SupplyLe.of_eq rfl rfl
  have start : SupplyLe fork state first.state :=
    SupplyLe.of_eq (supply_prepareFirstFrame hfirst) (createdAccounts_prepareFirstFrame hfirst)
  -- The first frame keeps the transaction of the message.
  have hplain : fork < .hegota ∨ NoPayment first.message.txEnv := by
    rw [txEnv_prepareFirstFrame hfirst]
    exact hp
  rcases hcase with ⟨_, evm, _, hrun, hs⟩ | ⟨_, _, evm, _, hrun, hs⟩
  · rw [hs]
    exact (start.trans (supplyLe_processCreateMessage hrun hplain)).trans (supplyLe_ofFrame _ _ _)
  · rw [hs]
    exact (start.trans (supplyLe_processMessage hrun hplain)).trans (supplyLe_ofFrame _ _ _)

end Meter

/-! ## The purchase and the settlement of gas -/

/-- Buying the gas takes the gas limit at the effective gas price and the blob fee from the sender.

It keeps the balance of every other address. -/
theorem balanceOf_buyGas {env : BlockEnvironment fork} {state bought : State.TransactionState}
    {sender : Address}
    -- The purchase gives the state `bought`.
    (h : buyGas env state sender tx = .ok bought) (address : Address) :
    -- The balance after plus what the address paid is the balance before.
    bought.balanceOf address +
        (if sender = address then tx.gas.toNat * effectiveGasPrice (baseFeeOf env) tx +
          calculateTotalBlobGas tx * blobGasPriceOf env else 0) =
      state.balanceOf address := by
  split
  · subst sender
    obtain ⟨funds, paid, -⟩ := buyGas_sender rfl h
    unfold balanceOf
    omega
  · exact State.TransactionState.balanceOf_eq_of_getAccountOptional
      (sameOutside_buyGas h address (by simpa using Ne.symm ‹_›)).1

/-- Buying the gas lowers the supply by the gas limit times the price per gas, plus the blob fee. -/
theorem supply_buyGas {env : BlockEnvironment fork} {state state' : State.TransactionState}
    {sender : Address} (h : buyGas env state sender tx = .ok state') :
    state'.supply + (tx.gas.toNat * effectiveGasPrice (baseFeeOf env) tx +
        calculateTotalBlobGas tx * blobGasPriceOf env) = state.supply ∧
      state'.createdAccounts = state.createdAccounts := by
  have hsender := buyGas_sender rfl h
  unfold buyGas at h
  rw [paidBaseFee_empty, paidBlobGasPrice_empty] at h
  obtain ⟨mid, hnonce, hfee⟩ := bind_ok_iff.mp h
  have hmid := State.TransactionState.supply_incrementNonce hnonce
  obtain ⟨account, hf, hsum⟩ := State.TransactionState.supply_modifyState hfee
  obtain ⟨hself, -⟩ := State.TransactionState.getAccount_incrementNonce hnonce
  obtain ⟨-, hread, -⟩ := State.TransactionState.modifyState_eq_ok hfee
  refine ⟨?_, (State.TransactionState.createdAccounts_modifyState hfee).trans
    (State.TransactionState.createdAccounts_modifyState hnonce)⟩
  have hacc : account.balance.toNat = (state'.getAccount sender).balance.toNat := by
    obtain ⟨account', hf', hread', -⟩ := State.TransactionState.modifyState_eq_ok hfee
    rw [hf, Except.ok.injEq] at hf'
    rw [hf', hread']
  have hbal : mid.balanceOf sender = (state.getAccount sender).balance.toNat := by
    unfold balanceOf
    rw [hself]
  rw [hacc, hsender.2.1, hbal] at hsum
  have := hsender.1
  omega

/-- A credit of `amount` wei adds it to the supply. -/
theorem supply_creditEther {state state' : State.TransactionState} {address : Address}
    {amount : Nat} (h : creditEther fork state address amount = .ok state') :
    state'.supply = state.supply + amount ∧ state'.createdAccounts = state.createdAccounts := by
  obtain ⟨hlt, h⟩ := creditEther_eq_ok h
  refine ⟨?_, State.TransactionState.createdAccounts_modifyState h⟩
  rw [State.TransactionState.supply_createEther h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]

/-- The payment of the priority fee adds the fee to the supply. -/
theorem supply_payBeneficiary {state state' : State.TransactionState} {coinbase : Address}
    {fee : Nat} (h : payBeneficiary fork state coinbase fee = .ok state') :
    state'.supply = state.supply + fee ∧ state'.createdAccounts = state.createdAccounts := by
  rcases payBeneficiary_eq_ok_iff.mp h with ⟨-, -, hzero, rfl⟩ | ⟨-, h⟩
  · -- A fee of 0 to an empty beneficiary deletes it, and its balance is 0.
    have hfee : fee = 0 := by omega
    subst hfee
    split
    · rename_i hempty
      have := State.TransactionState.supply_destroyAccount state coinbase
      have hbal : state.balanceOf coinbase = 0 := by
        unfold balanceOf
        rw [State.TransactionState.eq_empty_of_accountExistsAndIsEmpty hempty]
        rfl
      exact ⟨by omega, rfl⟩
    · exact ⟨rfl, rfl⟩
  · exact supply_creditEther h

/-- Settling the gas adds the refund of the sender and the priority fee to the supply. -/
theorem supply_settleGas {env : BlockEnvironment fork} {state state' : State.TransactionState}
    {sender : Address} {gasLeft refund used : Nat}
    (h : settleGas env state sender tx gasLeft refund = .ok (state', used)) :
    let s := settlement fork (baseFeeOf env) sender tx gasLeft refund
    state'.supply = state.supply + s.senderRefund + s.priorityFee := by
  obtain ⟨refunded, hrefund, hpay, -⟩ := settleGas_eq_ok_iff.mp h
  obtain ⟨h1, -⟩ := supply_creditEther hrefund
  obtain ⟨h2, -⟩ := supply_payBeneficiary hpay
  rw [h2, h1]
  rfl

/-! ## The deletions -/

/-- The balances that the deletions at the end of a transaction remove, in the state `state`.

They are the balances of its accounts to delete, each counted once.

From Glamsterdam, the deletions keep every balance, so they remove nothing. -/
def deletedBalances (fork : Fork) (state : State.TransactionState) (output : CallOutput) : Nat :=
  if fork ≥ .glamsterdam then 0
  else (output.accountsToDelete.toList.map state.balanceOf).sum

/-- Deleting distinct accounts one by one lowers the supply by their balances. -/
private theorem foldlM_deleteAccount {fork : Fork} :
    -- The addresses are distinct.
    ∀ (addresses : List Address), addresses.Nodup →
      -- Take the states before and after the deletions.
      ∀ (init final : State.TransactionState),
      -- The deletion of each address in turn, which keeps its balance from Glamsterdam, succeeds.
      addresses.foldlM (fun state address =>
        if fork ≥ .glamsterdam then state.clearAccountPreservingBalance fork address
        else pure (state.destroyAccount address)) init = .ok final →
      -- Before Glamsterdam, the supply drops by the balances of the addresses; else it stays.
      final.supply + (if fork ≥ .glamsterdam then 0 else
        (addresses.map init.balanceOf).sum) = init.supply := by
  intro addresses
  induction addresses with
  | nil =>
    intro _ init final h
    cases h
    simp
  | cons address rest ih =>
    intro distinct init final h
    obtain ⟨notMem, distinct⟩ := List.nodup_cons.mp distinct
    obtain ⟨mid, hm, h⟩ := bind_ok_iff.mp h
    have tail := ih distinct mid final h
    split at hm
    · rename_i hfork
      have hs := State.TransactionState.supply_clearAccountPreservingBalance hm
      simp only [hfork, ↓reduceIte, Nat.add_zero] at tail ⊢
      exact tail.trans hs
    · rename_i hfork
      cases hm
      have hs := State.TransactionState.supply_destroyAccount init address
      have balances : rest.map (init.destroyAccount address).balanceOf =
          rest.map init.balanceOf := by
        refine List.map_congr_left fun other mem => ?_
        have hne : other ≠ address := fun same => notMem (same ▸ mem)
        simp only [State.TransactionState.balanceOf,
          State.TransactionState.getAccount_destroyAccount, hne, ↓reduceIte]
      simp only [hfork, ↓reduceIte, balances] at tail
      simp only [hfork, ↓reduceIte, List.map_cons, List.sum_cons]
      omega

/-- The deletions of a transaction lower the supply by exactly the balances they remove. -/
theorem supply_deleteAccounts_eq {state state' : State.TransactionState} {output : CallOutput}
    (h : deleteAccounts fork state output = .ok state') :
    state'.supply + deletedBalances fork state output = state.supply := by
  obtain ⟨mid, hm, rfl⟩ := deleteAccounts_steps h
  have distinct : output.accountsToDelete.toList.Nodup :=
    (Std.ExtTreeSet.distinct_toList).imp fun hne same => hne (by simp [same])
  rw [State.TransactionState.supply_destroyTouchedEmptyAccounts]
  exact foldlM_deleteAccount _ distinct _ _ hm

/-- The deletions at the end of a transaction keep or lower the supply, and keep created accounts.

They keep the supply from Glamsterdam, or when no account is to be deleted. -/
theorem supply_deleteAccounts {state state' : State.TransactionState} {output : CallOutput}
    (h : deleteAccounts fork state output = .ok state') :
    state'.supply ≤ state.supply ∧ state'.createdAccounts = state.createdAccounts ∧
      (.glamsterdam ≤ fork ∨ (∀ address, address ∉ output.accountsToDelete) →
        state'.supply = state.supply) := by
  have eq := supply_deleteAccounts_eq h
  refine ⟨by omega, createdAccounts_deleteAccounts h, fun hcase => ?_⟩
  rcases hcase with hglam | hnone
  · have : deletedBalances fork state output = 0 := by
      unfold deletedBalances
      simp only [ge_iff_le, hglam, ↓reduceIte]
    omega
  · have hnil : output.accountsToDelete.toList = [] :=
      List.eq_nil_iff_forall_not_mem.mpr fun address hmem =>
        hnone address (Std.ExtTreeSet.mem_toList.mp hmem)
    have : deletedBalances fork state output = 0 := by
      unfold deletedBalances
      split <;> simp [hnil]
    omega

/-- From Glamsterdam, the deletions at the end of a transaction keep every balance.

An account to delete keeps its balance, by step 2.2 of [EIP-8246][e8246].

A touched account that goes is empty.

[e8246]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-8246.md#specification -/
theorem balanceOf_deleteAccounts
    -- The fork is Glamsterdam or later, where EIP-8246 applies.
    (hfork : .glamsterdam ≤ fork)
    {state final : State.TransactionState} {output : CallOutput}
    -- The deletions give the state `final`.
    (h : deleteAccounts fork state output = .ok final) (address : Address) :
    -- Any address holds the same balance before and after.
    final.balanceOf address = state.balanceOf address := by
  have read := getAccountOptional_deleteAccounts h address
  simp only [ge_iff_le, hfork, true_and] at read
  have after : final.getAccount address =
      (final.getAccountOptional address).getD State.EMPTY_ACCOUNT := rfl
  split at read
  · unfold balanceOf
    split at read
    · rw [after, read]
      rfl
    · rename_i spent
      rw [after, read, Decidable.not_not.mp spent]
      rfl
  · split at read
    · rename_i gone
      unfold balanceOf
      rw [after, read, State.TransactionState.eq_empty_of_accountExistsAndIsEmpty gone.2.2]
      rfl
    · exact State.TransactionState.balanceOf_eq_of_getAccountOptional read

/-! ## The transaction -/

/-- Buying the gas and settling it lower the supply by exactly the burned fees, around a message.

The message runs from the state `bought` that the purchase gives to the state `ended`.

The settlement runs on `ended` and gives the state `settled` and the gas used.

The gas limit must cover the least gas, and the price must cover the base fee. -/
theorem supply_buyGas_settleGas {env : BlockEnvironment fork}
    {state bought ended settled : State.TransactionState} {sender : Address}
    {gasLeft refund used : Nat} (hMin : minimumGas fork sender tx ≤ tx.gas.toNat)
    (hPrice : baseFeeOf env ≤ effectiveGasPrice (baseFeeOf env) tx)
    (hb : buyGas env state sender tx = .ok bought)
    (hs : settleGas env ended sender tx gasLeft refund = .ok (settled, used)) :
    settled.supply + burnedFees env tx used + bought.supply = ended.supply + state.supply := by
  obtain ⟨hbuy, -⟩ := supply_buyGas hb
  have hset := supply_settleGas hs
  have hused := settleGas_gasUsed hs
  have conserve := settlement_conserves hMin hPrice gasLeft refund
  dsimp only at hset conserve
  simp only [settlement, priorityFeeOf] at hset conserve
  simp only [burnedFees]
  rw [hused]
  generalize gasUsed fork sender tx gasLeft refund = g at hset conserve ⊢
  omega

/-- A transaction that runs with any gas meter lowers the supply by at least its burned fees. -/
theorem runTransaction_supply
    -- The gas meter `Meter` is lawful.
    {Meter : Type} [GasMeter Meter] [LawfulGasMeter Meter]
    -- Take the block, what the inclusion check gives and the output of the transaction.
    {env : BlockEnvironment fork} {block : State.BlockState} {included : Included}
    {out : TransactionOutput}
    -- The gas limit covers the least gas of the transaction at the fork.
    (hMin : minimumGas fork included.sender tx ≤ tx.gas.toNat)
    -- The price per gas covers the base fee.
    (hPrice : baseFeeOf env ≤ effectiveGasPrice (baseFeeOf env) tx)
    -- The transaction runs with the gas meter `Meter` and gives `out`.
    (h : runTransaction Meter env block included tx = .ok out) :
    -- The supply drops by at least the burned fees; before Cancun, deletions can burn more.
    out.state.supply + burnedFees env tx out.gasUsed ≤
        (State.TransactionState.ofBlock block).supply ∧
      -- From Glamsterdam, or from Cancun with no created account at the end, the drop is exact.
      (BurnsNone fork out.state →
        out.state.supply + burnedFees env tx out.gasUsed =
          (State.TransactionState.ofBlock block).supply) := by
  -- The sender buys the gas: it pays the gas limit at the price per gas, and the fee of its blobs.
  obtain ⟨target, bought, message, output, settled, hrun⟩ := runTransaction_eq_ok h
  obtain ⟨-, hbought, -, houtput, -, hs, hd⟩ := id hrun
  -- The message then keeps or lowers the supply, since only SELFDESTRUCT can burn ether in it.
  have hmsg := supplyLe_processMessageCall houtput (.inr (NoPayment.of_none (hrun.plain _)))
  have cset := createdAccounts_settleGas hs
  -- Before Glamsterdam, the deletions at the end remove the balance of each account to delete.
  obtain ⟨hdel, cdel, hdelEq⟩ := supply_deleteAccounts hd
  -- The settlement gives back the gas left to the sender, and the priority fee to the beneficiary.
  have hfees := supply_buyGas_settleGas hMin hPrice hbought hs
  -- So the supply drops by at least the burned fees.
  --
  -- Those are the base fee of each unit of gas used, and the fee of the blobs.
  refine ⟨by have := hmsg.1; omega, fun burns => ?_⟩
  -- The message burns nothing, and neither do the deletions.
  have burnsOut : BurnsNone fork output.state := by
    unfold BurnsNone at burns ⊢
    rwa [cdel, cset] at burns
  have hmsgEq := hmsg.2.2 burnsOut
  have hdelSame : out.state.supply = settled.supply := by
    refine hdelEq ?_
    rcases burnsOut with hglam | ⟨hdencun, hnone⟩
    -- From Glamsterdam, SELFDESTRUCT and the deletion keep the balance of the account, by EIP-8246.
    · exact .inl hglam
    -- From Cancun, only an account that the transaction created can be burned or deleted.
    --
    -- EIP-6780 sets that rule.
    · exact .inr fun address hmem => hnone address
        (accountsToDelete_processMessageCall hdencun houtput (by simp) address hmem)
  omega

/-- A transaction that runs lowers the supply by at least its burned fees, at every fork. -/
theorem processTransaction_supply
    -- Take the block, what the inclusion check gives and the output of the transaction.
    {env : BlockEnvironment fork} {block : State.BlockState}
    {included : Included} {out : TransactionOutput}
    -- The gas limit covers the least gas of the transaction, as the checks of the block require.
    (hMin : minimumGas fork included.sender tx ≤ tx.gas.toNat)
    -- The price per gas covers the base fee, as the checks of the block require.
    (hPrice : baseFeeOf env ≤ effectiveGasPrice (baseFeeOf env) tx)
    -- The transaction runs to `out`.
    (h : processTransaction env block included tx = .ok out) :
    -- The supply drops by at least the burned fees.
    out.state.supply + burnedFees env tx out.gasUsed ≤
        (State.TransactionState.ofBlock block).supply ∧
      -- From Glamsterdam, or from Cancun with no created account at the end, the drop is exact.
      (BurnsNone fork out.state →
        out.state.supply + burnedFees env tx out.gasUsed =
          (State.TransactionState.ofBlock block).supply) := by
  rw [processTransaction_unfold] at h
  split at h
  · exact runTransaction_supply hMin hPrice h
  · exact runTransaction_supply hMin hPrice h

/-- A transaction that runs lowers the supply by at least its burned fees, at every fork. -/
theorem processTransaction_supply_le
    -- Take the block, what the inclusion check gives and the output of the transaction.
    {env : BlockEnvironment fork} {block : State.BlockState}
    {included : Included} {out : TransactionOutput}
    -- The gas limit covers the least gas of the transaction, as the checks of the block require.
    (hMin : minimumGas fork included.sender tx ≤ tx.gas.toNat)
    -- The price per gas covers the base fee, as the checks of the block require.
    (hPrice : baseFeeOf env ≤ effectiveGasPrice (baseFeeOf env) tx)
    -- The transaction runs to `out`.
    (h : processTransaction env block included tx = .ok out) :
    -- The supply drops by at least the base fee of the gas used plus, from Cancun, the blob fee.
    out.state.supply + burnedFees env tx out.gasUsed ≤
      (State.TransactionState.ofBlock block).supply :=
  (processTransaction_supply hMin hPrice h).1

/-- From Glamsterdam, a transaction that runs lowers the supply by exactly its burned fees.

The gas limit must cover the least gas, and the price must cover the base fee.

The checks of the block ensure both. -/
theorem processTransaction_supply_of_glamsterdam {env : BlockEnvironment fork}
    {block : State.BlockState} {included : Included} {out : TransactionOutput}
    (hfork : .glamsterdam ≤ fork) (hMin : minimumGas fork included.sender tx ≤ tx.gas.toNat)
    (hPrice : baseFeeOf env ≤ effectiveGasPrice (baseFeeOf env) tx)
    (h : processTransaction env block included tx = .ok out) :
    out.state.supply + burnedFees env tx out.gasUsed =
      (State.TransactionState.ofBlock block).supply :=
  (processTransaction_supply hMin hPrice h).2 (.inl hfork)

/-- From Cancun, a transaction that ends with no created account lowers the supply by its fees. -/
theorem processTransaction_supply_of_dencun
    -- Take the block, what the inclusion check gives and the output of the transaction.
    {env : BlockEnvironment fork}
    {block : State.BlockState} {included : Included} {out : TransactionOutput}
    -- The fork is Cancun or later.
    (hfork : .dencun ≤ fork)
    -- The gas limit covers the least gas of the transaction, as the checks of the block require.
    (hMin : minimumGas fork included.sender tx ≤ tx.gas.toNat)
    -- The price per gas covers the base fee, as the checks of the block require.
    (hPrice : baseFeeOf env ≤ effectiveGasPrice (baseFeeOf env) tx)
    -- The transaction runs to `out`.
    (h : processTransaction env block included tx = .ok out)
    -- No creation of it may have passed its preparation, not even one that then reverted.
    (created : ∀ address, address ∉ out.state.createdAccounts) :
    -- The supply drops by exactly the burned fees.
    out.state.supply + burnedFees env tx out.gasUsed =
      (State.TransactionState.ofBlock block).supply :=
  (processTransaction_supply hMin hPrice h).2 (.inr ⟨hfork, created⟩)

end EthLib.Execution.Transactions
