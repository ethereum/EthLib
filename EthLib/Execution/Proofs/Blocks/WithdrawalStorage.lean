module

public import EthLib.Execution.Proofs.Blocks.EmptyStorage
public import EthLib.Execution.Proofs.Blocks.Withdrawal

/-!
# Proofs: storage after withdrawals

After the transactions, [EIP-4895] credits each withdrawal to its recipient.

From Paris, [EIP-7523] allows no empty account, so a payment that leaves one deletes it at once.

Its storage goes with it.

So a zero first payment to an empty account clears its storage; other payments keep it.

When no empty account holds storage, the withdrawals keep every storage word.

[EIP-4895]: https://eips.ethereum.org/EIPS/eip-4895#state-transition
[EIP-7523]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-7523.md#specification
-/

@[expose] public section

open EthLib.Base
open EthLib.Execution.State

namespace EthLib.Execution.Blocks

variable {fork : Fork} {tx mid : TransactionState}

/-- One withdrawal payment as an ether creation step. -/
private def pay (fork : Fork) (tx : TransactionState) (w : Withdrawal) :
    Except StateError TransactionState :=
  tx.createEther fork w.address (BitVec.ofNat 256 (w.amount.toNat * GWEI_TO_WEI))

/-- A paid recipient ends empty exactly when it started empty and received zero wei. -/
private theorem empty_after_pay {w : Withdrawal} (paid : pay fork tx w = .ok mid) :
    mid.getAccount w.address = EMPTY_ACCOUNT ↔
      tx.getAccount w.address = EMPTY_ACCOUNT ∧ w.amount = 0 := by
  unfold pay at paid
  obtain ⟨balance, nonce, code⟩ := TransactionState.getAccount_createEther paid w.address
  rw [ite_eq_left rfl, toNat_withdrawalWei] at balance
  constructor
  · intro empty
    refine ⟨getAccount_eq_empty_of_createEther paid w.address empty, ?_⟩
    rw [empty] at balance
    change 0 = _ + _ at balance
    have zero := (Nat.add_eq_zero_iff.mp balance.symm).2
    have nonzero : GWEI_TO_WEI ≠ 0 := by
      unfold GWEI_TO_WEI
      omega
    have amount : w.amount.toNat = 0 := (Nat.mul_eq_zero.mp zero).resolve_right nonzero
    exact UInt64.toNat_inj.mp amount
  · rintro ⟨empty, zero⟩
    rw [zero, UInt64.toNat_zero, Nat.zero_mul, Nat.add_zero] at balance
    rw [← empty]
    cases h : mid.getAccount w.address
    cases h' : tx.getAccount w.address
    simp only [h, h'] at balance nonce code
    simp only [Account.mk.injEq]
    exact ⟨nonce, BitVec.eq_of_toNat_eq balance, code⟩

/-- From Paris, a zero payment to an empty account clears its storage; other storage stays. -/
private theorem storage_after_pay {w : Withdrawal} (paid : pay fork tx w = .ok mid)
    (address : Address) (key : Bytes32) :
    mid.getStorage address key =
      if fork ≥ .paris ∧ w.address = address ∧ tx.getAccount address = EMPTY_ACCOUNT ∧
        w.amount = 0 then 0 else tx.getStorage address key := by
  unfold pay at paid
  rw [TransactionState.getStorage_modifyState paid]
  by_cases same : w.address = address
  · subst address
    by_cases hp : fork ≥ .paris
    · have pruned := TransactionState.accountExistsAndIsEmpty_modifyState hp paid
      have alive := TransactionState.accountExists_iff_getAccount_ne_empty pruned
      have absent : mid.getAccountOptional w.address = none ↔
          mid.getAccount w.address = EMPTY_ACCOUNT := by
        unfold TransactionState.accountExists at alive
        simpa using not_congr alive
      simp only [hp, true_and, absent, empty_after_pay paid]
    · have pre : fork < .paris := Nat.lt_of_not_le hp
      obtain ⟨account, made, _, _⟩ := TransactionState.modifyState_eq_ok paid
      simp [hp, TransactionState.getAccountOptional_modifyState pre made paid]
  · simp [same, Ne.symm same]

/-- The amount of the first withdrawal naming an address, if any. -/
private def firstAmount (ws : List Withdrawal) (a : Address) : Option UInt64 :=
  (ws.find? (·.address = a)).map (·.amount)

/-- Storage read after a sequence of withdrawals given the first payment amount. -/
private def storageAfterFirst (fork : Fork) (tx : TransactionState) (a : Address)
    (first : Option UInt64) (k : Bytes32) : U256 :=
  if fork ≥ .paris ∧ tx.getAccount a = EMPTY_ACCOUNT ∧ first = some 0 then 0
  else tx.getStorage a k

/-- After the payments, each storage word depends only on the first payment to its address. -/
private theorem storage_after_fold {ws : List Withdrawal}
    (done : ws.foldlM (pay fork) tx = .ok mid) (a : Address) (k : Bytes32) :
    mid.getStorage a k = storageAfterFirst fork tx a (firstAmount ws a) k := by
  induction ws generalizing tx with
  | nil =>
    cases done
    simp [firstAmount, storageAfterFirst]
  | cons w rest ih =>
    rw [List.foldlM_cons, bind_ok_iff] at done
    obtain ⟨next, paid, tail⟩ := done
    rw [ih tail]
    unfold storageAfterFirst
    rw [storage_after_pay paid]
    by_cases same : w.address = a
    · subst a
      simp only [firstAmount, List.find?_cons, decide_true, Option.map_some,
        Option.some.injEq, true_and, empty_after_pay paid]
      -- A later payment can clear the account only if this one has cleared it already.
      by_cases clear : fork ≥ .paris ∧ tx.getAccount w.address = EMPTY_ACCOUNT ∧ w.amount = 0
      · simp [clear]
      · rw [ite_eq_right clear]
        exact ite_eq_right fun h => clear ⟨h.1, h.2.1⟩
    · obtain ⟨_, _, _, unchanged⟩ := TransactionState.modifyState_eq_ok paid
      simp [same, firstAmount, unchanged a (Ne.symm same)]

variable {block after : BlockState} {ws : List Withdrawal}

/-- The first withdrawal naming an address determines every storage word at that address. -/
theorem getStorage_processWithdrawals
    -- The withdrawal list succeeds from `block`.
    (done : processWithdrawals fork block ws = .ok after)
    -- Any account address.
    (address : Address)
    -- Any storage slot.
    (key : Bytes32) :
    -- From Paris, a zero first payment to an empty or absent account clears it; else it stays.
    (TransactionState.ofBlock after).getStorage address key =
      if fork ≥ .paris ∧ (TransactionState.ofBlock block).getAccount address = EMPTY_ACCOUNT ∧
        (ws.find? (·.address = address)).map (·.amount) = some 0 then 0
      else (TransactionState.ofBlock block).getStorage address key := by
  unfold processWithdrawals at done
  obtain ⟨tx, folded, eq⟩ := bind_ok_iff.mp done
  cases eq
  exact (TransactionState.getStorage_incorporateTxIntoBlock tx address key).trans
    (storage_after_fold (fork := fork) (ws := ws) folded address key)

open EthLib.Execution.Transactions (EmptyAccountsHoldNoStorage Transaction)

/-- When no empty account holds storage, successful withdrawals keep every storage word. -/
theorem getStorage_processWithdrawals_of_emptyAccountsHoldNoStorage
    -- The withdrawal list succeeds from `block`.
    (done : processWithdrawals fork block ws = .ok after)
    -- Empty or absent accounts of `block` hold no nonzero storage word.
    (clean : EmptyAccountsHoldNoStorage block) :
    -- Every storage word keeps its value.
    (TransactionState.ofBlock after).getStorage = (TransactionState.ofBlock block).getStorage := by
  funext address key
  rw [getStorage_processWithdrawals done address key]
  split
  · rename_i cleared
    -- Only an empty account can lose its storage, and it held none.
    obtain ⟨-, empty, -⟩ := cleared
    refine (clean address ?_ key).symm
    unfold TransactionState.EmptyAt
    rw [empty]
    exact ⟨rfl, rfl, rfl⟩
  · rfl

/-! ## The withdrawal stage of a block -/

open EthLib.Execution.Evm (BlockEnvironment)

/-- When no empty account holds storage at the start, the withdrawal stage keeps every word. -/
theorem ApplyBodyRun.getStorage_withdrawn {config : ChainConfig} {env : BlockEnvironment fork}
    {payload : Block fork Transaction} {start : BlockState}
    -- A completed block body run without overrides.
    (run : ApplyBodyRun config env payload start {})
    -- Empty or absent accounts hold no nonzero storage word at the start of the block.
    (empty : EmptyAccountsHoldNoStorage start) :
    -- Every storage word keeps its value from after the transactions.
    (TransactionState.ofBlock run.withdrawn.blockState).getStorage =
      (TransactionState.ofBlock run.txs.body.blockState).getStorage := by
  by_cases shapella : .shapella ≤ fork
  · have paris : .paris ≤ fork := Nat.le_trans (by decide) shapella
    let inv := bodyInvariant_emptyAccountsHoldNoStorage paris
    -- The DAO transfer, the opening calls and each transaction keep the premise.
    have clean : EmptyAccountsHoldNoStorage run.txs.body.blockState := inv.applyTransactions
      (inv.startSystemCalls (inv.daoTransfer empty run.transferredOk) run.startedOk) run.txsOk
    -- The withdrawal stage runs the block withdrawals on the state after the transactions.
    obtain ⟨tx, paid, joined⟩ := run.withdrawnOk shapella
    obtain ⟨_, _, state⟩ := BodyState.joinCall_eq_ok joined
    have done : processWithdrawals fork run.txs.body.blockState (payload.withdrawals shapella) =
        .ok run.withdrawn.blockState := by
      rw [state, processWithdrawals, paid]
      rfl
    exact getStorage_processWithdrawals_of_emptyAccountsHoldNoStorage done clean
  · -- Before Shapella, no withdrawal runs.
    rw [run.withdrawnBefore shapella]
    rfl

end EthLib.Execution.Blocks
