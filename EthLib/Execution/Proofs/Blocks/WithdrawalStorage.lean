module

public import EthLib.Execution.Proofs.Blocks.EmptyStorage
public import EthLib.Execution.Proofs.Blocks.Transition
public import EthLib.Execution.Proofs.Blocks.Withdrawal
public import EthLib.Execution.Proofs.State.Rebuild

/-!
# Proofs: storage after withdrawals

After the transactions, [EIP-4895] credits each withdrawal to its recipient.

The first payment to an address determines which storage words survive.

When empty accounts hold no storage, every order of withdrawals preserves all storage reads.

[EIP-4895]: https://eips.ethereum.org/EIPS/eip-4895#specification
-/

@[expose] public section

open EthLib.Base
open EthLib.Execution.Blocks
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

/-- From Paris, a zero payment to an empty account deletes it and clears its storage. -/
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

/-- Folding withdrawal payments depends on storage only through each first payment. -/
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
    -- From Paris, a zero first payment to an empty account clears the slot; otherwise it stays.
    (TransactionState.ofBlock after).getStorage address key =
      if fork ≥ .paris ∧ (TransactionState.ofBlock block).getAccount address = EMPTY_ACCOUNT ∧
        (ws.find? (·.address = address)).map (·.amount) = some 0 then 0
      else (TransactionState.ofBlock block).getStorage address key := by
  unfold processWithdrawals at done
  obtain ⟨tx, folded, eq⟩ := bind_ok_iff.mp done
  cases eq
  exact (TransactionState.getStorage_incorporateTxIntoBlock tx address key).trans
    (storage_after_fold (fork := fork) (ws := ws) folded address key)

/-- An address has no first withdrawal exactly when no withdrawal names it. -/
private theorem find?_eq_none_iff_not_mem {a : Address} :
    ws.find? (·.address = a) = none ↔ a ∉ ws.map (·.address) := by
  simp [List.find?_eq_none, List.mem_map]

/-- A permutation satisfies a predicate on first amounts iff each recipient has a witness. -/
private theorem exists_perm_firstAmount_iff (p : Address → Option UInt64 → Prop) :
    (∃ order, ws.Perm order ∧ ∀ a, p a (firstAmount order a)) ↔
      ∀ a, if a ∈ ws.map (·.address) then
        ∃ w ∈ ws, w.address = a ∧ p a (some w.amount)
      else p a none := by
  classical
  constructor
  · rintro ⟨order, perm, good⟩ a
    have first := good a
    unfold firstAmount at first
    cases found : order.find? (·.address = a) with
    | none =>
      have absent : a ∉ ws.map (·.address) :=
        fun h => find?_eq_none_iff_not_mem.mp found ((perm.map _).mem_iff.mp h)
      rw [ite_eq_right absent]
      simpa only [found, Option.map_none] using first
    | some w =>
      have mem := perm.mem_iff.mpr (List.mem_of_find?_eq_some found)
      have address : w.address = a := by simpa using List.find?_some found
      rw [ite_eq_left (List.mem_map.mpr ⟨w, mem, address⟩)]
      exact ⟨w, mem, address, by simpa only [found, Option.map_some] using first⟩
  · intro good
    let keep := fun w : Withdrawal => decide (p w.address (some w.amount))
    let front := ws.filter keep
    let back := ws.filter (fun w => !keep w)
    have perm : ws.Perm (front ++ back) := (List.filter_append_perm keep ws).symm
    refine ⟨front ++ back, perm, fun a => ?_⟩
    by_cases named : a ∈ ws.map (·.address)
    · specialize good a
      rw [ite_eq_left named] at good
      obtain ⟨w, mem, address, ok⟩ := good
      have atFront : w ∈ front :=
        List.mem_filter.mpr ⟨mem, decide_eq_true (address.symm ▸ ok)⟩
      cases found : front.find? (·.address = a) with
      | none =>
        exact False.elim
          (find?_eq_none_iff_not_mem.mp found (List.mem_map.mpr ⟨w, atFront, address⟩))
      | some x =>
        have accept : p x.address (some x.amount) :=
          of_decide_eq_true (List.mem_filter.mp (List.mem_of_find?_eq_some found)).2
        have target : x.address = a := by simpa using List.find?_some found
        rw [target] at accept
        simpa only [firstAmount, List.find?_append, found, Option.some_or, Option.map_some]
          using accept
    · have absent : a ∉ (front ++ back).map (·.address) :=
        fun h => named ((perm.map _).mem_iff.mpr h)
      simpa only [firstAmount, find?_eq_none_iff_not_mem.mpr absent, Option.map_none,
        ite_eq_right named] using good a

/-- Characterizes which storage maps a permutation of a withdrawal list can produce. -/
theorem exists_getStorage_processWithdrawals_of_perm_iff
    -- One order of the withdrawal list succeeds from `block`.
    (done : processWithdrawals fork block ws = .ok after)
    -- Candidate storage map after running a permutation of the withdrawals.
    (target : Address → Bytes32 → U256) :
    -- Left: some permutation succeeds and yields `target`.
    (∃ order final, ws.Perm order ∧ processWithdrawals fork block order = .ok final ∧
      (TransactionState.ofBlock final).getStorage = target) ↔
    -- Right: each recipient has one withdrawal whose first-payment effect equals `target`.
    ∀ address, if address ∈ ws.map (·.address) then
      ∃ w ∈ ws, w.address = address ∧
        (fun key =>
          if fork ≥ .paris ∧ (TransactionState.ofBlock block).getAccount address = EMPTY_ACCOUNT ∧
            w.amount = 0 then 0
          else (TransactionState.ofBlock block).getStorage address key) = target address
    else (TransactionState.ofBlock block).getStorage address = target address := by
  have h := exists_perm_firstAmount_iff (ws := ws) (fun a x =>
    storageAfterFirst fork (TransactionState.ofBlock block) a x = target a)
  constructor
  · rintro ⟨order, final, perm, ran, eq⟩ address
    have h1 := h.mp ⟨order, perm, fun a => by
      funext k
      rw [← eq, getStorage_processWithdrawals ran a k]
      rfl⟩ address
    by_cases hmem : address ∈ ws.map (·.address)
    · rw [ite_eq_left hmem] at h1 ⊢
      obtain ⟨w, mem, addr, eqw⟩ := h1
      refine ⟨w, mem, addr, ?_⟩
      funext k
      simpa [storageAfterFirst] using congrFun eqw k
    · rw [ite_eq_right hmem] at h1 ⊢
      funext k
      simpa [storageAfterFirst] using congrFun h1 k
  · intro good
    obtain ⟨order, perm, chosen⟩ := h.mpr fun address => by
      have hg := good address
      by_cases hmem : address ∈ ws.map (·.address)
      · rw [ite_eq_left hmem] at hg ⊢
        obtain ⟨w, mem, addr, eqw⟩ := hg
        refine ⟨w, mem, addr, ?_⟩
        funext k
        simpa [storageAfterFirst] using congrFun eqw k
      · rw [ite_eq_right hmem] at hg ⊢
        funext k
        simpa [storageAfterFirst] using congrFun hg k
    obtain ⟨final, ran⟩ := (processWithdrawals_isOk_iff_of_perm perm).mp ⟨after, done⟩
    refine ⟨order, final, perm, ran, ?_⟩
    funext address key
    exact (getStorage_processWithdrawals ran address key).trans (congrFun (chosen address) key)

/-- Every order preserves storage iff no empty zero recipient holds nonzero storage from Paris. -/
theorem getStorage_processWithdrawals_of_perm_iff
    -- One order of the withdrawal list succeeds from `block`.
    (done : processWithdrawals fork block ws = .ok after) :
    -- Left: every successful permutation preserves all storage words.
    (∀ order final, ws.Perm order → processWithdrawals fork block order = .ok final →
      (TransactionState.ofBlock final).getStorage = (TransactionState.ofBlock block).getStorage) ↔
    -- Right: from Paris, every empty recipient of a zero withdrawal already reads zero everywhere.
    ∀ w ∈ ws, fork ≥ .paris → w.amount = 0 →
      (TransactionState.ofBlock block).getAccount w.address = EMPTY_ACCOUNT →
      ∀ key, (TransactionState.ofBlock block).getStorage w.address key = 0 := by
  constructor
  · intro always w mem paris zero empty key
    -- Any single withdrawal can be moved to the front.
    have perm := List.perm_cons_erase mem
    obtain ⟨final, ran⟩ := (processWithdrawals_isOk_iff_of_perm perm).mp ⟨after, done⟩
    have h := congrFun (congrFun (always _ _ perm ran) w.address) key
    rw [getStorage_processWithdrawals ran w.address key] at h
    simpa [paris, zero, empty] using h.symm
  · intro clean order final perm ran
    funext address key
    rw [getStorage_processWithdrawals ran address key]
    split
    · rename_i clear
      obtain ⟨paris, empty, first⟩ := clear
      cases found : order.find? (·.address = address) with
      | none => simp [found] at first
      | some w =>
        have mem := perm.mem_iff.mpr (List.mem_of_find?_eq_some found)
        have addr : w.address = address := by simpa using List.find?_some found
        have zero : w.amount = 0 := by simpa [found] using first
        subst address
        exact (clean w mem paris zero empty key).symm
    · rfl

/-- On a rebuildable block, every permutation of a successful withdrawal list preserves storage. -/
theorem getStorage_processWithdrawals_of_rebuildable
    -- The withdrawal list succeeds from `block`.
    (done : processWithdrawals fork block ws = .ok after)
    -- Empty or absent accounts in `block` hold no nonzero storage.
    (ready : Rebuildable block)
    -- Any permutation of the withdrawal list.
    {order : List Withdrawal} (perm : ws.Perm order)
    -- The permuted list succeeds with `final`.
    {final : BlockState} (ran : processWithdrawals fork block order = .ok final) :
    -- Every storage word keeps its value.
    (TransactionState.ofBlock final).getStorage = (TransactionState.ofBlock block).getStorage :=
  (getStorage_processWithdrawals_of_perm_iff done).mpr (fun w _ _ _ empty =>
    ready.storage w.address (by rw [empty]; rfl) (by rw [empty]; rfl)) order final perm ran

/-! ## The withdrawal stage of a block -/

open EthLib.Execution.Evm (BlockEnvironment)
open EthLib.Execution.Transactions (EmptyAccountsHoldNoStorage Transaction)

namespace ApplyBodyRun

variable {config : ChainConfig} {env : BlockEnvironment fork}
  {payload : Block fork Transaction} {start : BlockState} {overrides : BodyOverrides}

/-- The withdrawal stage of a block body runs the block withdrawals after the transactions. -/
theorem processWithdrawals_eq_ok
    -- A completed block body run.
    (run : ApplyBodyRun config env payload start overrides)
    -- The block is at Shapella or later.
    (shapella : .shapella ≤ fork) :
    -- Running the block withdrawals succeeds with the post-withdrawal block state.
    processWithdrawals fork run.txs.body.blockState (payload.withdrawals shapella) =
      .ok run.withdrawn.blockState := by
  obtain ⟨tx, paid, joined⟩ := run.withdrawnOk shapella
  obtain ⟨_, _, state⟩ := BodyState.joinCall_eq_ok joined
  rw [state, processWithdrawals, paid]
  rfl

/-- Characterizes when the withdrawal stage of a block body preserves storage at one address. -/
theorem getStorage_withdrawn_iff
    -- A completed block body run.
    (run : ApplyBodyRun config env payload start overrides)
    -- The block is at Shapella or later.
    (shapella : .shapella ≤ fork)
    -- Any account address.
    (address : Address) :
    -- Left: every storage word at `address` survives the withdrawal stage.
    (TransactionState.ofBlock run.withdrawn.blockState).getStorage address =
      (TransactionState.ofBlock run.txs.body.blockState).getStorage address ↔
    -- Right: if the first withdrawal to an empty account is zero, every slot was already zero.
    (TransactionState.ofBlock run.txs.body.blockState).getAccount address = EMPTY_ACCOUNT →
      ((payload.withdrawals shapella).find? (·.address = address)).map (·.amount) = some 0 →
      ∀ key, (TransactionState.ofBlock run.txs.body.blockState).getStorage address key = 0 := by
  have paris : .paris ≤ fork := Nat.le_trans (by decide) shapella
  rw [funext_iff]
  constructor
  · intro preserved empty zero key
    have h := preserved key
    rw [getStorage_processWithdrawals (processWithdrawals_eq_ok run shapella) address key] at h
    simpa only [paris, empty, zero, and_self, ite_true] using h.symm
  · intro clean key
    rw [getStorage_processWithdrawals (processWithdrawals_eq_ok run shapella) address key]
    split
    · rename_i cleared
      exact (clean cleared.2.1 cleared.2.2 key).symm
    · rfl

/-- With empty accounts holding no storage, every order of block withdrawals preserves storage. -/
theorem getStorage_withdrawn_of_perm
    -- A completed block body run without overrides.
    (run : ApplyBodyRun config env payload start {})
    -- The block is at Shapella or later.
    (shapella : .shapella ≤ fork)
    -- Empty or absent accounts hold no nonzero storage at the start of the block.
    (empty : EmptyAccountsHoldNoStorage start)
    -- Any permutation of the block withdrawals.
    {order : List Withdrawal} (perm : (payload.withdrawals shapella).Perm order)
    -- The permuted withdrawals succeed with `final`.
    {final : BlockState}
    -- The permuted withdrawal run finishes with `final`.
    (ran : processWithdrawals fork run.txs.body.blockState order = .ok final) :
    -- Every storage word keeps its post-transaction value.
    (TransactionState.ofBlock final).getStorage =
      (TransactionState.ofBlock run.txs.body.blockState).getStorage := by
  have paris : .paris ≤ fork := Nat.le_trans (by decide) shapella
  let inv := bodyInvariant_emptyAccountsHoldNoStorage paris
  -- The DAO transfer, the opening calls and each transaction preserve the premise.
  have clean : EmptyAccountsHoldNoStorage run.txs.body.blockState := inv.applyTransactions
    (inv.startSystemCalls (inv.daoTransfer empty run.transferredOk) run.startedOk) run.txsOk
  have paid := processWithdrawals_eq_ok run shapella
  exact (getStorage_processWithdrawals_of_perm_iff paid).mpr (fun w _ _ _ isEmpty =>
    clean w.address (by
      unfold TransactionState.EmptyAt
      rw [isEmpty]
      exact ⟨rfl, rfl, rfl⟩)) order final perm ran

/-- With empty accounts holding no storage, the withdrawal stage preserves every storage word. -/
theorem getStorage_withdrawn
    -- A completed block body run without overrides.
    (run : ApplyBodyRun config env payload start {})
    -- The block is at Shapella or later.
    (shapella : .shapella ≤ fork)
    -- Empty or absent accounts hold no nonzero storage at the start of the block.
    (empty : EmptyAccountsHoldNoStorage start) :
    -- Every storage word keeps its post-transaction value.
    (TransactionState.ofBlock run.withdrawn.blockState).getStorage =
      (TransactionState.ofBlock run.txs.body.blockState).getStorage :=
  getStorage_withdrawn_of_perm run shapella empty (List.Perm.refl _)
    (processWithdrawals_eq_ok run shapella)

end ApplyBodyRun

end EthLib.Execution.Blocks
