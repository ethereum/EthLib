module

public import EthLib.Execution.Proofs.Blocks.BodyGas
public import EthLib.Execution.Proofs.Blocks.Replay

/-!
# Proofs: receipts after an EIP-7702 self-authorization nonce gap

A sender may sign authorizations in its own transaction, one per nonce after the transaction's.

A later transaction of that sender with a nonce they would use shows that they rolled back.

From Glamsterdam, a failure before the top-level frame rolls them back, by [EIP-2780][e2780].

A failure inside the frame keeps them, by [EIP-7702][e7702]; before Glamsterdam, one before aborts.

That failure charges all execution gas and returns the state gas reservoir of [EIP-8037][e8037].

[e2780]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-2780.md#runtime-gas-costs
[e7702]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-7702.md#behavior
[e8037]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-8037.md#gas-accounting-for-halts-and-reverts
-/

@[expose] public section

namespace EthLib.Execution.Blocks

open EthLib.Base EthLib.Execution EthLib.Execution.Blocks EthLib.Execution.Evm
open EthLib.Execution.State (BlockState TransactionState)
open EthLib.Execution.Transactions

variable {fork : Fork} {tx : Transaction} {sender : Address}

/-- Returning only the reservoir charges the execution cap or the gas limit, whichever is less. -/
private theorem gasUsed_reservoir {intrinsic : Nat} (hg : .glamsterdam ≤ fork)
    (hv : validateTransaction fork sender tx = .ok intrinsic) :
    gasUsed fork sender tx (allocateGas fork tx intrinsic).reservoir 0 =
      executionCapacity fork tx := by
  obtain ⟨rfl, hmin, -, -, -, limits⟩ := validateTransaction_ok hv
  have hp : .pectra ≤ fork := Nat.le_trans (by decide) hg
  have hcap := (limits hg).2
  have hi := intrinsicGas_le_minimumGas fork sender tx
  have hf := calldataFloor_le_minimumGas hp sender tx
  have zero (used : Nat) := Nat.eq_zero_of_le_zero (gasRefund_le_counter fork used 0)
  simp only [gasUsed, zero, Nat.sub_zero, executionCapacity, hp, hg, Bool.false_eq_true,
    ↓reduceIte]
  rw [allocateGas_reservoir hg (hi.trans hcap) (hi.trans hmin)]
  have := hf.trans hmin
  have := hf.trans hcap
  omega

/-- A call that leaves the sender short of its authorized nonce failed before its first frame. -/
private theorem processMessageCall_halts {Meter : Type} [GasMeter Meter] [LawfulGasMeter Meter]
    {chainId : Nat} {message : Message fork} {state : TransactionState} {substate : Substate}
    {auths : List Authorization} {paid : Std.ExtTreeSet Address} {output : CallOutput}
    {recipient : Address} {code : ByteArray}
    -- The message returns a call output rather than aborting the transaction.
    (h : processMessageCall (Meter := Meter) chainId message state substate auths paid =
      .ok output)
    -- The message calls a recipient rather than creating an account.
    (ht : message.target = some recipient)
    -- The sender's code is readable at the start of authorization processing.
    (hc : state.getCode (state.getAccount sender).codeHash = .ok code)
    -- The sender's code is empty or a delegation indicator.
    (hd : (code.size = 0 || isValidDelegation code) = true)
    -- The final nonce falls short of the nonce after all accepted authorizations.
    (short : (output.state.getAccount sender).nonce.toNat < (state.getAccount sender).nonce.toNat +
      (acceptedBy chainId sender (state.getAccount sender).nonce auths).length) :
    -- The fork is Glamsterdam or later, and the output fails with no logs.
    .glamsterdam ≤ fork ∧ output.error.isNone = false ∧ output.logs = #[] ∧
      -- The gas left and the reservoir add up to the starting reservoir, with no refund.
      output.gasLeft + output.reservoir = message.reservoir ∧ output.refund = 0 := by
  rw [processMessageCall_unfold] at h
  cases hf : prepareFirstFrame (Meter := Meter) chainId message state substate auths paid with
  | error err =>
    obtain ⟨e, read⟩ := err
    simp only [hf] at h
    split at h
    · cases h
    · rename_i noAbort
      cases h
      refine ⟨Nat.le_of_not_lt fun lt => ?_, rfl, rfl, Nat.zero_add _, rfl⟩
      exact noAbort (aborts_of_prepareFirstFrame_of_lt_glamsterdam lt ht hf)
  | ok first =>
    have reads := prepareFirstFrame_reads hf
    rw [ht] at reads
    obtain ⟨done, auth, -, same, -⟩ := reads
    have raised : (first.state.getAccount sender).nonce.toNat =
        (state.getAccount sender).nonce.toNat +
        (acceptedBy chainId sender (state.getAccount sender).nonce auths).length := by
      rw [same.getAccount_eq List.not_mem_nil, foldlM_applyAuthorization_authority auth hc hd]
      exact toNat_add_length_acceptedBy chainId sender (state.getAccount sender).nonce auths
    rw [hf, ht] at h
    obtain ⟨⟨evm, _⟩, ran, h⟩ := bind_ok_iff.mp h
    cases h
    rw [← raised] at short
    refine absurd short (Nat.not_lt.mpr (UInt64.le_iff_toNat_le.mp ?_))
    rw [state_ofFrame]
    exact nonce_le_processMessage ran sender

variable {env : BlockEnvironment fork} {block : BlockState} {used : BlockGas}

/-- A short sender nonce forces a preparation halt with either gas meter. -/
private theorem runTransaction_halts {Meter : Type} [GasMeter Meter] [LawfulGasMeter Meter]
    (check : CheckInclusionRun env.chainId env used (.ofBlock block) tx) {out : TransactionOutput}
    -- The transaction completes, including settlement and deletion.
    (h : runTransaction Meter env block check.result tx = .ok out)
    -- At least one authorization is present.
    (authorized : tx.authorizations ≠ [])
    -- The sender ends below the nonce that first-frame entry would commit.
    (bound : (out.state.getAccount check.sender).nonce.toNat ≤ tx.nonce.toNat +
      (acceptedBy env.chainId.toNat check.sender (UInt64.ofNat tx.nonce.toNat + 1)
        tx.authorizations).length) :
    -- The fork is Glamsterdam or later, and the halt fails without logs.
    .glamsterdam ≤ fork ∧ out.error.isNone = false ∧ out.logs = #[] ∧
      -- The charge is all the execution gas, without the reservoir.
      out.gasUsed = executionCapacity fork tx := by
  have hp : .pectra ≤ fork := Nat.le_of_not_lt fun lt =>
    authorized (authorizations_eq_nil (validateTransaction_type_since_le check.intrinsicGasOk) lt)
  obtain ⟨recipient, hto⟩ : ∃ a, tx.to = some a := by
    cases ht : tx.to with
    | none => exact (authorized (authorizations_eq_nil_of_to_eq_none ht)).elim
    | some a => exact ⟨a, rfl⟩
  rw [runTransaction_unfold] at h
  dsimp only [CheckInclusionRun.result] at h
  obtain ⟨target, ht, h⟩ := bind_ok_iff.mp h
  obtain ⟨bought, hb, h⟩ := bind_ok_iff.mp h
  obtain ⟨message, hm, h⟩ := bind_ok_iff.mp h
  obtain ⟨output, call, h⟩ := bind_ok_iff.mp h
  obtain ⟨⟨settled, gas⟩, hs, h⟩ := bind_ok_iff.mp h
  obtain ⟨deleted, hd, h⟩ := bind_ok_iff.mp h
  cases h
  dsimp only at bound ⊢
  have buy := mapError_ok_iff.mp hb
  have settle := mapError_ok_iff.mp hs
  have bump := (buyGas_sender rfl buy).2.2
  have guard : ((TransactionState.ofBlock block).getAccount check.sender).nonce ≠
      State.MAX_NONCE := checkInclusion_sender_nonce_ne (checkInclusion_eq_result check)
  have fresh : bought.createdAccounts = ∅ := by
    obtain ⟨mid, hmid, hfee⟩ := bind_ok_iff.mp buy
    rw [TransactionState.createdAccounts_modifyState hfee,
      TransactionState.createdAccounts_modifyState hmid]
    rfl
  have pos : 1 ≤ (bought.getAccount check.sender).nonce := by
    rw [bump]
    exact UInt64.pos_iff_ne_zero.mpr (State.nonce_add_one_ne_zero guard)
  obtain ⟨kept, unmarked, -⟩ := processMessageCall_keeps call
    (fun t he => (recipient_of_transactionMessage ht hm t he).symm) pos
    (by simp [fresh]) (by simp)
    (fun lt => (Nat.not_le.mpr (Nat.lt_of_lt_of_le lt (by decide)) hp).elim)
  have nonce := (settleGas_accounts settle check.sender).2.1
  rw [getAccount_deleteAccounts (mapError_ok_iff.mp hd) unmarked, nonce] at bound
  -- Buying gas keeps the code of the sender, so it may still authorize.
  have hc : bought.getCode (bought.getAccount check.sender).codeHash = .ok check.code := by
    obtain ⟨hash, -, codes⟩ := buyGas_keeps guard buy
    rw [hash, codes]
    exact check.codeOk
  obtain ⟨hg, failed, logs, left, refund⟩ := processMessageCall_halts call
    ((target_transactionMessage hm).1.trans hto) hc check.code_delegable (by
      -- Inclusion identifies the transaction word with the account nonce without truncation.
      rw [check.nonceOk, UInt64.ofNat_toNat] at bound
      rw [bump, State.nonce_add_one_toNat guard, Nat.add_right_comm]
      exact Nat.lt_succ_of_le bound)
  refine ⟨hg, failed, logs, ?_⟩
  rw [settleGas_gasUsed settle, left, refund]
  exact gasUsed_reservoir hg check.intrinsicGasOk

/-- A sender nonce in the self-authorization range at a later state halts the earlier one. -/
private theorem halts_of_nonce_gap {i : Nat} {before : BodyOutput fork} {stop : BlockState}
    (run : ApplyTransactionRun env i before tx {})
    -- The earlier transaction recovers to this sender.
    (hs : recoverSender fork tx = .ok sender)
    -- Every intervening transaction preserves nonce lower bounds.
    (kept : KeepsNonces fork run.body.blockState stop)
    -- The sender nonce at the later state lies within the self-authorization range.
    (gap : ((TransactionState.ofBlock stop).getAccount sender).nonce.toNat ≤ tx.nonce.toNat +
      (acceptedBy env.chainId.toNat sender (UInt64.ofNat tx.nonce.toNat + 1)
        tx.authorizations).length) :
    -- The earlier transaction fails without logs.
    .glamsterdam ≤ fork ∧ run.out.error.isNone = false ∧ run.out.logs = #[] ∧
      -- Its gas charge exhausts the execution capacity.
      run.out.gasUsed = executionCapacity fork tx := by
  obtain ⟨check, resultEq⟩ := checkInclusion_steps run.includedOk
  obtain rfl : sender = check.sender := Except.ok.inj (hs.symm.trans check.senderOk)
  have above := processTransaction_sender_nonceAbove run.includedOk run.outOk
  have executed : processTransaction env before.block run.included tx = .ok run.out := run.outOk
  rw [resultEq] at above executed
  have bound : (run.out.state.getAccount check.sender).nonce.toNat ≤ tx.nonce.toNat +
      (acceptedBy env.chainId.toNat check.sender (UInt64.ofNat tx.nonce.toNat + 1)
        tx.authorizations).length := by
    refine Nat.le_of_not_lt fun lt => Nat.not_lt.mpr gap (kept check.sender _ ?_).1
    rw [BodyState.getAccount_joinCall run.bodyOk]
    exact ⟨lt, above.2⟩
  have authorized : tx.authorizations ≠ [] := by
    intro empty
    rw [empty, acceptedBy, List.length_nil, Nat.add_zero] at bound
    exact Nat.not_le.mpr above.1 bound
  rw [processTransaction_unfold] at executed
  split at executed <;> exact runTransaction_halts check executed authorized bound

variable {body : BodyState} {txs : List Transaction} {output : BodyOutput fork}

/-- The run of the transaction at an index, with the nonces and receipts that the rest keep. -/
private theorem runAt {i : Nat}
    -- The full list runs successfully.
    (h : applyTransactions env body txs = .ok output)
    -- The transaction at index `i` is `tx`.
    (hi : txs[i]? = some tx) :
    -- The selected run starts after exactly the first `i` transactions.
    ∃ before, ∃ run : ApplyTransactionRun env i before tx {},
      applyTransactions env body (txs.take i) = .ok before ∧
      -- One receipt precedes the run for each earlier transaction.
      before.receipts.length = i ∧
      -- The later transactions keep every nonce lower bound.
      KeepsNonces fork run.body.blockState output.block ∧
      -- The receipts up to the selected one begin the final list.
      List.IsPrefix run.result.receipts output.receipts := by
  obtain ⟨lt, get⟩ := List.getElem?_eq_some_iff.mp hi
  obtain ⟨before, after, start, step, kept, receipts⟩ := (applyTransactions_steps
    (fun a b => KeepsNonces fork a.block b.block ∧ List.IsPrefix a.receipts b.receipts)
    (fun _ => ⟨.refl _ _, List.prefix_refl _⟩)
    (fun ab bc => ⟨ab.1.trans bc.1, ab.2.trans bc.2⟩)
    (fun one => by
      obtain ⟨_, _, hr⟩ := applyTransaction_receipts one
      exact ⟨applyTransaction_keepsNonces one, by rw [hr]; exact List.prefix_append _ _⟩)
    h).2 i lt
  rw [get] at step
  obtain ⟨run, rfl⟩ := applyTransaction_steps step
  refine ⟨before, run, start, ?_, kept, receipts⟩
  rw [applyTransactions_receipts_length start, List.length_take, Nat.min_eq_left lt.le]

/-- A later nonce in the self-authorization range forces a failed receipt at full execution gas. -/
private theorem selfAuthorization_nonce_gap {chain : BlockChain}
    {block : Block fork Transaction}
    {checkSeal : Bool} {result : BodyResult fork}
    -- The block passes the transition with no observer.
    (h : stateTransitionWith .none chain block checkSeal = .ok result)
    -- The transactions occupy two distinct positions in order.
    {i j : Nat} {later : Transaction} (lt : i < j)
    -- Both lookups succeed in the block.
    (hi : block.transactions[i]? = some tx) (hj : block.transactions[j]? = some later)
    -- Both signatures identify the same sender.
    (hs : recoverSender fork tx = .ok sender) (hs' : recoverSender fork later = .ok sender)
    -- The earlier transaction's self-authorizations would raise the sender above the later nonce.
    (gap : later.nonce.toNat < tx.nonce.toNat + 1 +
      (acceptedBy chain.config.chainId.toNat sender (UInt64.ofNat tx.nonce.toNat + 1)
        tx.authorizations).length) :
    -- The preceding receipt gives the cumulative gas before this transaction, or zero at index 0.
    let prior := ((result.output.receipts.take i).map (·.2.cumulativeGasUsed)).getLast?.getD 0
    -- The fork is Glamsterdam or later, and receipt `i` fails with no logs at full execution gas.
    .glamsterdam ≤ fork ∧ ∃ hb : .byzantium ≤ fork,
      result.output.receipts[i]? = some (tx.type,
        makeReceipt (.status hb false) (prior + executionCapacity fork tx) []) := by
  replace gap : later.nonce.toNat ≤ tx.nonce.toNat +
      (acceptedBy chain.config.chainId.toNat sender (UInt64.ofNat tx.nonce.toNat + 1)
        tx.authorizations).length := by omega
  obtain ⟨-, -, ran, -⟩ := stateTransitionWith_eq_ok.mp h
  obtain ⟨_, -, applied, -⟩ := runBody_eq_ok.mp ran
  obtain ⟨_, _, final, -, -, allTxs, receipts⟩ := applyBody_receipts applied
  obtain ⟨stop, second, earlier, -, -, tail⟩ := runAt allTxs hj
  obtain ⟨check, -⟩ := checkInclusion_steps second.includedOk
  have nonce := check.nonceOk
  rw [show check.sender = sender from Except.ok.inj (check.senderOk.symm.trans hs')] at nonce
  rw [nonce] at gap
  obtain ⟨before, first, start, len, kept, middle⟩ := runAt earlier
    (by rw [List.getElem?_take_of_lt lt, hi])
  obtain ⟨hg, failed, logs, gas⟩ := halts_of_nonce_gap first hs kept gap
  have cumulative := applyTransactions_last_cumulativeGasUsed start
  have hb : .byzantium ≤ fork := Nat.le_trans (by decide) hg
  have rest : List.IsPrefix stop.receipts final.receipts := (List.prefix_append _ _).trans tail
  obtain ⟨suffix, joined⟩ := middle.trans rest
  dsimp only
  refine ⟨hg, hb, ?_⟩
  rw [receipts, ← joined]
  simp only [List.append_assoc, List.singleton_append]
  rw [first.outcomeOk hb, failed, gas, logs, ← len, List.take_left, cumulative,
    List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero]

/-- A later sender nonce inside a self-authorization range requires Glamsterdam or later. -/
theorem glamsterdam_le_of_selfAuthorization_nonce_gap {chain : BlockChain}
    {block : Block fork Transaction} {checkSeal : Bool} {result : BodyResult fork}
    -- The block passes the transition with no observer.
    (h : stateTransitionWith .none chain block checkSeal = .ok result)
    -- The transactions occupy two distinct positions in order.
    {i j : Nat} {later : Transaction} (lt : i < j)
    -- Both lookups succeed in the block.
    (hi : block.transactions[i]? = some tx) (hj : block.transactions[j]? = some later)
    -- Both signatures identify the same sender.
    (hs : recoverSender fork tx = .ok sender) (hs' : recoverSender fork later = .ok sender)
    -- The earlier transaction's self-authorizations would raise the sender above the later nonce.
    (gap : later.nonce.toNat < tx.nonce.toNat + 1 +
      (acceptedBy chain.config.chainId.toNat sender (UInt64.ofNat tx.nonce.toNat + 1)
        tx.authorizations).length) :
    -- Only Glamsterdam or later permits the self-authorizations to roll back.
    .glamsterdam ≤ fork :=
  (selfAuthorization_nonce_gap h lt hi hj hs hs' gap).1

/-- A later sender nonce inside an earlier self-authorization range forces a failed receipt. -/
theorem receipt_of_selfAuthorization_nonce_gap {chain : BlockChain}
    {block : Block fork Transaction} {checkSeal : Bool} {result : BodyResult fork}
    -- The block passes the transition with no observer.
    (h : stateTransitionWith .none chain block checkSeal = .ok result)
    -- The transactions occupy two distinct positions in order.
    {i j : Nat} {later : Transaction} (lt : i < j)
    -- Both lookups succeed in the block.
    (hi : block.transactions[i]? = some tx) (hj : block.transactions[j]? = some later)
    -- Both signatures identify the same sender.
    (hs : recoverSender fork tx = .ok sender) (hs' : recoverSender fork later = .ok sender)
    -- The earlier transaction's self-authorizations would raise the sender above the later nonce.
    (gap : later.nonce.toNat < tx.nonce.toNat + 1 +
      (acceptedBy chain.config.chainId.toNat sender (UInt64.ofNat tx.nonce.toNat + 1)
        tx.authorizations).length) :
    -- The preceding receipt gives the cumulative gas before this transaction, or zero at index 0.
    let prior := ((result.output.receipts.take i).map (·.2.cumulativeGasUsed)).getLast?.getD 0
    -- The receipt at index `i` is a failed status receipt with no logs at full execution gas.
    ∃ hb : .byzantium ≤ fork,
      result.output.receipts[i]? = some (tx.type,
        makeReceipt (.status hb false) (prior + executionCapacity fork tx) []) :=
  (selfAuthorization_nonce_gap h lt hi hj hs hs' gap).2

end EthLib.Execution.Blocks
