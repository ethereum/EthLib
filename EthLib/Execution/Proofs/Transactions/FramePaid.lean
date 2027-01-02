module

public import EthLib.Execution.Proofs.Transactions.FrameSteps

/-!
# Proofs: the state at the end of a frame transaction

Once the frames have run, the payer gets the rest of the escrow and the coinbase gets the tip.

Nothing else changes the state.

From Hegotá, SENDALL marks no account for deletion, even in a frame transaction.

The two credits change only the balances of the payer and the coinbase.
-/

@[expose] public section

namespace EthLib.Execution.Transactions

open EthLib.Base
open EthLib.Execution.Evm
open EthLib.Execution.FrameTransactions
open EthLib.Execution.State
open EthLib.Execution.State.TransactionState (SameOutside)

variable {fork : Fork} {blockEnv : BlockEnvironment fork} {env : FrameTxEnv} {gasPrice : Nat}
  {precompiles : Address → Option Address}

/-! ## The transaction -/

variable {validation : FrameValidation} {fees : FrameFees} {baseFee blobBaseFee : Nat}

variable (fork blockEnv env baseFee blobBaseFee) in
/-- The two credits of the fees of a frame transaction with output `out`, from `state` to `paid`.

The payer `payer` gets the rest of the escrow, then the coinbase gets the tip. -/
def FramePaid (out : FrameTxOutput) (payer : Address) (state paid : TransactionState) : Prop :=
  ∃ mid, state.createEther fork payer (BitVec.ofNat 256 (frameDisbursement env.tx env.maxCost
      out.settlement.gasUsed baseFee blobBaseFee).payerRefund) = .ok mid ∧
    mid.createEther fork blockEnv.coinbase (BitVec.ofNat 256 (frameDisbursement env.tx env.maxCost
      out.settlement.gasUsed baseFee blobBaseFee).priorityFee) = .ok paid

/-- The two credits change only the payer and the coinbase, and only their balances.

They keep the created accounts. -/
theorem FramePaid.facts {out : FrameTxOutput} {payer : Address} {state paid : TransactionState}
    (h : FramePaid fork blockEnv env baseFee blobBaseFee out payer state paid) :
    SameOutside [payer, blockEnv.coinbase] state paid ∧
      (∀ address, (paid.getAccount address).nonce = (state.getAccount address).nonce ∧
        (paid.getAccount address).codeHash = (state.getAccount address).codeHash) ∧
      paid.createdAccounts = state.createdAccounts := by
  obtain ⟨mid, hmid, hpaid⟩ := h
  refine ⟨((TransactionState.sameOutside_createEther hmid).trans
    (TransactionState.sameOutside_createEther hpaid)).mono (by simp), fun address => ?_, ?_⟩
  · -- A credit changes only a balance.
    obtain ⟨-, n1, c1⟩ := TransactionState.getAccount_createEther hmid address
    obtain ⟨-, n2, c2⟩ := TransactionState.getAccount_createEther hpaid address
    exact ⟨n2.trans n1, c2.trans c1⟩
  · rw [TransactionState.createdAccounts_modifyState hpaid,
      TransactionState.createdAccounts_modifyState hmid]

/-- The credits preserve code and all storage at an address with a nonempty code hash. -/
theorem FramePaid.code_storage {out : FrameTxOutput} {payer : Address}
    {state paid : TransactionState} {address : Address}
    (h : FramePaid fork blockEnv env baseFee blobBaseFee out payer state paid)
    (code : (state.getAccount address).codeHash ≠ EMPTY_CODE_HASH) :
    paid.getAccountCode address = state.getAccountCode address ∧
      ∀ slot, paid.getStorage address slot = state.getStorage address slot := by
  -- Even a credit to this very account cannot empty it and wipe its storage.
  have keep {s t : TransactionState} {who : Address} {amount : U256}
      (credit : s.createEther fork who amount = .ok t)
      (ne : (s.getAccount address).codeHash ≠ EMPTY_CODE_HASH) (slot : Bytes32) :
      t.getStorage address slot = s.getStorage address slot := by
    rw [TransactionState.getStorage_modifyState credit]
    refine ite_eq_right ?_
    rintro ⟨rfl, gone⟩
    apply ne
    rw [← (TransactionState.getAccount_createEther credit _).2.2,
      TransactionState.getAccount, gone]
    rfl
  have hash := (h.facts.2.1 address).2
  obtain ⟨mid, refund, tip⟩ := h
  constructor
  · rw [TransactionState.getAccountCode, hash, TransactionState.getCode_modifyState tip,
      TransactionState.getCode_modifyState refund]
    rfl
  · intro slot
    have same := (TransactionState.getAccount_createEther refund address).2.2
    rw [keep tip (same ▸ code : (mid.getAccount address).codeHash ≠ EMPTY_CODE_HASH),
      keep refund code]

/-- The two credits add the refund to the payer and the tip to the coinbase in wei.

When the payer is the coinbase, its account gets both credits.

It assumes that the escrow fits in a 256-bit word. -/
theorem FramePaid.balance {out : FrameTxOutput} {payer : Address} {state paid : TransactionState}
    (h : FramePaid fork blockEnv env baseFee blobBaseFee out payer state paid)
    (hcap : env.maxCost < 2 ^ 256) (address : Address) :
    let split := frameDisbursement env.tx env.maxCost out.settlement.gasUsed baseFee blobBaseFee
    (paid.getAccount address).balance.toNat = (state.getAccount address).balance.toNat +
      (if payer = address then split.payerRefund else 0) +
      (if blockEnv.coinbase = address then split.priorityFee else 0) := by
  obtain ⟨mid, hmid, hpaid⟩ := h
  have hrefund :
      (frameDisbursement env.tx env.maxCost out.settlement.gasUsed baseFee
        blobBaseFee).payerRefund < 2 ^ 256 := by
    simp only [frameDisbursement]
    omega
  have htip :
      (frameDisbursement env.tx env.maxCost out.settlement.gasUsed baseFee
        blobBaseFee).priorityFee < 2 ^ 256 := by
    simp only [frameDisbursement]
    omega
  have refund := (TransactionState.getAccount_createEther hmid address).1
  have tip := (TransactionState.getAccount_createEther hpaid address).1
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hrefund] at refund
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt htip] at tip
  dsimp only
  rw [tip, refund]

/-- Settlement pays the fees and returns the receipts of the same run. -/
theorem processFrameTransaction_run_receipts {state : TransactionState} {out : FrameTxOutput}
    -- The transaction reaches settlement and pays both credits.
    (h : processFrameTransaction fork blockEnv validation env fees baseFee blobBaseFee state
      precompiles = .ok out) :
    -- The frames finish in this run.
    ∃ run : FrameRun,
      Transactions.runFrames fork blockEnv env fees.gasPrice precompiles env.tx.frames 0
          (.start env.tx state) = .ok run ∧
      -- The output records the receipts of these frames.
      out.receipts = run.receipts ∧
      -- The frames chose the recorded payer.
      run.st.payer = some out.payer ∧
      -- The two credits lead from this run to the settled state.
      FramePaid fork blockEnv env baseFee blobBaseFee out out.payer run.state out.state := by
  unfold processFrameTransaction at h
  obtain ⟨run, hrun, h⟩ := bind_ok_iff.mp h
  split at h
  · rename_i payer hpayer
    obtain ⟨mid, hmid, h⟩ := bind_ok_iff.mp h
    obtain ⟨paid, hpaid, h⟩ := bind_ok_iff.mp h
    cases h
    exact ⟨run, hrun, rfl, hpayer, ⟨mid, mapError_ok_iff.mp hmid, mapError_ok_iff.mp hpaid⟩⟩
  · cases h

/-- A settled frame transaction runs its frames and then credits the payer and coinbase. -/
theorem processFrameTransaction_eq_ok {state : TransactionState} {out : FrameTxOutput}
    -- The transaction reaches settlement and pays both credits.
    (h : processFrameTransaction fork blockEnv validation env fees baseFee blobBaseFee state
      precompiles = .ok out) :
    -- The frames finish in this run.
    ∃ run : FrameRun,
      Transactions.runFrames fork blockEnv env fees.gasPrice precompiles env.tx.frames 0
          (.start env.tx state) = .ok run ∧
      -- The frames chose the recorded payer.
      run.st.payer = some out.payer ∧
      -- The two credits lead from this run to the settled state.
      FramePaid fork blockEnv env baseFee blobBaseFee out out.payer run.state out.state := by
  obtain ⟨run, ran, -, payer, paid⟩ := processFrameTransaction_run_receipts h
  exact ⟨run, ran, payer, paid⟩

/-- A frame transaction that runs credits its payer and the coinbase.

Each final balance is the balance after the frames plus the applicable credits in wei.

It assumes that the escrow fits in a 256-bit word. -/
theorem processFrameTransaction_feeBalances {state : TransactionState} {out : FrameTxOutput}
    (h : processFrameTransaction fork blockEnv validation env fees baseFee blobBaseFee state
      precompiles = .ok out) (hcap : env.maxCost < 2 ^ 256) :
    ∃ run : FrameRun,
      Transactions.runFrames fork blockEnv env fees.gasPrice precompiles env.tx.frames 0
        (.start env.tx state) = .ok run ∧
      run.st.payer = some out.payer ∧
      ∀ address,
        let split := frameDisbursement env.tx env.maxCost out.settlement.gasUsed baseFee blobBaseFee
        (out.state.getAccount address).balance.toNat =
          (run.state.getAccount address).balance.toNat +
          (if out.payer = address then split.payerRefund else 0) +
          (if blockEnv.coinbase = address then split.priorityFee else 0) := by
  obtain ⟨run, hrun, hpayer, hpaid⟩ := processFrameTransaction_eq_ok h
  exact ⟨run, hrun, hpayer, hpaid.balance hcap⟩

end EthLib.Execution.Transactions
