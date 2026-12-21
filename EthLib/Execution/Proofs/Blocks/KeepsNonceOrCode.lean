module

public import EthLib.Execution.Proofs.Blocks.SystemCall
public import EthLib.Execution.Proofs.Blocks.Transition
public import EthLib.Execution.Proofs.Blocks.DaoFork
public import EthLib.Execution.Proofs.Transactions.KeepsNonceOrCode
public import EthLib.Execution.Proofs.Transactions.FrameNoAccount

/-!
# Proofs: the steps of a body before the withdrawals keep a nonce or code where the state has one

The DAO transfer changes only balances.

The system calls are messages.

From the provisional fork, each transaction keeps every nonce or code.

Each frame transaction keeps them too.
-/

@[expose] public section

namespace EthLib.Execution.Blocks

open EthLib.Base
open EthLib.Execution.Evm
open EthLib.Execution.State (BlockState TransactionState)
open EthLib.Execution.Transactions (Transaction)

variable {fork : Fork}

/-- Joining a state with a nonce or code at an address gives a body with it there. -/
private theorem hasNonceOrCode_joinCall {body body' : BodyState} {tx : TransactionState}
    (h : body.joinCall tx = .ok body') {address : Address} (hnc : HasNonceOrCode tx address) :
    HasNonceOrCode (.ofBlock body'.blockState) address :=
  (HasNonceOrCode.congr (BodyState.getAccount_joinCall h address)).mpr hnc

/-- From Spurious Dragon, a system call keeps a nonce or code at every address. -/
private theorem systemCall_hasNonceOrCode (hfork : .spuriousDragon ≤ fork)
    {env : BlockEnvironment fork} {block : BlockState} {target : Address} {data : ByteArray}
    {out : SystemCallOutput} (h : systemCall env block target data = .ok out)
    (nonempty : .hegota ≤ fork → Transactions.IndicatorsNotEmpty)
    {address : Address} (hnc : HasNonceOrCode (.ofBlock block) address) :
    HasNonceOrCode out.postState address := by
  simp only [systemCall_unfold] at h
  split at h <;>
  · obtain ⟨call, hcall, h⟩ := bind_ok_iff.mp h
    cases h
    exact Transactions.processMessageCall_hasNonceOrCode hfork hcall (fun _ => rfl) nonempty hnc

/-- The DAO transfer keeps a nonce or code at every address. -/
theorem daoTransfer_hasNonceOrCode {config : ChainConfig} {number : Nat}
    {start state : BlockState} (h : daoTransfer config fork number start = .ok state)
    {address : Address} (hnc : HasNonceOrCode (.ofBlock start) address) :
    HasNonceOrCode (.ofBlock state) address := by
  unfold daoTransfer at h
  split at h
  · unfold runAsTransaction at h
    obtain ⟨tx, htx, h⟩ := bind_ok_iff.mp h
    cases h
    -- The DAO transfer moves balances only, so it keeps each nonce and each code.
    obtain ⟨hn, hc⟩ := applyDaoFork_nonce_codeHash (mapError_ok_iff.mp htx) address
    unfold HasNonceOrCode
    rw [TransactionState.getAccount_ofBlock_incorporateTxIntoBlock, hn, hc]
    exact hnc
  · cases h
    exact hnc

/-- The system calls at the start of a block keep a nonce or code.

From Hegotá, no indicator of EIP-7851 may have the hash of the empty code. -/
theorem startSystemCalls_hasNonceOrCode
    {env : BlockEnvironment fork} {parentHash : Hash32} {body body' : BodyState}
    (h : startSystemCalls env parentHash body = .ok body')
    (nonempty : .hegota ≤ fork → Transactions.IndicatorsNotEmpty) {address : Address}
    (hnc : HasNonceOrCode (.ofBlock body.blockState) address) :
    HasNonceOrCode (.ofBlock body'.blockState) address := by
  obtain ⟨mid, hFirst, hNoFirst, hSecond, hNoSecond⟩ := startSystemCalls_eq_ok h
  -- From Dencun, the beacon roots contract runs.
  have first : HasNonceOrCode (.ofBlock mid.blockState) address := by
    by_cases hd : .dencun ≤ fork
    · obtain ⟨out, hout, hjoin⟩ := hFirst hd
      exact hasNonceOrCode_joinCall hjoin
        (systemCall_hasNonceOrCode (Nat.le_trans (by decide) hd) hout nonempty hnc)
    · rw [hNoFirst hd]
      exact hnc
  -- From Pectra, the history storage contract runs.
  by_cases hp : .pectra ≤ fork
  · obtain ⟨out, hout, hjoin⟩ := hSecond hp
    exact hasNonceOrCode_joinCall hjoin
      (systemCall_hasNonceOrCode (Nat.le_trans (by decide) hp) hout nonempty first)
  · rw [hNoSecond hp]
    exact first

/-- From the provisional fork, a transaction that enters the body keeps a nonce or code.

From Hegotá, no indicator of EIP-7851 may have the hash of the empty code. -/
theorem applyTransaction_hasNonceOrCode (hfork : .provisional ≤ fork)
    {env : BlockEnvironment fork} {index : Nat} {before after : BodyOutput fork}
    {tx : Transaction} (h : applyTransaction env index before tx = .ok after)
    (nonempty : .hegota ≤ fork → Transactions.IndicatorsNotEmpty)
    {address : Address} (hnc : HasNonceOrCode (.ofBlock before.block) address) :
    HasNonceOrCode (.ofBlock after.block) address := by
  obtain ⟨run, rfl⟩ := applyTransaction_steps h
  exact hasNonceOrCode_joinCall run.bodyOk
    (Transactions.processTransaction_hasNonceOrCode hfork run.outOk
      (Transactions.checkInclusion_sender_nonce_ne run.includedOk) nonempty hnc)

/-- A frame transaction that enters the body keeps a nonce or code.

From Hegotá, no indicator of EIP-7851 may have the hash of the empty code. -/
theorem applyFrameTransaction_hasNonceOrCode
    {env : BlockEnvironment fork} {index : Nat} {before after : BodyOutput fork}
    {tx : FrameTransactions.FrameTransaction}
    (h : applyFrameTransaction (N := Except BlockError) env index before tx = .ok after)
    (nonempty : .hegota ≤ fork → Transactions.IndicatorsNotEmpty)
    {address : Address} (hnc : HasNonceOrCode (.ofBlock before.block) address) :
    HasNonceOrCode (.ofBlock after.block) address := by
  obtain ⟨included, out, hcheck, hout, hjoin, -⟩ := applyFrameTransaction_eq_ok h
  exact hasNonceOrCode_joinCall hjoin
    (Transactions.processFrameTransaction_hasNonceOrCode hnc (nonempty included.since) hcheck hout)

end EthLib.Execution.Blocks
