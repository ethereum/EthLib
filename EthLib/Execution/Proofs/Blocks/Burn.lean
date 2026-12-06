module

public import EthLib.Execution.Proofs.Blocks.BodyGas
public import EthLib.Execution.Proofs.Blocks.Ommers
public import EthLib.Execution.Proofs.Blocks.Rewards
public import EthLib.Execution.Proofs.Blocks.SystemCall
public import EthLib.Execution.Proofs.Blocks.Transition
public import EthLib.Execution.Proofs.Blocks.Withdrawal
public import EthLib.Execution.Proofs.Transactions.Burn
public import EthLib.Execution.Proofs.Transactions.FrameFees
public import EthLib.Execution.Proofs.Transactions.FrameGasBound
public import EthLib.Execution.Proofs.Transactions.FrameInclusion
public import EthLib.Execution.Proofs.Transactions.FrameSupply
public import EthLib.Execution.Proofs.Blocks.Unfold

/-!
# Proofs: the exact change of the supply of ether across a block

A block changes the supply by its created wei, its burned fees and its other losses.

The other losses are the surviving burns of SELFDESTRUCT and the balances that transactions delete.

From Glamsterdam, every surviving burn and every deleted balance is 0, by [EIP-8246][e8246].

The other sources are these:

- [EIP-4895][e4895] creates the amount of each withdrawal, in Gwei times `10^9`;
- section 11.3 of the Yellow Paper, Berlin version, sets the rewards: [`Paper.tex`][yp];
- [EIP-3675][e3675] removes the rewards from Paris;
- [EIP-1559][e1559] burns the base fee per gas times the gas used after the refunds;
- [EIP-4844][e4844] burns the base fee per blob gas times the blob gas.

[e1559]: https://eips.ethereum.org/EIPS/eip-1559#specification
[e3675]: https://github.com/ethereum/EIPs/blob/46976b2a9bf99f727fb87dc8c809e3a3cdc6b445/EIPS/eip-3675.md#specification
[e4844]: https://eips.ethereum.org/EIPS/eip-4844#gas-accounting
[e4895]: https://eips.ethereum.org/EIPS/eip-4895#specification
[e8246]: https://eips.ethereum.org/EIPS/eip-8246#specification
[yp]: https://github.com/ethereum/yellowpaper/blob/beacfbd29ccc04dfd790f2282d4c4b1c0afc9b5a/Paper.tex
-/

@[expose] public section

namespace EthLib.Execution.Blocks

open EthLib.Base
open EthLib.Execution.Evm
open EthLib.Execution.State (BlockState State TransactionState)
open EthLib.Execution.Transactions

variable {fork : Fork}

/-! ## What a block creates and burns -/

/-- The wei that withdrawals create: the sum of their amounts in Gwei, times `10^9`, by EIP-4895. -/
def withdrawnWei (withdrawals : List Withdrawal) : Nat :=
  (withdrawals.map fun w => w.amount.toNat * GWEI_TO_WEI).sum

/-- The wei that the rewards of a block at `number` create, at `fork`.

Each ommer comes with its beneficiary and its number.

Before Paris, it is the reward of the beneficiary plus the reward of each ommer.

From Paris, it is 0, by EIP-3675. -/
def rewardWei (fork : Fork) (number : Nat) (ommers : List (Address × Nat)) : Nat :=
  if .paris ≤ fork then 0
  else minerReward fork ommers.length + (ommers.map fun o => ommerReward fork (number - o.2)).sum

/-- The wei that a block creates: its withdrawals from Shapella, and its rewards before Paris. -/
def createdWei (block : Block fork Transaction) : Nat :=
  (if h : .shapella ≤ fork then withdrawnWei (block.withdrawals h) else 0) +
    rewardWei fork block.header.number
      (block.ommers.map fun ommer => (ommer.2.coinbase, ommer.2.number))

/-- The fees that the transactions of a body burn, in wei, from the gas counts of its output.

It is the base fee per gas times their gas used after the refunds, by EIP-1559.

It adds the base fee per blob gas times their blob gas, by EIP-4844.

Before London the base fee per gas is 0, and before Dencun the base fee per blob gas is 0. -/
def burnedWei (env : BlockEnvironment fork) (output : BodyOutput fork) : Nat :=
  output.cumulativeGasUsed * baseFeeOf env + output.gas.blob * blobGasPriceOf env

/-! ## The steps on the block state -/

/-- A step that runs on a block state as a transaction leaves the supply of its end state. -/
theorem supply_onBlock {block block' : BlockState}
    {step : TransactionState → Except State.StateError TransactionState}
    (h : onBlock block step = .ok block') :
    ∃ tx, step (.ofBlock block) = .ok tx ∧
      (TransactionState.ofBlock block').supply = tx.supply := by
  obtain ⟨tx, htx, rfl⟩ := onBlock_eq_ok h
  exact ⟨tx, htx, TransactionState.supply_incorporateTxIntoBlock tx⟩

/-- A call that joins the body leaves the supply of its end state. -/
theorem BodyState.supply_join {body body' : BodyState} {tx : TransactionState}
    (h : body.join tx = .ok body') : (TransactionState.ofBlock body'.block).supply = tx.supply := by
  obtain ⟨builder, -, rfl⟩ := BodyState.join_eq_ok h
  exact TransactionState.supply_incorporateTxIntoBlock tx

/-- The DAO transfer moves ether, and so keeps the supply. -/
theorem supply_applyDaoFork {tx tx' : TransactionState} (h : applyDaoFork fork tx = .ok tx') :
    tx'.supply = tx.supply :=
  foldlM_ok_rel (fun a b : TransactionState => b.supply = a.supply)
    (fun _ => rfl) (fun one two => two.trans one)
    (fun _ _ _ hstep => TransactionState.supply_moveEther hstep) h

/-- The DAO transfer of a block keeps the supply, whether it runs or not.

It runs before Paris, at the first block of the DAO Fork. -/
theorem supply_daoTransfer {config : ChainConfig} {number : Nat} {start state : BlockState}
    (h : daoTransfer config fork number start = .ok state) :
    (TransactionState.ofBlock state).supply = (TransactionState.ofBlock start).supply := by
  unfold daoTransfer at h
  split at h
  · obtain ⟨tx, htx, hsupply⟩ := supply_onBlock h
    rw [hsupply, supply_applyDaoFork htx]
  · cases h
    rfl

/-- The withdrawals add the wei they withdraw to the supply. -/
theorem supply_withdrawalState {block : BlockState} {withdrawals : List Withdrawal}
    {tx : TransactionState} (h : withdrawalState fork block withdrawals = .ok tx) :
    tx.supply = (TransactionState.ofBlock block).supply + withdrawnWei withdrawals := by
  rw [TransactionState.supply_foldlM_createEther _ _ withdrawals h]
  simp only [toNat_withdrawalWei, withdrawnWei]

/-- The withdrawals of a block add their wei to the supply after its transactions.

They run from Shapella, and before it the body keeps its supply. -/
theorem supply_withdrawals {block : Block fork Transaction} {txs : BodyOutput fork}
    {withdrawn : BodyState}
    (hShapella : ∀ hShapella : .shapella ≤ fork, ∃ tx,
      withdrawalState fork txs.body.block (block.withdrawals hShapella) = .ok tx ∧
      (txs.body.beginIndex (block.transactions.length + 1)).join tx = .ok withdrawn)
    (hNot : ¬.shapella ≤ fork → withdrawn = txs.body.beginIndex (block.transactions.length + 1)) :
    (TransactionState.ofBlock withdrawn.block).supply =
      (TransactionState.ofBlock txs.block).supply +
        (if h : .shapella ≤ fork then withdrawnWei (block.withdrawals h) else 0) := by
  by_cases hS : .shapella ≤ fork
  · obtain ⟨wtx, hwtx, hjoin⟩ := hShapella hS
    rw [BodyState.supply_join hjoin, supply_withdrawalState hwtx]
    simp only [hS, ↓reduceDIte]
    rfl
  · rw [hNot hS]
    simp only [hS, ↓reduceDIte, Nat.add_zero]
    rfl

/-- The rewards add the wei they reward to the supply.

Before Paris, at most two ommers keep the reward of the beneficiary below `2^256`.

The checks of the block enforce that bound. -/
theorem supply_payRewards {tx tx' : TransactionState} {coinbase : Address} {number : Nat}
    {ommers : List (Address × Nat)} (hn : fork < .paris → ommers.length ≤ 2)
    (h : payRewards fork tx coinbase number ommers = .ok tx') :
    tx'.supply = tx.supply + rewardWei fork number ommers := by
  unfold payRewards at h
  unfold rewardWei
  split at h
  · rename_i hparis
    cases h
    simp [hparis]
  · rename_i hparis
    simp only [hparis, ↓reduceIte]
    obtain ⟨mid, hmid, h⟩ := bind_ok_iff.mp h
    rw [TransactionState.supply_foldlM_createEther Prod.fst
        (fun o => BitVec.ofNat 256 (ommerReward fork (number - o.2))) ommers h,
      TransactionState.supply_createEther hmid, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (minerReward_lt (hn (Nat.lt_of_not_le hparis)))]
    simp only [toNat_ommerReward, Nat.add_assoc]

/-! ## System calls

System calls also have surviving burn logs, since their stored code is arbitrary.

They pay no fees and perform no transaction-end deletion.
-/

/-- A certificate of the message of a system call, with the gas meter of its fork. -/
def SystemCallBurns (env : BlockEnvironment fork) (block : BlockState) (target : Address)
    (data : ByteArray) (out : SystemCallOutput) (log : BurnLog) : Prop :=
  if .glamsterdam ≤ fork then
    MessageCallBurns (Meter := StateGasMeter) env.chainId.toNat (systemMessage env target data)
      (.ofBlock block) (systemSubstate env target) [] ∅ out.state log
  else
    MessageCallBurns (Meter := Nat) env.chainId.toNat (systemMessage env target data)
      (.ofBlock block) (systemSubstate env target) [] ∅ out.state log

/-- Each system call that runs has a certificate of the surviving burns of its message. -/
theorem systemCall_systemCallBurns {env : BlockEnvironment fork} {block : BlockState}
    {target : Address} {data : ByteArray} {out : SystemCallOutput}
    (h : systemCall env block target data = .ok out) :
    ∃ log, SystemCallBurns env block target data out log := by
  rw [systemCall_unfold] at h
  dsimp only at h
  split at h <;>
  · rename_i hfork
    obtain ⟨call, hcall, h⟩ := bind_ok_iff.mp h
    cases h
    obtain ⟨log, certificate⟩ := processMessageCall_messageCallBurns hcall
    exact ⟨log, by simpa only [SystemCallBurns, hfork, ↓reduceIte] using certificate⟩

/-- A system call lowers the supply by exactly the surviving burns of its message. -/
theorem SystemCallBurns.supply_eq {env : BlockEnvironment fork} {block : BlockState}
    {target : Address} {data : ByteArray} {out : SystemCallOutput} {log : BurnLog}
    (h : SystemCallBurns env block target data out log) :
    out.state.supply + log.total = (TransactionState.ofBlock block).supply := by
  unfold SystemCallBurns at h
  split at h <;> exact h.supply rfl

/-- From Glamsterdam, a certified system call burns nothing. -/
theorem SystemCallBurns.total_eq_zero_of_glamsterdam {env : BlockEnvironment fork}
    {block : BlockState} {target : Address} {data : ByteArray} {out : SystemCallOutput}
    {log : BurnLog} (hfork : .glamsterdam ≤ fork)
    (h : SystemCallBurns env block target data out log) : log.total = 0 := by
  unfold SystemCallBurns at h
  simp only [hfork, ↓reduceIte] at h
  exact h.total_eq_zero_of_glamsterdam hfork

/-- The nonces of EIP-8253 change no balance, so they keep the supply. -/
theorem bumpNonces_supply {block : BlockState} {accounts : List Address} {tx : TransactionState}
    (h : bumpNonces fork block accounts = .ok tx) :
    tx.supply = (TransactionState.ofBlock block).supply :=
  bumpNonces_induction (P := fun tx => tx.supply = _) rfl
    (fun _ _ _ hp hm => (TransactionState.supply_modifyState_of_balance_eq
      (fun _ hf => by cases hf; rfl) hm).trans hp) h

/-- The bump of EIP-8253 changes no balance, so it keeps the supply. -/
theorem bumpBody_supply {env : BlockEnvironment fork} {body body' : BodyState}
    (h : bumpBody env body = .ok body') :
    (TransactionState.ofBlock body'.block).supply =
      (TransactionState.ofBlock body.block).supply := by
  rcases bumpBody_eq_ok h with rfl | ⟨tx, htx, hjoin⟩
  · rfl
  · rw [BodyState.supply_join hjoin]
    exact bumpNonces_supply htx

/-- The bump of EIP-8253, then the two calls at the start of a block, with their burns. -/
def StartSystemCallsBurns (env : BlockEnvironment fork) (parentHash : Hash32)
    (body0 after : BodyState) (log : BurnLog) : Prop :=
  ∃ body mid first second, bumpBody env body0 = .ok body ∧
    (if h : .dencun ≤ fork then ∃ out,
      systemCall env body.block BEACON_ROOTS_ADDRESS
        ⟨(env.parentBeaconBlockRoot h).toArray⟩ = .ok out ∧
      body.join out.state = .ok mid ∧
      SystemCallBurns env body.block BEACON_ROOTS_ADDRESS
        ⟨(env.parentBeaconBlockRoot h).toArray⟩ out first
    else mid = body ∧ first = .empty) ∧
    (if .pectra ≤ fork then ∃ out,
      systemCall env mid.block HISTORY_STORAGE_ADDRESS ⟨parentHash.toArray⟩ = .ok out ∧
      mid.join out.state = .ok after ∧
      SystemCallBurns env mid.block HISTORY_STORAGE_ADDRESS ⟨parentHash.toArray⟩ out second
    else after = mid ∧ second = .empty) ∧
    log = .append first second

/-- The system calls at the start of a block have certificates of their surviving burns. -/
theorem startSystemCalls_startSystemCallsBurns {env : BlockEnvironment fork} {parentHash : Hash32}
    {body0 after : BodyState} (h : startSystemCalls env parentHash body0 = .ok after) :
    ∃ log, StartSystemCallsBurns env parentHash body0 after log := by
  obtain ⟨body, mid, hBump, first, noFirst, second, noSecond⟩ := startSystemCalls_eq_ok h
  have firstRun : ∃ log,
      (if h : .dencun ≤ fork then ∃ out,
        systemCall env body.block BEACON_ROOTS_ADDRESS
          ⟨(env.parentBeaconBlockRoot h).toArray⟩ = .ok out ∧
        body.join out.state = .ok mid ∧
        SystemCallBurns env body.block BEACON_ROOTS_ADDRESS
          ⟨(env.parentBeaconBlockRoot h).toArray⟩ out log
      else mid = body ∧ log = .empty) := by
    by_cases hd : .dencun ≤ fork
    · obtain ⟨out, call, join⟩ := first hd
      obtain ⟨log, burns⟩ := systemCall_systemCallBurns call
      exact ⟨log, by simpa only [hd, ↓reduceDIte] using ⟨out, call, join, burns⟩⟩
    · refine ⟨.empty, ?_⟩
      simp only [hd, ↓reduceDIte]
      exact ⟨noFirst hd, trivial⟩
  obtain ⟨log1, cert1⟩ := firstRun
  by_cases hp : .pectra ≤ fork
  · obtain ⟨out, call, join⟩ := second hp
    obtain ⟨log2, burns⟩ := systemCall_systemCallBurns call
    refine ⟨.append log1 log2, body, mid, log1, log2, hBump, cert1, ?_, rfl⟩
    simpa only [hp, ↓reduceIte] using ⟨out, call, join, burns⟩
  · refine ⟨.append log1 .empty, body, mid, log1, .empty, hBump, cert1, ?_, rfl⟩
    simp only [hp, ↓reduceIte]
    exact ⟨noSecond hp, trivial⟩

/-- The certified system calls lose exactly their surviving burns. -/
theorem StartSystemCallsBurns.supply_eq {env : BlockEnvironment fork} {parentHash : Hash32}
    {body0 after : BodyState} {log : BurnLog}
    (h : StartSystemCallsBurns env parentHash body0 after log) :
    (TransactionState.ofBlock after.block).supply + log.total =
      (TransactionState.ofBlock body0.block).supply := by
  obtain ⟨body, mid, first, second, hBump, hfirst, hsecond, rfl⟩ := h
  rw [← bumpBody_supply hBump]
  have firstSupply : (TransactionState.ofBlock mid.block).supply + first.total =
      (TransactionState.ofBlock body.block).supply := by
    split at hfirst
    · obtain ⟨out, -, join, burns⟩ := hfirst
      rw [BodyState.supply_join join]
      exact burns.supply_eq
    · obtain ⟨rfl, rfl⟩ := hfirst
      rfl
  split at hsecond
  · obtain ⟨out, -, join, burns⟩ := hsecond
    have secondSupply := burns.supply_eq
    rw [← BodyState.supply_join join] at secondSupply
    simp only [BurnLog.total]
    omega
  · obtain ⟨rfl, rfl⟩ := hsecond
    simpa only [BurnLog.total, Nat.add_zero] using firstSupply

/-- From Glamsterdam, the certified system calls at the start of a block burn nothing. -/
theorem StartSystemCallsBurns.total_eq_zero_of_glamsterdam {env : BlockEnvironment fork}
    {parentHash : Hash32} {body after : BodyState} {log : BurnLog} (hfork : .glamsterdam ≤ fork)
    (h : StartSystemCallsBurns env parentHash body after log) : log.total = 0 := by
  obtain ⟨_, mid, first, second, -, hfirst, hsecond, rfl⟩ := h
  have firstZero : first.total = 0 := by
    split at hfirst
    · obtain ⟨_, -, -, burns⟩ := hfirst
      exact burns.total_eq_zero_of_glamsterdam hfork
    · rw [hfirst.2]
      rfl
  have secondZero : second.total = 0 := by
    split at hsecond
    · obtain ⟨_, -, -, burns⟩ := hsecond
      exact burns.total_eq_zero_of_glamsterdam hfork
    · rw [hsecond.2]
      rfl
  simp only [BurnLog.total, firstZero, secondZero]

/-! ## Frame transactions -/

/-- The checks of a frame transaction compute its fees at the base fees of the block. -/
private theorem checkFrameInclusion_frameFees {chainId : UInt64} {env : BlockEnvironment fork}
    {used : BlockGas} {state : TransactionState} {tx : FrameTransactions.FrameTransaction}
    {included : FrameIncluded fork}
    (h : checkFrameInclusion chainId env used state tx = .ok included) :
    frameFees tx included.validation.maxGas (baseFeeOf env) (blobGasPriceOf env) =
      .ok included.fees := by
  unfold checkFrameInclusion at h
  split at h
  · obtain ⟨validation, -, h⟩ := bind_ok_iff.mp h
    obtain ⟨_, -, h⟩ := bind_ok_iff.mp h
    obtain ⟨fees, hfees, h⟩ := bind_ok_iff.mp h
    obtain ⟨_, -, h⟩ := bind_ok_iff.mp h
    cases h
    exact mapError_ok_iff.mp hfees
  · cases h

/-- A frame transaction that passes its checks has a maximum fee below `2^256`. -/
private theorem checkFrameTransaction_maxFee_lt {chainId : UInt64}
    {tx : FrameTransactions.FrameTransaction} {validation : FrameValidation}
    (h : checkFrameTransaction fork chainId tx = .ok validation) :
    tx.fees.maxFee < 2 ^ 256 := by
  unfold checkFrameTransaction at h
  split at h
  · exact (validateFrameTransaction_ok (mapError_ok_iff.mp h)).2.2.2.1
  · cases h

/-- A frame transaction that enters the body lowers the supply by exactly the fees it burns.

The fees are the growth of the burned wei of the body.

That growth is its gas used at the base fee, plus its blob gas at the blob base fee. -/
theorem applyFrameTransaction_supply {env : BlockEnvironment fork} {index : Nat}
    {before after : BodyOutput fork} {tx : FrameTransactions.FrameTransaction}
    {overrides : BodyOverrides}
    (h : applyFrameTransaction (N := Except BlockError) env index before tx overrides =
      .ok after) :
    (TransactionState.ofBlock after.block).supply + burnedWei env after =
      (TransactionState.ofBlock before.block).supply + burnedWei env before := by
  obtain ⟨included, out, inclusion, run, join, gas, cumulative, -⟩ :=
    applyFrameTransaction_eq_ok h
  have hfork : .glamsterdam ≤ fork := Nat.le_trans (by decide) included.since
  have fees := checkFrameInclusion_frameFees inclusion
  have valid := (checkFrameInclusion_ok inclusion).1
  -- The gas used is at most the maximum gas, whose fee the escrow covers.
  have hused : out.settlement.gasUsed ≤ included.validation.maxGas := by
    rw [checkFrameTransaction_maxGas valid]
    exact Transactions.processFrameTransaction_gasUsed_le run
  have hreq := requiredMaxFee_le_maxCost fees
  have hcap := Nat.lt_of_le_of_lt (maxCost_le_maxFee fees) (checkFrameTransaction_maxFee_lt valid)
  have hmul := Nat.mul_le_mul_right (baseFeeOf env) hused
  have supply := processFrameTransaction_supply hfork run hcap (by
    simp only [frameDisbursement, requiredMaxFee] at hreq ⊢
    exact Nat.le_trans (Nat.add_le_add_right hmul _) hreq)
  -- The checks only add reads, so they keep the supply.
  have checked : included.state.supply = (TransactionState.ofBlock before.block).supply :=
    TransactionState.supply_eq_of_getAccountOptional
      ((checkFrameInclusion_sameWrites inclusion).1.getAccountOptional
        (checkFrameInclusion_sameWrites inclusion).2)
  have joined := BodyState.supply_join join
  change (TransactionState.ofBlock after.body.block).supply = out.state.supply at joined
  change (TransactionState.ofBlock after.body.block).supply + burnedWei env after =
    (TransactionState.ofBlock before.body.block).supply + burnedWei env before
  change out.state.supply + (out.settlement.gasUsed * baseFeeOf env +
    frameBlobGas tx * blobGasPriceOf env) = included.state.supply at supply
  change included.state.supply = (TransactionState.ofBlock before.body.block).supply at checked
  simp only [burnedWei, gas, cumulative, BlockGas.add, frameBlobGas, Nat.add_mul] at supply ⊢
  omega

/-! ## Transactions -/

/-- The surviving burn log and deleted balances of each transaction, in order. -/
abbrev TransactionLosses := List (BurnLog × Nat)

/-- The sum, over the transactions, of their surviving burns and their deleted balances. -/
def TransactionLosses.total (losses : TransactionLosses) : Nat :=
  (losses.map fun loss => loss.1.total + loss.2).sum

/-- The transaction fold, with one certificate for each transaction it runs. -/
inductive TransactionsBurns (env : BlockEnvironment fork) :
    BodyOutput fork → List (Transaction × Nat) → BodyOutput fork → TransactionLosses → Prop
  | nil (body) : TransactionsBurns env body [] body []
  | cons {before after last tx index rest log deleted losses included out}
      (step : applyTransaction env index before tx = .ok after)
      (inclusion : checkInclusion env.chainId env before.gas (.ofBlock before.block) tx =
        .ok included)
      (run : processTransaction env before.block included tx = .ok out)
      (burns : TransactionBurns env before.block included tx out log deleted)
      (tail : TransactionsBurns env after rest last losses) :
      TransactionsBurns env before ((tx, index) :: rest) last ((log, deleted) :: losses)
  /-- A frame transaction, which exists from Hegotá, burns nothing beyond its fees. -/
  | frame {before after last tx index rest losses}
      (step : applyFrameTransaction (N := Except BlockError) env index before tx = .ok after)
      (tail : TransactionsBurns env after rest last losses) :
      TransactionsBurns env before ((.frame tx, index) :: rest) last ((.empty, 0) :: losses)

/-- The transaction fold gives a certificate for each transaction it runs. -/
private theorem fold_transactionsBurns {env : BlockEnvironment fork}
    {transactions : List (Transaction × Nat)} {before after : BodyOutput fork}
    (h : transactions.foldlM (fun body (tx, index) => applyBodyTransaction env index body tx {})
      before = .ok after) :
    ∃ losses, TransactionsBurns env before transactions after losses := by
  induction transactions generalizing before with
  | nil => cases h; exact ⟨[], .nil _⟩
  | cons item rest ih =>
    obtain ⟨tx, index⟩ := item
    obtain ⟨mid, step, tail⟩ := bind_ok_iff.mp h
    obtain ⟨losses, rest⟩ := ih tail
    rcases applyBodyTransaction_cases step with ⟨-, step⟩ | ⟨frame, rfl, -, step⟩
    · obtain ⟨included, out, inclusion, run, -⟩ := applyTransaction_eq_ok step
      obtain ⟨log, deleted, burns⟩ := processTransaction_transactionBurns run
      exact ⟨(log, deleted) :: losses, .cons step inclusion run burns rest⟩
    · exact ⟨(.empty, 0) :: losses, .frame step rest⟩

/-- The certified transactions lose exactly their fees and the losses of their certificates. -/
theorem TransactionsBurns.supply_eq {env : BlockEnvironment fork}
    {transactions : List (Transaction × Nat)} {before after : BodyOutput fork}
    {losses : TransactionLosses} (h : TransactionsBurns env before transactions after losses) :
    (TransactionState.ofBlock after.block).supply + burnedWei env after + losses.total =
      (TransactionState.ofBlock before.block).supply + burnedWei env before := by
  induction h with
  | nil => simp [TransactionLosses.total]
  | @cons before after last tx index rest log deleted losses included out step inclusion run
      burns tail ih =>
    obtain ⟨included', out', inclusion', run', gas, cumulative, join⟩ :=
      applyTransaction_eq_ok step
    have hi : included' = included := Except.ok.inj (inclusion'.symm.trans inclusion)
    subst included'
    have ho : out' = out := Except.ok.inj (run'.symm.trans run)
    subst out'
    obtain ⟨-, -, valid, -, -, -, -, fee, -⟩ := checkInclusion_eq_ok_iff.mp inclusion
    have supply := burns.supply_eq (validateTransaction_ok valid).2.1
      (le_effectiveGasPrice fee)
    have blob := processTransaction_blockGas_blob run
    have joined := BodyState.supply_join join
    have fees : burnedWei env after = burnedWei env before + burnedFees env tx out.gasUsed := by
      simp only [burnedWei, burnedFees, gas, cumulative, BlockGas.add, blob, Nat.add_mul]
      omega
    simp only [TransactionLosses.total, List.map_cons, List.sum_cons] at *
    change (TransactionState.ofBlock after.block).supply = out.state.supply at joined
    omega
  | frame step tail ih =>
    have supply := applyFrameTransaction_supply step
    simp only [TransactionLosses.total, List.map_cons, List.sum_cons, BurnLog.total] at *
    omega

/-- From Glamsterdam, certified transactions have no surviving burns and no deleted balances. -/
theorem TransactionsBurns.total_eq_zero_of_glamsterdam {env : BlockEnvironment fork}
    {transactions : List (Transaction × Nat)} {before after : BodyOutput fork}
    {losses : TransactionLosses} (hfork : .glamsterdam ≤ fork)
    (h : TransactionsBurns env before transactions after losses) : losses.total = 0 := by
  induction h with
  | nil => rfl
  | cons _ _ _ burns _ ih =>
    obtain ⟨hlog, hdeleted⟩ := burns.eq_zero_of_glamsterdam hfork
    simp only [TransactionLosses.total] at ih ⊢
    simp only [List.map_cons, List.sum_cons, hlog, hdeleted, ih]
  | frame _ _ ih =>
    simp only [TransactionLosses.total] at ih ⊢
    simp only [List.map_cons, List.sum_cons, BurnLog.total, ih]

/-! ## Requests -/

/-- The request calls in order, with a surviving burn log for each call. -/
inductive RequestsBurns (env : BlockEnvironment fork) :
    BodyState × List ByteArray → List (UInt8 × Address) → BodyState × List ByteArray →
      BurnLog → Prop
  | nil (body) : RequestsBurns env body [] body .empty
  | cons {before after last contract rest first later out}
      (step : readRequest env before contract = .ok after)
      (call : checkedSystemCall env before.1.block contract.2 .empty = .ok out)
      (burns : SystemCallBurns env before.1.block contract.2 .empty out first)
      (tail : RequestsBurns env after rest last later) :
      RequestsBurns env before (contract :: rest) last (.append first later)

/-- Each successful fold over request contracts has a certificate. -/
private theorem fold_requestsBurns {env : BlockEnvironment fork}
    {contracts : List (UInt8 × Address)} {before after : BodyState × List ByteArray}
    (h : contracts.foldlM (readRequest env) before = .ok after) :
    ∃ log, RequestsBurns env before contracts after log := by
  induction contracts generalizing before with
  | nil => cases h; exact ⟨.empty, .nil _⟩
  | cons contract rest ih =>
    obtain ⟨mid, step, tail⟩ := bind_ok_iff.mp h
    obtain ⟨out, call, -⟩ := readRequest_eq_ok step
    obtain ⟨first, burns⟩ := systemCall_systemCallBurns (checkedSystemCall_ok call).2.1
    obtain ⟨later, certificate⟩ := ih tail
    exact ⟨.append first later, .cons step call burns certificate⟩

/-- The certified request calls lose exactly the surviving burns of their messages. -/
theorem RequestsBurns.supply_eq {env : BlockEnvironment fork}
    {contracts : List (UInt8 × Address)} {before after : BodyState × List ByteArray}
    {log : BurnLog} (h : RequestsBurns env before contracts after log) :
    (TransactionState.ofBlock after.1.block).supply + log.total =
      (TransactionState.ofBlock before.1.block).supply := by
  induction h with
  | nil => rfl
  | cons step call burns tail ih =>
    obtain ⟨out, call', join, -⟩ := readRequest_eq_ok step
    cases Except.ok.inj (call'.symm.trans call)
    have supply := burns.supply_eq
    rw [← BodyState.supply_join join] at supply
    simp only [BurnLog.total]
    omega

/-- From Glamsterdam, the certified request calls burn nothing. -/
theorem RequestsBurns.total_eq_zero_of_glamsterdam {env : BlockEnvironment fork}
    {contracts : List (UInt8 × Address)} {before after : BodyState × List ByteArray}
    {log : BurnLog} (hfork : .glamsterdam ≤ fork)
    (h : RequestsBurns env before contracts after log) : log.total = 0 := by
  induction h with
  | nil => rfl
  | cons _ _ burns _ ih =>
    simp only [BurnLog.total, burns.total_eq_zero_of_glamsterdam hfork, ih]

/-- From Pectra, a certificate of each call that reads requests; before Pectra, no call. -/
def BlockRequestsBurns (env : BlockEnvironment fork) (body after : BodyState)
    (log : BurnLog) : Prop :=
  if .pectra ≤ fork then ∃ requests,
    RequestsBurns env (body, []) (requestContracts fork) (after, requests) log
  else after = body ∧ log = .empty

/-- The requests of a block that run have a certificate of their surviving burns. -/
theorem blockRequests_blockRequestsBurns {depositContract : Address}
    {env : BlockEnvironment fork} {body : BodyState} {logs : List Log}
    {result : BodyState × List ByteArray}
    (h : blockRequests depositContract env body logs = .ok result) :
    ∃ log, BlockRequestsBurns env body result.1 log := by
  obtain ⟨noPectra, pectra⟩ := blockRequests_eq_ok h
  by_cases hp : .pectra ≤ fork
  · obtain ⟨deposits, read, -, hread, rfl⟩ := pectra hp
    obtain ⟨log, certificate⟩ := fold_requestsBurns hread
    exact ⟨log, by simpa only [BlockRequestsBurns, hp, ↓reduceIte] using ⟨_, certificate⟩⟩
  · rw [noPectra hp]
    exact ⟨.empty, by simp [BlockRequestsBurns, hp]⟩

/-- The certified requests of a block lose exactly their surviving burns. -/
theorem BlockRequestsBurns.supply_eq {env : BlockEnvironment fork} {body after : BodyState}
    {log : BurnLog} (h : BlockRequestsBurns env body after log) :
    (TransactionState.ofBlock after.block).supply + log.total =
      (TransactionState.ofBlock body.block).supply := by
  unfold BlockRequestsBurns at h
  split at h
  · obtain ⟨requests, certificate⟩ := h
    exact certificate.supply_eq
  · obtain ⟨rfl, rfl⟩ := h
    rfl

/-- From Glamsterdam, the certified requests of a block burn nothing. -/
theorem BlockRequestsBurns.total_eq_zero_of_glamsterdam {env : BlockEnvironment fork}
    {body after : BodyState} {log : BurnLog} (hfork : .glamsterdam ≤ fork)
    (h : BlockRequestsBurns env body after log) : log.total = 0 := by
  unfold BlockRequestsBurns at h
  split at h
  · obtain ⟨_, certificate⟩ := h
    exact certificate.total_eq_zero_of_glamsterdam hfork
  · rw [h.2]
    rfl

/-! ## The block -/

/-- The losses beyond fees of the three phases that run messages in a block.

A surviving burn is a burn of SELFDESTRUCT that no rollback of its frame drops. -/
structure BlockLosses where
  /-- Surviving burns of the system calls before the transactions. -/
  start : BurnLog
  /-- Surviving burns and deleted balances, one pair per transaction in order. -/
  transactions : TransactionLosses
  /-- Surviving burns of the calls that read requests. -/
  requests : BurnLog

/-- The sum of the surviving burns and the deleted balances of a block. -/
def BlockLosses.total (losses : BlockLosses) : Nat :=
  losses.start.total + losses.transactions.total + losses.requests.total

/-- The phases of a block body that change the supply, with certificates of its losses.

The certificates keep the system calls and each transaction in their execution order. -/
def BodyBurns (config : ChainConfig) (env : BlockEnvironment fork)
    (block : Block fork Transaction) (start : BlockState) (output : BlockOutput fork)
    (losses : BlockLosses) : Prop :=
  ∃ dao system txs withdrawn requested,
    daoTransfer config fork block.header.number start = .ok dao ∧
    StartSystemCallsBurns env block.header.parentHash (.init dao) system losses.start ∧
    TransactionsBurns env ⟨system, .zero, 0, [], [], []⟩ block.transactions.zipIdx txs
      losses.transactions ∧
    (if h : .shapella ≤ fork then ∃ tx,
      withdrawalState fork txs.block (block.withdrawals h) = .ok tx ∧
      (txs.body.beginIndex (block.transactions.length + 1)).join tx = .ok withdrawn
    else withdrawn = txs.body.beginIndex (block.transactions.length + 1)) ∧
    BlockRequestsBurns env withdrawn requested losses.requests ∧
    onBlock requested.block (fun tx => payRewards fork tx block.header.coinbase
      block.header.number (block.ommers.map fun ommer => (ommer.2.coinbase, ommer.2.number))) =
      .ok output.block ∧
    output.gas = txs.gas ∧ output.cumulativeGasUsed = txs.cumulativeGasUsed

/-- Every body that runs certifies its system calls, its transactions and its request calls. -/
theorem applyBody_bodyBurns {config : ChainConfig} {env : BlockEnvironment fork}
    {block : Block fork Transaction} {start : BlockState} {output : BlockOutput fork}
    (h : applyBody config env block start = .ok output) :
    ∃ losses, BodyBurns config env block start output losses := by
  obtain ⟨dao, system, txs, withdrawn, requested, hdao, hsystem, htxs, hshapella, hnot,
    hrequests, hrewarded, -, -, hgas, hcumulative⟩ := applyBody_eq_ok h
  obtain ⟨startLog, startBurns⟩ := startSystemCalls_startSystemCallsBurns hsystem
  obtain ⟨txLosses, txBurns⟩ := fold_transactionsBurns htxs
  obtain ⟨requestLog, requestBurns⟩ := blockRequests_blockRequestsBurns hrequests
  refine ⟨⟨startLog, txLosses, requestLog⟩,
    dao, system, txs, withdrawn, requested, hdao, startBurns, txBurns, ?_, requestBurns,
    hrewarded, hgas, hcumulative⟩
  split
  · exact hshapella ‹_›
  · exact hnot ‹_›

/-- A certificate of a block body gives the exact supply change at every fork.

The block adds its withdrawals and rewards, and loses its fees and certified losses.

Before Paris, the block must have at most two ommers, as the checks of the block enforce. -/
theorem BodyBurns.supply_eq {config : ChainConfig} {env : BlockEnvironment fork}
    {block : Block fork Transaction} {start : BlockState} {output : BlockOutput fork}
    {losses : BlockLosses} (hom : fork < .paris → block.ommers.length ≤ 2)
    (h : BodyBurns config env block start output losses) :
    (TransactionState.ofBlock output.block).supply + burnedWei env output.toBodyOutput +
      losses.total = (TransactionState.ofBlock start).supply + createdWei block := by
  obtain ⟨dao, system, txs, withdrawn, requested, hdao, hsystem, htxs, hwithdrawn,
    hrequests, hrewarded, hgas, hcumulative⟩ := h
  have daoSupply := supply_daoTransfer hdao
  have startSupply := hsystem.supply_eq
  have txSupply := htxs.supply_eq
  have withdrawnSupply := supply_withdrawals (block := block)
    (fun hs => by simpa only [hs, ↓reduceDIte, BodyOutput.block] using hwithdrawn)
    (fun hs => by simpa only [hs, ↓reduceDIte] using hwithdrawn)
  have requestSupply := hrequests.supply_eq
  obtain ⟨rewarded, hpay, rewardSupply⟩ := supply_onBlock hrewarded
  rw [supply_payRewards (by simpa using hom) hpay] at rewardSupply
  have fees : burnedWei env output.toBodyOutput = burnedWei env txs := by
    simp only [burnedWei, hgas, hcumulative]
  simp only [burnedWei, BlockGas.zero, Nat.zero_mul, Nat.add_zero] at txSupply
  change (TransactionState.ofBlock txs.block).supply +
      (txs.cumulativeGasUsed * baseFeeOf env + txs.gas.blob * blobGasPriceOf env) +
        losses.transactions.total = (TransactionState.ofBlock system.block).supply at txSupply
  rw [fees]
  change (TransactionState.ofBlock dao).supply =
    (TransactionState.ofBlock start).supply at daoSupply
  change (TransactionState.ofBlock system.block).supply + losses.start.total =
    (TransactionState.ofBlock dao).supply at startSupply
  simp only [BlockLosses.total, createdWei, burnedWei]
  omega

/-- Two certificates of a block body give the same total of losses.

Before Paris, the block must have at most two ommers, as the checks of the block enforce. -/
theorem BodyBurns.total_eq {config : ChainConfig} {env : BlockEnvironment fork}
    {block : Block fork Transaction} {start : BlockState} {output : BlockOutput fork}
    {losses losses' : BlockLosses} (hom : fork < .paris → block.ommers.length ≤ 2)
    (h : BodyBurns config env block start output losses)
    (h' : BodyBurns config env block start output losses') :
    losses'.total = losses.total := by
  have := h.supply_eq hom
  have := h'.supply_eq hom
  omega

/-- From Glamsterdam, the losses of a block certificate total 0. -/
theorem BodyBurns.total_eq_zero_of_glamsterdam {config : ChainConfig} {env : BlockEnvironment fork}
    {block : Block fork Transaction} {start : BlockState} {output : BlockOutput fork}
    {losses : BlockLosses} (hfork : .glamsterdam ≤ fork)
    (h : BodyBurns config env block start output losses) : losses.total = 0 := by
  obtain ⟨_, _, _, _, _, -, hsystem, htxs, -, hrequests, -⟩ := h
  simp only [BlockLosses.total, hsystem.total_eq_zero_of_glamsterdam hfork,
    htxs.total_eq_zero_of_glamsterdam hfork, hrequests.total_eq_zero_of_glamsterdam hfork]

/-- A block that the transition accepts changes the supply exactly as its run gives.

The fees come from the gas counts of the body, so the form also holds from Glamsterdam. -/
theorem stateTransition_supply_eq {chain : BlockChain} {block : Block fork Transaction}
    {checkSeal : Bool} {post : State} (h : stateTransition chain block checkSeal = .ok post) :
    ∃ hashes output losses,
      recentHashes chain.recent = .ok hashes ∧
      applyBody chain.config (blockEnvironment chain.config hashes block.header
          chain.parentFork) block
        ⟨chain.state, ∅, ∅, ∅, ∅⟩ = .ok output ∧
      -- The losses are the surviving burns of every system call and every transaction.
      --
      -- They also count the balances that each transaction deletes.
      BodyBurns chain.config (blockEnvironment chain.config hashes block.header
          chain.parentFork) block
        ⟨chain.state, ∅, ∅, ∅, ∅⟩ output losses ∧
      -- The created wei counts withdrawals from Shapella, and block and ommer rewards before Paris.
      post.supply + burnedWei (blockEnvironment chain.config hashes block.header chain.parentFork)
          output.toBodyOutput + losses.total = chain.state.supply + createdWei block := by
  obtain ⟨-, hcheck, hashes, output, _, hhashes, houtput, -, -, hpost⟩ :=
    stateTransition_eq_ok h
  obtain ⟨losses, certificate⟩ := applyBody_bodyBurns houtput
  refine ⟨hashes, output, losses, hhashes, houtput, certificate, ?_⟩
  rw [hpost, ← TransactionState.supply_ofBlock, ← TransactionState.supply_ofPreState]
  exact certificate.supply_eq fun hparis =>
    (validateOmmers_spec (checkBlock_validateOmmers hparis hcheck)).2.1

end EthLib.Execution.Blocks
