module

public import EthLib.Base.Proofs.List
public import EthLib.Execution.Proofs.Blocks.DaoFork
public import EthLib.Execution.Proofs.Blocks.Rewards
public import EthLib.Execution.Proofs.Blocks.SystemCall
public import EthLib.Execution.Proofs.Blocks.Transition
public import EthLib.Execution.Proofs.Transactions.FrameNonceLe
public import EthLib.Execution.Proofs.Transactions.Replay
public import EthLib.Execution.Proofs.Transactions.Signature
public import EthLib.Execution.Proofs.Blocks.Unfold

/-!
# Proofs: no transaction runs twice in a chain

A signed transaction is public, so anyone can put it in a block again.

The nonce check stops the second copy.

Replay across chains is out of scope: EIP-155 binds a transaction to its chain.

Section 6 of the [Yellow Paper][yp], Shanghai version, gives the nonce check.

[yp]: https://github.com/ethereum/yellowpaper/blob/efc5f9a1f356cba376c978eedb63cb0363c2aa85/Paper.tex
-/

@[expose] public section

namespace EthLib.Execution.Blocks

open EthLib.Base
open EthLib.Execution.Evm
open EthLib.Execution.State (Account BlockState EMPTY_CODE_HASH State TransactionState)
open EthLib.Execution.Transactions

variable {fork : Fork}

/-! ## An account above a nonce -/

/-- At `fork`, an account has a nonce above `n`, and before Cancun it has no code. -/
def NonceAbove (fork : Fork) (n : Nat) (account : Account) : Prop :=
  n < account.nonce ∧ (fork < .dencun → account.codeHash = EMPTY_CODE_HASH)

/-- An account above a nonce at a fork is above it at every later fork. -/
theorem NonceAbove.mono {fork fork' : Fork} {n : Nat} {account : Account} (h : fork ≤ fork')
    (above : NonceAbove fork n account) : NonceAbove fork' n account :=
  ⟨above.1, fun h' => above.2 (Nat.lt_of_le_of_lt h h')⟩

/-- At `fork`, every account above a nonce in the first block state is above it in the second. -/
def KeepsNonces (fork : Fork) (block block' : BlockState) : Prop :=
  ∀ address n, NonceAbove fork n ((TransactionState.ofBlock block).getAccount address) →
    NonceAbove fork n ((TransactionState.ofBlock block').getAccount address)

/-- A block state keeps its own nonces. -/
theorem KeepsNonces.refl (fork : Fork) (block : BlockState) : KeepsNonces fork block block :=
  fun _ _ above => above

/-- Two steps that each keep the nonces keep them together. -/
theorem KeepsNonces.trans {a b c : BlockState} (hab : KeepsNonces fork a b)
    (hbc : KeepsNonces fork b c) : KeepsNonces fork a c :=
  fun address n above => hbc address n (hab address n above)

/-! ## A transaction -/

/-- A transaction that runs keeps every account above a nonce.

Its type must exist at the fork of the block. -/
theorem processTransaction_nonceAbove {env : BlockEnvironment fork} {block : BlockState}
    {tx : Transaction} {included : Included} {out : TransactionOutput} {address : Address}
    {n : Nat} (hfork : tx.typeAddedAt ≤ fork)
    (h : processTransaction env block included tx = .ok out)
    (above : NonceAbove fork n ((TransactionState.ofBlock block).getAccount address)) :
    NonceAbove fork n (out.state.getAccount address) :=
  -- The other transactions never lower a nonce that is above 0.
  ⟨Nat.lt_of_lt_of_le above.1 (processTransaction_nonce_le hfork h above.2),
    -- Before Cancun, that needs an account without code, and the sender keeps none.
    fun hd => processTransaction_codeHash_of_lt_dencun hd hfork h (.inl (by have := above.1; omega))
      (above.2 hd)⟩

/-- A transaction that runs leaves its sender above the nonce of the transaction.

The transaction passes the inclusion check on the state of the block it runs on. -/
theorem processTransaction_sender_nonceAbove {env : BlockEnvironment fork} {block : BlockState}
    {chainId : UInt64} {used : BlockGas} {tx : Transaction} {included : Included}
    {out : TransactionOutput}
    -- The nonce check asks that the nonce of the transaction equals the nonce of its sender.
    (hcheck : checkInclusion chainId env used (.ofBlock block) tx = .ok included)
    (h : processTransaction env block included tx = .ok out) :
    NonceAbove fork tx.nonce.toNat (out.state.getAccount included.sender) := by
  refine ⟨processTransaction_nonce_lt hcheck h, fun hd => ?_⟩
  obtain ⟨run, rfl⟩ := checkInclusion_steps hcheck
  refine processTransaction_codeHash_of_lt_dencun hd (checkInclusion_typeAddedAt_le hcheck) h
    (.inr rfl) ?_
  rcases run.eoaOk with hempty | ⟨hp, -⟩
  · exact hempty
  · exact absurd hp (Nat.not_le.mpr (Nat.lt_of_lt_of_le hd (by decide)))

/-- A transaction that enters the body keeps every account above a nonce. -/
theorem applyTransaction_keepsNonces {env : BlockEnvironment fork} {index : Nat}
    {before after : BodyOutput fork} {tx : Transaction}
    (h : applyTransaction env index before tx = .ok after) :
    KeepsNonces fork before.block after.block := by
  obtain ⟨txRun, rfl⟩ := applyTransaction_steps h
  intro address n above
  show NonceAbove fork n ((TransactionState.ofBlock txRun.body.block).getAccount address)
  rw [BodyState.getAccount_join txRun.bodyOk]
  exact processTransaction_nonceAbove (checkInclusion_typeAddedAt_le txRun.includedOk) txRun.outOk
    above

/-- A frame transaction that enters the body keeps every account above a nonce. -/
theorem applyFrameTransaction_keepsNonces {env : BlockEnvironment fork} {index : Nat}
    {before after : BodyOutput fork} {tx : FrameTransactions.FrameTransaction}
    (h : applyFrameTransaction (N := Except BlockError) env index before tx = .ok after) :
    KeepsNonces fork before.block after.block := by
  obtain ⟨included, out, hcheck, hout, hjoin, -⟩ := applyFrameTransaction_eq_ok h
  intro address n above
  show NonceAbove fork n ((TransactionState.ofBlock after.body.block).getAccount address)
  rw [BodyState.getAccount_join hjoin]
  -- A frame transaction lowers no nonce, and it runs only from Hegotá, after Cancun.
  exact ⟨Nat.lt_of_lt_of_le above.1 (processFrameTransaction_nonceLe hcheck hout address),
    fun hd => absurd (Nat.lt_of_lt_of_le hd (by decide)) (Nat.not_lt.mpr included.since)⟩

/-- A transaction of either kind that enters the body keeps every account above a nonce. -/
theorem applyBodyTransaction_keepsNonces {env : BlockEnvironment fork} {index : Nat}
    {before after : BodyOutput fork} {tx : Transaction}
    (h : applyBodyTransaction env index before tx = .ok after) :
    KeepsNonces fork before.block after.block := by
  rcases applyBodyTransaction_cases h with ⟨-, h⟩ | ⟨frame, -, -, h⟩
  · exact applyTransaction_keepsNonces h
  · exact applyFrameTransaction_keepsNonces h

/-! ## The transactions of a block -/

/-- The transactions of a block keep every account above a nonce, each step and all together. -/
private theorem applyTransactions_keepsNonces_steps {env : BlockEnvironment fork}
    {body : BodyState} {transactions : List Transaction} {output : BodyOutput fork}
    (h : applyTransactions env body transactions = .ok output) :
    KeepsNonces fork body.block output.block ∧ ∀ i (hi : i < transactions.length), ∃ before next,
      applyTransactions env body (transactions.take i) = .ok before ∧
      applyBodyTransaction env i before transactions[i] = .ok next ∧
      KeepsNonces fork next.block output.block :=
  applyTransactions_steps (fun a b : BodyOutput fork => KeepsNonces fork a.block b.block)
    (fun _ => KeepsNonces.refl _ _) (fun h h' => h.trans h') applyBodyTransaction_keepsNonces h

/-- A transaction of a block whose signature names a sender runs as a regular transaction. -/
private theorem applyTransactions_step_of_recoverSender {env : BlockEnvironment fork}
    {body : BodyState} {transactions : List Transaction} {output : BodyOutput fork}
    (h : applyTransactions env body transactions = .ok output) {i : Nat}
    (hi : i < transactions.length) {sender : Address}
    (hs : recoverSender fork transactions[i] = .ok sender) : ∃ before next,
      applyTransactions env body (transactions.take i) = .ok before ∧
      applyTransaction env i before transactions[i] = .ok next ∧
      KeepsNonces fork next.block output.block := by
  obtain ⟨before, next, hBefore, hNext, hEnd⟩ := (applyTransactions_keepsNonces_steps h).2 i hi
  exact ⟨before, next, hBefore,
    (applyBodyTransaction_regular hNext (.inr (recoverSender_not_frame hs))).2, hEnd⟩

/-- The transactions of a block keep every account above a nonce. -/
theorem applyTransactions_keepsNonces {env : BlockEnvironment fork} {body : BodyState}
    {transactions : List Transaction} {output : BodyOutput fork}
    (h : applyTransactions env body transactions = .ok output) :
    KeepsNonces fork body.block output.block :=
  (applyTransactions_keepsNonces_steps h).1

/-- Each transaction of a block from an account above `n` at the start has a nonce above `n`. -/
theorem applyTransactions_nonce_gt {env : BlockEnvironment fork} {body : BodyState}
    {transactions : List Transaction} {output : BodyOutput fork} {sender : Address} {n : Nat}
    (h : applyTransactions env body transactions = .ok output)
    (above : NonceAbove fork n ((TransactionState.ofBlock body.block).getAccount sender))
    {tx : Transaction} (mem : tx ∈ transactions) (hs : recoverSender fork tx = .ok sender) :
    n < tx.nonce.toNat := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp mem
  obtain ⟨before, next, hBefore, hNext, -⟩ := applyTransactions_step_of_recoverSender h hi hs
  obtain ⟨txRun, -⟩ := applyTransaction_steps hNext
  obtain ⟨run, -⟩ := checkInclusion_steps txRun.includedOk
  rw [run.nonceOk, show run.sender = sender from Except.ok.inj (run.senderOk.symm.trans hs)]
  exact (applyTransactions_keepsNonces hBefore sender n above).1

/-- After the transactions of a block, the sender of each is above the nonce of that one. -/
theorem applyTransactions_sender_nonceAbove {env : BlockEnvironment fork} {body : BodyState}
    {transactions : List Transaction} {output : BodyOutput fork} {sender : Address}
    (h : applyTransactions env body transactions = .ok output) {i : Nat}
    (hi : i < transactions.length) (hs : recoverSender fork transactions[i] = .ok sender) :
    NonceAbove fork transactions[i].nonce.toNat
      ((TransactionState.ofBlock output.block).getAccount sender) := by
  obtain ⟨before, next, -, hNext, hEnd⟩ := applyTransactions_step_of_recoverSender h hi hs
  obtain ⟨txRun, rfl⟩ := applyTransaction_steps hNext
  obtain rfl : sender = txRun.included.sender := by
    obtain ⟨run, hrun⟩ := checkInclusion_steps txRun.includedOk
    rw [hrun]
    exact Except.ok.inj (hs.symm.trans run.senderOk)
  apply hEnd
  show NonceAbove fork _ ((TransactionState.ofBlock txRun.body.block).getAccount _)
  rw [BodyState.getAccount_join txRun.bodyOk]
  exact processTransaction_sender_nonceAbove txRun.includedOk txRun.outOk

/-- Of two transactions of one sender in a block, the later one has the higher nonce. -/
theorem applyTransactions_nonce_lt {env : BlockEnvironment fork} {body : BodyState}
    {transactions : List Transaction} {output : BodyOutput fork} {sender : Address}
    (h : applyTransactions env body transactions = .ok output) {i i' : Nat} (lt : i < i')
    (hi' : i' < transactions.length)
    (hs : recoverSender fork (transactions[i]'(Nat.lt_trans lt hi')) = .ok sender)
    (hs' : recoverSender fork transactions[i'] = .ok sender) :
    (transactions[i]'(Nat.lt_trans lt hi')).nonce.toNat < transactions[i'].nonce.toNat := by
  obtain ⟨before, next, hBefore, hNext, -⟩ := applyTransactions_step_of_recoverSender h hi' hs'
  obtain ⟨txRun, -⟩ := applyTransaction_steps hNext
  obtain ⟨run, -⟩ := checkInclusion_steps txRun.includedOk
  have hnonce := run.nonceOk
  rw [show run.sender = sender from Except.ok.inj (run.senderOk.symm.trans hs')] at hnonce
  have hlen : i < (transactions.take i').length := by simp [lt, Nat.lt_trans lt hi']
  have above := applyTransactions_sender_nonceAbove hBefore hlen
    (by rw [List.getElem_take]; exact hs)
  rw [List.getElem_take] at above
  rw [hnonce]
  exact above.1

/-! ## The other steps of a block -/

/-- From Cancun, a system call keeps every account above a nonce. -/
theorem systemCall_nonceAbove {env : BlockEnvironment fork} {block : BlockState}
    {target : Address} {data : ByteArray} {out : SystemCallOutput} {address : Address} {n : Nat}
    -- The system calls run code, but only from Cancun, where no nonce above 0 drops.
    (hd : .dencun ≤ fork) (h : systemCall env block target data = .ok out)
    (above : NonceAbove fork n ((TransactionState.ofBlock block).getAccount address)) :
    NonceAbove fork n (out.state.getAccount address) := by
  have before : fork < .dencun → False := fun hlt => absurd hd (Nat.not_le.mpr hlt)
  -- The call runs one message, with either gas meter.
  have keeps : ∀ {Meter : Type} [GasMeter Meter] [LawfulGasMeter Meter] {call : CallOutput},
      processMessageCall (Meter := Meter) env.chainId.toNat (systemMessage env target data)
        (.ofBlock block) (systemSubstate env target) = .ok call →
      NonceAbove fork n (call.state.getAccount address) := by
    intro Meter _ _ call hcall
    have := processMessageCall_keeps (address := address) hcall
      (fun t ht => Option.some.inj ht) (by have := above.1; omega)
      (by simp [TransactionState.ofBlock]) (by simp [systemSubstate, Substate.empty])
      (fun hlt => (before hlt).elim)
    exact ⟨Nat.lt_of_lt_of_le above.1 this.1, fun hlt => (before hlt).elim⟩
  simp only [systemCall_unfold] at h
  split at h <;>
  · obtain ⟨call, hcall, h⟩ := bind_ok_iff.mp h
    cases h
    exact keeps hcall

/-- From Cancun, a system call that joins the body keeps every account above a nonce. -/
private theorem join_systemCall_keepsNonces {env : BlockEnvironment fork} {body body' : BodyState}
    {target : Address} {data : ByteArray} {out : SystemCallOutput} (hd : .dencun ≤ fork)
    (hcall : systemCall env body.block target data = .ok out)
    (hjoin : body.join out.state = .ok body') : KeepsNonces fork body.block body'.block := by
  intro address n above
  rw [BodyState.getAccount_join hjoin]
  exact systemCall_nonceAbove hd hcall above

/-- From Pectra, the request contracts keep every account above a nonce. -/
private theorem readRequests_keepsNonces {env : BlockEnvironment fork} {body : BodyState}
    {result : BodyState × List ByteArray} (h : readRequests env body = .ok result) :
    KeepsNonces fork body.block result.1.block := by
  by_cases hp : .pectra ≤ fork
  · rw [readRequests_of_pectra hp] at h
    refine foldlM_ok_invariant (fun st : BodyState × List ByteArray =>
      KeepsNonces fork body.block st.1.block) ?_ (KeepsNonces.refl _ _) h
    intro st c st' keeps hstep
    obtain ⟨out, hout, hjoin, -⟩ := readRequest_eq_ok hstep
    exact keeps.trans (join_systemCall_keepsNonces (Nat.le_trans (by decide) hp)
      (checkedSystemCall_ok hout).2.1 hjoin)
  · rw [readRequests_of_lt_pectra (Nat.lt_of_not_le hp)] at h
    cases h
    exact KeepsNonces.refl _ _

/-- Each account that the environment lists for EIP-8253 has nonce 0 in a block state.

The EIP asks this of the list, before the first block of the provisional fork. -/
def ListedFresh (env : BlockEnvironment fork) (block : BlockState) : Prop :=
  ∀ address ∈ env.zeroNonceAccounts, ((TransactionState.ofBlock block).getAccount address).nonce = 0

/-- The bump of EIP-8253 keeps every account above a nonce, when the listed accounts are fresh.

A listed account goes from nonce 0, above no nonce, to nonce 1. -/
theorem bumpBody_keepsNonces {env : BlockEnvironment fork} {body body' : BodyState}
    (fresh : ListedFresh env body.block) (h : bumpBody env body = .ok body') :
    KeepsNonces fork body.block body'.block := by
  rcases bumpBody_eq_ok h with rfl | ⟨tx, htx, hjoin⟩
  · exact KeepsNonces.refl _ _
  · intro address n above
    rw [BodyState.getAccount_join hjoin, getAccount_bumpNonces htx]
    split
    · rename_i listed
      have := above.1
      rw [fresh address listed] at this
      omega
    · exact above

/-- The system calls at the start of a block keep every account above a nonce.

The accounts that the block lists for EIP-8253 must have nonce 0 before it. -/
theorem startSystemCalls_keepsNonces {env : BlockEnvironment fork} {parentHash : Hash32}
    {body0 body' : BodyState} (fresh : ListedFresh env body0.block)
    (h : startSystemCalls env parentHash body0 = .ok body') :
    KeepsNonces fork body0.block body'.block := by
  obtain ⟨body, mid, hBump, hFirst, hNoFirst, hSecond, hNoSecond⟩ := startSystemCalls_eq_ok h
  refine (bumpBody_keepsNonces fresh hBump).trans ?_
  have first : KeepsNonces fork body.block mid.block := by
    by_cases hd : .dencun ≤ fork
    · obtain ⟨out, hout, hjoin⟩ := hFirst hd
      exact join_systemCall_keepsNonces hd hout hjoin
    · rw [hNoFirst hd]
      exact KeepsNonces.refl _ _
  by_cases hp : .pectra ≤ fork
  · obtain ⟨out, hout, hjoin⟩ := hSecond hp
    exact first.trans (join_systemCall_keepsNonces (Nat.le_trans (by decide) hp) hout hjoin)
  · rw [hNoSecond hp]
    exact first

/-- The requests of a block keep every account above a nonce. -/
theorem blockRequests_keepsNonces {depositContract : Address} {env : BlockEnvironment fork}
    {body : BodyState} {logs : List Log} {result : BodyState × List ByteArray}
    (h : blockRequests depositContract env body logs = .ok result) :
    KeepsNonces fork body.block result.1.block := by
  obtain ⟨hNoPectra, hPectra⟩ := blockRequests_eq_ok h
  by_cases hp : .pectra ≤ fork
  · obtain ⟨_, read, -, hread, rfl⟩ := hPectra hp
    exact readRequests_keepsNonces (result := read) ((readRequests_of_pectra hp).trans hread)
  · rw [hNoPectra hp]
    exact KeepsNonces.refl _ _

/-- A step that keeps every nonce and every code hash keeps every account above a nonce. -/
private theorem runAsTransaction_keepsNonces {block block' : BlockState}
    {step : TransactionState → Except State.StateError TransactionState}
    (keeps : ∀ tx, step (.ofBlock block) = .ok tx → ∀ address,
      (tx.getAccount address).nonce = ((TransactionState.ofBlock block).getAccount address).nonce ∧
      (tx.getAccount address).codeHash =
        ((TransactionState.ofBlock block).getAccount address).codeHash)
    (h : runAsTransaction block step = .ok block') : KeepsNonces fork block block' := by
  unfold runAsTransaction at h
  obtain ⟨tx, htx, h⟩ := bind_ok_iff.mp h
  cases h
  intro address n above
  obtain ⟨hn, hc⟩ := keeps tx (mapError_ok_iff.mp htx) address
  rw [TransactionState.getAccount_ofBlock_incorporateTxIntoBlock]
  exact ⟨hn ▸ above.1, fun hd => hc.trans (above.2 hd)⟩

/-- The DAO transfer keeps every account above a nonce. -/
theorem daoTransfer_keepsNonces {config : ChainConfig} {number : Nat}
    {start state : BlockState} (h : daoTransfer config fork number start = .ok state) :
    KeepsNonces fork start state := by
  unfold daoTransfer at h
  split at h
  · exact runAsTransaction_keepsNonces (fun _ hdao => applyDaoFork_nonce_codeHash hdao) h
  · cases h
    exact KeepsNonces.refl _ _

/-- The DAO transfer keeps every nonce. -/
theorem daoTransfer_nonce {config : ChainConfig} {number : Nat} {start state : BlockState}
    (h : daoTransfer config fork number start = .ok state) (address : Address) :
    ((TransactionState.ofBlock state).getAccount address).nonce =
      ((TransactionState.ofBlock start).getAccount address).nonce := by
  unfold daoTransfer at h
  split at h
  · obtain ⟨tx, htx, rfl⟩ := runAsTransaction_eq_ok h
    rw [TransactionState.getAccount_ofBlock_incorporateTxIntoBlock]
    exact (applyDaoFork_nonce_codeHash htx address).1
  · cases h
    rfl

/-- The rewards of a block keep every account above a nonce. -/
theorem runAsTransaction_payRewards_keepsNonces {block block' : BlockState} {coinbase : Address}
    {number : Nat} {ommers : List (Address × Nat)}
    (h : runAsTransaction block (fun tx => payRewards fork tx coinbase number ommers) =
      .ok block') :
    KeepsNonces fork block block' :=
  runAsTransaction_keepsNonces (fun _ hp address => payRewards_nonce_codeHash hp address) h

/-! ## The body of a block -/

/-- The body of a block runs its transactions between steps that keep the nonces. -/
private theorem applyBody_split {config : ChainConfig} {env : BlockEnvironment fork}
    {block : Block fork Transaction} {start : BlockState} {output : BlockOutput fork}
    (h : applyBody config env block start = .ok output) :
    ∃ body txs, (ListedFresh env start → KeepsNonces fork start body.block) ∧
      applyTransactions env body block.transactions = .ok txs ∧
      KeepsNonces fork txs.block output.block := by
  obtain ⟨run, rfl⟩ := applyBody_steps h
  -- The DAO transfer changes only balances, so the listed accounts stay fresh.
  refine ⟨run.started, run.txs, fun fresh => (daoTransfer_keepsNonces run.transferredOk).trans
    (startSystemCalls_keepsNonces (fun address listed => by
      rw [← fresh address listed]
      exact daoTransfer_nonce run.transferredOk address) run.startedOk), run.txsOk, ?_⟩
  -- The withdrawals change only balances.
  have withdrawals : KeepsNonces fork run.txs.block run.withdrawn.block := by
    by_cases hShapella : .shapella ≤ fork
    · obtain ⟨_, htx, hj⟩ := run.withdrawnOk hShapella
      intro address n above
      rw [BodyState.getAccount_join hj]
      obtain ⟨-, hn, hc⟩ := TransactionState.getAccount_foldlM_createEther _ _ _ htx address
      exact ⟨hn ▸ above.1, fun hd => hc.trans (above.2 hd)⟩
    · rw [run.withdrawnBefore hShapella]
      exact KeepsNonces.refl _ _
  -- The rewards change only balances.
  exact withdrawals.trans ((blockRequests_keepsNonces (result := (run.requested, _))
    run.requestedOk).trans (runAsTransaction_payRewards_keepsNonces run.rewardedOk))

/-- The body of a block keeps every account above a nonce. -/
theorem applyBody_keepsNonces {config : ChainConfig} {env : BlockEnvironment fork}
    {block : Block fork Transaction} {start : BlockState} {output : BlockOutput fork}
    (fresh : ListedFresh env start)
    (h : applyBody config env block start = .ok output) :
    KeepsNonces fork start output.block := by
  obtain ⟨_, _, before, htxs, after⟩ := applyBody_split h
  exact (before fresh).trans ((applyTransactions_keepsNonces htxs).trans after)

/-- Each transaction of a body from an account above `n` at the start has a nonce above `n`. -/
theorem applyBody_nonce_gt {config : ChainConfig} {env : BlockEnvironment fork}
    {block : Block fork Transaction} {start : BlockState} {output : BlockOutput fork}
    {sender : Address} {n : Nat}
    (fresh : ListedFresh env start) (h : applyBody config env block start = .ok output)
    (above : NonceAbove fork n ((TransactionState.ofBlock start).getAccount sender))
    {tx : Transaction} (mem : tx ∈ block.transactions) (hs : recoverSender fork tx = .ok sender) :
    n < tx.nonce.toNat := by
  obtain ⟨_, _, before, htxs, -⟩ := applyBody_split h
  exact applyTransactions_nonce_gt htxs (before fresh sender n above) mem hs

/-- After a body, the sender of each transaction is above the nonce of that transaction. -/
theorem applyBody_sender_nonceAbove {config : ChainConfig} {env : BlockEnvironment fork}
    {block : Block fork Transaction} {start : BlockState} {output : BlockOutput fork}
    {sender : Address} (h : applyBody config env block start = .ok output) {i : Nat}
    (hi : i < block.transactions.length)
    (hs : recoverSender fork block.transactions[i] = .ok sender) :
    NonceAbove fork block.transactions[i].nonce.toNat
      ((TransactionState.ofBlock output.block).getAccount sender) := by
  obtain ⟨_, _, -, htxs, after⟩ := applyBody_split h
  exact after sender _ (applyTransactions_sender_nonceAbove htxs hi hs)

/-- Of two transactions of one sender in a body, the later one has the higher nonce. -/
theorem applyBody_nonce_lt {config : ChainConfig} {env : BlockEnvironment fork}
    {block : Block fork Transaction} {start : BlockState} {output : BlockOutput fork}
    {sender : Address} (h : applyBody config env block start = .ok output) {i i' : Nat}
    (lt : i < i') (hi' : i' < block.transactions.length)
    (hs : recoverSender fork (block.transactions[i]'(Nat.lt_trans lt hi')) = .ok sender)
    (hs' : recoverSender fork block.transactions[i'] = .ok sender) :
    (block.transactions[i]'(Nat.lt_trans lt hi')).nonce.toNat <
      block.transactions[i'].nonce.toNat := by
  obtain ⟨_, _, -, htxs, -⟩ := applyBody_split h
  exact applyTransactions_nonce_lt htxs lt hi' hs hs'

/-- Each transaction of a block that enters its body has a sender that its signature names.

From Hegotá, the block must hold no frame transaction. -/
theorem applyBody_exists_recoverSender {config : ChainConfig} {env : BlockEnvironment fork}
    {block : Block fork Transaction} {start : BlockState} {output : BlockOutput fork}
    (regular : fork < .hegota ∨ ∀ tx ∈ block.transactions, tx.isFrame = false)
    (h : applyBody config env block start = .ok output) {tx : Transaction}
    (mem : tx ∈ block.transactions) : ∃ sender, recoverSender fork tx = .ok sender := by
  obtain ⟨_, _, _, _, _, -, -, htxs, -⟩ := applyBody_eq_ok h
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp mem
  obtain ⟨_, _, -, hNext, -⟩ := (applyTransactions_keepsNonces_steps htxs).2 i hi
  obtain ⟨txRun, -⟩ := applyTransaction_steps (applyBodyTransaction_regular hNext
    (regular.imp_right fun hall => hall _ (List.getElem_mem hi))).2
  obtain ⟨run, -⟩ := checkInclusion_steps txRun.includedOk
  exact ⟨run.sender, run.senderOk⟩

/-! ## A chain of blocks -/

/-- The account at `address` in the state of a chain. -/
def BlockChain.account (chain : BlockChain) (address : Address) : Account :=
  (TransactionState.ofBlock ⟨chain.state, ∅, ∅, ∅, ∅⟩).getAccount address

/-- A block that passes its transition runs its body on the state of its chain.

Its environment lists the accounts of EIP-8253 for the block and its parent.

The state after it reads each account as the body leaves it. -/
theorem stateTransition_body {chain : BlockChain} {block : Block fork Transaction}
    {checkSeal : Bool} {post : State} (h : stateTransition chain block checkSeal = .ok post) :
    ∃ env output, applyBody chain.config env block ⟨chain.state, ∅, ∅, ∅, ∅⟩ = .ok output ∧
      env.zeroNonceAccounts = zeroNonceAccountsAt chain.config fork chain.parentFork ∧
      ∀ address, (TransactionState.ofBlock ⟨post, ∅, ∅, ∅, ∅⟩).getAccount address =
        (TransactionState.ofBlock output.block).getAccount address := by
  obtain ⟨run, rfl⟩ := stateTransition_steps h
  obtain ⟨_, -, hbody, -⟩ := runBody_eq_ok.mp run.bodyOk
  exact ⟨_, run.body.output, hbody, rfl,
    State.BlockState.getAccount_applyChanges run.body.output.block⟩

/-- A run of blocks from a chain.

Each block passes its transition on the chain after the blocks before it.

Each block that lists accounts for EIP-8253 finds them with nonce 0. -/
inductive ChainRun : BlockChain → List ((fork : Fork) × Block fork Transaction) → Prop
  /-- No block. -/
  | nil (chain : BlockChain) : ChainRun chain []
  /-- A block that passes its transition, then a run from the chain after it. -/
  | cons {chain : BlockChain} {fork : Fork} {block : Block fork Transaction}
      {post : State} {rest : List ((fork : Fork) × Block fork Transaction)} (checkSeal : Bool)
      (transition : stateTransition chain block checkSeal = .ok post)
      -- Each account that the block lists for EIP-8253 has nonce 0 before it, as the EIP asks.
      --
      -- Only the first block of the provisional fork lists accounts.
      --
      -- It is an assumption for when that fork runs: until then the transition fails there.
      (fresh : ∀ address ∈ zeroNonceAccountsAt chain.config fork chain.parentFork,
        (chain.account address).nonce = 0)
      -- The next chain is the chain after the block.
      --
      -- It holds the state after the block, and the block as its last recent block.
      --
      -- Its configuration is that of the chain before.
      --
      -- Its older recent blocks are the last 254 of the chain before.
      (tail : ChainRun (chain.addBlock block post) rest) :
      ChainRun chain (⟨fork, block⟩ :: rest)

/-- Each block of a run comes before Hegotá, or holds no frame transaction. -/
def RunRegular (blocks : List ((fork : Fork) × Block fork Transaction)) : Prop :=
  ∀ entry ∈ blocks, entry.1 < .hegota ∨ ∀ tx ∈ entry.2.transactions, tx.isFrame = false

/-- A run of the given blocks from one chain to another, with a seal choice at each step. -/
inductive ChainRunTo : BlockChain → List ((fork : Fork) × Block fork Transaction) →
    BlockChain → Prop
  /-- An empty run leaves the chain unchanged. -/
  | nil (chain : BlockChain) : ChainRunTo chain [] chain
  /-- The next block passes its transition and the run continues from the resulting chain. -/
  | cons {chain last : BlockChain} {fork : Fork} {block : Block fork Transaction}
      {post : State} {rest : List ((fork : Fork) × Block fork Transaction)} (checkSeal : Bool)
      (transition : stateTransition chain block checkSeal = .ok post)
      -- Each account that the block lists for EIP-8253 has nonce 0 before it, as in a run.
      (fresh : ∀ address ∈ zeroNonceAccountsAt chain.config fork chain.parentFork,
        (chain.account address).nonce = 0)
      (tail : ChainRunTo (chain.addBlock block post) rest last) :
      ChainRunTo chain (⟨fork, block⟩ :: rest) last

/-- Forget the final chain of the run. -/
theorem ChainRunTo.chainRun {chain last : BlockChain}
    {blocks : List ((fork : Fork) × Block fork Transaction)} (run : ChainRunTo chain blocks last) :
    ChainRun chain blocks := by
  induction run with
  | nil => exact .nil _
  | cons checkSeal transition fresh _ ih => exact .cons checkSeal transition fresh ih

/-- A run of blocks ends at some chain. -/
theorem ChainRun.exists_chainRunTo {chain : BlockChain}
    {blocks : List ((fork : Fork) × Block fork Transaction)} (run : ChainRun chain blocks) :
    ∃ last, ChainRunTo chain blocks last := by
  induction run with
  | nil chain => exact ⟨chain, .nil chain⟩
  | cons checkSeal transition fresh _ ih =>
    obtain ⟨last, tail⟩ := ih
    exact ⟨last, .cons checkSeal transition fresh tail⟩

/-- A run of blocks is a run to some final chain. -/
theorem ChainRun.iff_exists_chainRunTo {chain : BlockChain}
    {blocks : List ((fork : Fork) × Block fork Transaction)} :
    ChainRun chain blocks ↔ ∃ last, ChainRunTo chain blocks last :=
  ⟨ChainRun.exists_chainRunTo, fun ⟨_, run⟩ => run.chainRun⟩

/-- The first `i` blocks reach a chain on which the block at position `i` passes its transition.

The rest of the run goes from the chain after that block to the end of the run. -/
theorem ChainRunTo.exists_split {chain last : BlockChain}
    {blocks : List ((fork : Fork) × Block fork Transaction)} (run : ChainRunTo chain blocks last)
    {i : Nat} {fork : Fork} {block : Block fork Transaction}
    (hAt : blocks[i]? = some ⟨fork, block⟩) :
    ∃ before checkSeal post, ChainRunTo chain (blocks.take i) before ∧
      stateTransition before block checkSeal = .ok post ∧
      ChainRunTo (before.addBlock block post) (blocks.drop (i + 1)) last := by
  induction run generalizing i with
  | nil => simp at hAt
  | @cons chain _ f b post rest checkSeal transition fresh tail ih =>
    cases i with
    | zero =>
      -- At the first position the prefix is empty and the tail is the entire suffix.
      simp only [List.getElem?_cons_zero, Option.some.injEq, Sigma.mk.injEq] at hAt
      obtain ⟨rfl, hBlock⟩ := hAt
      cases eq_of_heq hBlock
      exact ⟨chain, checkSeal, post, .nil _, transition, tail⟩
    | succ j =>
      -- Prepend this transition to the prefix of the tail, keeping the same endpoint.
      obtain ⟨before, checkSeal', post', prefixRun, transition', suffixRun⟩ := ih (i := j) hAt
      exact ⟨before, checkSeal', post', .cons checkSeal transition fresh prefixRun, transition',
        suffixRun⟩

/-- Each block of a run passes its transition on some chain. -/
theorem ChainRun.exists_stateTransition {chain : BlockChain}
    {blocks : List ((fork : Fork) × Block fork Transaction)} (run : ChainRun chain blocks)
    {i : Nat} {fork : Fork} {block : Block fork Transaction}
    (hAt : blocks[i]? = some ⟨fork, block⟩) :
    ∃ chain' checkSeal post, stateTransition chain' block checkSeal = .ok post :=
  let ⟨_, full⟩ := run.exists_chainRunTo
  let ⟨before, checkSeal, post, _, transition, _⟩ := full.exists_split hAt
  ⟨before, checkSeal, post, transition⟩

/-- The transaction at position `j` of the block at position `i`, with the fork of its block. -/
def transactionAt (blocks : List ((fork : Fork) × Block fork Transaction)) (i j : Nat) :
    Option (Fork × Transaction) := do
  let ⟨f, block⟩ ← blocks[i]?
  let tx ← block.transactions[j]?
  return (f, tx)

/-- The transactions of the first block of a run are those of that block, at its fork. -/
private theorem transactionAt_zero {block : Block fork Transaction}
    {rest : List ((fork : Fork) × Block fork Transaction)} {j : Nat} {f : Fork}
    {tx : Transaction} (h : transactionAt (⟨fork, block⟩ :: rest) 0 j = some (f, tx)) :
    f = fork ∧ ∃ hj : j < block.transactions.length, block.transactions[j] = tx := by
  simp only [transactionAt, bind, pure, List.getElem?_cons_zero, Option.bind_some] at h
  cases hj : block.transactions[j]? with
  | none => simp [hj] at h
  | some a =>
    simp only [hj, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨hlt, heq⟩ := List.getElem?_eq_some_iff.mp hj
    exact ⟨rfl, hlt, heq⟩

/-- An account above `n` at the fork of the last block sends later only nonces above `n`. -/
private theorem ChainRun.nonce_gt {chain : BlockChain}
    {blocks : List ((fork : Fork) × Block fork Transaction)} (run : ChainRun chain blocks)
    {parent : RecentBlock} (hlast : chain.recent.getLast? = some parent) {sender : Address}
    {n : Nat} (above : NonceAbove parent.fork n (chain.account sender)) {i j : Nat} {f : Fork}
    {tx : Transaction} (at₁ : transactionAt blocks i j = some (f, tx))
    (hs : recoverSender f tx = .ok sender) : n < tx.nonce.toNat := by
  induction run generalizing parent i with
  | nil => simp [transactionAt] at at₁
  | cons checkSeal transition fresh tail ih =>
    -- The fork of a block is never below the fork of its parent.
    obtain ⟨p, hp, hle⟩ := stateTransition_parent transition
    obtain rfl : p = parent := Option.some.inj (hp.symm.trans hlast)
    -- So the blocks before a block that comes before Cancun also come before Cancun.
    have above' := above.mono hle
    obtain ⟨env, output, hbody, henv, hread⟩ := stateTransition_body transition
    have fresh' : ListedFresh env _ := fun address listed => fresh address (henv ▸ listed)
    cases i with
    | zero =>
      obtain ⟨rfl, hj, rfl⟩ := transactionAt_zero at₁
      exact applyBody_nonce_gt fresh' hbody above' (List.getElem_mem hj) hs
    | succ i =>
      refine ih BlockChain.addBlock_getLast? ?_ at₁
      unfold BlockChain.account
      rw [BlockChain.addBlock_state, hread]
      exact applyBody_keepsNonces fresh' hbody sender n above'

/-- Each transaction of a run of blocks has a sender that its signature names. -/
private theorem ChainRun.exists_recoverSender {chain : BlockChain}
    {blocks : List ((fork : Fork) × Block fork Transaction)} (run : ChainRun chain blocks)
    (regular : RunRegular blocks)
    {i j : Nat} {f : Fork} {tx : Transaction} (at₁ : transactionAt blocks i j = some (f, tx)) :
    ∃ sender, recoverSender f tx = .ok sender := by
  induction run generalizing i with
  | nil => simp [transactionAt] at at₁
  | cons checkSeal transition fresh tail ih =>
    cases i with
    | zero =>
      obtain ⟨rfl, hj, rfl⟩ := transactionAt_zero at₁
      obtain ⟨env, output, hbody, -, -⟩ := stateTransition_body transition
      exact applyBody_exists_recoverSender (regular _ List.mem_cons_self) hbody
        (List.getElem_mem hj)
    | succ i => exact ih (fun entry h => regular entry (List.mem_cons_of_mem _ h)) at₁

/-- Of two transactions of one sender in a run of blocks, the later one has the higher nonce.

The position `(i, j)` is the transaction `j` of the block `i`, and it comes before `(i', j')`. -/
theorem ChainRun.nonce_lt {chain : BlockChain}
    {blocks : List ((fork : Fork) × Block fork Transaction)} (run : ChainRun chain blocks)
    {i j i' j' : Nat} {f f' : Fork} {tx tx' : Transaction} {sender : Address}
    (at₁ : transactionAt blocks i j = some (f, tx))
    (at₂ : transactionAt blocks i' j' = some (f', tx'))
    (hs : recoverSender f tx = .ok sender) (hs' : recoverSender f' tx' = .ok sender)
    (before : i < i' ∨ (i = i' ∧ j < j')) : tx.nonce.toNat < tx'.nonce.toNat := by
  induction run generalizing i i' with
  | nil => simp [transactionAt] at at₁
  | cons checkSeal transition fresh tail ih =>
    obtain ⟨env, output, hbody, henv, hread⟩ := stateTransition_body transition
    cases i with
    | zero =>
      obtain ⟨rfl, hj, rfl⟩ := transactionAt_zero at₁
      cases i' with
      | zero =>
        obtain ⟨rfl, hj', rfl⟩ := transactionAt_zero at₂
        have lt : j < j' := by omega
        exact applyBody_nonce_lt hbody lt hj' hs hs'
      | succ i' =>
        -- After the first copy runs, the nonce of its sender is above the nonce of the copy.
        --
        -- That nonce never drops again, through the rest of the block and every later block.
        refine ChainRun.nonce_gt tail BlockChain.addBlock_getLast? ?_ at₂ hs'
        unfold BlockChain.account
        rw [BlockChain.addBlock_state, hread]
        exact applyBody_sender_nonceAbove hbody hj hs
    | succ i =>
      cases i' with
      | zero => omega
      | succ i' => exact ih at₁ at₂ (by omega)

/-- Two positions of a run that hold transactions of one sender with one nonce are one position. -/
theorem ChainRun.eq_of_nonce_eq {chain : BlockChain}
    {blocks : List ((fork : Fork) × Block fork Transaction)} (run : ChainRun chain blocks)
    {i j i' j' : Nat} {f f' : Fork} {tx tx' : Transaction} {sender : Address}
    (at₁ : transactionAt blocks i j = some (f, tx))
    (at₂ : transactionAt blocks i' j' = some (f', tx'))
    (hs : recoverSender f tx = .ok sender) (hs' : recoverSender f' tx' = .ok sender)
    (nonce : tx.nonce = tx'.nonce) : i = i' ∧ j = j' := by
  have same : tx.nonce.toNat = tx'.nonce.toNat := by rw [nonce]
  rcases Nat.lt_trichotomy i i' with lt | rfl | lt
  · exact absurd (run.nonce_lt at₁ at₂ hs hs' (.inl lt)) (by omega)
  · rcases Nat.lt_trichotomy j j' with lt | rfl | lt
    · exact absurd (run.nonce_lt at₁ at₂ hs hs' (.inr ⟨rfl, lt⟩)) (by omega)
    · exact ⟨rfl, rfl⟩
    · exact absurd (run.nonce_lt at₂ at₁ hs' hs (.inr ⟨rfl, lt⟩)) (by omega)
  · exact absurd (run.nonce_lt at₂ at₁ hs' hs (.inl lt)) (by omega)

/-- Two positions of a run of blocks that hold one transaction are one position.

From Hegotá, the blocks must hold no frame transaction. -/
theorem ChainRun.eq_of_transactionAt {chain : BlockChain}
    {blocks : List ((fork : Fork) × Block fork Transaction)} (run : ChainRun chain blocks)
    (regular : RunRegular blocks)
    {i j i' j' : Nat} {f f' : Fork} {tx : Transaction}
    (at₁ : transactionAt blocks i j = some (f, tx))
    (at₂ : transactionAt blocks i' j' = some (f', tx)) : i = i' ∧ j = j' := by
  obtain ⟨sender, hs⟩ := run.exists_recoverSender regular at₁
  obtain ⟨sender', hs'⟩ := run.exists_recoverSender regular at₂
  obtain rfl := recoverSender_eq_of_ok hs hs'
  exact run.eq_of_nonce_eq at₁ at₂ hs hs' rfl

end EthLib.Execution.Blocks
