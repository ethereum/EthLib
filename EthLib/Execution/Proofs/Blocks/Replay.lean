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

The nonces of transactions from one sender rise strictly, including frame transactions.

This concerns one chain. EIP-155 addresses replay across chains.

See [Yellow Paper, section 6][yp] and [EIP-8141, Behavior][frames].

[frames]: https://github.com/ethereum/EIPs/blob/255a0b123e449404e1fa8c732cd14a5afda3ca2b/EIPS/eip-8141.md#behavior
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
  n < account.nonce.toNat ∧ (fork < .dencun → account.codeHash = EMPTY_CODE_HASH)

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
    {n : Nat} (hfork : tx.type.since ≤ fork)
    (h : processTransaction env block included tx = .ok out)
    -- The nonce of the sender is not the greatest nonce of EIP-2681.
    (guard : ((TransactionState.ofBlock block).getAccount included.sender).nonce ≠
      State.MAX_NONCE)
    (above : NonceAbove fork n ((TransactionState.ofBlock block).getAccount address)) :
    NonceAbove fork n (out.state.getAccount address) :=
  -- The other transactions never lower a nonce that is above 0.
  ⟨Nat.lt_of_lt_of_le above.1
      (UInt64.le_iff_toNat_le.mp (processTransaction_nonce_le hfork h guard above.2)),
    -- Before Cancun, that needs an account without code, and the sender keeps none.
    fun hd => processTransaction_codeHash_of_lt_dencun hd hfork h
      (.inl (UInt64.le_iff_toNat_le.mpr (by have := above.1; simp; omega))) (above.2 hd) guard⟩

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
  refine processTransaction_codeHash_of_lt_dencun hd (checkInclusion_type_since_le hcheck) h
    (.inr rfl) ?_ (checkInclusion_sender_nonce_ne hcheck)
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
  show NonceAbove fork n ((TransactionState.ofBlock txRun.body.blockState).getAccount address)
  rw [BodyState.getAccount_joinCall txRun.bodyOk]
  exact processTransaction_nonceAbove (checkInclusion_type_since_le txRun.includedOk) txRun.outOk
    (checkInclusion_sender_nonce_ne txRun.includedOk) above

/-- A frame transaction that enters the body keeps every account above a nonce. -/
theorem applyFrameTransaction_keepsNonces {env : BlockEnvironment fork} {index : Nat}
    {before after : BodyOutput fork} {tx : FrameTransactions.FrameTransaction}
    (h : applyFrameTransaction (N := Except BlockError) env index before tx = .ok after) :
    KeepsNonces fork before.block after.block := by
  obtain ⟨included, out, hcheck, hout, hjoin, -⟩ := applyFrameTransaction_eq_ok h
  intro address n above
  show NonceAbove fork n ((TransactionState.ofBlock after.body.blockState).getAccount address)
  rw [BodyState.getAccount_joinCall hjoin]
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
    -- The transactions run from `body` and give `output`.
    (h : applyTransactions env body transactions = .ok output) :
    -- They keep the nonces from the body to the output.
    KeepsNonces fork body.blockState output.block ∧
      -- Each transaction `i` runs after those before it, and the rest keep the nonces after it.
      ∀ i (hi : i < transactions.length), ∃ before next,
      applyTransactions env body (transactions.take i) = .ok before ∧
      applyBodyTransaction env i before transactions[i] = .ok next ∧
      KeepsNonces fork next.block output.block :=
  applyTransactions_steps (fun a b : BodyOutput fork => KeepsNonces fork a.block b.block)
    (fun _ => KeepsNonces.refl _ _) (fun h h' => h.trans h') applyBodyTransaction_keepsNonces h

/-- The sender and nonce that a transaction uses at inclusion. -/
inductive SendsAtNonce (fork : Fork) : Transaction → Address → Nat → Prop
  /-- The signature recovers the sender of an ordinary transaction. -/
  | regular {tx : Transaction} {sender : Address} (h : recoverSender fork tx = .ok sender) :
      SendsAtNonce fork tx sender tx.nonce.toNat
  /-- A frame transaction carries its sender and nonce directly. -/
  | frame (tx : FrameTransactions.FrameTransaction) :
      SendsAtNonce fork (.frame tx) tx.sender tx.nonce.toNat

/-- The sender and nonce agree even if the two occurrences are at different forks. -/
private theorem SendsAtNonce.unique {f : Fork} {tx : Transaction} {a b : Address} {m n : Nat}
    (h : SendsAtNonce fork tx a m) (h' : SendsAtNonce f tx b n) : a = b ∧ m = n := by
  cases h with
  | regular hs =>
    cases h' with
    | regular hs' => exact ⟨recoverSender_eq_of_ok hs hs', rfl⟩
    | frame => cases recoverSender_not_frame hs
  | frame =>
    cases h' with
    | regular hs' => cases recoverSender_not_frame hs'
    | frame => exact ⟨rfl, rfl⟩

/-- A transaction of either kind consumes its sender's current nonce. -/
private theorem applyBodyTransaction_sender_nonce {env : BlockEnvironment fork} {index : Nat}
    {before after : BodyOutput fork} {tx : Transaction}
    (h : applyBodyTransaction env index before tx = .ok after) :
    ∃ sender n, SendsAtNonce fork tx sender n ∧
      n = ((TransactionState.ofBlock before.block).getAccount sender).nonce.toNat ∧
      NonceAbove fork n ((TransactionState.ofBlock after.block).getAccount sender) := by
  rcases applyBodyTransaction_cases h with ⟨-, regular⟩ | ⟨frame, rfl, since, frames⟩
  · obtain ⟨step, rfl⟩ := applyTransaction_steps regular
    obtain ⟨run, included⟩ := checkInclusion_steps step.includedOk
    refine ⟨_, _, .regular run.senderOk, run.nonceOk, ?_⟩
    show NonceAbove fork _ ((TransactionState.ofBlock step.body.blockState).getAccount _)
    rw [BodyState.getAccount_joinCall step.bodyOk]
    have above := processTransaction_sender_nonceAbove step.includedOk step.outOk
    rw [included] at above
    exact above
  · obtain ⟨included, out, check, exec, join, -⟩ := applyFrameTransaction_eq_ok frames
    have nonce := (checkFrameNonce_eq_ok_iff _ _).mp (checkFrameInclusion_checkFrameNonce check)
    refine ⟨_, _, .frame frame, nonce.symm, ?_⟩
    show NonceAbove fork _ ((TransactionState.ofBlock after.body.blockState).getAccount _)
    rw [BodyState.getAccount_joinCall join]
    exact ⟨processFrameTransaction_nonce_lt check exec,
      fun hd => absurd (Nat.lt_of_lt_of_le hd (by decide)) (Nat.not_lt.mpr since)⟩

/-- The sender holds the transaction nonce before its turn and a higher nonce at the end. -/
private theorem applyTransactions_position
    {env : BlockEnvironment fork} {body : BodyState} {txs : List Transaction}
    -- The transactions run from the body state to the output.
    {output : BodyOutput fork} (h : applyTransactions env body txs = .ok output)
    -- The selected transaction lies in that list.
    {i : Nat} (hi : i < txs.length) :
    -- That transaction has a sender and nonce.
    ∃ sender n before, SendsAtNonce fork txs[i] sender n ∧
      -- The preceding transactions run from the same state.
      applyTransactions env body (txs.take i) = .ok before ∧
      -- Their output gives the nonce at inclusion.
      n = ((TransactionState.ofBlock before.block).getAccount sender).nonce.toNat ∧
      -- The sender ends above that nonce.
      NonceAbove fork n ((TransactionState.ofBlock output.block).getAccount sender) := by
  obtain ⟨before, _, earlierRun, step, suffix⟩ := (applyTransactions_keepsNonces_steps h).2 i hi
  obtain ⟨sender, n, sent, nonce, above⟩ := applyBodyTransaction_sender_nonce step
  exact ⟨sender, n, before, sent, earlierRun, nonce, suffix sender n above⟩

/-- The transactions of a block keep every account above a nonce. -/
theorem applyTransactions_keepsNonces {env : BlockEnvironment fork} {body : BodyState}
    {transactions : List Transaction} {output : BodyOutput fork}
    (h : applyTransactions env body transactions = .ok output) :
    KeepsNonces fork body.blockState output.block :=
  (applyTransactions_keepsNonces_steps h).1

/-- A position with a given sender and nonce leaves the sender above that nonce. -/
private theorem applyTransactions_above {env : BlockEnvironment fork} {body : BodyState}
    {txs : List Transaction} {output : BodyOutput fork} {sender : Address} {n : Nat}
    (h : applyTransactions env body txs = .ok output) {i : Nat} (hi : i < txs.length)
    (sent : SendsAtNonce fork txs[i] sender n) :
    NonceAbove fork n ((TransactionState.ofBlock output.block).getAccount sender) := by
  obtain ⟨_, _, _, actual, -, -, above⟩ := applyTransactions_position h hi
  obtain ⟨rfl, rfl⟩ := actual.unique sent
  exact above

/-- Earlier positions of this sender have lower nonces, as does any bound at the start. -/
private theorem applyTransactions_before
    {env : BlockEnvironment fork} {body : BodyState} {txs : List Transaction}
    -- The transactions run to completion.
    {output : BodyOutput fork} (h : applyTransactions env body txs = .ok output)
    -- The selected transaction has sender and nonce as given.
    {sender : Address} {n m j : Nat} (hj : j < txs.length)
    (sent : SendsAtNonce fork txs[j] sender n)
    -- The sender starts above m or sends at m at an earlier position.
    (lower : NonceAbove fork m ((TransactionState.ofBlock body.blockState).getAccount sender) ∨
      ∃ i, ∃ lt : i < j, SendsAtNonce fork (txs[i]'(Nat.lt_trans lt hj)) sender m) :
    -- The selected nonce exceeds m.
    m < n := by
  obtain ⟨_, _, before, actual, earlierRun, nonce, -⟩ := applyTransactions_position h hj
  obtain ⟨rfl, rfl⟩ := sent.unique actual
  rw [nonce]
  rcases lower with above | ⟨i, lt, earlier⟩
  · exact (applyTransactions_keepsNonces earlierRun _ _ above).1
  · have hi : i < (txs.take j).length := by simp [lt, Nat.lt_trans lt hj]
    exact (applyTransactions_above earlierRun hi (by rw [List.getElem_take]; exact earlier)).1

/-- Each transaction of a block from an account above `n` at the start has a nonce above `n`. -/
theorem applyTransactions_nonce_gt {env : BlockEnvironment fork} {body : BodyState}
    {transactions : List Transaction} {output : BodyOutput fork} {sender : Address} {n : Nat}
    (h : applyTransactions env body transactions = .ok output)
    (above : NonceAbove fork n ((TransactionState.ofBlock body.blockState).getAccount sender))
    {tx : Transaction} (mem : tx ∈ transactions) (hs : recoverSender fork tx = .ok sender) :
    n < tx.nonce.toNat := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp mem
  exact applyTransactions_before h hi (.regular hs) (.inl above)

/-- After the transactions of a block, the sender of each is above the nonce of that one. -/
theorem applyTransactions_sender_nonceAbove {env : BlockEnvironment fork} {body : BodyState}
    {transactions : List Transaction} {output : BodyOutput fork} {sender : Address}
    (h : applyTransactions env body transactions = .ok output) {i : Nat}
    (hi : i < transactions.length) (hs : recoverSender fork transactions[i] = .ok sender) :
    NonceAbove fork transactions[i].nonce.toNat
      ((TransactionState.ofBlock output.block).getAccount sender) :=
  applyTransactions_above h hi (.regular hs)

/-- Of two transactions of one sender in a block, the later one has the higher nonce. -/
theorem applyTransactions_nonce_lt {env : BlockEnvironment fork} {body : BodyState}
    {transactions : List Transaction} {output : BodyOutput fork} {sender : Address}
    (h : applyTransactions env body transactions = .ok output) {i i' : Nat} (lt : i < i')
    (hi' : i' < transactions.length)
    (hs : recoverSender fork (transactions[i]'(Nat.lt_trans lt hi')) = .ok sender)
    (hs' : recoverSender fork transactions[i'] = .ok sender) :
    (transactions[i]'(Nat.lt_trans lt hi')).nonce.toNat < transactions[i'].nonce.toNat :=
  applyTransactions_before h hi' (.regular hs') (.inr ⟨i, lt, .regular hs⟩)

/-! ## The other steps of a block -/

/-- From Cancun, a system call keeps every account above a nonce. -/
theorem systemCall_nonceAbove {env : BlockEnvironment fork} {block : BlockState}
    {target : Address} {data : ByteArray} {out : SystemCallOutput} {address : Address} {n : Nat}
    -- The system calls run code, but only from Cancun, where no nonce above 0 drops.
    (hd : .dencun ≤ fork) (h : systemCall env block target data = .ok out)
    (above : NonceAbove fork n ((TransactionState.ofBlock block).getAccount address)) :
    NonceAbove fork n (out.postState.getAccount address) := by
  have before : fork < .dencun → False := fun hlt => absurd hd (Nat.not_le.mpr hlt)
  -- The call runs one message, with either gas meter.
  have keeps : ∀ {Meter : Type} [GasMeter Meter] [LawfulGasMeter Meter] {call : CallOutput},
      processMessageCall (Meter := Meter) env.chainId.toNat (systemMessage env target data)
        (.ofBlock block) (systemSubstate env target) = .ok call →
      NonceAbove fork n (call.state.getAccount address) := by
    intro Meter _ _ call hcall
    have := processMessageCall_keeps (address := address) hcall
      (fun t ht => Option.some.inj ht)
      (UInt64.le_iff_toNat_le.mpr (by have := above.1; simp; omega))
      (by simp [TransactionState.ofBlock]) (by simp [systemSubstate, Substate.empty])
      (fun hlt => (before hlt).elim)
    exact ⟨Nat.lt_of_lt_of_le above.1 (UInt64.le_iff_toNat_le.mp this.1),
        fun hlt => (before hlt).elim⟩
  simp only [systemCall_unfold] at h
  split at h <;>
  · obtain ⟨call, hcall, h⟩ := bind_ok_iff.mp h
    cases h
    exact keeps hcall

/-- From Cancun, a system call that joins the body keeps every account above a nonce. -/
private theorem joinCall_systemCall_keepsNonces {env : BlockEnvironment fork}
    {body body' : BodyState} {target : Address} {data : ByteArray} {out : SystemCallOutput}
    (hd : .dencun ≤ fork)
    (hcall : systemCall env body.blockState target data = .ok out)
    (hjoin : body.joinCall out.postState = .ok body') :
    KeepsNonces fork body.blockState body'.blockState := by
  intro address n above
  rw [BodyState.getAccount_joinCall hjoin]
  exact systemCall_nonceAbove hd hcall above

/-- From Pectra, the request contracts keep every account above a nonce. -/
private theorem readRequests_keepsNonces {env : BlockEnvironment fork} {body : BodyState}
    {result : RequestsOutput} (h : readRequests env body = .ok result) :
    KeepsNonces fork body.blockState result.body.blockState := by
  by_cases hp : .pectra ≤ fork
  · rw [readRequests_of_pectra hp] at h
    refine foldlM_ok_invariant (fun st : RequestsOutput =>
      KeepsNonces fork body.blockState st.body.blockState) ?_ (KeepsNonces.refl _ _) h
    intro st c st' keeps hstep
    obtain ⟨out, hout, hjoin, -⟩ := readRequest_eq_ok hstep
    exact keeps.trans (joinCall_systemCall_keepsNonces (Nat.le_trans (by decide) hp)
      (checkedSystemCall_ok hout).2.1 hjoin)
  · rw [readRequests_of_lt_pectra (Nat.lt_of_not_le hp)] at h
    cases h
    exact KeepsNonces.refl _ _

/-- The system calls at the start of a block keep every account above a nonce. -/
theorem startSystemCalls_keepsNonces {env : BlockEnvironment fork} {parentHash : Hash32}
    {body body' : BodyState} (h : startSystemCalls env parentHash body = .ok body') :
    KeepsNonces fork body.blockState body'.blockState := by
  obtain ⟨mid, hFirst, hNoFirst, hSecond, hNoSecond⟩ := startSystemCalls_eq_ok h
  have first : KeepsNonces fork body.blockState mid.blockState := by
    by_cases hd : .dencun ≤ fork
    · obtain ⟨out, hout, hjoin⟩ := hFirst hd
      exact joinCall_systemCall_keepsNonces hd hout hjoin
    · rw [hNoFirst hd]
      exact KeepsNonces.refl _ _
  by_cases hp : .pectra ≤ fork
  · obtain ⟨out, hout, hjoin⟩ := hSecond hp
    exact first.trans (joinCall_systemCall_keepsNonces (Nat.le_trans (by decide) hp) hout hjoin)
  · rw [hNoSecond hp]
    exact first

/-- The requests of a block keep every account above a nonce. -/
theorem blockRequests_keepsNonces {depositContract : Address} {env : BlockEnvironment fork}
    {body : BodyState} {logs : List Log} {result : RequestsOutput}
    (h : blockRequests depositContract env body logs = .ok result) :
    KeepsNonces fork body.blockState result.body.blockState := by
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
    ∃ body txs, KeepsNonces fork start body.blockState ∧
      applyTransactions env body block.transactions = .ok txs ∧
      KeepsNonces fork txs.block output.block := by
  obtain ⟨run, rfl⟩ := applyBody_steps h
  -- The DAO transfer changes only balances.
  refine ⟨run.started, run.txs, (daoTransfer_keepsNonces run.transferredOk).trans
    (startSystemCalls_keepsNonces run.startedOk), run.txsOk, ?_⟩
  -- The withdrawals change only balances.
  have withdrawals : KeepsNonces fork run.txs.block run.withdrawn.blockState := by
    by_cases hShapella : .shapella ≤ fork
    · obtain ⟨_, htx, hj⟩ := run.withdrawnOk hShapella
      intro address n above
      rw [BodyState.getAccount_joinCall hj]
      obtain ⟨-, hn, hc⟩ := TransactionState.getAccount_foldlM_createEther _ _ _ htx address
      exact ⟨hn ▸ above.1, fun hd => hc.trans (above.2 hd)⟩
    · rw [run.withdrawnBefore hShapella]
      exact KeepsNonces.refl _ _
  -- The rewards change only balances.
  exact withdrawals.trans ((blockRequests_keepsNonces (result := ⟨run.requested, _⟩)
    run.requestedOk).trans (runAsTransaction_payRewards_keepsNonces run.rewardedOk))

/-- The body of a block keeps every account above a nonce. -/
theorem applyBody_keepsNonces {config : ChainConfig} {env : BlockEnvironment fork}
    {block : Block fork Transaction} {start : BlockState} {output : BlockOutput fork}
    (h : applyBody config env block start = .ok output) :
    KeepsNonces fork start output.block := by
  obtain ⟨_, _, before, htxs, after⟩ := applyBody_split h
  exact before.trans ((applyTransactions_keepsNonces htxs).trans after)

/-- Each transaction of a body from an account above `n` at the start has a nonce above `n`. -/
theorem applyBody_nonce_gt {config : ChainConfig} {env : BlockEnvironment fork}
    {block : Block fork Transaction} {start : BlockState} {output : BlockOutput fork}
    {sender : Address} {n : Nat} (h : applyBody config env block start = .ok output)
    (above : NonceAbove fork n ((TransactionState.ofBlock start).getAccount sender))
    {tx : Transaction} (mem : tx ∈ block.transactions) (hs : recoverSender fork tx = .ok sender) :
    n < tx.nonce.toNat := by
  obtain ⟨_, _, before, htxs, -⟩ := applyBody_split h
  exact applyTransactions_nonce_gt htxs (before sender n above) mem hs

/-- After the body of a block, the sender of each transaction is above the nonce of that one. -/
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
    -- The block, the block state at the start of its body, its output, and a sender.
    {block : Block fork Transaction} {start : BlockState} {output : BlockOutput fork}
    {sender : Address}
    -- The body of the block runs from the start state to the output.
    (h : applyBody config env block start = .ok output)
    -- Two positions of transactions.
    {i i' : Nat}
    -- The first position is before the second.
    (lt : i < i')
    -- The second position is within the transactions of the block.
    (hi' : i' < block.transactions.length)
    -- The transaction at the first position recovers to the sender.
    (hs : recoverSender fork (block.transactions[i]'(Nat.lt_trans lt hi')) = .ok sender)
    -- The transaction at the second position recovers to the same sender.
    (hs' : recoverSender fork block.transactions[i'] = .ok sender) :
    -- The nonce of the first transaction is less than that of the second.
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
  obtain ⟨_, _, -, htxs, -⟩ := applyBody_split h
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

The state after it reads each account as the body leaves it. -/
theorem stateTransition_body {chain : BlockChain} {block : Block fork Transaction}
    {checkSeal : Bool} {post : State} (h : stateTransition chain block checkSeal = .ok post) :
    ∃ env output, applyBody chain.config env block ⟨chain.state, ∅, ∅, ∅, ∅⟩ = .ok output ∧
      ∀ address, (TransactionState.ofBlock ⟨post, ∅, ∅, ∅, ∅⟩).getAccount address =
        (TransactionState.ofBlock output.block).getAccount address := by
  obtain ⟨run, rfl⟩ := stateTransition_steps h
  obtain ⟨_, -, hbody, -⟩ := runBody_eq_ok.mp run.bodyOk
  exact ⟨_, run.body.output, hbody, State.BlockState.getAccount_applyChanges run.body.output.block⟩

/-- A run of blocks from a chain.

Each block passes its transition on the chain after the blocks before it. -/
inductive ChainRun : BlockChain → List ((fork : Fork) × Block fork Transaction) → Prop
  /-- No block. -/
  | nil (chain : BlockChain) : ChainRun chain []
  /-- A block that passes its transition, then a run from the chain after it. -/
  | cons {chain : BlockChain} {fork : Fork} {block : Block fork Transaction}
      {post : State} {rest : List ((fork : Fork) × Block fork Transaction)} (checkSeal : Bool)
      (transition : stateTransition chain block checkSeal = .ok post)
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
      (tail : ChainRunTo (chain.addBlock block post) rest last) :
      ChainRunTo chain (⟨fork, block⟩ :: rest) last

/-- Forget the final chain of the run. -/
theorem ChainRunTo.chainRun {chain last : BlockChain}
    {blocks : List ((fork : Fork) × Block fork Transaction)} (run : ChainRunTo chain blocks last) :
    ChainRun chain blocks := by
  induction run with
  | nil => exact .nil _
  | cons checkSeal transition _ ih => exact .cons checkSeal transition ih

/-- A run of blocks ends at some chain. -/
theorem ChainRun.exists_chainRunTo {chain : BlockChain}
    {blocks : List ((fork : Fork) × Block fork Transaction)} (run : ChainRun chain blocks) :
    ∃ last, ChainRunTo chain blocks last := by
  induction run with
  | nil chain => exact ⟨chain, .nil chain⟩
  | cons checkSeal transition _ ih =>
    obtain ⟨last, tail⟩ := ih
    exact ⟨last, .cons checkSeal transition tail⟩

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
  | @cons chain _ f b post rest checkSeal transition tail ih =>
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
      exact ⟨before, checkSeal', post', .cons checkSeal transition prefixRun, transition',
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
    {tx : Transaction} {m : Nat} (at1 : transactionAt blocks i j = some (f, tx))
    (hs : SendsAtNonce f tx sender m) : n < m := by
  induction run generalizing parent i with
  | nil => simp [transactionAt] at at1
  | cons checkSeal transition tail ih =>
    -- The fork of a block is never below the fork of its parent.
    obtain ⟨p, hp, hle⟩ := stateTransition_parent transition
    obtain rfl : p = parent := Option.some.inj (hp.symm.trans hlast)
    -- So the blocks before a block that comes before Cancun also come before Cancun.
    have above' := above.mono hle
    obtain ⟨env, output, hbody, hread⟩ := stateTransition_body transition
    cases i with
    | zero =>
      obtain ⟨rfl, hj, rfl⟩ := transactionAt_zero at1
      obtain ⟨_, _, before, txs, -⟩ := applyBody_split hbody
      exact applyTransactions_before txs hj hs (.inl (before sender n above'))
    | succ i =>
      refine ih BlockChain.addBlock_getLast? ?_ at1
      unfold BlockChain.account
      rw [BlockChain.addBlock_state, hread]
      exact applyBody_keepsNonces hbody sender n above'

/-- Each position of a chain run has a sender and a nonce, including a frame position. -/
theorem ChainRun.exists_sendsAtNonce {chain : BlockChain}
    {blocks : List ((fork : Fork) × Block fork Transaction)} (run : ChainRun chain blocks)
    {i j : Nat} {f : Fork} {tx : Transaction} (at1 : transactionAt blocks i j = some (f, tx)) :
    ∃ sender n, SendsAtNonce f tx sender n := by
  induction run generalizing i with
  | nil => simp [transactionAt] at at1
  | cons _ transition _ ih =>
    cases i with
    | zero =>
      obtain ⟨rfl, hj, rfl⟩ := transactionAt_zero at1
      obtain ⟨_, _, hbody, -⟩ := stateTransition_body transition
      obtain ⟨_, _, -, txs, -⟩ := applyBody_split hbody
      obtain ⟨_, _, _, sent, -⟩ := applyTransactions_position txs hj
      exact ⟨_, _, sent⟩
    | succ i => exact ih at1

/-- A sender's nonces rise strictly in a run of ordinary and frame transactions. -/
theorem ChainRun.nonce_lt_of_sendsAtNonce {chain : BlockChain}
    -- Each block passes its transition on the chain left by its predecessors.
    {blocks : List ((fork : Fork) × Block fork Transaction)} (run : ChainRun chain blocks)
    -- The positions, transactions, forks, sender and nonces.
    {i j i' j' : Nat} {f f' : Fork} {tx tx' : Transaction} {sender : Address} {n n' : Nat}
    -- The first lookup gives the transaction and its fork.
    (at1 : transactionAt blocks i j = some (f, tx))
    -- The second lookup does the same.
    (at2 : transactionAt blocks i' j' = some (f', tx'))
    -- Both transactions have the same sender.
    (hs : SendsAtNonce f tx sender n) (hs' : SendsAtNonce f' tx' sender n')
    -- The first comes earlier in the chain or in the same block.
    (before : i < i' ∨ (i = i' ∧ j < j')) :
    -- The second has the higher nonce.
    n < n' := by
  induction run generalizing i i' with
  | nil => simp [transactionAt] at at1
  | cons checkSeal transition tail ih =>
    obtain ⟨env, output, hbody, hread⟩ := stateTransition_body transition
    cases i with
    | zero =>
      obtain ⟨rfl, hj, rfl⟩ := transactionAt_zero at1
      obtain ⟨_, _, -, txs, after⟩ := applyBody_split hbody
      cases i' with
      | zero =>
        obtain ⟨rfl, hj', rfl⟩ := transactionAt_zero at2
        have lt : j < j' := by omega
        exact applyTransactions_before txs hj' hs' (.inr ⟨j, lt, hs⟩)
      | succ i' =>
        -- The first transaction leaves the sender above its nonce.
        --
        -- That nonce never drops again, through the rest of the block and every later block.
        refine ChainRun.nonce_gt tail BlockChain.addBlock_getLast? ?_ at2 hs'
        unfold BlockChain.account
        rw [BlockChain.addBlock_state, hread]
        exact after sender n (applyTransactions_above txs hj hs)
    | succ i =>
      cases i' with
      | zero => omega
      | succ i' => exact ih at1 at2 (by omega)

/-- A sender can use a given nonce at only one position of a run. -/
theorem ChainRun.eq_of_sendsAtNonce {chain : BlockChain}
    -- The run can include both ordinary and frame transactions.
    {blocks : List ((fork : Fork) × Block fork Transaction)} (run : ChainRun chain blocks)
    -- The positions, transactions, forks, sender and nonce.
    {i j i' j' : Nat} {f f' : Fork} {tx tx' : Transaction} {sender : Address} {n : Nat}
    -- The first lookup gives the transaction and its fork.
    (at1 : transactionAt blocks i j = some (f, tx))
    -- The second lookup does the same.
    (at2 : transactionAt blocks i' j' = some (f', tx'))
    -- Both transactions use the same sender and nonce.
    (hs : SendsAtNonce f tx sender n) (hs' : SendsAtNonce f' tx' sender n) :
    -- Both indices agree.
    i = i' ∧ j = j' := by
  have forward := run.nonce_lt_of_sendsAtNonce at1 at2 hs hs'
  have backward := run.nonce_lt_of_sendsAtNonce at2 at1 hs' hs
  omega

/-- One transaction occurs at most once, even when the run includes frame transactions. -/
theorem ChainRun.eq_of_same_transaction {chain : BlockChain}
    {blocks : List ((fork : Fork) × Block fork Transaction)} (run : ChainRun chain blocks)
    {i j i' j' : Nat} {f f' : Fork} {tx : Transaction}
    (at1 : transactionAt blocks i j = some (f, tx))
    (at2 : transactionAt blocks i' j' = some (f', tx)) : i = i' ∧ j = j' := by
  obtain ⟨_, _, hs⟩ := run.exists_sendsAtNonce at1
  obtain ⟨_, _, hs'⟩ := run.exists_sendsAtNonce at2
  obtain ⟨rfl, rfl⟩ := hs.unique hs'
  exact run.eq_of_sendsAtNonce at1 at2 hs hs'

/-- Of two transactions of one sender in a run of blocks, the later one has the higher nonce.

The position `(i, j)` is the transaction `j` of the block `i`, and it comes before `(i', j')`. -/
theorem ChainRun.nonce_lt {chain : BlockChain}
    {blocks : List ((fork : Fork) × Block fork Transaction)} (run : ChainRun chain blocks)
    {i j i' j' : Nat} {f f' : Fork} {tx tx' : Transaction} {sender : Address}
    (at₁ : transactionAt blocks i j = some (f, tx))
    (at₂ : transactionAt blocks i' j' = some (f', tx'))
    (hs : recoverSender f tx = .ok sender) (hs' : recoverSender f' tx' = .ok sender)
    (before : i < i' ∨ (i = i' ∧ j < j')) : tx.nonce.toNat < tx'.nonce.toNat :=
  run.nonce_lt_of_sendsAtNonce at₁ at₂ (.regular hs) (.regular hs') before

/-- Two positions of a run that hold transactions of one sender with one nonce are one position. -/
theorem ChainRun.eq_of_nonce_eq {chain : BlockChain}
    {blocks : List ((fork : Fork) × Block fork Transaction)} (run : ChainRun chain blocks)
    {i j i' j' : Nat} {f f' : Fork} {tx tx' : Transaction} {sender : Address}
    (at₁ : transactionAt blocks i j = some (f, tx))
    (at₂ : transactionAt blocks i' j' = some (f', tx'))
    (hs : recoverSender f tx = .ok sender) (hs' : recoverSender f' tx' = .ok sender)
    (nonce : tx.nonce = tx'.nonce) : i = i' ∧ j = j' := by
  have same : tx.nonce.toNat = tx'.nonce.toNat := by rw [nonce]
  exact run.eq_of_sendsAtNonce at₁ at₂ (.regular hs) (same.symm ▸ SendsAtNonce.regular hs')

/-- Two positions of a run of blocks that hold one transaction are one position.

From Hegotá, the blocks must hold no frame transaction. -/
theorem ChainRun.eq_of_transactionAt {chain : BlockChain}
    {blocks : List ((fork : Fork) × Block fork Transaction)} (run : ChainRun chain blocks)
    (regular : RunRegular blocks)
    {i j i' j' : Nat} {f f' : Fork} {tx : Transaction}
    (at₁ : transactionAt blocks i j = some (f, tx))
    (at₂ : transactionAt blocks i' j' = some (f', tx)) : i = i' ∧ j = j' := by
  -- Keep the named argument for callers of the theorem about ordinary transactions.
  have _ := regular
  exact run.eq_of_same_transaction at₁ at₂

end EthLib.Execution.Blocks
