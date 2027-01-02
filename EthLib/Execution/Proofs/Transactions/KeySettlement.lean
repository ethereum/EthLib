module

public import EthLib.Execution.Proofs.Transactions.KeyApproval
public import EthLib.Execution.Proofs.Transactions.KeyDispatch
import EthLib.Execution.Proofs.State.Rebuild

/-!
# Settled state gas for successive native set-key operations

The [key words][set] and receipt statuses determine each frame's [surviving charges][gas].

[set]: https://github.com/ethereum/EIPs/blob/255a0b123e449404e1fa8c732cd14a5afda3ca2b/EIPS/eip-8141.md#set-key-operation
[gas]: https://github.com/ethereum/EIPs/blob/255a0b123e449404e1fa8c732cd14a5afda3ca2b/EIPS/eip-8141.md#state-gas-attribution-and-refills
-/

@[expose] public section

namespace EthLib.Execution.Transactions

open EthLib.Base EthLib.Execution.Evm EthLib.Execution.FrameTransactions EthLib.Execution.State

open EthLib.Cryptography.Hash.Keccak

namespace KeyCharges

/-- A sender frame that requests set-key without a value transfer or atomic batch. -/
def Request (tx : FrameTransaction) (f : Frame) : Prop :=
  f.mode = .sender ∧ tx.resolveTarget f = tx.sender ∧ f.value = 0 ∧
    1 ≤ f.data.size ∧ f.data.extract 0 1 = SET_KEY_SELECTOR ∧ f.flags.atomicBatch = false

/-- Only successful requests change the stored words and their payers. -/
def step (q : KeyCharges) (i : Nat) (f : Frame) (status : FrameStatus) : KeyCharges :=
  if status = .success then
    if h : 53 ≤ f.data.size then
      let words := keyWords (setKeyVerifier f.data h) (f.data.extract 21 f.data.size)
      words.foldl (write i) (q.install i)
    else q
  else q

/-- Read the requests in order, using only the status of each corresponding receipt. -/
def scan (q : KeyCharges) (i : Nat) : List (Frame × FrameStatus) → KeyCharges
  | [] => q
  | (f, status) :: rest => (q.step i f status).scan (i + 1) rest

/-- The charges agree with the storage, journal and receipts at a frame boundary. -/
structure Matches (q : KeyCharges) (sender : Address) (i : Nat) (run : FrameRun) : Prop where
  /-- The payers precede this frame. -/
  valid : q.Valid i
  /-- A first installation need not create an account. -/
  alive : run.state.isAccountAlive sender = true
  /-- Only the first installation can pay for the indicator. -/
  code : (run.state.getAccount sender).codeHash = EMPTY_CODE_HASH ↔ q.indicator = none
  /-- The sender still runs the default code. -/
  native : (run.state.getAccount sender).codeHash = EMPTY_CODE_HASH ∨
    isKeyedAccount .hegota run.state sender = true
  /-- The transaction began with empty slots. -/
  original : ∀ s ∈ slots, run.state.getStorageOriginal sender s = 0
  /-- Each key slot has its last committed value. -/
  current : ∀ s ∈ slots, run.state.getStorage sender s = q.word s
  /-- The journal identifies the payer of every outstanding slot charge. -/
  owners : ∀ s, run.st.owner? sender s = q.owner s
  /-- All refunds have reached their owners. -/
  clear : run.st.refunds = ∅
  /-- There is one receipt per earlier frame. -/
  length : run.receipts.length = i
  /-- Each such receipt covers exactly the charges that remain. -/
  exactGas : ∀ j (h : j < run.receipts.length), run.receipts[j].gasUsed.state = q.charge j

variable {sender : Address} {q : KeyCharges} {i : Nat} {run : FrameRun} {f : Frame}
  {o : FrameOutcome} {env : FrameTxEnv} {be : BlockEnvironment .hegota} {gp : Nat}
  {pc : Address → Option Address}

/-- The current receipt and each refund before the loop applies them. -/
structure Payment (q : KeyCharges) (i : Nat) (f : Frame) (prior : List FrameReceipt)
    (o : FrameOutcome) : Prop where
  /-- No previous receipt has yet been reduced. -/
  earlier : o.run.receipts = prior
  /-- The frame pays for the new charges that it owns. -/
  cost : o.receipt.gasUsed.state = (q.step i f o.receipt.status).charge i
  /-- The new charges fit the frame's own pool. -/
  fits : (q.step i f o.receipt.status).charge i ≤ f.limits.state.toNat
  /-- Each old receipt covers the refund and the remaining charge exactly. -/
  refund : ∀ j (h : j < prior.length),
    (q.step i f o.receipt.status).charge j + o.run.st.refunds.getD j 0 =
      prior[j].gasUsed.state

private theorem Payment.receipts {prior : List FrameReceipt}
    (h : Payment q i f prior o) (len : prior.length = i) :
    o.settle.receipts.length = i + 1 ∧
      ∀ j (hj : j < o.settle.receipts.length),
        o.settle.receipts[j].gasUsed.state = (q.step i f o.receipt.status).charge j := by
  simp only [FrameOutcome.settle, h.earlier, applyRefunds, List.length_append,
    List.length_mapIdx, List.length_cons, List.length_nil, len, true_and]
  intro j hj
  by_cases lt : j < prior.length
  · rw [List.getElem_append_left (by simpa using lt), List.getElem_mapIdx]
    -- The subtraction removes exactly the recorded refund, with no truncation.
    dsimp only
    rw [← h.refund j lt, Nat.add_sub_cancel]
  · have eq : j = i := by omega
    subst j
    rw [List.getElem_append_right (by simp [len])]
    simpa [len] using h.cost

/-- A failure changes only reads and appends a receipt with zero state gas. -/
private theorem failed (h : Matches q sender i run) (gas : Nat) (reads : KeyCheck) :
    let o : FrameOutcome := { run := { run with state := reads.record run.state sender }
                              receipt := failedReceipt gas, refund := 0 }
    Payment q i f run.receipts o ∧
      Matches (q.step i f o.receipt.status) sender (i + 1) o.settle := by
  intro o
  have same : q.step i f o.receipt.status = q := rfl
  have pay : Payment q i f run.receipts o := by
    refine ⟨rfl, h.valid.no_charge.symm, ?_, fun j hj => ?_⟩
    · rw [same, h.valid.no_charge]
      exact Nat.zero_le _
    · rw [same, h.exactGas j hj]
      change q.charge j + run.st.refunds.getD j 0 = _
      simp [h.clear]
  obtain ⟨len, gas⟩ := pay.receipts h.length
  exact ⟨pay, h.valid.next, h.alive, h.code, h.native, h.original, h.current,
    h.owners, rfl, len, gas⟩

private theorem installed {words : List (Bytes32 × U256)} :
    (words.foldl (write i) (q.install i)).indicator ≠ none := by
  have keep (a : KeyCharges) : (words.foldl (write i) a).indicator = a.indicator := by
    induction words generalizing a with
    | nil => rfl
    | cons head tail ih => exact ih (write i a head)
  rw [keep]
  simp [install]

/-- The successful plan and the committed writes describe the very same list of words. -/
private theorem success {paid : KeyPayment} {words : List (Bytes32 × U256)}
    {check reads : KeyCheck}
    -- The sender and its charges agree at entry.
    (h : Matches q env.tx.sender i run)
    -- The default indicator and empty code have different hashes.
    (indicator : keccak256 (ecdsaDisabledIndicator DEFAULT_ACCOUNT) ≠ EMPTY_CODE_HASH)
    -- The frame contains a verifier and a key.
    (size : 53 ≤ f.data.size)
    -- The plan paid for the proposed words.
    (bill : (priceSetKey .hegota run.state env i f.limits.state.toNat run.st
      run.journal.warmKeys check (keyWords (setKeyVerifier f.data size)
        (f.data.extract 21 f.data.size))).writes = some (paid, words))
    -- The operation committed those writes.
    (stored : storeKey .hegota (reads.record run.state env.tx.sender) env.tx.sender words =
      .ok o.run.state)
    -- The receipt records success.
    (status : o.receipt.status = .success)
    -- The state charge is the amount spent from this frame's pool.
    (used : o.receipt.gasUsed.state = f.limits.state.toNat - paid.pool)
    -- Earlier receipts await their refunds.
    (prev : o.run.receipts = run.receipts)
    -- The journal now records the owners of the paid words.
    (own : o.run.st.owners = paid.st.owners)
    -- It also records the refunds from this frame.
    (refund : o.run.st.refunds = paid.st.refunds) :
    -- This frame pays for exactly the new charges.
    Payment q i f run.receipts o ∧
      -- The settled receipts pay for the surviving charges.
      Matches (q.step i f o.receipt.status) env.tx.sender (i + 1) o.settle := by
  obtain ⟨rfl, owners, pool, refunds⟩ :=
    price h.alive h.code h.valid h.owners h.original h.current h.clear bill
  obtain ⟨keyed, live, original, current⟩ :=
    store (q := q.install i) i stored indicator h.native h.current
  -- Read the words once from the successful request.
  have effect : q.step i f o.receipt.status =
      (keyWords (setKeyVerifier f.data size) (f.data.extract 21 f.data.size)).foldl
        (write i) (q.install i) := by
    simp only [status, step, ↓reduceIte, ↓reduceDIte, size]
  rw [← effect] at owners pool refunds current
  have pay : Payment q i f run.receipts o := by
    refine ⟨prev, ?_, ?_, fun j hj => ?_⟩
    · rw [used, ← pool, Nat.add_sub_cancel_left]
    · rw [← pool]
      exact Nat.le_add_left _ _
    · rw [h.exactGas j hj, refund]
      exact refunds j (Nat.ne_of_lt (h.length ▸ hj))
  obtain ⟨len, exactGas⟩ := pay.receipts h.length
  refine ⟨pay, ?_, live, ?_, .inr keyed, ?_, current, ?_, rfl, len, exactGas⟩
  · rw [effect]
    exact h.valid.install.writes _
  · rw [effect]
    exact iff_of_false (codeHash_ne_empty_of_isKeyedAccount keyed) installed
  · exact fun s mem => (congrFun (congrFun original _) s).trans (h.original s mem)
  · intro s
    change o.run.st.owner? env.tx.sender s = _
    rw [← owners s, FrameTxState.owner?, FrameTxState.owner?, own]

private theorem execute (h : Matches q env.tx.sender i run)
    -- Assumed: the default indicator and empty code have different hashes.
    (indicator : keccak256 (ecdsaDisabledIndicator DEFAULT_ACCOUNT) ≠ EMPTY_CODE_HASH)
    -- The execution gas and warm addresses at entry.
    (gas : Nat) (warm : Std.ExtTreeSet Address) :
    -- The receipt and earlier deductions come from the actual operation.
    let o := executeSetKey .hegota env i f run gas warm
    Payment q i f run.receipts o ∧
      -- Applying them preserves the charge equations.
      Matches (q.step i f o.receipt.status) env.tx.sender (i + 1) o.settle := by
  unfold executeSetKey
  dsimp only
  generalize planEq : prepareSetKey .hegota run.state env i f.data gas f.limits.state.toNat
    run.st run.journal.warmKeys = plan
  unfold applySetKey
  let reads : KeyCheck := { result := none, gasLeft := plan.gasLeft, slots := plan.slots }
  dsimp only
  split
  · exact failed (f := f) h _ reads
  rename_i paid words writes
  split
  · exact failed (f := f) h _ reads
  rename_i written stored
  rw [← planEq] at writes
  unfold prepareSetKey at writes
  split at writes
  · rename_i size
    dsimp only at writes
    split at writes
    · exact success (reads := reads) h indicator size.1 writes stored rfl rfl rfl rfl rfl
    · cases writes
  · cases writes

private theorem advance (h : Matches q env.tx.sender i run)
    -- The frame requests native set-key.
    (request : Request env.tx f)
    -- The sender is outside the precompiles.
    (pre : frameHasPrecompile .hegota pc env.tx.sender = false)
    -- The sender is not a protocol verifier.
    (protocol : isProtocolVerifier .hegota env.tx.sender = false)
    -- Assumed: the default indicator and empty code have different hashes.
    (indicator : keccak256 (ecdsaDisabledIndicator DEFAULT_ACCOUNT) ≠ EMPTY_CODE_HASH)
    -- Execution begins after clearing transient storage.
    (ok : executeFrame .hegota be env gp pc i f
      { run with state := { run.state with transientStorage := ∅ } } = .ok o) :
    -- Each refund is exact.
    Payment q i f run.receipts o ∧
      -- The next frame sees the settled receipts.
      Matches (q.step i f o.receipt.status) env.tx.sender (i + 1) o.settle := by
  obtain ⟨mode, target, value, size, selector, _⟩ := request
  let base := { run with state := { run.state with transientStorage := ∅ } }
  have entry : Matches q env.tx.sender i base :=
    ⟨h.valid, h.alive, h.code, h.native, h.original, h.current, h.owners, h.clear,
      h.length, h.exactGas⟩
  rw [executeFrame_dispatch_setKey mode target value size selector pre protocol entry.native] at ok
  split at ok
  · cases ok
    exact failed (f := f) entry _ { result := none, gasLeft := 0, slots := [] }
  · cases ok
    have seen : Matches q env.tx.sender i
        { base with state := base.state.recordAccountRead env.tx.sender } :=
      ⟨h.valid, h.alive, h.code, h.native, h.original, h.current, h.owners, h.clear,
        h.length, h.exactGas⟩
    exact execute (env := env) (f := f) seen indicator _ _

/-- Each actual execution pays its own charges and deducts exactly the earlier owners' refunds. -/
inductive Payments (be : BlockEnvironment .hegota) (env : FrameTxEnv) (gp : Nat)
    (pc : Address → Option Address) :
    KeyCharges → Nat → FrameRun → List Frame → FrameRun → Prop where
  /-- No frames remain to change the receipts. -/
  | nil {q : KeyCharges} {i : Nat} {run : FrameRun} : Payments be env gp pc q i run [] run
  /-- The loop applies the refunds before the next frame enters. -/
  | cons {q : KeyCharges} {i : Nat} {run : FrameRun} {f : Frame} {fs : List Frame}
      {o : FrameOutcome} {final : FrameRun}
      (executed : executeFrame .hegota be env gp pc i f
        { run with state := { run.state with transientStorage := ∅ } } = .ok o)
      (entry : Matches q env.tx.sender i run)
      (paid : Payment q i f run.receipts o)
      (rest : Payments be env gp pc (q.step i f o.receipt.status) (i + 1) o.settle fs final) :
      Payments be env gp pc q i run (f :: fs) final

private theorem statuses (h : Payment q i f run.receipts o) :
    o.settle.receipts.map (·.status) = run.receipts.map (·.status) ++ [o.receipt.status] := by
  simp only [FrameOutcome.settle, h.earlier, applyRefunds, List.map_append, List.map_cons,
    List.map_nil]
  congr 1
  apply List.ext_getElem
  · simp
  · intros
    simp only [List.getElem_map, List.getElem_mapIdx]

private theorem suffix {fs : List Frame} {final : FrameRun}
    -- Each remaining frame requests native set-key.
    (requests : ∀ f ∈ fs, Request env.tx f)
    -- No precompile takes precedence.
    (pre : frameHasPrecompile .hegota pc env.tx.sender = false)
    -- The sender is not a protocol verifier.
    (protocol : isProtocolVerifier .hegota env.tx.sender = false)
    -- Assumed: the default indicator and empty code have different hashes.
    (indicator : keccak256 (ecdsaDisabledIndicator DEFAULT_ACCOUNT) ≠ EMPTY_CODE_HASH)
    -- Earlier frames have paid their charges.
    (h : Matches q env.tx.sender i run)
    -- The loop runs to completion.
    (ok : runFrames .hegota be env gp pc fs i
      { run, batch := none, skip := false } = .ok final) :
    -- Each execution charges and refunds the correct frames.
    Payments be env gp pc q i run fs final ∧
      -- There is one status per request.
      ∃ results : List FrameStatus, results.length = fs.length ∧
        -- Refunds keep every receipt's status.
        final.receipts.map (·.status) = run.receipts.map (·.status) ++ results ∧
        -- These statuses determine the final charges.
        Matches (q.scan i (fs.zip results)) env.tx.sender (i + fs.length) final := by
  induction fs generalizing i run q with
  | nil =>
    rw [runFrames] at ok
    cases ok
    exact ⟨.nil, [], rfl, by simp, h⟩
  | cons f fs ih =>
    have req := requests f List.mem_cons_self
    obtain ⟨o, hx, -, -, tail⟩ := runFrames_unbatched_step ok req.2.2.2.2.2
    obtain ⟨pay, next⟩ := advance h req pre protocol indicator hx
    obtain ⟨steps, rs, len, eq, finalGas⟩ :=
      ih (fun g hg => requests g (List.mem_cons_of_mem _ hg)) next tail
    refine ⟨.cons hx h pay steps, o.receipt.status :: rs, by simp [len], ?_, ?_⟩
    · rw [eq, statuses (run := run) pay, List.append_assoc]
      rfl
    · rw [List.length_cons, Nat.add_comm fs.length, ← Nat.add_assoc]
      exact finalGas

/-- The charges read from the settled receipts of the sender frames, starting at index `i`. -/
def settled (i : Nat) (fs : List Frame) (receipts : List FrameReceipt) : KeyCharges :=
  ({} : KeyCharges).scan i (fs.zip ((receipts.map (·.status)).drop i))

end KeyCharges

private theorem credit_keeps_key {a b : TransactionState} {sender target : Address} {amount : U256}
    (live : a.getAccount sender ≠ EMPTY_ACCOUNT)
    (ok : a.createEther .hegota target amount = .ok b) :
    b.getAccount sender ≠ EMPTY_ACCOUNT ∧
      ∀ s, b.getStorage sender s = a.getStorage sender s := by
  have kept : b.getAccount sender ≠ EMPTY_ACCOUNT :=
    fun h => live (getAccount_eq_empty_of_createEther ok sender h)
  refine ⟨kept, fun s => ?_⟩
  rw [TransactionState.getStorage_modifyState ok]
  split
  · rename_i gone
    exact (kept (by simp [TransactionState.getAccount, gone.1, gone.2])).elim
  · rfl

/-- After native approval, each set-key receipt pays for exactly its surviving charges. -/
theorem processFrameTransaction_key_charges
    -- A Hegotá frame transaction and its output.
    {be : BlockEnvironment .hegota} {validation : FrameValidation} {env : FrameTxEnv}
    {fees : FrameFees} {baseFee blobBaseFee : Nat} {state : TransactionState}
    {pc : Address → Option Address} {out : FrameTxOutput}
    -- The proofs precede one native approval and the sender's requests.
    {proofs keys : List Frame} {verify : Frame}
    -- These are all the frames in execution order.
    (frames : env.tx.frames = proofs ++ verify :: keys)
    -- Proof frames may use contract verifiers.
    (hp : ∀ f ∈ proofs, f.mode = .proof ∧ f.flags.atomicBatch = false)
    -- Verification runs outside a batch.
    (mode : verify.mode = .verify) (nb : verify.flags.atomicBatch = false)
    -- The sender approves its own transaction.
    (target : env.tx.resolveTarget verify = env.tx.sender)
    -- Each remaining frame requests set-key outside a batch.
    (requests : ∀ f ∈ keys, KeyCharges.Request env.tx f)
    -- The sender is outside the precompiles.
    (pre : frameHasPrecompile .hegota pc env.tx.sender = false)
    -- The sender is not a protocol verifier.
    (protocol : isProtocolVerifier .hegota env.tx.sender = false)
    -- The sender has no code.
    (empty : (state.getAccount env.tx.sender).codeHash = EMPTY_CODE_HASH)
    -- Its account already exists.
    (alive : state.isAccountAlive env.tx.sender = true)
    -- All three key slots start at zero in both views.
    (zero : ∀ s ∈ KeyCharges.slots, state.getStorageOriginal env.tx.sender s = 0 ∧
      state.getStorage env.tx.sender s = 0)
    -- Assumed: the default indicator and empty code have different hashes.
    (indicator : keccak256 (ecdsaDisabledIndicator DEFAULT_ACCOUNT) ≠ EMPTY_CODE_HASH)
    -- The transaction completes, even if individual requests fail.
    (ok : processFrameTransaction .hegota be validation env fees baseFee blobBaseFee state pc =
      .ok out) :
    -- The request bytes and settled statuses suffice to identify every owner.
    let start := proofs.length + 1
    let q := KeyCharges.settled start keys out.receipts
    -- Each frame has one receipt.
    out.receipts.length = start + keys.length ∧
      -- The gas in each receipt is the indicator charge plus the surviving slot charges.
      (∀ j (h : j < out.receipts.length), out.receipts[j].gasUsed.state = q.charge j) ∧
      -- The same successful writes determine the final storage, even after both fee credits.
      (∀ s ∈ KeyCharges.slots, out.state.getStorage env.tx.sender s = q.word s) ∧
      -- Recover the actual loop states on either side of the requests.
      ∃ first last : FrameRun,
        runFrames .hegota be env fees.gasPrice pc (proofs ++ [verify]) 0
          (.start env.tx state) = .ok first ∧
        -- Every intervening receipt deduction has a matching charge.
        KeyCharges.Payments be env fees.gasPrice pc {} start first keys last ∧
        -- The transaction returns the loop's receipts.
        last.receipts = out.receipts ∧
        -- Its journal identifies the same owners.
        (∀ s, last.st.owner? env.tx.sender s = q.owner s) := by
  unfold processFrameTransaction at ok
  obtain ⟨last, ran, ok⟩ := bind_ok_iff.mp ok
  rw [frames] at ran
  obtain ⟨first, tail, preOk, len, free, clear, owners, original, current, code, live⟩ :=
    runFrames_key_approval hp mode nb target pre protocol empty alive ran
  have start : KeyCharges.Matches {} env.tx.sender (proofs.length + 1) first := by
    refine ⟨⟨by simp, by simp, by simp⟩, live, iff_of_true code rfl, .inl code, ?_, ?_,
      ?_, clear, len, ?_⟩
    · exact fun s mem => (original s).trans (zero s mem).1
    · exact fun s mem => (current s).trans (zero s mem).2
    · intro s
      simp [FrameTxState.owner?, owners]
    · intro j hj
      rw [free _ (List.getElem_mem hj)]
      simp [KeyCharges.charge, KeyCharges.slots]
  obtain ⟨steps, rs, _, status, finish⟩ :=
    KeyCharges.suffix requests pre protocol indicator start tail
  -- Read the statuses from the final receipts, after every earlier adjustment.
  have result : KeyCharges.Matches
      (KeyCharges.settled (proofs.length + 1) keys last.receipts) env.tx.sender
      (proofs.length + 1 + keys.length) last := by
    unfold KeyCharges.settled
    rw [status, List.drop_append_of_le_length (by simp [len])]
    rw [List.drop_eq_nil_of_le (by simp [len]), List.nil_append]
    exact finish
  -- Neither credit can remove the sender, even if it receives both.
  split at ok
  · obtain ⟨mid, refund, ok⟩ := bind_ok_iff.mp ok
    obtain ⟨paid, tip, ok⟩ := bind_ok_iff.mp ok
    cases ok
    have kept : last.state.getAccount env.tx.sender ≠ EMPTY_ACCOUNT := by
      intro emptyAccount
      have dead := TransactionState.isAccountAlive_eq_false_iff_getAccount_eq_empty.mpr emptyAccount
      rw [result.alive] at dead
      cases dead
    obtain ⟨still, firstCredit⟩ := credit_keeps_key kept (mapError_ok_iff.mp refund)
    obtain ⟨_, lastCredit⟩ := credit_keeps_key still (mapError_ok_iff.mp tip)
    refine ⟨result.length, result.exactGas, ?_, first, last, preOk, steps, rfl, result.owners⟩
    exact fun s mem => (lastCredit s).trans ((firstCredit s).trans (result.current s mem))
  · cases ok

end EthLib.Execution.Transactions
