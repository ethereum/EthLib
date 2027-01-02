module

public import EthLib.Execution.Proofs.Transactions.FrameKey
public import EthLib.Execution.Proofs.Transactions.FrameInclusion
public import EthLib.Execution.Proofs.Transactions.ProofFrame
public import EthLib.Execution.Proofs.Transactions.FrameWarm
import EthLib.Execution.Proofs.Transactions.FrameValidity

/-!
# Gas for two approvals by one keyed sender

The first [key check][key] warms both slots for the [next frame][frames].

[key]: https://github.com/ethereum/EIPs/blob/255a0b123e449404e1fa8c732cd14a5afda3ca2b/EIPS/eip-8141.md#account-key
[frames]: https://github.com/ethereum/EIPs/blob/255a0b123e449404e1fa8c732cd14a5afda3ca2b/EIPS/eip-8141.md#cross-frame-interactions
-/

@[expose] public section

namespace EthLib.Execution.Transactions

open EthLib.Base EthLib.Execution.Evm EthLib.Execution.Evm.GasCosts
open EthLib.Execution.FrameTransactions EthLib.Execution.State

variable {fork : Fork} {block : BlockEnvironment fork} {env : FrameTxEnv}
  {pc : Address → Option Address} {gp : Nat}

/-- A claim matches the sender's stored verifier and key, which fit in two slots. -/
def TwoSlotClaim (s : TransactionState) (env : FrameTxEnv) : Prop :=
  let word := (s.getStorage env.tx.sender KEY_SLOT.toBeBytes).toBeBytes
  -- The first 20 bytes name the verifier and byte 20 gives the key length.
  let verifier : Address := Vector.ofFn fun i => word[i.val]
  let k := word[20].toNat
  let data := bytesOfVector word ++
    bytesOfVector (s.getStorage env.tx.sender (KEY_SLOT + 1).toBeBytes).toBeBytes
  32 ≤ k ∧ k ≤ 43 ∧ provesKey env verifier (data.extract 21 (21 + k)) = true

/-- A keyed approval pays for the warm sender and both slots, or fails at its own index. -/
private theorem twoSlotApproval
    -- The current frame and the state before it runs.
    {i cost : Nat} {f : Frame} {r : FrameRun} {s : TransactionState} {st : FrameTxState}
    -- This is an unbatched verification.
    (mode : f.mode = .verify) (nb : f.flags.atomicBatch = false)
    -- The scope is nonzero and the frame carries no data.
    (scope : f.flags.toNat % 4 ≠ 0) (empty : f.data.size = 0)
    -- The sender is the target.
    (target : env.tx.resolveTarget f = env.tx.sender)
    -- The sender was already warm.
    (warm : env.tx.sender ∈ r.journal.warmAddresses)
    -- The sender has no precompile.
    (hp : frameHasPrecompile fork pc env.tx.sender = false)
    -- No protocol verifier takes precedence.
    (hv : isProtocolVerifier fork env.tx.sender = false)
    -- The indicator selects the default code.
    (keyed : isKeyedAccount fork r.state env.tx.sender = true)
    -- A claim matches the stored key.
    (claim : TwoSlotClaim r.state env)
    -- The journal sets the price of the first slot.
    (first : keyReadCost fork r.journal.warmKeys env.tx.sender KEY_SLOT.toBeBytes = cost)
    -- The second slot costs as much as the first.
    (second : keyReadCost fork r.journal.warmKeys env.tx.sender (KEY_SLOT + 1).toBeBytes = cost)
    -- After the key check the requested approval would succeed without spending state gas.
    (grant : attemptApproval fork (r.clearTransient.state.recordAccountRead env.tx.sender)
      { env, index := i, receipts := r.receipts } f.limits.state.toNat r.st (f.flags.toNat % 4) =
        .approved s f.limits.state.toNat st) :
    -- Add the entry charge for the sender to the two storage charges.
    let charge := 100 + cost + cost
    -- A shortfall invalidates the transaction, whatever follows.
    (f.limits.execution.toNat < charge → ∀ rest,
      runFrames fork block env gp pc (f :: rest) i { run := r, batch := none, skip := false } =
        .error (.invalid (.verifyFailed i))) ∧
    -- Otherwise every continuation runs with the recorded approval and its receipt.
    (charge ≤ f.limits.execution.toNat → ∃ next : FrameRun,
      (∀ rest, runFrames fork block env gp pc (f :: rest) i
          { run := r, batch := none, skip := false } =
        runFrames fork block env gp pc rest (i + 1)
          { run := next, batch := none, skip := false }) ∧
      -- The receipt charges the exact price and no state gas.
      next.receipts = applyRefunds r.receipts st.refunds ++
        [{ status := .success, gasUsed := { execution := charge, state := 0 }, logs := [] }] ∧
      -- The approval takes effect with any refills applied.
      next.st = { st with refunds := ∅ } ∧
      -- The reads leave the account values in place.
      next.state.getAccount = s.getAccount ∧ next.state.getCode = s.getCode ∧
      -- Storage is unchanged.
      next.state.getStorage = s.getStorage ∧
      -- Only the sender and the addresses warm at entry remain warm.
      next.journal.warmAddresses = (frameWarm fork block r).insert env.tx.sender ∧
      -- The first slot is warm.
      KEY_SLOT.toBeBytes ∈ next.journal.warmKeys.getD env.tx.sender ∅ ∧
      -- So is the next slot.
      (KEY_SLOT + 1).toBeBytes ∈ next.journal.warmKeys.getD env.tx.sender ∅) := by
  intro charge
  let a := env.tx.sender
  let read := r.clearTransient.state.recordAccountRead a
  let budget := f.limits.execution.toNat
  have entry : accountAccessCost fork (AccessKind.of a (frameWarm fork block r.clearTransient)) =
      100 := by
    have mem : a ∈ frameWarm fork block r.clearTransient :=
      mem_frameWarm_iff.mpr (.inr (.inl warm))
    rw [AccessKind.of, ite_eq_left mem]
    rfl
  have native : isKeyedAccount fork read a = true := keyed
  have code := codeHash_ne_empty_of_isKeyedAccount native
  -- The loop clears transient storage before dispatch.
  have step := fun rest => runFrames.eq_2 fork block env gp pc i
    { run := r, batch := none, skip := false } f rest
  simp only [nb, mode, Bool.false_eq_true, false_and, ↓reduceIte, reduceCtorEq] at step
  dsimp only [read, a] at entry native code
  have dispatch := executeFrame.eq_def fork block env gp pc i f r.clearTransient
  simp only [mode, reduceCtorEq, ↓reduceIte, target, entry, hp, hv, Bool.not_false, native,
    or_true, and_self, beq_eq_false_iff_ne.mpr code, verifyKeyCheck, scope, empty,
    Bool.false_eq_true, ne_eq, not_true_eq_false, or_self, verifyApproval] at dispatch
  -- A frame that cannot pay for entry never checks the key.
  by_cases short : budget < 100
  · rw [ite_eq_left short] at dispatch
    refine ⟨fun _ rest => ?_, fun enough => by unfold charge at enough; omega⟩
    erw [step, dispatch]
    rfl
  rw [ite_eq_right short] at dispatch
  let check := checkAccountKey fork read env a (budget - 100) r.journal.warmKeys
  obtain ⟨lo, hi, matchKey⟩ := show TwoSlotClaim read env from claim
  -- The length byte selects two reads and the claim matches the stored key.
  have paid := checkAccountKey_paid_reads (fork := fork) read env a (budget - 100)
    r.journal.warmKeys
  have result := checkAccountKey_eq_some_true_iff (fork := fork) read env a (budget - 100)
    r.journal.warmKeys
  dsimp only [a] at paid result
  simp only [first, second, Nat.not_lt.mpr hi, false_and, ↓reduceIte, Nat.add_zero] at paid result
  constructor
  · intro less rest
    have halt : check.result = none := paid.2.2.mpr (by unfold charge at less; omega)
    erw [halt] at dispatch
    erw [step, dispatch]
    rfl
  · intro enough
    have funds : cost + cost ≤ budget - 100 := by unfold charge at enough; omega
    have ok : check.result = some true :=
      result.mpr ⟨lo, by omega, funds, matchKey⟩
    have slots : check.slots = [KEY_SLOT.toBeBytes, (KEY_SLOT + 1).toBeBytes] := by
      rw [paid.1, ite_eq_right (by omega), ite_eq_right (Nat.not_lt.mpr funds)]
    erw [ok] at dispatch
    dsimp only at dispatch
    erw [grant] at dispatch
    have advance := fun rest => (step rest).trans (by erw [dispatch])
    simp only [bind, Except.bind, Except.mapError, pure, Except.pure, reduceCtorEq,
      and_false, ↓reduceIte] at advance
    refine ⟨_, advance, ?_, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
    · have price : budget - check.gasLeft = charge := by
        rw [paid.2.1]
        unfold charge
        omega
      erw [price, Nat.sub_self]
      rfl
    · exact mem_warmKeys_iff.mpr (.inr ⟨rfl, by erw [slots]; simp⟩)
    · exact mem_warmKeys_iff.mpr (.inr ⟨rfl, by erw [slots]; simp⟩)

/-- An approved sender with code, a nonce below the limit and enough funds can pay the escrow. -/
private theorem paymentGrant
    -- The payment frame and the account at entry.
    {f : Frame} {r : FrameRun} {i : Nat}
    -- The view selects this frame.
    (position : env.tx.frames[i]? = some f)
    -- The sender is the payer.
    (target : env.tx.resolveTarget f = env.tx.sender)
    -- The frame requests only payment.
    (flags : f.flags = { approvePayment := true, approveExecution := false, atomicBatch := false })
    -- The sender has already approved execution.
    (prior : r.st = { senderApproved := true })
    -- A keyed sender is alive, so raising its nonce costs no state gas.
    (keyed : isKeyedAccount fork r.state env.tx.sender = true)
    -- The nonce can rise.
    (nonce : (r.state.getAccount env.tx.sender).nonce < MAX_NONCE)
    -- The balance covers escrow.
    (funds : env.maxCost ≤ (r.state.getAccount env.tx.sender).balance.toNat) :
    -- Payment succeeds and records the sender as payer.
    ∃ s, attemptApproval fork (r.clearTransient.state.recordAccountRead env.tx.sender)
        { env, index := i, receipts := r.receipts } f.limits.state.toNat r.st (f.flags.toNat % 4) =
      .approved s f.limits.state.toNat { payer := some env.tx.sender, senderApproved := true } := by
  let read := r.clearTransient.state.recordAccountRead env.tx.sender
  let view : FrameView := { env, index := i, receipts := r.receipts }
  have alive : read.isAccountAlive env.tx.sender = true := by
    rw [← Bool.not_eq_false, TransactionState.isAccountAlive_eq_false_iff_getAccount_eq_empty]
    intro dead
    exact codeHash_ne_empty_of_isKeyedAccount keyed (congrArg Account.codeHash dead)
  have free : nonceStateGas read env.tx = 0 := by simp [nonceStateGas, alive]
  obtain ⟨bumped, inc⟩ := read.incrementNonce_isOk fork env.tx.sender
  have debit : ∃ s, bumped.setAccountBalance fork env.tx.sender
      (BitVec.ofNat 256 ((read.getAccount env.tx.sender).balance.toNat - env.maxCost)) = .ok s :=
    TransactionState.modifyState_isOk rfl
  obtain ⟨paid, set⟩ := debit
  have charge := attemptApproval_eq_approved_of_payment (fork := fork) (state := read)
    (pool := f.limits.state.toNat) (st := r.st) (scope := 1) (view := view) (frame := f)
    position (by decide) (by decide) (by rw [flags]) (fun h => absurd h (by decide))
    (by rw [prior]) (.inl (by rw [prior])) (by dsimp [view]; rw [target]; exact funds)
    nonce (by dsimp [view]; rw [free]; omega) inc (by dsimp [view]; rw [target]; exact set)
  dsimp only [view] at charge
  rw [free, Nat.sub_zero, target, prior] at charge
  refine ⟨paid, ?_⟩
  rw [flags, prior]
  exact charge

/-- The two approvals of a keyed sender cost 4300 and 300 gas after a proof. -/
theorem checkFrameInclusion_twoSlotApprovals
    -- The block, transaction and state before inclusion.
    {chainId : UInt64} {used : BlockGas} {state : TransactionState}
    {tx : FrameTransaction} {included : FrameIncluded fork}
    -- The transaction passes inclusion in this block.
    (admitted : checkFrameInclusion chainId block used state tx = .ok included)
    -- The frames of the prefix and the rest of the transaction.
    {proof execute pay : Frame} {rest : List Frame}
    -- One proof precedes the two approvals and any remaining frames.
    (frames : tx.frames = proof :: execute :: pay :: rest)
    -- The first frame is a proof.
    (mode : proof.mode = .proof)
    -- Its verifier accepts from the actual starting state, with any resulting reads.
    (accepted : ∃ s, proveClaim fork block (included.env tx) included.fees.gasPrice pc 0 proof
      (FrameLoop.start tx included.state).run.clearTransient = .ok (true, s))
    -- The sender is a keyed account.
    (keyed : isKeyedAccount fork state tx.sender = true)
    -- Its stored key fits two slots and matches a claim.
    (claim : TwoSlotClaim state (included.env tx))
    -- The sender has no precompile.
    (hp : frameHasPrecompile fork pc tx.sender = false)
    -- No protocol verifier takes precedence.
    (hv : isProtocolVerifier fork tx.sender = false)
    -- The sender can reserve the fees.
    (funds : included.fees.maxCost ≤ (state.getAccount tx.sender).balance.toNat)
    -- The first verification targets the sender.
    (em : execute.mode = .verify) (et : tx.resolveTarget execute = tx.sender)
    -- It requests execution alone.
    (ef : execute.flags =
      { approvePayment := false, approveExecution := true, atomicBatch := false })
    -- It has no calldata and can afford the warm sender and both cold reads.
    (ed : execute.data.size = 0) (enough : 4300 ≤ execute.limits.execution.toNat)
    -- The second verification targets the same sender.
    (pm : pay.mode = .verify) (pt : tx.resolveTarget pay = tx.sender)
    -- It requests payment alone.
    (pf : pay.flags =
      { approvePayment := true, approveExecution := false, atomicBatch := false })
    -- It has no calldata.
    (pd : pay.data.size = 0) :
    -- Use the fees, gas price and signature hash from inclusion.
    let env := included.env tx
    let loop := runFrames fork block env included.fees.gasPrice pc
    -- The payment frame has enough gas for entry and both warm reads.
    (300 ≤ pay.limits.execution.toNat → ∃ r,
      -- The checked prefix succeeds.
      loop [proof, execute, pay] 0 (.start tx included.state) = .ok r ∧
      -- Both approvals take effect.
      r.st.senderApproved = true ∧ r.st.payer = some tx.sender ∧
      -- The receipts give the execution charges in order.
      r.receipts.map (·.gasUsed.execution) = [proof.limits.execution.toNat, 4300, 300] ∧
      -- Neither the proof nor the approvals warm a new address.
      (∀ a, a ∈ frameWarm fork block r ↔
        a = block.coinbase ∨ a = tx.sender ∨ a ∈ precompileAddresses fork) ∧
      -- The first key slot remains warm.
      KEY_SLOT.toBeBytes ∈ r.journal.warmKeys.getD tx.sender ∅ ∧
      -- The next key slot remains warm too.
      (KEY_SLOT + 1).toBeBytes ∈ r.journal.warmKeys.getD tx.sender ∅ ∧
      -- The actual transaction continues from that prefix.
      loop tx.frames 0 (.start tx included.state) =
        loop rest 3 { run := r, batch := none, skip := false }) ∧
    -- A shortfall invalidates the transaction at payment before settlement.
    (pay.limits.execution.toNat < 300 →
      processFrameTransaction fork block included.validation env included.fees
        (baseFeeOf block) (blobGasPriceOf block) included.state pc =
          .error (.invalid (.verifyFailed 2))) := by
  intro env loop
  have valid := validateFrameTransaction_of_check (checkFrameInclusion_ok admitted).1
  have unflagged := ((validateFrameTransaction_proofFrames valid).2 proof
    (by rw [frames]; simp) mode).2.2.1
  let start := FrameLoop.start tx included.state
  obtain ⟨verified, accept⟩ := accepted
  obtain ⟨writes, base, -⟩ := proveClaim_sameWrites accept
  let initial := { start.run with state := verified, receipts :=
    [{ status := .success, logs := [],
       gasUsed := { execution := proof.limits.execution.toNat, state := 0 } }] }
  -- The accepted proof charges its limit and contributes no shared accesses.
  have leading (tail : List Frame) : loop (proof :: tail) 0 start =
      loop tail 1 { run := initial, batch := none, skip := false } := by
    unfold loop
    rw [runFrames]
    have nb : proof.flags.atomicBatch = false := by rw [unflagged]; rfl
    simp only [nb, Bool.false_eq_true, false_and, ↓reduceIte, mode, reduceCtorEq,
      show start.skip = false from rfl]
    erw [executeFrame_of_proof mode, accept]
    rfl
  have atExec : env.tx.frames[1]? = some execute := by
    change tx.frames[1]? = _
    rw [frames]
    rfl
  have atPay : env.tx.frames[2]? = some pay := by
    change tx.frames[2]? = _
    rw [frames]
    rfl
  have sender : isKeyedAccount fork initial.state env.tx.sender = true := by
    dsimp only [initial]
    unfold isKeyedAccount TransactionState.getAccountCode
    rw [writes.getAccount base, writes.getCode base, checkFrameInclusion_state admitted]
    exact keyed
  have proves : TwoSlotClaim initial.state env := by
    dsimp only [initial]
    unfold TwoSlotClaim
    rw [writes.getStorage base, writes.getStorage base, checkFrameInclusion_state admitted]
    exact claim
  -- The sender starts warm but the isolated proof has warmed neither key slot.
  have cold (k : Bytes32) : keyReadCost fork initial.journal.warmKeys env.tx.sender k = 2100 := by
    rw [keyReadCost_eq included.since]
    simp [initial, start, FrameLoop.start]
  let read := initial.clearTransient.state.recordAccountRead env.tx.sender
  have grant : attemptApproval fork read { env, index := 1, receipts := initial.receipts }
      execute.limits.state.toNat initial.st (execute.flags.toNat % 4) =
        .approved read execute.limits.state.toNat { senderApproved := true } := by
    rw [ef]
    exact attemptApproval_eq_approved_of_noPayment (frame := execute)
      atExec (by rw [ef]) rfl et
  obtain ⟨next, step, receipts, approved, accounts, codes, storage, mem, one, two⟩ :=
    (twoSlotApproval (block := block) (env := env) (gp := included.fees.gasPrice)
      (r := initial) em (by rw [ef]) (by rw [ef]; decide) ed et (by
        simp [initial, start, FrameLoop.start, env, FrameIncluded.env])
      hp hv sender proves (cold _) (cold _) grant).2 enough
  -- Execution approval changed neither the indicator nor the key nor the balance.
  have keyedAgain : isKeyedAccount fork next.state env.tx.sender = true := by
    unfold isKeyedAccount TransactionState.getAccountCode
    rw [accounts, codes]
    exact sender
  have claimAgain : TwoSlotClaim next.state env := by
    unfold TwoSlotClaim
    rw [storage]
    exact proves
  have same : next.state.getAccount = state.getAccount := by
    rw [accounts]
    change verified.getAccount = state.getAccount
    funext a
    rw [writes.getAccount base, checkFrameInclusion_state admitted]
    rfl
  have nonce : (next.state.getAccount tx.sender).nonce < MAX_NONCE := by
    rw [same, UInt64.lt_iff_toNat_lt, (checkFrameNonce_eq_ok_iff state tx).mp
      (checkFrameInclusion_checkFrameNonce admitted)]
    exact validateFrameTransaction_nonce_lt valid
  obtain ⟨paid, payment⟩ := paymentGrant (r := next) (env := env) atPay pt pf approved
    keyedAgain nonce (by rw [same]; exact funds)
  -- Execution approval left the two key slots warm for payment.
  have price := twoSlotApproval (block := block) (env := env) (gp := included.fees.gasPrice)
    (r := next) pm (by rw [pf]) (by rw [pf]; decide) pd pt (by rw [mem]; simp) hp hv
    keyedAgain claimAgain
    (keyReadCost_eq_of_mem included.since one) (keyReadCost_eq_of_mem included.since two) payment
  unfold loop at leading ⊢
  constructor
  · intro sufficient
    obtain ⟨final, resume, charges, payer, -, -, -, addresses, k0, k1⟩ := price.2 sufficient
    refine ⟨final, ?_, ?_, ?_, ?_, ?_, k0, k1, ?_⟩
    · erw [leading, step, resume]
      rfl
    · rw [payer]
    · rw [payer]
      rfl
    · rw [charges, receipts]
      rfl
    · intro a
      rw [mem_frameWarm_iff, addresses, Std.ExtTreeSet.mem_insert, mem_frameWarm_iff, mem,
        Std.ExtTreeSet.mem_insert]
      have init : a ∈ frameWarm fork block initial ↔
          a = block.coinbase ∨ a = tx.sender ∨ a ∈ precompileAddresses fork :=
        (frameWarm_start (s := included.state)).1
      rw [init]
      simp only [env, FrameIncluded.env, Std.compare_eq_iff_eq]
      clear * - a tx block
      grind only
    · erw [frames, leading, step, resume]
  · intro short
    apply processFrameTransaction_of_runFrames_invalid
    change runFrames fork block env included.fees.gasPrice pc tx.frames 0 start = _
    erw [frames, leading, step]
    exact price.1 short rest

end EthLib.Execution.Transactions
