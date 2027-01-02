module

public import EthLib.Execution.Proofs.Blocks.Transition
public import EthLib.Execution.Proofs.Transactions.FrameKey
public import EthLib.Execution.Proofs.Transactions.FrameVerify
import EthLib.Execution.Proofs.Blocks.SystemCall
import EthLib.Execution.Proofs.Transactions.FramePaid
import EthLib.Execution.Proofs.Transactions.FrameReservation

/-!
# The key that the next transaction verifies

A final [set-key operation][set] outside a batch commits the [account key][key] to the block.

The next transaction's proof frames leave that key for its first [verification][verify].

[set]: https://github.com/ethereum/EIPs/blob/255a0b123e449404e1fa8c732cd14a5afda3ca2b/EIPS/eip-8141.md#set-key-operation
[key]: https://github.com/ethereum/EIPs/blob/255a0b123e449404e1fa8c732cd14a5afda3ca2b/EIPS/eip-8141.md#account-key
[verify]: https://github.com/ethereum/EIPs/blob/255a0b123e449404e1fa8c732cd14a5afda3ca2b/EIPS/eip-8141.md#default-code
-/

@[expose] public section

namespace EthLib.Execution.Blocks

open EthLib.Base
open EthLib.Cryptography.Hash.Keccak (keccak256)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.GasCosts
open EthLib.Execution.FrameTransactions
open EthLib.Execution.State
open EthLib.Execution.Transactions

variable {fork : Fork} {block : BlockEnvironment fork} {env : FrameTxEnv}
  {pc : Address → Option Address} {gp index : Nat} {frame : Frame} {run : FrameRun}

/-- A successful native set-key frame commits the verifier and the key in its data. -/
private theorem stored_of_setKey {outcome : FrameOutcome}
    -- The actual dispatch selects set-key.
    (native : runsDefaultOperation fork run.state env frame (env.tx.resolveTarget frame)
      pc SET_KEY_SELECTOR = true)
    -- The frame ran.
    (ran : executeFrame fork block env gp pc index frame run = .ok outcome)
    -- Its receipt records success.
    (success : outcome.receipt.status = .success) :
    -- Its data has the selector, the verifier and 32 to 64 key bytes.
    ∃ h : 53 ≤ frame.data.size ∧ frame.data.size ≤ 85,
      -- The write followed the paid key reads.
      ∃ reads : KeyCheck, storeKey fork (reads.record
        (run.state.recordAccountRead env.tx.sender) env.tx.sender) env.tx.sender
        (keyWords (setKeyVerifier frame.data h.1) (frame.data.extract 21 frame.data.size)) =
        .ok outcome.run.state := by
  have parts := native
  simp only [runsDefaultOperation, Bool.and_eq_true, beq_iff_eq, and_assoc] at parts
  obtain ⟨-, mode, target, -, selector, -⟩ := parts
  rw [target] at native
  have set : runsDefaultOperation fork (run.state.recordAccountRead env.tx.sender)
      env frame env.tx.sender pc SET_KEY_SELECTOR = true := native
  have vouch : runsDefaultOperation fork (run.state.recordAccountRead env.tx.sender)
      env frame env.tx.sender pc VOUCH_SELECTOR = false := by
    simp only [runsDefaultOperation, selector, Bool.and_false, Bool.false_and,
      show (SET_KEY_SELECTOR == VOUCH_SELECTOR) = false from rfl]
  have delegate : runsKeyedSetDelegate fork (run.state.recordAccountRead env.tx.sender)
      env frame env.tx.sender pc = false := by
    simp only [runsKeyedSetDelegate, selector, Bool.and_false, Bool.false_and,
      show (SET_KEY_SELECTOR == SET_DELEGATE_SELECTOR) = false from rfl]
  unfold executeFrame at ran
  simp only [mode, target, reduceCtorEq, false_and, ↓reduceIte, frameOrigin,
    TransactionState.recordAccountRead_recordAccountRead, ite_self, vouch, delegate, set,
    Bool.false_eq_true, pure, Except.pure] at ran
  -- Entry and value failures cannot have produced this receipt.
  split at ran
  · cases ran
    cases success
  split at ran
  · cases ran
    cases success
  cases ran
  obtain ⟨h, -, -, stored⟩ := executeSetKey_success success
  exact ⟨h, stored⟩

/-- The block selects the keyed path and returns the words committed by set-key. -/
structure CommittedKey (body : BodyOutput fork) (precompiles : Address → Option Address)
    (sender verifier : Address) (key : ByteArray) : Prop where
  /-- No precompile takes precedence. -/
  noPrecompile : frameHasPrecompile fork precompiles sender = false
  /-- The sender is not a protocol verifier. -/
  noProtocol : isProtocolVerifier fork sender = false
  /-- The sender holds the default indicator. -/
  keyed : isKeyedAccount fork (.ofBlock body.block) sender = true
  /-- The key has the length accepted by set-key. -/
  length : 32 ≤ key.size ∧ key.size ≤ 64
  /-- The block reads the sender's storage as it was after the write. -/
  stored : ∃ initial written,
    storeKey fork initial sender (keyWords verifier key) = .ok written ∧
    ∀ slot, (TransactionState.ofBlock body.block).getStorage sender slot =
      written.getStorage sender slot

variable {before body : BodyOutput fork} {tx : FrameTransaction} {overrides : BodyOverrides}
  {pre rest : List Frame} {included : FrameIncluded fork} {sender verifier : Address}
  {key : ByteArray}

/-- A successful final set-key outside a batch determines the key for the next transaction. -/
theorem committedKey_of_applyFrameTransaction
    -- The first transaction joins the block.
    (applied : applyFrameTransaction (N := Except BlockError) block index before tx overrides =
      .ok body)
    -- The selected frame ends it.
    (frames : tx.frames = pre ++ [frame])
    -- The preceding frame, if any, has its batch flag clear.
    (boundary : ∀ front f, pre = front ++ [f] → f.flags.atomicBatch = false)
    -- The last frame has no batch flag.
    (single : frame.flags.atomicBatch = false)
    -- The last frame in the new receipt succeeded.
    (success : ∃ since payer rs, body.receipts.getLast? =
      some (.frame, .frame since body.cumulativeGasUsed payer rs) ∧
      rs.getLast?.map (·.status) = some .success)
    -- At the end of the actual prefix, the sender runs native set-key.
    (native : ∀ (inc : FrameIncluded fork) (entry : FrameRun),
      checkFrameInclusion block.chainId block before.gas (.ofBlock before.block) tx = .ok inc →
      runFrames fork block (inc.env tx) inc.fees.gasPrice overrides.precompiles pre 0
        (.start tx inc.state) = .ok entry →
      runsDefaultOperation fork entry.state (inc.env tx) frame (tx.resolveTarget frame)
        overrides.precompiles SET_KEY_SELECTOR = true ∧
      -- Assumed only for a first installation, the default indicator hashes unlike empty code.
      ((entry.state.getAccount tx.sender).codeHash = EMPTY_CODE_HASH →
        keccak256 (ecdsaDisabledIndicator DEFAULT_ACCOUNT) ≠ EMPTY_CODE_HASH)) :
    -- Take the verifier and the entire replacement key from the last frame.
    ∃ h : 53 ≤ frame.data.size ∧ frame.data.size ≤ 85,
      let key := frame.data.extract 21 frame.data.size
      -- The next transaction starts with that verifier and key.
      CommittedKey body overrides.precompiles tx.sender (setKeyVerifier frame.data h.1) key ∧
      -- A short replacement leaves the third slot as it was at the end of the prefix.
      ∃ (inc : FrameIncluded fork) (entry : FrameRun),
        -- The checks select the initial state.
        checkFrameInclusion block.chainId block before.gas (.ofBlock before.block) tx = .ok inc ∧
        -- Running all earlier frames gives the state just before set-key.
        runFrames fork block (inc.env tx) inc.fees.gasPrice overrides.precompiles pre 0
          (.start tx inc.state) = .ok entry ∧
        -- The unused slot still has its value from that state.
        (key.size ≤ 43 → (TransactionState.ofBlock body.block).getStorage tx.sender
          (KEY_SLOT + 2).toBeBytes =
            entry.state.getStorage tx.sender (KEY_SLOT + 2).toBeBytes) := by
  obtain ⟨inc, out, checked, processed, joined, -, -, receipts, -⟩ :=
    applyFrameTransaction_eq_ok applied
  obtain ⟨final, ran, recorded, -, paid⟩ := processFrameTransaction_run_receipts processed
  obtain ⟨since, payer, rs, last, ok⟩ := success
  rw [receipts, List.getLast?_append, List.getLast?_singleton, Option.some_or, recorded] at last
  cases last
  change runFrames fork block (inc.env tx) inc.fees.gasPrice overrides.precompiles tx.frames 0
    (.start tx inc.state) = .ok final at ran
  rw [frames] at ran
  obtain ⟨entry, outcome, prior, step, good, kept⟩ :=
    runFrames_last_success ran boundary single ok
  obtain ⟨dispatch, install⟩ := native inc entry checked prior
  obtain ⟨h, reads, stored⟩ := stored_of_setKey (env := inc.env tx)
    (run := entry.clearTransient) (frame := frame) dispatch step good
  obtain ⟨active, target, code⟩ := runsDefaultOperation_sender dispatch
  change tx.resolveTarget frame = tx.sender at target
  rw [target] at dispatch
  simp only [runsDefaultOperation, Bool.and_eq_true, Bool.not_eq_true', and_assoc] at dispatch
  obtain ⟨-, -, -, -, -, hp, hv, -⟩ := dispatch
  obtain ⟨keyed, third⟩ := storeKey_keyed (state := reads.record
    (entry.clearTransient.state.recordAccountRead tx.sender) tx.sender) active code install stored
  -- Settlement can credit the sender twice, but neither credit can delete its code or storage.
  rw [kept] at paid
  obtain ⟨same, slots⟩ := paid.code_storage (codeHash_ne_empty_of_isKeyedAccount keyed)
  obtain ⟨_, -, joinedBody⟩ := BodyState.joinCall_eq_ok joined
  have fresh : TransactionState.ofBlock body.block = out.state.incorporateTxIntoBlock := by
    rw [BodyOutput.block, joinedBody]
    rfl
  have storage (slot : Bytes32) : (TransactionState.ofBlock body.block).getStorage tx.sender slot =
      outcome.run.state.getStorage tx.sender slot := by
    rw [fresh, TransactionState.getStorage_incorporateTxIntoBlock]
    exact slots slot
  refine ⟨h, ⟨hp, hv, ?_, ?_, _, _, stored, storage⟩, inc, entry, checked, prior, ?_⟩
  · rw [isKeyedAccount, TransactionState.getAccountCode,
      show body.block = out.state.incorporateTxIntoBlock.blockState by
        rw [BodyOutput.block, joinedBody],
      TransactionState.getAccount_ofBlock_incorporateTxIntoBlock]
    change (out.state.incorporateTxIntoBlock.getCode _).toOption.any _ = true
    rw [TransactionState.getCode_incorporateTxIntoBlock]
    change (out.state.getAccountCode tx.sender).toOption.any _ = true
    change out.state.getAccountCode tx.sender = outcome.run.state.getAccountCode tx.sender at same
    rw [same]
    exact keyed
  · rw [ByteArray.size_extract]
    omega
  · intro short
    rw [storage]
    exact third short

/-- Proof frames leave the writes, block and warm slots for verification unchanged. -/
private theorem proof_prefix_reads {start : FrameRun}
    -- All frames in the prefix are proof frames.
    (proofs : ∀ f ∈ pre, f.mode = .proof)
    -- Each has its batch flag clear.
    (flags : ∀ f ∈ pre, f.flags.atomicBatch = false)
    -- The loop reaches the end of the prefix.
    (ran : runFrames fork block env gp pc pre index
      { run := start, batch := none, skip := false } = .ok run) :
    -- Each proof retains only reads when transient storage is cleared.
    SameWrites run.clearTransient.state start.clearTransient.state ∧
    -- There is no change of block.
    run.state.blockState = start.state.blockState ∧
    -- Proofs use separate access sets.
    run.journal.warmKeys = start.journal.warmKeys := by
  induction pre generalizing index start with
  | nil =>
    cases ran
    exact ⟨.refl _, rfl, rfl⟩
  | cons f fs ih =>
    have mode := proofs f List.mem_cons_self
    have single := flags f List.mem_cons_self
    rw [runFrames] at ran
    simp only [single, Bool.false_eq_true, false_and, mode, reduceCtorEq, ↓reduceIte] at ran
    obtain ⟨outcome, step, tail⟩ := bind_ok_iff.mp ran
    have executed := mapError_ok_iff.mp step
    rw [executeFrame_of_proof mode] at executed
    cases claim : proveClaim fork block env gp pc index f start.clearTransient with
    | error e =>
      change (proveClaim fork block env gp pc index f start.clearTransient).map _ =
        .ok outcome at executed
      rw [claim] at executed
      cases executed
    | ok pair =>
      obtain ⟨holds, next⟩ := pair
      change (proveClaim fork block env gp pc index f start.clearTransient).map _ =
        .ok outcome at executed
      rw [claim] at executed
      cases executed
      cases holds
      · cases tail
      obtain ⟨writes, parent, -⟩ := proveClaim_sameWrites claim
      obtain ⟨later, same, warm⟩ := ih (index := index + 1)
        (fun g hg => proofs g (List.mem_cons_of_mem _ hg))
        (fun g hg => flags g (List.mem_cons_of_mem _ hg)) tail
      exact ⟨later.trans ⟨writes.accountWrites, writes.storageWrites, writes.codeWrites,
        writes.storageClears, rfl, writes.vouchStorage⟩, same.trans parent, warm⟩

/-- The static rules exclude every proof frame from a batch. -/
private theorem proof_flags
    -- The next transaction passes inclusion.
    (checked : checkFrameInclusion block.chainId block body.gas (.ofBlock body.block) tx =
      .ok included)
    -- The transaction starts with this prefix.
    (frames : tx.frames = pre ++ frame :: rest)
    -- Every frame in the prefix is a proof frame.
    (proofs : ∀ f ∈ pre, f.mode = .proof) :
    -- None has the batch flag.
    ∀ f ∈ pre, f.flags.atomicBatch = false := by
  have valid := validateFrameTransaction_of_check (checkFrameInclusion_ok checked).1
  intro f mem
  have member : f ∈ tx.frames := by rw [frames]; exact List.mem_append_left _ mem
  rw [((validateFrameTransaction_proofFrames valid).2 f member (proofs f mem)).2.2.1]
  rfl

/-- At the next verification the account is keyed and its storage slots are cold. -/
private theorem CommittedKey.read
    -- The block carries the result of the first transaction.
    (commit : CommittedKey body pc sender verifier key)
    -- The next transaction passes inclusion on that block.
    (checked : checkFrameInclusion block.chainId block body.gas (.ofBlock body.block) tx =
      .ok included)
    -- The selected frame follows this prefix.
    (frames : tx.frames = pre ++ frame :: rest)
    -- Every frame in the prefix is a proof frame.
    (proofs : ∀ f ∈ pre, f.mode = .proof)
    -- The proof frames ran from the state of the checks.
    (prior : runFrames fork block (included.env tx) included.fees.gasPrice pc pre 0
      (.start tx included.state) = .ok run)
    (gas : Nat) :
    -- The indicator selects the keyed path.
    isKeyedAccount fork run.clearTransient.state sender = true ∧
    -- The reads are cold, including the third word only for a long key.
    let cost := sloadCost fork .cold
    let price := cost + cost + (if 43 < key.size then cost else 0)
    let check := checkAccountKey fork (run.clearTransient.state.recordAccountRead sender)
      (included.env tx) sender gas run.journal.warmKeys
    -- The query uses the second transaction's claims.
    check.result = (if gas < price then none else
      some (provesKey (included.env tx) verifier key)) ∧
    -- With enough gas, the check reads exactly the words of the new key.
    (price ≤ gas → check.slots = [KEY_SLOT.toBeBytes, (KEY_SLOT + 1).toBeBytes] ++
      (if 43 < key.size then [(KEY_SLOT + 2).toBeBytes] else [])) := by
  obtain ⟨writes, parent, warm⟩ := proof_prefix_reads
    (start := (FrameLoop.start tx included.state).run) proofs (proof_flags checked frames proofs)
      prior
  have state := checkFrameInclusion_state checked
  rw [state] at writes parent warm
  constructor
  · rw [isKeyedAccount, TransactionState.getAccountCode, writes.getAccount parent,
      writes.getCode parent]
    exact commit.keyed
  obtain ⟨initial, written, stored, agrees⟩ := commit.stored
  have storage (slot : Bytes32) :
      (run.clearTransient.state.recordAccountRead sender).getStorage sender slot =
        written.getStorage sender slot :=
    (writes.getStorage parent sender slot).trans (agrees slot)
  have same : checkAccountKey fork (run.clearTransient.state.recordAccountRead sender)
      (included.env tx) sender gas run.journal.warmKeys =
      checkAccountKey fork written (included.env tx) sender gas ∅ := by
    change run.journal.warmKeys = ∅ at warm
    simp only [checkAccountKey, storage, warm]
  dsimp only
  rw [same]
  simpa only [keyReadCost, Std.ExtTreeMap.getElem?_empty, Option.any_none,
    Bool.false_eq_true, ↓reduceIte] using
    checkAccountKey_of_storeKey stored commit.length.1 commit.length.2 (included.env tx) gas ∅

/-- A refused keyed verification fails the transaction at this frame's index. -/
private theorem applyFrameTransaction_of_refused
    -- The transaction passes inclusion.
    (checked : checkFrameInclusion block.chainId block body.gas (.ofBlock body.block) tx =
      .ok included)
    -- The selected frame follows this prefix.
    (frames : tx.frames = pre ++ frame :: rest)
    -- Every frame in the prefix is a proof frame.
    (proofs : ∀ f ∈ pre, f.mode = .proof)
    -- The frame requests verification.
    (mode : frame.mode = .verify)
    -- The prefix ran.
    (prior : runFrames fork block (included.env tx) included.fees.gasPrice overrides.precompiles
      pre 0 (.start tx included.state) = .ok run)
    -- The target is the account whose key changed.
    (target : tx.resolveTarget frame = sender)
    -- The account holds the default indicator.
    (keyed : isKeyedAccount fork run.clearTransient.state sender = true)
    -- No precompile takes precedence.
    (hp : frameHasPrecompile fork overrides.precompiles sender = false)
    -- The account is outside the set of protocol verifiers.
    (hv : isProtocolVerifier fork sender = false)
    -- The frame pays for entry.
    (entry : accountAccessCost fork (AccessKind.of sender (frameWarm fork block run)) ≤
      frame.limits.execution.toNat)
    -- The actual check refuses the claim.
    (refused : (verifyKeyCheck fork (run.clearTransient.state.recordAccountRead sender)
      (included.env tx) frame sender false (frame.limits.execution.toNat -
        accountAccessCost fork (AccessKind.of sender (frameWarm fork block run)))
      run.journal.warmKeys).result = some false) :
    -- The block rejects this transaction at the selected verification.
    applyFrameTransaction (N := Except BlockError) block index body tx overrides =
      .error (.invalidTransaction index
        (.transaction (.frameExecution (.verifyFailed pre.length)))) := by
  have fail : ∃ outcome, executeFrame fork block (included.env tx) included.fees.gasPrice
      overrides.precompiles pre.length frame run.clearTransient = .ok outcome ∧
      outcome.receipt.status = .failure := by
    have ne := codeHash_ne_empty_of_isKeyedAccount keyed
    have hk : isKeyedAccount fork (run.clearTransient.state.recordAccountRead sender)
        sender = true := keyed
    unfold executeFrame
    simp only [mode, show (included.env tx).tx = tx from rfl, target, reduceCtorEq,
      ↓reduceIte, hp, hv, Bool.not_false, hk, or_true, and_self,
      TransactionState.getAccount_recordAccountRead, beq_eq_false_iff_ne.mpr ne,
      verifyApproval, Bool.false_eq_true, show frameWarm fork block run.clearTransient =
        frameWarm fork block run from rfl, Nat.not_lt.mpr entry,
      show run.clearTransient.journal = run.journal from rfl, refused]
    exact ⟨_, rfl, rfl⟩
  obtain ⟨outcome, executed, failed⟩ := fail
  have invalid : runFrames fork block (included.env tx) included.fees.gasPrice
      overrides.precompiles tx.frames 0 (.start tx included.state) =
      .error (.invalid (.verifyFailed pre.length)) := by
    have split := runFrames_append_of_ok (frame :: rest) (fun f hf => .inl (proofs f hf))
      (proof_flags checked frames proofs) (run := (FrameLoop.start tx included.state).run) prior
    rw [frames]
    refine split.trans ?_
    rw [Nat.zero_add, runFrames]
    -- The frame fails before the loop can open another frame or settle.
    change executeFrame fork block (included.env tx) included.fees.gasPrice
      overrides.precompiles pre.length frame
      { run with state := { run.state with transientStorage := ∅ } } = .ok outcome at executed
    split <;> simp only [mode, reduceCtorEq, Bool.false_eq_true, false_and, ↓reduceIte,
      executed, Except.mapError, bind, Except.bind, failed, and_self] <;> rfl
  have rejected := processFrameTransaction_of_runFrames_invalid
    (validation := included.validation) (fees := included.fees)
    (baseFee := baseFeeOf block) (blobBaseFee := blobGasPriceOf block) invalid
  rw [applyFrameTransaction_unfold]
  simp only [checked, Except.mapError, bind, Except.bind, rejected]

/-- The next keyed verification tests the new claim and rejects a transaction that lacks it. -/
theorem CommittedKey.verify
    -- The first transaction committed this key on the block.
    (commit : CommittedKey body overrides.precompiles sender verifier key)
    -- The next transaction passes inclusion on the resulting block.
    (checked : checkFrameInclusion block.chainId block body.gas (.ofBlock body.block) tx =
      .ok included)
    -- Verification follows this prefix.
    (frames : tx.frames = pre ++ frame :: rest)
    -- Every frame in the prefix is a proof frame.
    (proofs : ∀ f ∈ pre, f.mode = .proof)
    -- The proof prefix succeeds.
    (prior : runFrames fork block (included.env tx) included.fees.gasPrice overrides.precompiles
      pre 0 (.start tx included.state) = .ok run)
    -- The frame requests verification.
    (mode : frame.mode = .verify)
    -- The target is the sender of the first transaction.
    (target : tx.resolveTarget frame = sender)
    -- The frame requests approval.
    (scope : frame.flags.toNat % 4 ≠ 0)
    -- Keyed verification requires empty data.
    (empty : frame.data.size = 0)
    -- The budget covers entry and each cold slot.
    (paid : let cost := sloadCost fork .cold
      accountAccessCost fork (AccessKind.of sender (frameWarm fork block run)) +
        (cost + cost + (if 43 < key.size then cost else 0)) ≤ frame.limits.execution.toNat) :
    -- The check runs after entry on the state that the proof frames left.
    let access := accountAccessCost fork (AccessKind.of sender (frameWarm fork block run))
    let state := run.clearTransient.state.recordAccountRead sender
    let check := verifyKeyCheck fork state (included.env tx) frame sender false
      (frame.limits.execution.toNat - access) run.journal.warmKeys
    -- The indicator selects the stored key.
    isKeyedAccount fork run.clearTransient.state sender = true ∧
    -- The length determines whether the check reads the third slot.
    check.slots = [KEY_SLOT.toBeBytes, (KEY_SLOT + 1).toBeBytes] ++
      (if 43 < key.size then [(KEY_SLOT + 2).toBeBytes] else []) ∧
    -- Only a claim for the written verifier and key lets the frame try approval.
    check.result = some (provesKey (included.env tx) verifier key) ∧
    -- A proof of only the old key therefore fails at this frame, before settlement.
    (provesKey (included.env tx) verifier key = false →
      applyFrameTransaction (N := Except BlockError) block index body tx overrides =
        .error (.invalidTransaction index
          (.transaction (.frameExecution (.verifyFailed pre.length))))) := by
  let access := accountAccessCost fork (AccessKind.of sender (frameWarm fork block run))
  have entry : access ≤ frame.limits.execution.toNat := Nat.le_of_add_right_le paid
  obtain ⟨keyed, result, slots⟩ := commit.read checked frames proofs prior
    (frame.limits.execution.toNat - access)
  have enough := Nat.le_sub_of_add_le' paid
  rw [ite_eq_right (Nat.not_lt.mpr enough)] at result
  dsimp only
  have read : verifyKeyCheck fork (run.clearTransient.state.recordAccountRead sender)
      (included.env tx) frame sender false (frame.limits.execution.toNat - access)
      run.journal.warmKeys =
      checkAccountKey fork (run.clearTransient.state.recordAccountRead sender) (included.env tx)
        sender (frame.limits.execution.toNat - access) run.journal.warmKeys := by
    simp [verifyKeyCheck, scope, empty]
  rw [read]
  refine ⟨keyed, slots enough, result, fun missing => ?_⟩
  apply applyFrameTransaction_of_refused checked frames proofs mode prior target keyed
    commit.noPrecompile commit.noProtocol entry
  rw [read, result, missing]

/-- Successful processing authenticates the committed key at the actual verification step. -/
theorem CommittedKey.provesKey_of_applyFrameTransaction {after : BodyOutput fork}
    -- The first transaction committed this key.
    (commit : CommittedKey body overrides.precompiles sender verifier key)
    -- The next transaction joins the same block.
    (applied : applyFrameTransaction (N := Except BlockError) block index body tx overrides =
      .ok after)
    -- The selected frame follows this prefix.
    (frames : tx.frames = pre ++ frame :: rest)
    -- Every frame in the prefix is a proof frame.
    (proofs : ∀ f ∈ pre, f.mode = .proof)
    -- The frame requests verification.
    (mode : frame.mode = .verify)
    -- The target is the sender of the first transaction.
    (target : tx.resolveTarget frame = sender) :
    -- The transaction passes inclusion on the block with the committed key.
    ∃ (inc : FrameIncluded fork) (entry : FrameRun) (outcome : FrameOutcome),
      checkFrameInclusion block.chainId block body.gas (.ofBlock body.block) tx = .ok inc ∧
      -- Its proof frames reach verification.
      runFrames fork block (inc.env tx) inc.fees.gasPrice overrides.precompiles pre 0
        (.start tx inc.state) = .ok entry ∧
      -- The selected account holds the default indicator.
      isKeyedAccount fork entry.clearTransient.state sender = true ∧
      -- The verification runs at the index after the proof frames.
      executeFrame fork block (inc.env tx) inc.fees.gasPrice overrides.precompiles pre.length
        frame entry.clearTransient = .ok outcome ∧
      -- Verification succeeds.
      outcome.receipt.status = .success ∧
      -- This transaction proves the new key under the written verifier.
      provesKey (inc.env tx) verifier key = true := by
  obtain ⟨inc, out, checked, processed, -⟩ := applyFrameTransaction_eq_ok applied
  have valid := validateFrameTransaction_of_check (checkFrameInclusion_ok checked).1
  obtain ⟨entry, outcome, prior, step, success⟩ :=
    exists_executeFrame_of_verify (env := inc.env tx) valid processed frames mode
  let access := accountAccessCost fork (AccessKind.of sender (frameWarm fork block entry))
  obtain ⟨keyed, result, -⟩ := commit.read checked frames proofs prior
    (frame.limits.execution.toNat - access)
  obtain ⟨-, -, -, passed, -⟩ := executeFrame_keyedVerify_success (env := inc.env tx)
    (run := entry.clearTransient) target keyed commit.noPrecompile commit.noProtocol mode step
      success
  refine ⟨inc, entry, outcome, checked, prior, keyed, step, success, ?_⟩
  have ok := result.symm.trans passed
  split at ok <;> split at ok <;> first | contradiction | exact Option.some.inj ok

end EthLib.Execution.Blocks
