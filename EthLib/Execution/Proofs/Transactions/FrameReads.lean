module

public import EthLib.Execution.Proofs.State.ReadMap
public import EthLib.Execution.Transactions.FrameProcess
import EthLib.Execution.Proofs.Evm.ApprovalReads
import EthLib.Execution.Proofs.Evm.ViewRun
import EthLib.Execution.Proofs.Transactions.Process
import EthLib.Execution.Proofs.Transactions.ProofFrame

/-!
# The effect of recorded reads on frames

The [default code][default], calls and proof verification ignore the record of reads.

[default]: https://github.com/ethereum/EIPs/blob/255a0b123e449404e1fa8c732cd14a5afda3ca2b/EIPS/eip-8141.md#default-code
-/

@[expose] public section

namespace EthLib.Execution.Transactions

open EthLib.Base EthLib.Execution.Evm EthLib.Execution.FrameTransactions EthLib.Execution.State

variable (r : ReadMap) {fork : Fork}

/-- The distinct precompiles a verifier may call in the [pure context][pure].

[pure]: https://github.com/ethereum/EIPs/blob/255a0b123e449404e1fa8c732cd14a5afda3ca2b/EIPS/eip-8141.md#pure-context
-/
def pureCallees (fork : Fork) : Std.ExtTreeSet Address :=
  .ofList ((precompileAddresses fork).filter (pureCallee fork))

/-- Membership is exactly the test that a static call makes in a pure context. -/
theorem mem_pureCallees_iff {a : Address} :
    a ∈ pureCallees fork ↔ pureCallee fork a = true := by
  simp only [pureCallees, Std.ExtTreeSet.mem_ofList, List.contains_iff_mem, List.mem_filter]
  refine and_iff_right_of_imp fun h => mem_precompileAddresses_iff.mpr ?_
  simp only [pureCallee, Bool.and_eq_true] at h
  exact h.1

/-! ## Native operations -/

private theorem KeyCheck.record_readMap (check : KeyCheck) (s : TransactionState) (a : Address) :
    check.record (r.state s) a = r.state (check.record s a) := by
  have reads (keys : List Bytes32) :
      keys.foldl (fun t k => t.recordStorageRead a k) (r.state s) =
        r.state (keys.foldl (fun t k => t.recordStorageRead a k) s) := by
    induction keys generalizing s with
    | nil => rfl
    | cons k ks ih => simp only [List.foldl_cons, ReadMap.recordStorageRead_state, ih]
  simp only [KeyCheck.record, reads]
  rfl

private theorem verifyApproval_readMap (s : TransactionState) (view : FrameView) (pool : Nat)
    (st : FrameTxState) (f : Frame) (empty : Bool) (check : KeyCheck) :
    verifyApproval fork (r.state s) view pool st f empty check =
      r.mapApproval (verifyApproval fork s view pool st f empty check) := by
  simp only [verifyApproval, defaultVerifyCode, ReadMap.attemptApproval_state]
  repeat' first | rfl | split

private def mapDelegate : SetDelegateOutcome → SetDelegateOutcome
  | .written s gas pool => .written (r.state s) gas pool
  | .reverted => .reverted
  | .halted => .halted
  | .aborted err => .aborted err

private theorem setDelegateOperation_readMap (s : TransactionState) (env : FrameTxEnv)
    (f : Frame) (gas pool : Nat) :
    setDelegateOperation fork (r.state s) env f gas pool =
      mapDelegate r (setDelegateOperation fork s env f gas pool) := by
  have charge : nonceStateGas (r.state s) env.tx = nonceStateGas s env.tx := rfl
  simp only [setDelegateOperation, charge, ReadMap.setCode_state]
  split
  · split
    · rfl
    split
    · rfl
    split
    · rfl
    generalize s.setCode fork _ _ = written
    cases written <;> rfl
  · rfl

private theorem keyedSetDelegateOperation_readMap (s : TransactionState) (env : FrameTxEnv)
    (d : Option WalletDelegate) (check : KeyCheck) (pool : Nat) :
    keyedSetDelegateOperation fork (r.state s) env d check pool =
      mapDelegate r (keyedSetDelegateOperation fork s env d check pool) := by
  simp only [keyedSetDelegateOperation, ReadMap.setCode_state]
  iterate 2 (split <;> try rfl)
  generalize s.setCode fork _ _ = written
  cases written <;> rfl

private def mapOutcome (o : FrameOutcome) : FrameOutcome :=
  { o with run := { o.run with state := r.state o.run.state } }

private theorem executeVouch_readMap (env : FrameTxEnv) (f : Frame) (run : FrameRun)
    (a : Address) (gas : Nat) (warm : Std.ExtTreeSet Address) :
    executeVouch fork env f { run with state := r.state run.state } a gas warm =
      mapOutcome r (executeVouch fork env f run a gas warm) := by
  have check : senderKeyCheck fork (r.state run.state) env a =
      senderKeyCheck fork run.state env a := rfl
  simp only [executeVouch, check, KeyCheck.record_readMap]
  repeat' first | rfl | split

private theorem priceKeyWords_readMap (s : TransactionState) (a : Address) (index : Nat)
    (warm : Std.ExtTreeMap Address (Std.ExtTreeSet Bytes32)) (p : KeyPayment)
    (words : List (Bytes32 × U256)) :
    priceKeyWords fork (r.state s) a index warm p words =
      priceKeyWords fork s a index warm p words := by
  induction words generalizing p with
  | nil => rfl
  | cons head rest ih =>
    simp only [priceKeyWords, ih]
    rfl

private theorem writeKeyWords_readMap (s : TransactionState) (a : Address)
    (words : List (Bytes32 × U256)) :
    writeKeyWords a (r.state s) words = r.state <$> writeKeyWords a s words := by
  induction words generalizing s with
  | nil => rfl
  | cons head rest ih =>
    simp only [writeKeyWords, ReadMap.recordStorageRead_state, ReadMap.setStorage_state]
    generalize TransactionState.setStorage _ _ _ _ = written
    cases written with
    | error => rfl
    | ok next => exact ih next

private theorem storeKey_readMap (s : TransactionState) (a : Address)
    (words : List (Bytes32 × U256)) :
    storeKey fork (r.state s) a words = r.state <$> storeKey fork s a words := by
  have account : (r.state s).getAccount a = s.getAccount a := rfl
  simp only [storeKey, account, ReadMap.setCode_state]
  split
  · generalize s.setCode fork _ _ = written
    cases written with
    | error => rfl
    | ok next => exact writeKeyWords_readMap r next a words
  · exact writeKeyWords_readMap r s a words

private theorem executeSetKey_readMap (env : FrameTxEnv) (index : Nat) (f : Frame)
    (run : FrameRun) (gas : Nat) (warm : Std.ExtTreeSet Address) :
    executeSetKey fork env index f { run with state := r.state run.state } gas warm =
      mapOutcome r (executeSetKey fork env index f run gas warm) := by
  -- Prices use the original and current words and the warm keys.
  have plan (pool : Nat) : prepareSetKey fork (r.state run.state) env index f.data gas pool
      run.st run.journal.warmKeys =
      prepareSetKey fork run.state env index f.data gas pool run.st run.journal.warmKeys := by
    simp only [prepareSetKey, priceSetKey, priceKeyWords_readMap]
    rfl
  simp only [executeSetKey, plan, applySetKey, KeyCheck.record_readMap, storeKey_readMap]
  split
  · rfl
  generalize storeKey fork _ _ _ = written
  cases written <;> rfl

/-! ## Call entry and execution -/

private abbrev Entry (fork : Fork) :=
  Except (EvmError × TransactionState) (FirstFrame fork FrameGasMeter)

-- A failed entry returns the reads up to the failure.
private def mapEntry : Entry fork → Entry fork
  | .error (e, s) => .error (e, r.state s)
  | .ok first => .ok { first with state := r.state first.state }

private theorem bind_mapEntry {α ε : Type} {x : Except ε α} {f : ε → EvmError}
    {s : TransactionState} {k k' : α → Entry fork} (h : ∀ a, k' a = mapEntry r (k a)) :
    ((x.mapError fun e => (f e, r.state s)) >>= k') =
      mapEntry r ((x.mapError fun e => (f e, s)) >>= k) := by
  cases x with
  | error => rfl
  | ok a => exact h a

-- A frame transaction has no EIP-7702 authorizations.
private theorem prepareFirstFrame_readMap (chain : Nat) (m : Message fork) (s : TransactionState)
    (sub : Substate) (paid : Std.ExtTreeSet Address) :
    prepareFirstFrame (Meter := FrameGasMeter) chain m (r.state s) sub [] paid =
      mapEntry r (prepareFirstFrame chain m s sub [] paid) := by
  simp only [prepareFirstFrame, applyAuthorizations, List.foldlM_nil, pure_bind]
  cases m.target <;> simp only [ReadMap.recordAccountRead_state, ← apply_ite r.state]
  -- Each charge or code lookup can fail after recording its own reads.
  all_goals
    repeat' first
      | rfl
      | (apply bind_mapEntry r (f := id); intro a)
      | (apply bind_mapEntry r (f := EvmError.state); intro b)
      | (rw [apply_ite (mapEntry r)]; refine ite_congr rfl (fun _ => ?_) (fun _ => ?_))
      | split

/-! ## Frames -/

-- A contract verifier runs on the changed reads, and the claim keeps only the reads of its call.
private theorem proveClaim_readMap {block : BlockEnvironment fork} {env : FrameTxEnv}
    {price index : Nat} {precompiles : Address → Option Address} {f : Frame} (run : FrameRun) :
    proveClaim fork block env price precompiles index f { run with state := r.state run.state } =
      (fun claim => (claim.1, r.state claim.2)) <$>
        proveClaim fork block env price precompiles index f run := by
  have account (s : TransactionState) (a : Address) :
      (r.state s).getAccount a = s.getAccount a := rfl
  have code (s : TransactionState) (hash : Hash32) : (r.state s).getCode hash = s.getCode hash :=
    rfl
  -- The verifier's message reads the earlier receipts, not the state.
  dsimp only [proveClaim, proofMessage, proofSubstate]
  simp only [account, code, ReadMap.recordAccountRead_state]
  repeat' first | rfl | split
  generalize Except.mapError _ _ = loaded
  cases loaded with
  | error => rfl
  | ok code =>
    dsimp only [bind, Except.bind]
    split
    · rfl
    erw [ReadMap.processMessage_state (Meter := FrameGasMeter)]
    split
    · rename_i hx
      rw [map_eq_error_iff.mp hx]
      rfl
    · rename_i hx
      obtain ⟨a, ha, rfl⟩ := map_ok_iff.mp hx
      rw [ha]
      rfl

-- An ordinary frame enters the EVM or runs the default code.
private theorem executeFrame_readMap_of_ne_proof {block : BlockEnvironment fork}
    {env : FrameTxEnv} {price index : Nat} {precompiles : Address → Option Address} {f : Frame}
    (h : f.mode ≠ .proof) (run : FrameRun) :
    executeFrame fork block env price precompiles index f { run with state := r.state run.state } =
      (fun o => { o with run := { o.run with state := r.state o.run.state } }) <$>
        executeFrame fork block env price precompiles index f run := by
  change _ = mapOutcome r <$> _
  -- Entry uses the journal's warm sets and the message carries the earlier receipts.
  have warm (s : TransactionState) :
      frameWarm fork block { run with state := s } = frameWarm fork block run := rfl
  have call (s : TransactionState) :
      frameCall fork block env price precompiles index f { run with state := s } =
        frameCall fork block env price precompiles index f run := rfl
  have verify (s : TransactionState) : verifyKeyCheck fork (r.state s) env f =
      verifyKeyCheck fork s env f := rfl
  have key (s : TransactionState) : keyedSetDelegateCheck fork (r.state s) env =
      keyedSetDelegateCheck fork s env := rfl
  have account (s : TransactionState) (a : Address) :
      (r.state s).getAccount a = s.getAccount a := rfl
  simp only [executeFrame, h, ↓reduceIte, warm, call, verify, key, account,
    ReadMap.recordAccountRead_state, ← apply_ite r.state, verifyApproval_readMap,
    keyedSetDelegateOperation_readMap, prepareFirstFrame_readMap,
    apply_ite (Functor.map _)]
  -- First pay for the target and check for native approval.
  refine ite_congr rfl (fun _ => rfl) (fun _ => ?_)
  refine ite_congr rfl (fun _ => ?_) (fun _ => ?_)
  · generalize verifyApproval fork _ _ _ _ _ _ _ = outcome
    cases outcome <;> simp only [ReadMap.mapApproval, KeyCheck.record_readMap] <;> rfl
  refine ite_congr rfl (fun _ => rfl) (fun _ => ?_)
  -- After the balance check the sender can vouch, change its delegate or set a key.
  generalize (if f.value ≠ 0 then _ else run.state.recordAccountRead _) = state
  refine ite_congr rfl (fun _ => ?_) (fun _ => ?_)
  · exact congrArg Except.ok (executeVouch_readMap r env f { run with state } _ _ _)
  refine ite_congr rfl (fun _ => ?_) (fun _ => ?_)
  · generalize keyedSetDelegateOperation fork _ _ _ _ _ = outcome
    cases outcome <;> simp only [mapDelegate, KeyCheck.record_readMap] <;> rfl
  refine ite_congr rfl (fun _ => ?_) (fun _ => ?_)
  · exact congrArg Except.ok (executeSetKey_readMap r env index f { run with state } _ _)
  -- The remaining frames enter the EVM, where a successful call can also set a delegate.
  generalize prepareFirstFrame (Meter := FrameGasMeter) _ _ _ _ _ _ = entry
  cases entry with
  | error err =>
    simp only [mapEntry]
    split <;> rfl
  | ok first =>
    simp only [mapEntry, ReadMap.processMessage_state, bind_map_left, map_bind,
      ReadMap.writePendingCode_state, setDelegateOperation_readMap]
    refine congrArg (fun k => _ >>= k) (funext fun ended => ?_)
    simp only [apply_ite (Functor.map _)]
    split
    · split
      · generalize setDelegateOperation fork _ _ _ _ _ = outcome
        cases outcome <;> rfl
      · rfl
    · rfl

/-- Changing the recorded reads carries through every frame, including proof verification. -/
theorem executeFrame_readMap {block : BlockEnvironment fork} {env : FrameTxEnv}
    {price index : Nat} {precompiles : Address → Option Address} {f : Frame} (run : FrameRun) :
    executeFrame fork block env price precompiles index f { run with state := r.state run.state } =
      (fun o => { o with run := { o.run with state := r.state o.run.state } }) <$>
        executeFrame fork block env price precompiles index f run := by
  by_cases mode : f.mode = .proof
  · rw [executeFrame_of_proof mode, executeFrame_of_proof mode, proveClaim_readMap]
    cases proveClaim fork block env price precompiles index f run <;> rfl
  · exact executeFrame_readMap_of_ne_proof r mode run

/-- Change the recorded reads of the live run and of any open batch checkpoint. -/
def FrameLoop.mapReads (loop : FrameLoop) (r : ReadMap) : FrameLoop :=
  { loop with
    run := { loop.run with state := r.state loop.run.state }
    batch := loop.batch.map fun p =>
      { p with run := { p.run with state := r.state p.run.state } } }

/-- A change to the recorded reads carries through the rest of the loop, even on rollback. -/
theorem runFrames_readMap {block : BlockEnvironment fork} {env : FrameTxEnv}
    {price index : Nat} {precompiles : Address → Option Address} (fs : List Frame)
    (loop : FrameLoop) :
    runFrames fork block env price precompiles fs index (loop.mapReads r) =
      (fun x => { x with state := r.state x.state }) <$>
        runFrames fork block env price precompiles fs index loop := by
  induction fs generalizing index loop with
  | nil => rfl
  | cons f fs ih =>
    rw [runFrames, runFrames]
    -- Opening a batch saves the same change to the reads at its checkpoint.
    have opening :
        (if f.flags.atomicBatch = true ∧ (loop.mapReads r).batch.isNone = true then
          { loop.mapReads r with batch := some ⟨index, (loop.mapReads r).run⟩ }
        else loop.mapReads r) =
        (if f.flags.atomicBatch = true ∧ loop.batch.isNone = true then
          { loop with batch := some ⟨index, loop.run⟩ } else loop).mapReads r := by
      simp only [FrameLoop.mapReads, Option.isNone_map]
      split <;> rfl
    rw [opening]
    generalize (if f.flags.atomicBatch = true ∧ loop.batch.isNone = true then
      { loop with batch := some ⟨index, loop.run⟩ } else loop) = l
    have next (a : FrameLoop) := ih (index := index + 1) a
    simp only [FrameLoop.mapReads, Option.isSome_map]
    by_cases skip : l.skip = true
    · rw [ite_eq_left skip, ite_eq_left skip]
      rw [← next]
      split <;> rfl
    rw [ite_eq_right skip, ite_eq_right skip]
    by_cases denied : f.mode = .sender ∧ (!l.run.st.senderApproved) = true
    · rw [ite_eq_left denied, ite_eq_left denied]
      rfl
    rw [ite_eq_right denied, ite_eq_right denied]
    -- Clearing transient storage also commutes with the change.
    have frame := executeFrame_readMap r (fork := fork) (block := block) (env := env)
      (price := price) (index := index) (precompiles := precompiles) (f := f)
      { l.run with state := { l.run.state with transientStorage := ∅ } }
    erw [frame]
    simp only [map_mapError, bind_map_left, map_bind]
    refine congrArg (fun k => _ >>= k) (funext fun o => ?_)
    split
    · rfl
    split
    · rfl
    -- A rollback restores the saved writes but keeps the live reads.
    rw [← next]
    cases l.batch <;> simp only [FrameLoop.mapReads, Option.map]
    all_goals repeat' first | rfl | split

end EthLib.Execution.Transactions
