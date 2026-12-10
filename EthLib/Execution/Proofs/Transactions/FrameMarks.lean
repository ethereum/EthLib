module

public import EthLib.Execution.Proofs.Transactions.FrameSteps
public import EthLib.Execution.Proofs.Evm.Call.ToDelete
public import EthLib.Execution.Proofs.Transactions.ProofFrame

/-!
# Proofs: the accounts that the frames of a frame transaction mark for deletion

A frame that succeeds adds the accounts that SELFDESTRUCT marked in it to the journal.

A rollback restores the marks of the point it goes back to.

From Cancun, each marked account is one that the transaction created, by [EIP-6780][eip-6780].

From the provisional fork, no account is marked, by [EIP-4758][eip-4758].

After the last frame the marked accounts are deleted.

From Glamsterdam, each one then has nonce 0, no code and no storage, and keeps its balance.

The deletion changes no other account.

[eip-6780]: https://eips.ethereum.org/EIPS/eip-6780#specification
[eip-4758]: https://github.com/ethereum/EIPs/blob/3dd83967d8cda1310c450fd65c48c119ab2da323/EIPS/eip-4758.md#specification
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

/-! ## One frame -/

/-- A frame keeps the marks of the journal, or it is a call that succeeds and adds its own.

That call starts from the loop state of the frame with another state, and marks nothing at first.

Its state after the frame is the state of the call, with the pending code hashes written. -/
theorem executeFrame_marked {index : Nat} {frame : Frame} {run : FrameRun}
    {outcome : FrameOutcome}
    (h : executeFrame fork blockEnv env gasPrice precompiles index frame run = .ok outcome) :
    outcome.run.journal.marked = run.journal.marked ∨
      ∃ (run' : FrameRun) (state : TransactionState) (first : FirstFrame fork FrameGasMeter)
        (ended : { evm : Evm fork FrameGasMeter // GasMeter.gasHeld evm.gas ≤ first.message.gas }),
        run' = { run with state } ∧
        framePrepare fork blockEnv env gasPrice precompiles index frame run' state = .ok first ∧
        (∀ address, address ∉ first.substate.accountsToDelete) ∧
        processMessage fork first.message first.state first.substate first.meter first.held =
          .ok ended ∧
        ended.val.error = none ∧
        outcome.run.journal.marked =
          run.journal.marked.insertMany ended.val.substate.accountsToDelete.toList ∧
        outcome.run.state = ended.val.state.writePendingCode fork := by
  unfold Transactions.executeFrame at h
  dsimp only at h
  generalize env.tx.resolveTarget frame = target at h
  generalize frameOrigin env frame = origin at h
  generalize (if frame.value ≠ 0 then (run.state.recordAccountRead target).recordAccountRead
    origin else run.state.recordAccountRead target) = s2 at h
  split at h
  · obtain ⟨⟨holds, state⟩, -, h⟩ := bind_ok_iff.mp h
    cases h
    exact .inl rfl
  split at h
  · cases h
    exact .inl rfl
  split at h
  · split at h
    · cases h
      exact .inl rfl
    · cases h
      exact .inl rfl
    · cases h
      exact .inl rfl
    · cases h
  split at h
  · cases h
    exact .inl rfl
  split at h
  · split at h
    · cases h
    · cases h
      exact .inl rfl
  · rename_i first hprep
    obtain ⟨ended, hrun, h⟩ := bind_ok_iff.mp h
    split at h
    · rename_i hnone
      cases h
      -- The call of a frame starts with the empty substate, which marks nothing.
      have hfirst : ∀ address, address ∉ first.substate.accountsToDelete := fun address => by
        rw [(substate_prepareFirstFrame hprep).1]
        exact Std.ExtTreeSet.not_mem_empty
      exact .inr ⟨_, _, first, ended, rfl, hprep, hfirst, hrun,
        Option.isNone_iff_eq_none.mp hnone, rfl, rfl⟩
    · cases h
      exact .inl rfl

/-- From Cancun, each step of a frame transaction keeps the accounts created before it. -/
theorem frameSteps_createdLe (hfork : .dencun ≤ fork) (base : TransactionState) :
    FrameSteps fork blockEnv env gasPrice precompiles (CreatedLe base) where
  read _ valid := fun a ha => by simpa using valid a ha
  clearTransient valid := valid
  withReads valid _ := valid
  claim valid h := fun a ha => (proveClaim_sameWrites h).2.2 ▸ valid a ha
  approve _ valid h := by
    -- An approval raises a nonce, sets a balance and writes slots of the nonce manager.
    have keeps : ∀ a ∈ _, a ∈ _ := rel_of_approved (P := fun s s' => CreatedLe s s')
      (fun _ _ h => h) (fun hab hbc a ha => hbc a (hab a ha))
      (fun h a ha => (TransactionState.createdAccounts_modifyState h) ▸ ha)
      (fun h a ha => (TransactionState.createdAccounts_modifyState h) ▸ ha)
      (fun h a ha => (TransactionState.createdAccounts_setStorage h) ▸ ha) h
    exact fun a ha => keeps a (valid a ha)
  call valid hprep hrun := by
    -- The first frame only records reads.
    have keeps : _ := framePrepare_rel (R := fun s s' => s'.createdAccounts = s.createdAccounts)
      (fun _ => rfl) (fun hab hbc => hbc.trans hab) (fun _ _ => rfl) hprep
    exact fun a ha => (deletesCreated_processMessage hfork hrun).1 a (keeps ▸ valid a ha)
  writePending _ _ _ _ vrun :=
    TransactionState.writePendingCode_induction (P := CreatedLe base) fork vrun
      (fun t a c _ ht x hx => by rw [TransactionState.createdAccounts_adoptCode]; exact ht x hx)
      (fun _ ht => ht)
  restore vrun _ _ := vrun

/-- From Cancun, a frame keeps the accounts created before it. -/
theorem executeFrame_createdLe (hfork : .dencun ≤ fork) {index : Nat} {frame : Frame}
    {run : FrameRun} {outcome : FrameOutcome}
    (h : executeFrame fork blockEnv env gasPrice precompiles index frame run = .ok outcome) :
    CreatedLe run.state outcome.run.state :=
  (frameSteps_createdLe hfork run.state).executeFrame h (fun _ h => h)

/-! ## The loop -/

/-- A property of the marks of a journal against a state that the frames keep.

It must survive more created accounts, and each frame must keep it. -/
structure MarkSteps (fork : Fork) (blockEnv : BlockEnvironment fork) (env : FrameTxEnv)
    (gasPrice : Nat) (precompiles : Address → Option Address)
    (Good : Std.ExtTreeSet Address → TransactionState → Prop) : Prop where
  /-- More created accounts keep it. -/
  grow : ∀ {marked : Std.ExtTreeSet Address} {state state' : TransactionState},
    Good marked state → CreatedLe state state' → Good marked state'
  /-- A frame keeps it, from the marks and the state of its loop state. -/
  frame : ∀ {index : Nat} {frame : Frame} {run : FrameRun} {outcome : FrameOutcome},
    Good run.journal.marked run.state →
    executeFrame fork blockEnv env gasPrice precompiles index frame run = .ok outcome →
    Good outcome.run.journal.marked outcome.run.state

/-- The marks of the loop state, and of each point it can roll back to, against the loop state. -/
def LoopMarks (Good : Std.ExtTreeSet Address → TransactionState → Prop) (loop : FrameLoop) :
    Prop :=
  Good loop.run.journal.marked loop.run.state ∧
    (∀ point, loop.batch = some point → Good point.run.journal.marked loop.run.state) ∧
    (∀ point, loop.prefixEnd = some point → Good point.run.journal.marked loop.run.state)

namespace MarkSteps

variable {Good : Std.ExtTreeSet Address → TransactionState → Prop}

/-- A rollback keeps the created accounts of the loop state. -/
theorem createdLe_rollback (run : FrameRun) (point : FrameCheckpoint) :
    CreatedLe run.state (run.rollback point).state := fun _ h => h

/-- A new loop state whose marks have the property, and which creates more, keeps it. -/
theorem LoopMarks.step (marks : MarkSteps fork blockEnv env gasPrice precompiles Good)
    {loop : FrameLoop} (valid : LoopMarks Good loop) {run : FrameRun}
    (vrun : Good run.journal.marked run.state) (grows : CreatedLe loop.run.state run.state) :
    LoopMarks Good { loop with run } :=
  ⟨vrun, fun point hp => marks.grow (valid.2.1 point hp) grows,
    fun point hp => marks.grow (valid.2.2 point hp) grows⟩

/-- The loop after a frame, whose run has the property, keeps the property of the loop.

The run creates every account that the loop state before the frame created. -/
theorem LoopMarks.after (marks : MarkSteps fork blockEnv env gasPrice precompiles Good)
    {loop : FrameLoop} (valid : LoopMarks Good loop) {run : FrameRun}
    (vrun : Good run.journal.marked run.state) (grows : CreatedLe loop.run.state run.state)
    (index : Nat) (failed ends : Prop) [Decidable failed] [Decidable ends] :
    let l1 : FrameLoop := { loop with run }
    let l2 : FrameLoop := match l1.batch with
      | some point =>
        if failed then
          if ends then { l1 with run := run.rollback point, batch := none }
          else { l1 with run := run.rollback point, skip := true }
        else if ends then { l1 with batch := none } else l1
      | none => l1
    LoopMarks Good (if l2.prefixEnd.isNone ∧ l2.run.st.payer.isSome then
      { l2 with prefixEnd := some ⟨index + 1, l2.run⟩ } else l2) := by
  intro l1 l2
  have w1 : LoopMarks Good l1 := LoopMarks.step marks valid vrun grows
  -- A failed frame of a batch rolls back to the start of the batch.
  have w2 : LoopMarks Good l2 := by
    dsimp only [l2, l1]
    split
    · rename_i point hpoint
      have wback : LoopMarks Good { l1 with run := run.rollback point } :=
        ⟨marks.grow (w1.2.1 point hpoint) (createdLe_rollback _ _),
          fun p hp => marks.grow (w1.2.1 p hp) (createdLe_rollback _ _),
          fun p hp => marks.grow (w1.2.2 p hp) (createdLe_rollback _ _)⟩
      split
      · split
        · exact ⟨wback.1, (fun _ hp => nomatch hp), wback.2.2⟩
        · exact wback
      · split
        · exact ⟨w1.1, (fun _ hp => nomatch hp), w1.2.2⟩
        · exact w1
    · exact w1
  -- The validation prefix may end here, at the loop state.
  split
  · refine ⟨w2.1, w2.2.1, fun point hp => ?_⟩
    cases hp
    exact w2.1
  · exact w2

/-- The frames from any index on keep the property of the marks. -/
theorem runFrames (marks : MarkSteps fork blockEnv env gasPrice precompiles Good)
    (hfork : .dencun ≤ fork) :
    ∀ (frames : List Frame) (index : Nat) (loop : FrameLoop) (run : FrameRun),
      Transactions.runFrames fork blockEnv env gasPrice precompiles frames index loop = .ok run →
      LoopMarks Good loop → Good run.journal.marked run.state := by
  intro frames
  induction frames with
  | nil =>
    intro _ loop run h valid
    cases h
    exact valid.1
  | cons frame rest ih =>
    intro index loop run h valid
    rw [Transactions.runFrames] at h
    -- A frame may open a batch at the loop state.
    have v1 : LoopMarks Good (if frame.flags.atomicBatch = true ∧ loop.batch.isNone = true then
        { loop with batch := some ⟨index, loop.run⟩ } else loop) := by
      split
      · exact ⟨valid.1, fun point hp => by cases hp; exact valid.1, valid.2.2⟩
      · exact valid
    generalize (if frame.flags.atomicBatch = true ∧ loop.batch.isNone = true then
      { loop with batch := some ⟨index, loop.run⟩ } else loop) = loop at h v1
    clear valid
    by_cases hskip : loop.skip = true
    -- A frame of a failed batch never runs.
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hskip)] at h
      refine ih (index + 1) _ run h ?_
      split
      · exact v1
      · exact ⟨v1.1, (fun _ hp => nomatch hp), v1.2.2⟩
    rw [ite_eq_right_of_eq_false _ _ (eq_false hskip)] at h
    extract_lets r0 src run0 ends jp at h
    split at h
    · cases h
    obtain ⟨outcome, hout, h⟩ := bind_ok_iff.mp h
    -- The frame runs after the transient storage goes, which keeps the created accounts.
    have hout := mapError_ok_iff.mp hout
    have vout : Good outcome.run.journal.marked outcome.run.state := by
      refine marks.frame ?_ hout
      exact marks.grow v1.1 (fun _ h => h)
    have gout : CreatedLe loop.run.state outcome.run.state := by
      have g := executeFrame_createdLe hfork hout
      exact fun a ha => g a ha
    extract_lets receipt r1 st1 journal1 r2 rr l1 l2 l3 jp2 jp3 at h
    split at h
    · cases h
    change (if _ then _ else _) = _ at h
    split at h
    · cases h
    change (if _ then _ else _) = _ at h
    split at h
    -- A failed `ASSERT` frame rolls back to the end of the validation prefix.
    · cases h
      dsimp only [rr]
      split
      · exact marks.grow (v1.2.2 _ ‹_›) gout
      · exact vout
    exact ih (index + 1) l3 run h
      (LoopMarks.after marks v1 (run := r2) vout gout index _ _)

end MarkSteps

/-! ## The marks -/

/-- From Cancun, the frames mark only accounts that the transaction created. -/
theorem markSteps_created (hfork : .dencun ≤ fork) :
    MarkSteps fork blockEnv env gasPrice precompiles
      (fun marked state => ∀ address ∈ marked, address ∈ state.createdAccounts) where
  grow valid created a ha := created a (valid a ha)
  frame valid h := by
    have gout := executeFrame_createdLe hfork h
    rcases executeFrame_marked h with hm | ⟨run', state, first, ended, -, -, hfirst, hrun, -,
      hm, hs⟩
    · rw [hm]
      exact fun a ha => gout a (valid a ha)
    · rw [hm]
      intro a ha
      rcases Std.ExtTreeSet.mem_insertMany_list.mp ha with ha | ha
      · exact gout a (valid a ha)
      · -- The call starts with no mark, so it marks only accounts it ends with created.
        have hc := mem_createdAccounts_of_processMessage hfork hrun hfirst a
          (Std.ExtTreeSet.mem_toList.mp (by simpa using ha))
        rw [hs]
        exact TransactionState.writePendingCode_induction
          (P := fun t => a ∈ t.createdAccounts) fork hc
          (fun t a' c _ ht => by rw [TransactionState.createdAccounts_adoptCode]; exact ht)
          (fun _ ht => ht)

/-- From the provisional fork, the frames mark no account. -/
theorem markSteps_none (hfork : .provisional ≤ fork) :
    MarkSteps fork blockEnv env gasPrice precompiles
      (fun marked _ => ∀ address, address ∉ marked) where
  grow valid _ := valid
  frame valid h := by
    rcases executeFrame_marked h with hm | ⟨run', state, first, ended, -, -, hfirst, hrun, -,
      hm, -⟩
    · rw [hm]
      exact valid
    · rw [hm]
      intro a ha
      rcases Std.ExtTreeSet.mem_insertMany_list.mp ha with ha | ha
      · exact valid a ha
      · exact not_mem_accountsToDelete_processMessage hfork hrun hfirst a
          (Std.ExtTreeSet.mem_toList.mp (by simpa using ha))

/-- A frame transaction starts with no mark. -/
theorem loopMarks_start {Good : Std.ExtTreeSet Address → TransactionState → Prop}
    {tx : FrameTransaction} {state : TransactionState} (valid : Good ∅ state) :
    LoopMarks Good (.start tx state) :=
  ⟨valid, (fun _ hp => nomatch hp), (fun _ hp => nomatch hp)⟩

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

/-- The two credits add the refund to the payer and the tip to the coinbase in wei.

When both names refer to the same account, that account gets both credits.

The escrow fits in a word. -/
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

-- Keep the payer in the frame result available to the fee balance proof.
private theorem processFrameTransaction_eq_ok_payer {state : TransactionState} {out : FrameTxOutput}
    (h : processFrameTransaction fork blockEnv validation env fees baseFee blobBaseFee state
      precompiles = .ok out) :
    ∃ (run : FrameRun) (paid : TransactionState),
      Transactions.runFrames fork blockEnv env fees.gasPrice precompiles env.tx.frames 0
          (.start env.tx state) = .ok run ∧
      run.st.payer = some out.payer ∧
      FramePaid fork blockEnv env baseFee blobBaseFee out out.payer run.state paid ∧
      deleteMarkedAccounts fork paid run.journal.marked = .ok out.state := by
  unfold processFrameTransaction at h
  obtain ⟨run, hrun, h⟩ := bind_ok_iff.mp h
  split at h
  · rename_i payer hpayer
    obtain ⟨mid, hmid, h⟩ := bind_ok_iff.mp h
    obtain ⟨paid, hpaid, h⟩ := bind_ok_iff.mp h
    obtain ⟨deleted, hdeleted, h⟩ := bind_ok_iff.mp h
    cases h
    exact ⟨run, paid, hrun, hpayer,
      ⟨mid, mapError_ok_iff.mp hmid, mapError_ok_iff.mp hpaid⟩, mapError_ok_iff.mp hdeleted⟩
  · cases h

/-- A frame transaction that runs: its frames, its two credits and the deletion of its marks.

The frames run to `run`, and the credits of the payer and the coinbase lead to `paid`.

The marked accounts of `run` are then deleted from `paid`, which gives the state at the end. -/
theorem processFrameTransaction_eq_ok {state : TransactionState} {out : FrameTxOutput}
    (h : processFrameTransaction fork blockEnv validation env fees baseFee blobBaseFee state
      precompiles = .ok out) :
    ∃ (run : FrameRun) (payer : Address) (paid : TransactionState),
      Transactions.runFrames fork blockEnv env fees.gasPrice precompiles env.tx.frames 0
          (.start env.tx state) = .ok run ∧
      run.st.payer = some payer ∧
      FramePaid fork blockEnv env baseFee blobBaseFee out payer run.state paid ∧
      deleteMarkedAccounts fork paid run.journal.marked = .ok out.state := by
  obtain ⟨run, paid, hrun, hpayer, hpaid, hdel⟩ := processFrameTransaction_eq_ok_payer h
  exact ⟨run, out.payer, paid, hrun, hpayer, hpaid, hdel⟩

/-- From Glamsterdam, a successful frame transaction credits its payer and the coinbase.

Each final balance is the balance after the frames plus the applicable credits in wei.

The escrow fits in a word. The deletion of the marked accounts keeps each balance. -/
theorem processFrameTransaction_feeBalances (hfork : .glamsterdam ≤ fork)
    {state : TransactionState} {out : FrameTxOutput}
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
  obtain ⟨run, paid, hrun, hpayer, hpaid, hdel⟩ := processFrameTransaction_eq_ok_payer h
  refine ⟨run, hrun, hpayer, fun address => ?_⟩
  have hbalance : (out.state.getAccount address).balance = (paid.getAccount address).balance := by
    by_cases hmem : address ∈ run.journal.marked
    · rw [(deleteMarkedAccounts_clears hfork hdel hmem).1]
    · rw [(sameOutside_deleteMarkedAccounts hdel).getAccount_eq (by simpa using hmem)]
  dsimp only
  rw [hbalance]
  exact hpaid.balance hcap address

/-- From Glamsterdam, a frame transaction deletes the accounts that its frames marked, and no other.

The frames run to `run`, whose journal holds the marks of the frames that it keeps.

The two credits of the fees then lead to `paid`.

Each marked account is one that the transaction created.

At the end it has nonce 0, no code and no storage, and it keeps its balance in `paid`.

Every other account reads as in `paid`. -/
theorem processFrameTransaction_deletesMarked (hfork : .glamsterdam ≤ fork)
    {state : TransactionState} {out : FrameTxOutput}
    (h : processFrameTransaction fork blockEnv validation env fees baseFee blobBaseFee state
      precompiles = .ok out) :
    ∃ (run : FrameRun) (payer : Address) (paid : TransactionState),
      Transactions.runFrames fork blockEnv env fees.gasPrice precompiles env.tx.frames 0
          (.start env.tx state) = .ok run ∧
      run.st.payer = some payer ∧
      FramePaid fork blockEnv env baseFee blobBaseFee out payer run.state paid ∧
      (∀ address ∈ run.journal.marked, address ∈ run.state.createdAccounts) ∧
      (∀ address ∈ run.journal.marked,
        out.state.getAccount address =
            { paid.getAccount address with nonce := 0, codeHash := EMPTY_CODE_HASH } ∧
          ∀ key, out.state.getStorage address key = 0) ∧
      SameOutside run.journal.marked.toList paid out.state := by
  obtain ⟨run, payer, paid, hrun, hpayer, hpaid, hdel⟩ := processFrameTransaction_eq_ok h
  -- The frames mark only accounts created in the transaction, which starts with none created.
  have created := (markSteps_created (Nat.le_trans (by decide) hfork)).runFrames
    (Nat.le_trans (by decide) hfork) _ _ _ run hrun (loopMarks_start (fun _ h => nomatch h))
  exact ⟨run, payer, paid, hrun, hpayer, hpaid, created,
    fun _ mem => deleteMarkedAccounts_clears hfork hdel mem, sameOutside_deleteMarkedAccounts hdel⟩

/-- From the provisional fork, a frame transaction deletes no account.

Its state at the end is the state after the frames and the two credits of the fees. -/
theorem processFrameTransaction_deletesNone (hfork : .provisional ≤ fork)
    {state : TransactionState} {out : FrameTxOutput}
    (h : processFrameTransaction fork blockEnv validation env fees baseFee blobBaseFee state
      precompiles = .ok out) :
    ∃ (run : FrameRun) (payer : Address),
      Transactions.runFrames fork blockEnv env fees.gasPrice precompiles env.tx.frames 0
          (.start env.tx state) = .ok run ∧
      run.st.payer = some payer ∧
      (∀ address, address ∉ run.journal.marked) ∧
      FramePaid fork blockEnv env baseFee blobBaseFee out payer run.state out.state := by
  obtain ⟨run, payer, paid, hrun, hpayer, hpaid, hdel⟩ := processFrameTransaction_eq_ok h
  have none := (markSteps_none hfork).runFrames (Nat.le_trans (by decide) hfork) _ _ _ run hrun
    (loopMarks_start (fun _ h => Std.ExtTreeSet.not_mem_empty h))
  -- With no mark, the deletion keeps the state.
  have hnil : run.journal.marked.toList = [] := by
    cases hl : run.journal.marked.toList with
    | nil => rfl
    | cons x rest =>
      have hx : x ∈ run.journal.marked.toList := by rw [hl]; exact List.mem_cons_self
      exact absurd (Std.ExtTreeSet.mem_toList.mp hx) (none x)
  unfold deleteMarkedAccounts at hdel
  rw [Std.ExtTreeSet.foldlM_eq_foldlM_toList, hnil] at hdel
  cases hdel
  exact ⟨run, payer, hrun, hpayer, none, hpaid⟩

end EthLib.Execution.Transactions
