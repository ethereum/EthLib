module

public import EthLib.Execution.Proofs.Transactions.FramePaid
public import EthLib.Execution.Proofs.Transactions.FrameRebuild
public import EthLib.Execution.Proofs.Transactions.ProofFrame
public import EthLib.Execution.Proofs.Transactions.StorageInvariant

/-!
# Proofs: a frame transaction keeps an invariant of the storage of a contract

Take an account that holds a given code, and an invariant of its storage.

If each call that runs that code there keeps the invariant, so does a frame transaction.

Its checks only read, its frames run in order, and a rollback restores an earlier state.

No frame of the transaction may output another code with the Keccak-256 hash of the given code.

Source: [EIP-8141][eip-8141].

[eip-8141]: https://github.com/ethereum/EIPs/blob/9d3f9505124460a9c2bfe1b5e3a78b052c1b16c1/EIPS/eip-8141.md#behavior
-/

@[expose] public section

namespace EthLib.Execution.Transactions

open EthLib.Base
open EthLib.Execution.Evm
open EthLib.Execution.FrameTransactions
open EthLib.Execution.State

variable {fork : Fork} {address : Address} {code : ByteArray} {Inv : (Bytes32 → U256) → Prop}

/-! ## Reads -/

/-- A state with the same writes in the same block keeps the account that holds `code`. -/
theorem _root_.EthLib.Execution.Evm.KeepsAt.of_sameWrites {tx tx' : TransactionState}
    (h : SameWrites tx' tx) (hp : tx'.blockState = tx.blockState) : KeepsAt address code tx tx' :=
  .of_eq (h.getAccount hp address) (h.getCode hp) (funext (h.getStorage hp address))

/-! ## The frames that the loop reaches -/

/-- The frame loop, from `loop` at `index`, reaches `frame` at `pos` with the loop state `run`.

The run is the loop state with no transient storage, as the frame would receive it.

A frame that the loop reaches may still not run: it may be skipped, or need an approval. -/
inductive FramesVisit (fork : Fork) (blockEnv : BlockEnvironment fork) (env : FrameTxEnv)
    (gasPrice : Nat) (precompiles : Address → Option Address) :
    List Frame → Nat → FrameLoop → Nat → Frame → FrameRun → Prop where
  /-- The loop reaches the first frame with the loop state, without transient storage. -/
  | here {frame : Frame} {rest : List Frame} {index : Nat} {loop : FrameLoop} :
    FramesVisit fork blockEnv env gasPrice precompiles (frame :: rest) index loop index frame
      { loop.run with state := { loop.run.state with transientStorage := ∅ } }
  /-- After the first frame, the loop goes on from `next`.

  The loop from `next` gives the same result for any later frames. -/
  | tail {frame : Frame} {rest : List Frame} {index : Nat} {loop next : FrameLoop} {pos : Nat}
      {visited : Frame} {run : FrameRun} :
    (∀ more, runFrames fork blockEnv env gasPrice precompiles (frame :: more) index loop =
      runFrames fork blockEnv env gasPrice precompiles more (index + 1) next) →
    FramesVisit fork blockEnv env gasPrice precompiles rest (index + 1) next pos visited run →
    FramesVisit fork blockEnv env gasPrice precompiles (frame :: rest) index loop pos visited run

variable (code) in
/-- No frame of the call of a frame outputs a code that collides with `code`.

It reads the call as the frame would send it, even when the frame stops before.

The call starts from the loop state `run` with the reads of the frame.

The frame reads its target, then its caller when it sends value. -/
def FrameCallApart (blockEnv : BlockEnvironment fork) (env : FrameTxEnv) (gasPrice : Nat)
    (precompiles : Address → Option Address) (index : Nat) (frame : Frame) (run : FrameRun) :
    Prop :=
  ∀ first : FirstFrame fork FrameGasMeter,
    prepareFirstFrame blockEnv.chainId.toNat
      (frameCall fork blockEnv env gasPrice precompiles index frame run).1
      (if frame.value ≠ 0 then
        (run.state.recordAccountRead (env.tx.resolveTarget frame)).recordAccountRead
          (frameOrigin env frame)
      else run.state.recordAccountRead (env.tx.resolveTarget frame))
      (frameCall fork blockEnv env gasPrice precompiles index frame run).2 []
      ((∅ : Std.ExtTreeSet Address).insert env.tx.sender) = .ok first →
    NoCollision code first.start

variable (code) in
/-- No frame of a frame transaction outputs a code that collides with `code`.

It reads the call of each frame that the loop reaches, from the state where the frames start. -/
def FrameTransactionApart (blockEnv : BlockEnvironment fork) (env : FrameTxEnv) (gasPrice : Nat)
    (precompiles : Address → Option Address) (state : TransactionState) : Prop :=
  ∀ index frame run, FramesVisit fork blockEnv env gasPrice precompiles env.tx.frames 0
      (.start env.tx state) index frame run →
    FrameCallApart code blockEnv env gasPrice precompiles index frame run

/-! ## One frame -/

variable (address code Inv) in
/-- The account at `address` holds `code` with its storage in `Inv`, in a state of `parent`.

The transaction has not created it, and no code hash is pending there. -/
def FrameGood (parent : BlockState) (state : TransactionState) : Prop :=
  GoodAt address code Inv state ∧ state.blockState = parent ∧ address ∉ state.createdAccounts ∧
    state.pendingCode[address]? = none

/-- An approval keeps the invariant and the account at `address`, and the block of its state. -/
theorem FrameGood.attemptApproval (hyp : CodeHyp code) {parent : BlockState}
    {state state' : TransactionState} {view : FrameView} {pool pool' : Nat}
    {st st' : FrameTxState} {scope : Nat}
    (h : attemptApproval fork state view pool st scope = .approved state' pool' st')
    (good : FrameGood address code Inv parent state) : FrameGood address code Inv parent state' :=
  ⟨good.1.of_attemptApproval hyp h,
    (rel_of_approved (P := fun a b => b.blockState = a.blockState) (fun _ => rfl)
      (fun hab hbc => hbc.trans hab) TransactionState.blockState_incrementNonce
      TransactionState.blockState_setAccountBalance h).trans
      good.2.1,
    (rel_of_approved (P := fun a b => b.createdAccounts = a.createdAccounts) (fun _ => rfl)
      (fun hab hbc => hbc.trans hab) TransactionState.createdAccounts_modifyState
      TransactionState.createdAccounts_modifyState h) ▸ good.2.2.1,
    (rel_of_approved (P := fun a b => b.pendingCode = a.pendingCode) (fun _ => rfl)
      (fun hab hbc => hbc.trans hab) TransactionState.pendingCode_modifyState
      TransactionState.pendingCode_modifyState h) ▸ good.2.2.2⟩

/-- A state with the same writes, block, created accounts and pending hashes keeps the property. -/
theorem FrameGood.of_sameWrites {parent : BlockState} {state state' : TransactionState}
    (h : SameWrites state' state) (hp : state'.blockState = state.blockState)
    (hc : state'.createdAccounts = state.createdAccounts)
    (hpend : state'.pendingCode = state.pendingCode)
    (good : FrameGood address code Inv parent state) : FrameGood address code Inv parent state' :=
  ⟨good.1.of_keepsAt (KeepsAt.of_sameWrites h hp), hp.trans good.2.1, hc ▸ good.2.2.1,
    hpend ▸ good.2.2.2⟩

/-- A call with no authorization that runs at its target keeps the invariant and the account.

Each call that runs `code` at `address` must keep them, with the gas meter of frames.

No frame of its run may output a code that collides with `code`.

From Hegotá, no indicator of EIP-7851 may collide with `code`. -/
theorem FrameGood.call (hyp : CodeHyp code)
    (indicators : .hegota ≤ fork → IndicatorsApartFrom code)
    (frames : FramesKeepCode address code fork FrameGasMeter Inv) {parent : BlockState}
    {chainId : Nat} {message : Message fork} {state : TransactionState} {substate : Substate}
    {paid : Std.ExtTreeSet Address} {first : FirstFrame fork FrameGasMeter} {evm used}
    (htarget : message.target = some message.currentTarget)
    (hprep : prepareFirstFrame chainId message state substate [] paid = .ok first)
    (apart : NoCollision code first.start)
    (hrun : processMessage fork first.message first.state first.substate first.meter
      first.held = .ok ⟨evm, used⟩)
    (good : FrameGood address code Inv parent state) :
    FrameGood address code Inv parent evm.state := by
  obtain ⟨keeps, runs, -⟩ := prepareFirstFrame_keepsAt (address := address) hyp
    (fun _ ht => Option.some.inj (htarget.symm.trans ht) |>.symm)
    (fun _ hmem => absurd hmem List.not_mem_nil) hprep
  have parent1 : first.state.blockState = state.blockState :=
    rel_prepareFirstFrame (R := fun a b => b.blockState = a.blockState) (fun _ => rfl)
      (fun hab hbc => hbc.trans hab) (fun _ _ => rfl) TransactionState.blockState_modifyState
      TransactionState.blockState_setCode hprep
  -- The run starts as a call.
  have far : NoCollision code (.call first.message first.state first.substate first.meter) := by
    unfold FirstFrame.start at apart
    rw [(substate_prepareFirstFrame hprep).2.2.1, htarget] at apart
    exact apart
  have good1 : GoodAt address code Inv first.state := good.1.of_keepsAt keeps
  -- The account holds code, so the call never creates it.
  have hcode1 : (first.state.getAccount address).codeHash ≠ EMPTY_CODE_HASH := by
    rw [good1.1.1]
    exact hyp.hash_ne
  have fresh1 : address ∉ first.state.createdAccounts := by
    rw [createdAccounts_prepareFirstFrame hprep]
    exact good.2.2.1
  -- A call runs code only at an account that holds code.
  have fr := createsFresh_processMessage hrun fun hs =>
    .inl (codeHash_prepareFirstFrame htarget hprep hs)
  -- The run starts with no pending code hash at `address`, and SETSELFDELEGATE records none.
  have none1 : NoPendingAt address code first.state :=
    ⟨good1.1, by rw [pendingCode_prepareFirstFrame hprep]; exact good.2.2.2⟩
  refine ⟨goodAt_processMessage hyp indicators frames hrun far good1 (runs good.1.1),
    (blockState_processMessage hrun).trans (parent1.trans good.2.1), fun mem => ?_,
    (noPendingAt_processMessage hyp indicators hrun far none1).2⟩
  rcases fr.fresh address mem fresh1 with h0 | h0
  · exact hcode1 h0.2
  · exact h0.elim

/-- A frame keeps the invariant and the account at `address`, and the block of its state.

Each call that runs `code` at `address` must keep them, with the gas meter of frames.

The call of the frame must output no code that collides with `code`.

From Hegotá, no indicator of EIP-7851 may collide with `code`. -/
theorem executeFrame_goodAt (hyp : CodeHyp code)
    (indicators : .hegota ≤ fork → IndicatorsApartFrom code)
    (frames : FramesKeepCode address code fork FrameGasMeter Inv)
    {blockEnv : BlockEnvironment fork} {env : FrameTxEnv} {gasPrice : Nat}
    {precompiles : Address → Option Address} {index : Nat} {frame : Frame} {run : FrameRun}
    {outcome : FrameOutcome} {parent : BlockState}
    (apart : FrameCallApart code blockEnv env gasPrice precompiles index frame run)
    (good : FrameGood address code Inv parent run.state)
    (h : executeFrame fork blockEnv env gasPrice precompiles index frame run = .ok outcome) :
    FrameGood address code Inv parent outcome.run.state := by
  -- The call of the frame runs at its target, in the frame transaction.
  have htarget : (frameCall fork blockEnv env gasPrice precompiles index frame run).1.target =
      some (frameCall fork blockEnv env gasPrice precompiles index frame run).1.currentTarget :=
    rfl
  unfold executeFrame at h
  dsimp only at h
  unfold FrameCallApart at apart
  generalize htg : env.tx.resolveTarget frame = target at h apart
  generalize frameOrigin env frame = origin at h apart
  -- The frame reads its target, then its caller when it sends value.
  have g1 : FrameGood address code Inv parent (run.state.recordAccountRead target) :=
    good.of_sameWrites (SameWrites.recordAccountRead _ _) rfl rfl rfl
  generalize hs2 : (if frame.value ≠ 0 then (run.state.recordAccountRead target).recordAccountRead
    origin else run.state.recordAccountRead target) = s2 at h apart
  have g2 : FrameGood address code Inv parent s2 := by
    subst hs2
    split
    · exact g1.of_sameWrites (SameWrites.recordAccountRead _ _) rfl rfl rfl
    · exact g1
  -- A proof frame only reads.
  by_cases proof : frame.mode = .proof
  · rw [ite_eq_left proof] at h
    obtain ⟨⟨holds, state⟩, hc, h⟩ := bind_ok_iff.mp h
    cases h
    obtain ⟨hw, hp, hcr⟩ := proveClaim_sameWrites hc
    exact good.of_sameWrites hw hp hcr (proveClaim_pendingCode hc)
  rw [ite_eq_right proof] at h
  by_cases short : frame.limits.execution.toNat <
      accountAccessCost fork (AccessKind.of target (frameWarm fork blockEnv run))
  · rw [ite_eq_left short] at h
    cases h
    exact good
  rw [ite_eq_right short] at h
  rcases frameResult_cases h with ⟨-, h⟩ | ⟨-, h⟩
  · split at h
    · -- The default code approves only by an approval.
      rename_i hd
      cases h
      obtain ⟨scope, ha⟩ := verifyApproval_approved hd
      exact (g1.attemptApproval hyp ha).of_sameWrites (KeyCheck.sameWrites _ _ _) rfl rfl rfl
    · cases h
      exact g1.of_sameWrites (KeyCheck.sameWrites _ _ _) rfl rfl rfl
    · cases h
      exact g1.of_sameWrites (KeyCheck.sameWrites _ _ _) rfl rfl rfl
    · cases h
  split at h
  · cases h
    exact g2
  -- A native vouch reads the current key and can write only to vouch storage.
  split at h
  · unfold Transactions.executeVouch at h
    dsimp only at h
    split at h
    · split at h <;> cases h <;> exact g2
    · cases h
      exact g2
  -- The keyed sender holds an indicator, so it cannot be the contract with this code.
  split at h
  · rename_i hruns
    split at h
    · cases h
      exact g2.of_sameWrites (KeyCheck.sameWrites _ _ _) rfl rfl rfl
    · cases h
      exact g2.of_sameWrites (KeyCheck.sameWrites _ _ _) rfl rfl rfl
    · cases h
    · rename_i hw
      cases h
      obtain ⟨_, -, hset⟩ := keyedSetDelegateOperation_eq_written hw
      have hne : address ≠ env.tx.sender := by
        intro he
        have keyed := isKeyedAccount_of_runsKeyedSetDelegate hruns
        rw [← he] at keyed
        simp only [isKeyedAccount, TransactionState.getAccountCode, g2.1.1.1, g2.1.1.2,
          Except.toOption, Option.any, isKeyedCode, Bool.and_eq_true, decide_eq_true_eq,
          beq_iff_eq] at keyed
        have none := hyp.noDelegate fork
        rw [keyed.2, delegatedAddress_ecdsaDisabledIndicator keyed.1] at none
        cases none
      refine FrameGood.of_sameWrites (KeyCheck.sameWrites _ _ _) rfl rfl rfl ?_
      exact ⟨g2.1.of_keepsAt (keepsAt_setCode hyp hset hne
          (indicators (hegota_le_of_runsKeyedSetDelegate hruns) _)),
        (TransactionState.blockState_setCode hset).trans g2.2.1,
        by rw [TransactionState.createdAccounts_setCode hset]; exact g2.2.2.1,
        by rw [TransactionState.pendingCode_setCode hset]; exact g2.2.2.2⟩
  split at h
  · rename_i runs
    cases h
    obtain ⟨active, _, eligible⟩ := runsDefaultOperation_sender runs
    have hne : address ≠ env.tx.sender := by
      intro he
      rw [← he] at eligible
      rcases eligible with empty | keyed
      · exact hyp.hash_ne (g2.1.1.1.symm.trans empty)
      · simp only [isKeyedAccount, TransactionState.getAccountCode, g2.1.1.1, g2.1.1.2,
          Except.toOption, Option.any, isKeyedCode, Bool.and_eq_true, decide_eq_true_eq,
          beq_iff_eq] at keyed
        have none := hyp.noDelegate fork
        rw [keyed.2, delegatedAddress_ecdsaDisabledIndicator keyed.1] at none
        cases none
    refine executeSetKey_preserves (P := FrameGood address code Inv parent)
      (fun _ valid => valid.of_sameWrites (SameWrites.recordStorageRead _ _ _) rfl rfl rfl)
      ?_ ?_ g2
    · intro s t valid hset
      exact ⟨valid.1.of_keepsAt (keepsAt_setCode hyp hset hne (indicators active _)),
        (TransactionState.blockState_setCode hset).trans valid.2.1,
        by rw [TransactionState.createdAccounts_setCode hset]; exact valid.2.2.1,
        by rw [TransactionState.pendingCode_setCode hset]; exact valid.2.2.2⟩
    · intro s t slot value _ _ valid hset
      exact ⟨valid.1.of_keepsAt (keepsAt_setStorage hset hne),
        (TransactionState.blockState_setStorage hset).trans valid.2.1,
        by rw [TransactionState.createdAccounts_setStorage hset]; exact valid.2.2.1,
        by rw [TransactionState.pendingCode_setStorage hset]; exact valid.2.2.2⟩
  split at h
  · split at h
    · cases h
    · cases h
      exact g2.of_sameWrites (SameWrites.withReadsOf _ _) rfl rfl rfl
  · rename_i first hprep
    obtain ⟨⟨evm, used⟩, hrun, h⟩ := bind_ok_iff.mp h
    have g3 :=
      FrameGood.call hyp indicators frames htarget hprep (apart first hprep) hrun g2
    split at h
    · -- A frame that succeeds writes the pending code hashes.
      have g4 : FrameGood address code Inv parent (evm.state.writePendingCode fork) := by
        refine ⟨goodAt_writePendingCode g3.1 fun _ => .of_none g3.2.2.2,
          (TransactionState.blockState_writePendingCode fork _).trans g3.2.1,
          fun hmem => g3.2.2.1 (by
            rwa [(TransactionState.writePendingCode_fields fork _).2.2.2.1] at hmem), ?_⟩
        -- The write clears the pending code hashes, from Hegotá.
        by_cases hf : fork < .hegota
        · rw [TransactionState.writePendingCode_of_lt _ hf]
          exact g3.2.2.2
        · rw [pendingCode_writePendingCode _ (Nat.le_of_not_lt hf)]
          exact Std.ExtTreeMap.getElem?_empty
      split at h
      -- The set-delegate operation rolls back to `s2`, or writes an indicator for the sender.
      · rename_i hr
        have back : FrameGood address code Inv parent (evm.state.restoreTxState s2) :=
          ⟨g2.1.of_keepsAt (keepsAt_restoreTxState (g3.2.1.trans g2.2.1.symm)), g3.2.1,
            g3.2.2.1, g2.2.2.2⟩
        split at h
        · cases h
          exact back
        · cases h
          exact back
        · cases h
        · rename_i hw
          cases h
          obtain ⟨_, -, -, -, -, -, -, -, hset⟩ := setDelegateOperation_eq_written hw
          -- The sender has no code, so it is not the account that holds `code`.
          have hne : address ≠ env.tx.sender := by
            intro he
            have hs : target = env.tx.sender := htg.symm.trans (sender_of_runsSetDelegate hr).2
            have hc := codeHash_of_runsSetDelegate hr
            have hh := g1.1.1.1
            rw [he, ← hs, hc] at hh
            exact hyp.hash_ne hh.symm
          exact ⟨g4.1.of_keepsAt (keepsAt_setCode hyp hset hne
              (indicators (hegota_le_of_runsSetDelegate hr) _)),
            (TransactionState.blockState_setCode hset).trans g4.2.1,
            by rw [TransactionState.createdAccounts_setCode hset]; exact g4.2.2.1,
            by rw [TransactionState.pendingCode_setCode hset]; exact g4.2.2.2⟩
      · cases h
        exact g4
    · cases h
      exact g3

/-! ## The loop -/

/-- A rollback keeps the invariant and the account that the loop state and the point both keep. -/
theorem FrameGood.rollback {parent : BlockState} {run : FrameRun} {point : FrameCheckpoint}
    (grun : FrameGood address code Inv parent run.state)
    (gpoint : FrameGood address code Inv parent point.run.state) :
    FrameGood address code Inv parent (run.rollback point).state :=
  ⟨gpoint.1.of_keepsAt (keepsAt_restoreTxState (grun.2.1.trans gpoint.2.1.symm)), grun.2.1,
    grun.2.2.1, gpoint.2.2.2⟩

variable (address code Inv) in
/-- The loop state, and the point that it can roll back to, keep the invariant and the account. -/
def FrameLoopGood (parent : BlockState) (loop : FrameLoop) : Prop :=
  FrameGood address code Inv parent loop.run.state ∧
    (∀ point, loop.batch = some point → FrameGood address code Inv parent point.run.state)

/-- The frames from any index on keep the invariant and the account at `address`.

Each call that runs `code` at `address` must keep them, with the gas meter of frames.

No frame of the call of a frame that the loop reaches may output a code that collides.

From Hegotá, no indicator of EIP-7851 may collide with `code`. -/
theorem runFrames_goodAt (hyp : CodeHyp code)
    (indicators : .hegota ≤ fork → IndicatorsApartFrom code)
    (frames : FramesKeepCode address code fork FrameGasMeter Inv)
    {blockEnv : BlockEnvironment fork} {env : FrameTxEnv} {gasPrice : Nat}
    {precompiles : Address → Option Address} {parent : BlockState} :
    ∀ (list : List Frame) (index : Nat) (loop : FrameLoop) (run : FrameRun),
      (∀ pos frame r,
        FramesVisit fork blockEnv env gasPrice precompiles list index loop pos frame r →
        FrameCallApart code blockEnv env gasPrice precompiles pos frame r) →
      FrameLoopGood address code Inv parent loop →
      runFrames fork blockEnv env gasPrice precompiles list index loop = .ok run →
      FrameGood address code Inv parent run.state
  | [], _, loop, run, _, valid, h => by
    cases h
    exact valid.1
  | frame :: rest, index, loop0, run, apart, valid, h0 => by
    have unfolded := fun more =>
      runFrames.eq_2 fork blockEnv env gasPrice precompiles index loop0 frame more
    -- A frame with the atomic batch flag may open a batch at the loop state.
    have v1 : FrameLoopGood address code Inv parent (if frame.flags.atomicBatch = true ∧
        loop0.batch.isNone = true then { loop0 with batch := some ⟨index, loop0.run⟩ }
        else loop0) := by
      split
      · refine ⟨valid.1, fun point hp => ?_⟩
        cases hp
        exact valid.1
      · exact valid
    -- The run of the frame is that of the loop state.
    have hrun0 : (if frame.flags.atomicBatch = true ∧ loop0.batch.isNone = true then
        { loop0 with batch := some ⟨index, loop0.run⟩ } else loop0).run = loop0.run := by
      split <;> rfl
    generalize (if frame.flags.atomicBatch = true ∧ loop0.batch.isNone = true then
      { loop0 with batch := some ⟨index, loop0.run⟩ } else loop0) = loop at v1 hrun0 unfolded
    by_cases hskip : loop.skip = true
    -- A frame of a failed batch never runs.
    · simp only [hskip, ↓reduceIte] at unfolded
      refine runFrames_goodAt hyp indicators frames rest (index + 1) _ run
        (fun pos f r hv => apart pos f r (.tail unfolded hv)) ?_ ((unfolded rest).symm.trans h0)
      unfold FrameLoopGood at v1 ⊢
      split
      · exact v1
      · exact ⟨v1.1, fun _ hp => nomatch hp⟩
    simp only [hskip, Bool.false_eq_true, ↓reduceIte] at unfolded
    -- A `SENDER` frame needs the approval of execution.
    by_cases hsend : frame.mode = FrameMode.sender ∧ !loop.run.st.senderApproved = true
    · have h := ((unfolded rest).trans (ite_eq_left hsend)).symm.trans h0
      cases h
    replace unfolded := fun more => (unfolded more).trans (ite_eq_right hsend)
    -- The frame runs after the transient storage goes.
    obtain ⟨outcome, hout, -⟩ := bind_ok_iff.mp ((unfolded rest).symm.trans h0)
    replace unfolded := fun more => (unfolded more).trans (by rw [hout])
    have vout : FrameGood address code Inv parent outcome.run.state := by
      refine executeFrame_goodAt hyp indicators frames ?_ ?_ (mapError_ok_iff.mp hout)
      · have ap := apart index frame _ .here
        rw [← hrun0] at ap
        exact ap
      · exact v1.1
    -- A proof frame that fails makes the transaction invalid.
    by_cases hcf : frame.mode = FrameMode.proof ∧ outcome.receipt.status = FrameStatus.failure
    · have h := ((unfolded rest).trans (ite_eq_left hcf)).symm.trans h0
      cases h
    replace unfolded := fun more => (unfolded more).trans (ite_eq_right hcf)
    -- A `VERIFY` frame that fails makes the transaction invalid.
    by_cases hver : frame.mode = FrameMode.verify ∧ outcome.receipt.status = FrameStatus.failure
    · have h := ((unfolded rest).trans (ite_eq_left hver)).symm.trans h0
      cases h
    replace unfolded := fun more => (unfolded more).trans (ite_eq_right hver)
    refine runFrames_goodAt hyp indicators frames rest (index + 1) _ run
      (fun pos f r hv => apart pos f r (.tail unfolded hv)) ?_ ((unfolded rest).symm.trans h0)
    unfold FrameLoopGood at v1 ⊢
    -- A failed frame of a batch rolls back to the start of the batch.
    split
    · rename_i point hpoint
      have vback := FrameGood.rollback (point := point) vout (v1.2 _ hpoint)
      split
      · split
        · exact ⟨vback, fun _ hp => nomatch hp⟩
        · exact ⟨vback, v1.2⟩
      · split
        · exact ⟨vout, fun _ hp => nomatch hp⟩
        · exact ⟨vout, v1.2⟩
    · exact ⟨vout, v1.2⟩

/-! ## The transaction -/

/-- The frames and the fees of a frame transaction keep the invariant and the account at `address`.

Each call that runs `code` at `address` must keep them, with the gas meter of frames.

No frame of the transaction may output a code that collides with `code`.

From Hegotá, no indicator of EIP-7851 may collide with `code`.

The transaction must not have created the account.

No code hash may be pending at `address` where the frames start. -/
theorem processFrameTransaction_goodAt (hyp : CodeHyp code)
    (indicators : .hegota ≤ fork → IndicatorsApartFrom code)
    (frames : FramesKeepCode address code fork FrameGasMeter Inv)
    {blockEnv : BlockEnvironment fork} {validation : FrameValidation} {env : FrameTxEnv}
    {fees : FrameFees} {baseFee blobBaseFee : Nat} {state : TransactionState}
    {precompiles : Address → Option Address} {out : FrameTxOutput}
    (apart : FrameTransactionApart code blockEnv env fees.gasPrice precompiles state)
    (good : GoodAt address code Inv state) (fresh : address ∉ state.createdAccounts)
    (pending : state.pendingCode[address]? = none)
    (h : processFrameTransaction fork blockEnv validation env fees baseFee blobBaseFee state
      precompiles = .ok out) :
    GoodAt address code Inv out.state := by
  unfold processFrameTransaction at h
  obtain ⟨run, hrun, h⟩ := bind_ok_iff.mp h
  -- The loop starts with no batch.
  have grun := runFrames_goodAt (parent := state.blockState) hyp indicators frames _ _ _ run apart
    ⟨⟨good, rfl, fresh, pending⟩, fun _ hp => nomatch hp⟩ hrun
  split at h
  · -- The payer gets the rest of the escrow, then the coinbase gets the tip.
    obtain ⟨paid, hpaid, h⟩ := bind_ok_iff.mp h
    obtain ⟨tipped, htipped, h⟩ := bind_ok_iff.mp h
    cases h
    exact (grun.1.of_keepsAt (keepsAt_createEther hyp (mapError_ok_iff.mp hpaid))).of_keepsAt
      (keepsAt_createEther hyp (mapError_ok_iff.mp htipped))
  · cases h

end EthLib.Execution.Transactions
