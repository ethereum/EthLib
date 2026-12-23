module

public import EthLib.Execution.Proofs.Evm.Call.SlotSurplusRun
public import EthLib.Execution.Proofs.Transactions.StateGas
public import EthLib.Execution.Proofs.Transactions.StorageAt

/-!
# Proofs: the gas left of a transaction from Glamsterdam is at most its gas limit

The net state gas of the message is at least zero, so the gas left fits in the gas limit.

Source: [EIP-8037][eip8037], its reservoir model and its accounting for halts and reverts.

[eip8037]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-8037.md#transaction-level-gas-accounting-reservoir-model
-/

@[expose] public section

namespace EthLib.Execution.Transactions

open EthLib.Base
open EthLib.Execution.Evm

variable {fork : Fork}

/-! ## The meter of the first frame -/

/-- The later meter holds at most its starting reservoir, in its reservoir and in its baseline.

It does so whenever the earlier meter does. -/
private def Floored (a b : StateGasMeter) : Prop :=
  a.reservoir ≤ a.grant → a.baseline ≤ a.grant → b.reservoir ≤ b.grant ∧ b.baseline ≤ b.grant

/-- A meter that keeps the bounds after one that keeps them keeps them. -/
private theorem Floored.trans {a b c : StateGasMeter} (hab : Floored a b) (hbc : Floored b c) :
    Floored a c :=
  fun hr hb => hbc (hab hr hb).1 (hab hr hb).2

/-- A charge of execution gas keeps the bounds. -/
private theorem Floored.charge {meter after : StateGasMeter} {amount : Nat}
    (h : GasMeter.charge meter amount = .ok after) : Floored meter after := by
  simp only [GasMeter.charge, StateGasMeter.charge] at h
  split at h
  · cases h
  · cases h
    exact fun hr hb => ⟨hr, hb⟩

/-- A charge of state gas keeps the bounds, since it only lowers the reservoir. -/
private theorem Floored.chargeState {meter after : StateGasMeter} {amount : Nat}
    (h : GasMeter.chargeState meter amount = .ok after) : Floored meter after := by
  simp only [GasMeter.chargeState, StateGasMeter.chargeState] at h
  split at h
  · cases h
    exact fun hr hb => ⟨by dsimp only; omega, hb⟩
  · split at h
    · cases h
      exact fun _ hb => ⟨Nat.zero_le _, hb⟩
    · cases h

/-- A commit keeps the bounds, since it sets the baseline to the reservoir. -/
private theorem Floored.commit (meter : StateGasMeter) : Floored meter (GasMeter.commit meter) :=
  fun hr _ => ⟨hr, hr⟩

/-! ## The fresh slots of the first frame -/

open EthLib.Execution.State (TransactionState)
open EthLib.Execution.State.TransactionState
  (freshSlots_modifyState freshSlots_recordAccountRead freshSlots_setCode)

/-- An authorization that sets the code of its authority adds no fresh slot. -/
private theorem freshSlots_delegate {state state' : TransactionState} {authority : Address}
    {auth : Authorization} {refund : Nat}
    (h : delegate fork state authority auth = .ok (state', refund)) :
    state'.freshSlots ⊆ state.freshSlots := by
  obtain ⟨coded, hcode, h⟩ := bind_ok_iff.mp h
  obtain ⟨bumped, hnonce, h⟩ := bind_ok_iff.mp h
  cases h
  exact (freshSlots_modifyState hnonce).trans (freshSlots_setCode hcode)

/-- One authorization adds no fresh slot. -/
private theorem freshSlots_applyAuthorization {Meter : Type} [GasMeter Meter] {chainId : Nat}
    {done done' : Delegations Meter} {auth : Authorization}
    (h : applyAuthorization fork chainId done auth = .ok done') :
    done'.state.freshSlots ⊆ done.state.freshSlots := by
  rcases applyAuthorization_cases h with rfl | ⟨authority, -, -, ⟨-, rfl⟩ |
    ⟨-, paid, state, refund, hpay, hdelegate, rfl⟩⟩
  · exact subset_rfl
  · exact subset_rfl
  · -- The payment keeps the state, and a record of a read keeps every word.
    obtain ⟨hstate, -, -⟩ := state_payAuthorization hpay
    rw [hstate] at hdelegate
    have hread := freshSlots_recordAccountRead done.state authority
    exact hread ▸ freshSlots_delegate hdelegate

/-- A list of authorizations adds no fresh slot. -/
private theorem freshSlots_foldlM_applyAuthorization {Meter : Type} [GasMeter Meter]
    {chainId : Nat} :
    ∀ {auths : List Authorization} {start done : Delegations Meter},
      auths.foldlM (applyAuthorization fork chainId) start = .ok done →
      done.state.freshSlots ⊆ start.state.freshSlots :=
  fun {_ _ _} => foldlM_ok_rel (fun a b : Delegations Meter =>
      b.state.freshSlots ⊆ a.state.freshSlots) (fun _ => subset_rfl) (fun one two => two.trans one)
    (fun _ _ _ h => freshSlots_applyAuthorization h)

/-- The first frame of a message has no new fresh slot, and runs at the address of the message. -/
theorem prepareFirstFrame_slots {Meter : Type} [GasMeter Meter] {chainId : Nat}
    -- Take the message, its states, the authorizations, the paid first writes and the first frame.
    {message : Message fork} {state : TransactionState} {substate : Substate}
    {auths : List Authorization} {paid : Std.ExtTreeSet Address} {first : FirstFrame fork Meter}
    -- The preparation of the first frame succeeds with `first`.
    (h : prepareFirstFrame (Meter := Meter) chainId message state substate auths paid =
      .ok first) :
    -- Every fresh slot of the first frame is a fresh slot of `state`.
    first.state.freshSlots ⊆ state.freshSlots ∧
      -- The first frame runs at the address of the message.
      first.message.currentTarget = message.currentTarget ∧
      -- A creation runs at an address with no nonce or code.
      (message.target = none → ¬HasNonceOrCode first.state message.currentTarget) ∧
      -- A call whose frame holds code goes to a recipient with a nonce or code.
      ∀ target, message.target = some target → first.message.code.size ≠ 0 →
        HasNonceOrCode first.state target := by
  cases htgt : message.target with
  | none =>
    obtain ⟨run, rfl⟩ := prepareFirstFrame_create_steps htgt h
    -- A creation reads its address, which has no nonce and no code.
    obtain ⟨hn, hc⟩ := TransactionState.accountDeployable_eq_true_iff.mp run.deployable
    refine ⟨subset_of_eq (freshSlots_recordAccountRead _ _), rfl, fun _ hnc => ?_, fun _ => nofun⟩
    rcases hnc with hnc | hnc
    · simp only [FirstFrame.ofMeter, TransactionState.getAccount_recordAccountRead] at hn hnc
      exact absurd (hn ▸ hnc) (by decide)
    · exact hnc (by simpa [FirstFrame.ofMeter] using hc)
  | some target =>
    -- The recipient holds the code of the frame, or a delegation indicator.
    obtain ⟨run, rfl⟩ := prepareFirstFrame_call_steps htgt h
    -- Name the read of the code of the recipient, as the rest of the proof rewrites it.
    have hcode := run.codeOk
    have vdone : run.done.state.freshSlots ⊆ state.freshSlots :=
      freshSlots_foldlM_applyAuthorization (start := ⟨state, _, 0, _, paid, ∅⟩) run.doneOk
    -- The read of the recipient, if the call makes one, keeps the fresh slots.
    have v1 : run.read.freshSlots ⊆ state.freshSlots :=
      run.read_of (by rw [freshSlots_recordAccountRead]; exact vdone) vdone
    -- The empty code hash gives the empty code, so a recipient with code has a code hash.
    have hheld : run.code.size ≠ 0 → HasNonceOrCode run.read target := by
      intro hsz
      refine .inr fun hempty => hsz ?_
      rw [TransactionState.getAccount_recordAccountRead, hempty,
        TransactionState.getCode_recordAccountRead] at hcode
      simp only [TransactionState.getCode, ↓reduceIte, Except.ok.injEq] at hcode
      rw [← hcode]
      rfl
    -- The frame starts from the read of its code: of the recipient, or also of the delegate.
    refine run.result_of (fun _ => ?_) fun delegate _ hd => ?_
    · -- With no delegate, a nonempty frame runs the code of its recipient.
      refine ⟨?_, rfl, nofun, fun t ht hsz => ?_⟩
      · show (run.read.recordAccountRead target).freshSlots ⊆ _
        rw [freshSlots_recordAccountRead]
        exact v1
      · obtain rfl : target = t := Option.some.inj ht
        exact hheld (size_ne_zero_of_firstFrameCode hsz)
    · -- A delegate comes from a delegation indicator, which is not empty.
      have hsz : run.code.size ≠ 0 := by
        split at hd
        · exact size_ne_zero_of_firstFrameCode (size_ne_zero_of_delegatedAddress hd)
        · cases hd
      refine ⟨?_, rfl, nofun, fun t ht _ => ?_⟩
      · show ((run.read.recordAccountRead target).recordAccountRead delegate).freshSlots ⊆ _
        rw [freshSlots_recordAccountRead, freshSlots_recordAccountRead]
        exact v1
      · obtain rfl : target = t := Option.some.inj ht
        exact hheld hsz

/-- An authorization that sets the code of its authority keeps each nonce or code.

The authority ends with a positive nonce, whatever code it held. -/
private theorem hasNonceOrCode_delegate {state state' : TransactionState} {authority : Address}
    {auth : Authorization} {refund : Nat}
    (h : delegate fork state authority auth = .ok (state', refund))
    -- The nonce of the authority is not the greatest nonce of EIP-2681.
    (guard : (state.getAccount authority).nonce ≠ State.MAX_NONCE) (other : Address)
    (hnc : HasNonceOrCode state other) : HasNonceOrCode state' other := by
  obtain ⟨coded, hcode, h⟩ := bind_ok_iff.mp h
  obtain ⟨bumped, hnonce, h⟩ := bind_ok_iff.mp h
  cases h
  -- The new code keeps the nonce of the authority.
  have guard' : (coded.getAccount authority).nonce ≠ State.MAX_NONCE := by
    rw [(TransactionState.getAccount_setCode hcode).1]
    exact guard
  by_cases hne : other = authority
  · subst hne
    obtain ⟨hself, -⟩ := TransactionState.getAccount_incrementNonce hnonce
    left
    rw [hself]
    exact UInt64.le_iff_toNat_le.mpr (by dsimp only; rw [State.nonce_add_one_toNat guard']; simp)
  · obtain ⟨-, hother⟩ := TransactionState.getAccount_setCode hcode
    exact (keepsNonceOrCode_incrementNonce guard' hnonce).2 other
      ((HasNonceOrCode.congr (by unfold TransactionState.getAccount; rw [hother other hne])).mpr
        hnc)

/-- One authorization keeps each nonce or code. -/
private theorem hasNonceOrCode_applyAuthorization {Meter : Type} [GasMeter Meter] {chainId : Nat}
    {done done' : Delegations Meter} {auth : Authorization}
    (h : applyAuthorization fork chainId done auth = .ok done') (other : Address)
    (hnc : HasNonceOrCode done.state other) : HasNonceOrCode done'.state other := by
  rcases applyAuthorization_cases h with rfl | ⟨authority, hscope, -, ⟨-, rfl⟩ |
    ⟨haccept, paid, state, refund, hpay, hdelegate, rfl⟩⟩
  · exact hnc
  · exact ((SameWrites.recordAccountRead _ _).keepsNonceOrCode rfl).2 other hnc
  · obtain ⟨hstate, -, -⟩ := state_payAuthorization hpay
    rw [hstate] at hdelegate
    -- The authority takes the authorization only at its nonce, below `2^64 - 1`.
    have guard : (done.state.getAccount authority).nonce ≠ State.MAX_NONCE := by
      rw [nonce_of_authorityAccepts haccept]
      exact UInt64.ne_of_lt (nonce_lt_of_authorizationInScope hscope)
    exact hasNonceOrCode_delegate hdelegate guard other
      (((SameWrites.recordAccountRead _ _).keepsNonceOrCode rfl).2 other hnc)

/-- A list of authorizations keeps each nonce or code. -/
private theorem hasNonceOrCode_foldlM_applyAuthorization {Meter : Type} [GasMeter Meter]
    {chainId : Nat} :
    ∀ {auths : List Authorization} {start done : Delegations Meter},
      auths.foldlM (applyAuthorization fork chainId) start = .ok done →
      ∀ other, HasNonceOrCode start.state other → HasNonceOrCode done.state other :=
  fun {_ _ _} => foldlM_ok_rel (fun a b : Delegations Meter =>
      ∀ other, HasNonceOrCode a.state other → HasNonceOrCode b.state other)
    (fun _ _ h => h) (fun one two other h => two other (one other h))
    (fun _ _ _ h other hnc => hasNonceOrCode_applyAuthorization h other hnc)

/-- The first frame of a message keeps each nonce or code. -/
theorem hasNonceOrCode_prepareFirstFrame {Meter : Type} [GasMeter Meter]
    {chainId : Nat} {message : Message fork} {state : TransactionState} {substate : Substate}
    {auths : List Authorization} {paid : Std.ExtTreeSet Address} {first : FirstFrame fork Meter}
    (h : prepareFirstFrame (Meter := Meter) chainId message state substate auths paid =
      .ok first) (other : Address) (hnc : HasNonceOrCode state other) :
    HasNonceOrCode first.state other := by
  cases htgt : message.target with
  | none =>
    obtain ⟨_, rfl⟩ := prepareFirstFrame_create_steps htgt h
    exact ((SameWrites.recordAccountRead _ _).keepsNonceOrCode rfl).2 other hnc
  | some target =>
    obtain ⟨done, hdone, s1, _, code, hs1, -, hread, hframe⟩ :=
      prepareFirstFrame_call_eq_ok htgt h
    have hdone' := hasNonceOrCode_foldlM_applyAuthorization
      (start := ⟨state, _, 0, _, paid, ∅⟩) hdone other hnc
    have h1 : HasNonceOrCode s1 other := by
      rw [hs1]
      split
      · exact ((SameWrites.recordAccountRead _ _).keepsNonceOrCode rfl).2 other hdone'
      · exact hdone'
    have h2 : HasNonceOrCode (s1.recordAccountRead target) other :=
      ((SameWrites.recordAccountRead _ _).keepsNonceOrCode rfl).2 other h1
    rcases hframe with ⟨-, rfl⟩ | ⟨delegate, _, _, -, -, -, rfl⟩
    · exact h2
    · exact (((SameWrites.recordAccountRead (s1.recordAccountRead target) delegate)
        |>.keepsNonceOrCode rfl).2 other h2 :)

/-! ## The net state gas of the message -/

/-- From Glamsterdam, the message of a transaction uses a net state gas of at least zero. -/
theorem processMessageCall_stateGasUsed_nonneg
    -- The fork is Glamsterdam or later.
    (hfork : .glamsterdam ≤ fork)
    -- Take the chain, the message, its states, the authorizations, the paid writes and the output.
    {chainId : Nat} {message : Message fork}
    {state : TransactionState} {substate : Substate} {auths : List Authorization}
    {paid : Std.ExtTreeSet Address} {output : CallOutput}
    -- The state has no fresh slot, as a transaction with no storage write has.
    (hfresh : state.freshSlots = ∅)
    -- A call runs at its recipient, as the message of a transaction does.
    (recipient : ∀ target, message.target = some target → target = message.currentTarget)
    -- The message call gives `output`.
    (h : processMessageCall (Meter := StateGasMeter) chainId message state substate auths paid =
      .ok output) :
    -- The net state gas used is at least zero.
    0 ≤ output.stateGasUsed := by
  rw [processMessageCall_unfold] at h
  split at h
  · -- A halt before the first frame uses no state gas.
    split at h
    · cases h
    · cases h
      simp [CallOutput.ofHalt]
  rename_i first hfirst
  -- The meter of the first frame holds at most its starting reservoir, so its floor is not below 0.
  obtain ⟨hres, hbase⟩ := meter_prepareFirstFrame (Q := Floored) (fun _ hr hb => ⟨hr, hb⟩)
    Floored.trans Floored.charge Floored.chargeState Floored.commit hfirst
    (Nat.le_refl _) (Nat.le_refl _)
  have hfloor : 0 ≤ min first.meter.stateGasUsed first.meter.restore.stateGasUsed := by
    simp only [StateGasMeter.stateGasUsed, StateGasMeter.restore]
    omega
  -- A refill of state gas can raise what a frame holds above what it started with.
  --
  -- Each refill of a run still follows a charge of the same transaction.
  --
  -- The fresh slots of the accounts with a nonce or code count those charges.
  --
  -- A transaction with no write has none, and its authorizations write no storage.
  --
  -- The state of the first frame counts no slot.
  obtain ⟨hslots, hcur, hcreate, hcall⟩ := prepareFirstFrame_slots hfirst
  have hzero : (nonceOrCodeFreshSlots first.state).card = 0 := by
    rw [hfresh, Finset.subset_empty] at hslots
    simp [nonceOrCodeFreshSlots, nonceOrCodeSlots, hslots]
  -- So it has no stuck slot either.
  have hstuck : (stuckFreshSlots fork first.message.txEnv first.message.currentTarget
      first.state).card = 0 :=
    Nat.le_zero.mp (hzero ▸ Finset.card_le_card (stuckFreshSlots_subset _ _ _))
  -- A frame that pays for its slots from that meter then uses a net state gas of at least 0.
  have finish : ∀ (evm : Evm fork StateGasMeter) (refund : Nat) touched,
      MessagePays first.message first.state first.substate first.meter evm →
      0 ≤ (CallOutput.ofFrame evm refund touched).stateGasUsed := by
    intro evm refund touched hpays
    obtain ⟨-, -, hpays⟩ := hpays
    have hs : (CallOutput.ofFrame evm refund touched).stateGasUsed =
        StateGasMeter.stateGasUsed evm.gas := stateGasUsed_ofFrame evm refund touched
    rw [hs]
    rw [hzero, hstuck] at hpays
    -- The stuck slots at the end are some of its fresh slots.
    have hle := Finset.card_le_card (stuckFreshSlots_subset first.message.txEnv
      first.message.currentTarget evm.state)
    have hcount : (0 : Int) ≤ GasCosts.STORAGE_SET_STATE_GAS *
        ((((nonceOrCodeFreshSlots evm.state).card : Int) -
            (stuckFreshSlots fork first.message.txEnv first.message.currentTarget
              evm.state).card) - (((0 : Nat) : Int) - ((0 : Nat) : Int))) :=
      Int.mul_nonneg (Int.natCast_nonneg _) (by omega)
    omega
  -- Its run pays state gas for each slot that it makes fresh.
  split at h
  · -- A creation runs at an address with no nonce or code.
    rename_i htgt
    obtain ⟨⟨evm, used⟩, hrun, h⟩ := bind_ok_iff.mp h
    cases h
    exact finish _ _ _ (processCreateMessage_messagePays hfork (hcur ▸ hcreate htgt) hrun)
  · -- A call runs the code of its recipient, the address it runs at.
    rename_i target htgt
    obtain ⟨⟨evm, used⟩, hrun, h⟩ := bind_ok_iff.mp h
    cases h
    refine finish _ _ _ (processMessage_messagePays hfork (fun hsz => ?_) hrun)
    rw [hcur, ← recipient target htgt]
    exact hcall target htgt hsz

/-- Buying gas adds no fresh slot, since it raises a nonce and takes a fee. -/
theorem freshSlots_buyGas {env : BlockEnvironment fork} {state state' : TransactionState}
    {sender : Address} {tx : Transaction} {lifted : LiftedRules}
    (h : buyGas env state sender tx lifted = .ok state') :
    state'.freshSlots ⊆ state.freshSlots := by
  unfold buyGas at h
  obtain ⟨mid, h1, h2⟩ := bind_ok_iff.mp h
  exact (freshSlots_modifyState h2).trans (freshSlots_modifyState h1)

/-- From Glamsterdam, the net state gas of a transaction that buys its gas is at least zero. -/
theorem stateGasUsed_nonneg_of_buyGas
    -- The fork is Glamsterdam or later.
    (hGlam : .glamsterdam ≤ fork)
    -- Take the environments, the block state, the sender, the target and the transaction.
    {env : BlockEnvironment fork} {txEnv : TransactionEnvironment fork} {block : State.BlockState}
    {sender target : Address} {tx : Transaction}
    -- Take the nonce of the sender, the chain id, and the gas and the reservoir of the message.
    {nonce chainId gas reservoir : Nat}
    -- Take the state after buying gas, the message, what else it starts with, and its output.
    {bought : TransactionState} {message : Message fork} {substate : Substate}
    {auths : List Authorization} {paid : Std.ExtTreeSet Address} {output : CallOutput}
    -- The message goes to `target`.
    (hTarget : messageTarget sender nonce tx = .ok target)
    -- The sender buys the gas on the state of the block, which gives the state `bought`.
    (hBought : buyGas env (.ofBlock block) sender tx = .ok bought)
    -- The transaction gives `message`.
    (hMessage : transactionMessage env txEnv sender target gas tx = .ok message)
    -- The message call, with the reservoir and on the state `bought`, gives `output`.
    (hOutput : processMessageCall (Meter := StateGasMeter) chainId { message with reservoir }
      bought substate auths paid = .ok output) :
    -- The net state gas used is at least zero.
    0 ≤ output.stateGasUsed := by
  -- The paid state has no fresh slot, since buying gas writes no word of the storage.
  have hfresh : bought.freshSlots = ∅ := by
    have hsub := freshSlots_buyGas hBought
    rwa [TransactionState.freshSlots_ofBlock, Finset.subset_empty] at hsub
  refine processMessageCall_stateGasUsed_nonneg hGlam hfresh ?_ hOutput
  -- A call of a transaction runs at its recipient.
  exact recipient_of_transactionMessage (message := message) hTarget hMessage

/-- From Glamsterdam, a transaction leaves at most its gas limit less its intrinsic gas. -/
theorem processTransaction_gasLeft_le_of_glamsterdam {env : BlockEnvironment fork}
    {block : State.BlockState} {included : Included} {tx : Transaction} {out : TransactionOutput}
    -- The fork is Glamsterdam or later.
    (hGlam : .glamsterdam ≤ fork)
    -- The transaction runs to the output `out`.
    (h : processTransaction env block included tx = .ok out) :
    -- The gas past the intrinsic gas splits into the execution gas and the reservoir.
    let gas := allocateGas fork tx included.intrinsicGas
    -- The run of the transaction has a target, a state after buying gas, a message and an output.
    ∃ target bought message output,
      -- The message goes to `target`.
      messageTarget included.sender
          ((State.TransactionState.ofBlock block).getAccount included.sender).nonce.toNat tx =
        .ok target ∧
      -- The sender buys the gas, which gives the state `bought`.
      buyGas env (State.TransactionState.ofBlock block) included.sender tx = .ok bought ∧
      -- The transaction gives `message`, with the execution gas.
      transactionMessage env
          { origin := included.sender
            gasPrice := included.gasPrice
            blobVersionedHashes := fun _ => tx.blobHashes
            precompiles := some }
          included.sender target gas.execution tx = .ok message ∧
      -- The message call, with the reservoir, gives `output`.
      processMessageCall (Meter := StateGasMeter) env.chainId.toNat
          { message with reservoir := gas.reservoir } bought
          (startSubstate fork env.coinbase included.sender target tx) tx.authorizations
          (paidWrites included.sender target tx) = .ok output ∧
      -- The gas left and the reservoir left sum to at most the gas limit less the intrinsic gas.
      output.gasLeft + output.reservoir ≤ tx.gas.toNat - included.intrinsicGas := by
  obtain ⟨target, bought, message, output, hTarget, hBought, hMessage, hOutput, -, -⟩ :=
    processTransaction_gasUsed_of_glamsterdam hGlam h
  refine ⟨target, bought, message, output, hTarget, hBought, hMessage, hOutput, ?_⟩
  have hnonneg := stateGasUsed_nonneg_of_buyGas hGlam hTarget hBought hMessage hOutput
  -- The run leaves at most what it is given, the gas limit less the intrinsic gas.
  have hsum := allocateGas_add fork tx included.intrinsicGas
  have hmg := gas_transactionMessage hMessage
  have hheld := processMessageCall_spent_le hOutput
  dsimp only at hheld
  rw [hmg] at hheld
  -- So the gas used before the refund, the gas limit less what is left, never floors at zero.
  omega

end EthLib.Execution.Transactions
