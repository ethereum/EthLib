module

public import EthLib.Execution.Proofs.Evm.Call.StatePaidSteps
public import EthLib.Execution.Proofs.Evm.Call.Create
public import EthLib.Execution.Proofs.Evm.Call.Instructions
public import EthLib.Execution.Proofs.Evm.Call.LogsPaidSteps

/-!
# Proofs: each step of a frame transaction pays for its state gas, given what its messages pay

A call or a creation passes its pool to its message, and takes back what the message leaves.

A message pays for its state gas when its potential drops by at most 8160 per unit of its gas.

A failed message counts the payer of its caller, since its caller drops its approval context.

The state gas of a new account comes with at least 9000 execution gas for a call that sends value.

It comes with at least 12000 execution gas for a creation.

Source: [EIP-8141][eip-8141], the frame gas pools, and [EIP-8037][eip-8037], the state gas prices.

[eip-8141]: https://github.com/ethereum/EIPs/blob/4ac9c0fd0002975c199cfdecc49f9c025d036bd6/EIPS/eip-8141.md#frame-gas-pools
[eip-8037]: https://github.com/ethereum/EIPs/blob/d44d2fd4d748a6b5620529e377349d865e9fc7f0/EIPS/eip-8037.md#parameter-changes
-/

@[expose] public section

namespace EthLib.Execution.Evm

open EthLib.Base (Address Fork U256)
open EthLib.Execution.State (TransactionState)
open GasCosts

variable {fork : Fork} {allowance : Nat}

/-! ## What a message pays -/

/-- The payer that a message passes to its caller: its own on success, the caller's on failure. -/
def endedPayer (substate : Substate) (ended : Evm fork FrameGasMeter) : Nat :=
  if ended.error.isNone then payerSet ended else substatePayer substate

/-- A message that starts with `meter` and `substate` pays for the state gas it draws.

It keeps the baseline, and holds no more gas.

Its potential is its pool up to its baseline, plus the allowance once it has a payer.

The potential drops by at most 8160 per unit of execution gas spent.

That needs each nonce increment of its frame transaction to take at most `allowance`. -/
def MessageStatePaid (allowance : Nat) (message : Message fork) (_state : TransactionState)
    (substate : Substate) (meter : FrameGasMeter) (ended : Evm fork FrameGasMeter) : Prop :=
  -- The state is unused: the relation of a message takes the state, whether it reads it or not.
  NoncesPaid allowance message.txEnv →
    ended.gas.baseline = meter.baseline ∧ ended.gas.gasLeft ≤ meter.gasLeft ∧
      substatePayer substate ≤ endedPayer substate ended ∧
      min meter.pool meter.baseline + allowance * substatePayer substate +
          8160 * ended.gas.gasLeft ≤
        min ended.gas.pool ended.gas.baseline + allowance * endedPayer substate ended +
          8160 * meter.gasLeft

/-- What a step from `evm` pays, when each message it sends ends in a frame that `C` relates. -/
def StepResult.Pays (allowance : Nat)
    (C : Evm fork FrameGasMeter → Message fork → Evm fork FrameGasMeter → Prop)
    (evm : Evm fork FrameGasMeter) : StepResult fork FrameGasMeter → Prop :=
  StepResult.Reaches (StateRel allowance) C evm

/-! ## The frame that resumes after a message -/

/-- A caller with no pool and no error pays for what its child drew, once it takes the child in.

A child that failed gives back `newAccount` state gas too.

The caller passed `reservoir` and `gas` to the child. -/
theorem resumed_paid {caller child : Evm fork FrameGasMeter} {gas reservoir newAccount : Nat}
    {message : Message fork} (noncesPaid : NoncesPaid allowance message.txEnv)
    (hM : MessageStatePaid allowance message caller.state caller.substate.child
      (GasMeter.start gas reservoir) child)
    (pool : caller.gas.pool = 0) (error : caller.error = none) :
    let inc := if child.error.isNone then incorporateChild fork caller child
      else refillStateGas (incorporateChild fork caller child) newAccount
    inc.message = caller.message ∧ inc.error = none ∧
      inc.gas.baseline = caller.gas.baseline ∧ inc.gas.gasLeft ≤ caller.gas.gasLeft + gas ∧
      payerSet caller ≤ payerSet inc ∧
      min (reservoir + newAccount) caller.gas.baseline + allowance * payerSet caller +
          8160 * inc.gas.gasLeft ≤
        min inc.gas.pool caller.gas.baseline + newAccount + allowance * payerSet inc +
          8160 * (caller.gas.gasLeft + gas) := by
  obtain ⟨hb, hg, hs, hp⟩ := hM noncesPaid
  have h0 : substatePayer caller.substate.child = payerSet caller := rfl
  simp only [GasMeter.start, endedPayer, h0] at hb hg hs hp
  intro inc
  by_cases hc : child.error.isNone = true
  · -- A child that succeeds passes on its payer.
    simp only [hc, ↓reduceIte] at hs hp
    have hi : inc = incorporateChild fork caller child := by simp only [inc, hc, ↓reduceIte]
    have hpay : payerSet inc = payerSet child := by
      rw [hi]
      unfold incorporateChild
      simp only [hc, ↓reduceIte]
      rfl
    have hgl : inc.gas.gasLeft = caller.gas.gasLeft + child.gas.gasLeft := by
      rw [hi]
      unfold incorporateChild
      simp only [hc, ↓reduceIte]
      rfl
    have hpl : inc.gas.pool = caller.gas.pool + child.gas.pool := by
      rw [hi]
      unfold incorporateChild
      simp only [hc, ↓reduceIte]
      rfl
    have hbl : inc.gas.baseline = caller.gas.baseline := by
      rw [hi]
      unfold incorporateChild
      simp only [hc, ↓reduceIte]
      rfl
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hi]
      exact message_incorporateChild _ _
    · rw [hi]
      unfold incorporateChild
      simp only [hc, ↓reduceIte]
      exact error
    · exact hbl
    · omega
    · omega
    · rw [hpay, hgl, hpl, pool, Nat.zero_add]
      generalize allowance * payerSet caller = x at *
      generalize allowance * payerSet child = y at *
      have := Nat.mul_le_mul_left 8160 hg
      omega
  · -- A child that fails leaves the payer of its caller, and gives back the state gas.
    simp only [hc, Bool.false_eq_true, ↓reduceIte] at hs hp
    have hi : inc = refillStateGas (incorporateChild fork caller child) newAccount := by
      simp only [inc, hc, Bool.false_eq_true, ↓reduceIte]
    have hpay : payerSet inc = payerSet caller := by
      rw [hi]
      unfold incorporateChild
      simp only [hc, Bool.false_eq_true, ↓reduceIte]
      rfl
    have hgl : inc.gas.gasLeft = caller.gas.gasLeft + child.gas.gasLeft := by
      rw [hi]
      unfold incorporateChild
      simp only [hc, Bool.false_eq_true, ↓reduceIte]
      rfl
    have hpl : inc.gas.pool = caller.gas.pool + child.gas.pool + newAccount := by
      rw [hi]
      unfold incorporateChild
      simp only [hc, Bool.false_eq_true, ↓reduceIte]
      rfl
    have hbl : inc.gas.baseline = caller.gas.baseline := by
      rw [hi]
      unfold incorporateChild
      simp only [hc, Bool.false_eq_true, ↓reduceIte]
      rfl
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hi]
      exact message_incorporateChild _ _
    · rw [hi]
      unfold incorporateChild
      simp only [hc, Bool.false_eq_true, ↓reduceIte]
      exact error
    · exact hbl
    · omega
    · omega
    · rw [hpay, hgl, hpl, pool, Nat.zero_add]
      generalize allowance * payerSet caller = x at *
      have := Nat.mul_le_mul_left 8160 hg
      omega

/-! ## The calls -/

/-- A call pays the gas it passes on, and pays for the state gas of a new account.

That state gas comes with at least 9000 execution gas beyond the gas it passes on. -/
theorem payCall_facts {kind : CallKind} {call : CallOperands} {memoryCost extraGas subCall : Nat}
    {evm after : Evm fork FrameGasMeter} (above : callValueCost fork call.value ≤ extraGas)
    (h : payCall kind call memoryCost extraGas (callNewAccountStateGas fork kind evm.state call)
      evm = .ok (subCall, after)) :
    after.message = evm.message ∧ after.error = evm.error ∧
      after.substate.frame.payer = evm.substate.frame.payer ∧
      after.gas.baseline = evm.gas.baseline ∧
      after.gas.pool + callNewAccountStateGas fork kind evm.state call = evm.gas.pool ∧
      ∃ c, after.gas.gasLeft + subCall + c ≤ evm.gas.gasLeft ∧
        callNewAccountStateGas fork kind evm.state call ≤ 8160 * c := by
  have held := (payCall_gasHeld above h).2
  rw [payCall_eq] at h
  split at h
  · rename_i hk
    obtain ⟨e1, h1, h⟩ := Base.bind_ok_iff.mp h
    obtain ⟨e2, h2, h⟩ := Base.bind_ok_iff.mp h
    obtain ⟨e3, h3, h⟩ := Base.bind_ok_iff.mp h
    cases h
    obtain ⟨m1, r1, p1, b1, g1, q1⟩ := chargeGas_facts h1
    obtain ⟨m2, r2, p2, b2, g2, q2⟩ := chargeStateGas_facts h2
    obtain ⟨m3, r3, p3, b3, g3, q3⟩ := chargeGas_facts h3
    refine ⟨by rw [m3, m2, m1], by rw [r3, r2, r1], by rw [p3, p2, p1], by rw [b3, b2, b1],
      by omega, ?_⟩
    rw [subCall_eq_cost_add_stipend]
    by_cases hv : call.value = 0
    · refine ⟨0, ?_, ?_⟩
      · simp only [hv, ↓reduceIte] at g3 ⊢
        omega
      · simp [callNewAccountStateGas, hv]
    · -- The value costs 11300, of which 2300 pass on as the stipend.
      have hc : callValueCost fork call.value = ACCOUNT_WRITE + CALL_STIPEND := by
        simp only [callValueCost, hv, ↓reduceIte, hk.1]
      refine ⟨9000, ?_, ?_⟩
      · simp only [hv, ↓reduceIte] at g3 ⊢
        simp only [ACCOUNT_WRITE, CALL_STIPEND] at hc g3 ⊢
        omega
      · unfold callNewAccountStateGas
        split
        · simp [NEW_ACCOUNT_STATE_GAS, CPSB, STATE_BYTES_PER_NEW_ACCOUNT]
        · exact Nat.zero_le _
  · rename_i hk
    obtain ⟨e1, h1, h⟩ := Base.bind_ok_iff.mp h
    cases h
    obtain ⟨m1, r1, p1, b1, g1, q1⟩ := chargeGas_facts h1
    -- Without a CALL from Glamsterdam, no state gas is drawn.
    have hn : callNewAccountStateGas fork kind evm.state call = 0 := by
      unfold callNewAccountStateGas
      split
      · rename_i hc
        exact absurd ⟨hc.1, hc.2.1⟩ hk
      · rfl
    rw [hn]
    refine ⟨m1, r1, p1, b1, by omega, 0, ?_, Nat.zero_le _⟩
    simp only [GasMeter.gasHeld] at held
    split at held <;> omega

/-- A call that runs no message after its payment pays for what it drew.

It gets back the pool it passed on, the state gas of a new account, and the gas of the message. -/
theorem stateRel_skipCall {evm e4 e5 after : Evm fork FrameGasMeter} {expandBy subCall c n : Nat}
    (pre : GasSpent evm e4) (he : evm.error = none)
    (m5 : e5.message = e4.message) (r5 : e5.error = e4.error)
    (p5 : e5.substate.frame.payer = e4.substate.frame.payer)
    (b5 : e5.gas.baseline = e4.gas.baseline) (q5 : e5.gas.pool + n = e4.gas.pool)
    (g5 : e5.gas.gasLeft + subCall + c ≤ e4.gas.gasLeft)
    (h : skipCall (refillStateGas (callerFrame e5 expandBy) n) subCall e5.gas.pool = .ok after) :
    StateRel allowance evm after := by
  obtain ⟨stack, -, rfl⟩ := skipCall_eq_ok h
  obtain ⟨r, m, p, q, b, g⟩ := pre
  refine StateRel.of_paid (s := 0) (c := 0) ?_ ?_ ?_ ?_ ?_ ?_ (Nat.le_refl _)
  · show e5.message = evm.message
    rw [m5, m]
  · show e5.error = none
    rw [r5, r, he]
  · show e5.gas.baseline = evm.gas.baseline
    rw [b5, b]
  · show e5.substate.frame.payer = evm.substate.frame.payer
    rw [p5, p]
  · show evm.gas.pool ≤ 0 + n + e5.gas.pool + 0
    omega
  · show e5.gas.gasLeft + subCall + 0 ≤ evm.gas.gasLeft
    omega

/-- A caller that sent a message pays for what it drew, once it takes the child in.

The caller after its payment has no pool, since it passed its pool and `gas` to the message.

That payment drew `n` state gas from the caller before it.

It paid for them with `c` execution gas beyond `gas`. -/
theorem stateRel_resumed {evm e4 e5 caller child after : Evm fork FrameGasMeter}
    {gas c n : Nat} {message : Message fork}
    (pre : GasSpent evm e4) (he : evm.error = none)
    (noncesPaid : NoncesPaid allowance message.txEnv)
    (m5 : e5.message = e4.message) (r5 : e5.error = e4.error)
    (p5 : e5.substate.frame.payer = e4.substate.frame.payer)
    (b5 : e5.gas.baseline = e4.gas.baseline) (q5 : e5.gas.pool + n = e4.gas.pool)
    (g5 : e5.gas.gasLeft + gas + c ≤ e4.gas.gasLeft) (paid : n ≤ 8160 * c)
    (cm : caller.message = e5.message) (cr : caller.error = e5.error)
    (cp : caller.substate.frame.payer = e5.substate.frame.payer)
    (cb : caller.gas.baseline = e5.gas.baseline) (cg : caller.gas.gasLeft = e5.gas.gasLeft)
    (cq : caller.gas.pool = 0)
    (hM : MessageStatePaid allowance message caller.state caller.substate.child
      (GasMeter.start gas e5.gas.pool) child)
    (s1 : GasSpent (if child.error.isNone then incorporateChild fork caller child
      else refillStateGas (incorporateChild fork caller child) n) after) :
    StateRel allowance evm after := by
  obtain ⟨r, m, p, q, b, g⟩ := pre
  have e5none : caller.error = none := by
    rw [cr, r5, r, he]
  obtain ⟨im, ie, ib, ig, ip, ipot⟩ := resumed_paid (fork := fork) (newAccount := n)
    noncesPaid hM cq e5none
  obtain ⟨sr, sm, sp, sq, sb, sg⟩ := s1
  have hcm : caller.message = evm.message := by
    rw [cm, m5, m]
  have hcb : caller.gas.baseline = evm.gas.baseline := by
    rw [cb, b5, b]
  have hpe : payerSet caller = payerSet evm := by
    simp only [payerSet, substatePayer, cp, p5, p]
  have wm : after.message = evm.message := sm.trans (im.trans hcm)
  have we : after.error = none := sr.trans ie
  have wb : after.gas.baseline = evm.gas.baseline := sb.trans (ib.trans hcb)
  have wg : after.gas.gasLeft ≤ e5.gas.gasLeft + gas := by
    have := Nat.le_trans sg ig
    omega
  have wp : payerSet after = payerSet (if child.error.isNone then
      incorporateChild fork caller child
      else refillStateGas (incorporateChild fork caller child) n) := by
    simp only [payerSet, substatePayer]
    rw [sp]
  refine ⟨wm, wb, Nat.le_trans wg (by omega), ?_, ?_, fun _ => ⟨fun _ => we, .inl we⟩⟩
  · rw [wp, ← hpe]
    exact ip
  · unfold statePotential
    rw [wp, wb, sq, ← hpe]
    rw [hcb, cg] at ipot
    have hep : evm.gas.pool = e5.gas.pool + n := by omega
    rw [hep]
    generalize allowance * payerSet caller = x at *
    generalize allowance * payerSet (if child.error.isNone then
      incorporateChild fork caller child
      else refillStateGas (incorporateChild fork caller child) n) = y at *
    have : 8160 * (e5.gas.gasLeft + gas) + 8160 * c ≤ 8160 * evm.gas.gasLeft := by omega
    have := Nat.mul_le_mul_left 8160 wg
    omega

/-- A call that sends its message pays for what it drew, once it resumes.

The message carries the pool and the gas that the call passed on. -/
theorem stateRel_resumeCall {evm e4 e5 child after : Evm fork FrameGasMeter}
    {expandBy subCall c n : Nat} {message : Message fork} {outputStart outputSize : U256}
    (pre : GasSpent evm e4) (he : evm.error = none)
    (noncesPaid : NoncesPaid allowance message.txEnv)
    (m5 : e5.message = e4.message) (r5 : e5.error = e4.error)
    (p5 : e5.substate.frame.payer = e4.substate.frame.payer)
    (b5 : e5.gas.baseline = e4.gas.baseline) (q5 : e5.gas.pool + n = e4.gas.pool)
    (g5 : e5.gas.gasLeft + subCall + c ≤ e4.gas.gasLeft) (paid : n ≤ 8160 * c)
    (hM : MessageStatePaid allowance message (callerFrame e5 expandBy).state
      (callerFrame e5 expandBy).substate.child (GasMeter.start subCall e5.gas.pool) child)
    (h : resumeCall fork (callerFrame e5 expandBy) n outputStart outputSize child = .ok after) :
    StateRel allowance evm after := by
  obtain ⟨w, h1, h⟩ := Base.bind_ok_iff.mp h
  cases h
  exact stateRel_resumed (caller := callerFrame e5 expandBy) pre he noncesPaid m5 r5 p5 b5 q5 g5
    paid rfl rfl rfl rfl rfl rfl hM
    (gasSpent_pushWord h1 :)

/-- A creation that sends its message pays for what it drew, once it resumes.

The message carries the pool and the gas that the creation passed on. -/
theorem stateRel_resumeCreate {evm e4 e5 child after : Evm fork FrameGasMeter}
    {gas c n : Nat} {message : Message fork} {address : Address}
    (pre : GasSpent evm e4) (he : evm.error = none)
    (noncesPaid : NoncesPaid allowance message.txEnv)
    (m5 : e5.message = e4.message) (r5 : e5.error = e4.error)
    (p5 : e5.substate.frame.payer = e4.substate.frame.payer)
    (b5 : e5.gas.baseline = e4.gas.baseline) (q5 : e5.gas.pool + n = e4.gas.pool)
    (g5 : e5.gas.gasLeft + gas + c ≤ e4.gas.gasLeft) (paid : n ≤ 8160 * c)
    (hM : MessageStatePaid allowance message e5.state e5.substate.child
      (GasMeter.start gas e5.gas.pool) child)
    (h : resumeCreate fork { e5 with gas := GasMeter.drain e5.gas } n address child =
      .ok after) :
    StateRel allowance evm after := by
  obtain ⟨w, h1, h⟩ := Base.bind_ok_iff.mp h
  cases h
  exact stateRel_resumed (caller := { e5 with gas := GasMeter.drain e5.gas }) pre he noncesPaid
    m5 r5 p5 b5 q5 g5 paid rfl rfl rfl rfl rfl rfl hM (gasSpent_pushWord h1 :)

/-! ## The steps of calls and creations -/

/-- The access to a delegate spends nothing. -/
theorem gasSpent_accessDelegation {evm after : Evm fork FrameGasMeter} {address : Address}
    {known : Nat} {callee : Callee}
    (h : accessDelegation evm address known = .ok (callee, after)) : GasSpent evm after := by
  obtain ⟨code, -, h⟩ := Base.bind_ok_iff.mp h
  dsimp only at h
  split at h
  · obtain ⟨_, -, h⟩ := Base.bind_ok_iff.mp h
    obtain ⟨_, -, h⟩ := Base.bind_ok_iff.mp h
    cases h
    exact (gasSpent_accessAddress _ _ :)
  · cases h
    exact gasSpent_refl _

/-- The pops of the operands of a call spend nothing. -/
theorem gasSpent_popCallOperands {kind : CallKind} {evm after : Evm fork FrameGasMeter}
    {call : CallOperands} (h : popCallOperands kind evm = .ok (call, after)) :
    GasSpent evm after := by
  obtain ⟨⟨_, e1⟩, h1, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨⟨_, e2⟩, h2, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨⟨_, e3⟩, h3, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨⟨_, e4⟩, h4, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨⟨_, e5⟩, h5, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨⟨_, e6⟩, h6, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨⟨_, e7⟩, h7, h⟩ := Base.bind_ok_iff.mp h
  cases h
  have p3 : GasSpent e2 e3 := by
    unfold popCallValue at h3
    split at h3
    · exact gasSpent_popWord h3
    · cases h3
      exact gasSpent_refl _
  exact (gasSpent_popWord h1).trans ((gasSpent_popWord h2).trans (p3.trans
    ((gasSpent_popWord h4).trans ((gasSpent_popWord h5).trans
      ((gasSpent_popWord h6).trans (gasSpent_popWord h7))))))

/-- The end of a paid call pays for what the call drew, given what its message pays. -/
theorem pays_finishCall {kind : CallKind} {call : CallOperands} {callee : Callee}
    {subCall c n expandBy : Nat} {evm e4 e5 : Evm fork FrameGasMeter}
    {result : StepResult fork FrameGasMeter}
    (pre : GasSpent evm e4) (he : evm.error = none)
    (noncesPaid : NoncesPaid allowance evm.message.txEnv)
    (m5 : e5.message = e4.message) (r5 : e5.error = e4.error)
    (p5 : e5.substate.frame.payer = e4.substate.frame.payer)
    (b5 : e5.gas.baseline = e4.gas.baseline) (q5 : e5.gas.pool + n = e4.gas.pool)
    (g5 : e5.gas.gasLeft + subCall + c ≤ e4.gas.gasLeft) (paid : n ≤ 8160 * c)
    (h : finishCall kind call callee subCall n expandBy e5 = .ok result) :
    result.Pays allowance (ChildRel (MessageStatePaid allowance)) evm := by
  unfold finishCall finishCallUsing at h
  split at h
  · cases h
  dsimp only at h
  split at h
  · obtain ⟨after, hs, rfl⟩ := Base.map_ok_iff.mp h
    exact stateRel_skipCall pre he m5 r5 p5 b5 q5 g5 hs
  · unfold genericCall at h
    split at h
    · obtain ⟨after, hs, rfl⟩ := Base.map_ok_iff.mp h
      exact stateRel_skipCall pre he m5 r5 p5 b5 q5 g5 hs
    · cases h
      intro child after hres hc
      have ht : (callMessage kind call callee subCall (GasMeter.reservoir e5.gas)
          (callerFrame e5 expandBy)).txEnv = evm.message.txEnv := by
        show e5.message.txEnv = evm.message.txEnv
        rw [m5, pre.2.1]
      exact stateRel_resumeCall pre he (ht ▸ noncesPaid) m5 r5 p5 b5 q5 g5 paid hc hres

/-- A step of a call instruction pays for what it drew, given what its message pays. -/
theorem pays_callStep {kind : CallKind} {evm : Evm fork FrameGasMeter}
    {result : StepResult fork FrameGasMeter} (he : evm.error = none)
    (noncesPaid : NoncesPaid allowance evm.message.txEnv) (h : callStep kind evm = .ok result) :
    result.Pays allowance (ChildRel (MessageStatePaid allowance)) evm := by
  rw [callStep_eq] at h
  obtain ⟨⟨call, e1⟩, h1, h⟩ := Base.bind_ok_iff.mp h
  dsimp only at h
  split at h
  · simp only [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
    cases h
  -- A pure context fails a call to an impure callee.
  split at h
  · simp only [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
    cases h
  have pa := gasSpent_accessAddress e1 call.address
  rcases hacc : accessAddress e1 call.address with ⟨cold, e2⟩
  rw [hacc] at pa
  simp only [hacc] at h
  have s3 : GasSpent evm (recordAccountRead e2 call.address) :=
    (gasSpent_popCallOperands h1).trans pa
  obtain ⟨_, -, h⟩ := Base.bind_ok_iff.mp h
  rcases keepReads_eq_ok h with h | ⟨e, rfl⟩
  · obtain ⟨⟨callee, e4⟩, h4, h⟩ := Base.bind_ok_iff.mp h
    have s4 := s3.trans (gasSpent_accessDelegation h4)
    dsimp only at h
    rcases keepReads_eq_ok h with h | ⟨e, rfl⟩
    · obtain ⟨⟨subCall, e5⟩, h5, h⟩ := Base.bind_ok_iff.mp h
      have above : callValueCost fork call.value ≤
          callExtraGas fork kind e4.state call cold callee := by
        unfold callExtraGas
        omega
      obtain ⟨m5, r5, p5, b5, q5, c, g5, paid⟩ := payCall_facts above h5
      exact pays_finishCall s4 he noncesPaid m5 r5 p5 b5 q5 g5 paid h
    · exact stateRel_exceptionalHalt s4 e
  · exact stateRel_exceptionalHalt s3 e

/-- A creation pays at least 12000 execution gas whenever it draws the state gas of an account. -/
theorem createNewAccountStateGas_le (state : TransactionState) (address : Address) :
    createNewAccountStateGas fork state address ≤ 8160 * createBaseCost fork := by
  unfold createNewAccountStateGas
  split
  · rename_i hc
    rw [createBaseCost_of_glamsterdam hc.1]
    simp [NEW_ACCOUNT_STATE_GAS, CPSB, STATE_BYTES_PER_NEW_ACCOUNT]
  · exact Nat.zero_le _

/-- A launch of a creation that paid its base price pays for what it drew.

That needs what its message pays. -/
theorem pays_launchCreate {evm e : Evm fork FrameGasMeter} {value : U256}
    {initCode : ByteArray} {salt : Option U256} {result : StepResult fork FrameGasMeter}
    (pre : GasSpent evm e) (base : e.gas.gasLeft + createBaseCost fork ≤ evm.gas.gasLeft)
    (he : evm.error = none) (noncesPaid : NoncesPaid allowance evm.message.txEnv)
    (h : launchCreate e value initCode salt = .ok result) :
    result.Pays allowance (ChildRel (MessageStatePaid allowance)) evm := by
  unfold launchCreate launchCreateUsing at h
  dsimp only at h
  split at h
  · obtain ⟨after, hs, rfl⟩ := Base.map_ok_iff.mp h
    obtain ⟨stack, -, rfl⟩ := skipCall_eq_ok hs
    exact stateRel_of_gasSpent (pre.trans (gasSpent_refl _)) he
  obtain ⟨address, -, h⟩ := Base.bind_ok_iff.mp h
  have s0 : GasSpent evm (recordAccountRead (accessAddress (recordAccountRead
      { e with returnData := .empty } e.message.currentTarget) address).2 address) :=
    pre.trans (gasSpent_accessAddress _ _)
  rcases keepReads_eq_ok h with hr | ⟨err, rfl⟩
  · obtain ⟨e1, h1, hr⟩ := Base.bind_ok_iff.mp hr
    obtain ⟨e2, h2, hr⟩ := Base.bind_ok_iff.mp hr
    obtain ⟨state, -, hr⟩ := Base.bind_ok_iff.mp hr
    obtain ⟨m1, r1, p1, b1, g1, q1⟩ := chargeStateGas_facts h1
    obtain ⟨m2, r2, p2, b2, g2, q2⟩ := chargeGas_facts h2
    have hle := createNewAccountStateGas_le (fork := fork)
      (recordAccountRead (accessAddress (recordAccountRead
        { e with returnData := .empty } e.message.currentTarget) address).2 address).state address
    obtain ⟨r0, m0, p0, q0, b0, g0⟩ := s0
    split at hr
    · cases hr
      intro child after hres hc
      have ht : e2.message.txEnv = evm.message.txEnv := by rw [m2, m1, m0]
      refine stateRel_resumeCreate (e4 := evm) (e5 := { e2 with state }) (gasSpent_refl evm) he
        (ht ▸ noncesPaid) ?_ ?_ ?_ ?_ ?_ ?_ hle hc hres
      · show e2.message = evm.message
        rw [m2, m1, m0]
      · show e2.error = evm.error
        rw [r2, r1, r0]
      · show e2.substate.frame.payer = evm.substate.frame.payer
        rw [p2, p1, p0]
      · show e2.gas.baseline = evm.gas.baseline
        rw [b2, b1, b0]
      · show e2.gas.pool + _ = evm.gas.pool
        omega
      · show e2.gas.gasLeft + createMessageGas fork (GasMeter.gasLeft e1.gas) +
          createBaseCost fork ≤ evm.gas.gasLeft
        have : GasMeter.gasLeft e1.gas = e1.gas.gasLeft := rfl
        have ge : (recordAccountRead (accessAddress (recordAccountRead
            { e with returnData := .empty } e.message.currentTarget) address).2 address).gas.gasLeft
              ≤ e.gas.gasLeft :=
          (gasSpent_accessAddress (recordAccountRead { e with returnData := .empty }
            e.message.currentTarget) address).2.2.2.2.2
        omega
    · obtain ⟨e3, h3, hr⟩ := Base.bind_ok_iff.mp hr
      cases hr
      -- A collision gets back the state gas of the account, and burns the gas of the message.
      obtain ⟨r3, m3, p3, q3, b3, g3⟩ := gasSpent_pushWord h3
      have q3' : e3.gas.pool = e2.gas.pool + createNewAccountStateGas fork
          (recordAccountRead (accessAddress (recordAccountRead
            { e with returnData := .empty } e.message.currentTarget) address).2 address).state
          address := q3
      have g3' : e3.gas.gasLeft ≤ e2.gas.gasLeft := g3
      refine StateRel.of_paid (s := 0) (c := 0) ?_ ?_ ?_ ?_ ?_ ?_ (Nat.le_refl _)
      · exact m3.trans (m2.trans (m1.trans m0))
      · exact r3.trans (r2.trans (r1.trans (r0.trans he)))
      · exact b3.trans (b2.trans (b1.trans b0))
      · exact p3.trans (p2.trans (p1.trans p0))
      · show evm.gas.pool ≤ e3.gas.pool + 0
        omega
      · show e3.gas.gasLeft + 0 ≤ evm.gas.gasLeft
        omega
  · exact stateRel_exceptionalHalt s0 err

/-- A step of CREATE or CREATE2 pays for what it drew, given what its message pays. -/
theorem pays_createStep {create2 : Bool} {evm : Evm fork FrameGasMeter}
    {result : StepResult fork FrameGasMeter} (he : evm.error = none)
    (noncesPaid : NoncesPaid allowance evm.message.txEnv)
    (h : createStep create2 evm = .ok result) :
    result.Pays allowance (ChildRel (MessageStatePaid allowance)) evm := by
  unfold createStep createStepUsing at h
  by_cases hs : fork ≥ .glamsterdam ∧ evm.message.isStatic = true
  · simp only [hs, and_self, ↓reduceIte] at h
    cases h
  simp only [hs, ↓reduceIte] at h
  obtain ⟨⟨_, e1⟩, h1, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨⟨_, e2⟩, h2, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨⟨_, e3⟩, h3, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨⟨salt, e4⟩, h4, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨e5, h5, h⟩ := Base.bind_ok_iff.mp h
  have m4 : GasSpent e3 e4 := by
    unfold popSalt at h4
    split at h4
    · obtain ⟨⟨_, e⟩, he', h4⟩ := Base.bind_ok_iff.mp h4
      cases h4
      exact gasSpent_popWord he'
    · cases h4
      exact gasSpent_refl _
  have pre : GasSpent evm e4 :=
    (gasSpent_popWord h1).trans ((gasSpent_popWord h2).trans ((gasSpent_popWord h3).trans m4))
  -- The charge of the creation lowers the gas left by at least its base price.
  have g6 := (chargeGasAndMemory_pays h5).gasHeld
  simp only [GasMeter.gasHeld] at g6
  have s5 : GasSpent evm e5 := pre.trans (gasSpent_chargeGasAndMemory h5)
  unfold genericCreateUsing at h
  split at h
  · cases h
  split at h
  · cases h
  refine pays_launchCreate s5 ?_ he noncesPaid h
  have := pre.2.2.2.2.2
  omega

/-- A step that may send a message pays for what it drew, given what its message pays. -/
theorem pays_messageInstruction {op : Op}
    {run : Evm fork FrameGasMeter → Except EvmError (StepResult fork FrameGasMeter)}
    {evm : Evm fork FrameGasMeter} {result : StepResult fork FrameGasMeter}
    (he : evm.error = none) (noncesPaid : NoncesPaid allowance evm.message.txEnv)
    (hrun : messageInstruction fork op = some run) (h : run evm = .ok result) :
    result.Pays allowance (ChildRel (MessageStatePaid allowance)) evm := by
  unfold messageInstruction at hrun
  cases hc : callInstruction (Meter := FrameGasMeter) fork op with
  | some call =>
    simp only [hc, HOrElse.hOrElse, OrElse.orElse, Option.orElse, Option.some.injEq] at hrun
    subst hrun
    cases op <;> simp only [callInstruction, callInstructionFor,
      Option.some.injEq, reduceCtorEq] at hc
    all_goals first
      | (subst hc; exact pays_callStep he noncesPaid h)
      | (split at hc
         · simp only [Option.some.injEq] at hc
           subst hc
           exact pays_callStep he noncesPaid h
         · cases hc)
  | none =>
    simp only [hc, HOrElse.hOrElse, OrElse.orElse, Option.orElse] at hrun
    cases op <;> simp only [createInstruction, Option.some.injEq, reduceCtorEq] at hrun
    all_goals first
      | (subst hrun; exact pays_createStep he noncesPaid h)
      | (split at hrun
         · simp only [Option.some.injEq] at hrun
           subst hrun
           exact pays_createStep he noncesPaid h
         · cases hrun)

/-- Each step of a running frame with no error pays for what it drew.

That needs what each of its messages pays, and nonce increments within the allowance. -/
theorem pays_step {evm : Evm fork FrameGasMeter} {result : StepResult fork FrameGasMeter}
    (he : evm.error = none) (noncesPaid : NoncesPaid allowance evm.message.txEnv)
    (h : step fork evm = .ok result) :
    result.Pays allowance (ChildRel (MessageStatePaid allowance)) evm := by
  unfold Evm.step Evm.stepWith at h
  dsimp (config := { zeta := false }) only [id] at h
  split at h
  · dsimp only at h
    split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · rename_i hrun
          obtain ⟨after, hr, rfl⟩ := Base.map_ok_iff.mp h
          exact stateRel_instruction he noncesPaid hrun hr
        · split at h
          · exact pays_messageInstruction he noncesPaid ‹_› h
          · cases h
  · obtain ⟨after, hr, rfl⟩ := Base.map_ok_iff.mp h
    cases hr
    exact stateRel_of_gasSpent (gasSpent_refl _) he

end EthLib.Execution.Evm
