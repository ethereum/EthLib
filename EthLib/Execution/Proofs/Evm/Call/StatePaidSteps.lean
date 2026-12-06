module

public import EthLib.Execution.Proofs.Evm.Call.StatePaidParts
public import EthLib.Execution.Proofs.Evm.Instructions.FrameData
public import EthLib.Execution.Proofs.Evm.Instructions.SelfDestruct

/-!
# Proofs: each instruction of a frame transaction pays for the state gas it draws

The potential of a frame is its pool, up to its baseline, plus an allowance once it has a payer.

A step lowers the potential by at most 8160 for each unit of execution gas it spends.

SSTORE, SELFDESTRUCT and the deposit of code pay for their state gas with execution gas.

APPROVE draws at most the allowance, and only when it sets the payer.

Every other instruction keeps the pool.

Source: [EIP-8141][eip-8141], the frame gas pools, and [EIP-8037][eip-8037], the state gas prices.

[eip-8141]: https://github.com/ethereum/EIPs/blob/f1bcca1b56ee91fe115d2a8d8fd731fd6ca38bb3/EIPS/eip-8141.md#frame-gas-pools
[eip-8037]: https://eips.ethereum.org/EIPS/eip-8037#parameter-changes
-/

@[expose] public section

namespace EthLib.Execution.Evm

open EthLib.Base (Address Bytes32 Fork U256 toAddressMasked)
open EthLib.Execution.State (TransactionState)
open GasCosts

variable {fork : Fork}

/-! ## The potential and the relation -/

/-- One when the substate has a payer, and zero otherwise. -/
def substatePayer (substate : Substate) : Nat :=
  if substate.frame.payer.isSome then 1 else 0

/-- One when the frame has a payer, and zero otherwise. -/
def payerSet (evm : Evm fork FrameGasMeter) : Nat :=
  substatePayer evm.substate

/-- Each nonce consumption of the frame transaction, if any, takes at most `allowance`. -/
def NoncesPaid (allowance : Nat) (txEnv : TransactionEnvironment fork) : Prop :=
  ∀ view, txEnv.frame = some view → ∀ state, nonceStateGas state view.env.tx ≤ allowance

/-- The pool of the frame up to its baseline, plus `allowance` once the frame has a payer. -/
def statePotential (allowance : Nat) (evm : Evm fork FrameGasMeter) : Nat :=
  min evm.gas.pool evm.gas.baseline + allowance * payerSet evm

/-- A running frame has no error, and a frame that fails other than by a revert has its baseline.

A frame that halted exceptionally has its pool at its baseline. -/
def ErrorPool (evm : Evm fork FrameGasMeter) : Prop :=
  (evm.running = true → evm.error = none) ∧
    (evm.error = none ∨ evm.error = some .revert ∨ evm.gas.pool = evm.gas.baseline)

/-- The frame `b` paid for the state gas it drew since the frame `a`.

It keeps the message and the baseline, holds no more gas, and keeps a payer once set.

Its potential is at least that of `a`, less 8160 per unit of execution gas spent.

That relation is a preorder. -/
structure StateRel (allowance : Nat) (a b : Evm fork FrameGasMeter) : Prop where
  /-- The message stays. -/
  message : b.message = a.message
  /-- The baseline stays. -/
  baseline : b.gas.baseline = a.gas.baseline
  /-- The gas left does not grow. -/
  gas : b.gas.gasLeft ≤ a.gas.gasLeft
  /-- A payer stays set. -/
  payer : payerSet a ≤ payerSet b
  /-- The potential drops by at most 8160 for each unit of execution gas spent. -/
  paid : statePotential allowance a + 8160 * b.gas.gasLeft ≤
    statePotential allowance b + 8160 * a.gas.gasLeft
  /-- The error and the pool stay consistent. -/
  error : ErrorPool a → ErrorPool b

variable {allowance : Nat}

/-- Every frame is related to itself. -/
theorem StateRel.refl (evm : Evm fork FrameGasMeter) : StateRel allowance evm evm :=
  ⟨rfl, rfl, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, id⟩

/-- The relation is transitive. -/
theorem StateRel.trans {a b c : Evm fork FrameGasMeter} (hab : StateRel allowance a b)
    (hbc : StateRel allowance b c) : StateRel allowance a c :=
  ⟨hbc.message.trans hab.message, hbc.baseline.trans hab.baseline,
    Nat.le_trans hbc.gas hab.gas, Nat.le_trans hab.payer hbc.payer,
    by have := hab.paid; have := hbc.paid; omega, fun h => hbc.error (hab.error h)⟩

/-- A frame with no error that drew `s` state gas, paid by `c` execution gas, is related.

The payer may be set, and its allowance pays for state gas too. -/
theorem StateRel.of_meter {a b : Evm fork FrameGasMeter} {s c : Nat}
    (message : b.message = a.message) (error : b.error = none)
    (baseline : b.gas.baseline = a.gas.baseline) (payer : payerSet a ≤ payerSet b)
    (pool : a.gas.pool ≤ b.gas.pool + s) (gas : b.gas.gasLeft + c ≤ a.gas.gasLeft)
    (paid : s + allowance * payerSet a ≤ 8160 * c + allowance * payerSet b) :
    StateRel allowance a b := by
  refine ⟨message, baseline, by omega, payer, ?_, fun _ => ⟨fun _ => error, .inl error⟩⟩
  unfold statePotential
  rw [baseline] at *
  generalize allowance * payerSet a = x at *
  generalize allowance * payerSet b = y at *
  have : 8160 * b.gas.gasLeft + 8160 * c ≤ 8160 * a.gas.gasLeft := by omega
  omega

/-- A frame that keeps the payer and drew `s` state gas, paid by `c` execution gas, is related. -/
theorem StateRel.of_paid {a b : Evm fork FrameGasMeter} {s c : Nat}
    (message : b.message = a.message) (error : b.error = none)
    (baseline : b.gas.baseline = a.gas.baseline)
    (payer : b.substate.frame.payer = a.substate.frame.payer)
    (pool : a.gas.pool ≤ b.gas.pool + s) (gas : b.gas.gasLeft + c ≤ a.gas.gasLeft)
    (paid : s ≤ 8160 * c) : StateRel allowance a b := by
  have hp : payerSet b = payerSet a := by simp only [payerSet, substatePayer, payer]
  exact StateRel.of_meter message error baseline (by omega) pool gas (by rw [hp]; omega)

/-- A frame that spends only execution gas from a frame with no error is related to it. -/
theorem stateRel_of_gasSpent {a b : Evm fork FrameGasMeter} (h : GasSpent a b)
    (he : a.error = none) : StateRel allowance a b :=
  StateRel.of_paid (s := 0) (c := 0) h.2.1 (h.1.trans he) h.2.2.2.2.1 h.2.2.1
    (by rw [h.2.2.2.1]; omega) (by have := h.2.2.2.2.2; omega) (Nat.zero_le _)

/-- An exceptional halt after a step that spends only execution gas is related.

It rolls the pool back to the baseline and leaves no gas. -/
theorem stateRel_exceptionalHalt {a e : Evm fork FrameGasMeter} (h : GasSpent a e)
    (error : EvmError) : StateRel allowance a (exceptionalHalt e error) := by
  obtain ⟨-, hm, hp, -, hb, -⟩ := h
  have hs : payerSet (exceptionalHalt e error) = payerSet a := by
    simp only [payerSet, substatePayer, exceptionalHalt, hp]
  refine ⟨hm, hb, Nat.zero_le _, by omega, ?_, fun _ => ⟨(fun h => by cases h), .inr (.inr rfl)⟩⟩
  unfold statePotential
  rw [hs]
  show min a.gas.pool a.gas.baseline + _ + 8160 * 0 ≤ min e.gas.baseline e.gas.baseline + _ + _
  rw [hb]
  have := Nat.min_le_right a.gas.pool a.gas.baseline
  omega

/-- A revert after a step that spends only execution gas is related.

It keeps the pool, and the message that ran the frame rolls it back. -/
theorem stateRel_revert {a mid : Evm fork FrameGasMeter} (h : GasSpent a mid)
    (stops : mid.running = false) (he : a.error = none) :
    StateRel allowance a { mid with error := some .revert } := by
  have r := stateRel_of_gasSpent (allowance := allowance) h he
  exact ⟨r.message, r.baseline, r.gas, r.payer, r.paid,
    fun _ => ⟨(fun h => by simp [stops] at h), .inr (.inl rfl)⟩⟩

/-! ## The parts that draw or refill state gas -/

/-- A refill of state gas for a slot raises the pool, and keeps the rest. -/
theorem refillSlotStateGas_facts (evm : Evm fork FrameGasMeter) (address : Address)
    (key : Bytes32) (amount : Nat) :
    let after := refillSlotStateGas evm address key amount
    after.message = evm.message ∧ after.error = evm.error ∧
      after.substate.frame.payer = evm.substate.frame.payer ∧
      after.gas.baseline = evm.gas.baseline ∧ after.gas.gasLeft = evm.gas.gasLeft ∧
      evm.gas.pool ≤ after.gas.pool := by
  unfold refillSlotStateGas
  split
  · exact ⟨rfl, rfl, rfl, rfl, rfl, Nat.le_add_right _ _⟩
  · dsimp only
    split
    · exact ⟨rfl, rfl, rfl, rfl, rfl, Nat.le_refl _⟩
    · split
      · exact ⟨rfl, rfl, rfl, rfl, rfl, Nat.le_add_right _ _⟩
      · exact ⟨rfl, rfl, rfl, rfl, rfl, Nat.le_refl _⟩

/-- A charge of execution gas lowers the gas left by its amount, and keeps the rest. -/
theorem chargeGas_facts {evm after : Evm fork FrameGasMeter} {amount : Nat}
    (h : chargeGas evm amount = .ok after) :
    after.message = evm.message ∧ after.error = evm.error ∧
      after.substate.frame.payer = evm.substate.frame.payer ∧
      after.gas.baseline = evm.gas.baseline ∧ after.gas.gasLeft + amount = evm.gas.gasLeft ∧
      after.gas.pool = evm.gas.pool := by
  obtain ⟨gas, hgas, h⟩ := Base.bind_ok_iff.mp h
  cases h
  obtain ⟨hle, rfl⟩ := FrameGasMeter.charge_eq_ok hgas
  exact ⟨rfl, rfl, rfl, rfl, by dsimp only; omega, rfl⟩

/-- A charge of state gas lowers the pool by its amount, and keeps the rest. -/
theorem chargeStateGas_facts {evm after : Evm fork FrameGasMeter} {amount : Nat}
    (h : chargeStateGas evm amount = .ok after) :
    after.message = evm.message ∧ after.error = evm.error ∧
      after.substate.frame.payer = evm.substate.frame.payer ∧
      after.gas.baseline = evm.gas.baseline ∧ after.gas.gasLeft = evm.gas.gasLeft ∧
      after.gas.pool + amount = evm.gas.pool := by
  obtain ⟨gas, hgas, h⟩ := Base.bind_ok_iff.mp h
  cases h
  simp only [GasMeter.chargeState, FrameGasMeter.chargeState] at hgas
  split at hgas
  · cases hgas
  · cases hgas
    exact ⟨rfl, rfl, rfl, rfl, rfl, by dsimp only; omega⟩

/-- A charge of state gas for a slot lowers the pool by its amount, and keeps the rest. -/
theorem chargeSlotStateGas_facts {evm after : Evm fork FrameGasMeter} {address : Address}
    {key : Bytes32} {amount : Nat} (h : chargeSlotStateGas evm address key amount = .ok after) :
    after.message = evm.message ∧ after.error = evm.error ∧
      after.substate.frame.payer = evm.substate.frame.payer ∧
      after.gas.baseline = evm.gas.baseline ∧ after.gas.gasLeft = evm.gas.gasLeft ∧
      after.gas.pool + amount = evm.gas.pool := by
  obtain ⟨mid, hc, h⟩ := Base.bind_ok_iff.mp h
  have f := chargeStateGas_facts hc
  split at h
  · split at h
    · cases h
      exact f
    · cases h
      exact f
  · cases h
    exact f

/-! ## SSTORE and SELFDESTRUCT -/

/-- SSTORE draws at most 8160 state gas per unit of its execution gas.

A write that fills a new slot is a write to a clean slot, which costs at least 10000. -/
theorem sstoreStateGas_le (fork : Fork) (original current new : U256) (cold : Bool) :
    sstoreStateGas fork original current new ≤
      8160 * sstoreCost fork original current new cold := by
  unfold sstoreStateGas
  split
  · rename_i hfill
    have hg : fork ≥ .glamsterdam := by
      unfold sstoreCase at hfill
      split at hfill
      · simp only [decide_eq_true_eq] at hfill
        exact hfill.1
      · cases hfill
    have hi : fork ≥ .istanbul := Nat.le_trans (by decide) hg
    have hw : (sstoreCase fork original current new).write = .clean := by
      simp only [sstoreCase, hi, ↓reduceIte, decide_eq_true_eq] at hfill ⊢
      obtain ⟨-, ho, hc, hn⟩ := hfill
      subst ho hc
      simp only [hg, ↓reduceIte]
      rw [ite_eq_right (fun h => hn h.symm)]
      simp
    unfold sstoreCost
    rw [hw]
    dsimp only
    simp only [STORAGE_SET_STATE_GAS, STORAGE_WRITE, CPSB, STATE_BYTES_PER_STORAGE_SET]
    split <;> omega
  · exact Nat.zero_le _

/-- SSTORE pays for the state gas of a new slot with its execution gas. -/
theorem stateRel_sstoreStep {evm after : Evm fork FrameGasMeter} (he : evm.error = none)
    (h : sstoreStep evm = .ok after) : StateRel allowance evm after := by
  unfold sstoreStep at h
  split at h
  · cases h
  obtain ⟨⟨word, _⟩, h1, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨⟨new, e2⟩, h2, h⟩ := Base.bind_ok_iff.mp h
  dsimp only at h
  split at h
  · cases h
  have pre : GasSpent evm (recordStorageRead
      (accessStorageKey e2 e2.message.currentTarget (U256.toBeBytes word)).2
      e2.message.currentTarget (U256.toBeBytes word)) :=
    ((gasSpent_popWord h1).trans (gasSpent_popWord h2)).trans
      (gasSpent_accessStorageKey _ _ _)
  rcases keepReads_eq_ok h with h | ⟨e, rfl⟩
  · obtain ⟨e3, h3, h⟩ := Base.bind_ok_iff.mp h
    obtain ⟨e4, h4, h⟩ := Base.bind_ok_iff.mp h
    split at h
    · cases h
    obtain ⟨_, -, h⟩ := Base.bind_ok_iff.mp h
    cases h
    obtain ⟨m0, r0, p0, b0, g0, q0⟩ := refillSlotStateGas_facts (recordStorageRead
      (accessStorageKey e2 e2.message.currentTarget (U256.toBeBytes word)).2
      e2.message.currentTarget (U256.toBeBytes word)) e2.message.currentTarget
      (U256.toBeBytes word) (sstoreStateRefill fork
        (e2.state.getStorageOriginal e2.message.currentTarget (U256.toBeBytes word))
        (e2.state.getStorage e2.message.currentTarget (U256.toBeBytes word)) new)
    obtain ⟨m3, r3, p3, b3, g3, q3⟩ := chargeGas_facts h3
    obtain ⟨m4, r4, p4, b4, g4, q4⟩ := chargeSlotStateGas_facts h4
    have hle := sstoreStateGas_le fork
      (e2.state.getStorageOriginal e2.message.currentTarget (U256.toBeBytes word))
      (e2.state.getStorage e2.message.currentTarget (U256.toBeBytes word)) new
      (accessStorageKey e2 e2.message.currentTarget (U256.toBeBytes word)).1
    obtain ⟨r, m, p, q, b, g⟩ := pre
    refine StateRel.of_paid ?_ ?_ ?_ ?_ ?_ ?_ hle
    all_goals dsimp only [advance]
    · rw [m4, m3, m0, m]
    · rw [r4, r3, r0, r, he]
    · rw [b4, b3, b0, b]
    · rw [p4, p3, p0, p]
    · omega
    · omega
  · exact stateRel_exceptionalHalt pre e

/-- SELFDESTRUCT pays at least 5000 execution gas whenever it draws state gas. -/
theorem selfdestructStateGas_le (fork : Fork) (cold createsAccount : Bool) :
    selfdestructStateGas fork createsAccount ≤
      8160 * selfdestructCost fork cold createsAccount := by
  unfold selfdestructStateGas
  split
  · rename_i hc
    have ht : fork ≥ .tangerineWhistle := Nat.le_trans (by decide) hc.1
    simp only [selfdestructCost, gasSchedule, ht, ↓reduceIte, NEW_ACCOUNT_STATE_GAS, CPSB,
      STATE_BYTES_PER_NEW_ACCOUNT]
    split <;> split <;> omega
  · exact Nat.zero_le _

/-- SELFDESTRUCT pays for the state gas of a new account with its execution gas. -/
theorem stateRel_selfdestructStep {evm after : Evm fork FrameGasMeter} (he : evm.error = none)
    (h : selfdestructStep fork evm = .ok after) : StateRel allowance evm after := by
  unfold selfdestructStep at h
  by_cases hs : fork ≥ .glamsterdam ∧ evm.message.isStatic = true
  · simp only [hs, and_self, ↓reduceIte] at h
    cases h
  simp only [hs, ↓reduceIte] at h
  obtain ⟨⟨w, e1⟩, h1, h⟩ := Base.bind_ok_iff.mp h
  dsimp only at h
  have pa := gasSpent_accessAddress e1 (toAddressMasked w)
  rcases hacc : accessAddress e1 (toAddressMasked w) with ⟨cold, e2⟩
  rw [hacc] at pa
  simp only [hacc] at h
  obtain ⟨_, -, h⟩ := Base.bind_ok_iff.mp h
  have pre : GasSpent evm (recordAccountRead e2 (toAddressMasked w)) :=
    (gasSpent_popWord h1).trans pa
  rcases keepReads_eq_ok h with h | ⟨e, rfl⟩
  · obtain ⟨e3, h3, h⟩ := Base.bind_ok_iff.mp h
    obtain ⟨e4, h4, h⟩ := Base.bind_ok_iff.mp h
    obtain ⟨-, _, -, rfl⟩ := finishSelfdestruct_eq_ok h
    obtain ⟨m3, r3, p3, b3, g3, q3⟩ := chargeGas_facts h3
    obtain ⟨m4, r4, p4, b4, g4, q4⟩ := chargeStateGas_facts h4
    have hle := selfdestructStateGas_le fork cold
      (selfdestructCreatesAccount fork (recordAccountRead e2 (toAddressMasked w)).state
        (recordAccountRead e2 (toAddressMasked w)).message.currentTarget (toAddressMasked w))
    obtain ⟨r, m, p, q, b, g⟩ := pre
    refine StateRel.of_paid ?_ ?_ ?_ ?_ ?_ ?_ hle
    all_goals (try dsimp only)
    · rw [m4, m3, m]
    · rw [r4, r3, r, he]
    · rw [b4, b3, b]
    · rw [p4, p3, p]
    · omega
    · omega
  · exact stateRel_exceptionalHalt pre e

/-! ## SETCODEFROM -/

/-- SETCODEFROM spends only execution gas, or halts. -/
theorem stateRel_setcodefromStep {evm after : Evm fork FrameGasMeter} (he : evm.error = none)
    (h : setcodefromStep fork evm = .ok after) : StateRel allowance evm after := by
  unfold setcodefromStep at h
  by_cases hs : evm.message.isStatic = true
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hs)] at h
    cases h
  rw [ite_eq_right_of_eq_false _ _ (eq_false hs)] at h
  by_cases hc : Blocks.isSystemContract fork evm.message.currentTarget = true
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hc)] at h
    cases h
  rw [ite_eq_right_of_eq_false _ _ (eq_false hc)] at h
  obtain ⟨⟨w, e1⟩, h1, h⟩ := Base.bind_ok_iff.mp h
  dsimp only at h
  obtain ⟨e2, h2, h⟩ := Base.bind_ok_iff.mp h
  have pre : GasSpent evm e2 :=
    ((gasSpent_popWord h1).trans (gasSpent_accessAddress e1 (toAddressMasked w))).trans
      (gasSpent_chargeGas h2)
  replace pre : GasSpent evm (recordAccountRead e2 (toAddressMasked w)) := pre
  rcases keepReads_eq_ok h with h | ⟨e, rfl⟩
  · refine stateRel_of_gasSpent ?_ he
    obtain ⟨valid, -, h⟩ := Base.bind_ok_iff.mp h
    split at h
    · obtain ⟨e3, h3, h⟩ := Base.bind_ok_iff.mp h
      cases h
      exact (pre.trans (gasSpent_pushWord h3) :)
    · obtain ⟨e4, h4, h⟩ := Base.bind_ok_iff.mp h
      have p4 : GasSpent evm e4 := pre.trans (gasSpent_chargeGas h4)
      replace p4 : GasSpent evm (recordAccountRead e4 e4.message.currentTarget) := p4
      split at h
      · obtain ⟨e7, h7, h⟩ := Base.bind_ok_iff.mp h
        obtain ⟨_, -, h⟩ := Base.bind_ok_iff.mp h
        obtain ⟨e8, h8, h⟩ := Base.bind_ok_iff.mp h
        have p7 : GasSpent evm e7 := p4.trans (gasSpent_chargeGas h7)
        have g8 : GasSpent e7 e8 := by
          cases h8
          exact gasSpent_refl _
        obtain ⟨e6, h6, h⟩ := Base.bind_ok_iff.mp h
        cases h
        exact ((p7.trans g8).trans (gasSpent_pushWord h6) :)
      · obtain ⟨e8, h8, h⟩ := Base.bind_ok_iff.mp h
        cases h8
        obtain ⟨e6, h6, h⟩ := Base.bind_ok_iff.mp h
        cases h
        exact (p4.trans (gasSpent_pushWord h6) :)
  · exact stateRel_exceptionalHalt pre e

/-! ## The instructions of a frame transaction -/

/-- Each read of two words spends only execution gas. -/
theorem gasSpent_twoWordRead {evm after : Evm fork FrameGasMeter}
    (h : framedataloadStep evm = .ok after ∨ frameparamStep evm = .ok after ∨
      sigparamStep evm = .ok after ∨ txtraceStep evm = .ok after) :
    GasSpent evm after := by
  rcases h with h | h | h | h <;>
  · obtain ⟨⟨_, _⟩, h1, h⟩ := Base.bind_ok_iff.mp h
    obtain ⟨⟨_, _⟩, h2, h⟩ := Base.bind_ok_iff.mp h
    obtain ⟨_, h3, h⟩ := Base.bind_ok_iff.mp h
    obtain ⟨_, -, h⟩ := Base.bind_ok_iff.mp h
    obtain ⟨_, -, h⟩ := Base.bind_ok_iff.mp h
    obtain ⟨_, h4, h⟩ := Base.bind_ok_iff.mp h
    cases h
    exact ((gasSpent_popWord h1).trans ((gasSpent_popWord h2).trans
      ((gasSpent_chargeGas h3).trans (gasSpent_pushWord h4))) :)

/-- A copy to memory of four words of operands spends only execution gas. -/
theorem gasSpent_fourWordCopy {evm after : Evm fork FrameGasMeter}
    (h : (∃ base source, frameCopy base source evm = .ok after) ∨
      eventdatacopyStep evm = .ok after) :
    GasSpent evm after := by
  rcases h with ⟨_, _, h⟩ | h <;>
  · obtain ⟨⟨_, _⟩, h1, h⟩ := Base.bind_ok_iff.mp h
    obtain ⟨⟨_, _⟩, h2, h⟩ := Base.bind_ok_iff.mp h
    obtain ⟨⟨_, _⟩, h3, h⟩ := Base.bind_ok_iff.mp h
    obtain ⟨⟨_, _⟩, h4, h⟩ := Base.bind_ok_iff.mp h
    obtain ⟨_, h5, h⟩ := Base.bind_ok_iff.mp h
    obtain ⟨_, -, h⟩ := Base.bind_ok_iff.mp h
    obtain ⟨_, -, h⟩ := Base.bind_ok_iff.mp h
    cases h
    exact ((gasSpent_popWord h1).trans ((gasSpent_popWord h2).trans
      ((gasSpent_popWord h3).trans ((gasSpent_popWord h4).trans
        (gasSpent_chargeGasAndMemory h5)))) :)

/-- APPROVE draws at most the allowance, and only when it sets the payer.

That holds when each nonce consumption of the frame transaction takes at most the allowance. -/
theorem stateRel_approveStep {evm after : Evm fork FrameGasMeter} (he : evm.error = none)
    (hA : NoncesPaid allowance evm.message.txEnv)
    (h : approveStep evm = .ok after) : StateRel allowance evm after := by
  obtain ⟨⟨_, _⟩, h1, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨⟨_, _⟩, h2, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨⟨_, _⟩, h3, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨e4, h4, h⟩ := Base.bind_ok_iff.mp h
  have pre : GasSpent evm e4 := (gasSpent_popWord h1).trans ((gasSpent_popWord h2).trans
    ((gasSpent_popWord h3).trans (gasSpent_chargeGasAndMemory h4)))
  obtain ⟨view, hview, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨_, -, h⟩ := Base.bind_ok_iff.mp h
  dsimp only at h
  -- A revert keeps the meter and stops the frame.
  have reverted : StateRel allowance evm { e4 with running := false, error := some .revert } :=
    stateRel_revert (mid := { e4 with running := false }) pre rfl he
  split at h
  · cases h
  split at h
  · cases h
    exact reverted
  split at h
  · cases h
    exact reverted
  split at h
  · cases h
    exact reverted
  · cases h
  · cases h
  · rename_i hap
    obtain ⟨e5, h5, h⟩ := Base.bind_ok_iff.mp h
    cases h
    have hv : evm.message.txEnv.frame = some view := by
      rw [← pre.2.1]
      revert hview
      unfold available
      split <;> intro hview <;> cases hview
      assumption
    obtain ⟨m5, r5, -, b5, g5, q5⟩ := chargeStateGas_facts h5
    dsimp only at m5 r5 b5 g5 q5
    have hres : GasMeter.reservoir e4.gas = e4.gas.pool := rfl
    rw [hres] at hap q5
    obtain ⟨r, m, p, q, b, g⟩ := pre
    rcases attemptApproval_pool hap with ⟨-, hpool, hst⟩ | ⟨-, -, -, hle, hpool, -, -, hnone, hsome⟩
    · -- An approval that sets no payer draws nothing.
      refine StateRel.of_paid (s := 0) (c := 0) ?_ ?_ ?_ ?_ ?_ ?_ (Nat.le_refl _)
      all_goals (try dsimp only)
      · rw [m5, m]
      · rw [r5, r, he]
      · rw [b5, b]
      · rw [hst, p]
      · omega
      · omega
    · -- An approval that sets the payer draws at most the allowance.
      have ha := hA view hv e4.state
      have h0 : payerSet evm = 0 := by simp only [payerSet, substatePayer, ← p, hnone]; rfl
      refine StateRel.of_meter (s := nonceStateGas e4.state view.env.tx) (c := 0)
        ?_ ?_ ?_ ?_ ?_ ?_ ?_
      all_goals (try dsimp only)
      · rw [m5, m]
      · rw [r5, r, he]
      · rw [b5, b]
      · rw [h0]
        exact Nat.zero_le _
      · omega
      · omega
      · rw [h0]
        simp only [payerSet, substatePayer, hsome, ↓reduceIte]
        omega

/-- Each instruction of a frame transaction pays for the state gas it draws. -/
theorem stateRel_frameStep {op : Op}
    {f : Evm fork FrameGasMeter → Except EvmError (Evm fork FrameGasMeter)}
    {evm after : Evm fork FrameGasMeter} (he : evm.error = none)
    (hA : NoncesPaid allowance evm.message.txEnv)
    (hf : frameStep fork op = some f) (h : f evm = .ok after) : StateRel allowance evm after := by
  unfold frameStep at hf
  split at hf
  · cases op <;> simp only [Option.some.injEq, reduceCtorEq] at hf <;> subst hf
    case approve => exact stateRel_approveStep he hA h
    case txparam =>
      obtain ⟨⟨_, _⟩, h1, h⟩ := Base.bind_ok_iff.mp h
      obtain ⟨_, h2, h⟩ := Base.bind_ok_iff.mp h
      obtain ⟨_, -, h⟩ := Base.bind_ok_iff.mp h
      obtain ⟨_, -, h⟩ := Base.bind_ok_iff.mp h
      obtain ⟨_, h3, h⟩ := Base.bind_ok_iff.mp h
      cases h
      exact stateRel_of_gasSpent ((gasSpent_popWord h1).trans
        ((gasSpent_chargeGas h2).trans (gasSpent_pushWord h3)) :) he
    case framedataload => exact stateRel_of_gasSpent (gasSpent_twoWordRead (.inl h)) he
    case frameparam => exact stateRel_of_gasSpent (gasSpent_twoWordRead (.inr (.inl h))) he
    case sigparam => exact stateRel_of_gasSpent (gasSpent_twoWordRead (.inr (.inr (.inl h)))) he
    case txtrace => exact stateRel_of_gasSpent (gasSpent_twoWordRead (.inr (.inr (.inr h)))) he
    case eventdatacopy => exact stateRel_of_gasSpent (gasSpent_fourWordCopy (.inr h)) he
    all_goals exact stateRel_of_gasSpent (gasSpent_fourWordCopy (.inl ⟨_, _, h⟩)) he
  · cases hf

/-! ## Each instruction -/

/-- SLOAD and SSTORE pay for the state gas they draw. -/
theorem stateRel_storageStep {op : Op}
    {f : Evm fork FrameGasMeter → Except EvmError (Evm fork FrameGasMeter)}
    {evm after : Evm fork FrameGasMeter} (he : evm.error = none)
    (hf : storageStep op = some f) (h : f evm = .ok after) : StateRel allowance evm after := by
  cases op <;> simp only [storageStep, Option.some.injEq, reduceCtorEq] at hf
  case sload =>
    subst hf
    exact stateRel_of_gasSpent (gasSpent_sloadStep h) he
  case sstore =>
    subst hf
    exact stateRel_sstoreStep he h

/-- Each instruction that gives the next frame pays for the state gas it draws.

That needs a frame with no error, whose nonce consumptions take at most the allowance. -/
theorem stateRel_instruction {op : Op}
    {run : Evm fork FrameGasMeter → Except EvmError (Evm fork FrameGasMeter)}
    {evm after : Evm fork FrameGasMeter} (he : evm.error = none)
    (hA : NoncesPaid allowance evm.message.txEnv)
    (hrun : instruction fork op = some run) (h : run evm = .ok after) :
    StateRel allowance evm after := by
  unfold instruction at hrun
  rcases orElse_eq_some hrun with hf | hrun
  · exact stateRel_of_gasSpent (gasSpent_stackOnlyStep hf h) he
  rcases orElse_eq_some hrun with hf | hrun
  · exact stateRel_of_gasSpent (gasSpent_controlFlowStep hf h) he
  rcases orElse_eq_some hrun with hf | hrun
  · exact stateRel_of_gasSpent (gasSpent_memoryDataStep hf h) he
  rcases orElse_eq_some hrun with hf | hrun
  · rcases gasSpent_returnOpStep hf h with r | ⟨mid, r, stops, rfl⟩
    · exact stateRel_of_gasSpent r he
    · exact stateRel_revert r stops he
  rcases orElse_eq_some hrun with hf | hrun
  · exact stateRel_of_gasSpent (gasSpent_environmentStep hf h) he
  rcases orElse_eq_some hrun with hf | hrun
  · exact stateRel_of_gasSpent (gasSpent_accountStep hf h) he
  rcases orElse_eq_some hrun with hf | hrun
  · exact stateRel_storageStep he hf h
  rcases orElse_eq_some hrun with hf | hrun
  · exact stateRel_of_gasSpent (gasSpent_transientStorageStep hf h) he
  rcases orElse_eq_some hrun with hf | hrun
  · exact stateRel_of_gasSpent (gasSpent_logOpStep hf h) he
  rcases orElse_eq_some hrun with hf | hrun
  · cases op <;> simp only [selfdestructOpStep, Option.some.injEq, reduceCtorEq] at hf
    subst hf
    exact stateRel_selfdestructStep he h
  rcases orElse_eq_some hrun with hf | hf
  · exact stateRel_frameStep he hA hf h
  · cases op <;> simp only [setcodefromOpStep, Option.some.injEq, reduceCtorEq] at hf
    subst hf
    exact stateRel_setcodefromStep he h

end EthLib.Execution.Evm
