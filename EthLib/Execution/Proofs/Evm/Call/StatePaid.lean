module

public import EthLib.Execution.Proofs.Evm.Call.StatePaidCalls

/-!
# Proofs: each message of a frame transaction pays for the state gas it draws

The potential of a frame is its pool, up to its baseline, plus an allowance once it has a payer.

Every call and creation lowers that potential by at most 8160 per unit of gas it spends.

The allowance must cover each nonce increment of the frame transaction.

A message that fails rolls its pool back to its baseline, and its caller drops its payer.

Source: [EIP-8141][eip-8141], the frame gas pools, and [EIP-8037][eip-8037], the state gas prices.

[eip-8141]: https://github.com/ethereum/EIPs/blob/4ac9c0fd0002975c199cfdecc49f9c025d036bd6/EIPS/eip-8141.md#frame-gas-pools
[eip-8037]: https://github.com/ethereum/EIPs/blob/d44d2fd4d748a6b5620529e377349d865e9fc7f0/EIPS/eip-8037.md#parameter-changes
-/

@[expose] public section

namespace EthLib.Execution.Evm

open EthLib.Base (Fork)
open EthLib.Execution.State (TransactionState)
open GasCosts

variable {fork : Fork} {allowance : Nat}

/-! ## A run of a frame -/

/-- A frame whose nonce increments take at most the allowance, with a consistent error. -/
private def StateInv (allowance : Nat) (evm : Evm fork FrameGasMeter) : Prop :=
  NoncesPaid allowance evm.message.txEnv ∧ ErrorPool evm

/-- A related frame keeps the invariant. -/
private theorem StateInv.keeps {a b : Evm fork FrameGasMeter} (ha : StateInv allowance a)
    (r : StateRel allowance a b) : StateInv allowance b :=
  ⟨by rw [StateInv, r.message] at *; exact ha.1, r.error ha.2⟩

/-- A frame that stops after a step that spends only execution gas is related. -/
private theorem stateRel_of_gasSpent_stop {a b : Evm fork FrameGasMeter} (h : GasSpent a b)
    (stops : b.running = false) : StateRel allowance a b := by
  obtain ⟨hr, hm, hp, hq, hb, hg⟩ := h
  have hs : payerSet b = payerSet a := by simp only [payerSet, substatePayer, hp]
  refine ⟨hm, hb, hg, by omega, ?_, fun ha => ⟨fun h => by simp [stops] at h, ?_⟩⟩
  · unfold statePotential
    rw [hs, hq, hb]
    have := Nat.mul_le_mul_left 8160 hg
    omega
  · rw [hr, hq, hb]
    exact ha.2

/-- A successful run of a frame with the invariant pays for the state gas it draws.

That holds when each message that the run sends pays for its state gas. -/
private theorem stateRel_runFrame {bound : Nat}
    {runChild : MessageRunner fork FrameGasMeter bound} {evm after : Evm fork FrameGasMeter}
    {within : GasMeter.gasHeld evm.gas ≤ bound}
    (runs : RunnerEnsures (ChildRel (MessageStatePaid allowance)) runChild)
    (start : StateInv allowance evm)
    (h : runFrame (step fork) (step_decreases fork) bound runChild evm within = .ok after) :
    StateRel allowance evm after :=
  rel_runFrame_of_reaches (R := StateRel allowance) (Inv := StateInv allowance)
    (C := ChildRel (MessageStatePaid allowance)) StateRel.refl StateRel.trans
    (fun inv r => inv.keeps r) (fun _ _ _ => stateRel_exceptionalHalt (gasSpent_refl _) _)
    (fun inv running hs => pays_step (inv.2.1 running) inv.1 hs) runs start h

/-! ## The precompiles, the end of a call and the deposit of code -/

/-- A precompile pays for the state gas it draws: it draws none. -/
private theorem stateRel_runPrecompile {address : Nat} {evm after : Evm fork FrameGasMeter}
    (h : runPrecompile fork address evm = .ok (some after)) : StateRel allowance evm after := by
  rcases runPrecompile_eq_ok h with ⟨e, rfl⟩ | ⟨gas, output, hc, rfl | ⟨signer, -, -, -, hk⟩⟩
  · exact stateRel_exceptionalHalt (gasSpent_refl _) _
  · obtain ⟨-, rfl⟩ := FrameGasMeter.charge_eq_ok hc
    exact stateRel_of_gasSpent_stop ⟨rfl, rfl, rfl, rfl, rfl, Nat.sub_le _ _⟩ rfl
  · obtain ⟨-, rfl⟩ := FrameGasMeter.charge_eq_ok hc
    have pre : GasSpent evm { evm with
        gas := { evm.gas with gasLeft := evm.gas.gasLeft -
          (Precompiles.price fork address evm.message.calldata).getD 0 },
        output := output, running := false } := ⟨rfl, rfl, rfl, rfl, rfl, Nat.sub_le _ _⟩
    rcases checkSignerCode_eq_ok hk with ⟨e, -, rfl⟩ | ⟨gas', accessed, output', hc', rfl⟩
    · exact stateRel_exceptionalHalt pre _
    · obtain ⟨-, rfl⟩ := FrameGasMeter.charge_eq_ok hc'
      exact stateRel_of_gasSpent_stop (pre.trans ⟨rfl, rfl, rfl, rfl, rfl, Nat.sub_le _ _⟩) rfl

/-- The start frame of a message has the payer of the substate it starts from. -/
private theorem payerSet_startFrame {message : Message fork} {state entry : TransactionState}
    {substate entrySubstate : Substate} {meter : FrameGasMeter}
    (h : Entered fork message state substate entry entrySubstate) :
    payerSet (startFrame message entry entrySubstate meter) = substatePayer substate := by
  rcases h with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ <;> rfl

/-- A call that ends related to its start frame pays for its state gas, after its rollback. -/
private theorem messagePaid_call {message : Message fork} {state entry : TransactionState}
    {substate entrySubstate : Substate} {meter : FrameGasMeter} {ended : Evm fork FrameGasMeter}
    (entered : Entered fork message state substate entry entrySubstate)
    (frame : StateInv allowance (startFrame message entry entrySubstate meter) →
      StateRel allowance (startFrame message entry entrySubstate meter) ended) :
    MessageStatePaid allowance message state substate meter (rollbackOnError state ended) := by
  intro hn
  have r := frame ⟨hn, fun _ => rfl, .inl rfl⟩
  have hs := payerSet_startFrame (meter := meter) entered
  have herr := r.error ⟨fun _ => rfl, .inl rfl⟩
  obtain ⟨rb, rg, rp, rpaid⟩ : ended.gas.baseline = meter.baseline ∧
      ended.gas.gasLeft ≤ meter.gasLeft ∧ substatePayer substate ≤ payerSet ended ∧
      min meter.pool meter.baseline + allowance * substatePayer substate +
          8160 * ended.gas.gasLeft ≤
        min ended.gas.pool ended.gas.baseline + allowance * payerSet ended +
          8160 * meter.gasLeft := by
    have := r.paid
    unfold statePotential at this
    rw [hs] at this
    exact ⟨r.baseline, r.gas, hs ▸ r.payer, this⟩
  unfold rollbackOnError
  by_cases he : ended.error.isSome = true
  · -- A failed call rolls its pool back to its baseline, and passes on no payer.
    have hp : ended.error = some .revert ∨ ended.gas.pool = ended.gas.baseline := by
      rcases herr.2 with h | h | h
      · simp [h] at he
      · exact .inl h
      · exact .inr h
    simp only [he, ↓reduceIte, endedPayer]
    have hn' : ended.error.isNone = false := by
      cases h : ended.error <;> simp_all
    simp only [hn', Bool.false_eq_true, ↓reduceIte]
    refine ⟨?_, ?_, Nat.le_refl _, ?_⟩
    · split
      · exact rb
      · exact rb
    · split
      · exact rg
      · exact rg
    · have hmin := Nat.min_le_right meter.pool meter.baseline
      have hmul := Nat.mul_le_mul_left 8160 rg
      split
      · show _ + 8160 * ended.gas.gasLeft ≤ min ended.gas.baseline ended.gas.baseline + _ + _
        rw [Nat.min_self, rb]
        omega
      · rename_i hrev
        have hq : ended.gas.pool = ended.gas.baseline := by
          rcases hp with h | h
          · exact absurd h hrev
          · exact h
        rw [hq, Nat.min_self, rb]
        omega
  · -- A call that succeeds passes on its payer.
    have hn' : ended.error.isNone = true := by
      cases h : ended.error <;> simp_all
    simp only [he, Bool.false_eq_true, ↓reduceIte, endedPayer, hn']
    exact ⟨rb, rg, rp, rpaid⟩

/-- The deposit of code pays 6 execution gas a word, from Glamsterdam, for 1530 state gas a byte.

Before, it draws no state gas. -/
private theorem chargeCodeDeposit_paid {meter after : FrameGasMeter} {size : Nat}
    (h : chargeCodeDeposit fork meter size = .ok after) :
    after.baseline = meter.baseline ∧ ∃ s c, after.pool + s = meter.pool ∧
      after.gasLeft + c = meter.gasLeft ∧ s ≤ 8160 * c := by
  unfold chargeCodeDeposit at h
  split at h
  · obtain ⟨m1, h1, h2⟩ := Base.bind_ok_iff.mp h
    obtain ⟨hle, rfl⟩ := FrameGasMeter.charge_eq_ok h1
    simp only [GasMeter.chargeState, FrameGasMeter.chargeState] at h2
    split at h2
    · cases h2
    · cases h2
      refine ⟨rfl, size * CPSB, OPCODE_KECCAK256_PER_WORD * wordCount size, ?_, ?_, ?_⟩
      · dsimp only
        omega
      · dsimp only
        omega
      · simp only [CPSB, OPCODE_KECCAK256_PER_WORD, wordCount, ceil32, WORD_BYTES]
        by_cases hs : size % 32 = 0 <;> simp only [hs, ↓reduceIte] <;> omega
  · obtain ⟨hle, rfl⟩ := FrameGasMeter.charge_eq_ok h
    exact ⟨rfl, 0, size * CODE_DEPOSIT_PER_BYTE, by dsimp only; omega, by dsimp only; omega,
      Nat.zero_le _⟩

/-- A creation pays for its state gas after its deposit of code, when its init code pays. -/
private theorem messagePaid_create {message : Message fork} {state prepared : TransactionState}
    {substate : Substate} {meter : FrameGasMeter} {evm after : Evm fork FrameGasMeter}
    (paid : MessageStatePaid allowance message prepared substate meter evm)
    (h : depositCode fork state evm = .ok after) :
    MessageStatePaid allowance message state substate meter after := by
  intro hn
  obtain ⟨rb, rg, rp, rpaid⟩ := paid hn
  unfold depositCode at h
  dsimp only at h
  split at h
  · cases h
    exact ⟨rb, rg, rp, rpaid⟩
  rename_i hne
  have hn' : evm.error.isNone = true := by
    cases h : evm.error <;> simp_all
  simp only [endedPayer, hn', ↓reduceIte] at rp rpaid
  -- A failed deposit rolls the pool back to the baseline, leaves no gas, and passes on no payer.
  have failed : ∀ (e : EvmError) (output : ByteArray),
      MessageStatePaid allowance message state substate meter
        { evm with
          state := evm.state.restoreTxState state
          gas := GasMeter.exhaust evm.gas
          output
          error := some e } := by
    intro e _ _
    simp only [endedPayer, Option.isNone_some, Bool.false_eq_true, ↓reduceIte]
    refine ⟨rb, Nat.zero_le _, Nat.le_refl _, ?_⟩
    show _ + 8160 * 0 ≤ min evm.gas.baseline evm.gas.baseline + _ + _
    rw [Nat.min_self, rb]
    have := Nat.min_le_right meter.pool meter.baseline
    omega
  split at h
  · -- A deposit of an indicator fails as any deposit, or pays for its 23 bytes.
    cases h
    rcases depositIndicator_eq _ evm _ with ⟨e, -, he⟩ | ⟨-, gas, hc, he⟩
    all_goals rw [he]
    · exact failed _ _ hn
    · obtain ⟨hb, s, c, hq, hg, hsc⟩ := chargeCodeDeposit_paid hc
      have hpe : ∀ s, payerSet { evm with gas := gas, state := s } = payerSet evm := fun _ => rfl
      simp only [endedPayer, hn', ↓reduceIte, hpe]
      refine ⟨hb.trans rb, by omega, rp, ?_⟩
      rw [hb]
      rw [rb] at rpaid
      generalize allowance * substatePayer substate = x at *
      generalize allowance * payerSet evm = y at *
      have : 8160 * gas.gasLeft + 8160 * c = 8160 * evm.gas.gasLeft := by omega
      omega
  split at h
  · cases h
    exact failed _ _ hn
  split at h
  · cases h
    exact failed _ _ hn
  split at h
  · cases h
    split
    · exact failed _ _ hn
    · exact ⟨rb, rg, by simp only [endedPayer, hn', ↓reduceIte]; exact rp,
        by simp only [endedPayer, hn', ↓reduceIte]; exact rpaid⟩
  rename_i gas hc
  split at h
  · cases h
    exact failed _ _ hn
  obtain ⟨_, -, h⟩ := Base.bind_ok_iff.mp h
  cases h
  obtain ⟨hb, s, c, hq, hg, hsc⟩ := chargeCodeDeposit_paid hc
  have hpe : payerSet { evm with gas := gas, state := ‹_› } = payerSet evm := rfl
  simp only [endedPayer, hn', ↓reduceIte, hpe]
  refine ⟨hb.trans rb, by omega, rp, ?_⟩
  rw [hb]
  rw [rb] at rpaid
  generalize allowance * substatePayer substate = x at *
  generalize allowance * payerSet evm = y at *
  have : 8160 * gas.gasLeft + 8160 * c = 8160 * evm.gas.gasLeft := by omega
  omega

/-! ## Every message -/

/-- Every call and creation of a frame transaction pays for the state gas it draws.

The proof is by strong induction on the gas of the message, for calls and creations together. -/
theorem processMessage_messageStatePaid_induction (n : Nat) :
    (∀ (message : Message fork) (state : TransactionState) (substate : Substate)
      (meter : FrameGasMeter) (held : GasMeter.gasHeld meter ≤ message.gas), message.gas = n →
      ∀ ended, processMessage fork message state substate meter held = .ok ended →
        MessageStatePaid allowance message state substate meter ended.val) ∧
    (∀ (message : Message fork) (state : TransactionState) (substate : Substate)
      (meter : FrameGasMeter) (held : GasMeter.gasHeld meter ≤ message.gas), message.gas = n →
      ∀ ended, processCreateMessage fork message state substate meter held = .ok ended →
        MessageStatePaid allowance message state substate meter ended.val) :=
  processMessage_frame_byKind
    (F := fun a b => StateInv allowance a → StateRel allowance a b)
    (fun runs _ _ h hinv => stateRel_runFrame (fun c m l e hr => by
        rw [← childRelByKind_self]
        exact runs c m l e hr) hinv h)
    (fun evm _ _ _ _ => stateRel_of_gasSpent_stop (gasSpent_refl evm) rfl)
    (fun _ _ _ h _ => stateRel_runPrecompile h)
    (fun evm _ _ _ => stateRel_of_gasSpent_stop (gasSpent_refl evm) rfl)
    (fun _ _ _ _ => stateRel_exceptionalHalt (gasSpent_refl _) _)
    (fun entered frame => messagePaid_call entered frame)
    (fun _ paid h => messagePaid_create paid h)
    n

/-- A call of a frame transaction pays for the state gas it draws.

Its potential is its pool up to its baseline, plus `allowance` once it has a payer.

The potential drops by at most 8160 per unit of execution gas spent.

That holds when each nonce increment of its frame transaction takes at most `allowance`. -/
theorem processMessage_messageStatePaid {message : Message fork} {state : TransactionState}
    {substate : Substate} {meter : FrameGasMeter} {held : GasMeter.gasHeld meter ≤ message.gas}
    {ended} (h : processMessage fork message state substate meter held = .ok ended) :
    MessageStatePaid allowance message state substate meter ended.val :=
  (processMessage_messageStatePaid_induction message.gas).1 message state substate meter held rfl
    ended h

/-- A creation of a frame transaction pays for the state gas it draws.

That holds when each nonce increment of its frame transaction takes at most `allowance`. -/
theorem processCreateMessage_messageStatePaid {message : Message fork}
    {state : TransactionState} {substate : Substate} {meter : FrameGasMeter}
    {held : GasMeter.gasHeld meter ≤ message.gas} {ended}
    (h : processCreateMessage fork message state substate meter held = .ok ended) :
    MessageStatePaid allowance message state substate meter ended.val :=
  (processMessage_messageStatePaid_induction message.gas).2 message state substate meter held rfl
    ended h

end EthLib.Execution.Evm
