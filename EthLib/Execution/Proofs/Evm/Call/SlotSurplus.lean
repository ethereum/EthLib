module

public import EthLib.Execution.Proofs.Evm.Call.NonceOrCodeFreshSlots
public import EthLib.Execution.Proofs.Evm.Gas.StateGas

/-!
# Proofs: a frame pays for the slots it counts

The meter of [EIP-8037][eip8037] counts the net state gas of a frame, which can be negative.

The surplus of a frame is its net state gas, less the state gas of a new slot per counted slot.

From Hegotá, a frame transaction can leave fresh slots at its sender that no write reaches again.

Those stuck slots are not counted.

The definitions below say when a frame or a message pays for its slots.

[eip8037]: https://eips.ethereum.org/EIPS/eip-8037#specification
-/

@[expose] public section

namespace EthLib.Execution.Evm

open EthLib.Base (Address Bytes32 Fork)
open EthLib.Execution.State (EMPTY_CODE_HASH TransactionState)
open GasCosts

variable {fork : Fork}

/-! ## The stuck fresh slots -/

open Classical in
/-- The fresh slots at the sender of a frame transaction that no write can reach again.

From Hegotá, with no nonce keys, they are those of a sender with a nonce and no code.

A frame at the sender itself leaves none of them out. -/
noncomputable def stuckFreshSlots (fork : Fork) (txEnv : TransactionEnvironment fork)
    (here : Address) (state : TransactionState) : Finset (Address × Bytes32) :=
  -- An approval with payment raises the nonce of the sender, by EIP-8250, with no state gas.
  --
  -- A sender with nonce 0 and no code then starts to count its fresh slots, and that is reachable.
  --
  -- A creation at its address wipes it, its init code reverts, and the rollback keeps it created.
  --
  -- Its old words then read as fresh, and the approval counts them.
  --
  -- After the approval, no frame runs code at the sender again.
  --
  -- A creation there collides with its nonce, and a call there runs its empty code.
  --
  -- A frame already waiting there would need a nonce or code, which the approval excludes.
  --
  -- So these slots stay as they are to the end.
  --
  -- A sender that had its nonce before the transaction has fresh slots that no write reaches too.
  --
  -- A frame at the sender, as its own init code, still writes them, so they count there.
  match txEnv.frame with
  | some view =>
    if .hegota ≤ fork ∧ view.env.tx.nonceKeys = [] ∧ here ≠ view.env.tx.sender ∧
        1 ≤ (state.getAccount view.env.tx.sender).nonce ∧
        (state.getAccount view.env.tx.sender).codeHash = EMPTY_CODE_HASH then
      (nonceOrCodeFreshSlots state).filter (·.1 = view.env.tx.sender)
    else ∅
  | none => ∅

/-- The stuck slots are fresh slots of an account with a nonce or code. -/
theorem stuckFreshSlots_subset (txEnv : TransactionEnvironment fork) (here : Address)
    (state : TransactionState) :
    stuckFreshSlots fork txEnv here state ⊆ nonceOrCodeFreshSlots state := by
  unfold stuckFreshSlots
  split
  · split
    · exact Finset.filter_subset _ _
    · exact Finset.empty_subset _
  · exact Finset.empty_subset _

/-- A message of no frame transaction has no stuck slot. -/
theorem stuckFreshSlots_of_none {txEnv : TransactionEnvironment fork} (plain : txEnv.frame = none)
    (here : Address) (state : TransactionState) : stuckFreshSlots fork txEnv here state = ∅ := by
  unfold stuckFreshSlots
  rw [plain]

/-- Before Hegotá, no slot is stuck. -/
theorem stuckFreshSlots_of_lt_hegota (hfork : fork < .hegota) (txEnv : TransactionEnvironment fork)
    (here : Address) (state : TransactionState) : stuckFreshSlots fork txEnv here state = ∅ := by
  unfold stuckFreshSlots
  split
  · exact ite_eq_right_of_eq_false _ _ (eq_false fun h => absurd h.1 (Nat.not_le.mpr hfork))
  · rfl

/-- A frame at the sender has no stuck slot. -/
theorem stuckFreshSlots_self {txEnv : TransactionEnvironment fork} {view : FrameView}
    (hv : txEnv.frame = some view) (state : TransactionState) :
    stuckFreshSlots fork txEnv view.env.tx.sender state = ∅ := by
  unfold stuckFreshSlots
  rw [hv]
  exact ite_eq_right_of_eq_false _ _ (eq_false fun h => h.2.2.1 rfl)

/-- Before Hegotá, or with nonce keys, no slot is stuck. -/
theorem stuckFreshSlots_of_not {txEnv : TransactionEnvironment fork} {view : FrameView}
    (hv : txEnv.frame = some view) (h : ¬(.hegota ≤ fork ∧ view.env.tx.nonceKeys = []))
    (here : Address) (state : TransactionState) : stuckFreshSlots fork txEnv here state = ∅ := by
  unfold stuckFreshSlots
  rw [hv]
  exact ite_eq_right_of_eq_false _ _ (eq_false fun h' => h ⟨h'.1, h'.2.1⟩)

/-- The second state keeps `address` with a nonce and no code, and keeps its words.

That is asked only when the first state has it with a nonce and no code. -/
def KeepsStuck (address : Address) (tx tx' : TransactionState) : Prop :=
  1 ≤ (tx.getAccount address).nonce → (tx.getAccount address).codeHash = EMPTY_CODE_HASH →
    1 ≤ (tx'.getAccount address).nonce ∧ (tx'.getAccount address).codeHash = EMPTY_CODE_HASH ∧
      (∀ key, tx'.getStorage address key = tx.getStorage address key) ∧
      ∀ key, tx'.getStorageOriginal address key = tx.getStorageOriginal address key

/-- Every state keeps itself. -/
theorem KeepsStuck.refl (address : Address) (tx : TransactionState) : KeepsStuck address tx tx :=
  fun hn hc => ⟨hn, hc, fun _ => rfl, fun _ => rfl⟩

/-- Two changes that each keep the account do so together. -/
theorem KeepsStuck.trans {address : Address} {a b c : TransactionState}
    (hab : KeepsStuck address a b) (hbc : KeepsStuck address b c) : KeepsStuck address a c :=
  fun hn hc =>
    have ⟨hn', hc', hs, ho⟩ := hab hn hc
    have ⟨hn'', hc'', hs', ho'⟩ := hbc hn' hc'
    ⟨hn'', hc'', fun key => (hs' key).trans (hs key), fun key => (ho' key).trans (ho key)⟩

/-- A change that keeps the account the other way, when the account has a nonce and no code. -/
theorem KeepsStuck.symm_of {address : Address} {tx tx' : TransactionState}
    (h : KeepsStuck address tx tx') (hn : 1 ≤ (tx.getAccount address).nonce)
    (hc : (tx.getAccount address).codeHash = EMPTY_CODE_HASH) : KeepsStuck address tx' tx :=
  fun _ _ =>
    have ⟨_, _, hs, ho⟩ := h hn hc
    ⟨hn, hc, fun key => (hs key).symm, fun key => (ho key).symm⟩

/-- Two states with the same nonce, code hash and words at `address` keep it. -/
theorem KeepsStuck.of_eq {address : Address} {tx tx' : TransactionState}
    (hn : (tx'.getAccount address).nonce = (tx.getAccount address).nonce)
    (hc : (tx'.getAccount address).codeHash = (tx.getAccount address).codeHash)
    (hs : ∀ key, tx'.getStorage address key = tx.getStorage address key)
    (ho : ∀ key, tx'.getStorageOriginal address key = tx.getStorageOriginal address key) :
    KeepsStuck address tx tx' :=
  fun hn' hc' => ⟨hn ▸ hn', hc ▸ hc', hs, ho⟩

/-- A later state has the stuck slots of an earlier one, when it keeps the sender.

The later frame must not be at the sender, when the earlier one is not. -/
theorem stuckFreshSlots_subset_of {txEnv : TransactionEnvironment fork} {here here' : Address}
    {tx tx' : TransactionState}
    (h : ∀ view, txEnv.frame = some view → .hegota ≤ fork → view.env.tx.nonceKeys = [] →
      here ≠ view.env.tx.sender →
        here' ≠ view.env.tx.sender ∧ KeepsStuck view.env.tx.sender tx tx') :
    stuckFreshSlots fork txEnv here tx ⊆ stuckFreshSlots fork txEnv here' tx' := by
  unfold stuckFreshSlots
  split
  · rename_i view hv
    by_cases hc : .hegota ≤ fork ∧ view.env.tx.nonceKeys = [] ∧ here ≠ view.env.tx.sender ∧
        1 ≤ (tx.getAccount view.env.tx.sender).nonce ∧
        (tx.getAccount view.env.tx.sender).codeHash = EMPTY_CODE_HASH
    · obtain ⟨hf, hk, hne, hn, hcode⟩ := hc
      obtain ⟨hne', hkeep⟩ := h view hv hf hk hne
      obtain ⟨hn', hcode', hs, ho⟩ := hkeep hn hcode
      rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨hf, hk, hne, hn, hcode⟩),
        ite_eq_left_of_eq_true _ _ (eq_true ⟨hf, hk, hne', hn', hcode'⟩)]
      intro ⟨address, key⟩ hmem
      rw [Finset.mem_filter] at hmem ⊢
      obtain ⟨hmem, heq⟩ := hmem
      dsimp only at heq
      subst heq
      refine ⟨?_, rfl⟩
      -- The sender keeps its words, now and before the transaction.
      rw [mem_nonceOrCodeFreshSlots] at hmem ⊢
      exact ⟨.inl hn', (ho key).trans hmem.2.1, by rw [hs key]; exact hmem.2.2⟩
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hc)]
      exact Finset.empty_subset _
  · exact Finset.empty_subset _

/-- Two states with the same accounts and the same words count the same stuck slots. -/
theorem stuckFreshSlots_congr {txEnv : TransactionEnvironment fork} {here : Address}
    {tx tx' : TransactionState} (hacc : ∀ address, tx'.getAccount address = tx.getAccount address)
    (hs : ∀ address key, tx'.getStorage address key = tx.getStorage address key)
    (ho : ∀ address key, tx'.getStorageOriginal address key = tx.getStorageOriginal address key) :
    stuckFreshSlots fork txEnv here tx' = stuckFreshSlots fork txEnv here tx :=
  Finset.Subset.antisymm
    (stuckFreshSlots_subset_of fun _ _ _ _ hne => ⟨hne, .of_eq (by rw [hacc]) (by rw [hacc])
      (fun key => (hs _ key).symm) fun key => (ho _ key).symm⟩)
    (stuckFreshSlots_subset_of fun _ _ _ _ hne => ⟨hne, .of_eq (by rw [hacc]) (by rw [hacc])
      (hs _) (ho _)⟩)

/-- A state with more reads counts the same stuck slots. -/
theorem stuckFreshSlots_of_readsMore {txEnv : TransactionEnvironment fork} {here : Address}
    {tx tx' : TransactionState} (h : tx.ReadsMore tx') :
    stuckFreshSlots fork txEnv here tx' = stuckFreshSlots fork txEnv here tx :=
  stuckFreshSlots_congr (fun _ => by rw [h.rest]; rfl) (fun _ _ => by rw [h.getStorage])
    fun _ _ => by rw [h.getStorageOriginal]

/-- A state with the fresh slots of another and its stuck slots counts no more slots. -/
theorem counted_le_of {txEnv : TransactionEnvironment fork} {here here' : Address}
    {tx tx' : TransactionState}
    (hf : nonceOrCodeFreshSlots tx' = nonceOrCodeFreshSlots tx)
    (hs : stuckFreshSlots fork txEnv here tx ⊆ stuckFreshSlots fork txEnv here' tx') :
    STORAGE_SET_STATE_GAS * (((nonceOrCodeFreshSlots tx').card : Int) -
        (stuckFreshSlots fork txEnv here' tx').card) ≤
      STORAGE_SET_STATE_GAS * (((nonceOrCodeFreshSlots tx).card : Int) -
        (stuckFreshSlots fork txEnv here tx).card) := by
  refine Int.mul_le_mul_of_nonneg_left ?_ (Int.natCast_nonneg _)
  have := Finset.card_le_card hs
  rw [hf]
  omega

/-- Two frames whose addresses are both the sender or both not count the same stuck slots. -/
theorem stuckFreshSlots_congr_here {txEnv : TransactionEnvironment fork} {here here' : Address}
    (h : ∀ view, txEnv.frame = some view → (here = view.env.tx.sender ↔ here' = view.env.tx.sender))
    (state : TransactionState) :
    stuckFreshSlots fork txEnv here state = stuckFreshSlots fork txEnv here' state := by
  unfold stuckFreshSlots
  split
  · rename_i view hv
    simp only [ne_eq, h view hv]
  · rfl

/-! ## The surplus -/

/-- The net state gas of a frame, less the state gas of a new slot for each slot it counts. -/
noncomputable def slotSurplus (evm : Evm fork StateGasMeter) : Int :=
  -- The slots counted are the fresh slots of the accounts with a nonce or code.
  --
  -- The stuck slots are left out: no write reaches them.
  evm.gas.stateGasUsed - STORAGE_SET_STATE_GAS *
    (((nonceOrCodeFreshSlots evm.state).card : Int) -
      (stuckFreshSlots fork evm.message.txEnv evm.message.currentTarget evm.state).card)

/-- Before Hegotá, the surplus counts every fresh slot of an account with a nonce or code. -/
theorem slotSurplus_eq_of_lt_hegota (hfork : fork < .hegota) (evm : Evm fork StateGasMeter) :
    slotSurplus evm =
      evm.gas.stateGasUsed - STORAGE_SET_STATE_GAS * (nonceOrCodeFreshSlots evm.state).card := by
  simp [slotSurplus, stuckFreshSlots_of_lt_hegota hfork]

/-- A frame has a surplus at least that of another with its message, under two conditions.

Its net state gas less that of its fresh slots is at least that of the other.

It keeps each stuck slot of the other. -/
theorem slotSurplus_le_of {a b : Evm fork StateGasMeter} (hm : b.message = a.message)
    (hle : a.gas.stateGasUsed - STORAGE_SET_STATE_GAS * ((nonceOrCodeFreshSlots a.state).card : Int)
      ≤ b.gas.stateGasUsed - STORAGE_SET_STATE_GAS * ((nonceOrCodeFreshSlots b.state).card : Int))
    (hs : stuckFreshSlots fork a.message.txEnv a.message.currentTarget a.state ⊆
      stuckFreshSlots fork a.message.txEnv a.message.currentTarget b.state) :
    slotSurplus a ≤ slotSurplus b := by
  have hcard := Int.mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr (Finset.card_le_card hs))
    (Int.natCast_nonneg STORAGE_SET_STATE_GAS)
  unfold slotSurplus
  rw [hm, Int.mul_sub, Int.mul_sub]
  omega

/-- A frame that stops with an error.

Unless it reverted, its meter has no spill and its reservoir is at its baseline.

The message that ran the frame then puts back the state from before it. -/
def FailedFrame (evm : Evm fork StateGasMeter) : Prop :=
  evm.running = false ∧ evm.error ≠ none ∧
    (evm.error = some .revert ∨ (evm.gas.spill = 0 ∧ evm.gas.reservoir = evm.gas.baseline))

/-- The frame `b` pays for its slots from the frame `a`.

Either `b` failed, or its surplus did not drop.

That relation is a preorder. -/
def PaysSlots (a b : Evm fork StateGasMeter) : Prop :=
  -- The relation compares no reservoir, baseline or committed spill of the two meters.
  --
  -- A run keeps the starting reservoir, the baseline and the committed spill, proved apart.
  FailedFrame b ∨
    -- Otherwise `a` did not fail, and when `a` has no error, `b` has none.
    --
    -- Then `b` has a surplus at least that of `a`.
    --
    -- So every frame pays from a frame with an error that has not failed.
    (¬FailedFrame a ∧ (a.error = none → b.error = none ∧ slotSurplus a ≤ slotSurplus b))

/-- Every frame pays for its slots from itself. -/
theorem PaysSlots.refl (evm : Evm fork StateGasMeter) : PaysSlots evm evm := by
  -- A failed frame pays by its failure, and any other frame by its own surplus.
  by_cases h : FailedFrame evm
  · exact Or.inl h
  · exact Or.inr ⟨h, fun herr => ⟨herr, le_rfl⟩⟩

/-- A frame that pays from one that pays from a third pays from the third. -/
theorem PaysSlots.trans {a b c : Evm fork StateGasMeter} (hab : PaysSlots a b)
    (hbc : PaysSlots b c) : PaysSlots a c := by
  rcases hbc with hc | ⟨hb, hbc⟩
  · exact Or.inl hc
  · rcases hab with hb' | ⟨ha, hab⟩
    -- The middle frame cannot both fail and not fail.
    · exact absurd hb' hb
    -- Without an error, the surpluses chain from the first frame to the last.
    · refine Or.inr ⟨ha, fun herr => ?_⟩
      obtain ⟨hberr, hle⟩ := hab herr
      obtain ⟨hcerr, hle'⟩ := hbc hberr
      exact ⟨hcerr, hle.trans hle'⟩

/-- An exceptional halt fails, so it pays for its slots from every frame. -/
theorem paysSlots_exceptionalHalt (a evm : Evm fork StateGasMeter) (error : EvmError) :
    PaysSlots a (exceptionalHalt evm error) := by
  -- The halt stops with an error, and its meter has rolled back to the baseline.
  refine Or.inl ⟨rfl, by simp [exceptionalHalt], Or.inr ⟨rfl, rfl⟩⟩

/-- A frame pays from a running frame when it keeps its error and its surplus does not drop. -/
theorem PaysSlots.of_le {a b : Evm fork StateGasMeter} (running : a.running = true)
    (herr : b.error = a.error) (hle : slotSurplus a ≤ slotSurplus b) : PaysSlots a b := by
  -- A running frame has not failed, and its error passes on to the later frame.
  refine Or.inr ⟨fun hf => by simp [hf.1] at running, fun hnone => ⟨herr.trans hnone, hle⟩⟩

/-- A message pays for its slots, from the state and the meter it starts with.

The message gives the stuck slots, from its transaction and its address.

The substate is not read: it gives the definition the form of a relation of messages. -/
def MessagePays (message : Message fork) (state : TransactionState) (_substate : Substate)
    (meter : StateGasMeter) (ended : Evm fork StateGasMeter) : Prop :=
  -- The frame that ends it keeps the starting reservoir and the committed spill of the meter.
  ended.gas.grant = meter.grant ∧ ended.gas.committed = meter.committed ∧
    -- Its net state gas is at least the floor plus the state gas of a new slot per slot it adds.
    --
    -- The floor is the least of the net state gas of the meter and that of the meter rolled back.
    min meter.stateGasUsed meter.restore.stateGasUsed +
        STORAGE_SET_STATE_GAS *
          ((((nonceOrCodeFreshSlots ended.state).card : Int) -
              (stuckFreshSlots fork message.txEnv message.currentTarget ended.state).card) -
            (((nonceOrCodeFreshSlots state).card : Int) -
              (stuckFreshSlots fork message.txEnv message.currentTarget state).card)) ≤
      ended.gas.stateGasUsed

/-- Before Hegotá, a message pays for all the fresh slots of the accounts with a nonce or code. -/
theorem messagePays_iff_of_lt_hegota (hfork : fork < .hegota) {message : Message fork}
    {state : TransactionState} {substate : Substate} {meter : StateGasMeter}
    {ended : Evm fork StateGasMeter} :
    MessagePays message state substate meter ended ↔
      ended.gas.grant = meter.grant ∧ ended.gas.committed = meter.committed ∧
        min meter.stateGasUsed meter.restore.stateGasUsed +
            STORAGE_SET_STATE_GAS *
              (((nonceOrCodeFreshSlots ended.state).card : Int) -
                (nonceOrCodeFreshSlots state).card) ≤
          ended.gas.stateGasUsed := by
  unfold MessagePays
  simp only [stuckFreshSlots_of_lt_hegota hfork, Finset.card_empty, Int.natCast_zero, Int.sub_zero]

/-- A meter at the start of a message has a floor of zero. -/
theorem min_stateGasUsed_start (gas reservoir : Nat) :
    min (StateGasMeter.start gas reservoir).stateGasUsed
      (StateGasMeter.start gas reservoir).restore.stateGasUsed = 0 := by
  -- Both meters hold their whole reservoir, with no spill and nothing committed.
  simp [StateGasMeter.start, StateGasMeter.restore, StateGasMeter.stateGasUsed]

end EthLib.Execution.Evm
