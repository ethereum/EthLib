module

public import EthLib.Execution.Proofs.Blocks.StorageInvariant
public import EthLib.Execution.Proofs.Blocks.SystemCall.BeaconRoots
public import EthLib.Execution.Proofs.Evm.Logic.MeterFrame

/-!
# Proofs: the beacon roots contract of EIP-4788 keeps its two rings in every reachable state

The contract writes timestamps and roots only to its first 16382 slots, so every other slot stays 0.

Each call that runs its code keeps that, whoever calls it and whatever its gas.

So every state that a chain reaches from Cancun onward keeps it.

Source: [EIP-4788][eip-4788-contract].

[eip-4788-contract]: https://eips.ethereum.org/EIPS/eip-4788#beacon-roots-contract
-/

@[expose] public section

namespace EthLib.Execution.Blocks.BeaconRoots

open EthLib.Base (Address Bytes32 Fork U256)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.Logic
open EthLib.Execution.State (BlockState State TransactionState)
open EthLib.Execution.Blocks.SystemContract

/-- Every slot of the storage at or above `2 * 8191` reads 0. -/
def TwoRing (storage : Bytes32 → U256) : Prop :=
  ∀ slot : U256, HISTORY_BUFFER_LENGTH + HISTORY_BUFFER_LENGTH ≤ slot.toNat →
    storage (U256.toBeBytes slot) = 0

/-- The empty storage meets the two-ring property. -/
theorem twoRing_empty : TwoRing fun _ => 0 := fun _ _ => rfl

variable {fork : Fork}

/-- The write of a call from the system address keeps the two-ring property. -/
theorem goodAt_of_writesStorage {S tx : TransactionState} {t : U256} {input : ByteArray}
    (h : GoodAt BEACON_ROOTS_ADDRESS CODE TwoRing S)
    (writes : WritesStorage BEACON_ROOTS_ADDRESS
      (setRoot t input (storageOf S BEACON_ROOTS_ADDRESS)) S tx) :
    GoodAt BEACON_ROOTS_ADDRESS CODE TwoRing tx := by
  obtain ⟨⟨hhash, hcode⟩, hring⟩ := h
  obtain ⟨hstore, -, hacc, hcodes⟩ := writes
  refine ⟨⟨by simp only [TransactionState.getAccount, hacc]; exact hhash,
    (hcodes _).trans hcode⟩, fun slot hslot => ?_⟩
  -- Both written slots are below `2 * 8191`.
  have hts : slot ≠ timestampSlot t := fun e => by
    have := toNat_timestampSlot_lt t
    rw [← e] at this
    omega
  have hrt : slot ≠ rootSlot t := fun e => by
    have := toNat_rootSlot_lt t
    rw [← e] at this
    omega
  have := hstore slot
  simp only [storageOf, setRoot, hts, hrt, ↓reduceIte] at this
  rw [this]
  exact hring slot hslot

/-- The code of the contract meets what the proofs ask of it. -/
theorem codeHyp_CODE : CodeHyp CODE where
  -- The two hashes differ in their first byte, which the kernel computes.
  hash_ne h := by
    have := congrArg (fun v : Vector UInt8 32 => v[0]) h
    revert this
    decide +kernel
  noDelegate := delegatedAddress_CODE

/-- The frame of a call that runs the code, from the system address or not, with enough gas. -/
private theorem hoare_frame
    -- The fork is Shapella or later.
    (hfork : .shapella ≤ fork)
    -- The message, the state and the substate of the frame.
    {message : Message fork}
    {state : TransactionState} {substate : Substate}
    -- The contract holds its code and its storage meets the invariant.
    {Inv : (Bytes32 → U256) → Prop}
    (good : GoodAt BEACON_ROOTS_ADDRESS CODE Inv state)
    -- A nonstatic call by the system address must preserve the invariant on a write.
    (write : message.caller = SYSTEM_ADDRESS → message.isStatic = false →
      ∀ {tx t input}, WritesStorage BEACON_ROOTS_ADDRESS
        (setRoot t input (storageOf state BEACON_ROOTS_ADDRESS)) state tx →
        GoodAt BEACON_ROOTS_ADDRESS CODE Inv tx)
    -- The frame runs at the address of the contract, with gas `g`.
    (hat : message.currentTarget = BEACON_ROOTS_ADDRESS) {g : Nat}
    -- The gas is at least 50,000 times the storage gas factor of the fork.
    (hg : 50000 * storageGasScale fork ≤ g) :
    -- Over the steps that are monotone in gas, the run from the first byte ends in a frame `z`.
    HoareG fork (At CODE message 0 [] .empty g state substate .empty) fun z =>
      -- The frame `z` has stopped with the code and invariant kept, or `z` is stuck.
      (z.running = false ∧ GoodAt BEACON_ROOTS_ADDRESS CODE Inv z.state) ∨ Stuck z := by
  have hscale := one_le_storageGasScale fork
  -- The account of the contract exists, since it holds code.
  have hacc : (state.getAccountOptional message.currentTarget).isSome = true := by
    rw [hat]
    cases h : state.getAccountOptional BEACON_ROOTS_ADDRESS with
    | some _ => rfl
    | none =>
      have := good.1.1
      simp [TransactionState.getAccount, h, State.EMPTY_ACCOUNT] at this
      exact absurd this.symm codeHyp_CODE.hash_ne
  by_cases hcaller : message.caller = SYSTEM_ADDRESS
  · cases hstatic : message.isStatic
    · -- A call from the system address writes the timestamp and root slots.
      refine Triple.consequence (specG_set hfork hcaller hstatic hacc hg) (fun _ h => h)
        fun _ h => .inl ⟨h.1, write hcaller hstatic (hat ▸ h.2.2.2)⟩
    · -- A static call from the system address is stuck at the first SSTORE.
      evm_stepG [CODE, CODE_NUMBER]
      evm_stepG [CODE, CODE_NUMBER]
      evm_stepG [CODE, CODE_NUMBER]
      rw [hcaller, equal_SYSTEM_ADDRESS_self]
      iterate 8 evm_stepG [CODE, CODE_NUMBER]
      exact Triple.consequence (sstore_stuck (by evm_code [CODE, CODE_NUMBER])
        (by evm_code [CODE, CODE_NUMBER]) (.inl hstatic)) (fun _ h => h) fun _ h => .inr h
  · -- Any other call only reads.
    exact Triple.consequence (specG_reads hfork hcaller (by omega)) (fun _ h => h)
      fun _ h => .inl ⟨h.1, goodAt_of_readsAs good h.2⟩

/-- Calls whose writes preserve the invariant keep it under any lawful meter. -/
private theorem frames_of_writes
    -- The meter, invariant and condition on reached frames.
    {Meter : Type} [GasMeter Meter] [LawfulGasMeter Meter]
    {Inv : (Bytes32 → U256) → Prop} {P : Evm fork Meter → Prop}
    -- The code can use PUSH0.
    (hfork : .shapella ≤ fork)
    -- A write from a frame that meets the condition keeps the invariant.
    (write : ∀ e, P e → e.message.currentTarget = BEACON_ROOTS_ADDRESS →
      GoodAt BEACON_ROOTS_ADDRESS CODE Inv e.state →
      e.message.caller = SYSTEM_ADDRESS → e.message.isStatic = false →
      ∀ {tx t input}, WritesStorage BEACON_ROOTS_ADDRESS
        (setRoot t input (storageOf e.state BEACON_ROOTS_ADDRESS)) e.state tx →
        GoodAt BEACON_ROOTS_ADDRESS CODE Inv tx) :
    -- Each call that runs the code keeps the invariant.
    FramesKeepCodeOn BEACON_ROOTS_ADDRESS CODE fork Meter Inv P := by
  intro bound runChild _ message state substate meter after within hat hcode _ _ good all hrun herr
  refine (runFrame_of_hoareG (B := 50000 * storageGasScale fork)
    (Q := fun t _ _ => GoodAt BEACON_ROOTS_ADDRESS CODE Inv t)
    within supportedCode_CODE hcode ?_ hrun herr).2
  intro g hg
  refine Triple.consequence (hoare_frame hfork good
    (write _ (all _ (.here _)) hat good) hat hg) (fun _ h => h) ?_
  rintro z (⟨stopped, kept⟩ | stuck)
  · exact .inl ⟨stopped, fun _ => kept⟩
  · exact .inr stuck

/-- From Shapella, each call that runs the code keeps the two rings, under any lawful gas meter. -/
theorem framesKeepCode {Meter : Type} [GasMeter Meter] [LawfulGasMeter Meter]
    (hfork : .shapella ≤ fork) :
    FramesKeepCode BEACON_ROOTS_ADDRESS CODE fork Meter TwoRing :=
  frames_of_writes hfork fun _ _ _ good _ _ => goodAt_of_writesStorage good

/-- The frame cannot take the nonstatic write path at the beacon roots address. -/
def NoSystemWrite {Meter : Type} (e : Evm fork Meter) : Prop :=
  e.message.currentTarget = BEACON_ROOTS_ADDRESS →
    e.message.caller = SYSTEM_ADDRESS → e.message.isStatic ≠ false

/-- From Shapella, calls whose frames skip the system write path keep every storage invariant. -/
theorem framesKeepCode_of_noSystemWrite {Meter : Type} [GasMeter Meter] [LawfulGasMeter Meter]
    {Inv : (Bytes32 → U256) → Prop} {P : Evm fork Meter → Prop}
    -- The code can use PUSH0.
    (hfork : .shapella ≤ fork)
    -- No frame that meets the condition takes the write path.
    (noSystemWrite : ∀ e, P e → NoSystemWrite e) :
    FramesKeepCodeOn BEACON_ROOTS_ADDRESS CODE fork Meter Inv P :=
  frames_of_writes hfork fun e he hat _ caller static =>
    (noSystemWrite e he hat caller static).elim

/-- From Cancun onward, the two rings hold in every state that a chain reaches.

The chain must start where the contract holds its code and its storage meets the two-ring property.

No block on the way may output or set a code that collides with the code of the contract. -/
theorem twoRing_of_reaches {chain chain' : BlockChain}
    -- The chain reaches `chain'` by blocks from Cancun onward that keep apart from the code.
    (reaches : chain.Reaches (fun chain fork block => .dencun ≤ fork ∧
      BlockApart CODE chain block) chain')
    -- In the state of `chain`, with no writes, the contract holds its code and meets the property.
    (start : GoodAt BEACON_ROOTS_ADDRESS CODE TwoRing
      (.ofBlock
        { preState := chain.state
          accountWrites := ∅
          storageWrites := ∅
          codeWrites := ∅
          storageClears := ∅ })) :
    -- In the state of `chain'`, with no writes, the contract holds its code and meets the property.
    GoodAt BEACON_ROOTS_ADDRESS CODE TwoRing
      (.ofBlock
        { preState := chain'.state
          accountWrites := ∅
          storageWrites := ∅
          codeWrites := ∅
          storageClears := ∅ }) :=
  reaches.goodAt codeHyp_CODE (fun _ _ _ h => h.1)
    (fun _ _ _ h _ => framesKeepCode (Nat.le_trans (by decide) h.1))
    (fun _ _ _ h _ => framesKeepCode (Nat.le_trans (by decide) h.1))
    (fun _ _ _ h => h.2) start

end EthLib.Execution.Blocks.BeaconRoots
