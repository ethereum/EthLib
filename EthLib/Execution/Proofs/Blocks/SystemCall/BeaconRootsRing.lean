module

public import EthLib.Execution.Proofs.Blocks.StorageInvariant
public import EthLib.Execution.Proofs.Blocks.SystemCall.BeaconRoots
public import EthLib.Execution.Proofs.Evm.Logic.MeterFrame

/-!
# Proofs: the beacon roots contract of EIP-4788 keeps its two rings in every reachable state

The contract keeps timestamps and roots in its first 16382 slots, so every other slot reads 0.

Each call that runs its code keeps that, whoever calls it and whatever its gas.

So every state that a chain reaches from Cancun onward keeps it.

The chain must start where the contract holds its code and its storage meets the two-ring property.

No block on the way may output or set another code with the Keccak-256 hash of the code.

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

/-- A state that reads as a state where the contract keeps its two rings keeps them too. -/
theorem goodAt_of_readsAs {tx S : TransactionState}
    (h : GoodAt BEACON_ROOTS_ADDRESS CODE TwoRing S) (reads : TransactionState.ReadsAs tx S) :
    GoodAt BEACON_ROOTS_ADDRESS CODE TwoRing tx :=
  h.of_keepsAt (.of_eq (by simp only [TransactionState.getAccount,
      (reads.1 BEACON_ROOTS_ADDRESS List.not_mem_nil).1])
    reads.2 (funext (reads.1 BEACON_ROOTS_ADDRESS List.not_mem_nil).2.1))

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
  -- Both written slots are strictly below `2 * 8191`.
  have hts : slot ≠ timestampSlot t := fun e => by
    have hlt : (timestampSlot t).toNat < HISTORY_BUFFER_LENGTH := by
      simp only [timestampSlot, HISTORY_BUFFER_LENGTH, BitVec.toNat_ofNat]
      omega
    rw [e] at hslot
    omega
  have hrt : slot ≠ rootSlot t := fun e => by
    have hlt : (rootSlot t).toNat < HISTORY_BUFFER_LENGTH + HISTORY_BUFFER_LENGTH := by
      simp only [rootSlot, HISTORY_BUFFER_LENGTH, BitVec.toNat_ofNat]
      omega
    rw [e] at hslot
    omega
  have := hstore slot
  simp only [storageOf, setRoot, hts, hrt, ↓reduceIte] at this
  rw [this]
  exact hring slot hslot

/-- The frame of a call that runs the code, from the system address or not, at any gas. -/
private theorem hoare_frame
    -- The hash of the code is not that of the empty code, and the code names no delegate.
    (hyp : CodeHyp CODE)
    -- The fork is Shapella or later.
    (hfork : .shapella ≤ fork)
    -- The message, the state and the substate of the frame.
    {message : Message fork}
    {state : TransactionState} {substate : Substate}
    -- The contract holds its code and its storage meets the two-ring property.
    (good : GoodAt BEACON_ROOTS_ADDRESS CODE TwoRing state)
    -- The frame runs at the address of the contract, with gas `g`.
    (hat : message.currentTarget = BEACON_ROOTS_ADDRESS) {g : Nat}
    -- The gas is at least 50,000 times the storage gas factor of the fork.
    (hg : 50000 * storageGasScale fork ≤ g) :
    -- From the start of the code, the steps from gas-monotone frames reach a frame `z`.
    HoareG fork (At CODE message 0 [] .empty g state substate .empty) fun z =>
      -- The frame `z` has stopped with the code and the two rings kept, or `z` is stuck.
      (z.running = false ∧ GoodAt BEACON_ROOTS_ADDRESS CODE TwoRing z.state) ∨ Stuck z := by
  have hscale := one_le_storageGasScale fork
  -- The account of the contract exists, since it holds code.
  have hacc : (state.getAccountOptional message.currentTarget).isSome = true := by
    rw [hat]
    cases h : state.getAccountOptional BEACON_ROOTS_ADDRESS with
    | some _ => rfl
    | none =>
      have := good.1.1
      simp [TransactionState.getAccount, h, State.EMPTY_ACCOUNT] at this
      exact absurd this.symm hyp.hash_ne
  by_cases hcaller : message.caller = SYSTEM_ADDRESS
  · cases hstatic : message.isStatic
    · -- A call from the system address writes the timestamp and root slots.
      refine Triple.consequence (specG_set hfork hcaller hstatic hacc hg) (fun _ h => h)
        fun _ h => .inl ⟨h.1, goodAt_of_writesStorage good (hat ▸ h.2.2.2)⟩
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

/-- The code of the contract meets what the proofs ask of it. -/
theorem codeHyp_CODE : CodeHyp CODE where
  -- The two hashes differ in their first byte, which the kernel computes.
  hash_ne h := by
    have := congrArg (fun v : Vector UInt8 32 => v[0]) h
    revert this
    decide +kernel
  noDelegate := delegatedAddress_CODE

/-- From Shapella, each call that runs the code keeps the two rings, under any lawful gas meter. -/
theorem framesKeepCode {Meter : Type} [GasMeter Meter] [LawfulGasMeter Meter]
    (hyp : CodeHyp CODE) (hfork : .shapella ≤ fork) :
    FramesKeepCode BEACON_ROOTS_ADDRESS CODE fork Meter TwoRing := by
  intro bound runChild _ message state substate meter after within hat hcode _ _ good _ hrun herr
  refine (runFrame_of_hoareG (B := 50000 * storageGasScale fork)
    (Q := fun t _ _ => GoodAt BEACON_ROOTS_ADDRESS CODE TwoRing t)
    within supportedCode_CODE hcode ?_ hrun herr).2
  intro g hg
  refine Triple.consequence (hoare_frame hyp hfork good hat hg) (fun _ h => h) ?_
  rintro z (⟨stopped, kept⟩ | stuck)
  · exact .inl ⟨stopped, fun _ => kept⟩
  · exact .inr stuck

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
    (fun _ _ _ h _ => framesKeepCode codeHyp_CODE (Nat.le_trans (by decide) h.1))
    (fun _ _ _ h _ => framesKeepCode codeHyp_CODE (Nat.le_trans (by decide) h.1))
    (fun _ _ _ h => h.2) start

end EthLib.Execution.Blocks.BeaconRoots
