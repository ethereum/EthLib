module

public import EthLib.Execution.Proofs.Blocks.StorageInvariant
public import EthLib.Execution.Proofs.Blocks.SystemCall.BeaconRoots
public import EthLib.Execution.Proofs.Evm.Logic.MeterFrame

/-!
# Proofs: the beacon roots contract of EIP-4788 keeps its two rings in every reachable state

The contract writes timestamps and roots only to its first 16382 slots, so every other slot stays 0.

Calls that run this code keep that bound, including calls in frame transactions at Hegotá.

The chain must start with this code and storage that meets the bound.

Each block must satisfy the code collision hypotheses, including those for indicators from Hegotá.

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
  noDelegate := fun _ => delegatedAddress_CODE

/-- The frame of a call that runs the code, from the system address or not, with enough gas. -/
private theorem hoare_frame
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
    -- Over the steps that are monotone in gas, the run from the first byte ends in a frame `z`.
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
      exact absurd this.symm codeHyp_CODE.hash_ne
  -- A pure frame halts at the first opcode, CALLER.
  cases hpure : message.txEnv.pure
  case true =>
    exact Triple.consequence (impure_stuck (by evm_code [CODE, CODE_NUMBER])
      (by evm_code [CODE, CODE_NUMBER]) (ofByte_of_decode (op := .caller) rfl (Fork.frontier_le _))
      hpure rfl) (fun _ h => h) fun _ h => .inr h
  by_cases hcaller : message.caller = SYSTEM_ADDRESS
  · cases hstatic : message.isStatic
    · -- A call from the system address writes the timestamp and root slots.
      refine Triple.consequence (specG_set hfork hcaller hstatic hpure hacc hg) (fun _ h => h)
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
    exact Triple.consequence (specG_reads hfork hcaller (by omega) hpure) (fun _ h => h)
      fun _ h => .inl ⟨h.1, goodAt_of_readsAs good h.2⟩

/-- From Shapella, each call under any lawful gas meter keeps both rings. -/
theorem framesKeepCode_of_shapella_le {Meter : Type} [GasMeter Meter] [LawfulGasMeter Meter]
    (hfork : .shapella ≤ fork) :
    FramesKeepCode BEACON_ROOTS_ADDRESS CODE fork Meter TwoRing := by
  intro bound runChild _ message state substate meter after within hat hcode _ _ good _ hrun herr
  exact runFrame_of_hoareG_of_gasMonoCode (B := 50000 * storageGasScale fork)
    (Q := GoodAt BEACON_ROOTS_ADDRESS CODE TwoRing) within gasMonoCode_CODE hcode
    (fun _ hg => hoare_frame hfork good hat hg) hrun herr

/-- From Shapella to before Hegotá, each call that runs the code keeps the two rings. -/
theorem framesKeepCode {Meter : Type} [GasMeter Meter] [LawfulGasMeter Meter]
    (hfork : .shapella ≤ fork) (early : fork < .hegota) :
    FramesKeepCode BEACON_ROOTS_ADDRESS CODE fork Meter TwoRing :=
  -- Keep the named arguments for callers of the result before Hegotá.
  have _ := early
  framesKeepCode_of_shapella_le hfork

/-- From Cancun, both rings hold along the chain, including blocks with frame transactions. -/
theorem twoRing_of_reaches_of_apart {chain chain' : BlockChain}
    {allowed : BlockChain → (fork : Fork) → Block fork Transactions.Transaction → Prop}
    -- The chain reaches its final state through blocks that meet the given conditions.
    (reaches : chain.Reaches allowed chain')
    -- Each block runs at Cancun or later.
    (hforks : ∀ c f b, allowed c f b → .dencun ≤ f)
    -- No block outputs or sets another code with the hash of the contract code.
    (apart : ∀ c f b, allowed c f b → BlockApart CODE c b)
    -- From Hegotá, no delegation indicator of EIP-7851 collides with the contract code.
    (indicators : ∀ c f b, allowed c f b → .hegota ≤ f → IndicatorsApartFrom CODE)
    -- The contract starts with its code and both rings.
    (start : GoodAt BEACON_ROOTS_ADDRESS CODE TwoRing
      (.ofBlock { preState := chain.state, accountWrites := ∅, storageWrites := ∅,
                  codeWrites := ∅, storageClears := ∅ })) :
    -- The contract still holds its code and both rings.
    GoodAt BEACON_ROOTS_ADDRESS CODE TwoRing
      (.ofBlock { preState := chain'.state, accountWrites := ∅, storageWrites := ∅,
                  codeWrites := ∅, storageClears := ∅ }) :=
  reaches.goodAt codeHyp_CODE hforks
    (fun c f b h _ => framesKeepCode_of_shapella_le (Nat.le_trans (by decide) (hforks c f b h)))
    (fun _ _ _ _ hg => framesKeepCode_of_shapella_le (Nat.le_trans (by decide) hg))
    (fun _ _ _ _ hh _ => framesKeepCode_of_shapella_le (Nat.le_trans (by decide) hh))
    apart indicators start

/-- From Cancun to before Hegotá, the two rings hold in every state that a chain reaches.

The chain must start where the contract holds its code and its storage meets the two-ring property.

No block on the way may output or set a code that collides with the code of the contract. -/
theorem twoRing_of_reaches {chain chain' : BlockChain}
    -- The chain reaches `chain'` by blocks from Cancun to before Hegotá, apart from the code.
    (reaches : chain.Reaches (fun chain fork block => .dencun ≤ fork ∧ fork < .hegota ∧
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
  twoRing_of_reaches_of_apart reaches (fun _ _ _ h => h.1) (fun _ _ _ h => h.2.2)
    (fun _ _ _ h hg => absurd h.2.1 (Nat.not_lt.mpr hg)) start

end EthLib.Execution.Blocks.BeaconRoots
