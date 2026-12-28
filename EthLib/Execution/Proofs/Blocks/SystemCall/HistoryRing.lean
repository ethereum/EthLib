module

public import EthLib.Execution.Proofs.Blocks.StorageInvariant
public import EthLib.Execution.Proofs.Blocks.SystemCall.HistoryStorage
public import EthLib.Execution.Proofs.Evm.Logic.MeterFrame

/-!
# Proofs: the history storage contract of EIP-2935 keeps its ring in every reachable state

The contract keeps the hashes in its first 8191 slots, so every other slot reads 0.

Calls that run this code keep that bound, including calls in frame transactions at Hegotá.

The chain must start with this code and storage that meets the bound.

Each block must satisfy the code collision hypotheses, including those for indicators from Hegotá.

Source: [EIP-2935][eip-2935-contract].

[eip-2935-contract]: https://eips.ethereum.org/EIPS/eip-2935#block-hash-history-contract
-/

@[expose] public section

namespace EthLib.Execution.Blocks.HistoryStorage

open EthLib.Base (Address Bytes32 Fork U256)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.Logic
open EthLib.Execution.State (BlockState State TransactionState)
open EthLib.Execution.Blocks.SystemContract

/-- Every slot of the storage at or above 8191 reads 0. -/
def Ring (storage : Bytes32 → U256) : Prop :=
  ∀ slot : U256, HISTORY_SERVE_WINDOW ≤ slot.toNat → storage (U256.toBeBytes slot) = 0

/-- The empty storage is a ring. -/
theorem ring_empty : Ring fun _ => 0 := fun _ _ => rfl

variable {fork : Fork}

/-- The write of a call from the system address keeps the ring. -/
theorem goodAt_of_writesStorage {S tx : TransactionState} {number : Nat} {word : U256}
    (h : GoodAt HISTORY_STORAGE_ADDRESS CODE Ring S)
    (writes : WritesStorage HISTORY_STORAGE_ADDRESS
      (fun s => if s = setKey number then word else storageOf S HISTORY_STORAGE_ADDRESS s) S tx) :
    GoodAt HISTORY_STORAGE_ADDRESS CODE Ring tx := by
  obtain ⟨⟨hhash, hcode⟩, hring⟩ := h
  obtain ⟨hstore, -, hacc, hcodes⟩ := writes
  refine ⟨⟨by simp only [TransactionState.getAccount, hacc]; exact hhash,
    (hcodes _).trans hcode⟩, fun slot hslot => ?_⟩
  -- The written slot is below 8191.
  have hne : slot ≠ setKey number := fun e => by
    have := toNat_setKey_lt number
    rw [← e] at this
    omega
  have := hstore slot
  simp only [storageOf, hne, ↓reduceIte] at this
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
    -- The contract holds its code and its storage is a ring.
    (good : GoodAt HISTORY_STORAGE_ADDRESS CODE Ring state)
    -- The frame runs at the address of the contract, with gas `g`.
    (hat : message.currentTarget = HISTORY_STORAGE_ADDRESS) {g : Nat}
    -- The gas is at least 30,000 times the storage gas factor of the fork.
    (hg : 30000 * storageGasScale fork ≤ g) :
    -- From the start of the code, the steps from gas-monotone frames reach a frame `z`.
    HoareG fork (At CODE message 0 [] .empty g state substate .empty) fun z =>
      -- The frame `z` has stopped with the code and the ring kept, or `z` is stuck.
      (z.running = false ∧ GoodAt HISTORY_STORAGE_ADDRESS CODE Ring z.state) ∨ Stuck z := by
  have hscale := one_le_storageGasScale fork
  -- The account of the contract exists, since it holds code.
  have hacc : (state.getAccountOptional message.currentTarget).isSome = true := by
    rw [hat]
    cases h : state.getAccountOptional HISTORY_STORAGE_ADDRESS with
    | some _ => rfl
    | none =>
      have := good.1.1
      simp [TransactionState.getAccount, h, State.EMPTY_ACCOUNT] at this
      exact absurd this.symm hyp.hash_ne
  -- A pure frame halts at the first opcode, CALLER.
  cases hpure : message.txEnv.pure
  case true =>
    exact Triple.consequence (impure_stuck (by evm_code [CODE, CODE_NUMBER])
      (by evm_code [CODE, CODE_NUMBER]) (ofByte_of_decode (op := .caller) rfl (Fork.frontier_le _))
      hpure rfl) (fun _ h => h) fun _ h => .inr h
  by_cases hbound : message.blockEnv.number < 2 ^ 256
  · by_cases hcaller : message.caller = SYSTEM_ADDRESS
    · cases hstatic : message.isStatic
      · -- A call from the system address writes the slot of the parent number.
        refine Triple.consequence (specG_set hfork hcaller hstatic hpure hacc hbound hg)
          (fun _ h => h)
          fun _ h => .inl ⟨h.1, goodAt_of_writesStorage good (hat ▸ h.2.2.2)⟩
      · -- A static call from the system address is stuck at SSTORE.
        evm_stepG [CODE, CODE_NUMBER]
        evm_stepG [CODE, CODE_NUMBER]
        evm_stepG [CODE, CODE_NUMBER]
        rw [hcaller, equal_SYSTEM_ADDRESS_self]
        iterate 10 evm_stepG [CODE, CODE_NUMBER]
        exact Triple.consequence (sstore_stuck (by evm_code [CODE, CODE_NUMBER])
          (by evm_code [CODE, CODE_NUMBER]) (.inl hstatic)) (fun _ h => h) fun _ h => .inr h
    · -- Any other call only reads.
      exact Triple.consequence (specG_reads hfork hcaller hbound (by omega) hpure) (fun _ h => h)
        fun _ h => .inl ⟨h.1, goodAt_of_readsAs good h.2⟩
  · -- A block number that does not fit a word makes NUMBER fail.
    have hbig : 2 ^ 256 ≤ message.blockEnv.number := Nat.le_of_not_lt hbound
    have stuck : ∀ {pc : Nat} {stack : List U256} {g' : Nat}, (hlt : pc < CODE.size) →
        CODE[pc] = 0x43 →
        HoareG fork (At CODE message pc stack .empty g' state substate .empty) fun z =>
          (z.running = false ∧ GoodAt HISTORY_STORAGE_ADDRESS CODE Ring z.state) ∨ Stuck z :=
      fun hlt hbyte => Triple.consequence (number_stuck hlt hbyte hbig) (fun _ h => h)
        fun _ h => .inr h
    by_cases hcaller : message.caller = SYSTEM_ADDRESS
    · -- A call from the system address reads the number before it writes.
      evm_stepG [CODE, CODE_NUMBER]
      evm_stepG [CODE, CODE_NUMBER]
      evm_stepG [CODE, CODE_NUMBER]
      rw [hcaller, equal_SYSTEM_ADDRESS_self]
      iterate 7 evm_stepG [CODE, CODE_NUMBER]
      exact stuck (by evm_code [CODE, CODE_NUMBER]) (by evm_code [CODE, CODE_NUMBER])
    · have hc := equal_SYSTEM_ADDRESS_of_ne hcaller
      iterate 9 evm_stepG [CODE, CODE_NUMBER]
      by_cases hs : sub (BitVec.ofNat 256 message.calldata.size) 32#256 = 0
      · -- An input of 32 bytes reads the number.
        iterate 4 evm_stepG [CODE, CODE_NUMBER]
        exact stuck (by evm_code [CODE, CODE_NUMBER]) (by evm_code [CODE, CODE_NUMBER])
      · -- Any other input reverts first.
        evm_stepG [CODE, CODE_NUMBER]
        exact Triple.consequence (get_revertG hfork (by simp) (by omega)) (fun _ h => h)
          fun _ h => .inl ⟨h.1, goodAt_of_readsAs good h.2.1⟩

/-- The code of the contract meets what the proofs ask of it. -/
theorem codeHyp_CODE : CodeHyp CODE where
  -- The two hashes differ in their first byte, which the kernel computes.
  hash_ne h := by
    have := congrArg (fun v : Vector UInt8 32 => v[0]) h
    revert this
    decide +kernel
  noDelegate := fun _ => delegatedAddress_CODE

/-- From Shapella, each call under any lawful gas meter keeps the ring. -/
theorem framesKeepCode_of_shapella_le {Meter : Type} [GasMeter Meter] [LawfulGasMeter Meter]
    (hfork : .shapella ≤ fork) :
    FramesKeepCode HISTORY_STORAGE_ADDRESS CODE fork Meter Ring := by
  intro bound runChild _ message state substate meter after within hat hcode _ _ good _ hrun herr
  exact runFrame_of_hoareG_of_gasMonoCode (B := 30000 * storageGasScale fork)
    (Q := GoodAt HISTORY_STORAGE_ADDRESS CODE Ring) within gasMonoCode_CODE hcode
    (fun _ hg => hoare_frame codeHyp_CODE hfork good hat hg) hrun herr

/-- From Shapella to before Hegotá, each call that runs the code keeps the ring. -/
theorem framesKeepCode {Meter : Type} [GasMeter Meter] [LawfulGasMeter Meter]
    (hyp : CodeHyp CODE) (hfork : .shapella ≤ fork) (early : fork < .hegota) :
    FramesKeepCode HISTORY_STORAGE_ADDRESS CODE fork Meter Ring :=
  -- Keep the named arguments for callers of the result before Hegotá.
  have _ := hyp
  have _ := early
  framesKeepCode_of_shapella_le hfork

/-- From Cancun, the ring holds along the chain, including blocks with frame transactions. -/
theorem ring_of_reaches_of_apart {chain chain' : BlockChain}
    {allowed : BlockChain → (fork : Fork) → Block fork Transactions.Transaction → Prop}
    -- The chain reaches its final state through blocks that meet the given conditions.
    (reaches : chain.Reaches allowed chain')
    -- Each block runs at Cancun or later.
    (hforks : ∀ c f b, allowed c f b → .dencun ≤ f)
    -- No block outputs or sets another code with the hash of the contract code.
    (apart : ∀ c f b, allowed c f b → BlockApart CODE c b)
    -- From Hegotá, no delegation indicator of EIP-7851 collides with the contract code.
    (indicators : ∀ c f b, allowed c f b → .hegota ≤ f → IndicatorsApartFrom CODE)
    -- The contract starts with its code and the ring.
    (start : GoodAt HISTORY_STORAGE_ADDRESS CODE Ring
      (.ofBlock { preState := chain.state, accountWrites := ∅, storageWrites := ∅,
                  codeWrites := ∅, storageClears := ∅ })) :
    -- The contract still holds its code and the ring.
    GoodAt HISTORY_STORAGE_ADDRESS CODE Ring
      (.ofBlock { preState := chain'.state, accountWrites := ∅, storageWrites := ∅,
                  codeWrites := ∅, storageClears := ∅ }) :=
  reaches.goodAt codeHyp_CODE hforks
    (fun c f b h _ => framesKeepCode_of_shapella_le (Nat.le_trans (by decide) (hforks c f b h)))
    (fun _ _ _ _ hg => framesKeepCode_of_shapella_le (Nat.le_trans (by decide) hg))
    (fun _ _ _ _ hh _ => framesKeepCode_of_shapella_le (Nat.le_trans (by decide) hh))
    apart indicators start

/-- From Cancun to before Hegotá, the ring holds in every state that a chain reaches.

The chain must start where the contract holds its code and its storage meets the ring.

No block on the way may output or set a code that collides with the code of the contract. -/
theorem ring_of_reaches {chain chain' : BlockChain}
    -- The chain reaches `chain'` by blocks from Cancun to before Hegotá, apart from the code.
    (reaches : chain.Reaches (fun chain fork block => .dencun ≤ fork ∧ fork < .hegota ∧
      BlockApart CODE chain block) chain')
    -- In the state of `chain`, with no writes, the contract holds its code and meets the ring.
    (start : GoodAt HISTORY_STORAGE_ADDRESS CODE Ring
      (.ofBlock
        { preState := chain.state
          accountWrites := ∅
          storageWrites := ∅
          codeWrites := ∅
          storageClears := ∅ })) :
    -- In the state of `chain'`, with no writes, the contract holds its code and meets the ring.
    GoodAt HISTORY_STORAGE_ADDRESS CODE Ring
      (.ofBlock
        { preState := chain'.state
          accountWrites := ∅
          storageWrites := ∅
          codeWrites := ∅
          storageClears := ∅ }) :=
  ring_of_reaches_of_apart reaches (fun _ _ _ h => h.1) (fun _ _ _ h => h.2.2)
    (fun _ _ _ h hg => absurd h.2.1 (Nat.not_lt.mpr hg)) start

end EthLib.Execution.Blocks.HistoryStorage
