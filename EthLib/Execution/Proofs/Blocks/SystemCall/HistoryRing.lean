module

public import EthLib.Execution.Proofs.Blocks.StorageInvariant
public import EthLib.Execution.Proofs.Blocks.SystemCall.HistoryStorage
public import EthLib.Execution.Proofs.Evm.Logic.MeterFrame

/-!
# Proofs: the history storage contract of EIP-2935 keeps its ring in every reachable state

The contract keeps the hashes in its first 8191 slots, so every other slot reads 0.

Each call that runs its code keeps that, whoever calls it and whatever its gas.

So every state that a chain reaches from Cancun onward keeps it.

The chain must start where the contract holds its code and its storage meets the ring.

No block on the way may output or set another code with the Keccak-256 hash of the code.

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
    -- The contract holds its code and its storage meets the invariant.
    {Inv : (Bytes32 → U256) → Prop}
    (good : GoodAt HISTORY_STORAGE_ADDRESS CODE Inv state)
    -- A nonstatic call by the system address must preserve the invariant on a write.
    (write : message.caller = SYSTEM_ADDRESS → message.isStatic = false →
      ∀ {tx number word}, WritesStorage HISTORY_STORAGE_ADDRESS
        (fun s => if s = setKey number then word else storageOf state HISTORY_STORAGE_ADDRESS s)
        state tx → GoodAt HISTORY_STORAGE_ADDRESS CODE Inv tx)
    -- The frame runs at the address of the contract, with gas `g`.
    (hat : message.currentTarget = HISTORY_STORAGE_ADDRESS) {g : Nat}
    -- The gas is at least 30,000 times the storage gas factor of the fork.
    (hg : 30000 * storageGasScale fork ≤ g) :
    -- From the start of the code, the steps from gas-monotone frames reach a frame `z`.
    HoareG fork (At CODE message 0 [] .empty g state substate .empty) fun z =>
      -- The frame `z` has stopped with the code and invariant kept, or `z` is stuck.
      (z.running = false ∧ GoodAt HISTORY_STORAGE_ADDRESS CODE Inv z.state) ∨ Stuck z := by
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
  by_cases hbound : message.blockEnv.number < 2 ^ 256
  · by_cases hcaller : message.caller = SYSTEM_ADDRESS
    · cases hstatic : message.isStatic
      · -- A call from the system address writes the slot of the parent number.
        refine Triple.consequence (specG_set hfork hcaller hstatic hacc hbound hg) (fun _ h => h)
          fun _ h => .inl ⟨h.1, write hcaller hstatic (hat ▸ h.2.2.2)⟩
      · -- A static call from the system address is stuck at SSTORE.
        evm_stepG [CODE, CODE_NUMBER]
        evm_stepG [CODE, CODE_NUMBER]
        evm_stepG [CODE, CODE_NUMBER]
        rw [hcaller, equal_SYSTEM_ADDRESS_self]
        iterate 10 evm_stepG [CODE, CODE_NUMBER]
        exact Triple.consequence (sstore_stuck (by evm_code [CODE, CODE_NUMBER])
          (by evm_code [CODE, CODE_NUMBER]) (.inl hstatic)) (fun _ h => h) fun _ h => .inr h
    · -- Any other call only reads.
      exact Triple.consequence (specG_reads hfork hcaller hbound (by omega)) (fun _ h => h)
        fun _ h => .inl ⟨h.1, goodAt_of_readsAs good h.2⟩
  · -- A block number that does not fit a word makes NUMBER fail.
    have hbig : 2 ^ 256 ≤ message.blockEnv.number := Nat.le_of_not_lt hbound
    have stuck : ∀ {pc : Nat} {stack : List U256} {g' : Nat}, (hlt : pc < CODE.size) →
        CODE[pc] = 0x43 →
        HoareG fork (At CODE message pc stack .empty g' state substate .empty) fun z =>
          (z.running = false ∧ GoodAt HISTORY_STORAGE_ADDRESS CODE Inv z.state) ∨ Stuck z :=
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
  noDelegate := delegatedAddress_CODE

/-- An invariant holds through calls whose writes preserve it under the frame predicate. -/
private theorem frames_of_writes
    -- The gas meter, the storage invariant and the predicate on the frames of the run.
    {Meter : Type} [GasMeter Meter] [LawfulGasMeter Meter]
    {Inv : (Bytes32 → U256) → Prop} {P : Evm fork Meter → Prop}
    -- The code hash differs from the empty code hash, and the code names no delegate.
    (hyp : CodeHyp CODE)
    -- The code uses PUSH0.
    (hfork : .shapella ≤ fork)
    -- A write from a frame that meets the predicate keeps the invariant.
    (write : ∀ e, P e → e.message.currentTarget = HISTORY_STORAGE_ADDRESS →
      GoodAt HISTORY_STORAGE_ADDRESS CODE Inv e.state →
      e.message.caller = SYSTEM_ADDRESS → e.message.isStatic = false →
      ∀ {tx number word}, WritesStorage HISTORY_STORAGE_ADDRESS
        (fun s => if s = setKey number then word else storageOf e.state HISTORY_STORAGE_ADDRESS s)
        e.state tx → GoodAt HISTORY_STORAGE_ADDRESS CODE Inv tx) :
    -- A call that runs the code keeps the invariant.
    FramesKeepCodeOn HISTORY_STORAGE_ADDRESS CODE fork Meter Inv P := by
  intro bound runChild _ message state substate meter after within hat hcode _ _ good all hrun herr
  refine (runFrame_of_hoareG (B := 30000 * storageGasScale fork)
    (Q := fun t _ _ => GoodAt HISTORY_STORAGE_ADDRESS CODE Inv t)
    within supportedCode_CODE hcode ?_ hrun herr).2
  intro g hg
  refine Triple.consequence (hoare_frame hyp hfork good
    (write _ (all _ (.here _)) hat good) hat hg) (fun _ h => h) ?_
  rintro z (⟨stopped, kept⟩ | stuck)
  · exact .inl ⟨stopped, fun _ => kept⟩
  · exact .inr stuck

/-- From Shapella, each call that runs the code keeps the ring, under any lawful gas meter. -/
theorem framesKeepCode {Meter : Type} [GasMeter Meter] [LawfulGasMeter Meter]
    (hyp : CodeHyp CODE) (hfork : .shapella ≤ fork) :
    FramesKeepCode HISTORY_STORAGE_ADDRESS CODE fork Meter Ring :=
  frames_of_writes hyp hfork fun _ _ _ good _ _ => goodAt_of_writesStorage good

/-- The frame cannot take the nonstatic write path at the history address. -/
def NoSystemWrite {Meter : Type} (e : Evm fork Meter) : Prop :=
  e.message.currentTarget = HISTORY_STORAGE_ADDRESS →
    e.message.caller = SYSTEM_ADDRESS → e.message.isStatic ≠ false

/-- Without a privileged write, the code preserves any invariant of its storage. -/
theorem framesKeepCode_of_noSystemWrite {Meter : Type} [GasMeter Meter] [LawfulGasMeter Meter]
    {Inv : (Bytes32 → U256) → Prop} {P : Evm fork Meter → Prop}
    (hfork : .shapella ≤ fork) (noSystemWrite : ∀ e, P e → NoSystemWrite e) :
    FramesKeepCodeOn HISTORY_STORAGE_ADDRESS CODE fork Meter Inv P :=
  frames_of_writes codeHyp_CODE hfork fun e he hat _ caller static =>
    (noSystemWrite e he hat caller static).elim

/-- From Cancun onward, the ring holds in every state that a chain reaches.

The chain must start where the contract holds its code and its storage meets the ring.

No block on the way may output or set a code that collides with the code of the contract. -/
theorem ring_of_reaches {chain chain' : BlockChain}
    -- The chain reaches `chain'` by blocks from Cancun onward that keep apart from the code.
    (reaches : chain.Reaches (fun chain fork block => .dencun ≤ fork ∧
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
  reaches.goodAt codeHyp_CODE (fun _ _ _ h => h.1)
    (fun _ _ _ h _ => framesKeepCode codeHyp_CODE (Nat.le_trans (by decide) h.1))
    (fun _ _ _ h _ => framesKeepCode codeHyp_CODE (Nat.le_trans (by decide) h.1))
    (fun _ _ _ h => h.2) start

end EthLib.Execution.Blocks.HistoryStorage
