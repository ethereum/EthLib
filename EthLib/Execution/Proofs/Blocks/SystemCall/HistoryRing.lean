module

public import EthLib.Execution.Proofs.Blocks.StorageInvariant
public import EthLib.Execution.Proofs.Blocks.SystemCall.HistoryStorage
public import EthLib.Execution.Proofs.Evm.Logic.LessGas

/-!
# Proofs: the history storage contract of EIP-2935 keeps its ring in every reachable state

The contract keeps the hashes in its first 8191 slots, so every other slot reads 0.

Each call that runs its code keeps that, whoever calls it and whatever its gas.

So every state that a chain reaches from Cancun to BPO5 keeps it.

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

/-- A state that reads as a state where the contract keeps its ring keeps it too. -/
theorem goodAt_of_readsAs {tx S : TransactionState}
    (h : GoodAt HISTORY_STORAGE_ADDRESS CODE Ring S) (reads : TransactionState.ReadsAs tx S) :
    GoodAt HISTORY_STORAGE_ADDRESS CODE Ring tx :=
  h.of_keepsAt (.of_eq (by simp only [TransactionState.getAccount,
      (reads.1 HISTORY_STORAGE_ADDRESS List.not_mem_nil).1])
    reads.2 (funext (reads.1 HISTORY_STORAGE_ADDRESS List.not_mem_nil).2.1))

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

/-- In a pure frame, an opcode that the pure context does not admit is stuck.

It halts with an error at every fork and with any gas. -/
private theorem impure_stuck {code : ByteArray} {pc : Nat} {byte : UInt8} {op : Op}
    {message : Message fork} {stack : List U256} {memory : ByteArray} {gas : Nat}
    {state : TransactionState} {substate : Substate} {returnData : ByteArray}
    (hlt : pc < code.size) (hbyte : code[pc] = byte) (decoded : Op.ofByte fork byte = some op)
    (hpure : message.txEnv.pure = true) (hadmitted : op.pureAdmitted = false) :
    HoareG fork (At code message pc stack memory gas state substate returnData) Stuck := by
  refine Triple.of_imp fun evm hat => ⟨hat.2.2.2.2.2.2.2.1, ?_⟩
  obtain ⟨hcode, -, hm, hpc, -⟩ := hat
  rintro k low rfl
  have hc : low.code = code := hcode
  have hp : low.pc = pc := hpc
  have hpl : low.message.txEnv.pure = true := by
    rw [show low.message = message from hm]
    exact hpure
  subst hc hp
  have hdec : Op.ofByte fork low.code[low.pc] = some op := by rw [hbyte]; exact decoded
  refine .inl ⟨.impureInstruction low.code[low.pc], ?_⟩
  simp only [step, stepWith, hlt, ↓reduceDIte, hdec, hpl, hadmitted, Bool.not_false,
    Bool.and_self, ite_true]
  rfl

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
        evm_stepG [CODE, CODE_NUMBER]
        evm_stepG [CODE, CODE_NUMBER]
        evm_stepG [CODE, CODE_NUMBER]
        evm_stepG [CODE, CODE_NUMBER]
        evm_stepG [CODE, CODE_NUMBER]
        evm_stepG [CODE, CODE_NUMBER]
        evm_stepG [CODE, CODE_NUMBER]
        evm_stepG [CODE, CODE_NUMBER]
        evm_stepG [CODE, CODE_NUMBER]
        evm_stepG [CODE, CODE_NUMBER]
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
      evm_stepG [CODE, CODE_NUMBER]
      evm_stepG [CODE, CODE_NUMBER]
      evm_stepG [CODE, CODE_NUMBER]
      evm_stepG [CODE, CODE_NUMBER]
      evm_stepG [CODE, CODE_NUMBER]
      evm_stepG [CODE, CODE_NUMBER]
      evm_stepG [CODE, CODE_NUMBER]
      exact stuck (by evm_code [CODE, CODE_NUMBER]) (by evm_code [CODE, CODE_NUMBER])
    · have hc := equal_SYSTEM_ADDRESS_of_ne hcaller
      evm_stepG [CODE, CODE_NUMBER]
      evm_stepG [CODE, CODE_NUMBER]
      evm_stepG [CODE, CODE_NUMBER]
      evm_stepG [CODE, CODE_NUMBER]
      evm_stepG [CODE, CODE_NUMBER]
      evm_stepG [CODE, CODE_NUMBER]
      evm_stepG [CODE, CODE_NUMBER]
      evm_stepG [CODE, CODE_NUMBER]
      evm_stepG [CODE, CODE_NUMBER]
      by_cases hs : sub (BitVec.ofNat 256 message.calldata.size) 32#256 = 0
      · -- An input of 32 bytes reads the number.
        evm_stepG [CODE, CODE_NUMBER]
        evm_stepG [CODE, CODE_NUMBER]
        evm_stepG [CODE, CODE_NUMBER]
        evm_stepG [CODE, CODE_NUMBER]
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

/-- From Shapella, each call that runs the code keeps the ring, with one counter of gas. -/
theorem framesKeepCode (hyp : CodeHyp CODE) (hfork : .shapella ≤ fork) :
    FramesKeepCode HISTORY_STORAGE_ADDRESS CODE fork Nat Ring := by
  intro bound runChild _ message state substate meter after within hat hcode _ _ good _ hrun herr
  have start : At CODE message 0 [] .empty meter state substate .empty
      (startFrame message state substate meter) := by
    refine ⟨hcode, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    rw [← hcode]
    rfl
  exact low_of_halts_or_stuck (B := 30000 * storageGasScale fork)
    (fun _ hg => hoare_frame hyp hfork good hat hg) start within hrun herr

/-- From Cancun to BPO5, the ring holds in every state that a chain reaches.

The chain must start where the contract holds its code and its storage meets the ring.

No block on the way may output or set a code that collides with the code of the contract. -/
theorem ring_of_reaches {chain chain' : BlockChain}
    -- The chain reaches `chain'` by blocks from Cancun to BPO5 that keep apart from the code.
    (reaches : chain.Reaches (fun chain fork block => .dencun ≤ fork ∧ fork < .glamsterdam ∧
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
    (fun _ _ _ h hg => absurd h.2.1 (Nat.not_lt.mpr hg))
    (fun _ _ _ h hg _ => absurd (Nat.lt_of_lt_of_le h.2.1 (by decide)) (Nat.not_lt.mpr hg))
    (fun _ _ _ h => h.2.2)
    (fun _ _ _ h hg => absurd (Nat.lt_of_lt_of_le h.2.1 (by decide)) (Nat.not_lt.mpr hg)) start

end EthLib.Execution.Blocks.HistoryStorage
