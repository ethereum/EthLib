module

public import EthLib.Execution.Proofs.Blocks.SystemCall.Contract
public import EthLib.Execution.Proofs.Blocks.Unfold
public import EthLib.Execution.Proofs.Evm.Logic.GasMonoCode

/-!
# Proofs: the beacon roots contract of EIP-4788 does what its EIP describes

The contract keeps one root per timestamp modulo 8191, in two rings of 8191 storage slots.

Each operation of the EIP is a function here.

A theorem runs the code and shows that it computes that function.

The code is the 97 bytes of [EIP-4788][eip-4788-bytecode], which its deployment installs.

Source: [EIP-4788][eip-4788-contract].

[eip-4788-bytecode]: https://eips.ethereum.org/EIPS/eip-4788#bytecode
[eip-4788-contract]: https://eips.ethereum.org/EIPS/eip-4788#beacon-roots-contract
-/

@[expose] public section

namespace EthLib.Execution.Blocks.BeaconRoots

open EthLib.Base (Fork U256 Address)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.Logic
open EthLib.Execution.State (TransactionState)
open EthLib.Execution.Blocks.SystemContract
open GasCosts

/-! ## The contract -/

/-- The number of roots that the contract keeps, 8191.

It is `HISTORY_BUFFER_LENGTH` of the specification of [EIP-4788][eip-4788].

[eip-4788]: https://eips.ethereum.org/EIPS/eip-4788#specification -/
def HISTORY_BUFFER_LENGTH : Nat := 8191

/-- The code of the contract as one number: its 97 bytes, the first byte highest.

The [deployment][eip-4788] input is 9 bytes of constructor, then these bytes.

Here they come in three runs of 40, 40 and 17 bytes.

[eip-4788]: https://eips.ethereum.org/EIPS/eip-4788#deployment -/
def CODE_NUMBER : Nat :=
  0x3373fffffffffffffffffffffffffffffffffffffffe14604d57602036146024575f5ffd5b5f3580 * 256 ^ 57 +
  0x1560495762001fff810690815414603c575f5ffd5b62001fff01545f5260205ff35b5f5ffd5b6200 * 256 ^ 17 +
  0x1fff42064281555f359062001fff015500

/-- The code of the beacon roots contract, 97 bytes, the bytecode of [EIP-4788][eip-4788].

[eip-4788]: https://eips.ethereum.org/EIPS/eip-4788#bytecode -/
def CODE : ByteArray := NatCode.ofNat CODE_NUMBER 97

/-- The opcode scan skips PUSH data and finds only instructions supported by both meters. -/
theorem supportedCode_CODE : SupportedCode CODE = true := by
  decide +kernel

/-- The opcode scan skips PUSH data and finds only opcodes monotone in gas. -/
theorem gasMonoCode_CODE : GasMonoCode CODE = true := by
  decide +kernel

/-- The slot of the timestamp `t`: `t` modulo 8191. -/
def timestampSlot (t : U256) : U256 := BitVec.ofNat 256 (t.toNat % HISTORY_BUFFER_LENGTH)

/-- The slot of the root of the timestamp `t`: 8191 above the slot of `t`. -/
def rootSlot (t : U256) : U256 :=
  BitVec.ofNat 256 (t.toNat % HISTORY_BUFFER_LENGTH + HISTORY_BUFFER_LENGTH)

/-- The storage after a root is set at the timestamp `t` with the input `input`, from `read`.

The slot of `t` holds `t`, and the slot of its root holds the word of the input.

Every other slot keeps its word. -/
def setRoot (t : U256) (input : ByteArray) (read : U256 → U256) (slot : U256) : U256 :=
  if slot = timestampSlot t then t
  else if slot = rootSlot t then inputWord input
  else read slot

/-- The root that a call gets for the input `input`, from the storage `read`, or none to revert.

The input must be 32 bytes, and its word `t`, read big-endian, must not be 0.

The slot of `t` must still hold `t`, and the root is then the word 8191 slots above. -/
def getRoot (read : U256 → U256) (input : ByteArray) : Option U256 :=
  if input.size = 32 ∧ inputWord input ≠ 0 ∧
      read (timestampSlot (inputWord input)) = inputWord input then
    some (read (rootSlot (inputWord input)))
  else none

/-! ## Slots -/

/-- The slot of a timestamp is below 8191. -/
theorem toNat_timestampSlot_lt (t : U256) : (timestampSlot t).toNat < HISTORY_BUFFER_LENGTH := by
  simp only [timestampSlot, HISTORY_BUFFER_LENGTH, BitVec.toNat_ofNat]
  omega

/-- The slot of the root of a timestamp is below `2 * 8191`. -/
theorem toNat_rootSlot_lt (t : U256) :
    (rootSlot t).toNat < HISTORY_BUFFER_LENGTH + HISTORY_BUFFER_LENGTH := by
  simp only [rootSlot, HISTORY_BUFFER_LENGTH, BitVec.toNat_ofNat]
  omega

/-- MOD by 8191 gives the slot of a timestamp. -/
theorem mod_eq_timestampSlot (t : U256) : mod t 8191#256 = timestampSlot t := by
  simp [mod, timestampSlot, HISTORY_BUFFER_LENGTH]

/-- ADD of 8191 to the slot of a timestamp gives the slot of its root. -/
theorem add_timestampSlot (t : U256) : add 8191#256 (timestampSlot t) = rootSlot t := by
  apply BitVec.eq_of_toNat_eq
  simp only [add, timestampSlot, rootSlot, HISTORY_BUFFER_LENGTH, BitVec.toNat_add,
    BitVec.toNat_ofNat]
  omega

/-- The slot of a timestamp is not the slot of the root of any timestamp. -/
theorem timestampSlot_ne_rootSlot' (s t : U256) : timestampSlot s ≠ rootSlot t := by
  intro h
  have := congrArg BitVec.toNat h
  simp only [timestampSlot, rootSlot, HISTORY_BUFFER_LENGTH, BitVec.toNat_ofNat] at this
  omega

/-- The slot of a timestamp is not the slot of its root. -/
theorem timestampSlot_ne_rootSlot (t : U256) : timestampSlot t ≠ rootSlot t :=
  timestampSlot_ne_rootSlot' t t

/-! ## A call that sets a root -/

variable {fork : Fork} {message : Message fork} {gas : Nat} {state : TransactionState}
  {substate : Substate} {returnData : ByteArray}

/-- From byte 87, the code writes the word of the input 8191 slots above `idx`, then stops. -/
private theorem set_tailG
    -- The fork is Shapella or later.
    (hfork : .shapella ≤ fork)
    -- The frame is not static.
    (hstatic : message.isStatic = false)
    -- The account of the contract exists.
    (hacc : (state.getAccountOptional message.currentTarget).isSome = true)
    -- The frame has at least 25,000 gas, five times that from Glamsterdam.
    (hgas : 25000 * storageGasScale fork ≤ gas)
    -- The slot on the stack.
    (idx : U256) :
    -- Over gas-monotone steps, the run from byte 87, with `idx` alone on the stack, stops as below.
    SpecG fork (At CODE message 87 [idx] .empty gas state substate returnData) fun evm =>
      -- The frame stops with no error.
      evm.error = none ∧
      -- The output is empty.
      evm.output = .empty ∧
      -- The slot 8191 above `idx` of the contract holds the word of the input.
      evm.state.getStorage message.currentTarget (U256.toBeBytes (add 8191#256 idx)) =
        inputWord message.calldata ∧
      -- Every other slot of every account keeps its word.
      (∀ other slot, other ≠ message.currentTarget ∨ slot ≠ U256.toBeBytes (add 8191#256 idx) →
        evm.state.getStorage other slot = state.getStorage other slot) ∧
      -- The accounts stay.
      (∀ other, evm.state.getAccountOptional other = state.getAccountOptional other) ∧
      -- The codes stay.
      (∀ codeHash, evm.state.getCode codeHash = state.getCode codeHash) ∧
      evm.state.pendingCode = state.pendingCode := by
  have hscale := one_le_storageGasScale fork
  iterate 5 evm_stepG [CODE, CODE_NUMBER]
  -- In a frame transaction, the write also records its frame, which the rest of the run ignores.
  obtain ⟨s', hs', ho', -, ha', hc', -, hp', h'⟩ := sstore_of_accountG_frame (code := CODE)
    (pc := 95)
    (gas := gas - 14) (rest := []) (key := add 8191#256 idx) (new := loadWord message.calldata 0 32)
    (Nat.le_trans (by decide) hfork) (by evm_code [CODE, CODE_NUMBER])
    (by evm_code [CODE, CODE_NUMBER]) hstatic rfl (by simp only [CALL_STIPEND]; omega)
    (Nat.le_trans (sstoreTotalCost_le (Nat.le_trans (by decide) hfork) _ _ _ _)
      (by omega)) hacc
  refine Triple.seq h' (Triple.exists_pre fun _ =>
    Triple.pure_pre fun _ => Triple.pure_pre fun _ => ?_)
  refine SpecG.consequence (stopG (by evm_code [CODE, CODE_NUMBER])
    (by evm_code [CODE, CODE_NUMBER])) (fun _ h => h) ?_
  rintro evm ⟨-, herr, hout, -, hst, -⟩
  exact ⟨by simpa using herr, hout, by rw [hst, hs']; rfl, fun o k h => by rw [hst, ho' o k h],
    fun o => by rw [hst, ha'], fun c => by rw [hst, hc'], by rw [hst, hp']⟩

/-- A call from the system address sets a root, and keeps the pending code hashes. -/
private theorem specG_set_pending
    -- The fork is Shapella or later, the fork that adds PUSH0.
    (hfork : .shapella ≤ fork)
    -- The caller is the system address.
    (hcaller : message.caller = SYSTEM_ADDRESS)
    -- The frame may change the state.
    (hstatic : message.isStatic = false)
    -- The frame is not pure: a proof frame halts on CALLER, by EIP-8141.
    (hpure : message.txEnv.pure = false)
    -- The account of the contract exists.
    (hacc : (state.getAccountOptional message.currentTarget).isSome = true)
    -- The conservative one-counter budget is 50,000 gas before Glamsterdam and 250,000 from it.
    (hgas : 50000 * storageGasScale fork ≤ gas) :
    -- Over the steps that are monotone in gas, the frame from the first byte stops as below.
    SpecG fork (At CODE message 0 [] .empty gas state substate returnData) fun evm =>
      -- The frame stops with no error.
      evm.error = none ∧
      -- It has no output.
      evm.output = .empty ∧
      -- The contract holds the storage after the timestamp and the input are set; the rest stays.
      WritesStorage message.currentTarget
        (setRoot message.blockEnv.timestamp message.calldata
          (storageOf state message.currentTarget))
        state evm.state ∧
      evm.state.pendingCode = state.pendingCode := by
  have hscale := one_le_storageGasScale fork
  evm_stepG [CODE, CODE_NUMBER]
  evm_stepG [CODE, CODE_NUMBER]
  evm_stepG [CODE, CODE_NUMBER]
  rw [hcaller, equal_SYSTEM_ADDRESS_self]
  iterate 8 evm_stepG [CODE, CODE_NUMBER]
  have hberlin : Fork.berlin ≤ fork := Nat.le_trans (by decide) hfork
  -- In a frame transaction, the write also records its frame, which the rest of the run ignores.
  obtain ⟨s1, hs1, ho1, -, ha1, hc1, -, hp1, h1⟩ := sstore_of_accountG_frame (code := CODE)
    (pc := 86) (gas := gas - 37) (rest := [mod message.blockEnv.timestamp 8191#256])
    (key := mod message.blockEnv.timestamp 8191#256) (new := message.blockEnv.timestamp)
    hberlin (by evm_code [CODE, CODE_NUMBER]) (by evm_code [CODE, CODE_NUMBER]) hstatic rfl
    (by simp only [CALL_STIPEND]; omega)
    (Nat.le_trans (sstoreTotalCost_le hberlin _ _ _ _)
      (by omega)) hacc
  refine Triple.seq h1 (Triple.exists_pre fun _ =>
    Triple.pure_pre fun _ => Triple.pure_pre fun _ => ?_)
  refine SpecG.consequence (set_tailG hfork hstatic (by rw [ha1]; exact hacc)
    (Nat.le_trans (by omega)
      (Nat.sub_le_sub_left (sstoreTotalCost_le hberlin _ _ _ _) _)) _) (fun _ h => h) ?_
  rintro evm ⟨herr, hout, hs2, ho2, ha2, hc2, hp2⟩
  rw [mod_eq_timestampSlot] at hs1 ho1 hs2 ho2
  rw [add_timestampSlot] at hs2 ho2
  refine ⟨herr, hout, show WritesStorage _ _ _ _ from ⟨fun slot => ?_,
    fun o k h => by rw [ho2 o k (.inl h), ho1 o k (.inl h)], fun o => by rw [ha2, ha1],
    fun c => by rw [hc2, hc1]⟩, by rw [hp2, hp1]⟩
  unfold storageOf setRoot
  by_cases h1 : slot = timestampSlot message.blockEnv.timestamp
  · subst h1
    simp only [eq_self, ite_true]
    rw [ho2 _ _ (.inr fun e => timestampSlot_ne_rootSlot _ (U256.toBeBytes_inj e)), hs1]
  · simp only [h1, ite_false]
    by_cases h2 : slot = rootSlot message.blockEnv.timestamp
    · subst h2
      simp only [eq_self, ite_true]
      exact hs2
    · simp only [h2, ite_false]
      rw [ho2 _ _ (.inr fun e => h2 (U256.toBeBytes_inj e)),
        ho1 _ _ (.inr fun e => h1 (U256.toBeBytes_inj e))]

/-- A call from the system address sets a root, over steps that are monotone in gas. -/
theorem specG_set
    -- The fork is Shapella or later, the fork that adds PUSH0.
    (hfork : .shapella ≤ fork)
    -- The caller is the system address.
    (hcaller : message.caller = SYSTEM_ADDRESS)
    -- The frame may change the state.
    (hstatic : message.isStatic = false)
    -- The frame is not pure: a proof frame halts on CALLER, by EIP-8141.
    (hpure : message.txEnv.pure = false)
    -- The account of the contract exists.
    (hacc : (state.getAccountOptional message.currentTarget).isSome = true)
    -- The conservative one-counter budget is 50,000 gas before Glamsterdam and 250,000 from it.
    (hgas : 50000 * storageGasScale fork ≤ gas) :
    -- Over the steps that are monotone in gas, the frame from the first byte stops as below.
    SpecG fork (At CODE message 0 [] .empty gas state substate returnData) fun evm =>
      -- The frame stops with no error.
      evm.error = none ∧
      -- It has no output.
      evm.output = .empty ∧
      -- The contract holds the storage after the timestamp and the input are set; the rest stays.
      WritesStorage message.currentTarget
        (setRoot message.blockEnv.timestamp message.calldata
          (storageOf state message.currentTarget))
        state evm.state :=
  SpecG.consequence (specG_set_pending hfork hcaller hstatic hpure hacc hgas) (fun _ h => h)
    fun _ ⟨herr, hout, hw, _⟩ => ⟨herr, hout, hw⟩

/-- A call from the system address sets a root, as EIP-4788 describes. -/
theorem spec_set
    -- The fork is Shapella or later, the fork that adds PUSH0.
    (hfork : .shapella ≤ fork)
    -- The caller is the system address.
    (hcaller : message.caller = SYSTEM_ADDRESS)
    -- The frame may change the state.
    (hstatic : message.isStatic = false)
    -- The frame is not pure: a proof frame halts on CALLER, by EIP-8141.
    (hpure : message.txEnv.pure = false)
    -- The account of the contract exists.
    (hacc : (state.getAccountOptional message.currentTarget).isSome = true)
    -- The conservative one-counter budget is 50,000 gas before Glamsterdam and 250,000 from it.
    (hgas : 50000 * storageGasScale fork ≤ gas) :
    -- From Glamsterdam, this one-counter frame is a model for the proof, not the meter of EIP-8037.
    Spec fork (At CODE message 0 [] .empty gas state substate returnData) fun evm =>
      -- The frame stops with no error.
      evm.error = none ∧
      -- It has no output.
      evm.output = .empty ∧
      -- The contract holds the storage after the timestamp and the input are set; the rest stays.
      WritesStorage message.currentTarget
        (setRoot message.blockEnv.timestamp message.calldata
          (storageOf state message.currentTarget))
        state evm.state :=
  (specG_set hfork hcaller hstatic hpure hacc hgas).toSpec

/-! ## A call that gets a root -/

/-- PUSH0, PUSH0 and REVERT, at byte 33, 57 or 74, revert with no output. -/
private theorem get_revertG {pc : Nat} {stack : List U256} (hfork : .shapella ≤ fork)
    (hpc : pc = 33 ∨ pc = 57 ∨ pc = 74) (hstack : stack.length ≤ 4) (hgas : 10 ≤ gas) :
    SpecG fork (At CODE message pc stack .empty gas state substate returnData)
      (Answer state none) := by
  rcases hpc with rfl | rfl | rfl <;>
  · exact revertEmptyG hfork (by evm_code [CODE, CODE_NUMBER]) (by evm_code [CODE, CODE_NUMBER])
      (by evm_code [CODE, CODE_NUMBER]) (by evm_code [CODE, CODE_NUMBER])
      (by simp only [STACK_LIMIT]; omega) (by omega)

/-- From byte 60, the code reads the slot 8191 above `idx` and returns its word. -/
private theorem get_returnG {idx : U256} (hfork : .shapella ≤ fork)
    (hgas : 2200 ≤ gas) (hpure : message.txEnv.pure = false) :
    SpecG fork (At CODE message 60 [idx] .empty gas state substate returnData)
      (Answer state (some (state.getStorage message.currentTarget
        (U256.toBeBytes (add 8191#256 idx))))) := by
  evm_stepG [CODE, CODE_NUMBER]
  evm_stepG [CODE, CODE_NUMBER]
  evm_stepG [CODE, CODE_NUMBER]
  refine SpecG.seq (sloadG (Nat.le_trans (by decide) hfork) (by evm_code [CODE, CODE_NUMBER])
    (by evm_code [CODE, CODE_NUMBER]) rfl (Nat.le_trans (sloadPrice_le _) (by omega)) hpure) ?_
  refine SpecG.consequence (returnWordG hfork (by evm_code [CODE, CODE_NUMBER])
    (by evm_code [CODE, CODE_NUMBER]) (by evm_code [CODE, CODE_NUMBER])
    (by evm_code [CODE, CODE_NUMBER]) (by evm_code [CODE, CODE_NUMBER])
    (by evm_code [CODE, CODE_NUMBER]) (by evm_code [CODE, CODE_NUMBER])
    (Nat.le_trans (by omega) (Nat.sub_le_sub_left (sloadPrice_le _) _))) (fun _ h => h) ?_
  exact fun evm h => h.of_readsAs ((TransactionState.ReadsAs.refl _).recordStorageRead _ _)

/-- From byte 53, the code returns the root when the word `v` of the slot is the timestamp `t`.

It reverts otherwise. -/
private theorem get_compareG {v t idx : U256} (hfork : .shapella ≤ fork)
    (hgas : 2300 ≤ gas) (hpure : message.txEnv.pure = false) :
    SpecG fork (At CODE message 53 [v, t, idx] .empty gas state substate returnData)
      (Answer state (if v = t then some (state.getStorage message.currentTarget
        (U256.toBeBytes (add 8191#256 idx))) else none)) := by
  evm_stepG [CODE, CODE_NUMBER]
  evm_stepG [CODE, CODE_NUMBER]
  by_cases h : v = t
  · have hc : equal v t ≠ 0 := by simp [equal, h]
    evm_stepG [CODE, CODE_NUMBER]
    simp only [h, ite_true]
    exact get_returnG hfork (by omega) hpure
  · have hc : equal v t = 0 := by simp [equal, h]
    evm_stepG [CODE, CODE_NUMBER]
    simp only [h, ite_false]
    exact get_revertG hfork (by decide) (by simp) (by omega)

/-- From byte 36, the code reads the word `t` of the input, and reverts when it is 0.

It then compares the word in the slot of `t` with `t`, and returns the root of `t` when equal.

It reverts otherwise. -/
private theorem get_lookupG
    -- The fork is Shanghai or later, and the frame has at least 5000 gas.
    (hfork : .shapella ≤ fork) (hgas : 5000 ≤ gas)
    -- The frame is not pure: a proof frame halts on CALLER, by EIP-8141.
    (hpure : message.txEnv.pure = false) :
    -- From byte 36, the run ends with the answer below on the state `state`.
    SpecG fork (At CODE message 36 [] .empty gas state substate returnData)
      -- It is none for a zero `t`, the root of `t` on a match, and none otherwise.
      (Answer state (if inputWord message.calldata = 0 then none
        else if storageOf state message.currentTarget (timestampSlot (inputWord message.calldata)) =
          inputWord message.calldata then
          some (storageOf state message.currentTarget (rootSlot (inputWord message.calldata)))
        else none)) := by
  iterate 6 evm_stepG [CODE, CODE_NUMBER]
  by_cases h : inputWord message.calldata = 0
  · have h' : loadWord message.calldata 0 32 = 0 := h
    have hc : isZero (loadWord message.calldata 0 32) ≠ 0 := by simp [isZero, h']
    evm_stepG [CODE, CODE_NUMBER]
    evm_stepG [CODE, CODE_NUMBER]
    simp only [h, ite_true]
    exact get_revertG hfork (by decide) (by simp) (by omega)
  · have h' : loadWord message.calldata 0 32 ≠ 0 := h
    have hc : isZero (loadWord message.calldata 0 32) = 0 := by
      rw [isZero, ite_eq_right_iff]
      exact fun e => absurd e h'
    iterate 6 evm_stepG [CODE, CODE_NUMBER]
    refine SpecG.seq (sloadG (code := CODE) (pc := 52) (gas := gas - 42)
      (key := mod (loadWord message.calldata 0 32) 8191#256)
      (rest := [loadWord message.calldata 0 32, mod (loadWord message.calldata 0 32) 8191#256])
      (Nat.le_trans (by decide) hfork)
      (by evm_code [CODE, CODE_NUMBER]) (by evm_code [CODE, CODE_NUMBER]) rfl
      (Nat.le_trans (sloadPrice_le _) (by omega)) hpure) ?_
    refine SpecG.consequence (get_compareG hfork (Nat.le_trans (by omega)
      (Nat.sub_le_sub_left (sloadPrice_le _) _)) hpure) (fun _ h => h) ?_
    intro evm hans
    have hans := hans.of_readsAs ((TransactionState.ReadsAs.refl _).recordStorageRead _ _)
    rw [mod_eq_timestampSlot, add_timestampSlot] at hans
    simp only [h, ite_false]
    exact hans

/-- A call gets no root for an input that is not 32 bytes, and otherwise looks its word up. -/
theorem getRoot_eq (read : U256 → U256) (input : ByteArray) :
    getRoot read input = if input.size = 32 then
      (if inputWord input = 0 then none
        else if read (timestampSlot (inputWord input)) = inputWord input then
          some (read (rootSlot (inputWord input)))
        else none)
    else none := by
  unfold getRoot
  by_cases h1 : input.size = 32 <;> by_cases h2 : inputWord input = 0 <;>
    by_cases h3 : read (timestampSlot (inputWord input)) = inputWord input <;> simp [h1, h2, h3]

/-- A call from an address other than the system address gets a root. -/
theorem specG_get
    -- The fork is Shapella or later.
    (hfork : .shapella ≤ fork)
    -- The caller is not the system address.
    (hcaller : message.caller ≠ SYSTEM_ADDRESS)
    -- The input has fewer than `2^256` bytes.
    (hsize : message.calldata.size < 2 ^ 256)
    -- The frame has at least 5,100 gas.
    (hgas : 5100 ≤ gas)
    -- The frame is not pure: a proof frame halts on CALLER, by EIP-8141.
    (hpure : message.txEnv.pure = false) :
    -- Over the steps that are monotone in gas, the run from byte 0 ends as below.
    SpecG fork (At CODE message 0 [] .empty gas state substate returnData)
      -- It returns the stored root or reverts with no output, and its state reads as at the start.
      (Answer state (getRoot (storageOf state message.currentTarget)
        message.calldata)) := by
  have hc := equal_SYSTEM_ADDRESS_of_ne hcaller
  iterate 9 evm_stepG [CODE, CODE_NUMBER]
  rw [getRoot_eq]
  by_cases h : message.calldata.size = 32
  · have hs : equal (BitVec.ofNat 256 message.calldata.size) 32#256 ≠ 0 := by simp [equal, h]
    evm_stepG [CODE, CODE_NUMBER]
    simp only [h, ite_true]
    exact get_lookupG hfork (by omega) hpure
  · have hs : equal (BitVec.ofNat 256 message.calldata.size) 32#256 = 0 := by
      rw [equal, ite_eq_right_iff]
      intro e
      have := congrArg BitVec.toNat e
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsize] at this
      exact absurd this h
    evm_stepG [CODE, CODE_NUMBER]
    simp only [h, ite_false]
    exact get_revertG hfork (by decide) (by simp) (by omega)

/-- A call from an address other than the system address only reads, whatever its input size. -/
theorem specG_reads
    -- The fork is Shapella or later.
    (hfork : .shapella ≤ fork)
    -- The caller is not the system address.
    (hcaller : message.caller ≠ SYSTEM_ADDRESS)
    -- The frame has at least 5,100 gas.
    (hgas : 5100 ≤ gas)
    -- The frame is not pure: a proof frame halts on CALLER, by EIP-8141.
    (hpure : message.txEnv.pure = false) :
    -- Over the steps that are monotone in gas, the frame from the first byte stops as below.
    SpecG fork (At CODE message 0 [] .empty gas state substate returnData) fun evm =>
      -- Its state reads as at the start.
      TransactionState.ReadsAs evm.state state := by
  have hc := equal_SYSTEM_ADDRESS_of_ne hcaller
  iterate 9 evm_stepG [CODE, CODE_NUMBER]
  by_cases h : equal (BitVec.ofNat 256 message.calldata.size) 32#256 = 0
  · evm_stepG [CODE, CODE_NUMBER]
    exact SpecG.consequence (get_revertG hfork (by decide) (by simp) (by omega))
      (fun _ h => h) fun _ h => h.1
  · evm_stepG [CODE, CODE_NUMBER]
    exact SpecG.consequence (get_lookupG hfork (by omega) hpure)
      (fun _ h => h) fun _ h => h.1

/-- A call from an address other than the system address gets a root, as EIP-4788 describes. -/
theorem spec_get
    -- The fork is Shapella or later.
    (hfork : .shapella ≤ fork)
    -- The caller is not the system address.
    (hcaller : message.caller ≠ SYSTEM_ADDRESS)
    -- It assumes fewer than 2^256 bytes of input, which the size word of the EVM can hold.
    (hsize : message.calldata.size < 2 ^ 256)
    -- The frame has at least 5,100 gas.
    -- The frame is not pure: a proof frame halts on CALLER, by EIP-8141.
    (hgas : 5100 ≤ gas)
    (hpure : message.txEnv.pure = false) :
    -- From Glamsterdam, a run of this one-counter frame with no error carries to the state meter.
    Spec fork (At CODE message 0 [] .empty gas state substate returnData)
      -- It returns the stored root or reverts with no output, and its state reads as at the start.
      (Answer state (getRoot (storageOf state message.currentTarget) message.calldata)) :=
  (specG_get hfork hcaller hsize hgas hpure).toSpec

/-! ## The system call -/

/-- The beacon roots address is not a precompile. -/
theorem addedAt_BEACON_ROOTS_ADDRESS :
    Precompiles.addedAt BEACON_ROOTS_ADDRESS.toU256.toNat = none := by
  rw [BEACON_ROOTS_ADDRESS, EthLib.Base.Address.toNat_toU256_ofNat]
  rfl

/-- The beacon roots address is not a protocol verifier. -/
theorem isProtocolVerifier_BEACON_ROOTS_ADDRESS :
    isProtocolVerifier fork BEACON_ROOTS_ADDRESS = false :=
  isProtocolVerifier_of_mem_SYSTEM_CONTRACTS (contract := BEACON_ROOTS_CONTRACT)
    (by simp [SYSTEM_CONTRACTS])

/-- The code is not a delegation indicator: it has 97 bytes, not 23. -/
theorem delegatedAddress_CODE {fork : EthLib.Base.Fork} : delegatedAddress fork CODE = none := by
  simp [delegatedAddress, isDelegation, isValidDelegation, isEcdsaDisabledDelegation, CODE,
    NatCode.size_ofNat, DELEGATION_SIZE]

/-- From Dencun, a system call to the contract sets a root, with the gas meter of its fork. -/
theorem systemCall_set
    -- The environment and the state of the block.
    {env : BlockEnvironment fork} {block : State.BlockState}
    -- The data of the call: a block passes the root of its parent beacon block, by EIP-4788.
    {data : ByteArray}
    -- The fork is Dencun or later.
    (hfork : .dencun ≤ fork)
    -- The account at the beacon roots address must hold the code of EIP-4788.
    (hcode : (TransactionState.ofBlock block).getAccountCode BEACON_ROOTS_ADDRESS = .ok CODE) :
    -- The call succeeds, whatever its data.
    ∃ out, systemCall env block BEACON_ROOTS_ADDRESS data = .ok out ∧
      -- It ends with no error.
      out.error = none ∧
      -- It has no output.
      out.returnData = .empty ∧
      -- The contract storage gets the timestamp and the first data word as root; the rest stays.
      WritesStorage BEACON_ROOTS_ADDRESS
        (setRoot env.timestamp data (storageOf (.ofBlock block) BEACON_ROOTS_ADDRESS))
        (.ofBlock block) out.postState :=
  systemCall_of_writesStorage (P := fun _ => True) (fun _ => .empty) _
    (Nat.le_trans (by decide) hfork) (fun _ => supportedCode_CODE) hcode
    (by simp [CODE, NatCode.size_ofNat])
    addedAt_BEACON_ROOTS_ADDRESS isProtocolVerifier_BEACON_ROOTS_ADDRESS delegatedAddress_CODE
    trivial
    fun message _ _ hcaller htarget hstatic henv hdata hpure hgas hacc _ => by
      subst henv hdata
      rw [← htarget]
      exact Spec.consequence (SpecG.toSpec (specG_set_pending (Nat.le_trans (by decide) hfork)
        hcaller hstatic hpure (htarget ▸ hacc)
        (by rw [hgas]; have := storageGasScale_le fork; simp only [SYSTEM_TRANSACTION_GAS]; omega)))
        (fun _ h => h) fun _ ⟨herr, hout, hw, hp⟩ => ⟨herr, hout, hw, fun _ => hp⟩

/-- With no beacon roots code, its call fails silently, as [EIP-4788][eip4788] requires.

[eip4788]: https://eips.ethereum.org/EIPS/eip-4788#block-processing -/
theorem startSystemCalls_of_empty
    -- The environment, the body and the parent hash of the block.
    {env : BlockEnvironment fork} {body : BodyState} {parentHash : EthLib.Base.Hash32}
    -- The fork is Dencun or later, with either gas meter.
    (hfork : .dencun ≤ fork)
    -- The account at the beacon roots address has no code.
    (hcode : (TransactionState.ofBlock body.blockState).getAccountCode BEACON_ROOTS_ADDRESS =
        .ok .empty) :
    startSystemCalls env parentHash body = (do
      -- The beacon roots call records its address and changes no block state.
      let mid := { body with
        accessListBuilder := body.accessListBuilder.modifyRecord BEACON_ROOTS_ADDRESS id }
      -- From Pectra, the history storage call follows.
      if .pectra ≤ fork then do
        -- The history storage call runs with the parent hash as its input and gives `out`.
        let out ← systemCall env mid.blockState HISTORY_STORAGE_ADDRESS ⟨parentHash.toArray⟩
        -- The state of `out` joins the body; a failed join gives its state error as an EVM error.
        (mid.joinCall out.postState).mapError EvmError.state
      -- Before Pectra, the start calls end there.
      else pure mid) := by
  simp only [startSystemCalls_unfold, BEACON_ROOTS_CONTRACT,
    HISTORY_STORAGE_CONTRACT, hfork, ↓reduceDIte,
    systemCall_of_empty (Nat.le_trans (by decide) hfork) hcode addedAt_BEACON_ROOTS_ADDRESS
      isProtocolVerifier_BEACON_ROOTS_ADDRESS,
    bind, Except.bind, BodyState.joinCall_recordAccountRead, Except.mapError, pure, Except.pure]
  rfl

/-! ## A trace of writes -/

open EthLib.Execution.State (BlockState)

/-- The storage after the writes of `events` in turn, from the storage `initial`.

Each event is a timestamp and an input, which the system call writes.

No theorem here shows that the rest of a block keeps the storage. -/
def writeTrace (initial : U256 → U256) (events : List (U256 × ByteArray)) : U256 → U256 :=
  events.foldl (fun read event => setRoot event.1 event.2 read) initial

/-- The last event whose timestamp has the slot of the query, or none. -/
private def lastWrite : List (U256 × ByteArray) → U256 → Option (U256 × ByteArray)
  | [], _ => none
  | event :: events, query =>
    match lastWrite events query with
    | some later => some later
    | none => if timestampSlot event.1 = timestampSlot query then some event else none

/-- Two timestamps have the same root slot exactly when they have the same timestamp slot. -/
private theorem rootSlot_eq_iff_timestampSlot_eq (first second : U256) :
    rootSlot first = rootSlot second ↔ timestampSlot first = timestampSlot second := by
  constructor <;> intro h <;> apply BitVec.eq_of_toNat_eq <;> have := congrArg BitVec.toNat h <;>
    simp only [rootSlot, timestampSlot, HISTORY_BUFFER_LENGTH, BitVec.toNat_ofNat] at this ⊢ <;>
    omega

/-- A write changes the timestamp slot of a query only when the two slots agree. -/
private theorem setRoot_timestampSlot (read : U256 → U256) (timestamp query : U256)
    (input : ByteArray) :
    setRoot timestamp input read (timestampSlot query) =
      if timestampSlot timestamp = timestampSlot query then timestamp
      else read (timestampSlot query) := by
  have hdisjoint := timestampSlot_ne_rootSlot' query timestamp
  by_cases h : timestampSlot timestamp = timestampSlot query
  · rw [setRoot, ite_eq_left h.symm, ite_eq_left h]
  · rw [setRoot, ite_eq_right (Ne.symm h), ite_eq_right hdisjoint, ite_eq_right h]

/-- A write changes the root slot of a query only when their timestamp slots agree. -/
private theorem setRoot_rootSlot (read : U256 → U256) (timestamp query : U256)
    (input : ByteArray) :
    setRoot timestamp input read (rootSlot query) =
      if timestampSlot timestamp = timestampSlot query then inputWord input
      else read (rootSlot query) := by
  have hne := (timestampSlot_ne_rootSlot' timestamp query).symm
  by_cases h : timestampSlot timestamp = timestampSlot query
  · have hs : rootSlot query = rootSlot timestamp :=
      (rootSlot_eq_iff_timestampSlot_eq query timestamp).mpr h.symm
    rw [setRoot, ite_eq_right hne, ite_eq_left hs, ite_eq_left h]
  · have hs : rootSlot query ≠ rootSlot timestamp := fun heq =>
      h ((rootSlot_eq_iff_timestampSlot_eq query timestamp).mp heq).symm
    rw [setRoot, ite_eq_right hne, ite_eq_right hs, ite_eq_right h]

/-- The two slots of a query hold the last write to them, or their initial words. -/
private theorem writeTrace_pair (events : List (U256 × ByteArray)) (initial : U256 → U256)
    (query : U256) :
    (writeTrace initial events (timestampSlot query), writeTrace initial events (rootSlot query)) =
      match lastWrite events query with
      | none => (initial (timestampSlot query), initial (rootSlot query))
      | some event => (event.1, inputWord event.2) := by
  induction events generalizing initial with
  | nil => rfl
  | cons event events ih =>
    simp only [writeTrace, List.foldl_cons]
    change (writeTrace (setRoot event.1 event.2 initial) events (timestampSlot query),
      writeTrace (setRoot event.1 event.2 initial) events (rootSlot query)) = _
    rw [ih]
    cases hlater : lastWrite events query with
    | some later => simp [lastWrite, hlater]
    | none =>
      simp only [lastWrite, hlater, setRoot_timestampSlot, setRoot_rootSlot]
      split
      all_goals rfl

/-- The last write to the slot of a query is one of the events, with that slot. -/
private theorem lastWrite_some_mem {events : List (U256 × ByteArray)} {query : U256}
    {event : U256 × ByteArray} (h : lastWrite events query = some event) :
    event ∈ events ∧ timestampSlot event.1 = timestampSlot query := by
  induction events with
  | nil => simp [lastWrite] at h
  | cons first events ih =>
    cases hlater : lastWrite events query with
    | some later =>
      simp only [lastWrite, hlater, Option.some.injEq] at h
      subst later
      exact ⟨List.mem_cons_of_mem first (ih hlater).1, (ih hlater).2⟩
    | none =>
      simp only [lastWrite, hlater] at h
      split at h
      · cases h
        exact ⟨by simp, by assumption⟩
      · cases h

/-- No write reaches the slot of a query exactly when every event has another slot. -/
private theorem lastWrite_eq_none_iff (events : List (U256 × ByteArray)) (query : U256) :
    lastWrite events query = none ↔
      ∀ event ∈ events, timestampSlot event.1 ≠ timestampSlot query := by
  induction events with
  | nil => simp [lastWrite]
  | cons first events ih =>
    cases hlater : lastWrite events query with
    | some later =>
      have hmem := lastWrite_some_mem hlater
      simp only [lastWrite, hlater, reduceCtorEq, false_iff]
      intro hall
      exact hall later (List.mem_cons_of_mem first hmem.1) hmem.2
    | none =>
      have htail := ih.mp hlater
      simp only [lastWrite, hlater]
      constructor
      · intro h event hmem
        rcases List.mem_cons.mp hmem with hfirst | htailMem
        · subst event
          intro heq
          simp [heq] at h
        · exact htail event htailMem
      · intro hall
        simp [hall first (by simp)]

/-- After one write, the root slot of another timestamp with the same slots holds that root. -/
theorem writeTrace_singleton_rootSlot_of_collision (initial : U256 → U256)
    (timestamp : U256) (rootInput : ByteArray) (query : U256)
    (hcollision : timestampSlot timestamp = timestampSlot query) :
    writeTrace initial [(timestamp, rootInput)] (rootSlot query) = inputWord rootInput := by
  simp only [writeTrace, List.foldl_cons, List.foldl_nil]
  rw [setRoot_rootSlot, ite_eq_left hcollision]

/-- After one write, a query for another timestamp with the same slots gets no root. -/
theorem getRoot_writeTrace_singleton_eq_none_of_collision (initial : U256 → U256)
    (timestamp : U256) (rootInput queryInput : ByteArray)
    (hcollision : timestampSlot timestamp = timestampSlot (inputWord queryInput))
    (hdifferent : timestamp ≠ inputWord queryInput) :
    getRoot (writeTrace initial [(timestamp, rootInput)]) queryInput = none := by
  simp only [writeTrace, List.foldl_cons, List.foldl_nil]
  have htag : setRoot timestamp rootInput initial
      (timestampSlot (inputWord queryInput)) = timestamp := by
    rw [setRoot_timestampSlot, ite_eq_left hcollision]
  unfold getRoot
  rw [htag]
  exact ite_eq_right (fun h => hdifferent h.2.2)

/-- A query for a written timestamp gets its root unless a later write uses the same slots. -/
theorem getRoot_writeTrace_cons
    -- The initial storage, the timestamp and input of the write, and the input of the query.
    (initial : U256 → U256)
    (timestamp : U256) (rootInput queryInput : ByteArray)
    -- The query is 32 bytes.
    (hsize : queryInput.size = 32)
    -- The word of the query is the timestamp.
    (hquery : inputWord queryInput = timestamp)
    -- The timestamp is not 0.
    (hpositive : timestamp ≠ 0)
    -- The later writes.
    (later : List (U256 × ByteArray))
    -- No later write repeats the timestamp.
    (hunique : ∀ event ∈ later, event.1 ≠ timestamp) :
    -- The query of the storage after the write, then the later writes, gives the value below.
    getRoot (writeTrace initial ((timestamp, rootInput) :: later)) queryInput =
      -- It is the root of the write when no later write shares its timestamp slot, else none.
      if ∀ event ∈ later, timestampSlot event.1 ≠ timestampSlot timestamp then
        some (inputWord rootInput) else none := by
  have hpair := writeTrace_pair ((timestamp, rootInput) :: later) initial timestamp
  cases hlater : lastWrite later timestamp with
  | none =>
    have hne := (lastWrite_eq_none_iff later timestamp).mp hlater
    rw [ite_eq_left hne]
    simp only [lastWrite, hlater, eq_self, ↓reduceIte] at hpair
    have htag := congrArg Prod.fst hpair
    have hroot := congrArg Prod.snd hpair
    change writeTrace initial ((timestamp, rootInput) :: later) (timestampSlot timestamp) =
      timestamp at htag
    change writeTrace initial ((timestamp, rootInput) :: later) (rootSlot timestamp) =
      inputWord rootInput at hroot
    rw [getRoot, hquery, ite_eq_left (And.intro hsize (And.intro hpositive htag)), hroot]
  | some event =>
    have hmem := lastWrite_some_mem hlater
    have hne := hunique event hmem.1
    have hcollision : ¬∀ item ∈ later, timestampSlot item.1 ≠ timestampSlot timestamp :=
      fun hall => hall event hmem.1 hmem.2
    rw [ite_eq_right hcollision]
    simp only [lastWrite, hlater] at hpair
    have htag := congrArg Prod.fst hpair
    unfold getRoot
    rw [hquery]
    exact ite_eq_right (fun h => hne (htag.symm.trans h.2.2))

/-- A query for a timestamp that no event writes gets no root.

If the timestamp is not 0, the initial storage must not hold it in its slot. -/
theorem getRoot_writeTrace_eq_none (initial : U256 → U256) (events : List (U256 × ByteArray))
    (input : ByteArray)
    (hinitial : inputWord input ≠ 0 → initial (timestampSlot (inputWord input)) ≠ inputWord input)
    (hmissed : ∀ event ∈ events, event.1 ≠ inputWord input) :
    getRoot (writeTrace initial events) input = none := by
  have hpair := writeTrace_pair events initial (inputWord input)
  unfold getRoot
  cases hlast : lastWrite events (inputWord input) with
  | none =>
    simp only [hlast] at hpair
    have htag := congrArg Prod.fst hpair
    exact ite_eq_right (fun h => hinitial h.2.1 (htag.symm.trans h.2.2))
  | some event =>
    simp only [hlast] at hpair
    have htag := congrArg Prod.fst hpair
    exact ite_eq_right
      (fun h => hmissed event (lastWrite_some_mem hlast).1 (htag.symm.trans h.2.2))

/-! ## Timestamps 12 seconds apart -/

/-- With 12-second slots, the timestamps of two slot numbers can share a storage slot.

They do exactly when the slot numbers agree modulo 8191. -/
theorem timestampSlot_ofNat_add_mul_eq_iff (origin first second : Nat)
    (hfirst : origin + 12 * first < 2 ^ 256)
    (hsecond : origin + 12 * second < 2 ^ 256) :
    timestampSlot (BitVec.ofNat 256 (origin + 12 * first)) =
        timestampSlot (BitVec.ofNat 256 (origin + 12 * second)) ↔
      first % 8191 = second % 8191 := by
  have hword (n : Nat) (hn : origin + 12 * n < 2 ^ 256) :
      (timestampSlot (BitVec.ofNat 256 (origin + 12 * n))).toNat =
        (origin + 12 * n) % 8191 := by
    simp only [timestampSlot, HISTORY_BUFFER_LENGTH, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]
    exact Nat.mod_eq_of_lt
      (Nat.lt_trans (Nat.mod_lt _ (by decide : 0 < 8191)) (by decide))
  rw [← BitVec.toNat_inj, hword first hfirst, hword second hsecond]
  -- 12 is invertible modulo the prime 8191.
  omega

/-- With 12-second slots, a query gets its root unless a later write shares its slot number. -/
theorem getRoot_writeTrace_twelveSecondSlots
    -- The initial storage, the earlier writes, the input of the write and of the query.
    (initial : U256 → U256)
    (earlier : List (U256 × ByteArray)) (rootInput queryInput : ByteArray)
    -- The time of slot 0, and the slot number of the write.
    (origin first : Nat)
    -- The timestamp of the write fits in a word.
    (hfirst : origin + 12 * first < 2 ^ 256)
    -- The timestamp of the write is not 0.
    (hpositive : origin + 12 * first ≠ 0)
    -- The later writes, each with a slot number and an input.
    (later : List (Nat × ByteArray))
    -- Each later write has another slot number, and its timestamp fits in a word.
    (hlater : ∀ event ∈ later, event.1 ≠ first ∧ origin + 12 * event.1 < 2 ^ 256)
    -- The query is 32 bytes.
    (hsize : queryInput.size = 32)
    -- The word of the query is the timestamp of the write.
    (hquery : inputWord queryInput = BitVec.ofNat 256 (origin + 12 * first)) :
    -- The query of the storage after the earlier writes, the write and the later ones gives this.
    getRoot (writeTrace initial (earlier ++ (BitVec.ofNat 256 (origin + 12 * first), rootInput) ::
        later.map fun event => (BitVec.ofNat 256 (origin + 12 * event.1), event.2)))
        queryInput =
      -- It is the root when no later slot number equals `first` modulo 8191, and none otherwise.
      if ∀ event ∈ later, event.1 % 8191 ≠ first % 8191 then some (inputWord rootInput)
      else none := by
  have hword : (BitVec.ofNat 256 (origin + 12 * first)) ≠ 0 := fun h => by
    have := congrArg BitVec.toNat h
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hfirst] at this
    exact hpositive this
  rw [writeTrace, List.foldl_append, ← writeTrace, ← writeTrace,
    getRoot_writeTrace_cons _ _ rootInput queryInput hsize hquery hword]
  · simp only [List.forall_mem_map]
    congr 1
    apply propext
    refine forall_congr' fun event => forall_congr' fun hmem => ?_
    rw [ne_eq, ne_eq, timestampSlot_ofNat_add_mul_eq_iff origin event.1 first (hlater event hmem).2
      hfirst]
  · simp only [List.forall_mem_map]
    intro event hmem heq
    have hnat := congrArg BitVec.toNat heq
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (hlater event hmem).2,
      Nat.mod_eq_of_lt hfirst] at hnat
    have := (hlater event hmem).1
    omega

/-! ## A system call extends the trace -/

/-- From Dencun, the system call of a block succeeds and keeps the code of the contract. -/
theorem systemCall_writeTrace
    -- The environment and the state of the block, and the data of the call.
    {env : BlockEnvironment fork} {block : BlockState} {data : ByteArray}
    -- The fork is Dencun or later.
    (hfork : .dencun ≤ fork)
    -- The contract holds the code of EIP-4788.
    (hcode : (TransactionState.ofBlock block).getAccountCode BEACON_ROOTS_ADDRESS = .ok CODE)
    -- The initial storage and the writes so far.
    {initial : U256 → U256} {events : List (U256 × ByteArray)}
    -- The storage of the contract is the storage after those writes.
    (hstorage : storageOf (.ofBlock block) BEACON_ROOTS_ADDRESS = writeTrace initial events) :
    -- The call succeeds.
    ∃ out, systemCall env block BEACON_ROOTS_ADDRESS data = .ok out ∧
      -- The contract keeps its code.
      (TransactionState.ofBlock out.block).getAccountCode BEACON_ROOTS_ADDRESS = .ok CODE ∧
      -- Its storage gains one write: the timestamp of the block and the data.
      storageOf (.ofBlock out.block) BEACON_ROOTS_ADDRESS =
        writeTrace initial (events ++ [(env.timestamp, data)]) := by
  obtain ⟨out, hrun, -, -, hwrites⟩ := systemCall_set (env := env) (data := data) hfork hcode
  refine ⟨out, hrun, ?_, ?_⟩
  · have ha : out.postState.getAccount BEACON_ROOTS_ADDRESS =
        (TransactionState.ofBlock block).getAccount BEACON_ROOTS_ADDRESS := by
      unfold TransactionState.getAccount
      rw [hwrites.2.2.1]
    unfold TransactionState.getAccountCode SystemCallOutput.block
    rw [TransactionState.getAccount_ofBlock_incorporateTxIntoBlock]
    change out.postState.incorporateTxIntoBlock.getCode
      (out.postState.getAccount BEACON_ROOTS_ADDRESS).codeHash = _
    rw [TransactionState.getCode_incorporateTxIntoBlock, ha, hwrites.2.2.2]
    exact hcode
  · funext slot
    unfold storageOf SystemCallOutput.block
    change out.postState.incorporateTxIntoBlock.getStorage BEACON_ROOTS_ADDRESS
      (U256.toBeBytes slot) = _
    rw [TransactionState.getStorage_incorporateTxIntoBlock]
    refine (hwrites.1 slot).trans ?_
    rw [hstorage]
    simp only [writeTrace, List.foldl_append, List.foldl_cons, List.foldl_nil]

/-! ## A transaction call that reads a root -/

/-- Before Glamsterdam, a direct call to the contract returns the read of EIP-4788. -/
theorem processMessageCall_query_of_lt_glamsterdam
    -- The chain identifier and any set of paid writes.
    {chainId : Nat} (paid : Std.ExtTreeSet Address)
    -- From Shapella, the code runs as written: it uses the PUSH0 instruction of that fork.
    (hfork : .shapella ≤ fork)
    -- Before Glamsterdam, a transaction runs with the one-counter meter of this statement.
    (_hglam : fork < .glamsterdam)
    -- The caller is not the system address, so the code takes its read path.
    (hcaller : message.caller ≠ SYSTEM_ADDRESS)
    -- The message reads storage at the beacon roots address.
    (htarget : message.currentTarget = BEACON_ROOTS_ADDRESS)
    -- The call goes to the contract.
    (hto : message.target = some BEACON_ROOTS_ADDRESS)
    -- Its code address is the contract address.
    (haddress : message.codeAddress = some BEACON_ROOTS_ADDRESS)
    -- The transaction maps this address to itself in its table of precompiles.
    (hprecompiles : message.txEnv.precompiles BEACON_ROOTS_ADDRESS = some BEACON_ROOTS_ADDRESS)
    -- The account holds the code of EIP-4788.
    (hcode : state.getAccountCode BEACON_ROOTS_ADDRESS = .ok CODE)
    -- The call sends no value.
    (hvalue : message.value = 0)
    -- The frame is not pure: a proof frame halts on CALLER, by EIP-8141.
    (hpure : message.txEnv.pure = false)
    -- The input length fits in a word.
    (hsize : message.calldata.size < 2 ^ 256)
    -- The call has at least 5,100 gas, a bound that covers every read path.
    (hgas : 5100 ≤ message.gas) :
    -- With no authorizations, the call returns the stored word or reverts with no output.
    (Transactions.processMessageCall (Meter := Nat) chainId message state substate [] paid).map
        (fun out => (out.error, out.output)) =
      .ok (readResult (getRoot (storageOf state BEACON_ROOTS_ADDRESS) message.calldata)) := by
  refine processMessageCall_answer (Nat.le_trans (by decide) hfork) hto hcode
    (fun _ => delegatedAddress_CODE) ?_ ?_ hvalue ?_
  -- Before Glamsterdam, so before Hegotá, no address is a protocol verifier.
  · simp [haddress, Option.filter, isProtocolVerifier]
    exact fun h =>
      absurd h (Nat.not_le_of_lt (Nat.lt_trans _hglam (by decide : Fork.glamsterdam < Fork.hegota)))
  · simp [precompileAddress, haddress, hprecompiles, Precompiles.isPrecompile,
      addedAt_BEACON_ROOTS_ADDRESS]
  · rw [← htarget]
    exact spec_get hfork hcaller hsize hgas hpure

/-- From Glamsterdam, a message that runs the code returns what the read of EIP-4788 gives. -/
private theorem processMessage_query
    -- The fork is Glamsterdam or later.
    (hfork : .glamsterdam ≤ fork)
    -- The caller is not the system address.
    (hcaller : message.caller ≠ SYSTEM_ADDRESS)
    -- The message runs at the beacon roots address.
    (htarget : message.currentTarget = BEACON_ROOTS_ADDRESS)
    -- Its code comes from the beacon roots address.
    (haddress : message.codeAddress = some BEACON_ROOTS_ADDRESS)
    -- The transaction maps the address to itself, as its default map of precompiles does.
    (hprecompiles : message.txEnv.precompiles BEACON_ROOTS_ADDRESS = some BEACON_ROOTS_ADDRESS)
    -- The message runs the code of EIP-4788.
    (hcode : message.code = CODE)
    -- The message sends no value.
    (hvalue : message.value = 0)
    -- The frame is not pure: a proof frame halts on CALLER, by EIP-8141.
    (hpure : message.txEnv.pure = false)
    -- The input has fewer than `2^256` bytes.
    (hsize : message.calldata.size < 2 ^ 256)
    -- The message has at least 5,100 gas.
    (hgas : 5100 ≤ message.gas)
    -- The gas fits in a word.
    (hfits : message.gas < 2 ^ 256) :
    -- The error and output of the message under the state gas meter are those below.
    (processMessage fork message state substate
      (StateGasMeter.start message.gas message.reservoir) (Nat.le_refl _)).map
        (fun ended => (ended.val.error, ended.val.output)) =
      -- They are the root that the storage holds for the input, or a revert with no output.
      .ok (readResult
        (getRoot (storageOf state BEACON_ROOTS_ADDRESS) message.calldata)) := by
  have hshap : .shapella ≤ fork := Nat.le_trans (by decide) hfork
  have hspec := spec_get (state := state) (substate := substate)
    (returnData := .empty) hshap hcaller hsize hgas
  have hpre : precompileAddress fork message = none := by
    simp [precompileAddress, haddress, hprecompiles, Precompiles.isPrecompile,
      addedAt_BEACON_ROOTS_ADDRESS]
  have hplain : message.codeAddress.filter (isProtocolVerifier fork) = none := by
    simp [haddress, isProtocolVerifier_BEACON_ROOTS_ADDRESS]
  obtain ⟨ended, hrun, -, hanswer⟩ :=
    processMessage_answer hfork supportedCode_CODE hcode hpre hplain hvalue hfits (hspec hpure)
  rw [hrun, ← htarget]
  revert hanswer
  cases getRoot (storageOf state message.currentTarget) message.calldata <;>
    exact fun hanswer => by simp [Except.map, readResult, hanswer.1, hanswer.2]

-- The first frame is a large structure: checking its fields by unfolding needs a deeper recursion.
set_option maxRecDepth 10000 in
/-- From Glamsterdam to before Hegotá, a call to the contract returns the read of EIP-4788. -/
theorem processMessageCall_query
    -- The chain identifier.
    {chainId : Nat}
    -- Any set of paid writes.
    (paid : Std.ExtTreeSet Address)
    -- The fork is Glamsterdam or later.
    (hfork : .glamsterdam ≤ fork)
    -- The fork is before Hegotá, whose rules are not yet specified.
    (_hlate : fork < .hegota)
    -- The caller is not the system address.
    (hcaller : message.caller ≠ SYSTEM_ADDRESS)
    -- The message runs at the beacon roots address.
    (htarget : message.currentTarget = BEACON_ROOTS_ADDRESS)
    -- The call goes to the beacon roots address.
    (hto : message.target = some BEACON_ROOTS_ADDRESS)
    -- Its code comes from the beacon roots address.
    (haddress : message.codeAddress = some BEACON_ROOTS_ADDRESS)
    -- The transaction maps the address to itself, as its default map of precompiles does.
    (hprecompiles : message.txEnv.precompiles BEACON_ROOTS_ADDRESS = some BEACON_ROOTS_ADDRESS)
    -- The account at the address holds the code of EIP-4788.
    (hcode : state.getCode (state.getAccount BEACON_ROOTS_ADDRESS).codeHash = .ok CODE)
    -- The call sends no value.
    (hvalue : message.value = 0)
    -- The frame is not pure: a proof frame halts on CALLER, by EIP-8141.
    (hpure : message.txEnv.pure = false)
    -- The input has fewer than `2^256` bytes.
    (hsize : message.calldata.size < 2 ^ 256)
    -- The call has at least 5,100 gas.
    (hgas : 5100 ≤ message.gas)
    -- The gas fits in a word.
    (hfits : message.gas < 2 ^ 256) :
    -- With no authorization list, the error and output of the call are those below.
    (Transactions.processMessageCall (Meter := StateGasMeter) chainId message state substate
        [] paid).map (fun ended => (ended.error, ended.output)) =
      -- They are the root that the storage holds for the input, or a revert with no output.
      .ok (readResult
        (getRoot (storageOf state BEACON_ROOTS_ADDRESS) message.calldata)) := by
  have hp := Transactions.prepareFirstFrame_of_value_eq_zero (Meter := StateGasMeter)
    (chainId := chainId) (substate := substate) (paid := paid) hto hvalue hcode
    (fun _ => delegatedAddress_CODE)
  rw [Transactions.processMessageCall_error_output hto hp]
  exact processMessage_query (message := { message with code := CODE })
    (state := state.recordAccountRead BEACON_ROOTS_ADDRESS) (substate := substate)
    hfork hcaller htarget haddress hprecompiles rfl hvalue hpure hsize hgas hfits

end EthLib.Execution.Blocks.BeaconRoots
