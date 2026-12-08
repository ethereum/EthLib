module

public import EthLib.Execution.Proofs.Blocks.SystemCall.Contract
public import EthLib.Execution.Proofs.Blocks.Unfold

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

/-- The number of roots that the contract keeps, 8191, by EIP-4788. -/
def HISTORY_BUFFER_LENGTH : Nat := 8191

/-- The code of the contract as one number: its 97 bytes, the first byte highest.

The input of the deployment transaction of EIP-4788 is 9 bytes of constructor, then these bytes.

Here they come in three runs of 40, 40 and 17 bytes. -/
def CODE_NUMBER : Nat :=
  0x3373fffffffffffffffffffffffffffffffffffffffe14604d57602036146024575f5ffd5b5f3580 * 256 ^ 57 +
  0x1560495762001fff810690815414603c575f5ffd5b62001fff01545f5260205ff35b5f5ffd5b6200 * 256 ^ 17 +
  0x1fff42064281555f359062001fff015500

/-- The code of the beacon roots contract, 97 bytes, by EIP-4788. -/
def CODE : ByteArray := NatCode.ofNat CODE_NUMBER 97

/-- The opcode scan skips PUSH data and finds only instructions supported by both meters. -/
theorem supportedCode_CODE : SupportedCode CODE = true := by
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

/-- MOD by 8191 gives the slot of a timestamp. -/
theorem mod_eq_timestampSlot (t : U256) : mod t 8191#256 = timestampSlot t := by
  simp [mod, timestampSlot, HISTORY_BUFFER_LENGTH]

/-- ADD of 8191 to the slot of a timestamp gives the slot of its root. -/
theorem add_timestampSlot (t : U256) : add 8191#256 (timestampSlot t) = rootSlot t := by
  apply BitVec.eq_of_toNat_eq
  simp only [add, timestampSlot, rootSlot, HISTORY_BUFFER_LENGTH, BitVec.toNat_add,
    BitVec.toNat_ofNat]
  omega

/-- The slot of a timestamp is not the slot of its root. -/
theorem timestampSlot_ne_rootSlot (t : U256) : timestampSlot t ≠ rootSlot t := by
  intro h
  have := congrArg BitVec.toNat h
  simp only [timestampSlot, rootSlot, HISTORY_BUFFER_LENGTH, BitVec.toNat_ofNat] at this
  omega

/-! ## A call that sets a root -/

variable {fork : Fork} {message : Message fork} {gas : Nat} {state : TransactionState}
  {substate : Substate} {returnData : ByteArray}

/-- From byte 87, the code writes the word of the input 8191 slots above `idx`.

It then stops with no error and no output. -/
private theorem set_tail (hfork : .shapella ≤ fork)
    (hstatic : message.isStatic = false)
    (hacc : (state.getAccountOptional message.currentTarget).isSome = true)
    (hgas : 25000 * storageGasScale fork ≤ gas) (idx : U256) :
    Spec fork (At CODE message 87 [idx] .empty gas state substate returnData) fun evm =>
      evm.error = none ∧ evm.output = .empty ∧
      evm.state.getStorage message.currentTarget (U256.toBeBytes (add 8191#256 idx)) =
        inputWord message.data ∧
      (∀ other slot, other ≠ message.currentTarget ∨ slot ≠ U256.toBeBytes (add 8191#256 idx) →
        evm.state.getStorage other slot = state.getStorage other slot) ∧
      (∀ other, evm.state.getAccountOptional other = state.getAccountOptional other) ∧
      (∀ codeHash, evm.state.getCode codeHash = state.getCode codeHash) ∧
      evm.state.pendingCode = state.pendingCode := by
  have hscale := one_le_storageGasScale fork
  evm_step [CODE, CODE_NUMBER]
  evm_step [CODE, CODE_NUMBER]
  evm_step [CODE, CODE_NUMBER]
  evm_step [CODE, CODE_NUMBER]
  evm_step [CODE, CODE_NUMBER]
  -- In a frame transaction, the write also records its frame, which the rest of the run ignores.
  obtain ⟨s', hs', ho', -, ha', hc', -, hp', h'⟩ := sstore_of_accountG_frame (code := CODE)
    (pc := 95) (gas := gas - 14) (rest := []) (key := add 8191#256 idx)
    (new := loadWord message.data 0 32)
    (Nat.le_trans (by decide) hfork) (by evm_code [CODE, CODE_NUMBER])
    (by evm_code [CODE, CODE_NUMBER]) hstatic rfl (by simp only [CALL_STIPEND]; omega)
    (Nat.le_trans (sstoreTotalCost_le (Nat.le_trans (by decide) hfork) _ _ _ _)
      (by omega)) hacc
  refine Triple.seq h'.toHoare (Triple.exists_pre fun _ =>
    Triple.pure_pre fun _ => Triple.pure_pre fun _ => ?_)
  refine Spec.consequence (stop (by evm_code [CODE, CODE_NUMBER])
    (by evm_code [CODE, CODE_NUMBER])) (fun _ h => h) ?_
  rintro evm ⟨-, herr, hout, -, hst, -⟩
  exact ⟨by simpa using herr, hout, by rw [hst, hs']; rfl, fun o k h => by rw [hst, ho' o k h],
    fun o => by rw [hst, ha'], fun c => by rw [hst, hc'], by rw [hst, hp']⟩

/-- A call from the system address sets a root, and keeps the pending code hashes. -/
private theorem spec_set_pending (hfork : .shapella ≤ fork)
    -- The frame may change the state.
    (hcaller : message.caller = SYSTEM_ADDRESS) (hstatic : message.isStatic = false)
    -- The frame is not pure: a proof frame halts on CALLER, by EIP-8141.
    (hpure : message.txEnv.pure = false)
    -- The account of the contract exists.
    (hacc : (state.getAccountOptional message.currentTarget).isSome = true)
    -- The conservative one-counter budget is 50,000 gas before Glamsterdam and 250,000 from it.
    (hgas : 50000 * storageGasScale fork ≤ gas) :
    -- From Glamsterdam, this one-counter frame is a model for the proof, not the meter of EIP-8037.
    Spec fork (At CODE message 0 [] .empty gas state substate returnData) fun evm =>
      -- The frame stops with no error and no output.
      evm.error = none ∧ evm.output = .empty ∧
      -- The storage of the contract is then the storage after the timestamp and the input are set.
      --
      -- It keeps the storage of every other account, the accounts and the codes.
      WritesStorage message.currentTarget
        (setRoot message.blockEnv.timestamp message.data (storageOf state message.currentTarget))
        state evm.state ∧
      evm.state.pendingCode = state.pendingCode := by
  have hscale := one_le_storageGasScale fork
  evm_step [CODE, CODE_NUMBER]
  rw [hcaller, toU256_SYSTEM_ADDRESS]
  evm_step [CODE, CODE_NUMBER]
  evm_step [CODE, CODE_NUMBER]
  evm_step [CODE, CODE_NUMBER]
  evm_step [CODE, CODE_NUMBER]
  evm_step [CODE, CODE_NUMBER]
  evm_step [CODE, CODE_NUMBER]
  evm_step [CODE, CODE_NUMBER]
  evm_step [CODE, CODE_NUMBER]
  evm_step [CODE, CODE_NUMBER]
  evm_step [CODE, CODE_NUMBER]
  have hberlin : Fork.berlin ≤ fork := Nat.le_trans (by decide) hfork
  -- In a frame transaction, the write also records its frame, which the rest of the run ignores.
  obtain ⟨s1, hs1, ho1, -, ha1, hc1, -, hp1, h1⟩ := sstore_of_accountG_frame (code := CODE)
    (pc := 86) (gas := gas - 37) (rest := [mod message.blockEnv.timestamp 8191#256])
    (key := mod message.blockEnv.timestamp 8191#256) (new := message.blockEnv.timestamp)
    hberlin (by evm_code [CODE, CODE_NUMBER]) (by evm_code [CODE, CODE_NUMBER]) hstatic rfl
    (by simp only [CALL_STIPEND]; omega)
    (Nat.le_trans (sstoreTotalCost_le hberlin _ _ _ _)
      (by omega)) hacc
  refine Triple.seq h1.toHoare (Triple.exists_pre fun _ =>
    Triple.pure_pre fun _ => Triple.pure_pre fun _ => ?_)
  refine Spec.consequence (set_tail hfork hstatic (by rw [ha1]; exact hacc)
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

/-- A call from the system address sets a root, as EIP-4788 describes.

It holds from Shapella, the fork that adds PUSH0. -/
theorem spec_set (hfork : .shapella ≤ fork)
    -- The frame may change the state.
    (hcaller : message.caller = SYSTEM_ADDRESS) (hstatic : message.isStatic = false)
    -- The frame is not pure: a proof frame halts on CALLER, by EIP-8141.
    (hpure : message.txEnv.pure = false)
    -- The account of the contract exists.
    (hacc : (state.getAccountOptional message.currentTarget).isSome = true)
    -- The conservative one-counter budget is 50,000 gas before Glamsterdam and 250,000 from it.
    (hgas : 50000 * storageGasScale fork ≤ gas) :
    -- From Glamsterdam, this one-counter frame is a model for the proof, not the meter of EIP-8037.
    Spec fork (At CODE message 0 [] .empty gas state substate returnData) fun evm =>
      -- The frame stops with no error and no output.
      evm.error = none ∧ evm.output = .empty ∧
      -- The storage of the contract is then the storage after the timestamp and the input are set.
      --
      -- It keeps the storage of every other account, the accounts and the codes.
      WritesStorage message.currentTarget
        (setRoot message.blockEnv.timestamp message.data (storageOf state message.currentTarget))
        state evm.state :=
  Spec.consequence (spec_set_pending hfork hcaller hstatic hpure hacc hgas) (fun _ h => h)
    fun _ ⟨herr, hout, hw, _⟩ => ⟨herr, hout, hw⟩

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
private theorem get_lookupG (hfork : .shapella ≤ fork) (hgas : 5000 ≤ gas)
    (hpure : message.txEnv.pure = false) :
    SpecG fork (At CODE message 36 [] .empty gas state substate returnData)
      (Answer state (if inputWord message.data = 0 then none
        else if storageOf state message.currentTarget (timestampSlot (inputWord message.data)) =
          inputWord message.data then
          some (storageOf state message.currentTarget (rootSlot (inputWord message.data)))
        else none)) := by
  evm_stepG [CODE, CODE_NUMBER]
  evm_stepG [CODE, CODE_NUMBER]
  evm_stepG [CODE, CODE_NUMBER]
  evm_stepG [CODE, CODE_NUMBER]
  evm_stepG [CODE, CODE_NUMBER]
  evm_stepG [CODE, CODE_NUMBER]
  by_cases h : inputWord message.data = 0
  · have h' : loadWord message.data 0 32 = 0 := h
    have hc : isZero (loadWord message.data 0 32) ≠ 0 := by simp [isZero, h']
    evm_stepG [CODE, CODE_NUMBER]
    evm_stepG [CODE, CODE_NUMBER]
    simp only [h, ite_true]
    exact get_revertG hfork (by decide) (by simp) (by omega)
  · have h' : loadWord message.data 0 32 ≠ 0 := h
    have hc : isZero (loadWord message.data 0 32) = 0 := by
      rw [isZero, ite_eq_right_iff]
      exact fun e => absurd e h'
    evm_stepG [CODE, CODE_NUMBER]
    evm_stepG [CODE, CODE_NUMBER]
    evm_stepG [CODE, CODE_NUMBER]
    evm_stepG [CODE, CODE_NUMBER]
    evm_stepG [CODE, CODE_NUMBER]
    evm_stepG [CODE, CODE_NUMBER]
    refine SpecG.seq (sloadG (code := CODE) (pc := 52) (gas := gas - 42)
      (key := mod (loadWord message.data 0 32) 8191#256)
      (rest := [loadWord message.data 0 32, mod (loadWord message.data 0 32) 8191#256])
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

/-- A call from an address other than the system address gets a root.

It holds from Shapella, over the steps that are monotone in gas. -/
theorem specG_get (hfork : .shapella ≤ fork)
    -- The input has fewer than `2^256` bytes.
    (hcaller : message.caller ≠ SYSTEM_ADDRESS) (hsize : message.data.size < 2 ^ 256)
    -- The frame has at least 5,100 gas.
    (hgas : 5100 ≤ gas)
    -- The frame is not pure: a proof frame halts on CALLER, by EIP-8141.
    (hpure : message.txEnv.pure = false) :
    SpecG fork (At CODE message 0 [] .empty gas state substate returnData)
      -- The frame returns the root that the storage holds for the input, or reverts with no output.
      --
      -- Its state reads as the state it starts from.
      (Answer state (getRoot (storageOf state message.currentTarget)
        message.data)) := by
  have hc : equal (BitVec.ofNat 256 0xfffffffffffffffffffffffffffffffffffffffe)
      message.caller.toU256 = 0 := by
    rw [equal, ite_eq_right_iff]
    exact fun e => absurd e.symm (toU256_ne_of_ne_SYSTEM_ADDRESS hcaller)
  evm_stepG [CODE, CODE_NUMBER]
  evm_stepG [CODE, CODE_NUMBER]
  evm_stepG [CODE, CODE_NUMBER]
  evm_stepG [CODE, CODE_NUMBER]
  evm_stepG [CODE, CODE_NUMBER]
  evm_stepG [CODE, CODE_NUMBER]
  evm_stepG [CODE, CODE_NUMBER]
  evm_stepG [CODE, CODE_NUMBER]
  evm_stepG [CODE, CODE_NUMBER]
  rw [getRoot_eq]
  by_cases h : message.data.size = 32
  · have hs : equal (BitVec.ofNat 256 message.data.size) 32#256 ≠ 0 := by simp [equal, h]
    evm_stepG [CODE, CODE_NUMBER]
    simp only [h, ite_true]
    exact get_lookupG hfork (by omega) hpure
  · have hs : equal (BitVec.ofNat 256 message.data.size) 32#256 = 0 := by
      rw [equal, ite_eq_right_iff]
      intro e
      have := congrArg BitVec.toNat e
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsize] at this
      exact absurd this h
    evm_stepG [CODE, CODE_NUMBER]
    simp only [h, ite_false]
    exact get_revertG hfork (by decide) (by simp) (by omega)

/-- A call from an address other than the system address gets a root, as EIP-4788 describes.

It holds from Shapella, with the one-counter meter.

From Glamsterdam, a run with no error carries to the state gas meter of the protocol. -/
theorem spec_get (hfork : .shapella ≤ fork)
    (hcaller : message.caller ≠ SYSTEM_ADDRESS)
    -- It assumes fewer than 2^256 bytes of input, which the size word of the EVM can hold.
    --
    -- The frame has at least 5,100 gas.
    (hsize : message.data.size < 2 ^ 256) (hgas : 5100 ≤ gas)
    -- The frame is not pure: a proof frame halts on CALLER, by EIP-8141.
    (hpure : message.txEnv.pure = false) :
    Spec fork (At CODE message 0 [] .empty gas state substate returnData)
      -- The frame returns the root that the storage holds for the input, or reverts with no output.
      --
      -- Its state reads as the state it starts from.
      (Answer state (getRoot (storageOf state message.currentTarget) message.data)) :=
  (specG_get hfork hcaller hsize hgas hpure).toSpec

/-! ## The system call -/

/-- The beacon roots address is not a precompile. -/
theorem addedAt_BEACON_ROOTS_ADDRESS :
    Precompiles.addedAt BEACON_ROOTS_ADDRESS.toU256.toNat = none := by
  rw [BEACON_ROOTS_ADDRESS, EthLib.Base.toNat_toU256_toAddressMasked]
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

/-- From Dencun, a system call to the contract sets a root, with the gas meter of its fork.

It writes the first 32 bytes of its data as the root.

A block passes the root of its parent beacon block as that data, by EIP-4788. -/
theorem systemCall_set {env : BlockEnvironment fork} {block : State.BlockState} {data : ByteArray}
    (hfork : .dencun ≤ fork)
    -- The account at the beacon roots address must hold the code of EIP-4788.
    (hcode : codeAt block BEACON_ROOTS_ADDRESS = .ok CODE) :
    -- The call succeeds with no output, whatever its data.
    ∃ out, systemCall env block BEACON_ROOTS_ADDRESS data = .ok out ∧ out.error = none ∧
      out.output = .empty ∧
      -- The storage of the contract is the storage after the block timestamp and the data are set.
      --
      -- The call keeps the storage of every other account, the accounts and the codes.
      WritesStorage BEACON_ROOTS_ADDRESS
        (setRoot env.timestamp data (storageOf (.ofBlock block) BEACON_ROOTS_ADDRESS))
        (.ofBlock block) out.state :=
  systemCall_of_writesStorage (P := fun _ => True) (fun _ => .empty) _
    (Nat.le_trans (by decide) hfork) (fun _ => supportedCode_CODE) hcode
    (by simp [CODE, NatCode.size_ofNat])
    addedAt_BEACON_ROOTS_ADDRESS isProtocolVerifier_BEACON_ROOTS_ADDRESS delegatedAddress_CODE
    trivial
    fun message _ _ hcaller htarget hstatic henv hdata hpure hgas hacc _ => by
      subst henv hdata
      rw [← htarget]
      exact Spec.consequence (spec_set_pending (Nat.le_trans (by decide) hfork) hcaller hstatic
        hpure (htarget ▸ hacc)
        (by rw [hgas]; have := storageGasScale_le fork; simp only [SYSTEM_TRANSACTION_GAS]; omega))
        (fun _ h => h) fun _ ⟨herr, hout, hw, hp⟩ => ⟨herr, hout, hw, fun _ => hp⟩

/-- With no beacon roots code, the beacon roots call records its address and changes no block state.

From Pectra the history storage call follows; before Pectra the start calls end there.

This is the silent failure required by [EIP-4788][eip4788].

It holds at every fork from Dencun, with either gas meter.

[eip4788]: https://eips.ethereum.org/EIPS/eip-4788#block-processing -/
theorem startSystemCalls_of_empty {env : BlockEnvironment fork} {body : BodyState}
    {parentHash : EthLib.Base.Hash32} (hfork : .dencun ≤ fork)
    -- The block lists no account for the nonces of EIP-8253.
    (hbump : env.zeroNonceAccounts.isEmpty = true)
    (hcode : codeAt body.block BEACON_ROOTS_ADDRESS = .ok .empty) :
    startSystemCalls env parentHash body = (do
      let mid := { body with builder := body.builder.record BEACON_ROOTS_ADDRESS id }
      if .pectra ≤ fork then do
        let out ← systemCall env mid.block HISTORY_STORAGE_ADDRESS ⟨parentHash.toArray⟩
        (mid.join out.state).mapError EvmError.state
      else pure mid) := by
  simp only [startSystemCalls_unfold, bumpBody_of_isEmpty hbump, BEACON_ROOTS_CONTRACT,
    HISTORY_STORAGE_CONTRACT, hfork, ↓reduceDIte,
    systemCall_of_empty (Nat.le_trans (by decide) hfork) hcode addedAt_BEACON_ROOTS_ADDRESS
      isProtocolVerifier_BEACON_ROOTS_ADDRESS,
    bind, Except.bind, BodyState.join_recordAccountRead, Except.mapError, pure, Except.pure]
  rfl

end EthLib.Execution.Blocks.BeaconRoots
