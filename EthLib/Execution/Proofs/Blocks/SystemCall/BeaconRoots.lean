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
      (∀ codeHash, evm.state.getCode codeHash = state.getCode codeHash) := by
  have hscale := one_le_storageGasScale fork
  evm_step [CODE, CODE_NUMBER]
  evm_step [CODE, CODE_NUMBER]
  evm_step [CODE, CODE_NUMBER]
  evm_step [CODE, CODE_NUMBER]
  evm_step [CODE, CODE_NUMBER]
  obtain ⟨s', hs', ho', -, ha', hc', -, h'⟩ := sstore_of_account (code := CODE) (pc := 95)
    (gas := gas - 14) (rest := []) (key := add 8191#256 idx) (new := loadWord message.data 0 32)
    (Nat.le_trans (by decide) hfork) (by evm_code [CODE, CODE_NUMBER])
    (by evm_code [CODE, CODE_NUMBER]) hstatic rfl (by simp only [CALL_STIPEND]; omega)
    (Nat.le_trans (sstoreTotalCost_le (Nat.le_trans (by decide) hfork) _ _ _ _)
      (by omega)) hacc
  refine Triple.seq h' ?_
  refine Spec.consequence (stop (by evm_code [CODE, CODE_NUMBER])
    (by evm_code [CODE, CODE_NUMBER])) (fun _ h => h) ?_
  rintro evm ⟨-, herr, hout, -, hst, -⟩
  exact ⟨by simpa using herr, hout, by rw [hst, hs']; rfl, fun o k h => by rw [hst, ho' o k h],
    fun o => by rw [hst, ha'], fun c => by rw [hst, hc']⟩

/-- A call from the system address sets a root, as EIP-4788 describes.

It holds from Shapella, the fork that adds PUSH0. -/
theorem spec_set (hfork : .shapella ≤ fork)
    -- The frame may change the state.
    (hcaller : message.caller = SYSTEM_ADDRESS) (hstatic : message.isStatic = false)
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
        state evm.state := by
  have hscale := one_le_storageGasScale fork
  evm_step [CODE, CODE_NUMBER]
  evm_step [CODE, CODE_NUMBER]
  evm_step [CODE, CODE_NUMBER]
  rw [hcaller, equal_SYSTEM_ADDRESS_self]
  evm_step [CODE, CODE_NUMBER]
  evm_step [CODE, CODE_NUMBER]
  evm_step [CODE, CODE_NUMBER]
  evm_step [CODE, CODE_NUMBER]
  evm_step [CODE, CODE_NUMBER]
  evm_step [CODE, CODE_NUMBER]
  evm_step [CODE, CODE_NUMBER]
  evm_step [CODE, CODE_NUMBER]
  have hberlin : Fork.berlin ≤ fork := Nat.le_trans (by decide) hfork
  obtain ⟨s1, hs1, ho1, -, ha1, hc1, -, h1⟩ := sstore_of_account (code := CODE) (pc := 86)
    (gas := gas - 37) (rest := [mod message.blockEnv.timestamp 8191#256])
    (key := mod message.blockEnv.timestamp 8191#256) (new := message.blockEnv.timestamp)
    hberlin (by evm_code [CODE, CODE_NUMBER]) (by evm_code [CODE, CODE_NUMBER]) hstatic rfl
    (by simp only [CALL_STIPEND]; omega)
    (Nat.le_trans (sstoreTotalCost_le hberlin _ _ _ _)
      (by omega)) hacc
  refine Triple.seq h1 ?_
  refine Spec.consequence (set_tail hfork hstatic (by rw [ha1]; exact hacc)
    (Nat.le_trans (by omega)
      (Nat.sub_le_sub_left (sstoreTotalCost_le hberlin _ _ _ _) _)) _) (fun _ h => h) ?_
  rintro evm ⟨herr, hout, hs2, ho2, ha2, hc2⟩
  rw [mod_eq_timestampSlot] at hs1 ho1 hs2 ho2
  rw [add_timestampSlot] at hs2 ho2
  refine ⟨herr, hout, show WritesStorage _ _ _ _ from ⟨fun slot => ?_,
    fun o k h => by rw [ho2 o k (.inl h), ho1 o k (.inl h)], fun o => by rw [ha2, ha1],
    fun c => by rw [hc2, hc1]⟩⟩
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
    (hgas : 2200 ≤ gas) :
    SpecG fork (At CODE message 60 [idx] .empty gas state substate returnData)
      (Answer state (some (state.getStorage message.currentTarget
        (U256.toBeBytes (add 8191#256 idx))))) := by
  evm_stepG [CODE, CODE_NUMBER]
  evm_stepG [CODE, CODE_NUMBER]
  evm_stepG [CODE, CODE_NUMBER]
  refine SpecG.seq (sloadG (Nat.le_trans (by decide) hfork) (by evm_code [CODE, CODE_NUMBER])
    (by evm_code [CODE, CODE_NUMBER]) rfl (Nat.le_trans (sloadPrice_le _) (by omega))) ?_
  refine SpecG.consequence (returnWordG hfork (by evm_code [CODE, CODE_NUMBER])
    (by evm_code [CODE, CODE_NUMBER]) (by evm_code [CODE, CODE_NUMBER])
    (by evm_code [CODE, CODE_NUMBER]) (by evm_code [CODE, CODE_NUMBER])
    (by evm_code [CODE, CODE_NUMBER]) (by evm_code [CODE, CODE_NUMBER])
    (Nat.le_trans (by omega) (Nat.sub_le_sub_left (sloadPrice_le _) _))) (fun _ h => h) ?_
  exact fun evm h => h.of_readsAs ((TransactionState.ReadsAs.refl _).recordStorageRead _ _)

/-- From byte 53, the code returns the root when the word `v` of the slot is the timestamp `t`.

It reverts otherwise. -/
private theorem get_compareG {v t idx : U256} (hfork : .shapella ≤ fork)
    (hgas : 2300 ≤ gas) :
    SpecG fork (At CODE message 53 [v, t, idx] .empty gas state substate returnData)
      (Answer state (if v = t then some (state.getStorage message.currentTarget
        (U256.toBeBytes (add 8191#256 idx))) else none)) := by
  evm_stepG [CODE, CODE_NUMBER]
  evm_stepG [CODE, CODE_NUMBER]
  by_cases h : v = t
  · have hc : equal v t ≠ 0 := by simp [equal, h]
    evm_stepG [CODE, CODE_NUMBER]
    simp only [h, ite_true]
    exact get_returnG hfork (by omega)
  · have hc : equal v t = 0 := by simp [equal, h]
    evm_stepG [CODE, CODE_NUMBER]
    simp only [h, ite_false]
    exact get_revertG hfork (by decide) (by simp) (by omega)

/-- From byte 36, the code reads the word `t` of the input, and reverts when it is 0.

It then compares the word in the slot of `t` with `t`, and returns the root of `t` when equal.

It reverts otherwise. -/
private theorem get_lookupG (hfork : .shapella ≤ fork) (hgas : 5000 ≤ gas) :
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
      (Nat.le_trans (sloadPrice_le _) (by omega))) ?_
    refine SpecG.consequence (get_compareG hfork (Nat.le_trans (by omega)
      (Nat.sub_le_sub_left (sloadPrice_le _) _))) (fun _ h => h) ?_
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
    (hgas : 5100 ≤ gas) :
    SpecG fork (At CODE message 0 [] .empty gas state substate returnData)
      -- The frame returns the root that the storage holds for the input, or reverts with no output.
      --
      -- Its state reads as the state it starts from.
      (Answer state (getRoot (storageOf state message.currentTarget)
        message.data)) := by
  have hc := equal_SYSTEM_ADDRESS_of_ne hcaller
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
    exact get_lookupG hfork (by omega)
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
    (hsize : message.data.size < 2 ^ 256) (hgas : 5100 ≤ gas) :
    Spec fork (At CODE message 0 [] .empty gas state substate returnData)
      -- The frame returns the root that the storage holds for the input, or reverts with no output.
      --
      -- Its state reads as the state it starts from.
      (Answer state (getRoot (storageOf state message.currentTarget) message.data)) :=
  (specG_get hfork hcaller hsize hgas).toSpec

/-! ## The system call -/

/-- The beacon roots address is not a precompile. -/
theorem addedAt_BEACON_ROOTS_ADDRESS :
    Precompiles.addedAt BEACON_ROOTS_ADDRESS.toU256.toNat = none := by
  rw [BEACON_ROOTS_ADDRESS, EthLib.Base.toNat_toU256_toAddressMasked]
  rfl

/-- The code is not a delegation indicator: it has 97 bytes, not 23. -/
theorem delegatedAddress_CODE : delegatedAddress CODE = none := by
  simp [delegatedAddress, isValidDelegation, CODE, NatCode.size_ofNat, DELEGATION_SIZE]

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
    addedAt_BEACON_ROOTS_ADDRESS delegatedAddress_CODE trivial
    fun message _ _ hcaller htarget hstatic henv hdata hgas hacc _ => by
      subst henv hdata
      rw [← htarget]
      exact spec_set (Nat.le_trans (by decide) hfork) hcaller hstatic (htarget ▸ hacc)
        (by rw [hgas]; have := storageGasScale_le fork; simp only [SYSTEM_TRANSACTION_GAS]; omega)

/-- With no beacon roots code, the beacon roots call records its address and changes no block state.

From Pectra the history storage call follows; before Pectra the start calls end there.

This is the silent failure required by [EIP-4788][eip4788].

It holds at every fork from Dencun, with either gas meter.

[eip4788]: https://eips.ethereum.org/EIPS/eip-4788#block-processing -/
theorem startSystemCalls_of_empty {env : BlockEnvironment fork} {body : BodyState}
    {parentHash : EthLib.Base.Hash32} (hfork : .dencun ≤ fork)
    (hcode : codeAt body.block BEACON_ROOTS_ADDRESS = .ok .empty) :
    startSystemCalls env parentHash body = (do
      let mid := { body with builder := body.builder.record BEACON_ROOTS_ADDRESS id }
      if .pectra ≤ fork then do
        let out ← systemCall env mid.block HISTORY_STORAGE_ADDRESS ⟨parentHash.toArray⟩
        (mid.join out.state).mapError EvmError.state
      else pure mid) := by
  simp only [startSystemCalls_unfold, BEACON_ROOTS_CONTRACT, HISTORY_STORAGE_CONTRACT, hfork,
    ↓reduceDIte,
    systemCall_of_empty (Nat.le_trans (by decide) hfork) hcode addedAt_BEACON_ROOTS_ADDRESS,
    bind, Except.bind, BodyState.join_recordAccountRead, Except.mapError, pure, Except.pure]
  rfl

/-! ## Ring history -/

open EthLib.Base (Hash32)
open EthLib.Execution.State (BlockState)

/-- Apply the paired writes in chronological order. -/
def writeTrace (initial : U256 → U256) (events : List (U256 × ByteArray)) : U256 → U256 :=
  events.foldl (fun read event => setRoot event.1 event.2 read) initial

/-- The last event whose timestamp has the queried residue, or no event. -/
private def lastWrite : List (U256 × ByteArray) → U256 → Option (U256 × ByteArray)
  | [], _ => none
  | event :: events, query =>
    match lastWrite events query with
    | some later => some later
    | none => if timestampSlot event.1 = timestampSlot query then some event else none

/-- The timestamp half and root half of the rings are disjoint. -/
private theorem timestampSlot_ne_any_rootSlot (query timestamp : U256) :
    timestampSlot query ≠ rootSlot timestamp := by
  intro h
  have := congrArg BitVec.toNat h
  simp only [timestampSlot, rootSlot, HISTORY_BUFFER_LENGTH, BitVec.toNat_ofNat] at this
  have hquery := Nat.mod_lt query.toNat (show 0 < 8191 by decide)
  have htimestamp := Nat.mod_lt timestamp.toNat (show 0 < 8191 by decide)
  omega

/-- Two timestamps address the same root exactly when they address the same tag. -/
private theorem rootSlot_eq_iff_timestampSlot_eq (first second : U256) :
    rootSlot first = rootSlot second ↔ timestampSlot first = timestampSlot second := by
  have hf := Nat.mod_lt first.toNat (show 0 < 8191 by decide)
  have hs := Nat.mod_lt second.toNat (show 0 < 8191 by decide)
  constructor
  · intro h
    apply BitVec.eq_of_toNat_eq
    have := congrArg BitVec.toNat h
    simp only [rootSlot, timestampSlot, HISTORY_BUFFER_LENGTH, BitVec.toNat_ofNat] at *
    omega
  · intro h
    apply BitVec.eq_of_toNat_eq
    have := congrArg BitVec.toNat h
    simp only [rootSlot, timestampSlot, HISTORY_BUFFER_LENGTH, BitVec.toNat_ofNat] at *
    omega

/-- A system write changes a queried tag only when its residue matches. -/
private theorem setRoot_timestampSlot (read : U256 → U256) (timestamp query : U256)
    (input : ByteArray) :
    setRoot timestamp input read (timestampSlot query) =
      if timestampSlot timestamp = timestampSlot query then timestamp
      else read (timestampSlot query) := by
  have hdisjoint := timestampSlot_ne_any_rootSlot query timestamp
  by_cases h : timestampSlot timestamp = timestampSlot query
  · rw [setRoot, ite_eq_left h.symm, ite_eq_left h]
  · rw [setRoot, ite_eq_right (Ne.symm h), ite_eq_right hdisjoint, ite_eq_right h]

/-- The root changes under the same residue test as its tag. -/
private theorem setRoot_rootSlot (read : U256 → U256) (timestamp query : U256)
    (input : ByteArray) :
    setRoot timestamp input read (rootSlot query) =
      if timestampSlot timestamp = timestampSlot query then inputWord input
      else read (rootSlot query) := by
  have hne := (timestampSlot_ne_any_rootSlot timestamp query).symm
  by_cases h : timestampSlot timestamp = timestampSlot query
  · have hs : rootSlot query = rootSlot timestamp :=
      (rootSlot_eq_iff_timestampSlot_eq query timestamp).mpr h.symm
    rw [setRoot, ite_eq_right hne, ite_eq_left hs, ite_eq_left h]
  · have hs : rootSlot query ≠ rootSlot timestamp := fun heq =>
      h ((rootSlot_eq_iff_timestampSlot_eq query timestamp).mp heq).symm
    rw [setRoot, ite_eq_right hne, ite_eq_right hs, ite_eq_right h]

/-- Every tag and root pair is the last write for that residue, or its initial pair. -/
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

/-- The final matching event came from the trace and has the queried residue. -/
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

/-- No matching event means that every timestamp has another residue. -/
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

/-- A missed timestamp is rejected although its root cell still holds the old root. -/
theorem unwritten_collision_rejected (initial : U256 → U256)
    (timestamp : U256) (rootInput queryInput : ByteArray)
    (hcollision : timestampSlot timestamp = timestampSlot (inputWord queryInput))
    (hdifferent : timestamp ≠ inputWord queryInput) :
    writeTrace initial [(timestamp, rootInput)] (rootSlot (inputWord queryInput)) =
        inputWord rootInput ∧
      getRoot (writeTrace initial [(timestamp, rootInput)]) queryInput = none := by
  simp only [writeTrace, List.foldl_cons, List.foldl_nil]
  constructor
  · rw [setRoot_rootSlot, ite_eq_left hcollision]
  · have htag : setRoot timestamp rootInput initial
        (timestampSlot (inputWord queryInput)) = timestamp := by
      rw [setRoot_timestampSlot, ite_eq_left hcollision]
    unfold getRoot
    rw [htag]
    exact ite_eq_right (fun h => hdifferent h.2.2)

open Classical in
/-- A written root survives until a later write uses the same slot. -/
private theorem writeTrace_written_answer (initial : U256 → U256)
    (timestamp : U256) (rootInput queryInput : ByteArray)
    (hsize : queryInput.size = 32) (hquery : inputWord queryInput = timestamp)
    (hpositive : timestamp ≠ 0) (later : List (U256 × ByteArray))
    (hunique : ∀ event ∈ later, event.1 ≠ timestamp) :
    getRoot (writeTrace initial ((timestamp, rootInput) :: later)) queryInput =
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

/-- A trace rejects a timestamp absent from its writes when its initial tag is zero. -/
private theorem writeTrace_missing (initial : U256 → U256) (events : List (U256 × ByteArray))
    (input : ByteArray) (hzero : initial (timestampSlot (inputWord input)) = 0)
    (hmissed : ∀ event ∈ events, event.1 ≠ inputWord input) :
    getRoot (writeTrace initial events) input = none := by
  have hpair := writeTrace_pair events initial (inputWord input)
  unfold getRoot
  cases hlast : lastWrite events (inputWord input) with
  | none =>
    simp only [hlast] at hpair
    have htag := (congrArg Prod.fst hpair).trans hzero
    exact ite_eq_right (fun h => h.2.1 (h.2.2.symm.trans htag))
  | some event =>
    simp only [hlast] at hpair
    have htag := congrArg Prod.fst hpair
    exact ite_eq_right
      (fun h => hmissed event (lastWrite_some_mem hlast).1 (htag.symm.trans h.2.2))

/-- A 12-second schedule maps equal slot residues to equal timestamp residues, and conversely. -/
theorem timestampSlot_eq_iff_slotResidue_eq (origin first second : Nat)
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
  -- 3413 is the inverse of 12 modulo 8191.
  have inverse (n : Nat) :
      (((origin + 12 * n) % 8191) * 3413) % 8191 = (origin * 3413 + n) % 8191 := by
    rw [Nat.mod_mul_mod, Nat.add_mul]
    have h : origin * 3413 + 12 * n * 3413 = (origin * 3413 + n) + (5 * n) * 8191 := by
      omega
    rw [h, Nat.add_mul_mod_self_right]
  let offset := origin * 3413
  have unshift (n : Nat) :
      ((offset + n) % 8191 + (8191 - offset % 8191)) % 8191 = n % 8191 := by
    have hlt : offset % 8191 < 8191 := Nat.mod_lt _ (by decide)
    have h : offset % 8191 + (8191 - offset % 8191) = 8191 := by omega
    rw [Nat.mod_add_mod, Nat.add_right_comm, Nat.add_assoc, ← Nat.mod_add_mod offset,
      ← Nat.add_assoc, h]
    rw [Nat.add_mod 8191 n 8191]
    simp
  constructor
  · intro h
    have heq := congrArg BitVec.toNat h
    rw [hword first hfirst, hword second hsecond] at heq
    have hshift := congrArg (fun r : Nat => (r * 3413) % 8191) heq
    change (((origin + 12 * first) % 8191) * 3413) % 8191 =
      (((origin + 12 * second) % 8191) * 3413) % 8191 at hshift
    rw [inverse first, inverse second] at hshift
    change (offset + first) % 8191 = (offset + second) % 8191 at hshift
    exact (unshift first).symm.trans
      ((congrArg (fun r => (r + (8191 - offset % 8191)) % 8191) hshift).trans (unshift second))
  · intro h
    apply BitVec.eq_of_toNat_eq
    rw [hword first hfirst, hword second hsecond]
    simp only [Nat.add_mod origin (12 * first) 8191, Nat.add_mod origin (12 * second) 8191,
      Nat.mul_mod 12 first 8191, Nat.mul_mod 12 second 8191, h]

/-! ## Committing the parent roots -/

/-- Run each block's beacon roots call and incorporate its writes before the next call. -/
def runCommitted {f : Fork} (hfork : .dencun ≤ f) :
    BlockState → List (BlockEnvironment f) → Except EvmError BlockState
  | block, [] => .ok block
  | block, env :: envs => do
    let out ← systemCall env block BEACON_ROOTS_ADDRESS
      ⟨(env.parentBeaconBlockRoot hfork).toArray⟩
    runCommitted hfork out.block envs

/-- Each call preserves the contract and writes its timestamp and parent beacon block root. -/
theorem runCommitted_exact (hfork : .dencun ≤ fork) (initial : BlockState)
    (envs : List (BlockEnvironment fork)) (hcode : codeAt initial BEACON_ROOTS_ADDRESS = .ok CODE) :
    ∃ final, runCommitted hfork initial envs = .ok final ∧
      codeAt final BEACON_ROOTS_ADDRESS = .ok CODE ∧
      storageOf (.ofBlock final) BEACON_ROOTS_ADDRESS =
        writeTrace (storageOf (.ofBlock initial) BEACON_ROOTS_ADDRESS)
          (envs.map fun env => (env.timestamp, ⟨(env.parentBeaconBlockRoot hfork).toArray⟩)) := by
  induction envs generalizing initial with
  | nil => exact ⟨initial, rfl, hcode, rfl⟩
  | cons env envs ih =>
    let data : ByteArray := ⟨(env.parentBeaconBlockRoot hfork).toArray⟩
    obtain ⟨out, hrun, -, -, hwrites⟩ := systemCall_set (env := env) (data := data) hfork hcode
    have hnext : codeAt out.block BEACON_ROOTS_ADDRESS = .ok CODE := by
      have ha : out.state.getAccount BEACON_ROOTS_ADDRESS =
          (TransactionState.ofBlock initial).getAccount BEACON_ROOTS_ADDRESS := by
        unfold TransactionState.getAccount
        rw [hwrites.2.2.1]
      unfold codeAt SystemCallOutput.block
      dsimp only
      rw [TransactionState.getAccount_ofBlock_incorporateTxIntoBlock]
      change (out.state.incorporateTxIntoBlock.getCode
        (out.state.getAccount BEACON_ROOTS_ADDRESS).codeHash).mapError EvmError.state = _
      rw [TransactionState.getCode_incorporateTxIntoBlock, ha, hwrites.2.2.2]
      exact hcode
    have hstorage : storageOf (.ofBlock out.block) BEACON_ROOTS_ADDRESS =
        setRoot env.timestamp data (storageOf (.ofBlock initial) BEACON_ROOTS_ADDRESS) := by
      funext slot
      unfold storageOf SystemCallOutput.block
      change out.state.incorporateTxIntoBlock.getStorage BEACON_ROOTS_ADDRESS
        (U256.toBeBytes slot) = _
      rw [TransactionState.getStorage_incorporateTxIntoBlock]
      exact hwrites.1 slot
    obtain ⟨final, hfinal, hcodeFinal, hstorageFinal⟩ := ih out.block hnext
    refine ⟨final, ?_, hcodeFinal, ?_⟩
    · dsimp only [data] at hrun
      simp only [runCommitted, hrun, bind, Except.bind, hfinal]
    · simpa only [hstorage, List.map_cons, writeTrace, List.foldl_cons] using hstorageFinal

private theorem writeTrace_append (initial : U256 → U256)
    (earlier later : List (U256 × ByteArray)) :
    writeTrace initial (earlier ++ later) = writeTrace (writeTrace initial earlier) later := by
  simp only [writeTrace, List.foldl_append]

private theorem inputWord_parentRoot (root : Hash32) :
    inputWord ⟨root.toArray⟩ = U256.fromBeBytes root := by
  have h := loadWord_wordBytes (U256.fromBeBytes root)
  rw [wordBytes, U256.toBeBytes_fromBeBytes] at h
  exact h

/-! ## Reading committed roots -/

/-- The pair of error and return data specified by a beacon-root lookup. -/
private def queryResult (word : Option U256) : Option EvmError × ByteArray :=
  match word with
  | some root => (none, wordBytes root)
  | none => (some .revert, .empty)

/-- The EIP-4788 read executes under the state gas meter and returns its specified result. -/
private theorem query_state_gas (hfork : .glamsterdam ≤ fork)
    (hcaller : message.caller ≠ SYSTEM_ADDRESS)
    (htarget : message.currentTarget = BEACON_ROOTS_ADDRESS)
    (haddress : message.codeAddress = some BEACON_ROOTS_ADDRESS)
    (hprecompiles : message.txEnv.precompiles BEACON_ROOTS_ADDRESS = some BEACON_ROOTS_ADDRESS)
    (hcode : message.code = CODE) (hvalue : message.value = 0)
    (hsize : message.data.size < 2 ^ 256) (hgas : 5100 ≤ message.gas)
    (hfits : message.gas < 2 ^ 256) :
    (processMessage fork message state substate
      (StateGasMeter.start message.gas message.reservoir) (Nat.le_refl _)).map
        (fun ended => (ended.val.error, ended.val.output)) =
      .ok (queryResult
        (getRoot (storageOf state BEACON_ROOTS_ADDRESS) message.data)) := by
  have hshap : .shapella ≤ fork := Nat.le_trans (by decide) hfork
  have hspec := spec_get (state := state) (substate := substate)
    (returnData := .empty) hshap hcaller hsize hgas
  have hcovered := hspec.covered (fun low hat =>
    hat.ready supportedCode_CODE (zero_boundary CODE)) (fun low hanswer => by
    rcases hanswer with ⟨_, ha⟩
    cases hr : getRoot (storageOf state message.currentTarget) message.data with
    | none =>
      rw [hr] at ha
      exact Or.inr ha.1
    | some _ =>
      rw [hr] at ha
      exact Or.inl ha.1)
  have start : Covered (At CODE message 0 [] .empty message.gas state substate .empty)
      (startFrame message state substate (StateGasMeter.start message.gas message.reservoir)) := by
    refine ⟨startFrame message state substate message.gas, at_startFrame hcode _ _, ?_, ?_⟩
    · exact ⟨_, Nat.le_refl _, rfl⟩
    · exact hfits
  obtain ⟨_, ran, low, answer, follows, -⟩ := hcovered.runFrame
    (bound := message.gas) (runChild := processRunner fork message.gas) start (Nat.le_refl _)
  rcases follows with ⟨meter, -, rfl⟩
  have hparis : ¬ fork < .paris := Nat.not_lt.mpr (Nat.le_trans (by decide) hfork)
  have hstart : startState fork message state = state := by simp [startState, hparis]
  have hpre : precompileAddress fork message = none := by
    simp [precompileAddress, haddress, hprecompiles, Precompiles.isPrecompile,
      addedAt_BEACON_ROOTS_ADDRESS]
  have hmap := processMessage_map_val (Meter := StateGasMeter) (state := state)
    (substate := substate) (meter := StateGasMeter.start message.gas message.reservoir)
    (held := Nat.le_refl _)
    (by simp [hvalue]) hpre (by simpa only [hstart] using ran)
  have heffects :
      ((rollbackOnError state (withStateGas low meter)).error,
        (rollbackOnError state (withStateGas low meter)).output) =
      queryResult (getRoot (storageOf state BEACON_ROOTS_ADDRESS) message.data) := by
    rw [← htarget]
    rcases answer with ⟨_, ha⟩
    cases hr : getRoot (storageOf state message.currentTarget) message.data with
    | none =>
      simp only [hr] at ha
      simp [queryResult, rollbackOnError, ha.1, ha.2]
    | some word =>
      simp only [hr] at ha
      simp [queryResult, rollbackOnError, ha.1, ha.2]
  have hpair := congrArg (fun x => x.map (fun evm => (evm.error, evm.output))) hmap
  cases hp : processMessage fork message state substate
      (StateGasMeter.start message.gas message.reservoir) (Nat.le_refl _) <;>
    simpa only [hp, Except.map, heffects] using hpair
set_option maxRecDepth 10000 in
/-- A prepared read uses the code stored at the beacon-roots address. -/
private theorem query_call_state_gas {chainId : Nat} (hfork : .glamsterdam ≤ fork)
    (hcaller : message.caller ≠ SYSTEM_ADDRESS)
    (htarget : message.currentTarget = BEACON_ROOTS_ADDRESS)
    (hto : message.target = some BEACON_ROOTS_ADDRESS)
    (haddress : message.codeAddress = some BEACON_ROOTS_ADDRESS)
    (hprecompiles : message.txEnv.precompiles BEACON_ROOTS_ADDRESS = some BEACON_ROOTS_ADDRESS)
    (hcode : state.getCode (state.getAccount BEACON_ROOTS_ADDRESS).codeHash = .ok CODE)
    (hvalue : message.value = 0) (hsize : message.data.size < 2 ^ 256)
    (hgas : 5100 ≤ message.gas) (hfits : message.gas < 2 ^ 256) :
    (Transactions.processMessageCall (Meter := StateGasMeter) chainId message state substate).map
        (fun ended => (ended.error, ended.output)) =
      .ok (queryResult
        (getRoot (storageOf state BEACON_ROOTS_ADDRESS) message.data)) := by
  let first := Transactions.FirstFrame.ofMeter (Meter := StateGasMeter)
    { message with code := CODE } (state.recordAccountRead BEACON_ROOTS_ADDRESS)
    substate 0 (StateGasMeter.commit (StateGasMeter.start message.gas message.reservoir))
  have hp := Transactions.prepareFirstFrame_of_value_eq_zero (Meter := StateGasMeter)
    (chainId := chainId) (substate := substate) (paid := ∅) hto hvalue hcode
    (fun _ => delegatedAddress_CODE)
  have hg : first.message.gas = message.gas := rfl
  have hq := query_state_gas (message := first.message) (state := first.state)
    (substate := first.substate) hfork hcaller htarget haddress hprecompiles rfl hvalue
    hsize (hg.symm ▸ hgas) (hg.symm ▸ hfits)
  have hq' : (processMessage fork first.message first.state first.substate
      first.meter first.held).map (fun ended => (ended.val.error, ended.val.output)) =
      .ok (queryResult
        (getRoot (storageOf state BEACON_ROOTS_ADDRESS) message.data)) := by
    exact hq
  change _ = Except.ok first at hp
  rw [Transactions.processMessageCall_unfold, hp, hto]
  dsimp only
  cases hr : processMessage fork first.message first.state first.substate
      first.meter first.held with
  | error _ =>
    simp only [hr, Except.map] at hq'
    cases hq'
  | ok ended =>
    simp only [hr, Except.map] at hq'
    simp only [bind, Except.bind, pure, Except.pure, Except.map]
    have he : ∀ touched, ((Transactions.CallOutput.ofFrame ended.val first.refund touched).error,
        (Transactions.CallOutput.ofFrame ended.val first.refund touched).output) =
        (ended.val.error, ended.val.output) := by
      intro touched
      cases he : ended.val.error <;> simp [Transactions.CallOutput.ofFrame, he]
    rw [he]
    exact hq'

open Classical in
/-- A committed parent root survives exactly when no later slot has the same residue. -/
theorem runCommitted_sparse_canonical (hfork : .glamsterdam ≤ fork)
    (initial : BlockState) (hcode : codeAt initial BEACON_ROOTS_ADDRESS = .ok CODE)
    (earlier : List (BlockEnvironment fork)) (firstEnv : BlockEnvironment fork)
    (origin first : Nat) (hfirst : origin + 12 * first < 2 ^ 256)
    (hfirstEnv : firstEnv.timestamp = BitVec.ofNat 256 (origin + 12 * first))
    (hpositive : firstEnv.timestamp ≠ 0) (later : List (Nat × BlockEnvironment fork))
    (hslots : ∀ event ∈ later, first < event.1 ∧ origin + 12 * event.1 < 2 ^ 256 ∧
      event.2.timestamp = BitVec.ofNat 256 (origin + 12 * event.1)) :
    let hd : Fork.dencun ≤ fork := Nat.le_trans (by decide) hfork
    ∃ final, runCommitted hd initial (earlier ++ firstEnv :: later.map Prod.snd) = .ok final ∧
      codeAt final BEACON_ROOTS_ADDRESS = .ok CODE ∧
      ∀ (msg : Message fork) (sub : Substate) (chainId : Nat),
        msg.caller ≠ SYSTEM_ADDRESS → msg.currentTarget = BEACON_ROOTS_ADDRESS →
        msg.target = some BEACON_ROOTS_ADDRESS →
        msg.codeAddress = some BEACON_ROOTS_ADDRESS →
        msg.txEnv.precompiles BEACON_ROOTS_ADDRESS = some BEACON_ROOTS_ADDRESS →
        msg.value = 0 → msg.data.size = 32 → inputWord msg.data = firstEnv.timestamp →
        5100 ≤ msg.gas → msg.gas < 2 ^ 256 →
        (Transactions.processMessageCall (Meter := StateGasMeter) chainId msg
          (.ofBlock final) sub).map (fun ended => (ended.error, ended.output)) =
          .ok (if ∀ event ∈ later, event.1 % 8191 ≠ first % 8191 then
            (none, wordBytes (U256.fromBeBytes (firstEnv.parentBeaconBlockRoot hd)))
            else (some .revert, .empty)) := by
  intro hd
  let write (env : BlockEnvironment fork) : U256 × ByteArray :=
    (env.timestamp, ⟨(env.parentBeaconBlockRoot hd).toArray⟩)
  let writes := (later.map Prod.snd).map write
  have hunique : ∀ event ∈ writes, event.1 ≠ firstEnv.timestamp := by
    intro event hmem heq
    obtain ⟨env, henv, rfl⟩ := List.mem_map.mp hmem
    obtain ⟨entry, hentry, rfl⟩ := List.mem_map.mp henv
    have hs := hslots entry hentry
    change entry.2.timestamp = firstEnv.timestamp at heq
    rw [hs.2.2, hfirstEnv] at heq
    have hnat := congrArg BitVec.toNat heq
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hs.2.1, Nat.mod_eq_of_lt hfirst] at hnat
    omega
  have hresidues : (∀ event ∈ writes, timestampSlot event.1 ≠ timestampSlot firstEnv.timestamp) ↔
      ∀ event ∈ later, event.1 % 8191 ≠ first % 8191 := by
    simp only [writes, List.forall_mem_map]
    constructor <;> intro hall event hmem
    · have h := hall event hmem
      have hs := hslots event hmem
      change timestampSlot event.2.timestamp ≠ timestampSlot firstEnv.timestamp at h
      rw [hs.2.2, hfirstEnv, ne_eq,
        timestampSlot_eq_iff_slotResidue_eq origin event.1 first hs.2.1 hfirst] at h
      exact h
    · have hs := hslots event hmem
      change timestampSlot event.2.timestamp ≠ timestampSlot firstEnv.timestamp
      rw [hs.2.2, hfirstEnv, ne_eq,
        timestampSlot_eq_iff_slotResidue_eq origin event.1 first hs.2.1 hfirst]
      exact hall event hmem
  obtain ⟨final, hrun, hcodeFinal, hstorage⟩ :=
    runCommitted_exact hd initial (earlier ++ firstEnv :: later.map Prod.snd) hcode
  refine ⟨final, hrun, hcodeFinal, ?_⟩
  intro msg sub chainId hcaller htarget hto haddress hpre hvalue hsize hquery hgas hfits
  have hloaded := EthLib.Base.mapError_ok_iff.mp hcodeFinal
  rw [query_call_state_gas hfork hcaller htarget hto haddress hpre hloaded hvalue
    (by rw [hsize]; decide) hgas hfits, hstorage]
  simp only [List.map_append, List.map_cons, writeTrace_append]
  change Except.ok (queryResult (getRoot
    (writeTrace (writeTrace _ (earlier.map write)) (write firstEnv :: writes)) msg.data)) = _
  rw [writeTrace_written_answer _ firstEnv.timestamp
    ⟨(firstEnv.parentBeaconBlockRoot hd).toArray⟩ msg.data hsize hquery hpositive writes hunique]
  by_cases h : ∀ event ∈ later, event.1 % 8191 ≠ first % 8191
  · simp only [ite_eq_left h, ite_eq_left (hresidues.mpr h), inputWord_parentRoot, queryResult]
  · simp only [ite_eq_right h, ite_eq_right (fun hs => h (hresidues.mp hs)), queryResult]

/-- A committed history reverts a query for a missed timestamp whose initial tag was zero. -/
theorem runCommitted_missed_timestamp (hfork : .glamsterdam ≤ fork)
    (initial : BlockState) (envs : List (BlockEnvironment fork))
    (hcode : codeAt initial BEACON_ROOTS_ADDRESS = .ok CODE) :
    ∃ final, runCommitted (Nat.le_trans (by decide) hfork) initial envs = .ok final ∧
      codeAt final BEACON_ROOTS_ADDRESS = .ok CODE ∧
      ∀ (msg : Message fork) (sub : Substate) (chainId : Nat),
        msg.caller ≠ SYSTEM_ADDRESS → msg.currentTarget = BEACON_ROOTS_ADDRESS →
        msg.target = some BEACON_ROOTS_ADDRESS →
        msg.codeAddress = some BEACON_ROOTS_ADDRESS →
        msg.txEnv.precompiles BEACON_ROOTS_ADDRESS = some BEACON_ROOTS_ADDRESS →
        msg.value = 0 → msg.data.size < 2 ^ 256 → 5100 ≤ msg.gas → msg.gas < 2 ^ 256 →
        storageOf (.ofBlock initial) BEACON_ROOTS_ADDRESS (timestampSlot (inputWord msg.data)) =
          0 →
        (∀ env ∈ envs, env.timestamp ≠ inputWord msg.data) →
        (Transactions.processMessageCall (Meter := StateGasMeter) chainId msg
          (.ofBlock final) sub).map (fun ended => (ended.error, ended.output)) =
          .ok (some .revert, .empty) := by
  obtain ⟨final, hrun, hcodeFinal, hstorage⟩ :=
    runCommitted_exact (Nat.le_trans (by decide) hfork) initial envs hcode
  refine ⟨final, hrun, hcodeFinal, ?_⟩
  intro msg sub chainId hcaller htarget hto haddress hpre hvalue hsize hgas hfits hzero hmissed
  have hloaded := EthLib.Base.mapError_ok_iff.mp hcodeFinal
  let hd : Fork.dencun ≤ fork := Nat.le_trans (by decide) hfork
  let writes : List (U256 × ByteArray) :=
    envs.map fun env => (env.timestamp, ⟨(env.parentBeaconBlockRoot hd).toArray⟩)
  have hmissedWrite : ∀ event ∈ writes, event.1 ≠ inputWord msg.data := by
    simpa only [writes, List.forall_mem_map] using hmissed
  have hanswer := writeTrace_missing _ writes msg.data hzero hmissedWrite
  rw [query_call_state_gas hfork hcaller htarget hto haddress hpre hloaded hvalue hsize hgas hfits,
    hstorage, hanswer, queryResult]

end EthLib.Execution.Blocks.BeaconRoots
