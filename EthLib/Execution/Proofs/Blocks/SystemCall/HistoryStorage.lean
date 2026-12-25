module

public import EthLib.Execution.Proofs.Blocks.SystemCall.Contract
public import EthLib.Execution.Proofs.Blocks.Unfold
public import EthLib.Execution.Proofs.Evm.Logic.GasMonoCode

/-!
# Proofs: the history storage contract of EIP-2935 does what its EIP describes

The contract keeps the hashes of the last 8191 blocks, in a ring of 8191 storage slots.

Each operation of the EIP is a function here.

A theorem runs the code and shows that it computes that function.

The code is the 83 bytes of [EIP-2935][eip-2935-bytecode], which its deployment installs.

Source: [EIP-2935][eip-2935-contract].

[eip-2935-bytecode]: https://eips.ethereum.org/EIPS/eip-2935#bytecode
[eip-2935-contract]: https://eips.ethereum.org/EIPS/eip-2935#block-hash-history-contract
-/

@[expose] public section

namespace EthLib.Execution.Blocks.HistoryStorage

open EthLib.Base (Fork U256 Address)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.Logic
open EthLib.Execution.State (TransactionState)
open GasCosts
open EthLib.Execution.Blocks.SystemContract

/-! ## The contract -/

/-- The number of hashes that the contract keeps, 8191.

It is `HISTORY_SERVE_WINDOW` of the specification of [EIP-2935][eip-2935].

[eip-2935]: https://eips.ethereum.org/EIPS/eip-2935#specification -/
def HISTORY_SERVE_WINDOW : Nat := 8191

/-- The code of the contract as one number: its 83 bytes, the first byte highest.

The [deployment][eip-2935] input is 9 bytes of constructor, then these bytes.

Here they come in three runs of 40, 40 and 3 bytes.

[eip-2935]: https://eips.ethereum.org/EIPS/eip-2935#deployment -/
def CODE_NUMBER : Nat :=
  0x3373fffffffffffffffffffffffffffffffffffffffe14604657602036036042575f356001430381 * 256 ^ 43 +
  0x11604257611fff81430311604257611fff9006545f5260205ff35b5f5ffd5b5f35611fff60014303 * 256 ^ 3 +
  0x065500

/-- The code of the history storage contract, 83 bytes, the bytecode of [EIP-2935][eip-2935].

[eip-2935]: https://eips.ethereum.org/EIPS/eip-2935#bytecode -/
def CODE : ByteArray := NatCode.ofNat CODE_NUMBER 83

/-- The opcode scan skips PUSH data and finds only instructions supported by both meters. -/
theorem supportedCode_CODE : SupportedCode CODE = true := by
  decide +kernel

/-- The opcode scan skips PUSH data and finds only opcodes monotone in gas. -/
theorem gasMonoCode_CODE : GasMonoCode CODE = true := by
  decide +kernel

/-- The slot of the block number `n`: `n` modulo 8191. -/
def slot (n : Nat) : U256 := BitVec.ofNat 256 (n % HISTORY_SERVE_WINDOW)

/-- The storage after the hash in `input` is set in the block `number`, from the storage `read`.

The slot of the parent number holds the word of the input, and every other slot keeps its word. -/
def setHash (number : Nat) (input : ByteArray) (read : U256 → U256) (s : U256) : U256 :=
  if s = slot (number - 1) then inputWord input else read s

/-- The hash that a call in the block `number` gets for `input`, from `read`, or none to revert.

The input must be 32 bytes, and its word `n` one of the last 8191 block numbers before `number`.

The hash is then the word at the slot of `n`. -/
def getHash (number : Nat) (read : U256 → U256) (input : ByteArray) : Option U256 :=
  -- The input is a block number, read big-endian.
  if input.size = 32 ∧ (inputWord input).toNat < number ∧
      number ≤ (inputWord input).toNat + HISTORY_SERVE_WINDOW then
    some (read (slot (inputWord input).toNat))
  else none

/-! ## Words -/

/-- The word of the parent number, modulo 8191, is the slot of the parent number. -/
theorem mod_sub_eq_slot {number : Nat} (h1 : 1 ≤ number) (h2 : number < 2 ^ 256) :
    mod (sub (BitVec.ofNat 256 number) 1#256) 8191#256 = slot (number - 1) := by
  have hsub : (sub (BitVec.ofNat 256 number) 1#256).toNat = number - 1 := by
    simp only [sub, BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h2]
    omega
  simp [mod, slot, HISTORY_SERVE_WINDOW, hsub]

/-! ## A call that sets a hash -/

variable {fork : Fork} {message : Message fork} {gas : Nat} {state : TransactionState}
  {substate : Substate} {returnData : ByteArray}

/-- The slot that the code of a call from the system address computes for the block `number`.

The code computes the number less 1, modulo 8191, on words.

So the slot is below 8191 for every number, even 0. -/
def setKey (number : Nat) : U256 := mod (sub (BitVec.ofNat 256 number) 1#256) 8191#256

/-- The slot that a call from the system address writes is below 8191. -/
theorem toNat_setKey_lt (number : Nat) : (setKey number).toNat < HISTORY_SERVE_WINDOW := by
  simp only [setKey, mod, HISTORY_SERVE_WINDOW]
  split
  · simp
  · simp only [BitVec.toNat_ofNat, show (8191#256).toNat = 8191 from rfl]
    omega

/-- A call from the system address writes the word of its input at the slot of `setKey`.

It also keeps the pending code hashes. -/
private theorem specG_set_pending
    -- The fork is Shapella or later.
    (hfork : .shapella ≤ fork)
    -- The caller is the system address.
    (hcaller : message.caller = SYSTEM_ADDRESS)
    -- The frame may change the state.
    (hstatic : message.isStatic = false)
    -- The frame is not pure: a proof frame halts on CALLER, by EIP-8141.
    (hpure : message.txEnv.pure = false)
    -- The account of the contract exists.
    (hacc : (state.getAccountOptional message.currentTarget).isSome = true)
    -- The block number may be 0, but it is less than `2^256`, or NUMBER fails.
    (hbound : message.blockEnv.number < 2 ^ 256)
    -- The conservative one-counter budget is 30,000 gas before Glamsterdam and 150,000 from it.
    (hgas : 30000 * storageGasScale fork ≤ gas) :
    -- Over the steps that are monotone in gas, the frame from the first byte stops as below.
    SpecG fork (At CODE message 0 [] .empty gas state substate returnData) fun evm =>
      -- The frame stops with no error.
      evm.error = none ∧
      -- The frame has no output.
      evm.output = .empty ∧
      -- The contract holds the input word at that slot; other storage, accounts and codes stay.
      WritesStorage message.currentTarget
        (fun s => if s = setKey message.blockEnv.number then inputWord message.calldata
          else storageOf state message.currentTarget s)
        state evm.state ∧ evm.state.pendingCode = state.pendingCode := by
  have hscale := one_le_storageGasScale fork
  evm_stepG [CODE, CODE_NUMBER]
  evm_stepG [CODE, CODE_NUMBER]
  evm_stepG [CODE, CODE_NUMBER]
  rw [hcaller, equal_SYSTEM_ADDRESS_self]
  iterate 10 evm_stepG [CODE, CODE_NUMBER]
  have hberlin : Fork.berlin ≤ fork := Nat.le_trans (by decide) hfork
  -- In a frame transaction, the write records its frame, which the rest of the run ignores.
  obtain ⟨s1, hs1, ho1, -, ha1, hc1, -, hp1, h1⟩ := sstore_of_accountG_frame (code := CODE)
    (pc := 81)
    (gas := gas - 43) (rest := []) (key := setKey message.blockEnv.number)
    (new := loadWord message.calldata 0 32)
    hberlin (by evm_code [CODE, CODE_NUMBER]) (by evm_code [CODE, CODE_NUMBER]) hstatic rfl
    (by simp only [CALL_STIPEND]; omega)
    (Nat.le_trans (sstoreTotalCost_le hberlin _ _ _ _)
      (by omega)) hacc
  refine Triple.seq h1 (Triple.exists_pre fun _ =>
    Triple.pure_pre fun _ => Triple.pure_pre fun _ => ?_)
  refine SpecG.consequence (stopG (by evm_code [CODE, CODE_NUMBER])
    (by evm_code [CODE, CODE_NUMBER])) (fun _ h => h) ?_
  rintro evm ⟨-, herr, hout, -, hst, -⟩
  refine ⟨by simpa using herr, hout, show WritesStorage _ _ _ _ from ⟨fun s => ?_,
    fun o k h => by rw [hst, ho1 o k (.inl h)], fun o => by rw [hst, ha1],
    fun c => by rw [hst, hc1]⟩, by rw [hst, hp1]⟩
  unfold storageOf
  rw [hst]
  by_cases h : s = setKey message.blockEnv.number
  · subst h
    simp only [eq_self, ite_true]
    exact hs1
  · simp only [h, ite_false]
    exact ho1 _ _ (.inr fun e => h (U256.toBeBytes_inj e))


/-- A call from the system address writes the word of its input at the slot of `setKey`.

It holds from Shapella, over the steps that are monotone in gas.

The block number may be 0, but it must fit a word, or NUMBER fails. -/
theorem specG_set (hfork : .shapella ≤ fork)
    (hcaller : message.caller = SYSTEM_ADDRESS) (hstatic : message.isStatic = false)
    -- The frame is not pure: a proof frame halts on CALLER, by EIP-8141.
    (hpure : message.txEnv.pure = false)
    -- The account of the contract exists.
    (hacc : (state.getAccountOptional message.currentTarget).isSome = true)
    (hbound : message.blockEnv.number < 2 ^ 256)
    -- The conservative one-counter budget is 30,000 gas before Glamsterdam and 150,000 from it.
    (hgas : 30000 * storageGasScale fork ≤ gas) :
    SpecG fork (At CODE message 0 [] .empty gas state substate returnData) fun evm =>
      -- The frame stops with no error and no output.
      evm.error = none ∧ evm.output = .empty ∧
      -- The state then holds the word of the input at that slot of the contract.
      --
      -- It keeps the storage of every other account, the accounts and the codes.
      WritesStorage message.currentTarget
        (fun s => if s = setKey message.blockEnv.number then inputWord message.calldata
          else storageOf state message.currentTarget s)
        state evm.state :=
  SpecG.consequence (specG_set_pending hfork hcaller hstatic hpure hacc hbound hgas)
    (fun _ h => h) fun _ ⟨herr, hout, hw, _⟩ => ⟨herr, hout, hw⟩

/-- A call from the system address sets a hash, and keeps the pending code hashes. -/
private theorem spec_set_pending (hfork : .shapella ≤ fork)
    (hcaller : message.caller = SYSTEM_ADDRESS) (hstatic : message.isStatic = false)
    -- The frame is not pure: a proof frame halts on CALLER, by EIP-8141.
    (hpure : message.txEnv.pure = false)
    -- The account of the contract exists.
    (hacc : (state.getAccountOptional message.currentTarget).isSome = true)
    -- The block number is at least 1.
    (hnumber : 1 ≤ message.blockEnv.number)
    -- The block number is less than `2^256`, as the code computes on words.
    (hbound : message.blockEnv.number < 2 ^ 256)
    -- The conservative one-counter budget is 30,000 gas before Glamsterdam and 150,000 from it.
    (hgas : 30000 * storageGasScale fork ≤ gas) :
    -- From Glamsterdam, this one-counter frame is a model for the proof, not the meter of EIP-8037.
    Spec fork (At CODE message 0 [] .empty gas state substate returnData) fun evm =>
      -- The frame stops with no error.
      evm.error = none ∧
      -- The frame has no output.
      evm.output = .empty ∧
      -- The slot of the parent number holds the input word; the rest of the state stays.
      WritesStorage message.currentTarget
        (setHash message.blockEnv.number message.calldata (storageOf state message.currentTarget))
        state evm.state ∧ evm.state.pendingCode = state.pendingCode := by
  refine Spec.consequence (specG_set_pending hfork hcaller hstatic hpure hacc hbound hgas).toSpec
    (fun _ h => h) ?_
  rintro evm ⟨herr, hout, hw, hp⟩
  -- In those bounds, the slot of the code is the slot of the parent number.
  have hk : setKey message.blockEnv.number = slot (message.blockEnv.number - 1) :=
    mod_sub_eq_slot hnumber hbound
  refine ⟨herr, hout, ?_, hp⟩
  unfold setHash
  rw [← hk]
  exact hw

/-- A call from the system address sets a hash, as EIP-2935 describes.

It holds from Shapella, the fork that adds PUSH0, on a frame that may change the state. -/
theorem spec_set (hfork : .shapella ≤ fork)
    (hcaller : message.caller = SYSTEM_ADDRESS) (hstatic : message.isStatic = false)
    -- The frame is not pure: a proof frame halts on CALLER, by EIP-8141.
    (hpure : message.txEnv.pure = false)
    -- The account of the contract exists.
    (hacc : (state.getAccountOptional message.currentTarget).isSome = true)
    -- The block number is at least 1 and less than `2^256`, as the code computes on words.
    (hnumber : 1 ≤ message.blockEnv.number) (hbound : message.blockEnv.number < 2 ^ 256)
    -- The conservative one-counter budget is 30,000 gas before Glamsterdam and 150,000 from it.
    (hgas : 30000 * storageGasScale fork ≤ gas) :
    -- From Glamsterdam, this one-counter frame is a model for the proof, not the meter of EIP-8037.
    Spec fork (At CODE message 0 [] .empty gas state substate returnData) fun evm =>
      -- The frame stops with no error and no output.
      evm.error = none ∧ evm.output = .empty ∧
      -- The state then holds the storage after the input is set in the block, at the contract.
      --
      -- It keeps the storage of every other account, the accounts and the codes.
      WritesStorage message.currentTarget
        (setHash message.blockEnv.number message.calldata (storageOf state message.currentTarget))
        state evm.state :=
  Spec.consequence (spec_set_pending hfork hcaller hstatic hpure hacc hnumber hbound hgas)
    (fun _ h => h) fun _ ⟨herr, hout, hw, _⟩ => ⟨herr, hout, hw⟩

/-! ## A call that gets a hash -/

/-- SUB of a word `n` from a number at least `n` gives their difference. -/
private theorem toNat_sub_of_le {number : Nat} {n : U256} (hle : n.toNat ≤ number)
    (hbound : number < 2 ^ 256) : (sub (BitVec.ofNat 256 number) n).toNat = number - n.toNat := by
  simp only [sub, BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbound]
  rw [show 2 ^ 256 - n.toNat + number = (number - n.toNat) + 2 ^ 256 by omega, Nat.add_mod_right,
    Nat.mod_eq_of_lt (by omega)]

/-- MOD by 8191 gives the slot of a number. -/
theorem mod_eq_slot (n : U256) : mod n 8191#256 = slot n.toNat := by
  simp [mod, slot, HISTORY_SERVE_WINDOW]

/-- JUMPDEST, PUSH0, PUSH0 and REVERT, at byte 66, revert with no output. -/
theorem get_revertG {stack : List U256} (hfork : .shapella ≤ fork)
    (hstack : stack.length ≤ 4) (hgas : 10 ≤ gas) :
    SpecG fork (At CODE message 66 stack .empty gas state substate returnData)
      (Answer state none) := by
  evm_stepG [CODE, CODE_NUMBER]
  exact revertEmptyG hfork (by evm_code [CODE, CODE_NUMBER]) (by evm_code [CODE, CODE_NUMBER])
    (by evm_code [CODE, CODE_NUMBER]) (by evm_code [CODE, CODE_NUMBER])
    (by simp only [STACK_LIMIT]; omega) (by omega)

/-- From byte 54, the code reads the slot of the number `n` and returns its word. -/
private theorem get_loadG {n : U256} (hfork : .shapella ≤ fork) (hgas : 2300 ≤ gas)
    (hpure : message.txEnv.pure = false) :
    SpecG fork (At CODE message 54 [n] .empty gas state substate returnData)
      (Answer state (some (storageOf state message.currentTarget (slot n.toNat)))) := by
  evm_stepG [CODE, CODE_NUMBER]
  evm_stepG [CODE, CODE_NUMBER]
  evm_stepG [CODE, CODE_NUMBER]
  rw [mod_eq_slot]
  refine SpecG.seq (sloadG (code := CODE) (pc := 59) (gas := gas - 11) (key := slot n.toNat)
    (rest := []) (Nat.le_trans (by decide) hfork) (by evm_code [CODE, CODE_NUMBER])
    (by evm_code [CODE, CODE_NUMBER]) rfl (Nat.le_trans (sloadPrice_le _) (by omega)) hpure) ?_
  refine SpecG.consequence (returnWordG hfork (by evm_code [CODE, CODE_NUMBER])
    (by evm_code [CODE, CODE_NUMBER]) (by evm_code [CODE, CODE_NUMBER])
    (by evm_code [CODE, CODE_NUMBER]) (by evm_code [CODE, CODE_NUMBER])
    (by evm_code [CODE, CODE_NUMBER]) (by evm_code [CODE, CODE_NUMBER])
    (Nat.le_trans (by omega) (Nat.sub_le_sub_left (sloadPrice_le _) _))) (fun _ h => h) ?_
  exact fun evm h => h.of_readsAs ((TransactionState.ReadsAs.refl _).recordStorageRead _ _)

/-- A call gets no hash for an input that is not 32 bytes, and otherwise checks its number. -/
theorem getHash_eq
    -- The block number of the call, the storage it reads and its input.
    (number : Nat) (read : U256 → U256) (input : ByteArray) :
    -- The hash of the input is none unless the input has 32 bytes.
    getHash number read input = if input.size = 32 then
      -- It is none unless the input word is less than the block number.
      (if (inputWord input).toNat < number then
        -- It is none unless the block number is at most the input word plus 8191.
        (if number ≤ (inputWord input).toNat + HISTORY_SERVE_WINDOW then
          -- Then it is the word at the slot of the input word.
          some (read (slot (inputWord input).toNat))
        else none)
      else none)
    else none := by
  unfold getHash
  by_cases h1 : input.size = 32 <;> by_cases h2 : (inputWord input).toNat < number <;>
    by_cases h3 : number ≤ (inputWord input).toNat + HISTORY_SERVE_WINDOW <;> simp [h1, h2, h3]

/-- A call from an address other than the system address gets a hash. -/
theorem specG_get
    -- The fork is Shapella or later.
    (hfork : .shapella ≤ fork)
    -- The caller is not the system address.
    (hcaller : message.caller ≠ SYSTEM_ADDRESS)
    -- The block number is at least 1.
    (hnumber : 1 ≤ message.blockEnv.number)
    -- The block number is less than `2^256`.
    (hbound : message.blockEnv.number < 2 ^ 256)
    -- The input has fewer than `2^256` bytes.
    (hsize : message.calldata.size < 2 ^ 256)
    -- The frame has at least 5,000 gas.
    -- The frame is not pure: a proof frame halts on CALLER, by EIP-8141.
    (hgas : 5000 ≤ gas)
    (hpure : message.txEnv.pure = false) :
    -- Over the steps that are monotone in gas, the frame from the first byte stops as below.
    SpecG fork (At CODE message 0 [] .empty gas state substate returnData)
      -- It returns the stored hash or reverts with no output, and its state reads as at the start.
      (Answer state (getHash message.blockEnv.number
        (storageOf state message.currentTarget) message.calldata)) := by
  have hc := equal_SYSTEM_ADDRESS_of_ne hcaller
  iterate 9 evm_stepG [CODE, CODE_NUMBER]
  rw [getHash_eq]
  simp only [inputWord]
  by_cases h : message.calldata.size = 32
  · have hs : sub (BitVec.ofNat 256 message.calldata.size) 32#256 = 0 := by rw [h]; rfl
    iterate 8 evm_stepG [CODE, CODE_NUMBER]
    have hpar : (sub (BitVec.ofNat 256 message.blockEnv.number) 1#256).toNat =
        message.blockEnv.number - 1 := toNat_sub_of_le (by simpa using hnumber) hbound
    simp only [h, ite_true]
    by_cases hlt : (loadWord message.calldata 0 32).toNat < message.blockEnv.number
    · have hc1 : greaterThan (loadWord message.calldata 0 32)
          (sub (BitVec.ofNat 256 message.blockEnv.number) 1#256) = 0 := by
        rw [greaterThan, ite_eq_right_iff, hpar]
        intro e
        exact absurd e (by omega)
      iterate 8 evm_stepG [CODE, CODE_NUMBER]
      have hdiff := toNat_sub_of_le (n := loadWord message.calldata 0 32) (Nat.le_of_lt hlt) hbound
      simp only [hlt, ite_true]
      by_cases hle : message.blockEnv.number ≤
          (loadWord message.calldata 0 32).toNat + HISTORY_SERVE_WINDOW
      · have hc2 : greaterThan (sub (BitVec.ofNat 256 message.blockEnv.number)
            (loadWord message.calldata 0 32)) 8191#256 = 0 := by
          rw [greaterThan, ite_eq_right_iff, hdiff]
          simp only [BitVec.toNat_ofNat, HISTORY_SERVE_WINDOW] at hle ⊢
          omega
        evm_stepG [CODE, CODE_NUMBER]
        simp only [hle, ite_true]
        exact get_loadG hfork (by omega) hpure
      · have hc2 : greaterThan (sub (BitVec.ofNat 256 message.blockEnv.number)
            (loadWord message.calldata 0 32)) 8191#256 ≠ 0 := by
          rw [greaterThan, hdiff]
          simp only [BitVec.toNat_ofNat, HISTORY_SERVE_WINDOW] at hle ⊢
          have hgt : message.blockEnv.number - (loadWord message.calldata 0 32).toNat >
              8191 % 2 ^ 256 := by omega
          simp [hgt]
        evm_stepG [CODE, CODE_NUMBER]
        simp only [hle, ite_false]
        exact get_revertG hfork (by simp) (by omega)
    · have hc1 : greaterThan (loadWord message.calldata 0 32)
          (sub (BitVec.ofNat 256 message.blockEnv.number) 1#256) ≠ 0 := by
        rw [greaterThan, hpar]
        have hgt : (loadWord message.calldata 0 32).toNat > message.blockEnv.number - 1 := by omega
        simp [hgt]
      evm_stepG [CODE, CODE_NUMBER]
      evm_stepG [CODE, CODE_NUMBER]
      simp only [hlt, ite_false]
      exact get_revertG hfork (by simp) (by omega)
  · have hs : sub (BitVec.ofNat 256 message.calldata.size) 32#256 ≠ 0 := by
      intro e
      have := congrArg BitVec.toNat e
      simp [sub, BitVec.toNat_sub, Nat.mod_eq_of_lt hsize] at this
      omega
    evm_stepG [CODE, CODE_NUMBER]
    simp only [h, ite_false]
    exact get_revertG hfork (by simp) (by omega)

/-- A call from an address other than the system address changes no state, up to its reads.

It holds from Shapella for every input, over the steps that are monotone in gas.

The block number may be 0, but it must fit a word, or NUMBER fails.

Its state reads as the state it starts from. -/
theorem specG_reads (hfork : .shapella ≤ fork)
    (hcaller : message.caller ≠ SYSTEM_ADDRESS) (hbound : message.blockEnv.number < 2 ^ 256)
    (hgas : 5000 ≤ gas)
    -- The frame is not pure: a proof frame halts on CALLER, by EIP-8141.
    (hpure : message.txEnv.pure = false) :
    SpecG fork (At CODE message 0 [] .empty gas state substate returnData)
      fun evm => TransactionState.ReadsAs evm.state state := by
  have hc := equal_SYSTEM_ADDRESS_of_ne hcaller
  -- Each way out of the code answers, and an answer reads as the state.
  have load : ∀ {n : U256} {g : Nat}, 2300 ≤ g →
      SpecG fork (At CODE message 54 [n] .empty g state substate returnData)
        fun evm => TransactionState.ReadsAs evm.state state := fun hg =>
    SpecG.consequence (get_loadG hfork hg hpure) (fun _ h => h) fun _ h => h.1
  have revert : ∀ {stack : List U256} {g : Nat}, stack.length ≤ 4 → 10 ≤ g →
      SpecG fork (At CODE message 66 stack .empty g state substate returnData)
        fun evm => TransactionState.ReadsAs evm.state state := fun hl hg =>
    SpecG.consequence (get_revertG hfork hl hg) (fun _ h => h) fun _ h => h.1
  iterate 9 evm_stepG [CODE, CODE_NUMBER]
  by_cases hs : sub (BitVec.ofNat 256 message.calldata.size) 32#256 = 0
  · iterate 8 evm_stepG [CODE, CODE_NUMBER]
    by_cases hc1 : greaterThan (loadWord message.calldata 0 32)
        (sub (BitVec.ofNat 256 message.blockEnv.number) 1#256) = 0
    · iterate 8 evm_stepG [CODE, CODE_NUMBER]
      by_cases hc2 : greaterThan (sub (BitVec.ofNat 256 message.blockEnv.number)
          (loadWord message.calldata 0 32)) 8191#256 = 0
      · evm_stepG [CODE, CODE_NUMBER]
        exact load (by omega)
      · evm_stepG [CODE, CODE_NUMBER]
        exact revert (by simp) (by omega)
    · evm_stepG [CODE, CODE_NUMBER]
      evm_stepG [CODE, CODE_NUMBER]
      exact revert (by simp) (by omega)
  · evm_stepG [CODE, CODE_NUMBER]
    exact revert (by simp) (by omega)

/-- A call from an address other than the system address gets a hash, as EIP-2935 describes. -/
theorem spec_get
    -- The fork is Shapella or later.
    (hfork : .shapella ≤ fork)
    -- The caller is not the system address.
    (hcaller : message.caller ≠ SYSTEM_ADDRESS)
    -- The block number is at least 1.
    (hnumber : 1 ≤ message.blockEnv.number)
    -- The block number is less than `2^256`.
    (hbound : message.blockEnv.number < 2 ^ 256)
    -- The input has fewer than `2^256` bytes, which the size word of the EVM can hold.
    (hsize : message.calldata.size < 2 ^ 256)
    -- The frame has at least 5,000 gas.
    -- The frame is not pure: a proof frame halts on CALLER, by EIP-8141.
    (hgas : 5000 ≤ gas)
    (hpure : message.txEnv.pure = false) :
    -- One counter meters the run; from Glamsterdam, a run with no error carries to the state meter.
    Spec fork (At CODE message 0 [] .empty gas state substate returnData)
      -- It returns the stored hash or reverts with no output, and its state reads as at the start.
      (Answer state (getHash message.blockEnv.number (storageOf state message.currentTarget)
        message.calldata)) :=
  (specG_get hfork hcaller hnumber hbound hsize hgas hpure).toSpec

/-! ## Calls to the history storage contract -/

/-- The history storage address is not a precompile. -/
theorem addedAt_HISTORY_STORAGE_ADDRESS :
    Precompiles.addedAt HISTORY_STORAGE_ADDRESS.toU256.toNat = none := by
  rw [HISTORY_STORAGE_ADDRESS, EthLib.Base.Address.toNat_toU256_ofNat]
  rfl

/-- The history storage address is not a protocol verifier. -/
theorem isProtocolVerifier_HISTORY_STORAGE_ADDRESS :
    isProtocolVerifier fork HISTORY_STORAGE_ADDRESS = false :=
  isProtocolVerifier_of_mem_SYSTEM_CONTRACTS (contract := HISTORY_STORAGE_CONTRACT)
    (by simp [SYSTEM_CONTRACTS])

/-- The code is not a delegation indicator: it has 83 bytes, not 23. -/
theorem delegatedAddress_CODE {fork : EthLib.Base.Fork} : delegatedAddress fork CODE = none := by
  simp [delegatedAddress, isDelegation, isValidDelegation, isEcdsaDisabledDelegation, CODE,
    NatCode.size_ofNat, DELEGATION_SIZE]

/-- Before Glamsterdam, a direct call to the contract returns the read of EIP-2935. -/
theorem processMessageCall_query_of_lt_glamsterdam
    -- The chain identifier and any set of paid writes.
    {chainId : Nat} (paid : Std.ExtTreeSet Address)
    -- From Shapella, the code runs as written: it uses the PUSH0 instruction of that fork.
    (hfork : .shapella ≤ fork)
    -- Before Glamsterdam, a transaction runs with the one-counter meter of this statement.
    (_hglam : fork < .glamsterdam)
    -- The caller is not the system address, so the code takes its read path.
    (hcaller : message.caller ≠ SYSTEM_ADDRESS)
    -- The message reads storage at the history storage address.
    (htarget : message.currentTarget = HISTORY_STORAGE_ADDRESS)
    -- The call goes to the contract.
    (hto : message.target = some HISTORY_STORAGE_ADDRESS)
    -- Its code address is the contract address.
    (haddress : message.codeAddress = some HISTORY_STORAGE_ADDRESS)
    -- The transaction maps this address to itself in its table of precompiles.
    (hprecompiles :
      message.txEnv.precompiles HISTORY_STORAGE_ADDRESS = some HISTORY_STORAGE_ADDRESS)
    -- The account holds the code of EIP-2935.
    (hcode : state.getAccountCode HISTORY_STORAGE_ADDRESS = .ok CODE)
    -- The call sends no value.
    (hvalue : message.value = 0)
    -- The frame is not pure: a proof frame halts on CALLER, by EIP-8141.
    (hpure : message.txEnv.pure = false)
    -- The block number is positive.
    (hnumber : 1 ≤ message.blockEnv.number)
    -- The NUMBER opcode reads the block number without truncation.
    (hbound : message.blockEnv.number < 2 ^ 256)
    -- The input length fits in a word.
    (hsize : message.calldata.size < 2 ^ 256)
    -- The call has at least 5,000 gas, a bound that covers every read path.
    (hgas : 5000 ≤ message.gas) :
    -- With no authorizations, the call returns the stored word or reverts with no output.
    (Transactions.processMessageCall (Meter := Nat) chainId message state substate [] paid).map
        (fun out => (out.error, out.output)) =
      .ok (readResult (getHash message.blockEnv.number (storageOf state HISTORY_STORAGE_ADDRESS)
        message.calldata)) := by
  refine processMessageCall_answer (Nat.le_trans (by decide) hfork) hto hcode
    (fun _ => delegatedAddress_CODE) ?_ ?_ hvalue ?_
  -- Before Glamsterdam, so before Hegotá, no address is a protocol verifier.
  · simp [haddress, Option.filter, isProtocolVerifier]
    exact fun h =>
      absurd h (Nat.not_le_of_lt (Nat.lt_trans _hglam (by decide : Fork.glamsterdam < Fork.hegota)))
  · simp [precompileAddress, haddress, hprecompiles, Precompiles.isPrecompile,
      addedAt_HISTORY_STORAGE_ADDRESS]
  · rw [← htarget]
    exact spec_get hfork hcaller hnumber hbound hsize hgas hpure

/-- From Pectra, a system call to the contract sets a hash, with the gas meter of its fork. -/
theorem systemCall_set
    -- The block environment, the block state, and the data, which a block sets to its parent hash.
    {env : BlockEnvironment fork} {block : State.BlockState} {data : ByteArray}
    -- The fork is Pectra or later.
    (hfork : .pectra ≤ fork)
    -- The account at the history storage address must hold the code of EIP-2935.
    (hcode : (TransactionState.ofBlock block).getAccountCode HISTORY_STORAGE_ADDRESS = .ok CODE)
    -- The block number is at least 1.
    (hnumber : 1 ≤ env.number)
    -- The block number is less than `2^256`.
    (hbound : env.number < 2 ^ 256) :
    -- The call succeeds with a result `out`, whatever its data.
    ∃ out, systemCall env block HISTORY_STORAGE_ADDRESS data = .ok out ∧
      -- The call ends with no error.
      out.error = none ∧
      -- The call has no output.
      out.returnData = .empty ∧
      -- The slot of the parent number holds the data word, zero-padded; the rest stays.
      WritesStorage HISTORY_STORAGE_ADDRESS
        (setHash env.number data (storageOf (.ofBlock block) HISTORY_STORAGE_ADDRESS))
        (.ofBlock block) out.postState :=
  systemCall_of_writesStorage (P := fun _ => True) (fun _ => .empty) _
    (Nat.le_trans (by decide) hfork) (fun _ => supportedCode_CODE) hcode
    (by simp [CODE, NatCode.size_ofNat])
    addedAt_HISTORY_STORAGE_ADDRESS isProtocolVerifier_HISTORY_STORAGE_ADDRESS
    delegatedAddress_CODE trivial
    fun message _ _ hcaller htarget hstatic henv hdata hpure hgas hacc _ => by
      subst henv hdata
      rw [← htarget]
      exact Spec.consequence (spec_set_pending (Nat.le_trans (by decide) hfork) hcaller hstatic
        hpure (htarget ▸ hacc) hnumber hbound (by
          rw [hgas]
          have := storageGasScale_le fork
          simp only [SYSTEM_TRANSACTION_GAS]
          omega)) (fun _ h => h) fun _ ⟨herr, hout, hw, hp⟩ => ⟨herr, hout, hw, fun _ => hp⟩

/-- Empty history storage code keeps the body after the beacon call and records the address.

This is the silent failure required by [EIP-2935][eip2935].

[eip2935]: https://eips.ethereum.org/EIPS/eip-2935#block-processing -/
theorem startSystemCalls_of_empty
    -- The environment, the bodies before and after the beacon call, its output, the parent hash.
    {env : BlockEnvironment fork} {body mid : BodyState}
    {out : SystemCallOutput} {parentHash : EthLib.Base.Hash32}
    -- The fork is Pectra or later, with either gas meter.
    (hfork : .pectra ≤ fork)
    -- The system call to the beacon roots contract with the parent beacon root returns `out`.
    (hbeacon : systemCall env body.blockState BEACON_ROOTS_ADDRESS
      ⟨(env.parentBeaconBlockRoot (Nat.le_trans (by decide) hfork)).toArray⟩ = .ok out)
    -- Joining the state of that call to the body gives `mid`.
    (hjoin : body.joinCall out.postState = .ok mid)
    -- The history storage code is empty in `mid`, not necessarily before the beacon call.
    (hcode : (TransactionState.ofBlock mid.blockState).getAccountCode HISTORY_STORAGE_ADDRESS =
        .ok .empty) :
    -- The calls that start the block give `mid` with the history storage address recorded.
    startSystemCalls env parentHash body =
      .ok { mid with
        accessListBuilder := mid.accessListBuilder.modifyRecord HISTORY_STORAGE_ADDRESS id } := by
  have hdencun : .dencun ≤ fork := Nat.le_trans (by decide) hfork
  simp only [startSystemCalls_unfold, BEACON_ROOTS_CONTRACT,
    HISTORY_STORAGE_CONTRACT, hdencun, ↓reduceDIte, hbeacon, bind, Except.bind, hjoin,
    Except.mapError, hfork, ↓reduceIte,
    systemCall_of_empty (Nat.le_trans (by decide) hfork) hcode addedAt_HISTORY_STORAGE_ADDRESS
      isProtocolVerifier_HISTORY_STORAGE_ADDRESS,
    BodyState.joinCall_recordAccountRead]

end EthLib.Execution.Blocks.HistoryStorage
