module

public import EthLib.Execution.Proofs.Blocks.SystemCall.RequestQueue

/-!
# Proofs: how the registration contracts of EIP-8483 turn a call away or disable their queue

The [validator contract][v] and the [builder contract][b] run the code that EIP-8483 gives.

A call from an address other than the system address reverts with no output when it sends ether.

It also reverts while the queue is disabled, or when its input has none of the sizes of the EIP.

A registration whose data starts with 32 zero bytes reverts, as does a consolidation without them.

A call from the system address with input disables the queue and returns nothing.

[v]: https://github.com/ethereum/EIPs/blob/f47b12ce76f518c65223aa782e7defa3f8bf5e9e/EIPS/eip-8483.md#pq-registration-request-contract
[b]: https://github.com/ethereum/EIPs/blob/f47b12ce76f518c65223aa782e7defa3f8bf5e9e/EIPS/eip-8483.md#builder-pq-registration-request-contract
-/

@[expose] public section

namespace EthLib.Execution.Blocks.PqRegistration

open EthLib.Base (Fork U256 Address byteAtOrZero)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.Logic
open EthLib.Execution.State (TransactionState)
open EthLib.Execution.Blocks.SystemContract (Answer WritesStorage storageOf)
open EthLib.Execution.Blocks.RequestQueue (setSlot RevertCode sload_then sstore_then)
open EthLib.Execution.Blocks.SystemContract (equal_SYSTEM_ADDRESS_self equal_SYSTEM_ADDRESS_of_ne)

/-- The word that disables the queue in slot 0, `2^256 - 1`.

It is `INHIBITOR` of the shared constants of [EIP-8483][eip-8483].

[eip-8483]: https://github.com/ethereum/EIPs/blob/f47b12ce76f518c65223aa782e7defa3f8bf5e9e/EIPS/eip-8483.md#shared -/
def INHIBITOR : U256 := RequestQueue.EXCESS_INHIBITOR

variable {fork : Fork} {message : Message fork} {gas : Nat} {state : TransactionState}
  {substate : Substate} {returnData : ByteArray}

/-! ## The codes as numbers -/

/-- A size below `2^256` that is not `n` gives a size word that is not the word of `n`. -/
private theorem sizeWord_ne {size n : Nat} (h : size ≠ n) (hsize : size < 2 ^ 256)
    (hn : n < 2 ^ 256) : BitVec.ofNat 256 size ≠ BitVec.ofNat 256 n := fun e => h <| by
  have := congrArg BitVec.toNat e
  rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsize, Nat.mod_eq_of_lt hn] at this

/-! ### The code of the validator contract -/

/-- The code of the validator contract as one number, in runs of at most 32 bytes.

The proof restates the code of the spec file as that number, and checks it against that file.

So a new code there breaks this proof. -/
private theorem validator_code_eq :
    -- The runtime code is the number below, read as 547 bytes.
    VALIDATOR_PQ_REGISTRATION_CODE = NatCode.ofNat (
    ((((0x3373ff * 256 ^ 32 +
    0xfffffffffffffffffffffffffffffffffffffe1461015a573461021f575f547f) * 256 ^ 96 +
    (0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff * 256 ^ 64 +
    (0x1461021f573661095a146064573660801861021f5760303561021f575f610113 * 256 ^ 32 +
    0x565b6030351561021f577fb9052fef9c1d7bf181bb4b7cc035611927d16315c9))) * 256 ^ 192 +
    ((0x8efa9cb0ab1b20d9ce53335f524660205260585f60403760985f2060e45263de * 256 ^ 64 +
    (0x8f50a160e01b5f52606060045260c06024526101206044526028606452602860 * 256 ^ 32 +
    0x30608437602860c4526108d8610124526108d860826101443760205f610a245f)) * 256 ^ 96 +
    (0x73f6cc809047689a1adf3cee4f53d6f1aa980c84835afa153d602018175f5160 * 256 ^ 64 +
    (0x01181761021f5760803560f01c60f01b5b600354806005026004019133178255 * 256 ^ 32 +
    0x906001015f358155600101602035815560010160403581556001016060359055)))) * 256 ^ 224 +
    ((0x3360601b5f5260825f60143760965fa0600101600355005b366101fa57600354 * 256 ^ 64 +
    (0x600254808203806104001161017657506104005b5f5b8181146101d457828101 * 256 ^ 32 +
    0x6005026004018160960281548060601b8252805f1a826095015360011a816094)) * 256 ^ 128 +
    ((0x0153601401816001015481526020018160020154815260200181600301548152 * 256 ^ 32 +
    0x60200190600401549052600101610178565b91018092146101e6579060025561) * 256 ^ 64 +
    (0x01f1565b90505f6002555f6003555b5f5f556096025ff35b7fffffffffffffff * 256 ^ 32 +
    0xffffffffffffffffffffffffffffffffffffffffffffffffff5f55005b5f5ffd))))) 547 :=
  -- The runs are joined in a balanced tree of sums, so the kernel compares small numbers.
  (NatCode.toBE_toArray_eq_ofNat 547 _).trans
    (congrArg (NatCode.ofNat · 547) (by decide +kernel))

attribute [local irreducible] VALIDATOR_PQ_REGISTRATION_CODE

/-- The revert block of the code. -/
private theorem validator_revert : RevertCode VALIDATOR_PQ_REGISTRATION_CODE 543 := by
  constructor
  case lt => decide
  case end_lt => simp [validator_code_eq, NatCode.size_ofNat]
  case dest => evm_dest [validator_code_eq]
  all_goals evm_code [validator_code_eq]

/-- A call from another address passes the caller check for 21 gas, and goes on from byte 27. -/
private theorem validator_user_start {Q : Evm fork Nat → Prop}
    -- The caller is not the system address.
    (hcaller : message.caller ≠ SYSTEM_ADDRESS)
    -- The frame has at least 21 gas.
    (hgas : 21 ≤ gas)
    -- The run from byte 27, with 21 gas less, meets the goal.
    (next : Spec fork
      (At VALIDATOR_PQ_REGISTRATION_CODE message 27 [] .empty (gas - 21)
        state substate returnData) Q) :
    -- So does the run from byte 0.
    Spec fork (At VALIDATOR_PQ_REGISTRATION_CODE message 0 [] .empty gas state substate returnData)
      Q := by
  have hc := equal_SYSTEM_ADDRESS_of_ne hcaller
  iterate 5 evm_step [validator_code_eq]
  exact next

/-- A call that sends no ether goes on from byte 32. -/
private theorem validator_free_start {Q : Evm fork Nat → Prop}
    -- The caller is not the system address.
    (hcaller : message.caller ≠ SYSTEM_ADDRESS)
    -- The call sends no ether.
    (hvalue : message.value = 0)
    -- The frame has at least 36 gas.
    (hgas : 36 ≤ gas)
    -- The run from byte 32, with 36 gas less, meets the goal.
    (next : Spec fork
      (At VALIDATOR_PQ_REGISTRATION_CODE message 32 [] .empty (gas - 36)
        state substate returnData) Q) :
    -- So does the run from byte 0.
    Spec fork (At VALIDATOR_PQ_REGISTRATION_CODE message 0 [] .empty gas state substate returnData)
      Q := by
  refine validator_user_start hcaller (by omega) ?_
  iterate 3 evm_step [validator_code_eq]
  exact next

/-- While the queue is open, such a call goes on from byte 72, with the read of slot 0. -/
private theorem validator_open_start {Q : Evm fork Nat → Prop}
    -- The fork is Shapella or later, so PUSH0 runs.
    (hfork : .shapella ≤ fork)
    -- The caller is not the system address.
    (hcaller : message.caller ≠ SYSTEM_ADDRESS)
    -- The call sends no ether.
    (hvalue : message.value = 0)
    -- Slot 0 does not hold the word that disables the queue.
    (hopen : storageOf state message.currentTarget 0 ≠ INHIBITOR)
    -- The frame has at least 2,200 gas.
    (hgas : 2200 ≤ gas)
    -- The run from byte 72 meets the goal, with slot 0 read and at most 2,200 gas spent.
    (next : ∀ g ss, gas ≤ g + 2200 →
      Spec fork (At VALIDATOR_PQ_REGISTRATION_CODE message 72 [] .empty g
        (state.recordStorageRead message.currentTarget (U256.toBeBytes 0)) ss returnData) Q) :
    -- So does the run from byte 0.
    Spec fork (At VALIDATOR_PQ_REGISTRATION_CODE message 0 [] .empty gas state substate returnData)
      Q := by
  refine validator_free_start hcaller hvalue (by omega) ?_
  evm_step [validator_code_eq]
  refine sload_then (Nat.le_trans (by decide) hfork) (by evm_code [validator_code_eq])
    (by evm_code [validator_code_eq]) (by omega) fun g ss hg _ => ?_
  have hz : equal (BitVec.ofNat 256 (2 ^ 256 - 1))
      (storageOf state message.currentTarget 0) = 0 :=
    ite_eq_right fun h => hopen h.symm
  simp only [Nat.reducePow, Nat.reduceSub] at hz
  iterate 4 evm_step [validator_code_eq]
  exact next _ _ (by omega)

/-! ## The validator contract -/

/-- A call from another address that sends ether to the validator contract reverts. -/
theorem validator_reverts_of_value_ne_zero
    -- The fork is Shapella or later, so PUSH0 runs.
    (hfork : .shapella ≤ fork)
    -- The caller is not the system address.
    (hcaller : message.caller ≠ SYSTEM_ADDRESS)
    -- The call sends ether.
    (hvalue : message.value ≠ 0)
    -- The frame has at least 100 gas.
    (hgas : 100 ≤ gas) :
    -- The call reverts with no output, and its state reads as at the start.
    Spec fork (At VALIDATOR_PQ_REGISTRATION_CODE message 0 [] .empty gas state substate returnData)
      (Answer state none) := by
  refine validator_user_start hcaller (by omega) ?_
  iterate 2 evm_step [validator_code_eq]
  exact validator_revert.jumpi hfork (by evm_code [validator_code_eq])
    (by evm_code [validator_code_eq]) hvalue (by simp) (by omega)

/-- A call from another address to the validator contract reverts while its queue is disabled. -/
theorem validator_reverts_of_inhibited
    -- The fork is Shapella or later, so PUSH0 runs.
    (hfork : .shapella ≤ fork)
    -- The caller is not the system address.
    (hcaller : message.caller ≠ SYSTEM_ADDRESS)
    -- The call sends no ether.
    (hvalue : message.value = 0)
    -- Slot 0 holds the word that disables the queue.
    (hinhibited : storageOf state message.currentTarget 0 = INHIBITOR)
    -- The frame has at least 2,300 gas.
    (hgas : 2300 ≤ gas) :
    -- The call reverts with no output, and its state reads as at the start.
    Spec fork (At VALIDATOR_PQ_REGISTRATION_CODE message 0 [] .empty gas state substate returnData)
      (Answer state none) := by
  refine validator_free_start hcaller hvalue (by omega) ?_
  evm_step [validator_code_eq]
  refine sload_then (Nat.le_trans (by decide) hfork)
    (by evm_code [validator_code_eq])
    (by evm_code [validator_code_eq]) (by omega) fun g ss hg _ => ?_
  have hz : equal (BitVec.ofNat 256 (2 ^ 256 - 1))
      (storageOf state message.currentTarget 0) ≠ 0 := by
    rw [hinhibited]; decide
  simp only [Nat.reducePow, Nat.reduceSub] at hz
  iterate 3 evm_step [validator_code_eq]
  exact Spec.consequence (validator_revert.jumpi hfork
    (by evm_code [validator_code_eq])
    (by evm_code [validator_code_eq]) hz (by simp) (by omega))
    (fun _ h => h)
    fun _ h => h.of_readsAs ((TransactionState.ReadsAs.refl _).recordStorageRead _ _)

/-- While its queue is open, the validator contract checks the size of an input without ether.

Such a call from another address reverts unless its input has 2,394 or 128 bytes. -/
theorem validator_reverts_of_size
    -- The fork is Shapella or later, so PUSH0 runs.
    (hfork : .shapella ≤ fork)
    -- The caller is not the system address.
    (hcaller : message.caller ≠ SYSTEM_ADDRESS)
    -- The call sends no ether.
    (hvalue : message.value = 0)
    -- Slot 0 does not hold the word that disables the queue.
    (hopen : storageOf state message.currentTarget 0 ≠ INHIBITOR)
    -- The input is not a registration.
    (hregistration : message.calldata.size ≠ 2394)
    -- The input is not a consolidation.
    (hconsolidation : message.calldata.size ≠ 128)
    -- It assumes fewer than `2^256` bytes of input, which the size word of the EVM can hold.
    (hbound : message.calldata.size < 2 ^ 256)
    -- The frame has at least 2,400 gas.
    (hgas : 2400 ≤ gas) :
    -- The call reverts with no output, and its state reads as at the start.
    Spec fork (At VALIDATOR_PQ_REGISTRATION_CODE message 0 [] .empty gas state substate returnData)
      (Answer state none) := by
  refine validator_open_start hfork hcaller hvalue hopen (by omega) fun g ss hg => ?_
  have h1 : equal (BitVec.ofNat 256 2394) (BitVec.ofNat 256 message.calldata.size) = 0 :=
    ite_eq_right (sizeWord_ne hregistration hbound (by decide)).symm
  have h2 : bitwiseXor (BitVec.ofNat 256 128) (BitVec.ofNat 256 message.calldata.size) ≠ 0 :=
    fun e => sizeWord_ne hconsolidation hbound (by decide) (BitVec.xor_eq_zero_iff.mp e).symm
  iterate 9 evm_step [validator_code_eq]
  exact Spec.consequence (validator_revert.jumpi hfork
    (by evm_code [validator_code_eq])
    (by evm_code [validator_code_eq]) h2 (by simp) (by omega))
    (fun _ h => h)
    fun _ h => h.of_readsAs ((TransactionState.ReadsAs.refl _).recordStorageRead _ _)

/-- A registration whose data starts with 32 zero bytes, the mark of a consolidation, reverts. -/
theorem validator_registration_reverts_of_zero_prefix
    -- The fork is Shapella or later, so PUSH0 runs.
    (hfork : .shapella ≤ fork)
    -- The caller is not the system address.
    (hcaller : message.caller ≠ SYSTEM_ADDRESS)
    -- The call sends no ether.
    (hvalue : message.value = 0)
    -- Slot 0 does not hold the word that disables the queue.
    (hopen : storageOf state message.currentTarget 0 ≠ INHIBITOR)
    -- The input has the size of a registration.
    (hsize : message.calldata.size = 2394)
    -- The first 32 bytes of the post-quantum data, from byte 48 of the input, are zero.
    (hprefix : loadWord message.calldata 48 32 = 0)
    -- The frame has at least 2,500 gas.
    (hgas : 2500 ≤ gas) :
    -- The call reverts with no output, and its state reads as at the start.
    Spec fork (At VALIDATOR_PQ_REGISTRATION_CODE message 0 [] .empty gas state substate returnData)
      (Answer state none) := by
  refine validator_open_start hfork hcaller hvalue hopen (by omega) fun g ss hg => ?_
  have h1 : equal (BitVec.ofNat 256 2394) (BitVec.ofNat 256 message.calldata.size) ≠ 0 := by
    rw [hsize]; decide
  have h2 : isZero (loadWord message.calldata 48 32) ≠ 0 := by rw [hprefix]; decide
  iterate 10 evm_step [validator_code_eq]
  exact Spec.consequence (validator_revert.jumpi hfork
    (by evm_code [validator_code_eq])
    (by evm_code [validator_code_eq]) h2 (by simp) (by omega))
    (fun _ h => h)
    fun _ h => h.of_readsAs ((TransactionState.ReadsAs.refl _).recordStorageRead _ _)

/-- A consolidation whose data does not start with 32 zero bytes reverts. -/
theorem validator_consolidation_reverts_of_nonzero_prefix
    -- The fork is Shapella or later, so PUSH0 runs.
    (hfork : .shapella ≤ fork)
    -- The caller is not the system address.
    (hcaller : message.caller ≠ SYSTEM_ADDRESS)
    -- The call sends no ether.
    (hvalue : message.value = 0)
    -- Slot 0 does not hold the word that disables the queue.
    (hopen : storageOf state message.currentTarget 0 ≠ INHIBITOR)
    -- The input has the size of a consolidation.
    (hsize : message.calldata.size = 128)
    -- The 32 bytes from byte 48 of the input are not all zero.
    (hprefix : loadWord message.calldata 48 32 ≠ 0)
    -- The frame has at least 2,500 gas.
    (hgas : 2500 ≤ gas) :
    -- The call reverts with no output, and its state reads as at the start.
    Spec fork (At VALIDATOR_PQ_REGISTRATION_CODE message 0 [] .empty gas state substate returnData)
      (Answer state none) := by
  refine validator_open_start hfork hcaller hvalue hopen (by omega) fun g ss hg => ?_
  have h1 : equal (BitVec.ofNat 256 2394) (BitVec.ofNat 256 message.calldata.size) = 0 := by
    rw [hsize]; decide
  have h2 : bitwiseXor (BitVec.ofNat 256 128) (BitVec.ofNat 256 message.calldata.size) = 0 := by
    rw [hsize]; decide
  iterate 13 evm_step [validator_code_eq]
  exact Spec.consequence (validator_revert.jumpi hfork
    (by evm_code [validator_code_eq])
    (by evm_code [validator_code_eq]) hprefix (by simp) (by omega))
    (fun _ h => h)
    fun _ h => h.of_readsAs ((TransactionState.ReadsAs.refl _).recordStorageRead _ _)

/-- A call from the system address with input disables the queue of the validator contract.

It writes the inhibitor word to slot 0, keeps every other slot, and stops with no output. -/
theorem validator_inhibits_of_system_input
    -- The fork is Shapella or later, so PUSH0 runs.
    (hfork : .shapella ≤ fork)
    -- The caller is the system address.
    (hcaller : message.caller = SYSTEM_ADDRESS)
    -- The input is not empty.
    (hsize : message.calldata.size ≠ 0)
    -- It assumes fewer than `2^256` bytes of input, which the size word of the EVM can hold.
    (hbound : message.calldata.size < 2 ^ 256)
    -- The frame may change the state.
    (hstatic : message.isStatic = false)
    -- The account of the contract exists.
    (hacc : (state.getAccountOptional message.currentTarget).isSome = true)
    -- The frame has at least 30,000 gas, scaled from Glamsterdam as the storage writes are.
    (hgas : 30000 * storageGasScale fork ≤ gas) :
    -- The run from the first byte ends in a frame with the two properties below.
    Spec fork (At VALIDATOR_PQ_REGISTRATION_CODE message 0 [] .empty gas state substate returnData)
      fun evm =>
        -- The frame stops with no error and no output.
        evm.error = none ∧ evm.output = .empty ∧
          -- Slot 0 holds the inhibitor word, and the rest of the state is kept.
          WritesStorage message.currentTarget
            (setSlot (storageOf state message.currentTarget) 0 INHIBITOR) state evm.state := by
  have hscale := one_le_storageGasScale fork
  have hc : equal (BitVec.ofNat 256 0xfffffffffffffffffffffffffffffffffffffffe)
      message.caller.toU256 ≠ 0 := by
    rw [hcaller, equal_SYSTEM_ADDRESS_self]; decide
  have hs : BitVec.ofNat 256 message.calldata.size ≠ 0 := sizeWord_ne hsize hbound (by decide)
  iterate 12 evm_step [validator_code_eq]
  refine sstore_then (Nat.le_trans (by decide) hfork)
    (by evm_code [validator_code_eq])
    (by evm_code [validator_code_eq]) hstatic hacc (by omega)
    fun S hw _ g ss _ _ => ?_
  refine Spec.consequence (stop (by evm_code [validator_code_eq])
    (by evm_code [validator_code_eq])) (fun _ h => h) ?_
  rintro evm ⟨-, herr, hout, -, hst, -⟩
  exact ⟨by simpa using herr, hout, hst ▸ hw⟩

/-- The validator contract calls the leanXMSS verifier at the address of the spec file.

So a new verifier address must change this code too. -/
theorem validator_pushes_verifier_address :
    -- Byte 227 of the code is PUSH20.
    byteAtOrZero VALIDATOR_PQ_REGISTRATION_CODE 227 = 0x73 ∧
      -- The 20 bytes that it pushes are the address of the verifier.
      pushData VALIDATOR_PQ_REGISTRATION_CODE 227 20 = LEANXMSS_VERIFIER_ADDRESS.toU256 := by
  rw [validator_code_eq, NatCode.byteAtOrZero_ofNat, NatCode.pushData_ofNat _ _ _ _ (by decide)]
  decide +kernel

/-! ### The code of the builder contract -/

/-- The code of the builder contract as one number, in runs of at most 32 bytes.

The proof restates the code of the spec file as that number, and checks it against that file.

So a new code there breaks this proof. -/
private theorem builder_code_eq :
    -- The runtime code is the number below, read as 477 bytes.
    BUILDER_PQ_REGISTRATION_CODE = NatCode.ofNat (
    ((((0x3373fffffffffffffffffffffffffffffffffffffffe1461012f573461 * 256 ^ 32 +
    0x01d9575f547fffffffffffffffffffffffffffffffffffffffffffffffffffff) * 256 ^ 64 +
    (0xffffffffffff146101d95736610930186101d9577f5654fdebb59ef4357514dd * 256 ^ 32 +
    0xa715e61c6b234b1eb45090e015c2c2b3d0d7bac8735f524660205260585f6040)) * 256 ^ 128 +
    ((0x3760985f2060e45263de8f50a160e01b5f52606060045260c060245261012060 * 256 ^ 32 +
    0x4452602860645260286030608437602860c4526108d8610124526108d8605861) * 256 ^ 64 +
    (0x01443760205f610a245f73f6cc809047689a1adf3cee4f53d6f1aa980c84835a * 256 ^ 32 +
    0xfa153d602018175f51600118176101d957600354806004026004013381556001))) * 256 ^ 224 +
    ((0x015f358155600101602035815560010160403560401c60401b90553360601b5f * 256 ^ 64 +
    (0x5260585f601437606c5fa0600101600355005b366101b4576003546002548082 * 256 ^ 32 +
    0x03806104001161014b57506104005b5f5b81811461018e578281016004026004)) * 256 ^ 128 +
    ((0x0181606c02815460601b81526014018160010154815260200181600201548152 * 256 ^ 32 +
    0x6020019060030154905260010161014d565b91018092146101a0579060025561) * 256 ^ 64 +
    (0x01ab565b90505f6002555f6003555b5f5f55606c025ff35b7fffffffffffffff * 256 ^ 32 +
    0xffffffffffffffffffffffffffffffffffffffffffffffffff5f55005b5f5ffd))))) 477 :=
  -- The runs are joined in a balanced tree of sums, so the kernel compares small numbers.
  (NatCode.toBE_toArray_eq_ofNat 477 _).trans
    (congrArg (NatCode.ofNat · 477) (by decide +kernel))

attribute [local irreducible] BUILDER_PQ_REGISTRATION_CODE

/-- The revert block of the code. -/
private theorem builder_revert : RevertCode BUILDER_PQ_REGISTRATION_CODE 473 := by
  constructor
  case lt => decide
  case end_lt => simp [builder_code_eq, NatCode.size_ofNat]
  case dest => evm_dest [builder_code_eq]
  all_goals evm_code [builder_code_eq]

/-- A call from another address passes the caller check for 21 gas, and goes on from byte 27. -/
private theorem builder_user_start {Q : Evm fork Nat → Prop}
    -- The caller is not the system address.
    (hcaller : message.caller ≠ SYSTEM_ADDRESS)
    -- The frame has at least 21 gas.
    (hgas : 21 ≤ gas)
    -- The run from byte 27, with 21 gas less, meets the goal.
    (next : Spec fork
      (At BUILDER_PQ_REGISTRATION_CODE message 27 [] .empty (gas - 21)
        state substate returnData) Q) :
    -- So does the run from byte 0.
    Spec fork (At BUILDER_PQ_REGISTRATION_CODE message 0 [] .empty gas state substate returnData)
      Q := by
  have hc := equal_SYSTEM_ADDRESS_of_ne hcaller
  iterate 5 evm_step [builder_code_eq]
  exact next

/-- A call that sends no ether goes on from byte 32. -/
private theorem builder_free_start {Q : Evm fork Nat → Prop}
    -- The caller is not the system address.
    (hcaller : message.caller ≠ SYSTEM_ADDRESS)
    -- The call sends no ether.
    (hvalue : message.value = 0)
    -- The frame has at least 36 gas.
    (hgas : 36 ≤ gas)
    -- The run from byte 32, with 36 gas less, meets the goal.
    (next : Spec fork
      (At BUILDER_PQ_REGISTRATION_CODE message 32 [] .empty (gas - 36)
        state substate returnData) Q) :
    -- So does the run from byte 0.
    Spec fork (At BUILDER_PQ_REGISTRATION_CODE message 0 [] .empty gas state substate returnData)
      Q := by
  refine builder_user_start hcaller (by omega) ?_
  iterate 3 evm_step [builder_code_eq]
  exact next

/-- While the queue is open, such a call goes on from byte 72, with the read of slot 0. -/
private theorem builder_open_start {Q : Evm fork Nat → Prop}
    -- The fork is Shapella or later, so PUSH0 runs.
    (hfork : .shapella ≤ fork)
    -- The caller is not the system address.
    (hcaller : message.caller ≠ SYSTEM_ADDRESS)
    -- The call sends no ether.
    (hvalue : message.value = 0)
    -- Slot 0 does not hold the word that disables the queue.
    (hopen : storageOf state message.currentTarget 0 ≠ INHIBITOR)
    -- The frame has at least 2,200 gas.
    (hgas : 2200 ≤ gas)
    -- The run from byte 72 meets the goal, with slot 0 read and at most 2,200 gas spent.
    (next : ∀ g ss, gas ≤ g + 2200 →
      Spec fork (At BUILDER_PQ_REGISTRATION_CODE message 72 [] .empty g
        (state.recordStorageRead message.currentTarget (U256.toBeBytes 0)) ss returnData) Q) :
    -- So does the run from byte 0.
    Spec fork (At BUILDER_PQ_REGISTRATION_CODE message 0 [] .empty gas state substate returnData)
      Q := by
  refine builder_free_start hcaller hvalue (by omega) ?_
  evm_step [builder_code_eq]
  refine sload_then (Nat.le_trans (by decide) hfork) (by evm_code [builder_code_eq])
    (by evm_code [builder_code_eq]) (by omega) fun g ss hg _ => ?_
  have hz : equal (BitVec.ofNat 256 (2 ^ 256 - 1))
      (storageOf state message.currentTarget 0) = 0 :=
    ite_eq_right fun h => hopen h.symm
  simp only [Nat.reducePow, Nat.reduceSub] at hz
  iterate 4 evm_step [builder_code_eq]
  exact next _ _ (by omega)

/-! ## The builder contract -/

/-- A call from another address that sends ether to the builder contract reverts. -/
theorem builder_reverts_of_value_ne_zero
    -- The fork is Shapella or later, so PUSH0 runs.
    (hfork : .shapella ≤ fork)
    -- The caller is not the system address.
    (hcaller : message.caller ≠ SYSTEM_ADDRESS)
    -- The call sends ether.
    (hvalue : message.value ≠ 0)
    -- The frame has at least 100 gas.
    (hgas : 100 ≤ gas) :
    -- The call reverts with no output, and its state reads as at the start.
    Spec fork (At BUILDER_PQ_REGISTRATION_CODE message 0 [] .empty gas state substate returnData)
      (Answer state none) := by
  refine builder_user_start hcaller (by omega) ?_
  iterate 2 evm_step [builder_code_eq]
  exact builder_revert.jumpi hfork (by evm_code [builder_code_eq])
    (by evm_code [builder_code_eq]) hvalue (by simp) (by omega)

/-- A call from another address to the builder contract reverts while its queue is disabled. -/
theorem builder_reverts_of_inhibited
    -- The fork is Shapella or later, so PUSH0 runs.
    (hfork : .shapella ≤ fork)
    -- The caller is not the system address.
    (hcaller : message.caller ≠ SYSTEM_ADDRESS)
    -- The call sends no ether.
    (hvalue : message.value = 0)
    -- Slot 0 holds the word that disables the queue.
    (hinhibited : storageOf state message.currentTarget 0 = INHIBITOR)
    -- The frame has at least 2,300 gas.
    (hgas : 2300 ≤ gas) :
    -- The call reverts with no output, and its state reads as at the start.
    Spec fork (At BUILDER_PQ_REGISTRATION_CODE message 0 [] .empty gas state substate returnData)
      (Answer state none) := by
  refine builder_free_start hcaller hvalue (by omega) ?_
  evm_step [builder_code_eq]
  refine sload_then (Nat.le_trans (by decide) hfork)
    (by evm_code [builder_code_eq])
    (by evm_code [builder_code_eq]) (by omega) fun g ss hg _ => ?_
  have hz : equal (BitVec.ofNat 256 (2 ^ 256 - 1))
      (storageOf state message.currentTarget 0) ≠ 0 := by
    rw [hinhibited]; decide
  simp only [Nat.reducePow, Nat.reduceSub] at hz
  iterate 3 evm_step [builder_code_eq]
  exact Spec.consequence (builder_revert.jumpi hfork
    (by evm_code [builder_code_eq])
    (by evm_code [builder_code_eq]) hz (by simp) (by omega))
    (fun _ h => h)
    fun _ h => h.of_readsAs ((TransactionState.ReadsAs.refl _).recordStorageRead _ _)

/-- While its queue is open, the builder contract checks the size of an input without ether.

Such a call from another address reverts unless its input has 2,352 bytes. -/
theorem builder_reverts_of_size
    -- The fork is Shapella or later, so PUSH0 runs.
    (hfork : .shapella ≤ fork)
    -- The caller is not the system address.
    (hcaller : message.caller ≠ SYSTEM_ADDRESS)
    -- The call sends no ether.
    (hvalue : message.value = 0)
    -- Slot 0 does not hold the word that disables the queue.
    (hopen : storageOf state message.currentTarget 0 ≠ INHIBITOR)
    -- The input is not a registration.
    (hregistration : message.calldata.size ≠ 2352)
    -- It assumes fewer than `2^256` bytes of input, which the size word of the EVM can hold.
    (hbound : message.calldata.size < 2 ^ 256)
    -- The frame has at least 2,400 gas.
    (hgas : 2400 ≤ gas) :
    -- The call reverts with no output, and its state reads as at the start.
    Spec fork (At BUILDER_PQ_REGISTRATION_CODE message 0 [] .empty gas state substate returnData)
      (Answer state none) := by
  refine builder_open_start hfork hcaller hvalue hopen (by omega) fun g ss hg => ?_
  have h1 : bitwiseXor (BitVec.ofNat 256 2352) (BitVec.ofNat 256 message.calldata.size) ≠ 0 :=
    fun e => sizeWord_ne hregistration hbound (by decide) (BitVec.xor_eq_zero_iff.mp e).symm
  iterate 4 evm_step [builder_code_eq]
  exact Spec.consequence (builder_revert.jumpi hfork
    (by evm_code [builder_code_eq])
    (by evm_code [builder_code_eq]) h1 (by simp) (by omega))
    (fun _ h => h)
    fun _ h => h.of_readsAs ((TransactionState.ReadsAs.refl _).recordStorageRead _ _)

/-- A call from the system address with input disables the queue of the builder contract.

It writes the inhibitor word to slot 0, keeps every other slot, and stops with no output. -/
theorem builder_inhibits_of_system_input
    -- The fork is Shapella or later, so PUSH0 runs.
    (hfork : .shapella ≤ fork)
    -- The caller is the system address.
    (hcaller : message.caller = SYSTEM_ADDRESS)
    -- The input is not empty.
    (hsize : message.calldata.size ≠ 0)
    -- It assumes fewer than `2^256` bytes of input, which the size word of the EVM can hold.
    (hbound : message.calldata.size < 2 ^ 256)
    -- The frame may change the state.
    (hstatic : message.isStatic = false)
    -- The account of the contract exists.
    (hacc : (state.getAccountOptional message.currentTarget).isSome = true)
    -- The frame has at least 30,000 gas, scaled from Glamsterdam as the storage writes are.
    (hgas : 30000 * storageGasScale fork ≤ gas) :
    -- The run from the first byte ends in a frame with the two properties below.
    Spec fork (At BUILDER_PQ_REGISTRATION_CODE message 0 [] .empty gas state substate returnData)
      fun evm =>
        -- The frame stops with no error and no output.
        evm.error = none ∧ evm.output = .empty ∧
          -- Slot 0 holds the inhibitor word, and the rest of the state is kept.
          WritesStorage message.currentTarget
            (setSlot (storageOf state message.currentTarget) 0 INHIBITOR) state evm.state := by
  have hscale := one_le_storageGasScale fork
  have hc : equal (BitVec.ofNat 256 0xfffffffffffffffffffffffffffffffffffffffe)
      message.caller.toU256 ≠ 0 := by
    rw [hcaller, equal_SYSTEM_ADDRESS_self]; decide
  have hs : BitVec.ofNat 256 message.calldata.size ≠ 0 := sizeWord_ne hsize hbound (by decide)
  iterate 12 evm_step [builder_code_eq]
  refine sstore_then (Nat.le_trans (by decide) hfork)
    (by evm_code [builder_code_eq])
    (by evm_code [builder_code_eq]) hstatic hacc (by omega)
    fun S hw _ g ss _ _ => ?_
  refine Spec.consequence (stop (by evm_code [builder_code_eq])
    (by evm_code [builder_code_eq])) (fun _ h => h) ?_
  rintro evm ⟨-, herr, hout, -, hst, -⟩
  exact ⟨by simpa using herr, hout, hst ▸ hw⟩

/-- The builder contract calls the leanXMSS verifier at the address of the spec file.

So a new verifier address must change this code too. -/
theorem builder_pushes_verifier_address :
    -- Byte 199 of the code is PUSH20.
    byteAtOrZero BUILDER_PQ_REGISTRATION_CODE 199 = 0x73 ∧
      -- The 20 bytes that it pushes are the address of the verifier.
      pushData BUILDER_PQ_REGISTRATION_CODE 199 20 = LEANXMSS_VERIFIER_ADDRESS.toU256 := by
  rw [builder_code_eq, NatCode.byteAtOrZero_ofNat, NatCode.pushData_ofNat _ _ _ _ (by decide)]
  decide +kernel

end EthLib.Execution.Blocks.PqRegistration
