module

public import EthLib.Execution.Proofs.Blocks.SystemCall.Contract
public import EthLib.Execution.Proofs.Blocks.SystemCall.QueueFifo
public import EthLib.Execution.Proofs.Blocks.SystemCall.FeePath
public import EthLib.Execution.Proofs.Blocks.SystemCall.DequeueStart
public import EthLib.Execution.Proofs.Blocks.SystemCall.DequeueTail
public import EthLib.Execution.Proofs.Blocks.SystemCall.AddPath

/-!
# Proofs: the consolidation request contract of EIP-7251 does what its EIP describes

The contract keeps a queue of consolidation requests, and a fee that rises with its use.

Each operation of the EIP is a function here.

A theorem runs the code and shows that it computes that function.

The code is the 414 bytes of [EIP-7251][eip-7251-deployment], which its deployment installs.

Source: [EIP-7251][eip-7251-contract].

[eip-7251-deployment]: https://eips.ethereum.org/EIPS/eip-7251#deployment
[eip-7251-contract]: https://eips.ethereum.org/EIPS/eip-7251#consolidation-request-contract
-/

@[expose] public section

namespace EthLib.Execution.Blocks.ConsolidationRequests

open EthLib.Base (Fork U256 Address)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.Logic
open EthLib.Execution.State (TransactionState)
open EthLib.Execution.Blocks.SystemContract
open EthLib.Execution.Blocks.RequestQueue
open GasCosts
open EthLib.Base (byteAtOrZero_extract)
open EthLib.Execution.Fees.BlobBaseFee (fakeExponential)

/-! ## The contract -/

/-- The most requests that a block takes from the queue, 2.

It is `MAX_CONSOLIDATION_REQUESTS_PER_BLOCK` of the constants of [EIP-7251][eip-7251].

[eip-7251]: https://eips.ethereum.org/EIPS/eip-7251#execution-layer -/
def MAX_CONSOLIDATION_REQUESTS_PER_BLOCK : Nat := 2

/-- The requests per block that keep the fee where it is, 1.

It is `TARGET_CONSOLIDATION_REQUESTS_PER_BLOCK` of the constants of [EIP-7251][eip-7251].

[eip-7251]: https://eips.ethereum.org/EIPS/eip-7251#execution-layer -/
def TARGET_CONSOLIDATION_REQUESTS_PER_BLOCK : Nat := 1

/-- The fee at an excess of 0, 1 wei.

It is `MIN_CONSOLIDATION_REQUEST_FEE` of the constants of [EIP-7251][eip-7251].

[eip-7251]: https://eips.ethereum.org/EIPS/eip-7251#execution-layer -/
def MIN_CONSOLIDATION_REQUEST_FEE : Nat := 1

/-- The divisor of the excess in the exponent of the fee, 17.

It is `CONSOLIDATION_REQUEST_FEE_UPDATE_FRACTION` of the constants of [EIP-7251][eip-7251].

[eip-7251]: https://eips.ethereum.org/EIPS/eip-7251#execution-layer -/
def CONSOLIDATION_REQUEST_FEE_UPDATE_FRACTION : Nat := 17

/-- The slots of each request in the queue: the caller, then the 96 bytes of input in three.

The [EIP-7251][eip-7251] request queue stores request `i` from slot `4 + 4 i`.

[eip-7251]: https://eips.ethereum.org/EIPS/eip-7251#add-consolidation-request -/
def SLOTS_PER_REQUEST : Nat := 4

/-- The code of the contract as one number: its 414 bytes, the first byte highest.

The [deployment][eip-7251] input is 45 bytes of constructor, then these bytes.

Here they come in ten runs of 40 bytes, then a run of 14 bytes.

[eip-7251]: https://eips.ethereum.org/EIPS/eip-7251#deployment -/
def CODE_NUMBER : Nat :=
  0x3373fffffffffffffffffffffffffffffffffffffffe1460d35760115f54807fffffffffffffffff * 256 ^ 374 +
  0xffffffffffffffffffffffffffffffffffffffffffffffff1461019a57600182026001905f5b5f82 * 256 ^ 334 +
  0x111560685781019083028483029004916001019190604d565b909390049250505036606014608857 * 256 ^ 294 +
  0x3661019a573461019a575f5260205ff35b341061019a576001546001016001556003548060040260 * 256 ^ 254 +
  0x04013381556001015f358155600101602035815560010160403590553360601b5f5260605f601437 * 256 ^ 214 +
  0x60745fa0600101600355005b6003546002548082038060021160e7575060025b5f5b818114610129 * 256 ^ 174 +
  0x5782810160040260040181607402815460601b815260140181600101548152602001816002015481 * 256 ^ 134 +
  0x526020019060030154905260010160e9565b910180921461013b5790600255610146565b90505f60 * 256 ^ 94 +
  0x02555f6003555b5f54807fffffffffffffffffffffffffffffffffffffffffffffffffffffffffff * 256 ^ 54 +
  0xffffff141561017357505f5b6001546001828201116101885750505f61018e565b01600190035b5f * 256 ^ 14 +
  0x555f6001556074025ff35b5f5ffd

/-- The code of the consolidation request contract, 414 bytes, the bytecode of [EIP-7251][eip-7251].

[eip-7251]: https://eips.ethereum.org/EIPS/eip-7251#bytecode -/
def CODE : ByteArray := NatCode.ofNat CODE_NUMBER 414

/-- The opcode scan skips PUSH data and finds only instructions supported by both meters. -/
theorem supportedCode_CODE : SupportedCode CODE = true := by
  -- Read the positions and bytes from the number, where a byte costs about the same anywhere.
  simp only [CODE, SupportedCode, opcodePositions, NatCode.size_ofNat,
    NatCode.opcodePositionsFrom_ofNat, NatCode.byteAtOrZero_ofNat]
  decide +kernel

/-! ## The operations -/

/-- The four words of a request from `caller` with the input `input`, as the queue holds them.

They are the caller, then the three words of the input, read big-endian. -/
def requestWords (caller : Address) (input : ByteArray) : List U256 :=
  requestWordsOf 3 caller input

/-- The data of the log of a request: the 20 bytes of the caller, then the input. -/
def logData (caller : Address) (input : ByteArray) : ByteArray :=
  requestLog caller input

/-- The record of 116 bytes of the request at the index `index` of the queue, from `read`.

It is the source address, the public key of the source, then that of the target.

The address is the last 20 bytes of the first slot, since the code stores the caller as a word.

The two keys are the 96 bytes of the next three slots. -/
def record (read : U256 → U256) (index : U256) : ByteArray :=
  let slot := 4 + 4 * index
  (wordBytes (read slot)).extract 12 32 ++ wordBytes (read (slot + 1)) ++
    wordBytes (read (slot + 2)) ++ wordBytes (read (slot + 3))

/-- The code is not a delegation indicator: it has 414 bytes, not 23. -/
theorem delegatedAddress_CODE : delegatedAddress CODE = none := by
  simp [delegatedAddress, isValidDelegation, CODE, NatCode.size_ofNat, DELEGATION_SIZE]

/-- The contract as a queue contract, with the code, the constants and the record of EIP-7251. -/
def CONSOLIDATION_REQUEST : QueueContract where
  entry := CONSOLIDATION_REQUEST_CONTRACT
  type := Base.RequestType.consolidation
  code := CODE
  maxPerBlock := MAX_CONSOLIDATION_REQUESTS_PER_BLOCK
  targetPerBlock := TARGET_CONSOLIDATION_REQUESTS_PER_BLOCK
  minFee := MIN_CONSOLIDATION_REQUEST_FEE
  feeFraction := CONSOLIDATION_REQUEST_FEE_UPDATE_FRACTION
  inputSize := 96
  record := record
  mem := by simp [SYSTEM_CONTRACTS]
  kind_eq := rfl
  size_ne_zero := by simp [CODE, NatCode.size_ofNat]
  supported := supportedCode_CODE
  delegatedAddress_eq_none := delegatedAddress_CODE

/-- What a call with the input `input` and the value `value` gets, when it adds no request.

With no input and no value, it gets the fee as a word, or reverts while the inhibitor holds.

Any input of a size other than 0 or 96 bytes reverts, and so does a value with no input.

The EIP gives only the fee for no input; these reverts come from its code. -/
def getFeeResult (read : U256 → U256) (input : ByteArray) (value : U256) : Option U256 :=
  CONSOLIDATION_REQUEST.getFeeResult read input value

/-- A call with the value `value` pays the fee: the fee is defined and at most the value. -/
def pays (read : U256 → U256) (value : U256) : Bool :=
  CONSOLIDATION_REQUEST.pays read value

/-! ## The loop of the fee -/

/-- The number of the code as a run of 14 bytes, then ten runs of 40 bytes. -/
theorem CODE_NUMBER_eq :
    -- The number of the code equals the sum of runs below.
    CODE_NUMBER =
    -- The first run holds 14 bytes, and each later run holds 40 bytes, the first byte highest.
    ((((((((((0x3373ffffffffffffffffffffffff * 256 ^ 40 +
    0xfffffffffffffffe1460d35760115f54807fffffffffffffffffffffffffffffffffffffffffffff) * 256 ^ 40 +
    0xffffffffffffffffffff1461019a57600182026001905f5b5f821115606857810190830284830290) * 256 ^ 40 +
    0x04916001019190604d565b9093900492505050366060146088573661019a573461019a575f526020) * 256 ^ 40 +
    0x5ff35b341061019a57600154600101600155600354806004026004013381556001015f3581556001) * 256 ^ 40 +
    0x01602035815560010160403590553360601b5f5260605f60143760745fa0600101600355005b6003) * 256 ^ 40 +
    0x546002548082038060021160e7575060025b5f5b8181146101295782810160040260040181607402) * 256 ^ 40 +
    0x815460601b8152601401816001015481526020018160020154815260200190600301549052600101) * 256 ^ 40 +
    0x60e9565b910180921461013b5790600255610146565b90505f6002555f6003555b5f54807fffffff) * 256 ^ 40 +
    0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffff141561017357505f5b6001) * 256 ^ 40 +
    0x546001828201116101885750505f61018e565b01600190035b5f555f6001556074025ff35b5f5ffd) := by
  decide +kernel

/-- The code runs the loop of the fee from byte 69, as the withdrawal request contract does. -/
theorem feeLoopCode_CODE : FeeLoopCode CODE 0 :=
  FeeLoopCode.of_ofNat (by decide) (by decide) (by decide +kernel)
    (by evm_code [CODE_NUMBER_eq]) (by evm_code [CODE_NUMBER_eq])
    (by evm_dest [CODE_NUMBER_eq]) (by evm_dest [CODE_NUMBER_eq])

/-- The code runs the path of a call from another address, with the constants of EIP-7251. -/
theorem feePathCode_CODE :
    FeePathCode CODE 0xd3 CONSOLIDATION_REQUEST_FEE_UPDATE_FRACTION 410 96 := by
  constructor
  case byte => exact FeePathCode.byte_ofNat (by decide +kernel)
  case loop => exact feeLoopCode_CODE
  case' rev => constructor
  queue_fields CODE (evm_code [CODE, CODE_NUMBER_eq, CONSOLIDATION_REQUEST_FEE_UPDATE_FRACTION])
    (evm_dest [CODE, CODE_NUMBER_eq])

/-- The code starts its system call from byte 211, for at most 2 requests. -/
theorem dequeueStartCode_CODE :
    DequeueStartCode CODE 0xd3 1 MAX_CONSOLIDATION_REQUESTS_PER_BLOCK := by
  constructor
  case before => exact DequeueStartCode.before_ofNat (by decide +kernel)
  case after => exact DequeueStartCode.after_ofNat (by decide +kernel)
  queue_fields CODE (evm_code [CODE, CODE_NUMBER_eq, MAX_CONSOLIDATION_REQUESTS_PER_BLOCK])
    (evm_dest [CODE, CODE_NUMBER_eq])

/-- The code ends its system call from byte 297, for a target of 1 and records of 116 bytes. -/
theorem dequeueTailCode_CODE : DequeueTailCode CODE 297 1 116 := by
  constructor
  case byte => exact DequeueTailCode.byte_ofNat (by decide +kernel)
  case' head => constructor
  case' finish => constructor
  case head.byte => exact DequeueHeadCode.byte_ofNat (by decide +kernel)
  case finish.byte => exact DequeueEndCode.byte_ofNat (by decide +kernel)
  queue_fields CODE (evm_code [CODE, CODE_NUMBER_eq]) (evm_dest [CODE, CODE_NUMBER_eq])

/-- From byte 143, the code adds a request of 3 input words, 96 bytes long. -/
theorem addPathCode_CODE : AddPathCode CODE 0 3 96 where
  two_le := by decide
  log_lt := by decide
  size_le := by simp [CODE, NatCode.size_ofNat]
  head := fun i h h1 h2 h3 => by
    simp only [Nat.zero_add] at h ⊢
    obtain ⟨k, rfl⟩ : ∃ k, i = 143 + k := ⟨i - 143, by omega⟩
    rw [Nat.add_sub_cancel_left]
    exact getElem_of_holdsExcept (skip := [14]) (by decide +kernel) h (by omega)
      (by simp; omega)
  push156 := by evm_code [CODE, CODE_NUMBER_eq]
  word := fun j h1 h2 i h hi h1' => by
    obtain rfl : j = 1 := by omega
    exact getElem_of_holdsExcept (skip := [1]) (by decide +kernel) h hi
      (by simpa using h1')
  pushWord := fun j h1 h2 => by
    obtain rfl : j = 1 := by omega
    evm_code [CODE, CODE_NUMBER_eq]
  last := fun i h hi h1 =>
    getElem_of_holdsExcept (skip := [1]) (by decide +kernel) h hi (by simpa using h1)
  pushLast := by evm_code [CODE, CODE_NUMBER_eq]
  log := fun i h hi h1 h2 =>
    getElem_of_holdsExcept (skip := [7, 13]) (by decide +kernel) h hi
      (by simp; omega)
  pushSize := by evm_code [CODE, CODE_NUMBER_eq]
  pushLog := by evm_code [CODE, CODE_NUMBER_eq]

/-! ## A call that adds no request -/

variable {fork : Fork} {message : Message fork} {gas : Nat} {state : TransactionState}
  {substate : Substate} {returnData : ByteArray}

/-- A call from another address, whose input is not 96 bytes, gets the fee or reverts. -/
theorem spec_getFee
    -- A bound on the steps of the loop of the fee.
    {m : Nat}
    -- The fork is Shapella or later.
    (hfork : .shapella ≤ fork)
    -- The caller is not the system address.
    (hcaller : message.caller ≠ SYSTEM_ADDRESS)
    -- The input is not 96 bytes.
    (hsize : message.calldata.size ≠ 96)
    -- It assumes fewer than `2^256` bytes of input, which the size word of the EVM can hold.
    (hbound : message.calldata.size < 2 ^ 256)
    -- The loop of the fee stops within `m` steps with no overflow, unless the inhibitor holds.
    (hfits : storageOf state message.currentTarget 0 ≠ EXCESS_INHIBITOR →
      FeeFits MIN_CONSOLIDATION_REQUEST_FEE CONSOLIDATION_REQUEST_FEE_UPDATE_FRACTION
        (storageOf state message.currentTarget 0).toNat m)
    -- The frame has at least 100,000 gas, and 100 more for each of these steps.
    (hgas : 100000 + 100 * m ≤ gas) :
    -- One counter meters the run; from Glamsterdam, a run with no error carries to the state meter.
    Spec fork (At CODE message 0 [] .empty gas state substate returnData)
      -- It returns the fee as a word or reverts with no output; its state reads as at the start.
      (Answer state (getFeeResult (storageOf state message.currentTarget) message.calldata
        message.value)) :=
  CONSOLIDATION_REQUEST.spec_getFee feePathCode_CODE (fun _ => rfl) rfl hfork hcaller hsize hbound
    hfits (by omega)

/-! ## A call that adds a request -/

/-- A call from another address with 96 bytes of input adds a request, as EIP-7251 describes. -/
theorem spec_add
    -- A bound on the steps of the loop of the fee.
    {m : Nat}
    -- The fork is Shapella or later.
    (hfork : .shapella ≤ fork)
    -- The caller is not the system address.
    (hcaller : message.caller ≠ SYSTEM_ADDRESS)
    -- The frame may change the state.
    (hstatic : message.isStatic = false)
    -- The account of the contract exists.
    (hacc : (state.getAccountOptional message.currentTarget).isSome = true)
    -- The input is the public key of the source validator, then that of the target validator.
    (hsize : message.calldata.size = 96)
    -- The loop of the fee stops within `m` steps with no overflow, unless the inhibitor holds.
    (hfits : storageOf state message.currentTarget 0 ≠ EXCESS_INHIBITOR →
      FeeFits MIN_CONSOLIDATION_REQUEST_FEE CONSOLIDATION_REQUEST_FEE_UPDATE_FRACTION
        (storageOf state message.currentTarget 0).toNat m)
    -- The gas is at least 200,000, five times that from Glamsterdam, plus 100 for each step.
    (hgas : 200000 * storageGasScale fork + 100 * m ≤ gas) :
    -- A one-counter model, not EIP-8037; a revert or clean stop carries to the state gas meter.
    Spec fork (At CODE message 0 [] .empty gas state substate returnData) fun evm =>
      -- When the value pays the fee, the frame adds the request of the caller and the input.
      if pays (storageOf state message.currentTarget) message.value then
        -- It stores the request words at the tail of the queue, and logs the caller and the input.
        Added SLOTS_PER_REQUEST message.currentTarget (requestWords message.caller message.calldata)
          (logData message.caller message.calldata) state substate evm
      -- Otherwise it reverts with no output, and its state reads as the state it starts from.
      else Answer state none evm := by
  have hscale := one_le_storageGasScale fork
  refine CONSOLIDATION_REQUEST.spec_pay feePathCode_CODE (fun _ => rfl) rfl hfork hcaller hsize
    hfits (by omega)
    fun _ g ss hg hlogs => Spec.consequence (addPathCode_CODE.spec_add
      (S := state.recordStorageRead message.currentTarget (U256.toBeBytes 0)) hfork
      hstatic hacc hsize (by omega)) (fun _ h => h) ?_
  rintro evm ⟨⟨herr, hout, hw, hlog⟩, -⟩
  exact ⟨herr, hout, hw, by rw [hlog, hlogs]; rfl⟩

/-- The rule of a call that adds a request holds under the state gas meter of EIP-8037. -/
theorem spec_add_covered
    -- A bound on the steps of the loop of the fee.
    {m : Nat}
    -- The fork is Shapella or later.
    (hfork : .shapella ≤ fork)
    -- The caller is not the system address.
    (hcaller : message.caller ≠ SYSTEM_ADDRESS)
    -- The frame may change the state.
    (hstatic : message.isStatic = false)
    -- The account of the contract exists.
    (hacc : (state.getAccountOptional message.currentTarget).isSome = true)
    -- The input is the public key of the source validator, then that of the target validator.
    (hsize : message.calldata.size = 96)
    -- The loop of the fee stops within `m` steps with no overflow, unless the inhibitor holds.
    (hfits : storageOf state message.currentTarget 0 ≠ EXCESS_INHIBITOR →
      FeeFits MIN_CONSOLIDATION_REQUEST_FEE CONSOLIDATION_REQUEST_FEE_UPDATE_FRACTION
        (storageOf state message.currentTarget 0).toNat m)
    -- The gas is at least 200,000, five times that from Glamsterdam, plus 100 for each step.
    (hgas : 200000 * storageGasScale fork + 100 * m ≤ gas) :
    -- The run uses the state gas meter of EIP-8037, the meter of every fork from Glamsterdam.
    Spec (Meter := StateGasMeter) fork
      -- It starts where the execution gas alone covers `gas`, and the reservoir is not used.
      (Covered (At CODE message 0 [] .empty gas state substate returnData))
      -- It reaches a frame that follows a one-counter frame of the rule below.
      (Covered fun evm =>
        -- When the value pays the fee, the frame adds the request of the caller and the input.
        if pays (storageOf state message.currentTarget) message.value then
          -- It stores the request at the tail of the queue, and logs the caller and the input.
          Added SLOTS_PER_REQUEST message.currentTarget
            (requestWords message.caller message.calldata)
            (logData message.caller message.calldata) state substate evm
        -- Otherwise it reverts with no output, and its state reads as the state it starts from.
        else Answer state none evm) :=
  (spec_add (returnData := returnData) hfork hcaller hstatic hacc hsize hfits hgas).covered
    (fun _ hat => hat.ready supportedCode_CODE (zero_boundary CODE)) fun _ => carried_of_added

/-! ## The system call -/

/-- A record has 116 bytes. -/
theorem size_record (read : U256 → U256) (index : U256) :
    (record read index).size = 116 := by
  simp [record, ByteArray.size_append, size_wordBytes]

/-- The four writes of a record of 116 bytes, after the bytes `pre` from offset 0. -/
theorem holds_record
    -- The memories, the bytes `pre`, the offset, the extensions and the four words.
    {M M₁ M₂ M₃ M₄ pre : ByteArray} {off e₁ e₂ e₃ e₄ : Nat}
    {v₀ v₁ v₂ v₃ : U256}
    -- Memory `M` holds `pre` from offset 0.
    (hpre : Holds M 0 pre)
    -- The bytes `pre` have size `off`.
    (hoff : pre.size = off)
    -- The first write puts `v₀` shifted up 96 bits at `off`, so its last 20 bytes come first.
    (hM₁ : M₁ = memoryWrite (memoryExtend M e₁) off (wordBytes (bitwiseShl 96#256 v₀)))
    -- The second write puts `v₁` at `off + 20`, where the 20 bytes end, over the first word.
    (hM₂ : M₂ = memoryWrite (memoryExtend M₁ e₂) (off + 20) (wordBytes v₁))
    -- The third write puts `v₂` at `off + 52`, where the bytes before it end.
    (hM₃ : M₃ = memoryWrite (memoryExtend M₂ e₃) (off + 52) (wordBytes v₂))
    -- The fourth write puts `v₃` at `off + 84`, where the bytes before it end.
    (hM₄ : M₄ = memoryWrite (memoryExtend M₃ e₄) (off + 84) (wordBytes v₃))
    -- The first write ends within `M` extended by `e₁` bytes.
    (h₁ : off + 32 ≤ M.size + e₁)
    -- The second write ends within `M₁` extended by `e₂` bytes.
    (h₂ : off + 52 ≤ M₁.size + e₂)
    -- The third write ends within `M₂` extended by `e₃` bytes.
    (h₃ : off + 84 ≤ M₂.size + e₃)
    -- The fourth write ends within `M₃` extended by `e₄` bytes.
    (h₄ : off + 116 ≤ M₃.size + e₄) :
    -- Memory `M₄` holds `pre`, then the last 20 bytes of `v₀`, then `v₁`, `v₂` and `v₃`.
    Holds M₄ 0 (pre ++ ((wordBytes v₀).extract 12 32 ++ wordBytes v₁ ++ wordBytes v₂ ++
      wordBytes v₃)) := by
  have s := size_wordBytes
  have w₁ : off + (wordBytes (bitwiseShl 96#256 v₀)).size ≤ M.size + e₁ := by rw [s]; exact h₁
  have w₂ : off + 20 + (wordBytes v₁).size ≤ M₁.size + e₂ := by rw [s]; omega
  have w₃ : off + 52 + (wordBytes v₂).size ≤ M₂.size + e₃ := by rw [s]; omega
  have w₄ : off + 84 + (wordBytes v₃).size ≤ M₃.size + e₄ := by rw [s]; omega
  have hA₁ : Holds M₁ off ((wordBytes v₀).extract 12 32) := by
    have hw := hM₁ ▸ holds_extend_write w₁
    have hfit : off + ((wordBytes v₀).extract 12 32).size ≤ M₁.size := by
      have := hw.1
      simp only [s, ByteArray.size_extract] at this ⊢
      omega
    refine Holds.of_byteAtOrZero hfit fun i hi => ?_
    simp only [ByteArray.size_extract, s] at hi
    rw [hw.byteAtOrZero_eq (by rw [s]; omega), byteAtOrZero_wordBytes_shl v₀ (by omega),
      byteAtOrZero_extract, s, ite_eq_left (by omega)]
  have hsA : ((wordBytes v₀).extract 12 32).size = 20 := by simp [s]
  have hA₂ : Holds M₂ off ((wordBytes v₀).extract 12 32) :=
    hM₂ ▸ Holds.extend_write hA₁ w₂ (by omega)
  have hA₃ : Holds M₃ off ((wordBytes v₀).extract 12 32) :=
    hM₃ ▸ Holds.extend_write hA₂ w₃ (by omega)
  have hA₄ : Holds M₄ off ((wordBytes v₀).extract 12 32) :=
    hM₄ ▸ Holds.extend_write hA₃ w₄ (by omega)
  have hB₂ : Holds M₂ (off + 20) (wordBytes v₁) := hM₂ ▸ holds_extend_write w₂
  have hB₃ : Holds M₃ (off + 20) (wordBytes v₁) :=
    hM₃ ▸ Holds.extend_write hB₂ w₃ (by rw [s]; omega)
  have hB₄ : Holds M₄ (off + 20) (wordBytes v₁) :=
    hM₄ ▸ Holds.extend_write hB₃ w₄ (by rw [s]; omega)
  have hC₃ : Holds M₃ (off + 52) (wordBytes v₂) := hM₃ ▸ holds_extend_write w₃
  have hC₄ : Holds M₄ (off + 52) (wordBytes v₂) :=
    hM₄ ▸ Holds.extend_write hC₃ w₄ (by rw [s]; omega)
  have hD₄ : Holds M₄ (off + 84) (wordBytes v₃) := hM₄ ▸ holds_extend_write w₄
  have hP₁ : Holds M₁ 0 pre := hM₁ ▸ Holds.extend_write hpre w₁ (by omega)
  have hP₂ : Holds M₂ 0 pre := hM₂ ▸ Holds.extend_write hP₁ w₂ (by omega)
  have hP₃ : Holds M₃ 0 pre := hM₃ ▸ Holds.extend_write hP₂ w₃ (by omega)
  have hP₄ : Holds M₄ 0 pre := hM₄ ▸ Holds.extend_write hP₃ w₄ (by omega)
  have hR := ((Holds.append hA₄ (by rw [hsA]; exact hB₄)).append
    (by rw [ByteArray.size_append, hsA, s]; exact hC₄)).append
    (by rw [ByteArray.size_append, ByteArray.size_append, hsA, s, s]; exact hD₄)
  exact Holds.append hP₄ (by rw [Nat.zero_add, hoff]; exact hR)

/-- From the head of the loop at byte 233, one run writes the record of the request `k`. -/
private theorem deq_body
    -- The storage `read`, the state and the substate.
    {read : U256 → U256} {S : TransactionState} {ss : Substate}
    -- The memory, the gas, the index `k`, the count `c`, the tail and the property `Q`.
    {M : ByteArray} {g k c : Nat} {tail : U256} {Q : Evm fork Nat → Prop}
    -- The fork is Shapella or later.
    (hfork : .shapella ≤ fork)
    -- The index `k` is less than the count `c`.
    (hk : k < c)
    -- The count `c` is at most 2.
    (hc : c ≤ 2)
    -- The storage of the current target is `read`.
    (hread : storageOf S message.currentTarget = read)
    -- Memory holds the records of the first `k` requests from offset 0.
    (hM : Holds M 0 (taken record read k))
    -- The memory has 128 bytes for each of those records.
    (hMs : M.size = 128 * k)
    -- The gas is at least 9,000.
    (hg : 9000 ≤ g)
    -- The code reaches `Q` from every frame that one run can leave at byte 233.
    (next : ∀ M' S' g' ss',
      -- Memory holds the records of the first `k + 1` requests from offset 0.
      Holds M' 0 (taken record read (k + 1)) →
      -- The memory has 128 bytes for each of those records.
      M'.size = 128 * (k + 1) →
      -- The storage is kept, and the rest of the state stays.
      WritesStorage message.currentTarget read S S' →
      -- The run spent at most 9,000 gas.
      g ≤ g' + 9000 →
      -- Such a frame holds `k + 1`, `c`, the head and the tail on the stack.
      Spec fork (At CODE message 233 [BitVec.ofNat 256 (k + 1), BitVec.ofNat 256 c, read 2, tail]
        M' g' S' ss' returnData) Q) :
    -- From byte 233, with `k`, `c`, the head and the tail on the stack, the code reaches `Q`.
    Spec fork (At CODE message 233 [BitVec.ofNat 256 k, BitVec.ofNat 256 c, read 2, tail] M g S
      ss returnData) Q := by
  have hne : equal (BitVec.ofNat 256 k) (BitVec.ofNat 256 c) = 0 := by
    rw [equal, ite_eq_right_iff]
    intro e
    have := congrArg BitVec.toNat e
    simp only [BitVec.toNat_ofNat] at this
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
    omega
  have k01 : k = 0 ∨ k = 1 := by omega
  have hoff : (mul 116#256 (BitVec.ofNat 256 k)).toNat = 116 * k := by
    rcases k01 with rfl | rfl <;> decide
  have hsl : add 4#256 (mul 4#256 (add (BitVec.ofNat 256 k) (read 2))) =
      4 + 4 * (read 2 + BitVec.ofNat 256 k) := by
    simp only [add, mul]
    bv_omega
  iterate 16 evm_step [CODE, CODE_NUMBER_eq]
  rw [hsl]
  generalize hgo : mul 116#256 (BitVec.ofNat 256 k) = off at hoff
  generalize hsl' : 4 + 4 * (read 2 + BitVec.ofNat 256 k) = sl
  evm_step [CODE, CODE_NUMBER_eq]
  refine sload_then (Nat.le_trans (by decide) hfork) (by evm_code [CODE, CODE_NUMBER_eq])
    (by evm_code [CODE, CODE_NUMBER_eq]) (by omega) fun g0 ss0 hg0 _ => ?_
  evm_step [CODE, CODE_NUMBER_eq]
  evm_step [CODE, CODE_NUMBER_eq]
  evm_step [CODE, CODE_NUMBER_eq]
  refine mstore_then (by evm_code [CODE, CODE_NUMBER_eq]) (by evm_code [CODE, CODE_NUMBER_eq])
    hMs hoff (e := 32) (by rw [← hgo]; rcases k01 with rfl | rfl <;> decide) (by omega)
    (by omega)
    fun M₁ hM₁ hM₁s => ?_
  iterate 5 evm_step [CODE, CODE_NUMBER_eq]
  refine sload_then (Nat.le_trans (by decide) hfork) (by evm_code [CODE, CODE_NUMBER_eq])
    (by evm_code [CODE, CODE_NUMBER_eq]) (by omega) fun g1 ss1 hg1 _ => ?_
  evm_step [CODE, CODE_NUMBER_eq]
  refine mstore_then (by evm_code [CODE, CODE_NUMBER_eq]) (by evm_code [CODE, CODE_NUMBER_eq])
    hM₁s (t := off.toNat + 20) (by rw [← hgo]; rcases k01 with rfl | rfl <;> decide) (e := 32)
    (by rw [← hgo]; rcases k01 with rfl | rfl <;> decide) (by omega) (by omega)
    fun M₂ hM₂ hM₂s => ?_
  iterate 5 evm_step [CODE, CODE_NUMBER_eq]
  refine sload_then (Nat.le_trans (by decide) hfork) (by evm_code [CODE, CODE_NUMBER_eq])
    (by evm_code [CODE, CODE_NUMBER_eq]) (by omega) fun g2 ss2 hg2 _ => ?_
  evm_step [CODE, CODE_NUMBER_eq]
  refine mstore_then (by evm_code [CODE, CODE_NUMBER_eq]) (by evm_code [CODE, CODE_NUMBER_eq])
    hM₂s (t := off.toNat + 52) (by rw [← hgo]; rcases k01 with rfl | rfl <;> decide) (e := 32)
    (by rw [← hgo]; rcases k01 with rfl | rfl <;> decide) (by omega) (by omega)
    fun M₃ hM₃ hM₃s => ?_
  iterate 5 evm_step [CODE, CODE_NUMBER_eq]
  refine sload_then (Nat.le_trans (by decide) hfork) (by evm_code [CODE, CODE_NUMBER_eq])
    (by evm_code [CODE, CODE_NUMBER_eq]) (by omega) fun g3 ss3 hg3 _ => ?_
  evm_step [CODE, CODE_NUMBER_eq]
  refine mstore_then (by evm_code [CODE, CODE_NUMBER_eq]) (by evm_code [CODE, CODE_NUMBER_eq])
    hM₃s (t := off.toNat + 84) (by rw [← hgo]; rcases k01 with rfl | rfl <;> decide) (e := 32)
    (by rw [← hgo]; rcases k01 with rfl | rfl <;> decide) (by omega) (by omega)
    fun M₄ hM₄ hM₄s => ?_
  evm_step [CODE, CODE_NUMBER_eq]
  evm_step [CODE, CODE_NUMBER_eq]
  evm_step [CODE, CODE_NUMBER_eq]
  refine Triple.seq (jump (by evm_code [CODE, CODE_NUMBER_eq])
    (by evm_code [CODE, CODE_NUMBER_eq]) (by omega) (by evm_dest [CODE, CODE_NUMBER_eq])) ?_
  simp only [BitVec.reduceToNat]
  have hrec := holds_record hM (size_taken size_record read k) hM₁ (hoff ▸ hM₂) (hoff ▸ hM₃)
    (hoff ▸ hM₄)
    (by rw [hMs]; omega) (by rw [hM₁s]; omega) (by rw [hM₂s]; omega) (by rw [hM₃s]; omega)
  refine Spec.reshape (s' := [BitVec.ofNat 256 (k + 1), BitVec.ofNat 256 c, read 2, tail])
    (by rw [add, BitVec.ofNat_add_ofNat, Nat.add_comm]) rfl rfl
    (next M₄ _ _ _ ?_ (by rw [hM₄s]; omega)
      ⟨fun _ => by simp [hread, storageOf_recordStorageRead], fun _ _ _ => rfl, fun _ => rfl,
        fun _ => rfl⟩ (by omega))
  rw [taken_succ]
  simp only [storageOf_recordStorageRead, hread] at hrec
  have e : record read (read 2 + BitVec.ofNat 256 k) = (wordBytes (read sl)).extract 12 32 ++
      wordBytes (read (add 1#256 sl)) ++ wordBytes (read (add 2#256 sl)) ++
      wordBytes (read (add 3#256 sl)) := by
    simp only [record, hsl', add, BitVec.add_comm sl]
    rfl
  rw [e]
  exact hrec

/-- At the head of the loop at byte 233, with all `c` records written, the loop leaves at 297. -/
private theorem deq_exit {M : ByteArray} {g c : Nat} {S : TransactionState} {ss : Substate}
    {r2 tail : U256} {Q : Evm fork Nat → Prop} (hg : 30 ≤ g)
    (next : ∀ g', g ≤ g' + 30 → Spec fork (At CODE message 297
      [BitVec.ofNat 256 c, BitVec.ofNat 256 c, r2, tail] M g' S ss returnData) Q) :
    Spec fork (At CODE message 233 [BitVec.ofNat 256 c, BitVec.ofNat 256 c, r2, tail] M g S ss
      returnData) Q := by
  have heq : equal (BitVec.ofNat 256 c) (BitVec.ofNat 256 c) ≠ 0 := by simp [equal]
  iterate 6 evm_step [CODE, CODE_NUMBER_eq]
  exact next _ (by omega)

/-- From the head of the loop at byte 233, with memory empty, the code takes the requests. -/
private theorem deq_rest
    -- The state, the substate, the gas and the storage `r`.
    {S : TransactionState} {ss : Substate} {g : Nat} {r : U256 → U256}
    -- The fork is Shapella or later.
    (hfork : .shapella ≤ fork)
    -- The frame may change the state.
    (hstatic : message.isStatic = false)
    -- The account of the current target exists.
    (hacc : (S.getAccountOptional message.currentTarget).isSome = true)
    -- The storage of the current target is `r`.
    (hr : storageOf S message.currentTarget = r)
    -- The head is not past the tail, and the previous excess plus the count fits in a word.
    (hb : Bounded r)
    -- The gas is at least 140,000, five times that from Glamsterdam.
    (hg : 140000 * storageGasScale fork ≤ g) :
    -- From byte 233, with 0, the count taken, the head and the tail on the stack, the code stops.
    Spec fork (At CODE message 233 [BitVec.ofNat 256 0, BitVec.ofNat 256 (numDequeued 2 r), r 2,
        r 3] .empty g S ss returnData) fun evm =>
      -- The frame reads the excess.
      U256.toBeBytes 0 ∈ evm.state.storageReads.getD message.currentTarget ∅ ∧
      -- It also reads the count.
      U256.toBeBytes 1 ∈ evm.state.storageReads.getD message.currentTarget ∅ ∧
      -- The frame has no error.
      evm.error = none ∧
      -- It returns the records of the requests it took.
      evm.output = taken record r (numDequeued 2 r) ∧
      -- The state holds the storage after at most 2 requests are taken, for a target of 1.
      WritesStorage message.currentTarget (afterDequeue 2 1 r) S evm.state := by
  have hscale := one_le_storageGasScale fork
  have hc2 : numDequeued 2 r ≤ 2 := Nat.min_le_right _ _
  have hdg := deqGas_le 9000 hc2
  -- Memory holds the records so far, 128 bytes for each.
  refine deq_loop 9000 (fun k M => Holds M 0 (taken record r k) ∧ M.size = 128 * k)
    deq_exit
    (fun hk hread hM hg next => deq_body hfork hk hc2 hread hM.1 hM.2 hg
      fun M' S' g' ss' h1 h2 hw hg' => next M' S' g' ss' ⟨h1, h2⟩ hw hg')
    (numDequeued 2 r) (by omega) hr ⟨holds_empty (Nat.le_refl _), rfl⟩ (by omega)
    fun M' S' g' ss' ⟨hM', hM's⟩ hw' hg' => ?_
  have hacc' : (S'.getAccountOptional message.currentTarget).isSome = true := by
    rw [hw'.2.2.1]; exact hacc
  refine Spec.consequence (dequeueTailCode_CODE.spec_head hfork hstatic hacc' (funext hw'.1) hb
    (by decide) (by rw [hM's]; omega)
    (by omega)) (fun _ h => h) fun evm ⟨excess, count, h1, h2, h3⟩ =>
      ⟨excess, count, h1, ?_, WritesStorage.trans hw' h3⟩
  rw [h2]
  have := hM'.2
  rw [size_taken size_record] at this
  exact this

/-- A call from the system address takes requests from the queue, as EIP-7251 describes. -/
theorem spec_dequeue
    -- The fork is Shapella or later.
    (hfork : .shapella ≤ fork)
    -- The caller is the system address.
    (hcaller : message.caller = SYSTEM_ADDRESS)
    -- The frame may change the state.
    (hstatic : message.isStatic = false)
    -- The account of the contract exists.
    (hacc : (state.getAccountOptional message.currentTarget).isSome = true)
    -- The counters of the storage meet the bounds under which the code computes as the EIP.
    (hbounded : Bounded (storageOf state message.currentTarget))
    -- The conservative one-counter budget is 200,000 gas before Glamsterdam and 1,000,000 from it.
    (hgas : 200000 * storageGasScale fork ≤ gas) :
    -- From Glamsterdam, this one-counter frame is a model for the proof, not the meter of EIP-8037.
    Spec fork (At CODE message 0 [] .empty gas state substate returnData) fun evm =>
      -- The frame stops with no error.
      evm.error = none ∧
      -- It returns the records, of 116 bytes each, of at most 2 requests from the head.
      evm.output = dequeued MAX_CONSOLIDATION_REQUESTS_PER_BLOCK record
        (storageOf state message.currentTarget) ∧
      -- It takes the requests, resets the count, sets the excess for a target of 1, keeps the rest.
      WritesStorage message.currentTarget
        (afterDequeue MAX_CONSOLIDATION_REQUESTS_PER_BLOCK TARGET_CONSOLIDATION_REQUESTS_PER_BLOCK
          (storageOf state message.currentTarget))
        state evm.state := by
  exact CONSOLIDATION_REQUEST.spec_dequeue (rest := 140000)
    feePathCode_CODE.systemJump dequeueStartCode_CODE
    (fun _ _ _ _ hacc' hr hb hg =>
      (deq_rest hfork hstatic hacc' hr hb hg).consequence (fun _ h => h) (fun _ h => h.2.2))
    hfork hcaller hacc
    hbounded (Nat.le_trans (Nat.mul_le_mul_right _ (by decide)) hgas)

/-- The consolidation request address is not a precompile. -/
theorem addedAt_CONSOLIDATION_REQUEST_PREDEPLOY_ADDRESS :
    Precompiles.addedAt CONSOLIDATION_REQUEST_PREDEPLOY_ADDRESS.toU256.toNat = none :=
  CONSOLIDATION_REQUEST.addedAt

/-- From Shapella, the code takes the requests with 200,000 gas, scaled from Glamsterdam. -/
theorem dequeues (hfork : .shapella ≤ fork) : CONSOLIDATION_REQUEST.Dequeues fork 200000 :=
  fun _ _ _ _ hcaller hstatic hacc hread hgas =>
    spec_dequeue hfork hcaller hstatic hacc hread hgas

/-- From Pectra, the system call of a block to the contract takes its requests. -/
theorem systemCall_dequeue
    -- The environment of the block, the state of the block and the data of the call.
    {env : BlockEnvironment fork} {block : State.BlockState}
    {data : ByteArray}
    -- The fork is Pectra or later.
    (hfork : .pectra ≤ fork)
    -- The account at the consolidation request address must hold the code of EIP-7251.
    (hcode : (TransactionState.ofBlock block).getAccountCode
      CONSOLIDATION_REQUEST_PREDEPLOY_ADDRESS = .ok CODE)
    -- The counters of its storage meet the bounds under which the code computes as the EIP.
    (hbounded : Bounded (storageOf (.ofBlock block) CONSOLIDATION_REQUEST_PREDEPLOY_ADDRESS)) :
    -- The call, with the gas meter of its fork, succeeds whatever its data, with a result `out`.
    ∃ out, systemCall env block CONSOLIDATION_REQUEST_PREDEPLOY_ADDRESS data = .ok out ∧
      -- The call ends with no error.
      out.error = none ∧
      -- It returns the records of at most 2 requests from the head.
      out.returnData = dequeued MAX_CONSOLIDATION_REQUESTS_PER_BLOCK record
        (storageOf (.ofBlock block) CONSOLIDATION_REQUEST_PREDEPLOY_ADDRESS) ∧
      -- The contract holds the storage after the take; other storage, accounts and codes stay.
      WritesStorage CONSOLIDATION_REQUEST_PREDEPLOY_ADDRESS
        (afterDequeue MAX_CONSOLIDATION_REQUESTS_PER_BLOCK TARGET_CONSOLIDATION_REQUESTS_PER_BLOCK
          (storageOf (.ofBlock block) CONSOLIDATION_REQUEST_PREDEPLOY_ADDRESS))
        (.ofBlock block) out.postState :=
  CONSOLIDATION_REQUEST.systemCall_dequeue (Nat.le_trans (by decide) hfork)
    (dequeues (Nat.le_trans (by decide) hfork))
    (by have := storageGasScale_le fork; simp only [SYSTEM_TRANSACTION_GAS]; omega)
    hcode hbounded

/-- From Pectra, the system call records the reads of all four metadata slots of the queue. -/
theorem systemCall_reads_metadata
    -- The environment of the block, the state of the block and the data of the call.
    {env : BlockEnvironment fork} {block : State.BlockState}
    {data : ByteArray} {out : SystemCallOutput}
    -- The fork is Pectra or later.
    (hfork : .pectra ≤ fork)
    -- The account at the consolidation request address must hold the code of EIP-7251.
    (hcode : (TransactionState.ofBlock block).getAccountCode
      CONSOLIDATION_REQUEST_PREDEPLOY_ADDRESS = .ok CODE)
    -- The counters of its storage meet the bounds under which the code computes as the EIP.
    (hbounded : Bounded (storageOf (.ofBlock block) CONSOLIDATION_REQUEST_PREDEPLOY_ADDRESS))
    -- The call on that block state returns this output.
    (ran : systemCall env block CONSOLIDATION_REQUEST_PREDEPLOY_ADDRESS data = .ok out) :
    -- The output state records each metadata slot at the contract address.
    ∀ slot : U256, slot < 4 →
      U256.toBeBytes slot ∈ out.postState.storageReads.getD
        CONSOLIDATION_REQUEST_PREDEPLOY_ADDRESS ∅ := by
  have active : .shapella ≤ fork := Nat.le_trans (by decide) hfork
  refine CONSOLIDATION_REQUEST.systemCall_reads_metadata (rest := 140000)
    feePathCode_CODE.systemJump dequeueStartCode_CODE ?_ active
    (by have := storageGasScale_le fork; simp only [SYSTEM_TRANSACTION_GAS]; omega)
    hcode hbounded ran
  intro msg S ss g r static acc storage bounded gas
  exact (deq_rest active static acc storage bounded gas).consequence
    (fun _ h => h) fun _ ⟨excess, count, ok, _⟩ => ⟨ok, excess, count⟩

/-! ## First-in, first-out delivery across blocks -/

/-- Each record reads only its own slots. -/
theorem reads_record : ReadsRecord SLOTS_PER_REQUEST record := by
  intro r s i h
  have h0 := h 0 (by decide)
  have h1 := h 1 (by decide)
  have h2 := h 2 (by decide)
  have h3 := h 3 (by decide)
  simp only [firstSlot, SLOTS_PER_REQUEST, BitVec.ofNat_add, BitVec.ofNat_mul,
    BitVec.add_zero] at h0 h1 h2 h3
  simp only [record, BitVec.mul_comm (4 : U256)]
  erw [h0, h1, h2, h3]
  rfl

/-- At the old tail, the new record holds the caller and both keys in input order. -/
theorem record_afterAdd (caller : Address) {input : ByteArray} {read : U256 → U256}
    -- The input has the required size.
    (hsize : input.size = 96)
    -- The new record fits below the end of storage.
    (hfit : firstSlot SLOTS_PER_REQUEST (read 3).toNat + SLOTS_PER_REQUEST ≤ 2 ^ 256) :
    -- The record comes entirely from this call, including after a drain.
    record (afterAdd SLOTS_PER_REQUEST (requestWords caller input) read) (read 3) =
      requestLog caller input := by
  have word (j : Nat) (hj : j < SLOTS_PER_REQUEST) :=
    afterAdd_word (width := SLOTS_PER_REQUEST) (words := requestWords caller input)
      (j := j) rfl hfit hj
  have h0 := word 0 (by decide)
  have h1 := word 1 (by decide)
  have h2 := word 2 (by decide)
  have h3 := word 3 (by decide)
  simp only [SLOTS_PER_REQUEST, BitVec.add_zero] at h0 h1 h2 h3
  simp only [record, BitVec.mul_comm (4 : U256)]
  erw [h0, h1, h2, h3]
  -- Join the three consecutive words of calldata at offsets 0, 32 and 64.
  change (wordBytes caller.toU256).extract 12 32 ++ wordBytes (loadWord input 0 32) ++
    wordBytes (loadWord input 32 32) ++ wordBytes (loadWord input 64 32) = _
  rw [wordBytes_loadWord_eq_extract (by omega), wordBytes_loadWord_eq_extract (by omega),
    wordBytes_loadWord_eq_extract (by omega), requestLog]
  have h := ByteArray.extract_zero_size (b := input)
  rw [hsize] at h
  simp [ByteArray.append_assoc, h]

private theorem queueRules :
    CONSOLIDATION_REQUEST.QueueRules SLOTS_PER_REQUEST requestWords requestLog where
  positive := by decide
  length := fun _ _ => rfl
  reads := reads_record
  fresh := fun caller _ _ => record_afterAdd caller
  add := by
    intro fork msg state steps ss paid
    -- The paid branch of the frame rule gives the storage writes.
    refine (spec_add (substate := ss) (returnData := .empty)
      (Nat.le_trans (by decide) paid.active) paid.caller paid.writable paid.account
      paid.size paid.fits paid.gas).consequence (fun _ h => h) ?_
    intro evm h
    have hp : pays (storageOf state msg.currentTarget) msg.value = true := paid.pays
    rw [ite_eq_left hp] at h
    exact h.2.2.1
  system := systemCall_dequeue

/-- Each system call returns up to two consolidations in order and keeps the rest. -/
theorem fifo
    -- The storage at both ends, the surviving calls and the bytes each system call returns.
    {initial final : U256 → U256} {events : List QueueEvent} {returns : List ByteArray}
    -- The calls run in order, linked by the storage of the contract alone.
    (run : CONSOLIDATION_REQUEST.Run SLOTS_PER_REQUEST initial events returns final) :
    -- The returns and the records still queued follow the list model of the queue.
    (returns, queuedRecords record final) =
      delivery MAX_CONSOLIDATION_REQUESTS_PER_BLOCK requestLog
        (queuedRecords record initial) events :=
  run.fifo queueRules

/-- Empty consolidation code after the withdrawal request call rejects the request phase.

The preceding call must succeed; an earlier failure takes precedence.

This is the empty-code rejection required by [EIP-7251][eip7251].

[eip7251]: https://eips.ethereum.org/EIPS/eip-7251#system-call -/
theorem readRequests_of_empty {env : BlockEnvironment fork} {body : BodyState}
    {mid : RequestsOutput}
    -- The fork is Pectra or later.
    (hfork : .pectra ≤ fork)
    -- The read of the withdrawal requests gives `mid`.
    (hwithdrawal : readRequest env { body, requestLists := [] }
      { requestType := .withdrawal, address := WITHDRAWAL_REQUEST_PREDEPLOY_ADDRESS } = .ok mid)
    -- After it, the consolidation request contract has no code.
    (hcode : (TransactionState.ofBlock mid.body.blockState).getAccountCode
      CONSOLIDATION_REQUEST_PREDEPLOY_ADDRESS = .ok .empty) :
    -- The read of the requests fails as an empty contract.
    readRequests env body =
      .error (.systemContractEmpty CONSOLIDATION_REQUEST_PREDEPLOY_ADDRESS) :=
  readRequests_of_empty_after
    (pre := [{ requestType := .withdrawal, address := WITHDRAWAL_REQUEST_PREDEPLOY_ADDRESS }])
    (requestContracts_of_pectra hfork) (by simp [List.foldlM_cons, hwithdrawal]) hcode

/-- No block request result succeeds when consolidation code is empty after withdrawals.

[EIP-7251][eip7251] requires rejection, not an empty list of consolidation requests.

[eip7251]: https://eips.ethereum.org/EIPS/eip-7251#system-call -/
theorem blockRequests_ne_ok_of_empty {env : BlockEnvironment fork} {body : BodyState}
    {mid : RequestsOutput} {depositContract : Address} {logs : List Log}
    {result : RequestsOutput}
    -- The fork is Pectra or later.
    (hfork : .pectra ≤ fork)
    -- The read of the withdrawal requests gives `mid`.
    (hwithdrawal : readRequest env { body, requestLists := [] }
      { requestType := .withdrawal, address := WITHDRAWAL_REQUEST_PREDEPLOY_ADDRESS } = .ok mid)
    -- After it, the consolidation request contract has no code.
    (hcode : (TransactionState.ofBlock mid.body.blockState).getAccountCode
      CONSOLIDATION_REQUEST_PREDEPLOY_ADDRESS = .ok .empty) :
    -- The requests of the block do not succeed.
    blockRequests depositContract env body logs ≠ .ok result :=
  blockRequests_ne_ok_of_readRequests_error hfork (readRequests_of_empty hfork hwithdrawal hcode)

end EthLib.Execution.Blocks.ConsolidationRequests
