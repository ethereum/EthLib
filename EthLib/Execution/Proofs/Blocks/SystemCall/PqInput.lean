module

public import EthLib.Execution.Proofs.Blocks.SystemCall.PqMemory
public import EthLib.Execution.Proofs.Blocks.SystemCall.PqRegistrations

/-!
# Proofs: the STATICCALL operands of EIP-8483

The [validator][v] and [builder][b] programs put the same domain and selector in memory.

They copy the signature from different offsets in the call data.

[v]: https://github.com/ethereum/EIPs/blob/255a0b123e449404e1fa8c732cd14a5afda3ca2b/EIPS/eip-8483.md#bytecode
[b]: https://github.com/ethereum/EIPs/blob/255a0b123e449404e1fa8c732cd14a5afda3ca2b/EIPS/eip-8483.md#builder-contract-bytecode
-/

@[expose] public section

namespace EthLib.Execution.Blocks.PqRegistrations

open EthLib.Base (Fork)
open EthLib.Execution.Evm EthLib.Execution.Evm.Logic
open EthLib.Execution.State (TransactionState)
open EthLib.Execution.Blocks.PqRegistrationPredeploys (VALIDATOR_CODE BUILDER_CODE)

variable {message : Message .hegota} {state : TransactionState} {substate : Substate} {gas : Nat}

local macro "input_step" : tactic =>
  `(tactic| evm_step [validatorCode_eq_ofNat, validatorCodeNumber_eq, builderCode_eq_ofNat,
    builderCodeNumber_eq])

local macro "input_code" : tactic =>
  `(tactic| evm_code [validatorCode_eq_ofNat, validatorCodeNumber_eq, builderCode_eq_ofNat,
    builderCodeNumber_eq])

-- Price the expansion from the size, without evaluating keys or hashes.
local macro "input_mem" : tactic => `(tactic| (
  try simp only [size_written, size_memoryExtend, size_wordBytes, size_bufferBytes,
    ByteArray.size_empty, Nat.reduceAdd, Nat.reduceSub, Nat.min_def, Nat.reduceLeDiff,
    Nat.reduceEqDiff, ↓reduceIte, size_hashBuffer]
  evm_mem
  try simp only [Nat.ceilDiv, Nat.reduceDiv, Nat.reduceAdd, Nat.reduceSub, Nat.reduceMul,
    Nat.reducePow, Nat.reduceLeDiff, ↓reduceIte]
  try simp only [memoryExtend_zero, ← bufferBytes_eq, Nat.sub_sub, Nat.reduceAdd]))

local macro "input_store" : tactic => `(tactic| (
  refine Triple.seq (mstore (by input_code) (by input_code) (by input_mem; omega)) ?_
  input_mem))

local macro "input_copy" : tactic => `(tactic| (
  refine Triple.seq (calldatacopy (by input_code) (by input_code) (by input_mem; omega)) ?_
  input_mem))

-- Step through the common instruction sequence in each concrete program.
local macro "prepare_input " msg:ident off:num len:ident : tactic => `(tactic| (
  have hfork : Fork.shapella ≤ .hegota := by decide
  -- The shared domain and CHAINID.
  input_step
  input_step
  input_store
  input_step
  input_step
  input_store
  -- Copy the BLS and leanXMSS keys.
  input_step
  input_step
  input_step
  input_copy
  input_step
  input_step
  refine Triple.seq (Logic.keccak256 (by input_code) (by input_code) (by input_mem; omega)) ?_
  input_mem
  change Triple _ (At _ $msg _ [keccak (memoryReadBytes (hashBuffer $msg) 0 152)]
    (hashBuffer $msg) _ _ _ _) _
  rw [read_hashBuffer (message := $msg) (by omega)]
  -- Store the digest at the message offset.
  input_step
  input_store
  -- The selector takes the first four bytes.
  input_step
  input_step
  input_step
  input_step
  input_store
  -- Store the three offsets and the key length.
  iterate 4 (input_step; input_step; input_store)
  -- Copy the key.
  input_step
  input_step
  input_step
  input_copy
  -- Store the message and signature lengths.
  iterate 2 (input_step; input_step; input_store)
  -- Take the signature from its contract-specific offset.
  input_step
  input_step
  input_step
  input_copy
  -- Push the output and input ranges, verifier address and available gas.
  iterate 6 input_step
  apply Triple.of_imp
  intro evm hat
  refine ⟨callBuffer $msg $off, _, hat, size_callBuffer _ _, read_callBuffer $len, ?_, ?_⟩ <;>
    omega))

/-- The validator code takes the signature after the sweep threshold. -/
theorem validator_input
    -- CHAINID can run in this frame.
    (hpure : message.txEnv.pure = false)
    -- The call has 2394 bytes of data.
    (hlen : message.calldata.size = 2394)
    -- The frame can pay for the instructions and memory growth.
    (hgas : 2000 ≤ gas) :
    -- The contract enters the hash computation with an empty stack and memory.
    Hoare .hegota (At VALIDATOR_CODE message 122 [] .empty gas state substate .empty)
      -- The proof at offset 130 goes into the ABI encoding for STATICCALL.
      (VerifierReady VALIDATOR_CODE message 262 130 gas state substate) := by
  prepare_input message 130 hlen

/-- The builder code takes the signature immediately after the leanXMSS key. -/
theorem builder_input
    -- CHAINID can run in this frame.
    (hpure : message.txEnv.pure = false)
    -- The call has 2352 bytes of data.
    (hlen : message.calldata.size = 2352)
    -- The frame can pay for the instructions and memory growth.
    (hgas : 2000 ≤ gas) :
    -- The contract enters the hash computation with an empty stack and memory.
    Hoare .hegota (At BUILDER_CODE message 106 [] .empty gas state substate .empty)
      -- The proof at offset 88 goes into the ABI encoding for STATICCALL.
      (VerifierReady BUILDER_CODE message 246 88 gas state substate) := by
  prepare_input message 88 hlen

end EthLib.Execution.Blocks.PqRegistrations
