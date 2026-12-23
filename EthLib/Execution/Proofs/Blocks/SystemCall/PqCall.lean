module

public import EthLib.Execution.Proofs.Blocks.SystemCall.PqDispatch
public import EthLib.Execution.Proofs.Blocks.SystemCall.PqEncoding
public import EthLib.Execution.Proofs.Evm.Logic.Call

/-!
# Proofs: the nested call of EIP-8483

The [validator][v] and [builder][b] paths send a static message with no value.

[v]: https://github.com/ethereum/EIPs/blob/255a0b123e449404e1fa8c732cd14a5afda3ca2b/EIPS/eip-8483.md#add-pq-registration-request
[b]: https://github.com/ethereum/EIPs/blob/255a0b123e449404e1fa8c732cd14a5afda3ca2b/EIPS/eip-8483.md#builder-pq-registration-request-contract
-/

@[expose] public section

namespace EthLib.Execution.Blocks.PqRegistrations

open EthLib.Base (U256 Address)
open EthLib.Execution.Evm EthLib.Execution.Evm.Logic
open EthLib.Execution.State (TransactionState)
open EthLib.Execution.Blocks.PqRegistrationPredeploys (VALIDATOR_CODE BUILDER_CODE)
open EthLib.Execution.Blocks.SystemContract

variable {message : Message .hegota} {state : TransactionState} {substate : Substate}
  {gas : Nat}

variable {code verifier : ByteArray} {pc offset : Nat} {evm caller : Evm .hegota Nat}
  {msg : Message .hegota}

/-- The frame suspended at STATICCALL and the message it sends to the verifier. -/
structure VerifierCall (code verifier : ByteArray) (pc offset : Nat) (message : Message .hegota)
    (state : TransactionState) (substate : Substate) (caller : Evm .hegota Nat)
    (msg : Message .hegota) : Prop where
  -- The byte at this call site is STATICCALL.
  opcode : ∃ h : pc < code.size, code[pc] = 0xfa
  -- The operands have left the stack.
  frame : At code message pc [] caller.memory caller.gas caller.state caller.substate .empty caller
  -- The input fits after rounding up to 82 words.
  size : caller.memory.size = 2624
  -- Both account reads follow the inhibitor read.
  reads : caller.state =
    ((checkedState message state).recordAccountRead LEANXMSS_VERIFIER_ADDRESS).recordAccountRead
      message.currentTarget
  logs : caller.substate.logs = substate.logs
  -- EIP-150 leaves enough gas for the response test even on an exceptional halt.
  retained : 100 ≤ caller.gas
  -- The total before the callee runs accounts for dispatch, memory and access.
  paid : message.gas ≤ caller.gas + msg.gas + 10000
  sender : msg.caller = message.currentTarget
  target : msg.target = some LEANXMSS_VERIFIER_ADDRESS
  current : msg.currentTarget = LEANXMSS_VERIFIER_ADDRESS
  address : msg.codeAddress = some LEANXMSS_VERIFIER_ADDRESS
  installed : msg.code = verifier
  input : msg.calldata = verifierInput message offset
  value : msg.value = 0
  depth : msg.depth = message.depth + 1
  static : msg.isStatic = true
  block : msg.blockEnv = message.blockEnv
  tx : msg.txEnv = message.txEnv

/-- The ordinary steps reach a running frame that sends exactly this message. -/
def Sends (initial caller : Evm .hegota Nat) (msg : Message .hegota) : Prop :=
  ∃ evm, Reaches (Step .hegota) initial evm ∧ evm.running = true ∧
    step .hegota evm = .ok (.child caller msg (resumeCall .hegota caller 0 0 32))

/-- The first child step determines both the suspended frame and the message. -/
theorem Sends.unique {initial a b : Evm .hegota Nat} {x y : Message .hegota}
    (h : Sends initial a x) (h' : Sends initial b y) : a = b ∧ x = y := by
  obtain ⟨_, reach, -, call⟩ := h
  obtain ⟨_, reach', -, call'⟩ := h'
  -- An ordinary step cannot coincide with a child step.
  induction reach with
  | refl =>
    cases reach' with
    | refl => rw [call] at call'; cases call'; exact ⟨rfl, rfl⟩
    | step hs _ =>
      cases hs with
      | next _ h | halt _ h _ => rw [call] at h; cases h
  | step hs _ ih =>
    cases reach' with
    | refl =>
      cases hs with
      | next _ h | halt _ h _ => rw [call'] at h; cases h
    | step hs' rest =>
      rw [Step.deterministic hs' hs] at rest
      exact ih call rest

/-- At the verifier call the access costs at most 3000 and one more word costs 4 gas. -/
private theorem verifier_gas {g : Nat} {access : AccessKind}
    -- After at most 3004 gas for access and memory, EIP-150 retains at least 6400 / 64.
    (hg : 9404 ≤ g)
    -- GAS fits in a word.
    (hfit : g < 2 ^ 256) :
    -- The call requests every unit of remaining gas.
    let cost := callBaseCost .hegota access
    let charge := messageCallGas .hegota 0 (BitVec.ofNat 256 g).toNat g 4 cost
    -- The caller can pay for the call.
    cost + 4 ≤ g ∧
    -- EIP-150 leaves enough to test the return value.
    100 ≤ g - (charge.cost + 4) ∧
    -- The cost outside the gas grant is at most 3004.
    g ≤ g - (charge.cost + 4) + charge.subCall + 3004 := by
  have hc : callBaseCost .hegota access ≤ 3000 := by cases access <;> decide
  have h : EthLib.Base.Fork.hegota ≥ .tangerineWhistle := by decide
  simp only [messageCallGas, messageCallGasUsing, h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hfit,
    show callBaseCost .hegota access + 4 ≤ g by omega, and_self, ↓reduceIte,
    maxMessageCallGas]
  refine ⟨trivial, ?_⟩
  omega

/-- The instruction sends the ABI bytes and resumes by copying up to one word. -/
theorem send_verifier
    -- The frame is at the STATICCALL of the contract.
    (hlt : pc < code.size) (hbyte : code[pc] = 0xfa)
    -- The frame may call this address and has room for the child.
    (hpure : message.txEnv.pure = false) (hdepth : message.depth + 1 ≤ STACK_DEPTH_LIMIT)
    -- The address holds the verifier code, possibly empty.
    (hc : state.getCode (state.getAccount LEANXMSS_VERIFIER_ADDRESS).codeHash = .ok verifier)
    -- The call follows no delegation.
    (hd : delegatedAddress .hegota verifier = none)
    -- The call starts with at least 14404 gas, which fits a word.
    (hg : 14404 ≤ message.gas) (hfit : message.gas < 2 ^ 256)
    -- Dispatch has cost at most 3000 gas.
    (hpaid : message.gas ≤ gas + 3000) (hle : gas ≤ message.gas)
    -- Dispatch added no log.
    {ss : Substate} (hl : ss.logs = substate.logs)
    -- The two ranges and the memory hold the operands of the call.
    (hr : VerifierReady code message pc offset gas (checkedState message state) ss evm) :
    -- The step hands the verifier message to the interpreter.
    ∃ caller msg, evm.running = true ∧
      step .hegota evm = .ok (.child caller msg (resumeCall .hegota caller 0 0 32)) ∧
      -- The message and suspended frame meet the registration interface.
      VerifierCall code verifier pc offset message state substate caller msg := by
  obtain ⟨mem, g, ⟨hcode, hj, hm, hpc, hst, hmem, hgas, hrunning, herr, hout, hs, hss, -⟩,
    hsize, hinput, hcost, hle'⟩ := hr
  subst mem g ss
  have add_slack (n : Nat) : n + 3004 + 5000 ≤ n + 10000 := by omega
  have growth : extendMemory evm.memory.size [(0, 2596), (0, 32)] =
      { cost := 4, expandBy := 32 } := by rw [hsize]; decide
  obtain ⟨hpay, hleft, htotal⟩ := verifier_gas (g := evm.gas)
    (access := AccessKind.of (EthLib.Base.toAddressMasked verifierWord)
      evm.substate.accessedAddresses) (by omega) (by omega)
  have hread : evm.state.getCode
      (evm.state.getAccount (EthLib.Base.toAddressMasked verifierWord)).codeHash =
        .ok verifier := by
    rw [hs, verifierWord_address]
    exact hc
  have hn : evm.message.txEnv.pure = false := by rw [hm, hpure]
  obtain ⟨stack, hstack, hstep⟩ := callStep_staticcall
    (i := 0) (isz := 2596) (o := 0) (osz := 32) (rest := [])
    (by decide) hst hread (fun _ => hd) (by rw [hm]; exact hdepth)
    (by rw [growth]; exact hpay) (by simp [hn])
  -- Decode the byte at the actual program counter.
  have stepEq := step_of_messageInstruction (evm := evm) (by rw [hpc, hcode]; exact hlt)
    (by simp only [hpc, hcode, hbyte]; exact ofByte_of_decode rfl (by decide))
    instruction_staticcall (messageInstruction_staticcall (by decide)) (by simp [hn])
  rw [stepEq, hstep]
  refine ⟨_, _, hrunning, rfl, ?_⟩
  -- The call step records the reads and applies the EIP-150 cap.
  rw [growth]
  refine ⟨⟨hlt, hbyte⟩,
    ⟨hcode, hj, hm, hpc, hstack, rfl, rfl, hrunning, herr, hout, rfl, rfl, rfl⟩,
    ?_, ?_, hl, hleft, ?_, ?_, ?_, ?_, ?_, rfl, hinput, rfl, ?_, rfl, ?_, ?_⟩
  · change (memoryExtend evm.memory 32).size = _
    rw [size_memoryExtend, hsize]
  · change (evm.state.recordAccountRead _).recordAccountRead evm.message.currentTarget = _
    rw [verifierWord_address, hm, hs]
  · exact Nat.le_trans (by omega : message.gas ≤ evm.gas + 5000)
      (Nat.le_trans (Nat.add_le_add_right htotal 5000) (add_slack _))
  · exact congrArg Message.currentTarget hm
  · exact congrArg some verifierWord_address
  · exact verifierWord_address
  · exact congrArg some verifierWord_address
  · exact congrArg (fun m : Message .hegota => m.depth + 1) hm
  · change evm.message.blockEnv = _
    rw [hm]
  · change evm.message.txEnv = _
    rw [hm]

end EthLib.Execution.Blocks.PqRegistrations
