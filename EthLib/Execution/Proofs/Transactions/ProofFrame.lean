module

public import EthLib.Execution.Proofs.Evm.Call.MessageCall
public import EthLib.Execution.Transactions.FrameProcess

/-!
# Proofs: the proof frames of EIP-8141

A protocol verifier proves a claim exactly when the gas covers its price and its check accepts.

A proof frame is charged its whole execution limit, and keeps only the reads of its claim.

A claim that fails makes the frame transaction invalid.

The pure context of a contract verifier runs only the opcodes that the EIP admits.

Source: [EIP-8141][eip-8141].

[eip-8141]: https://github.com/ethereum/EIPs/blob/8f98797088b5383c6ed99727c44322bf453a813d/EIPS/eip-8141.md#proof-frames
-/

@[expose] public section

namespace EthLib.Execution

open EthLib.Base
open EthLib.Execution.FrameTransactions

namespace Evm

/-! ## The protocol verifiers -/

/-- A protocol verifier proves a claim exactly when:

- the gas covers its price;
- its check accepts the proof.

Any other address proves none. -/
theorem proveWithProtocolVerifier_eq_true_iff {verifiers : ProofVerifiers} {address : Address}
    {key msg : Bytes32} {proof : ByteArray} {gas : Nat} :
    proveWithProtocolVerifier verifiers address key msg proof gas = true ↔
      (address = SECP256K1_VERIFIER ∧ SECP256K1_VERIFIER_GAS ≤ gas ∧
          secp256k1Verifier key msg proof = true) ∨
        (address = P256_VERIFIER ∧ P256_VERIFIER_GAS ≤ gas ∧ p256Verifier key msg proof = true) ∨
        (address = LEANSPHINCS_VERIFIER ∧ LEANSPHINCS_VERIFIER_GAS ≤ gas ∧
          leanSphincsVerifier verifiers key msg proof = true) := by
  -- The three addresses differ.
  have d12 : SECP256K1_VERIFIER ≠ P256_VERIFIER := by decide
  have d13 : SECP256K1_VERIFIER ≠ LEANSPHINCS_VERIFIER := by decide
  have d23 : P256_VERIFIER ≠ LEANSPHINCS_VERIFIER := by decide
  by_cases h1 : address = SECP256K1_VERIFIER
  · subst h1
    simp [proveWithProtocolVerifier, protocolVerifierGas, d12, d13]
  by_cases h2 : address = P256_VERIFIER
  · subst h2
    simp [proveWithProtocolVerifier, protocolVerifierGas, d12.symm, d23]
  by_cases h3 : address = LEANSPHINCS_VERIFIER
  · subst h3
    simp [proveWithProtocolVerifier, protocolVerifierGas, d13.symm, d23.symm]
  simp [proveWithProtocolVerifier, protocolVerifierGas, h1, h2, h3]

/-! ## The pure context -/

/-- From Hegotá, the code of a view whose frame is a proof frame runs in the pure context. -/
theorem TransactionEnvironment.pure_of_proof {txEnv : TransactionEnvironment fork}
    {view : FrameView} {frame : Frame} (hfork : .hegota ≤ fork) (hview : txEnv.frame = some view)
    (hframe : view.frame? = some frame) (hproof : frame.mode = .proof) : txEnv.pure = true := by
  simp [TransactionEnvironment.pure, hfork, hview, hframe, hproof]

/-- Before Hegotá, no code runs in the pure context. -/
theorem TransactionEnvironment.pure_of_lt_hegota (hfork : fork < .hegota)
    (txEnv : TransactionEnvironment fork) : txEnv.pure = false := by
  simp only [TransactionEnvironment.pure, Bool.and_eq_false_iff, decide_eq_false_iff_not]
  exact .inl (Nat.not_le_of_lt hfork)

/-- In the pure context, an opcode that EIP-8141 does not admit halts the frame. -/
theorem step_eq_impure {Meter : Type} [GasMeter Meter] {evm : Evm fork Meter} {op : Op}
    (hpc : evm.pc < evm.code.size) (hop : Op.ofByte fork evm.code[evm.pc] = some op)
    (hpure : evm.message.txEnv.pure = true) (hadmitted : op.pureAdmitted = false) :
    step fork evm = .error (.impureInstruction evm.code[evm.pc]) := by
  simp only [step, stepWith, hpc, ↓reduceDIte, hop, hpure, hadmitted, Bool.not_false,
    Bool.and_self, ite_true, id]
  rfl

/-- In the pure context, a STATICCALL to an address other than an allowed precompile halts. -/
theorem callStep_staticcall_impure {Meter : Type} [GasMeter Meter] {evm after : Evm fork Meter}
    {call : CallOperands} (hpop : popCallOperands .staticcall evm = .ok (call, after))
    (hpure : after.message.txEnv.pure = true) (hcallee : pureCallee fork call.address = false) :
    callStep .staticcall evm = .error (.impureInstruction 0xfa) := by
  have hkind : ¬(CallKind.staticcall = CallKind.call) := by decide
  simp only [callStep, callStepUsing, hpop, bind, Except.bind, hkind, false_and, and_false,
    ite_false, hpure, hcallee, Bool.not_false, and_self, ite_true]
  rfl

/-- The halt of an opcode that the pure context bans only stops the frame, as any halt does. -/
theorem impureInstruction_aborts (code : UInt8) :
    (EvmError.impureInstruction code).aborts = false :=
  rfl

end Evm

namespace Transactions

open Evm

variable {fork : Fork} {blockEnv : BlockEnvironment fork} {env : FrameTxEnv} {gasPrice : Nat}
  {precompiles : Address → Option Address} {index : Nat} {frame : Frame} {run : FrameRun}

/-! ## The claim of a proof frame -/

/-- At a protocol verifier, a claim holds exactly when:

- the frame pays its warm access;
- the verifier proves the claim with the rest of its execution limit.

The claim reads no state. -/
theorem proveClaim_of_isProtocolVerifier
    (hverifier : isProtocolVerifier fork (env.tx.resolveTarget frame) = true) :
    proveClaim fork blockEnv env gasPrice precompiles index frame run =
      .ok (decide (accountAccessCost fork false ≤ frame.limits.execution.toNat) &&
          proveWithProtocolVerifier blockEnv.verifiers (env.tx.resolveTarget frame)
            (frame.resolveClaim (U256.fromBeBytes env.signatureHash)).1.toBeBytes
            (frame.resolveClaim (U256.fromBeBytes env.signatureHash)).2.1.toBeBytes
            (frame.resolveClaim (U256.fromBeBytes env.signatureHash)).2.2
            (frame.limits.execution.toNat - accountAccessCost fork false),
        run.state) := by
  -- The verifier is warm, in the own access sets of the frame.
  have hwarm : env.tx.resolveTarget frame ∈ proofFrameWarm fork := by
    have hmem : env.tx.resolveTarget frame ∈ protocolVerifierAddresses := by
      simp only [isProtocolVerifier, Bool.and_eq_true, List.contains_iff_mem] at hverifier
      exact hverifier.2
    simp [proofFrameWarm, Std.ExtTreeSet.mem_insertMany_list, hmem]
  unfold proveClaim
  generalize frame.resolveClaim (U256.fromBeBytes env.signatureHash) = claim
  obtain ⟨key, msg, proof⟩ := claim
  by_cases hpay : accountAccessCost fork false ≤ frame.limits.execution.toNat
  · simp [hwarm, hverifier, hpay, Nat.not_lt.mpr hpay]
    rfl
  · simp [hwarm, hpay, Nat.lt_of_not_le hpay]
    rfl

/-- A claim only reads: it keeps the writes of the state, its block and its created accounts. -/
theorem proveClaim_sameWrites {holds : Bool} {state : State.TransactionState}
    (h : proveClaim fork blockEnv env gasPrice precompiles index frame run = .ok (holds, state)) :
    SameWrites state run.state ∧ state.parent = run.state.parent ∧
      state.createdAccounts = run.state.createdAccounts := by
  unfold proveClaim at h
  generalize frame.resolveClaim (U256.fromBeBytes env.signatureHash) = claim at h
  obtain ⟨key, msg, proof⟩ := claim
  simp only [bind, Except.bind, pure, Except.pure] at h
  -- Each branch keeps the state, records the read of the verifier, or copies the reads of its run.
  repeat' split at h
  all_goals
    cases h <;> first
      | exact ⟨.refl _, rfl, rfl⟩
      | exact ⟨SameWrites.recordAccountRead _ _, rfl, rfl⟩
      | exact ⟨(SameWrites.withReadsOf _ _).trans (SameWrites.recordAccountRead _ _), rfl, rfl⟩

/-- A claim keeps the pending code hashes. -/
theorem proveClaim_pendingCode {holds : Bool} {state : State.TransactionState}
    (h : proveClaim fork blockEnv env gasPrice precompiles index frame run = .ok (holds, state)) :
    state.pendingCode = run.state.pendingCode := by
  unfold proveClaim at h
  generalize frame.resolveClaim (U256.fromBeBytes env.signatureHash) = claim at h
  obtain ⟨key, msg, proof⟩ := claim
  simp only [bind, Except.bind, pure, Except.pure] at h
  -- Each branch keeps the state, records a read, or copies the reads of its run.
  repeat' split at h
  all_goals cases h <;> rfl

/-- A proof frame is charged its whole execution limit, with no state gas and no logs.

It succeeds exactly when its claim holds, and it keeps only the state of the claim. -/
theorem executeFrame_of_proof (hproof : frame.mode = .proof) :
    executeFrame fork blockEnv env gasPrice precompiles index frame run =
      (proveClaim fork blockEnv env gasPrice precompiles index frame run).map fun claim =>
        ⟨⟨if claim.1 then .success else .failure, ⟨frame.limits.execution.toNat, 0⟩, []⟩, 0,
          { run with state := claim.2 }⟩ := by
  unfold executeFrame
  simp only [hproof, ite_true]
  cases proveClaim fork blockEnv env gasPrice precompiles index frame run <;> rfl

/-- A proof frame that runs and fails makes the frame transaction invalid. -/
theorem runFrames_claimFailed {rest : List Frame} {loop : FrameLoop} {outcome : FrameOutcome}
    (hskip : loop.skip = false) (hproof : frame.mode = .proof)
    (hrun : executeFrame fork blockEnv env gasPrice precompiles index frame
      { loop.run with state := { loop.run.state with transientStorage := ∅ } } = .ok outcome)
    (hfail : outcome.receipt.status = .failure) :
    runFrames fork blockEnv env gasPrice precompiles (frame :: rest) index loop =
      .error (.invalid (.claimFailed index)) := by
  rw [runFrames]
  -- Opening a batch changes neither the skip flag nor the loop state.
  split <;> simp [hskip, hproof, hrun, hfail, bind, Except.bind, Except.mapError] <;> rfl

/-- A frame transaction whose frames make it invalid is invalid, for the same reason. -/
theorem processFrameTransaction_of_runFrames_invalid {validation : FrameValidation}
    {fees : FrameFees} {baseFee blobBaseFee : Nat} {state : State.TransactionState}
    {reason : FrameInvalidity}
    (hrun : runFrames fork blockEnv env fees.gasPrice precompiles env.tx.frames 0
      (.start env.tx state) = .error (.invalid reason)) :
    processFrameTransaction fork blockEnv validation env fees baseFee blobBaseFee state
      precompiles = .error (.invalid reason) := by
  simp only [processFrameTransaction, hrun, bind, Except.bind]

/-- A claim aborts only when the code of its verifier is missing from the state, or its call aborts.

That call is the message of the proof frame, on the code of the verifier.

It starts from the state with the read of the verifier.

In that call, the verifier has code. -/
theorem proveClaim_error {e : EvmError}
    (h : proveClaim fork blockEnv env gasPrice precompiles index frame run = .error e) :
    (∃ se, (run.state.recordAccountRead (env.tx.resolveTarget frame)).getCode
        ((run.state.recordAccountRead (env.tx.resolveTarget frame)).getAccount
          (env.tx.resolveTarget frame)).codeHash = .error se ∧ e = .state se) ∨
      ∃ code, ((run.state.recordAccountRead (env.tx.resolveTarget frame)).getAccount
            (env.tx.resolveTarget frame)).codeHash ≠ State.EMPTY_CODE_HASH ∧
        (run.state.recordAccountRead (env.tx.resolveTarget frame)).getCode
          ((run.state.recordAccountRead (env.tx.resolveTarget frame)).getAccount
            (env.tx.resolveTarget frame)).codeHash = .ok code ∧
        processMessage (Meter := FrameGasMeter) fork
          (proofMessage fork blockEnv env gasPrice precompiles index frame run code)
          (run.state.recordAccountRead (env.tx.resolveTarget frame))
          (proofSubstate fork env frame run) = .error e := by
  unfold proveClaim at h
  generalize frame.resolveClaim (U256.fromBeBytes env.signatureHash) = claim at h
  obtain ⟨key, msg, proof⟩ := claim
  simp only [bind, Except.bind, pure, Except.pure] at h
  repeat' split at h
  all_goals try (cases h; done)
  -- The code of the verifier is missing.
  · next _ _ _ hget =>
      cases h
      obtain ⟨se, hse, rfl⟩ := mapError_eq_error_iff.mp hget
      exact .inl ⟨se, hse, rfl⟩
  -- The call of the verifier aborts.
  · next _ _ _ _ hcode _ _ _ hrun =>
      cases h
      refine .inr ⟨_, by assumption, ?_, hrun⟩
      revert hcode
      generalize (run.state.recordAccountRead (env.tx.resolveTarget frame)).getCode
        ((run.state.recordAccountRead (env.tx.resolveTarget frame)).getAccount
          (env.tx.resolveTarget frame)).codeHash = r
      cases r <;> simp [Except.mapError]

/-- The message of a proof frame runs in the frame, sends no value, and calls the verifier. -/
theorem proofMessage_fields (code : ByteArray) :
    (proofMessage fork blockEnv env gasPrice precompiles index frame run code).txEnv.frame =
        some ⟨env, index, run.receipts⟩ ∧
      (proofMessage fork blockEnv env gasPrice precompiles index frame run code).shouldTransferValue
        = false ∧
      (proofMessage fork blockEnv env gasPrice precompiles index frame run code).isStatic = true ∧
      (proofMessage fork blockEnv env gasPrice precompiles index frame run code).currentTarget =
        env.tx.resolveTarget frame ∧
      (proofMessage fork blockEnv env gasPrice precompiles index frame run code).code = code :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- A claim fails when its target is neither a protocol verifier nor a contract verifier.

The target is a precompile, an account with no code, or a delegation.

A delegation is an EIP-7702 indicator, or from Hegotá an EIP-7851 indicator. -/
theorem proveClaim_false_of_nonVerifier
    (hnotProto : isProtocolVerifier fork (env.tx.resolveTarget frame) = false)
    (hnone : env.tx.resolveTarget frame ∈ precompileAddresses fork ∨
      (run.state.getAccount (env.tx.resolveTarget frame)).codeHash = State.EMPTY_CODE_HASH ∨
      ∃ code, run.state.getCode (run.state.getAccount (env.tx.resolveTarget frame)).codeHash
          = .ok code ∧ isDelegation fork code = true) :
    ∃ state, proveClaim fork blockEnv env gasPrice precompiles index frame run =
      .ok (false, state) := by
  -- Recording the read of the target changes no account and no code.
  replace hnone : env.tx.resolveTarget frame ∈ precompileAddresses fork ∨
      ((run.state.recordAccountRead (env.tx.resolveTarget frame)).getAccount
        (env.tx.resolveTarget frame)).codeHash = State.EMPTY_CODE_HASH ∨
      ∃ code, (run.state.recordAccountRead (env.tx.resolveTarget frame)).getCode
          ((run.state.recordAccountRead (env.tx.resolveTarget frame)).getAccount
            (env.tx.resolveTarget frame)).codeHash = .ok code ∧
        isDelegation fork code = true := hnone
  unfold proveClaim
  generalize frame.resolveClaim (U256.fromBeBytes env.signatureHash) = claim
  obtain ⟨key, msg, proof⟩ := claim
  simp only [bind, Except.bind, pure, Except.pure]
  split
  · exact ⟨_, rfl⟩
  simp only [hnotProto, Bool.false_eq_true, ite_false]
  rcases hnone with hpre | hempty | ⟨code, hcode, hdel⟩
  · simp only [hpre, ite_true]
    exact ⟨_, rfl⟩
  · by_cases hpre : env.tx.resolveTarget frame ∈ precompileAddresses fork
    · simp only [hpre, ite_true]
      exact ⟨_, rfl⟩
    · simp only [hpre, hempty, ite_false, ite_true]
      exact ⟨_, rfl⟩
  · by_cases hpre : env.tx.resolveTarget frame ∈ precompileAddresses fork
    · simp only [hpre, ite_true]
      exact ⟨_, rfl⟩
    · by_cases hempty : ((run.state.recordAccountRead (env.tx.resolveTarget frame)).getAccount
          (env.tx.resolveTarget frame)).codeHash = State.EMPTY_CODE_HASH
      · simp only [hpre, hempty, ite_false, ite_true]
        exact ⟨_, rfl⟩
      · simp only [hpre, hempty, ite_false, hcode, Except.mapError, hdel, ite_true]
        exact ⟨_, rfl⟩

/-- A first proof frame whose target is no verifier makes the transaction invalid.

The target is neither a protocol verifier nor a contract verifier.

It is a precompile, an account with no code, or a delegation.

A delegation is an EIP-7702 indicator, or from Hegotá an EIP-7851 indicator. -/
theorem processFrameTransaction_invalid_of_nonVerifier_proofFrame
    {validation : FrameValidation} {fees : FrameFees} {baseFee blobBaseFee : Nat}
    {state : State.TransactionState} {rest : List Frame}
    (hframes : env.tx.frames = frame :: rest) (hmode : frame.mode = .proof)
    (hnotProto : isProtocolVerifier fork (env.tx.resolveTarget frame) = false)
    (hnone : env.tx.resolveTarget frame ∈ precompileAddresses fork ∨
      (state.getAccount (env.tx.resolveTarget frame)).codeHash = State.EMPTY_CODE_HASH ∨
      ∃ code, state.getCode (state.getAccount (env.tx.resolveTarget frame)).codeHash =
          .ok code ∧ isDelegation fork code = true) :
    processFrameTransaction fork blockEnv validation env fees baseFee blobBaseFee state
      precompiles = .error (.invalid (.claimFailed 0)) := by
  apply processFrameTransaction_of_runFrames_invalid
  rw [hframes]
  obtain ⟨st, hst⟩ := proveClaim_false_of_nonVerifier (blockEnv := blockEnv)
    (gasPrice := fees.gasPrice) (precompiles := precompiles) (index := 0)
    (run := { (FrameLoop.start env.tx state).run with
      state := { (FrameLoop.start env.tx state).run.state with transientStorage := ∅ } })
    hnotProto hnone
  exact runFrames_claimFailed (by rfl) hmode
    (by rw [executeFrame_of_proof hmode, hst]; rfl) rfl

/-- At a contract verifier whose call completes, the claim holds exactly when the call has no error.

A delegation is an EIP-7702 indicator, or from Hegotá an EIP-7851 indicator, and is no verifier.

The claim keeps the read of the verifier and the reads of the call, and no write. -/
theorem proveClaim_of_contractVerifier {code : ByteArray}
    {ended : { evm : Evm fork FrameGasMeter //
      GasMeter.gasHeld evm.gas ≤
        (proofMessage fork blockEnv env gasPrice precompiles index frame run code).gas }}
    (hnotProto : isProtocolVerifier fork (env.tx.resolveTarget frame) = false)
    (hnotPre : env.tx.resolveTarget frame ∉ precompileAddresses fork)
    (hbudget : accountAccessCost fork
      (env.tx.resolveTarget frame ∉ proofFrameWarm fork) ≤
        frame.limits.execution.toNat)
    (hnonempty : (run.state.getAccount (env.tx.resolveTarget frame)).codeHash ≠
      State.EMPTY_CODE_HASH)
    (hcode : run.state.getCode (run.state.getAccount (env.tx.resolveTarget frame)).codeHash =
      .ok code)
    (hnotDel : isDelegation fork code = false)
    (hmsg : processMessage (Meter := FrameGasMeter) fork
      (proofMessage fork blockEnv env gasPrice precompiles index frame run code)
      (run.state.recordAccountRead (env.tx.resolveTarget frame))
      (proofSubstate fork env frame run) = .ok ended) :
    proveClaim fork blockEnv env gasPrice precompiles index frame run =
      .ok (ended.val.error.isNone,
        (run.state.recordAccountRead (env.tx.resolveTarget frame)).withReadsOf
          ended.val.state) := by
  -- Recording the read of the target changes no account and no code.
  replace hnonempty : ((run.state.recordAccountRead (env.tx.resolveTarget frame)).getAccount
      (env.tx.resolveTarget frame)).codeHash ≠ State.EMPTY_CODE_HASH := hnonempty
  replace hcode : (run.state.recordAccountRead (env.tx.resolveTarget frame)).getCode
      ((run.state.recordAccountRead (env.tx.resolveTarget frame)).getAccount
        (env.tx.resolveTarget frame)).codeHash = .ok code := hcode
  unfold proveClaim
  generalize frame.resolveClaim (U256.fromBeBytes env.signatureHash) = claim
  obtain ⟨key, msg, proof⟩ := claim
  -- The frame pays the access, and its target is a contract verifier with code.
  simp only [Nat.not_lt.mpr hbudget, hnotProto, hnotPre, hnonempty, hcode,
    ite_false, Bool.false_eq_true]
  simp only [Except.mapError, bind, Except.bind, hnotDel, Bool.false_eq_true, ite_false, hmsg, pure,
    Except.pure]

/-- From Hegotá, a verifier call is pure exactly when the frame at its index is a proof frame.

The frame that the message is built from plays no part; only the frame at its index does. -/
theorem proofMessage_pure_iff {code : ByteArray} (hfork : .hegota ≤ fork) :
    (proofMessage fork blockEnv env gasPrice precompiles index frame run code).txEnv.pure = true ↔
      (env.tx.frames[index]?).any (·.mode = .proof) = true := by
  simp [proofMessage, TransactionEnvironment.pure, FrameView.frame?, hfork]

/-- From Hegotá, a proof frame whose verifier call completes runs it as a pure static call.

The frame must be the one at its index, since the pure context reads that frame.

The data of the call is the claim of the frame: its key, then its message, then its proof.

The frame is charged its whole execution limit, with no state gas, no refund and no logs.

It keeps the receipts, the journal and the writes of the state.

The frame succeeds exactly when the call ends with no error. -/
theorem executeFrame_contract_proofFrame_isolation_of_frame {code : ByteArray}
    {ended : { evm : Evm fork FrameGasMeter //
      GasMeter.gasHeld evm.gas ≤
        (proofMessage fork blockEnv env gasPrice precompiles index frame run code).gas }}
    (hfork : .hegota ≤ fork)
    (hmode : frame.mode = .proof)
    (hframe : env.tx.frames[index]? = some frame)
    (hnotProto : isProtocolVerifier fork (env.tx.resolveTarget frame) = false)
    (hnotPre : env.tx.resolveTarget frame ∉ precompileAddresses fork)
    (hbudget : accountAccessCost fork
      (env.tx.resolveTarget frame ∉ proofFrameWarm fork) ≤
        frame.limits.execution.toNat)
    (hnonempty : (run.state.getAccount (env.tx.resolveTarget frame)).codeHash ≠
      State.EMPTY_CODE_HASH)
    (hcode : run.state.getCode (run.state.getAccount (env.tx.resolveTarget frame)).codeHash =
      .ok code)
    (hnotDel : isDelegation fork code = false)
    (hmsg : processMessage (Meter := FrameGasMeter) fork
      (proofMessage fork blockEnv env gasPrice precompiles index frame run code)
      (run.state.recordAccountRead (env.tx.resolveTarget frame))
      (proofSubstate fork env frame run) = .ok ended) :
    (proofMessage fork blockEnv env gasPrice precompiles index frame run code).txEnv.pure =
      true ∧
      (proofMessage fork blockEnv env gasPrice precompiles index frame run code).isStatic =
        true ∧
      (proofMessage fork blockEnv env gasPrice precompiles index frame run code).data =
        ⟨(frame.resolveClaim (U256.fromBeBytes env.signatureHash)).1.toBeBytes.toArray⟩ ++
          ⟨(frame.resolveClaim (U256.fromBeBytes env.signatureHash)).2.1.toBeBytes.toArray⟩ ++
          (frame.resolveClaim (U256.fromBeBytes env.signatureHash)).2.2 ∧
      ∃ outcome : FrameOutcome,
        executeFrame fork blockEnv env gasPrice precompiles index frame run = .ok outcome ∧
        outcome.refund = 0 ∧
        outcome.receipt.gasUsed = ⟨frame.limits.execution.toNat, 0⟩ ∧
        outcome.receipt.logs = [] ∧
        outcome.run.receipts = run.receipts ∧
        outcome.run.journal = run.journal ∧
        SameWrites outcome.run.state run.state ∧
        (outcome.receipt.status = .success ↔ ended.val.error = none) := by
  -- The pure context reads the frame at the index of the message, which is the frame that runs.
  have hpure :
      (proofMessage fork blockEnv env gasPrice precompiles index frame run code).txEnv.pure =
        true :=
    TransactionEnvironment.pure_of_proof (view := ⟨env, index, run.receipts⟩) hfork rfl hframe
      hmode
  -- The message sends the claim of the frame: its key, then its message, then its proof.
  have hdata :
      (proofMessage fork blockEnv env gasPrice precompiles index frame run code).data =
        ⟨(frame.resolveClaim (U256.fromBeBytes env.signatureHash)).1.toBeBytes.toArray⟩ ++
          ⟨(frame.resolveClaim (U256.fromBeBytes env.signatureHash)).2.1.toBeBytes.toArray⟩ ++
          (frame.resolveClaim (U256.fromBeBytes env.signatureHash)).2.2 := by
    unfold proofMessage
    generalize frame.resolveClaim (U256.fromBeBytes env.signatureHash) = claim
    obtain ⟨key, msg, proof⟩ := claim
    rfl
  refine ⟨hpure, rfl, hdata, ?_⟩
  rw [executeFrame_of_proof hmode, proveClaim_of_contractVerifier hnotProto hnotPre hbudget
    hnonempty hcode hnotDel hmsg]
  refine ⟨_, rfl, rfl, rfl, rfl, rfl, rfl,
    (SameWrites.withReadsOf _ _).trans (SameWrites.recordAccountRead _ _), ?_⟩
  cases ended.val.error <;> simp

/-- Proof frames never set the payer, even across open or failing atomic batches. -/
private theorem runFrames_proof_payer :
    ∀ (frames : List Frame) (index : Nat) (loop : FrameLoop) (run : FrameRun),
      (∀ f ∈ frames, f.mode = .proof) →
      loop.skip = false →
      loop.run.st.payer = none →
      (∀ p, loop.batch = some p → p.run.st.payer = none) →
      runFrames fork blockEnv env gasPrice precompiles frames index loop = .ok run →
      run.st.payer = none
  | [], _, loop, run, _, _, hpayer, _, h => by
    simp [runFrames] at h
    subst h
    exact hpayer
  | frame :: rest, index, loop, run, hall, hskip, h1, h2, h => by
    have hp : frame.mode = .proof := hall frame (by simp)
    have hrest : ∀ f ∈ rest, f.mode = .proof := fun f hf => hall f (by simp [hf])
    rw [runFrames] at h
    let loop0 : FrameLoop :=
      if frame.flags.atomicBatch = true ∧ loop.batch.isNone = true then
        { loop with batch := some ⟨index, loop.run⟩ }
      else loop
    have hloop0_skip : loop0.skip = false := by dsimp [loop0]; split <;> exact hskip
    have hloop0_payer : loop0.run.st.payer = none := by dsimp [loop0]; split <;> exact h1
    have hloop0_batch : ∀ p, loop0.batch = some p → p.run.st.payer = none := by
      intro p hp_eq
      dsimp [loop0] at hp_eq
      split at hp_eq
      · cases hp_eq; exact h1
      · exact h2 p hp_eq
    change (if loop0.skip = true then _ else _) = Except.ok run at h
    rw [ite_eq_right (by simp [hloop0_skip])] at h
    have hnoSender : ¬(frame.mode = .sender ∧ (!loop0.run.st.senderApproved) = true) := by
      rw [hp]
      exact fun hc => FrameMode.noConfusion hc.1
    rw [ite_eq_right hnoSender] at h
    obtain ⟨outcome, hout, htail⟩ := bind_ok_iff.mp h
    have hexec := mapError_ok_iff.mp hout
    rw [executeFrame_of_proof hp] at hexec
    cases hclaim : proveClaim fork blockEnv env gasPrice precompiles index frame
        { loop0.run with state := { loop0.run.state with transientStorage := ∅ } } with
    | error _ =>
      rw [hclaim] at hexec
      cases hexec
    | ok claim =>
      rw [hclaim] at hexec
      dsimp only [Except.map] at hexec
      cases hexec
      rcases claim with ⟨holds, stState⟩
      cases holds with
      | false =>
        dsimp only at htail
        simp [hp, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at htail
      | true =>
        dsimp only at htail
        simp only [ite_true] at htail
        have hnoFailProof : ¬(frame.mode = .proof ∧ FrameStatus.success = .failure) := by
          intro hc; cases hc.2
        have hnoFailVerify : ¬(frame.mode = .verify ∧ FrameStatus.success = .failure) := by
          intro hc; rw [hp] at hc; cases hc.1
        have hnoFailAssert : ¬(frame.mode = .assert ∧ FrameStatus.success = .failure) := by
          intro hc; rw [hp] at hc; cases hc.1
        rw [ite_eq_right hnoFailProof, ite_eq_right hnoFailVerify] at htail
        dsimp only [bind, Except.bind, pure, Except.pure] at htail
        rw [ite_eq_right hnoFailAssert] at htail
        let run1 : FrameRun := { loop0.run with
          state := stState
          receipts := applyRefunds loop0.run.receipts loop0.run.st.refunds ++
            [⟨FrameStatus.success, ⟨frame.limits.execution.toNat, 0⟩, []⟩]
          st := { loop0.run.st with refunds := ∅ }
          journal := { loop0.run.journal with refund := loop0.run.journal.refund + 0 } }
        let loop1 : FrameLoop := { loop0 with run := run1 }
        let loop2 : FrameLoop := match loop1.batch with
          | some point =>
            if FrameStatus.success = .failure then
              if (loop0.batch.isSome ∧ !frame.flags.atomicBatch) then
                { loop1 with run := run1.rollback point, batch := none }
              else { loop1 with run := run1.rollback point, skip := true }
            else if (loop0.batch.isSome ∧ !frame.flags.atomicBatch) then
              { loop1 with batch := none } else loop1
          | none => loop1
        have hloop2_skip : loop2.skip = false := by
          dsimp [loop2, loop1]
          cases hlb : loop0.batch
          · exact hloop0_skip
          · dsimp only
            split <;> exact hloop0_skip
        have hloop2_payer : loop2.run.st.payer = none := by
          dsimp [loop2, loop1]
          cases hlb : loop0.batch
          · exact hloop0_payer
          · dsimp only
            split <;> exact hloop0_payer
        have hloop2_batch : ∀ p, loop2.batch = some p → p.run.st.payer = none := by
          intro p hp_eq
          dsimp [loop2, loop1] at hp_eq
          cases hlb : loop0.batch with
          | none =>
            rw [hlb] at hp_eq
            cases hp_eq
          | some _ =>
            rw [hlb] at hp_eq
            dsimp only at hp_eq
            split at hp_eq
            · cases hp_eq
            · cases hp_eq
              exact hloop0_batch p hlb
        let loop3 : FrameLoop := if loop2.prefixEnd.isNone ∧ loop2.run.st.payer.isSome then
          { loop2 with prefixEnd := some ⟨index + 1, loop2.run⟩ } else loop2
        have hloop3_skip : loop3.skip = false := by dsimp [loop3]; split <;> exact hloop2_skip
        have hloop3_payer : loop3.run.st.payer = none := by
          dsimp [loop3]; split <;> exact hloop2_payer
        have hloop3_batch : ∀ p, loop3.batch = some p → p.run.st.payer = none := by
          intro p hp_eq; dsimp [loop3] at hp_eq; split at hp_eq <;> exact hloop2_batch p hp_eq
        exact runFrames_proof_payer rest (index + 1) loop3 run hrest hloop3_skip hloop3_payer
          hloop3_batch htail

/-- A frame transaction whose frames are all proof frames never succeeds.

Every proof frame keeps the payer unset, so the final check rejects the transaction. -/
theorem processFrameTransaction_all_proof_not_ok
    {validation : FrameValidation} {fees : FrameFees} {baseFee blobBaseFee : Nat}
    {state : State.TransactionState}
    (hall : ∀ f ∈ env.tx.frames, f.mode = .proof) :
    ∀ out, processFrameTransaction fork blockEnv validation env fees baseFee blobBaseFee
      state precompiles ≠ .ok out := by
  intro out h
  unfold processFrameTransaction at h
  obtain ⟨run, hrun, hrest⟩ := bind_ok_iff.mp h
  have hpayer := runFrames_proof_payer (blockEnv := blockEnv) (env := env)
    (gasPrice := fees.gasPrice) (precompiles := precompiles)
    env.tx.frames 0 (.start env.tx state) run hall rfl rfl (fun _ hp => by cases hp) hrun
  rw [hpayer] at hrest
  cases hrest

end Transactions

end EthLib.Execution
