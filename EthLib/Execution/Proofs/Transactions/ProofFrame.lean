module

public import EthLib.Execution.Proofs.Evm.Call.MessageCall
public import EthLib.Execution.Transactions.FrameProcess
import EthLib.Base.Proofs.Bytes
import EthLib.Base.Proofs.U256

/-!
# Proofs: the proof frames of EIP-8141

A protocol verifier proves a claim exactly when the gas covers its price and its check accepts.

A proof frame is charged its whole execution limit, and keeps only the reads of its claim.

A claim that fails makes the frame transaction invalid.

A frame transaction of proof frames alone sets no payer, so it never succeeds.

The pure context of a contract verifier runs only the opcodes that the EIP admits.

Source: [EIP-8141][eip-8141], and [EIP-8141 at 4cebdca7][eip-8141-verifiers] for the two verifiers.

[eip-8141]: https://github.com/ethereum/EIPs/blob/e20631d9bdb1971a07c4670519237f5477c8d6cf/EIPS/eip-8141.md#proof-frames
[eip-8141-verifiers]: https://github.com/ethereum/EIPs/blob/4cebdca7c381465dfe83f761be46786e8c63489c/EIPS/eip-8141.md#protocol-verifiers
-/

@[expose] public section

namespace EthLib.Execution

open EthLib.Base
open EthLib.Execution.FrameTransactions

namespace Evm

/-! ## The protocol verifiers -/

/-- A protocol verifier accepts an input exactly when:

- the gas covers its price;
- for the secp256k1 verifier, the input splits into a key, a message and a proof it accepts;
- for the leanSPHINCS verifier, its check accepts the input.

Any other address accepts none. -/
theorem proveProtocolInput_eq_true_iff {verifiers : ProofVerifiers} {address : Address}
    {input : ByteArray} {gas : Nat} :
    proveProtocolInput verifiers address input gas = true ↔
      -- The secp256k1 verifier, with enough gas, accepts the split input.
      (address = SECP256K1_VERIFIER ∧ SECP256K1_VERIFIER_GAS ≤ gas ∧
          ∃ key msg proof, secp256k1InputParts input = some (key, msg, proof) ∧
            secp256k1Verifier key msg proof = true) ∨
        -- The leanSPHINCS verifier, with enough gas, accepts the whole input.
        (address = LEANSPHINCS_VERIFIER ∧ LEANSPHINCS_VERIFIER_GAS ≤ gas ∧
          leanSphincsVerifier verifiers input = true) := by
  -- The two addresses differ.
  have d : SECP256K1_VERIFIER ≠ LEANSPHINCS_VERIFIER := by decide
  by_cases h1 : address = SECP256K1_VERIFIER
  · subst h1
    cases hparts : secp256k1InputParts input with
    | none => simp [proveProtocolInput, protocolVerifierGas, d, hparts]
    | some parts =>
      obtain ⟨key, msg, proof⟩ := parts
      simp only [proveProtocolInput, protocolVerifierGas, d, hparts]
      simp only [ite_true, Option.some.injEq, Prod.mk.injEq, Bool.and_eq_true, decide_eq_true_eq,
        true_and, false_and, or_false]
      constructor
      · exact fun ⟨hgas, hv⟩ => ⟨hgas, key, msg, proof, ⟨rfl, rfl, rfl⟩, hv⟩
      · rintro ⟨hgas, _, _, _, ⟨rfl, rfl, rfl⟩, hv⟩
        exact ⟨hgas, hv⟩
  by_cases h2 : address = LEANSPHINCS_VERIFIER
  · subst h2
    simp [proveProtocolInput, protocolVerifierGas, d.symm]
  simp [proveProtocolInput, protocolVerifierGas, h1, h2]

/-- The leanSPHINCS verifier accepts an input exactly when:

- the input is 6854 bytes;
- both length bytes are 40;
- the block's check accepts bytes 82 on as a signature of bytes 42 to 82 under bytes 2 to 42. -/
theorem leanSphincsVerifier_eq_true_iff {verifiers : ProofVerifiers} {input : ByteArray} :
    leanSphincsVerifier verifiers input = true ↔
      input.size = LEANSPHINCS_INPUT_LENGTH ∧ input[0]? = some 40 ∧ input[1]? = some 40 ∧
      verifiers.leanSphincs (input.extract 2 42) (input.extract 42 82)
        (input.extract 82 input.size) = true := by
  simp [leanSphincsVerifier, and_assoc]

/-- An address is a protocol verifier exactly from Hegotá, and only for the two addresses. -/
theorem isProtocolVerifier_eq_true_iff {fork : Fork} {address : Address} :
    isProtocolVerifier fork address = true ↔
      .hegota ≤ fork ∧ address ∈ protocolVerifierAddresses := by
  simp [isProtocolVerifier]

/-- From Hegotá, the protocol verifiers are the secp256k1 and the leanSPHINCS verifiers alone. -/
theorem isProtocolVerifier_iff_eq_or_eq {fork : Fork} {address : Address} :
    isProtocolVerifier fork address = true ↔
      .hegota ≤ fork ∧ (address = SECP256K1_VERIFIER ∨ address = LEANSPHINCS_VERIFIER) := by
  simp [isProtocolVerifier, protocolVerifierAddresses]

/-- From Hegotá, the secp256k1 verifier is a protocol verifier. -/
theorem isProtocolVerifier_SECP256K1_VERIFIER {fork : Fork} (hegota : .hegota ≤ fork) :
    isProtocolVerifier fork SECP256K1_VERIFIER = true :=
  isProtocolVerifier_eq_true_iff.mpr ⟨hegota, by simp [protocolVerifierAddresses]⟩

/-- From Hegotá, the leanSPHINCS verifier is a protocol verifier. -/
theorem isProtocolVerifier_LEANSPHINCS_VERIFIER {fork : Fork} (hegota : .hegota ≤ fork) :
    isProtocolVerifier fork LEANSPHINCS_VERIFIER = true :=
  isProtocolVerifier_eq_true_iff.mpr ⟨hegota, by simp [protocolVerifierAddresses]⟩

/-- An input that a protocol verifier accepts with some gas, it accepts with more gas. -/
theorem proveProtocolInput_of_le {verifiers : ProofVerifiers} {address : Address}
    {input : ByteArray} {gas more : Nat} (hle : gas ≤ more)
    (h : proveProtocolInput verifiers address input gas = true) :
    proveProtocolInput verifiers address input more = true := by
  rw [proveProtocolInput_eq_true_iff] at h ⊢
  rcases h with ⟨ha, hg, hv⟩ | ⟨ha, hg, hv⟩
  · exact .inl ⟨ha, Nat.le_trans hg hle, hv⟩
  · exact .inr ⟨ha, Nat.le_trans hg hle, hv⟩

/-- Away from the leanSPHINCS verifier, an input does not depend on the checks of the block. -/
theorem proveProtocolInput_verifiers {address : Address} {input : ByteArray} {gas : Nat}
    (verifiers others : ProofVerifiers) (hne : address ≠ LEANSPHINCS_VERIFIER) :
    proveProtocolInput verifiers address input gas =
      proveProtocolInput others address input gas := by
  rw [Bool.eq_iff_iff, proveProtocolInput_eq_true_iff, proveProtocolInput_eq_true_iff]
  simp [hne]

/-- The leanSPHINCS verifier accepts an input exactly when the gas covers its price and it does. -/
theorem proveProtocolInput_leanSphincs_iff {verifiers : ProofVerifiers} {input : ByteArray}
    {gas : Nat} :
    proveProtocolInput verifiers LEANSPHINCS_VERIFIER input gas = true ↔
      LEANSPHINCS_VERIFIER_GAS ≤ gas ∧ leanSphincsVerifier verifiers input = true := by
  rw [proveProtocolInput_eq_true_iff]
  constructor
  · rintro (⟨other, -⟩ | ⟨-, accepted⟩)
    · exact absurd other (by decide)
    · exact accepted
  · exact fun accepted => .inr ⟨rfl, accepted⟩

/-- The checks that reject every proof accept no input of the leanSPHINCS verifier. -/
theorem proveProtocolInput_rejectAll_leanSphincs (input : ByteArray) (gas : Nat) :
    proveProtocolInput .rejectAll LEANSPHINCS_VERIFIER input gas = false := by
  rw [← Bool.not_eq_true, proveProtocolInput_leanSphincs_iff, leanSphincsVerifier_eq_true_iff]
  simp [ProofVerifiers.rejectAll]

/-! ## The input of a protocol verifier -/

/-- A word claim has 66 bytes: the two length bytes, the key and the message. -/
theorem size_wordClaim (key msg : U256) : (wordClaim key msg).size = 66 := by
  simp [wordClaim]

/-- A word claim, then a proof, splits back into its key, its message and its proof. -/
theorem secp256k1InputParts_wordClaim (key msg : U256) (proof : ByteArray) :
    secp256k1InputParts (wordClaim key msg ++ proof) =
      some (key.toBeBytes, msg.toBeBytes, proof) := by
  have hsize : ¬(wordClaim key msg ++ proof).size < 66 := by
    rw [ByteArray.size_append, size_wordClaim]
    omega
  -- Both length bytes are 32.
  have hlengths : (wordClaim key msg ++ proof)[0]? = some 32 ∧
      (wordClaim key msg ++ proof)[1]? = some 32 := by
    constructor <;> simp [wordClaim, byteArray_getElem?_eq_data, Array.getElem?_append]
  -- The key and the message are the words at 2 and at 34.
  have hkey : (wordClaim key msg ++ proof).extract 2 34 = ⟨key.toBeBytes.toArray⟩ := by
    ext1
    simp [wordClaim]
  have hmsg : (wordClaim key msg ++ proof).extract 34 66 = ⟨msg.toBeBytes.toArray⟩ := by
    ext1
    simp [wordClaim, Array.extract_eq_empty_of_le]
  -- The proof is the rest.
  have hproof : (wordClaim key msg ++ proof).extract 66 (wordClaim key msg ++ proof).size =
      proof := by
    apply ByteArray.extract_append_eq_right
    · rw [size_wordClaim]
    · rw [ByteArray.size_append, size_wordClaim]
  have hkeyWord : claimWord (wordClaim key msg ++ proof) 2 = key := by
    unfold claimWord
    rw [hkey]
    exact U256.fromBeBytes_toBeBytes key
  have hmsgWord : claimWord (wordClaim key msg ++ proof) 34 = msg := by
    unfold claimWord
    rw [hmsg]
    exact U256.fromBeBytes_toBeBytes msg
  simp only [secp256k1InputParts, hsize, hlengths.1, hlengths.2, ne_eq, not_true_eq_false,
    or_self, ite_false, hkeyWord, hmsgWord, hproof]

/-- The secp256k1 verifier accepts a word claim and a proof exactly when:

- the gas covers its price;
- it accepts the proof for the key and the message. -/
theorem proveProtocolInput_wordClaim_secp256k1_iff {verifiers : ProofVerifiers}
    {key msg : U256} {proof : ByteArray} {gas : Nat} :
    proveProtocolInput verifiers SECP256K1_VERIFIER (wordClaim key msg ++ proof) gas = true ↔
      SECP256K1_VERIFIER_GAS ≤ gas ∧
        secp256k1Verifier key.toBeBytes msg.toBeBytes proof = true := by
  rw [proveProtocolInput_eq_true_iff, secp256k1InputParts_wordClaim]
  constructor
  · rintro (⟨-, hgas, _, _, _, hparts, accepted⟩ | ⟨other, -⟩)
    · cases hparts
      exact ⟨hgas, accepted⟩
    · exact absurd other (by decide)
  · exact fun ⟨hgas, accepted⟩ => .inl ⟨rfl, hgas, _, _, _, rfl, accepted⟩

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
- the verifier accepts the resolved claim and the proof with the rest of its execution limit.

The claim reads no state. -/
theorem proveClaim_of_isProtocolVerifier
    (hverifier : isProtocolVerifier fork (env.tx.resolveTarget frame) = true) :
    proveClaim fork blockEnv env gasPrice precompiles index frame run =
      .ok (decide (accountAccessCost fork .warm ≤ frame.limits.execution.toNat) &&
          proveProtocolInput blockEnv.verifiers (env.tx.resolveTarget frame)
            (verifierInput env frame) (frame.limits.execution.toNat - accountAccessCost fork .warm),
        run.state) := by
  -- The verifier is warm, in the own access sets of the frame.
  have hwarm : env.tx.resolveTarget frame ∈ proofFrameWarm fork := by
    have hmem : env.tx.resolveTarget frame ∈ protocolVerifierAddresses := by
      simp only [isProtocolVerifier, Bool.and_eq_true, List.contains_iff_mem] at hverifier
      exact hverifier.2
    simp [proofFrameWarm, Std.ExtTreeSet.mem_insertMany_list, hmem]
  have hkind : AccessKind.of (env.tx.resolveTarget frame) (proofFrameWarm fork) = .warm :=
    ite_eq_left hwarm
  unfold proveClaim
  by_cases hpay : accountAccessCost fork .warm ≤ frame.limits.execution.toNat
  · simp [hkind, hverifier, hpay, Nat.not_lt.mpr hpay]
    rfl
  · simp [hkind, hpay, Nat.lt_of_not_le hpay]
    rfl

/-- A claim only reads: it keeps the writes of the state, its block and its created accounts. -/
theorem proveClaim_sameWrites {holds : Bool} {state : State.TransactionState}
    (h : proveClaim fork blockEnv env gasPrice precompiles index frame run = .ok (holds, state)) :
    SameWrites state run.state ∧ state.blockState = run.state.blockState ∧
      state.createdAccounts = run.state.createdAccounts := by
  unfold proveClaim at h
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
      (AccessKind.of (env.tx.resolveTarget frame) (proofFrameWarm fork)) ≤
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

The data of the call is the resolved claim of the frame, with its length bytes, then its proof.

The frame is charged its whole execution limit, with no state gas, no refund and no logs.

It keeps the receipts, the journal and the writes of the state.

The frame succeeds exactly when the call ends with no error. -/
theorem executeFrame_contract_proofFrame_isolation_of_frame {code : ByteArray}
    -- The frame in which the verifier call ends, with no more gas than its message.
    {ended : { evm : Evm fork FrameGasMeter //
      GasMeter.gasHeld evm.gas ≤
        (proofMessage fork blockEnv env gasPrice precompiles index frame run code).gas }}
    -- The fork is Hegotá or later.
    (hfork : .hegota ≤ fork)
    -- The frame is a proof frame.
    (hmode : frame.mode = .proof)
    -- It is the frame of the transaction at `index`.
    (hframe : env.tx.frames[index]? = some frame)
    -- Its resolved target is no protocol verifier.
    (hnotProto : isProtocolVerifier fork (env.tx.resolveTarget frame) = false)
    -- That target is no precompile.
    (hnotPre : env.tx.resolveTarget frame ∉ precompileAddresses fork)
    -- The execution limit of the frame pays the access to the target.
    (hbudget : accountAccessCost fork
      (AccessKind.of (env.tx.resolveTarget frame) (proofFrameWarm fork)) ≤
        frame.limits.execution.toNat)
    -- The account at the target has code, not the empty code.
    (hnonempty : (run.state.getAccount (env.tx.resolveTarget frame)).codeHash ≠
      State.EMPTY_CODE_HASH)
    -- Its code is `code`.
    (hcode : run.state.getCode (run.state.getAccount (env.tx.resolveTarget frame)).codeHash =
      .ok code)
    -- That code is no delegation indicator.
    (hnotDel : isDelegation fork code = false)
    -- The verifier call runs, after the read of the target, and ends in `ended`.
    (hmsg : processMessage (Meter := FrameGasMeter) fork
      (proofMessage fork blockEnv env gasPrice precompiles index frame run code)
      (run.state.recordAccountRead (env.tx.resolveTarget frame))
      (proofSubstate fork env frame run) = .ok ended) :
    -- The message of the call is pure.
    (proofMessage fork blockEnv env gasPrice precompiles index frame run code).txEnv.pure =
      true ∧
      -- It is static.
      (proofMessage fork blockEnv env gasPrice precompiles index frame run code).isStatic =
        true ∧
      -- Its data is the resolved claim of the frame, then its proof.
      (proofMessage fork blockEnv env gasPrice precompiles index frame run code).calldata =
        verifierInput env frame ∧
      -- The frame runs and gives some outcome `outcome`.
      ∃ outcome : FrameOutcome,
        executeFrame fork blockEnv env gasPrice precompiles index frame run = .ok outcome ∧
        -- The outcome has no refund.
        outcome.refund = 0 ∧
        -- The receipt charges the whole execution limit, and no state gas.
        outcome.receipt.gasUsed = ⟨frame.limits.execution.toNat, 0⟩ ∧
        -- The receipt has no logs.
        outcome.receipt.logs = [] ∧
        -- The run keeps the receipts so far.
        outcome.run.receipts = run.receipts ∧
        -- It keeps the journal.
        outcome.run.journal = run.journal ∧
        -- Its state has the writes of the state before.
        SameWrites outcome.run.state run.state ∧
        -- The frame succeeds exactly when the call ends with no error.
        (outcome.receipt.status = .success ↔ ended.val.error = none) := by
  -- The pure context reads the frame at the index of the message, which is the frame that runs.
  have hpure :
      (proofMessage fork blockEnv env gasPrice precompiles index frame run code).txEnv.pure =
        true :=
    TransactionEnvironment.pure_of_proof (view := ⟨env, index, run.receipts⟩) hfork rfl hframe
      hmode
  refine ⟨hpure, rfl, rfl, ?_⟩
  rw [executeFrame_of_proof hmode, proveClaim_of_contractVerifier hnotProto hnotPre hbudget
    hnonempty hcode hnotDel hmsg]
  refine ⟨_, rfl, rfl, rfl, rfl, rfl, rfl,
    (SameWrites.withReadsOf _ _).trans (SameWrites.recordAccountRead _ _), ?_⟩
  cases ended.val.error <;> simp

/-! ## Frame transactions of proof frames alone -/

/-- The loop state has no payer, nor has the point before its open batch. -/
private def LoopNoPayer (loop : FrameLoop) : Prop :=
  loop.run.st.payer = none ∧ ∀ point, loop.batch = some point → point.run.st.payer = none

/-- The loop after a frame whose run has no payer has none either. -/
private theorem LoopNoPayer.after {loop : FrameLoop} (valid : LoopNoPayer loop) {run : FrameRun}
    (hrun : run.st.payer = none) (failed ends : Prop) [Decidable failed]
    [Decidable ends] :
    let l1 : FrameLoop := { loop with run }
    let l2 : FrameLoop := match l1.batch with
      | some point =>
        if failed then
          if ends then { l1 with run := run.rollback point, batch := none }
          else { l1 with run := run.rollback point, skip := true }
        else if ends then { l1 with batch := none } else l1
      | none => l1
    LoopNoPayer l2 := by
  intro l1 l2
  -- A failed frame of a batch rolls back to the start of the batch, which has no payer.
  dsimp only [l2, l1]
  split
  · rename_i point hpoint
    have hback : (run.rollback point).st.payer = none := valid.2 point hpoint
    split
    · split
      · exact ⟨hback, fun _ hp => nomatch hp⟩
      · exact ⟨hback, valid.2⟩
    · split
      · exact ⟨hrun, fun _ hp => nomatch hp⟩
      · exact ⟨hrun, valid.2⟩
  · exact ⟨hrun, valid.2⟩

/-- A run of proof frames that returns a result ends with no payer, if its loop state has none. -/
private theorem runFrames_proof_payer :
    ∀ (frames : List Frame) (index : Nat) (loop : FrameLoop) (run : FrameRun),
      (∀ f ∈ frames, f.mode = .proof) → LoopNoPayer loop →
      runFrames fork blockEnv env gasPrice precompiles frames index loop = .ok run →
      run.st.payer = none
  | [], _, loop, run, _, valid, h => by
    cases h
    exact valid.1
  | frame :: rest, index, loop, run, hall, valid, h => by
    have hp : frame.mode = .proof := hall frame List.mem_cons_self
    have hrest : ∀ f ∈ rest, f.mode = .proof := fun f hf => hall f (List.mem_cons_of_mem _ hf)
    rw [runFrames] at h
    -- Opening a batch records the loop state, which has no payer.
    have v1 : LoopNoPayer (if frame.flags.atomicBatch = true ∧ loop.batch.isNone = true then
        { loop with batch := some ⟨index, loop.run⟩ } else loop) := by
      split
      · exact ⟨valid.1, fun point hpoint => by cases hpoint; exact valid.1⟩
      · exact valid
    generalize (if frame.flags.atomicBatch = true ∧ loop.batch.isNone = true then
      { loop with batch := some ⟨index, loop.run⟩ } else loop) = loop at h v1
    clear valid
    by_cases hskip : loop.skip = true
    -- A skipped frame keeps the frame state.
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hskip)] at h
      refine runFrames_proof_payer rest (index + 1) _ run hrest ?_ h
      split
      · exact v1
      · exact ⟨v1.1, fun _ hpoint => nomatch hpoint⟩
    rw [ite_eq_right_of_eq_false _ _ (eq_false hskip)] at h
    extract_lets r0 src run0 ends jp at h
    split at h
    · cases h
    obtain ⟨outcome, hout, h⟩ := bind_ok_iff.mp h
    -- A proof frame keeps the frame state of its run.
    have hst : outcome.run.st = loop.run.st := by
      have hexec := mapError_ok_iff.mp hout
      rw [executeFrame_of_proof hp] at hexec
      cases hclaim : proveClaim fork blockEnv env gasPrice precompiles index frame
          { loop.run with state := { loop.run.state with transientStorage := ∅ } } <;>
        rw [hclaim] at hexec <;> cases hexec
      rfl
    extract_lets receipt r1 st1 journal1 r2 rr l1 l2 jp2 at h
    -- Emptying the refunds keeps the payer.
    have p2 : r2.st.payer = none := by
      show outcome.run.st.payer = none
      rw [hst]
      exact v1.1
    split at h
    · cases h
    change (if _ then _ else _) = _ at h
    split at h
    · cases h
    exact runFrames_proof_payer rest (index + 1) _ run hrest
      (LoopNoPayer.after v1 (run := r2) p2 _ _) h

/-- A frame transaction whose frames are all proof frames returns no output.

No proof frame sets a payer, so the run ends in an error or with no payer. -/
theorem processFrameTransaction_ne_ok_of_all_proof {validation : FrameValidation}
    {fees : FrameFees} {baseFee blobBaseFee : Nat} {state : State.TransactionState}
    {out : FrameTxOutput} (hall : ∀ f ∈ env.tx.frames, f.mode = .proof) :
    processFrameTransaction fork blockEnv validation env fees baseFee blobBaseFee state
      precompiles ≠ .ok out := by
  intro h
  unfold processFrameTransaction at h
  obtain ⟨run, hrun, hrest⟩ := bind_ok_iff.mp h
  have hpayer := runFrames_proof_payer env.tx.frames 0 (.start env.tx state) run hall
    ⟨rfl, fun _ hp => nomatch hp⟩ hrun
  -- No payer at the end makes the transaction invalid.
  rw [hpayer] at hrest
  cases hrest

end Transactions

end EthLib.Execution
