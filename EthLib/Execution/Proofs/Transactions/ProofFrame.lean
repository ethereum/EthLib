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

Source: [EIP-8141][eip-8141], and [EIP-8141 at 2a8d5a46][eip-8141-2a8d5a46] for the two verifiers.

[eip-8141]: https://github.com/ethereum/EIPs/blob/e20631d9bdb1971a07c4670519237f5477c8d6cf/EIPS/eip-8141.md#proof-frames
[eip-8141-2a8d5a46]: https://github.com/ethereum/EIPs/blob/2a8d5a46622e01fe04eb602965c33fdd1cc6d57f/EIPS/eip-8141.md#protocol-verifiers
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
        (address = LEANSPHINCS_VERIFIER ∧ LEANSPHINCS_VERIFIER_GAS ≤ gas ∧
          leanSphincsVerifier verifiers key msg proof = true) := by
  -- The two addresses differ.
  have d : SECP256K1_VERIFIER ≠ LEANSPHINCS_VERIFIER := by decide
  by_cases h1 : address = SECP256K1_VERIFIER
  · subst h1
    simp [proveWithProtocolVerifier, protocolVerifierGas, d]
  by_cases h2 : address = LEANSPHINCS_VERIFIER
  · subst h2
    simp [proveWithProtocolVerifier, protocolVerifierGas, d.symm]
  simp [proveWithProtocolVerifier, protocolVerifierGas, h1, h2]

/-- The leanSPHINCS verifier accepts a proof exactly when:

- the proof is 5682 bytes, a 36-byte public key then a signature;
- the claim key is the Keccak-256 hash of that public key;
- the block's check accepts the signature of the message and four zero bytes. -/
theorem leanSphincsVerifier_eq_true_iff {verifiers : ProofVerifiers} {key msg : Bytes32}
    {proof : ByteArray} :
    leanSphincsVerifier verifiers key msg proof = true ↔
      proof.size = LEANSPHINCS_PROOF_LENGTH ∧
      key = Cryptography.Hash.Keccak.keccak256 (proof.extract 0 LEANSPHINCS_PUBLIC_KEY_LENGTH) ∧
      verifiers.leanSphincs (proof.extract 0 LEANSPHINCS_PUBLIC_KEY_LENGTH) (leanSphincsMessage msg)
        (proof.extract LEANSPHINCS_PUBLIC_KEY_LENGTH proof.size) = true := by
  simp [leanSphincsVerifier, and_assoc]
  intro _ _
  exact beq_iff_eq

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

/-- A claim that a protocol verifier proves with some gas, it proves with more gas. -/
theorem proveWithProtocolVerifier_of_le {verifiers : ProofVerifiers} {address : Address}
    {key msg : Bytes32} {proof : ByteArray} {gas more : Nat} (hle : gas ≤ more)
    (h : proveWithProtocolVerifier verifiers address key msg proof gas = true) :
    proveWithProtocolVerifier verifiers address key msg proof more = true := by
  rw [proveWithProtocolVerifier_eq_true_iff] at h ⊢
  rcases h with ⟨ha, hg, hv⟩ | ⟨ha, hg, hv⟩
  · exact .inl ⟨ha, Nat.le_trans hg hle, hv⟩
  · exact .inr ⟨ha, Nat.le_trans hg hle, hv⟩

/-- Away from the leanSPHINCS verifier, a claim does not depend on the checks of the block. -/
theorem proveWithProtocolVerifier_verifiers {address : Address} {key msg : Bytes32}
    {proof : ByteArray} {gas : Nat} (verifiers others : ProofVerifiers)
    (hne : address ≠ LEANSPHINCS_VERIFIER) :
    proveWithProtocolVerifier verifiers address key msg proof gas =
      proveWithProtocolVerifier others address key msg proof gas := by
  rw [Bool.eq_iff_iff, proveWithProtocolVerifier_eq_true_iff,
    proveWithProtocolVerifier_eq_true_iff]
  simp [hne]

/-- The secp256k1 verifier proves a claim exactly when the gas covers its price and it accepts. -/
theorem proveWithProtocolVerifier_secp256k1_iff {verifiers : ProofVerifiers} {key msg : Bytes32}
    {proof : ByteArray} {gas : Nat} :
    proveWithProtocolVerifier verifiers SECP256K1_VERIFIER key msg proof gas = true ↔
      SECP256K1_VERIFIER_GAS ≤ gas ∧ secp256k1Verifier key msg proof = true := by
  rw [proveWithProtocolVerifier_eq_true_iff]
  constructor
  · rintro (⟨-, accepted⟩ | ⟨other, -⟩)
    · exact accepted
    · exact absurd other (by decide)
  · exact fun accepted => .inl ⟨rfl, accepted⟩

/-- The leanSPHINCS verifier proves a claim exactly when the gas covers its price and it accepts. -/
theorem proveWithProtocolVerifier_leanSphincs_iff {verifiers : ProofVerifiers} {key msg : Bytes32}
    {proof : ByteArray} {gas : Nat} :
    proveWithProtocolVerifier verifiers LEANSPHINCS_VERIFIER key msg proof gas = true ↔
      LEANSPHINCS_VERIFIER_GAS ≤ gas ∧ leanSphincsVerifier verifiers key msg proof = true := by
  rw [proveWithProtocolVerifier_eq_true_iff]
  constructor
  · rintro (⟨other, -⟩ | ⟨-, accepted⟩)
    · exact absurd other (by decide)
    · exact accepted
  · exact fun accepted => .inr ⟨rfl, accepted⟩

/-- The checks that reject every proof prove no claim of the leanSPHINCS verifier. -/
theorem proveWithProtocolVerifier_rejectAll_leanSphincs (key message : Bytes32)
    (proof : ByteArray) (gas : Nat) :
    proveWithProtocolVerifier .rejectAll LEANSPHINCS_VERIFIER key message proof gas = false := by
  have hgas : protocolVerifierGas LEANSPHINCS_VERIFIER = some LEANSPHINCS_VERIFIER_GAS := by
    decide
  have h1 : ¬LEANSPHINCS_VERIFIER = SECP256K1_VERIFIER := by decide
  simp only [proveWithProtocolVerifier, hgas, h1, ite_false, leanSphincsVerifier,
    ProofVerifiers.rejectAll, Bool.and_false]

/-! ## The input of a protocol verifier -/

/-- A word claim has 66 bytes: the two length bytes, the key and the message. -/
theorem size_wordClaim (key msg : U256) : (wordClaim key msg).size = 66 := by
  simp [wordClaim]

/-- A word claim, then a proof, splits back into its key, its message and its proof. -/
theorem verifierInputParts_wordClaim (key msg : U256) (proof : ByteArray) :
    verifierInputParts (wordClaim key msg ++ proof) =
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
  simp only [verifierInputParts, hsize, hlengths.1, hlengths.2, ne_eq, not_true_eq_false,
    or_self, ite_false, hkeyWord, hmsgWord, hproof]

/-- A protocol verifier accepts a word claim and a proof exactly when it proves that claim. -/
theorem proveProtocolInput_wordClaim {verifiers : ProofVerifiers} {address : Address}
    (key msg : U256) (proof : ByteArray) (gas : Nat) :
    proveProtocolInput verifiers address (wordClaim key msg ++ proof) gas =
      proveWithProtocolVerifier verifiers address key.toBeBytes msg.toBeBytes proof gas := by
  simp only [proveProtocolInput, verifierInputParts_wordClaim]

/-- The checks that reject every proof accept no input of the leanSPHINCS verifier. -/
theorem proveProtocolInput_rejectAll_leanSphincs (input : ByteArray) (gas : Nat) :
    proveProtocolInput .rejectAll LEANSPHINCS_VERIFIER input gas = false := by
  unfold proveProtocolInput
  split
  · exact proveWithProtocolVerifier_rejectAll_leanSphincs _ _ _ _
  · rfl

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
      .ok (decide (accountAccessCost fork false ≤ frame.limits.execution.toNat) &&
          proveProtocolInput blockEnv.verifiers (env.tx.resolveTarget frame)
            (verifierInput env frame) (frame.limits.execution.toNat - accountAccessCost fork false),
        run.state) := by
  -- The verifier is warm, in the own access sets of the frame.
  have hwarm : env.tx.resolveTarget frame ∈ proofFrameWarm fork := by
    have hmem : env.tx.resolveTarget frame ∈ protocolVerifierAddresses := by
      simp only [isProtocolVerifier, Bool.and_eq_true, List.contains_iff_mem] at hverifier
      exact hverifier.2
    simp [proofFrameWarm, Std.ExtTreeSet.mem_insertMany_list, hmem]
  unfold proveClaim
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
        verifierInput env frame ∧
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
    (hrun : run.st.payer = none) (index : Nat) (failed ends : Prop) [Decidable failed]
    [Decidable ends] :
    let l1 : FrameLoop := { loop with run }
    let l2 : FrameLoop := match l1.batch with
      | some point =>
        if failed then
          if ends then { l1 with run := run.rollback point, batch := none }
          else { l1 with run := run.rollback point, skip := true }
        else if ends then { l1 with batch := none } else l1
      | none => l1
    LoopNoPayer (if l2.prefixEnd.isNone ∧ l2.run.st.payer.isSome then
      { l2 with prefixEnd := some ⟨index + 1, l2.run⟩ } else l2) := by
  intro l1 l2
  -- A failed frame of a batch rolls back to the start of the batch, which has no payer.
  have w2 : LoopNoPayer l2 := by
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
  -- The end of the validation prefix changes neither the run nor the batch.
  split
  · exact w2
  · exact w2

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
    extract_lets receipt r1 st1 journal1 r2 rr l1 l2 l3 jp2 jp3 at h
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
    change (if _ then _ else _) = _ at h
    split at h
    -- A proof frame is no `ASSERT` frame.
    · exact absurd (hp.symm.trans ‹_ ∧ _›.1) (by decide)
    exact runFrames_proof_payer rest (index + 1) l3 run hrest
      (LoopNoPayer.after v1 (run := r2) p2 index _ _) h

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
