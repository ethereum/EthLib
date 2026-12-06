module

public import EthLib.Execution.Proofs.Transactions.Unfold
public import EthLib.Execution.Proofs.Evm.Call.StateAborts
public import EthLib.Execution.Proofs.Transactions.NoncesFit
public import EthLib.Execution.Proofs.Transactions.FrameFees
public import EthLib.Execution.Proofs.Transactions.FrameGasBound
public import EthLib.Execution.Proofs.Transactions.FrameInclusion
public import EthLib.Execution.Proofs.Transactions.FrameNoncesFit
import EthLib.Execution.Proofs.Evm.Call.ContractAddress

/-!
# Proofs: a transaction aborts only with an error of the state

Before Hegotá, a transaction aborts only with an error of the state.

Every nonce of its block must be at most `2^64 - 1`.
-/

@[expose] public section

namespace EthLib.Execution.Transactions

open EthLib.Base (Fork)
open EthLib.Execution.Evm
open EthLib.Execution.State (BlockState TransactionState)

variable {fork : Fork}

/-! ## Errors that abort only as errors of the state -/

/-- The error aborts only as an error of the state. -/
private def Calm (e : EvmError) : Prop :=
  e.aborts = true → ∃ error, e = .state error

section Meter

variable {Meter : Type} [GasMeter Meter] [LawfulGasMeter Meter]

/-- The charge of an authorization fails only with a calm error. -/
private theorem calm_chargeAuthorization {done : Delegations Meter} {authority : Base.Address}
    {auth : Authorization} {e : EvmError} (h : chargeAuthorization done authority auth = .error e) :
    Calm e := by
  unfold chargeAuthorization at h
  dsimp only at h
  repeat' first
    | (rcases Base.bind_eq_error h with h | ⟨_, -, h⟩)
    | split at h
  all_goals first
    | cases h
    | (rw [LawfulGasMeter.charge_error h]; nofun)
    | (rw [LawfulGasMeter.chargeState_error h]; nofun)
    | exact fun _ => mapError_state_eq_error h

/-- One authorization fails only with a calm error. -/
private theorem calm_applyAuthorization {chainId : Nat} {done : Delegations Meter}
    {auth : Authorization} {e : EvmError} {read : TransactionState}
    (h : applyAuthorization fork chainId done auth = .error (e, read)) : Calm e := by
  unfold applyAuthorization at h
  dsimp only at h
  repeat' first
    | (rcases Base.bind_eq_error h with h | ⟨_, -, h⟩)
    | split at h
  all_goals first
    | cases h
    | (obtain ⟨e', he', hee⟩ := Base.mapError_eq_error h
       simp only [Function.comp_apply, Prod.mk.injEq] at hee
       first
         | exact fun _ => ⟨e', hee.1.symm⟩
         | (rw [← hee.1]
            unfold payAuthorization at he'
            split at he'
            · rcases Base.bind_eq_error he' with he' | ⟨_, -, he'⟩
              · exact calm_chargeAuthorization he'
              · cases he'
            · cases he'))

/-- A list of authorizations fails only with a calm error. -/
private theorem calm_foldlM_applyAuthorization {chainId : Nat} :
    ∀ {auths : List Authorization} {start : Delegations Meter} {e : EvmError}
      {read : TransactionState},
      auths.foldlM (applyAuthorization fork chainId) start = .error (e, read) → Calm e
  | [], _, _, _, h => by cases h
  | _ :: _, _, _, _, h => by
    rcases Base.bind_eq_error h with h | ⟨_, -, h⟩
    · exact calm_applyAuthorization h
    · exact calm_foldlM_applyAuthorization h

/-- The first frame of a message fails only with a calm error. -/
private theorem calm_prepareFirstFrame {chainId : Nat} {message : Message fork}
    {state : TransactionState} {substate : Substate} {auths : List Authorization}
    {paid : Std.ExtTreeSet Base.Address} {e : EvmError} {read : TransactionState}
    (h : prepareFirstFrame (Meter := Meter) chainId message state substate auths paid =
      .error (e, read)) : Calm e := by
  unfold prepareFirstFrame at h
  split at h <;> dsimp only at h <;>
  repeat' first
    | (rcases Base.bind_eq_error h with h | ⟨_, -, h⟩)
    | split at h
  all_goals first
    | (cases h; done)
    | (cases h; nofun)
    | exact calm_foldlM_applyAuthorization h
    | (obtain ⟨e', he', hee⟩ := Base.mapError_eq_error h
       simp only [Prod.mk.injEq] at hee
       rw [← hee.1]
       first
         | exact fun _ => ⟨e', rfl⟩
         | (rw [LawfulGasMeter.charge_error he']; nofun)
         | (rw [LawfulGasMeter.chargeState_error he']; nofun))

omit [LawfulGasMeter Meter] in
/-- The first frame of a message keeps the block and the transaction of the message. -/
private theorem env_prepareFirstFrame {chainId : Nat} {message : Message fork}
    {state : TransactionState} {substate : Substate} {auths : List Authorization}
    {paid : Std.ExtTreeSet Base.Address} {first : FirstFrame fork Meter}
    (h : prepareFirstFrame chainId message state substate auths paid = .ok first) :
    first.message.blockEnv = message.blockEnv ∧ first.message.txEnv = message.txEnv := by
  cases htarget : message.target with
  | none =>
    obtain ⟨-, -, -, rfl⟩ := prepareFirstFrame_create_eq_ok htarget h
    exact ⟨rfl, rfl⟩
  | some _ =>
    obtain ⟨_, -, _, _, _, -, -, -, ⟨-, rfl⟩ | ⟨_, _, _, -, -, -, rfl⟩⟩ :=
      prepareFirstFrame_call_eq_ok htarget h <;>
    exact ⟨rfl, rfl⟩

/-! ## The message and the run of a transaction -/

/-- A transaction message from a state whose nonces fit fails only with an error of the state.

The numbers that its environment pushes as words must fit them. -/
theorem processMessageCall_eq_error {chainId : Nat} {message : Message fork}
    {state : TransactionState} {substate : Substate} {auths : List Authorization}
    -- Every nonce of the state is at most `2^64 - 1`.
    {paid : Std.ExtTreeSet Base.Address} {e : EvmError} (hfit : state.NoncesFit)
    (hwords : WordsFit message.blockEnv message.txEnv)
    (h : processMessageCall (Meter := Meter) chainId message state substate auths paid =
      .error e) :
    ∃ error, e = .state error := by
  rw [processMessageCall_unfold] at h
  rcases hprep : prepareFirstFrame (Meter := Meter) chainId message state substate auths paid
    with ⟨e', read⟩ | first
  · rw [hprep] at h
    dsimp only at h
    split at h
    · rename_i aborts
      cases h
      exact calm_prepareFirstFrame hprep aborts
    · cases h
  · rw [hprep] at h
    dsimp only at h
    have fit := noncesFit_prepareFirstFrame hprep hfit
    -- The first frame keeps the environment of the message.
    obtain ⟨hblock, htx⟩ := env_prepareFirstFrame hprep
    have words : WordsFit first.message.blockEnv first.message.txEnv := hblock ▸ htx ▸ hwords
    split at h
    · rename_i hnone
      rcases Base.bind_eq_error h with h | ⟨_, -, h⟩
      · refine processCreateMessage_eq_error fit words ?_ h
        rw [prepareFirstFrame_create_nonce hprep hnone]
        decide
      · cases h
    · rcases Base.bind_eq_error h with h | ⟨_, -, h⟩
      · exact processMessage_eq_error fit words h
      · cases h

/-- A run of a transaction on a block whose nonces fit fails only with an error of the state.

The sender must start with a nonce below `2^64 - 1`.

The numbers that the block pushes as words must fit them, and so must the gas price. -/
private theorem runTransaction_eq_error {env : BlockEnvironment fork} {block : BlockState}
    {included : Included} {tx : Transaction} {e : EvmError}
    (hfit : (TransactionState.ofBlock block).NoncesFit) (hwords : env.WordsFit)
    (hprice : included.gasPrice < 2 ^ 256)
    (hsender : ((TransactionState.ofBlock block).getAccount included.sender).nonce < MAX_NONCE)
    (h : runTransaction Meter env block included tx = .error e) : ∃ error, e = .state error := by
  rw [runTransaction_unfold] at h
  rcases Base.bind_eq_error h with h | ⟨target, -, h⟩
  · unfold messageTarget at h
    split at h
    · cases h
    -- A transaction that creates encodes its sender and nonce to find the address of its account.
    --
    -- That nonce is below `2^64 - 1`, so the encoding succeeds.
    · obtain ⟨address, ha⟩ := createAddress_ok included.sender
        (Nat.lt_trans hsender (by decide))
      rw [ha] at h
      cases h
  rcases Base.bind_eq_error h with h | ⟨bought, hBought, h⟩
  · exact mapError_state_eq_error h
  have hbought := Base.mapError_ok_iff.mp hBought
  have fitBought : bought.NoncesFit := by
    intro address
    by_cases hs : address = included.sender
    · subst hs
      rw [(buyGas_sender rfl hbought).2.2]
      omega
    · unfold State.TransactionState.getAccount
      rw [(sameOutside_buyGas hbought address (by simpa using hs)).1]
      exact hfit address
  dsimp only at h
  rcases Base.bind_eq_error h with h | ⟨message, hmessage, h⟩
  · unfold transactionMessage at h
    split at h <;> cases h
  rcases Base.bind_eq_error h with h | ⟨output, -, h⟩
  · -- The message has the block environment and the gas price of the transaction.
    have henv : message.blockEnv = env ∧ message.txEnv.gasPrice = included.gasPrice := by
      unfold transactionMessage at hmessage
      split at hmessage
      · cases hmessage
        exact ⟨rfl, rfl⟩
      · cases hmessage
        exact ⟨rfl, rfl⟩
    refine processMessageCall_eq_error fitBought ⟨?_, ?_⟩ h
    · show message.blockEnv.WordsFit
      rw [henv.1]
      exact hwords
    · show message.txEnv.gasPrice < 2 ^ 256
      rw [henv.2]
      exact hprice
  rcases Base.bind_eq_error h with h | ⟨⟨settled, used⟩, -, h⟩
  · exact mapError_state_eq_error h
  rcases Base.bind_eq_error h with h | ⟨deleted, -, h⟩
  · exact mapError_state_eq_error h
  · cases h

end Meter

/-- A transaction that passes its inclusion check fails only with an error of the state.

Every nonce of the block must fit.

The numbers that the block pushes as words must fit them. -/
theorem processTransaction_eq_error {env : BlockEnvironment fork} {block : BlockState}
    {chainId : UInt64} {used : BlockGas} {included : Included} {tx : Transaction}
    {e : EvmError}
    (hfit : (TransactionState.ofBlock block).NoncesFit) (hwords : env.WordsFit)
    (hcheck : checkInclusion chainId env used (.ofBlock block) tx = .ok included)
    (h : processTransaction env block included tx = .error e) :
    ∃ error, e = .state error := by
  obtain ⟨hvalid, hnonce⟩ : validateTransaction fork included.sender tx =
      .ok included.intrinsicGas ∧
      tx.nonce.toNat = ((TransactionState.ofBlock block).getAccount included.sender).nonce := by
    obtain ⟨-, hv, -, -, -, -, -, -, hn, -⟩ := checkInclusion_ok hcheck
    exact ⟨hv, hn⟩
  -- The inclusion check keeps the nonce of the sender below `2^64 - 1`.
  have hsender : ((TransactionState.ofBlock block).getAccount included.sender).nonce <
      MAX_NONCE := by
    rw [← hnonce]
    exact (validateTransaction_ok hvalid).2.2.1
  -- The gas price is at most the maximum fee, a word, since that fee covers the base fee.
  have hprice : included.gasPrice < 2 ^ 256 := by
    obtain ⟨-, -, -, -, -, hfee, -, hgas, -⟩ := checkInclusion_ok hcheck
    rw [hgas]
    refine Nat.lt_of_le_of_lt (effectiveGasPrice_le_maxFeePerGas hfee) ?_
    cases tx <;> first | exact BitVec.isLt _ | simp [Transaction.maxFeePerGas]
  rw [processTransaction_unfold] at h
  split at h
  · exact runTransaction_eq_error hfit hwords hprice hsender h
  · exact runTransaction_eq_error hfit hwords hprice hsender h

/-! ## Frame transactions -/

/-- The claim of a proof frame aborts only with an error of the state, or in its call.

The call runs on the loop state with the read of the verifier.

It runs in the block and at the gas price of the frame. -/
private theorem proveClaim_error_call {blockEnv : BlockEnvironment fork} {env : FrameTxEnv}
    {gasPrice : Nat} {precompiles : Base.Address → Option Base.Address} {index : Nat}
    {frame : FrameTransactions.Frame} {run : FrameRun} {e : EvmError}
    (h : proveClaim fork blockEnv env gasPrice precompiles index frame run = .error e) :
    (∃ error, e = .state error) ∨
      ∃ (message : Message fork) (substate : Substate) (meter : FrameGasMeter)
        (held : GasMeter.gasHeld meter ≤ message.gas),
        message.blockEnv = blockEnv ∧ message.txEnv.gasPrice = gasPrice ∧
        processMessage fork message (run.state.recordAccountRead (env.tx.resolveTarget frame))
          substate meter held = .error e := by
  unfold proveClaim at h
  generalize frame.resolveClaim (Base.U256.fromBeBytes env.signatureHash) = claim at h
  obtain ⟨key, msg, proof⟩ := claim
  simp only [bind, Except.bind, pure, Except.pure] at h
  repeat' split at h
  all_goals try (cases h; done)
  -- The code of the verifier is missing.
  · next _ _ _ hget =>
      cases h
      obtain ⟨se, -, rfl⟩ := Base.mapError_eq_error_iff.mp hget
      exact .inl ⟨se, rfl⟩
  -- The call of the verifier aborts.
  · next _ _ _ _ _ _ _ hrun =>
      cases h
      exact .inr ⟨_, _, _, _, rfl, rfl, hrun⟩

/-- A frame transaction aborts only with an error of the state.

This holds when it passes its checks on a block whose nonces fit.

The numbers that the block pushes as words must fit them. -/
theorem processFrameTransaction_eq_error {blockEnv : BlockEnvironment fork} {chainId : UInt64}
    {used : BlockGas} {block : BlockState} {tx : FrameTransactions.FrameTransaction}
    {included : FrameIncluded fork} {precompiles : Base.Address → Option Base.Address}
    {e : EvmError} (hfit : block.NoncesFit) (hwords : blockEnv.WordsFit)
    (hcheck : checkFrameInclusion chainId blockEnv used (.ofBlock block) tx = .ok included)
    (h : processFrameTransaction fork blockEnv included.validation (included.env tx)
      included.fees (baseFeeOf blockEnv) (blobGasPriceOf blockEnv) included.state precompiles =
        .error (.aborted e)) :
    ∃ error, e = .state error := by
  obtain ⟨hw, hp⟩ := checkFrameInclusion_sameWrites hcheck
  have vin : FrameNoncesFit block included.state :=
    FrameNoncesFit.of_sameWrites hw hp ⟨hfit, rfl⟩
  -- The price per unit of gas of the frames fits a word.
  have hbase : baseFeeOf blockEnv < 2 ^ 256 := by
    unfold baseFeeOf
    split
    · exact hwords.2.2.2.1 _
    · exact Nat.two_pow_pos 256
  have hprice : included.fees.gasPrice < 2 ^ 256 :=
    frameFees_gasPrice_lt (checkFrameInclusion_frameFees hcheck)
      (checkFrameTransaction_maxFee_lt (checkFrameInclusion_ok hcheck).1) hbase
  rcases (frameSteps_noncesFit block).processFrameTransaction_error h vin with
    aborts | ⟨_, _, _, e', -, -, he⟩
  · rcases aborts with aborts | ⟨_, _, _, _, vs, -, ⟨read, prepared, hab⟩ |
      ⟨first, prepared, ran⟩⟩ | ⟨_, _, _, vs, hclaim⟩
    · exact ⟨_, aborts.1⟩
    · exact calm_prepareFirstFrame prepared hab
    -- The call starts on a state whose nonces fit, in the environment of the frame.
    · have fit := noncesFit_prepareFirstFrame prepared vs.1
      obtain ⟨hblock, htx⟩ := env_prepareFirstFrame prepared
      have words : WordsFit first.message.blockEnv first.message.txEnv := by
        rw [hblock, htx]
        exact ⟨hwords, hprice⟩
      exact processMessage_eq_error fit words ran
    -- The claim calls its verifier on a state whose nonces fit, after a read.
    · rcases proveClaim_error_call hclaim with hs | ⟨message, _, _, _, hblock, hgas, ran⟩
      · exact hs
      · have words : WordsFit message.blockEnv message.txEnv := by
          unfold WordsFit
          rw [hblock, hgas]
          exact ⟨hwords, hprice⟩
        exact processMessage_eq_error
          (FrameNoncesFit.of_sameWrites (SameWrites.recordAccountRead _ _) rfl vs).1 words ran
  · exact ⟨e', he⟩

end EthLib.Execution.Transactions
