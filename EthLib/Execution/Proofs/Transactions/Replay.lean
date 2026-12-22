module

public import EthLib.Execution.Proofs.Transactions.Unfold
public import EthLib.Execution.Proofs.Evm.Call.Unmarked
public import EthLib.Execution.Proofs.Transactions.NoAccount
public import EthLib.Execution.Proofs.Transactions.Deletion
public import EthLib.Execution.Proofs.Transactions.Inclusion

/-!
# Proofs: a transaction that runs raises the nonce of its sender

Replay protection rests on one fact: once a transaction runs, its nonce cannot be used again.

Section 6 of the [Yellow Paper][yp], Shanghai version, gives the nonce check.

Its Section 6.2 gives the gas purchase, which adds one to the nonce of the sender.

Other sources:

- [EIP-161][e161]: from Spurious Dragon, the empty touched accounts go at the end.
- [EIP-3607][e3607]: the sender of a transaction has no deployed code.
- [EIP-6780][e6780]: from Cancun, SELFDESTRUCT marks only accounts created in the transaction.

[yp]: https://github.com/ethereum/yellowpaper/blob/efc5f9a1f356cba376c978eedb63cb0363c2aa85/Paper.tex
[e3607]: https://eips.ethereum.org/EIPS/eip-3607#specification
[e6780]: https://eips.ethereum.org/EIPS/eip-6780#specification
[e161]: https://eips.ethereum.org/EIPS/eip-161#specification
-/

@[expose] public section

namespace EthLib.Execution.Transactions

open EthLib.Base
open EthLib.Execution.Evm
open EthLib.Execution.State (EMPTY_CODE_HASH)

variable {fork : Fork} {tx : Transaction}

/-! ## The message -/

section Meter

variable {Meter : Type} [GasMeter Meter]

/-- The output of a frame lowers no nonce of its frame, as the write of pending code keeps them. -/
private theorem nonce_ofFrame (evm : Evm fork Meter) (refund : Nat)
    (touched : Std.ExtTreeSet Address) (start : State.TransactionState) (address : Address)
    (h : NonceLe start evm.state) :
    (start.getAccount address).nonce ≤
      ((CallOutput.ofFrame evm refund touched).state.getAccount address).nonce := by
  rw [state_ofFrame]
  split
  · exact h address
  · refine State.TransactionState.writePendingCode_induction (P := NonceLe start) fork h
      (fun t a c _ ht => ht.trans (nonceLe_adoptCode t a c)) (fun t ht => ht) address

/-- A creation goes to an address with nonce 0, and before Pectra a call runs its target's code. -/
private theorem prepareFirstFrame_nonce_code {chainId : Nat} {message : Message fork}
    {state : State.TransactionState} {substate : Substate} {auths : List Authorization}
    {paid : Std.ExtTreeSet Address} {first : FirstFrame fork Meter}
    -- The preparation of the first frame succeeds with `first`.
    (h : prepareFirstFrame (Meter := Meter) chainId message state substate auths paid =
      .ok first) :
    -- A creation goes to an address with nonce 0 in the state before the preparation.
    (message.target = none → (state.getAccount message.currentTarget).nonce = 0) ∧
      -- Before Pectra, the code of a call is the code at its target in the state of the frame.
      (fork < .pectra → ∀ t, message.target = some t →
        first.state.getCode (first.state.getAccount t).codeHash = .ok first.message.code) := by
  cases htarget : message.target with
  | none =>
    obtain ⟨run, -⟩ := prepareFirstFrame_create_steps htarget h
    refine ⟨fun _ => ?_, nofun⟩
    simpa using State.TransactionState.nonce_eq_zero_of_accountDeployable run.deployable
  | some target =>
    refine ⟨nofun, fun hp t ht => ?_⟩
    cases ht
    obtain ⟨run, rfl⟩ := prepareFirstFrame_call_steps htarget h
    -- The frame runs the code of the recipient, or of the delegate that this code names.
    refine run.result_of (fun _ => ?_) fun delegate _ hdel => ?_
    · have hlt : ¬.hegota ≤ fork := Nat.not_le.mpr (Nat.lt_trans hp (by decide))
      simpa only [FirstFrame.ofMeter, firstFrameCode, isKeyedCode, hlt, decide_false,
        Bool.false_and, Bool.false_eq_true, and_false, ↓reduceIte] using run.codeOk
    -- Before Pectra, no code names a delegate.
    have hnot : ¬fork ≥ .pectra := Nat.not_le.mpr hp
    simp only [hnot, false_and, ↓reduceIte, reduceCtorEq] at hdel

/-- A message call, failed or not, keeps or raises a nonce above 0 and never marks that account. -/
theorem processMessageCall_keeps {Meter : Type} [GasMeter Meter] [LawfulGasMeter Meter]
    {chainId : Nat} {message : Message fork} {state : State.TransactionState}
    {substate : Substate} {auths : List Authorization} {paid : Std.ExtTreeSet Address}
    {output : CallOutput} {address : Address}
    -- The message call gives `output`, with or without an error.
    (h : processMessageCall (Meter := Meter) chainId message state substate auths paid =
      .ok output)
    -- A call must run at the address it is sent to.
    (target : ∀ t, message.target = some t → message.currentTarget = t)
    -- The account at `address` has a nonce of at least 1 at the start.
    (nonce : 1 ≤ (state.getAccount address).nonce)
    -- The account must not be created at the start.
    (fresh : address ∉ state.createdAccounts)
    -- Nothing must be marked at the start.
    (empty : ∀ marked, marked ∉ substate.accountsToDelete)
    -- Before Cancun, the account must have no code, and the message no authorization.
    (code : fork < .dencun →
      auths = [] ∧ (state.getAccount address).codeHash = EMPTY_CODE_HASH) :
    -- The nonce of the account at the end is at least its nonce at the start.
    (state.getAccount address).nonce ≤ (output.state.getAccount address).nonce ∧
      -- The account is not marked for deletion at the end.
      address ∉ output.accountsToDelete ∧
      -- Before Cancun, the account still has no code at the end.
      (fork < .dencun → (output.state.getAccount address).codeHash = EMPTY_CODE_HASH) := by
  -- From Cancun, SELFDESTRUCT marks only accounts created in the transaction, by EIP-6780.
  have marks := fun hd : .dencun ≤ fork => accountsToDelete_processMessageCall hd h empty
  rw [processMessageCall_unfold] at h
  split at h
  · split at h
    · cases h
    · cases h
      refine ⟨UInt64.le_refl _, by simp [CallOutput.ofHalt], fun hd => ?_⟩
      exact (code hd).2
  rename_i first hfirst
  obtain ⟨hcreate, hcode⟩ := prepareFirstFrame_nonce_code hfirst
  have hn := nonceLe_prepareFirstFrame hfirst
  have hc := createdAccounts_prepareFirstFrame hfirst
  obtain ⟨hstart, -, -, hcur⟩ := substate_prepareFirstFrame hfirst
  have nonce1 : 1 ≤ (first.state.getAccount address).nonce := UInt64.le_trans nonce (hn address)
  have fresh1 : address ∉ first.state.createdAccounts := hc ▸ fresh
  have plain : fork < .dencun → PlainAccount address first.state := fun hd => by
    obtain ⟨hauths, hhash⟩ := code hd
    subst hauths
    have same := prepareFirstFrame_sameOutside hfirst address (by simp)
    refine ⟨nonce1, fresh1, ?_⟩
    unfold State.TransactionState.getAccount
    rw [same.1]
    exact hhash
  have unmarked0 : address ∉ first.substate.accountsToDelete := hstart ▸ empty address
  split at h
  · rename_i hnone
    obtain ⟨⟨evm, used⟩, hrun, h⟩ := bind_ok_iff.mp h
    cases h
    -- A creation needs an address with nonce 0.
    --
    -- So it never goes to an account with a nonce, such as the sender.
    have ne : first.message.currentTarget ≠ address := by
      rw [hcur]
      intro heq
      have := hcreate hnone
      rw [heq] at this
      exact absurd (this ▸ nonce) (by decide)
    -- The first frame of a creation starts at an address with nonce 0, below the greatest nonce.
    have guard : (first.state.getAccount first.message.currentTarget).nonce ≠
        State.MAX_NONCE := by
      rw [prepareFirstFrame_create_nonce hnone hfirst]
      decide
    have fr := createsFresh_processCreateMessage guard hrun
    refine ⟨?_, fun mem => ?_, fun hd => ?_⟩
    · exact UInt64.le_trans (hn address) (nonce_ofFrame _ _ _ first.state address fr.nonce)
    · by_cases hd : .dencun ≤ fork
      · have created := marks hd address mem
        rw [createdAccounts_ofFrame] at created
        rcases fr.fresh address created fresh1 with h0 | h0
        · exact absurd (h0.1 ▸ nonce1) (by decide)
        · exact ne h0.symm
      · exact unmarked_processCreateMessage guard hrun ne (plain (Nat.lt_of_not_le hd)) unmarked0
          (accountsToDelete_ofFrame_subset _ _ _ address mem)
    · rw [state_ofFrame_of_lt (Nat.lt_of_lt_of_le hd (by decide))]
      exact (PlainAccount.of_createsFresh fr (plain hd) ne.symm).2.2
  · rename_i t hsome
    obtain ⟨⟨evm, used⟩, hrun, h⟩ := bind_ok_iff.mp h
    cases h
    -- A call runs code only at an account that holds code.
    have home : first.message.code.size ≠ 0 →
        CodeOrCreated first.state first.message.currentTarget := fun hs =>
      .inl (codeHash_prepareFirstFrame (by rw [hsome, target t hsome]) hfirst hs)
    have fr := createsFresh_processMessage hrun home
    refine ⟨?_, fun mem => ?_, fun hd => ?_⟩
    · exact UInt64.le_trans (hn address) (nonce_ofFrame _ _ _ first.state address fr.nonce)
    · by_cases hd : .dencun ≤ fork
      · have created := marks hd address mem
        rw [createdAccounts_ofFrame] at created
        rcases fr.fresh address created fresh1 with h0 | h0
        · exact absurd (h0.1 ▸ nonce1) (by decide)
        · exact h0
      -- Before Cancun, SELFDESTRUCT marks the account that runs it.
      --
      -- The sender has no code then, by EIP-3607, and no frame runs code at its address.
      · have hd' := Nat.lt_of_not_le hd
        refine unmarked_processMessage hrun home (fun heq => ?_) (plain hd') unmarked0
          (accountsToDelete_ofFrame_subset _ _ _ address mem)
        rw [hcur, target t hsome] at heq
        subst heq
        have hc := hcode (Nat.lt_of_lt_of_le hd' (by decide)) _ hsome
        rw [(plain hd').2.2] at hc
        simp [State.TransactionState.getCode] at hc
        rw [← hc]
        rfl
    · rw [state_ofFrame_of_lt (Nat.lt_of_lt_of_le hd (by decide))]
      exact (PlainAccount.of_createsFresh fr (plain hd) id).2.2

end Meter

/-! ## The transaction -/

/-- Before Pectra, a transaction whose type exists at its fork holds no authorization. -/
theorem authorizations_eq_nil (hfork : tx.type.since ≤ fork) (hp : fork < .pectra) :
    tx.authorizations = [] := by
  cases tx with
  | setCode t =>
    simp [Transaction.type, TxType.since] at hfork
    exact absurd hfork (Nat.not_le.mpr hp)
  | _ => rfl

/-- The gas purchase keeps or raises every nonce, and keeps every code hash. -/
private theorem buyGas_nonce_codeHash {env : BlockEnvironment fork}
    {state state' : State.TransactionState} {sender : Address}
    -- The nonce of the sender is not the greatest nonce of EIP-2681.
    (guard : (state.getAccount sender).nonce ≠ State.MAX_NONCE)
    (h : buyGas env state sender tx = .ok state') (address : Address) :
    (state.getAccount address).nonce ≤ (state'.getAccount address).nonce ∧
      (state'.getAccount address).codeHash = (state.getAccount address).codeHash := by
  by_cases hs : address = sender
  · subst hs
    refine ⟨?_, (buyGas_keeps guard h).1⟩
    rw [(buyGas_sender rfl h).2.2, UInt64.le_iff_toNat_le, State.nonce_add_one_toNat guard]
    exact Nat.le_succ _
  · have same : state'.getAccount address = state.getAccount address := by
      unfold State.TransactionState.getAccount
      rw [(sameOutside_buyGas h address (by simpa using hs)).1]
    rw [same]
    exact ⟨UInt64.le_refl _, rfl⟩

/-- A run with any lawful meter keeps or raises each nonce above 0 after its purchase of gas. -/
private theorem runTransaction_nonce_le {Meter : Type} [GasMeter Meter] [LawfulGasMeter Meter]
    {env : BlockEnvironment fork} {block : State.BlockState} {included : Included}
    {out : TransactionOutput}
    -- Before Pectra, the transaction holds no authorization.
    (hauth : fork < .pectra → tx.authorizations = [])
    -- The run of the transaction gives `out`.
    (h : runTransaction Meter env block included tx = .ok out) :
    -- The sender buys the gas first, which gives a state `bought`.
    ∃ bought, buyGas env (.ofBlock block) included.sender tx = .ok bought ∧
      -- Take an account with a nonce of at least 1 after that purchase.
      ∀ address, 1 ≤ (bought.getAccount address).nonce →
        -- Before Cancun, it also has no code after the purchase.
        (fork < .dencun → (bought.getAccount address).codeHash = EMPTY_CODE_HASH) →
        -- Its nonce at the end is at least its nonce after the purchase.
        (bought.getAccount address).nonce ≤ (out.state.getAccount address).nonce ∧
          -- Before Cancun, it still has no code at the end.
          (fork < .dencun → (out.state.getAccount address).codeHash = EMPTY_CODE_HASH) := by
  rw [runTransaction_unfold] at h
  obtain ⟨target, htarget, h⟩ := bind_ok_iff.mp h
  obtain ⟨bought, hbought, h⟩ := bind_ok_iff.mp h
  have hbought := mapError_ok_iff.mp hbought
  obtain ⟨message, hmessage, h⟩ := bind_ok_iff.mp h
  obtain ⟨output, houtput, h⟩ := bind_ok_iff.mp h
  obtain ⟨⟨settled, gasUsed⟩, hsettle, h⟩ := bind_ok_iff.mp h
  have hsettle := mapError_ok_iff.mp hsettle
  obtain ⟨deleted, hdeleted, h⟩ := bind_ok_iff.mp h
  have hdeleted := mapError_ok_iff.mp hdeleted
  cases h
  refine ⟨bought, hbought, fun address nonce code => ?_⟩
  dsimp only
  have created : bought.createdAccounts = ∅ := by
    obtain ⟨mid, hmid, hfee⟩ := bind_ok_iff.mp hbought
    rw [State.TransactionState.createdAccounts_modifyState hfee,
      State.TransactionState.createdAccounts_modifyState hmid]
    rfl
  -- The message never lowers a nonce.
  --
  -- The sender is never created or marked for deletion.
  have keeps := processMessageCall_keeps (address := address) houtput
    (fun t ht => (recipient_of_transactionMessage htarget hmessage t ht).symm)
    nonce (by simp [created]) (by simp)
    (fun hd => ⟨hauth (Nat.lt_of_lt_of_le hd (by decide)), code hd⟩)
  -- The settlement of gas keeps every nonce.
  have settledNonce := (settleGas_accounts hsettle address).2.1
  have settledCode := (settleGas_accounts hsettle address).2.2.1
  -- At the end, the marked accounts go.
  --
  -- From Glamsterdam, each keeps its balance, but loses its nonce, code and storage.
  --
  -- From Spurious Dragon, the empty touched accounts go too, by EIP-161.
  rw [getAccount_deleteAccounts hdeleted
    (by rw [settledNonce]; exact UInt64.le_trans nonce keeps.1) keeps.2.1]
  exact ⟨by rw [settledNonce]; exact keeps.1, fun hd => settledCode.trans (keeps.2.2 hd)⟩

/-- A transaction that runs keeps or raises each nonce above 0 after its purchase of gas. -/
private theorem processTransaction_nonce_le_bought {env : BlockEnvironment fork}
    {block : State.BlockState} {included : Included} {out : TransactionOutput}
    -- The type of the transaction exists at the fork, which a passing inclusion check gives.
    (hfork : tx.type.since ≤ fork)
    -- The transaction runs to `out`.
    (h : processTransaction env block included tx = .ok out) :
    -- The sender buys the gas first, which gives a state `bought`.
    ∃ bought, buyGas env (.ofBlock block) included.sender tx = .ok bought ∧
      -- Take an account with a nonce of at least 1 after that purchase.
      ∀ address, 1 ≤ (bought.getAccount address).nonce →
        -- Before Cancun, it also has no code after the purchase.
        (fork < .dencun → (bought.getAccount address).codeHash = EMPTY_CODE_HASH) →
        -- Its nonce at the end is at least its nonce after the purchase.
        (bought.getAccount address).nonce ≤ (out.state.getAccount address).nonce ∧
          -- Before Cancun, it still has no code at the end.
          (fork < .dencun → (out.state.getAccount address).codeHash = EMPTY_CODE_HASH) := by
  have hauth := authorizations_eq_nil hfork
  rw [processTransaction_unfold] at h
  split at h
  · exact runTransaction_nonce_le hauth h
  · exact runTransaction_nonce_le hauth h

/-- A transaction that runs, failed or not, leaves its sender with a nonce above its own. -/
theorem processTransaction_nonce_lt {env : BlockEnvironment fork} {block : State.BlockState}
    {chainId : UInt64} {used : BlockGas} {included : Included} {out : TransactionOutput}
    -- The transaction passes the inclusion check on the state of the block it runs on.
    (hcheck : checkInclusion chainId env used (.ofBlock block) tx = .ok included)
    -- The transaction runs to `out`, which from Hegotá no transaction does yet.
    (h : processTransaction env block included tx = .ok out) :
    -- The sender ends above the transaction nonce; from Pectra, a self-authorization adds one more.
    tx.nonce.toNat < (out.state.getAccount included.sender).nonce.toNat := by
  -- The inclusion check asks that the nonce of the transaction equals the nonce of the sender.
  obtain ⟨run, hrun⟩ := checkInclusion_steps hcheck
  -- The sender of the run is the sender that the check returns.
  have same : run.sender = included.sender := (congrArg Included.sender hrun).symm
  have hnonce := run.nonceOk
  have hcodeOf := run.eoaOk
  rw [same] at hnonce hcodeOf
  obtain ⟨bought, hbought, le⟩ :=
    processTransaction_nonce_le_bought (checkInclusion_type_since_le hcheck) h
  -- The sender buys the gas first, which adds one to its nonce.
  have bumped := (buyGas_sender rfl hbought).2.2
  -- The inclusion check asks that the sender does not hold the greatest nonce.
  have guard := checkInclusion_sender_nonce_ne hcheck
  have bumped_toNat : ((bought.getAccount included.sender).nonce).toNat =
      ((State.TransactionState.ofBlock block).getAccount included.sender).nonce.toNat + 1 := by
    rw [bumped, State.nonce_add_one_toNat guard]
  -- The sender is neither marked nor empty.
  --
  -- So it ends with a nonce above the nonce of the transaction.
  have := (le included.sender
    (by rw [bumped]; exact UInt64.pos_iff_ne_zero.mpr (State.nonce_add_one_ne_zero guard))
    (fun hd => by
    rw [(buyGas_keeps guard hbought).1]
    rcases hcodeOf with hempty | ⟨hge, -⟩
    · exact hempty
    · exact absurd hge (Nat.not_le.mpr (Nat.lt_of_lt_of_le hd (by decide))))).1
  rw [UInt64.le_iff_toNat_le] at this
  omega

/-- A transaction that runs, failed or not, lowers no nonce of any account. -/
theorem processTransaction_nonce_le {env : BlockEnvironment fork} {block : State.BlockState}
    {included : Included} {out : TransactionOutput} {address : Address}
    -- The type of the transaction exists at the fork, which a passing inclusion check gives.
    (hfork : tx.type.since ≤ fork)
    -- The transaction runs to `out`, which from Hegotá no transaction does yet.
    (h : processTransaction env block included tx = .ok out)
    -- The nonce of the sender is not the greatest nonce of EIP-2681.
    (guard : ((State.TransactionState.ofBlock block).getAccount included.sender).nonce ≠
      State.MAX_NONCE)
    -- Before Cancun, the account must have no code in the state of the block.
    (code : fork < .dencun →
      ((State.TransactionState.ofBlock block).getAccount address).codeHash = EMPTY_CODE_HASH) :
    -- The nonce of the account at the end is at least its nonce in the state of the block.
    ((State.TransactionState.ofBlock block).getAccount address).nonce ≤
      (out.state.getAccount address).nonce := by
  by_cases zero : ((State.TransactionState.ofBlock block).getAccount address).nonce = 0
  · rw [zero, UInt64.le_iff_toNat_le, UInt64.toNat_zero]
    exact Nat.zero_le _
  obtain ⟨bought, hbought, le⟩ := processTransaction_nonce_le_bought hfork h
  obtain ⟨hn, hc⟩ := buyGas_nonce_codeHash guard hbought address
  exact UInt64.le_trans hn
    (le address (UInt64.lt_of_lt_of_le (UInt64.pos_iff_ne_zero.mpr zero) hn)
      (fun hd => hc ▸ code hd)).1

/-- Before Cancun, a transaction that runs gives no code to an account with a nonce. -/
theorem processTransaction_codeHash_of_lt_dencun {env : BlockEnvironment fork}
    {block : State.BlockState} {included : Included} {out : TransactionOutput}
    {address : Address}
    -- The fork is before Cancun.
    (hd : fork < .dencun)
    -- The type of the transaction exists at the fork, which a passing inclusion check gives.
    (hfork : tx.type.since ≤ fork)
    -- The transaction runs to `out`, with or without an error.
    (h : processTransaction env block included tx = .ok out)
    -- The account has a nonce in the block state, or is the sender, whom the purchase gives one.
    (nonce : 1 ≤ ((State.TransactionState.ofBlock block).getAccount address).nonce ∨
      address = included.sender)
    -- The account has no code in the state of the block.
    (code : ((State.TransactionState.ofBlock block).getAccount address).codeHash =
      EMPTY_CODE_HASH)
    -- The nonce of the sender is not the greatest nonce of EIP-2681.
    (guard : ((State.TransactionState.ofBlock block).getAccount included.sender).nonce ≠
      State.MAX_NONCE) :
    -- The account still has no code at the end.
    (out.state.getAccount address).codeHash = EMPTY_CODE_HASH := by
  obtain ⟨bought, hbought, le⟩ := processTransaction_nonce_le_bought hfork h
  obtain ⟨hn, hc⟩ := buyGas_nonce_codeHash guard hbought address
  refine (le address ?_ (fun _ => hc ▸ code)).2 hd
  rcases nonce with nonce | rfl
  · exact UInt64.le_trans nonce hn
  · rw [(buyGas_sender rfl hbought).2.2]
    exact UInt64.pos_iff_ne_zero.mpr (State.nonce_add_one_ne_zero guard)

/-! ## A sender that authorizes itself -/

/-- A sender that signs its own authorization ends a failed call 2 nonces above its transaction. -/
theorem processTransaction_selfAuthorization_of_error {env : BlockEnvironment fork}
    {block : State.BlockState} {chainId : UInt64} {used : BlockGas} {included : Included}
    {out : TransactionOutput} {auth : Authorization}
    -- The transaction passes the inclusion check on the state of the block it runs on.
    (hcheck : checkInclusion chainId env used (.ofBlock block) tx = .ok included)
    -- The transaction runs to `out`.
    (h : processTransaction env block included tx = .ok out)
    -- Its message ends with an error.
    (failed : out.error.isSome = true)
    -- From Glamsterdam, the preparation of the first frame does not halt.
    (hstarts : .glamsterdam ≤ fork → ¬FirstFrameHalts StateGasMeter tx env block included)
    -- The authorization `auth` is the only one of the transaction.
    (hauths : tx.authorizations = [auth])
    -- It names this chain or every chain, with a nonce below 2^64 - 1.
    (hscope : authorizationInScope env.chainId.toNat auth = true)
    -- Its signature recovers to the sender.
    (hrecover : recoverAuthority auth = some included.sender)
    -- Its nonce is the nonce of the transaction plus one, since the gas purchase comes first.
    (hnonce : auth.nonce.toNat = tx.nonce.toNat + 1) :
    -- The sender ends with the nonce of the transaction plus 2.
    (out.state.getAccount included.sender).nonce.toNat = tx.nonce.toNat + 2 := by
  obtain ⟨run, hrun⟩ := checkInclusion_steps hcheck
  -- The sender of the run is the sender that the check returns.
  have same : run.sender = included.sender := (congrArg Included.sender hrun).symm
  have hsender := run.nonceOk
  have hcode := run.codeOk
  have hkind := run.eoaOk
  rw [same] at hsender hcode hkind
  -- Name the code of the sender, so the case of the empty code can replace it.
  generalize run.code = code at hcode hkind
  have hdelegable : (code.size = 0 || isValidDelegation code) = true := by
    rcases hkind with hempty | ⟨-, hvalid⟩
    · rw [hempty] at hcode
      simp only [State.TransactionState.getCode, ↓reduceIte, Except.ok.injEq] at hcode
      subst hcode
      rfl
    · simp [hvalid]
  have guard := checkInclusion_sender_nonce_ne hcheck
  have hn := (processTransaction_authority_of_error h guard failed hstarts hcode hdelegable).1
  -- The nonce of the sender after the gas purchase is the nonce of the authorization.
  have hbumped : (((State.TransactionState.ofBlock block).getAccount included.sender).nonce +
      1).toNat = auth.nonce.toNat := by
    rw [State.nonce_add_one_toNat guard]
    omega
  have haccepted : acceptedBy env.chainId.toNat included.sender
      (((State.TransactionState.ofBlock block).getAccount included.sender).nonce + 1) [auth] =
      [auth] := by
    simp [acceptedBy, hscope, hrecover, UInt64.toNat_inj.mp hbumped]
  have hbelow := nonce_lt_of_authorizationInScope hscope
  rw [UInt64.lt_iff_toNat_lt, State.MAX_NONCE_toNat] at hbelow
  simp only [↓reduceIte, hauths, haccepted, List.length_singleton] at hn
  rw [hn, UInt64.toNat_add, hbumped, show (UInt64.ofNat 1).toNat = 1 from rfl]
  omega

end EthLib.Execution.Transactions
