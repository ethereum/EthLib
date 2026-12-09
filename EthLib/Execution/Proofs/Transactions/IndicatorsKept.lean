module

public import EthLib.Execution.Proofs.Evm.Call.IndicatorsKept
public import EthLib.Execution.Proofs.Transactions.EcdsaDisabledKept
public import EthLib.Execution.Proofs.Transactions.FrameNoAccount
public import EthLib.Execution.Proofs.Transactions.StorageInvariant

/-!
# Proofs: a transaction keeps each account at an indicator of EIP-7851

From Cancun, a transaction keeps each account that holds an indicator of EIP-7851.

That holds for a transaction of each type, and for a frame transaction of EIP-8141.

Its message keeps each such account, and so does the write of its pending code hashes.

SETSELFDELEGATE may change the delegate of such an account, never its marker.

An authorization of EIP-7702 that such an account signs is skipped.

That needs the code held under the hash of the account to be an indicator.

From Cancun, the deletions at the end remove only accounts that the transaction created.

A creation goes only to an address with no code, so never to such an account.

[EIP-7851][eip7851] makes a disabled key final.

[eip7851]: https://github.com/ethereum/EIPs/blob/2531ce094ea203db1999382143aa12b081b524e1/EIPS/eip-7851.md#specification
-/

@[expose] public section

namespace EthLib.Execution.Transactions

open EthLib.Base
open EthLib.Cryptography.Hash.Keccak (keccak256)
open EthLib.Execution.Evm
open EthLib.Execution.FrameTransactions
open EthLib.Execution.State

variable {fork : Fork}

/-- No code that an authorization in `auths` sets has the hash of an indicator of EIP-7851.

It is an assumption on Keccak-256: it fails only for an explicit collision.

An authorization stores its indicator under its hash.

It must not replace the code held under the hash of an indicator of EIP-7851. -/
def AuthorizationsApart (auths : List Authorization) : Prop :=
  ∀ auth ∈ auths, ∀ delegate,
    keccak256 (delegationCode auth) ≠ keccak256 (ecdsaDisabledIndicator delegate)

/-- An account that holds an indicator has its key disabled, where the indicators are stored. -/
theorem EcdsaDisabled.of_holdsIndicator {tx : TransactionState} {address : Address}
    (holds : HoldsIndicator tx address) (stored : IndicatorsStored tx) :
    EcdsaDisabled tx address := by
  obtain ⟨delegate, hhash, code, hcode⟩ := holds
  exact ⟨code, hhash ▸ hcode, stored delegate code hcode⟩

/-! ## Steps that keep the code hash and the codes -/

/-- A state with the same code hash at `address` and the same codes keeps its indicator. -/
theorem holdsIndicator_of_eq {a b : TransactionState} {address : Address}
    (hacc : (b.getAccount address).codeHash = (a.getAccount address).codeHash)
    (hcode : ∀ codeHash, b.getCode codeHash = a.getCode codeHash)
    (holds : HoldsIndicator a address) : HoldsIndicator b address := by
  obtain ⟨delegate, hh, code, hc⟩ := holds
  exact ⟨delegate, hacc.trans hh, code, (hcode _).trans hc⟩

/-- A change of an account that keeps its code hash keeps each indicator. -/
theorem holdsIndicator_modifyState {a b : TransactionState} {address other : Address}
    {f : Account → Except StateError Account} (h : a.modifyState fork other f = .ok b)
    (hf : ∀ account account', f account = .ok account' → account'.codeHash = account.codeHash)
    (holds : HoldsIndicator a address) : HoldsIndicator b address := by
  obtain ⟨account, hfa, hself, hother⟩ := TransactionState.modifyState_eq_ok h
  refine holdsIndicator_of_eq ?_ (fun _ => by rw [TransactionState.getCode_modifyState h]) holds
  by_cases ho : address = other
  · subst ho
    rw [hself, hf _ _ hfa]
  · rw [hother address ho]

/-- A state with the same codes keeps the indicators stored. -/
private theorem indicatorsStored_of_getCode {a b : TransactionState}
    (hcode : ∀ codeHash, b.getCode codeHash = a.getCode codeHash)
    (stored : IndicatorsStored a) : IndicatorsStored b :=
  fun delegate code hc => stored delegate code ((hcode _).symm.trans hc)

/-! ## The authorizations -/

/-- An authorization keeps each indicator, and the indicators stored.

An account that holds an indicator refuses it, and its code is no indicator. -/
private theorem keepsIndicators_applyAuthorization {Meter : Type} [GasMeter Meter]
    {chainId : Nat} {done done' : Delegations Meter} {auth : Authorization}
    (h : applyAuthorization fork chainId done auth = .ok done')
    (apart : ∀ delegate,
      keccak256 (delegationCode auth) ≠ keccak256 (ecdsaDisabledIndicator delegate))
    (stored : IndicatorsStored done.state) :
    KeepsIndicators done.state done'.state ∧ IndicatorsStored done'.state := by
  rcases applyAuthorization_cases h with rfl | ⟨authority, -, -, ⟨-, rfl⟩ |
    ⟨haccept, paid, state, refund, hpay, hdelegate, rfl⟩⟩
  · exact ⟨.refl _, stored⟩
  · exact ⟨fun _ h => h, stored⟩
  · obtain ⟨hstate, -, -⟩ := state_payAuthorization hpay
    rw [hstate] at hdelegate
    -- The code under the hash of each indicator stays.
    have codes : ∀ delegate, state.getCode (keccak256 (ecdsaDisabledIndicator delegate)) =
        done.state.getCode (keccak256 (ecdsaDisabledIndicator delegate)) :=
      fun delegate => getCode_delegate_of_ne hdelegate fun e => apart delegate e.symm
    refine ⟨fun other holds => ?_, fun delegate code hc => stored delegate code
      ((codes delegate).symm.trans hc)⟩
    -- An account that holds an indicator refuses the authorization.
    have hne : other ≠ authority := by
      rintro rfl
      rw [authorityAccepts_of_ecdsaDisabled (EcdsaDisabled.of_holdsIndicator holds stored)]
        at haccept
      cases haccept
    obtain ⟨delegate, hh, code, hc⟩ := holds
    refine ⟨delegate, ?_, code, (codes delegate).trans hc⟩
    rw [(sameOutside_delegate hdelegate).1.getAccount_eq (by simpa using hne)]
    exact hh

/-- Authorizations that succeed keep each indicator, and the indicators stored. -/
private theorem keepsIndicators_foldlM_applyAuthorization {Meter : Type} [GasMeter Meter]
    {chainId : Nat} :
    ∀ {auths : List Authorization} {start done : Delegations Meter},
      AuthorizationsApart auths →
      auths.foldlM (applyAuthorization fork chainId) start = .ok done →
      IndicatorsStored start.state →
      KeepsIndicators start.state done.state ∧ IndicatorsStored done.state
  | [], _, _, _, h, stored => by
    cases h
    exact ⟨.refl _, stored⟩
  | _ :: _, _, _, apart, h, stored => by
    obtain ⟨next, hnext, h⟩ := bind_ok_iff.mp h
    obtain ⟨k1, s1⟩ := keepsIndicators_applyAuthorization hnext
      (apart _ List.mem_cons_self) stored
    obtain ⟨k2, s2⟩ := keepsIndicators_foldlM_applyAuthorization
      (fun auth hmem => apart auth (.tail _ hmem)) h s1
    exact ⟨k1.trans k2, s2⟩

/-- The first frame of a message keeps each indicator.

Only its authorizations write, and the indicators must be stored before them. -/
private theorem keepsIndicators_prepareFirstFrame {Meter : Type} [GasMeter Meter]
    {chainId : Nat} {message : Message fork} {state : TransactionState} {substate : Substate}
    {auths : List Authorization} {paid : Std.ExtTreeSet Address} {first : FirstFrame fork Meter}
    (h : prepareFirstFrame (Meter := Meter) chainId message state substate auths paid =
      .ok first)
    (apart : AuthorizationsApart auths) (stored : IndicatorsStored state) :
    KeepsIndicators state first.state := by
  cases htgt : message.target with
  | none =>
    obtain ⟨-, -, -, rfl⟩ := prepareFirstFrame_create_eq_ok htgt h
    exact fun _ h => h
  | some target =>
    obtain ⟨done, hdone, s1, _, code, hs1, -, -, hframe⟩ :=
      prepareFirstFrame_call_eq_ok htgt h
    have hdone' := (keepsIndicators_foldlM_applyAuthorization apart hdone stored).1
    have h1 : KeepsIndicators state s1 := by
      rw [hs1]
      split
      · exact fun a ha => hdone' a ha
      · exact hdone'
    rcases hframe with ⟨-, rfl⟩ | ⟨delegate, _, _, -, -, -, rfl⟩
    · exact fun a ha => h1 a ha
    · exact fun a ha => h1 a ha

/-- A finished frame with valid pending code hashes keeps each indicator of the state before it. -/
theorem keepsIndicators_ofFrame {Meter : Type} [GasMeter Meter] {start : TransactionState}
    {evm : Evm fork Meter} {refund : Nat} {touched : Std.ExtTreeSet Address}
    (hk : KeepsIndicators start evm.state) (valid : PendingCodesValid evm.state) :
    KeepsIndicators start (CallOutput.ofFrame evm refund touched).state := by
  rw [state_ofFrame]
  split
  · exact hk
  · exact hk.trans (keepsIndicators_writePendingCode valid)

/-! ## The message -/

/-- The message of a transaction keeps each indicator, and the transaction does not create it.

Its state must have no pending code hash, and the indicators stored.

A call runs at its recipient, as the message of a transaction does. -/
private theorem holdsIndicator_processMessageCall {Meter : Type} [GasMeter Meter]
    [LawfulGasMeter Meter] (nonempty : IndicatorsNotEmpty) {chainId : Nat}
    {message : Message fork} {state : TransactionState} {substate : Substate}
    {auths : List Authorization} {paid : Std.ExtTreeSet Address} {output : CallOutput}
    (recipient : ∀ target, message.target = some target → target = message.currentTarget)
    (h : processMessageCall (Meter := Meter) chainId message state substate auths paid =
      .ok output)
    (hpending : state.pendingCode = ∅) (apart : AuthorizationsApart auths)
    (stored : IndicatorsStored state) {address : Address} (holds : HoldsIndicator state address)
    (fresh : address ∉ state.createdAccounts) :
    HoldsIndicator output.state address ∧ address ∉ output.state.createdAccounts := by
  rw [processMessageCall_unfold] at h
  split at h
  · split at h
    · cases h
    -- A halt before the first frame only records reads.
    · cases h
      exact ⟨holds, fresh⟩
  rename_i first hfirst
  have holds1 := keepsIndicators_prepareFirstFrame hfirst apart stored address holds
  have valid1 : PendingCodesValid first.state := pendingCodesValid_of_pendingCode_eq_empty
    ((pendingCode_prepareFirstFrame hfirst).trans hpending)
  -- The account holds code, so a message never creates it.
  have hcode1 : (first.state.getAccount address).codeHash ≠ EMPTY_CODE_HASH := by
    obtain ⟨delegate, hh, -⟩ := holds1
    rw [hh]
    exact nonempty delegate
  have fresh1 : address ∉ first.state.createdAccounts := by
    rw [createdAccounts_prepareFirstFrame hfirst]
    exact fresh
  have hcur := (substate_prepareFirstFrame hfirst).2.2.2
  split at h
  · -- A creation goes to an address without code.
    rename_i hnone
    obtain ⟨⟨evm, _⟩, hrun, h⟩ := bind_ok_iff.mp h
    cases h
    -- The address of a creation has no code, so it holds no indicator.
    obtain ⟨hdep, _, _, hfirst'⟩ := prepareFirstFrame_create_eq_ok hnone hfirst
    have target : ¬HoldsIndicator first.state first.message.currentTarget := by
      rintro ⟨delegate, hh, -⟩
      rw [hfirst'] at hh
      simp only [FirstFrame.ofMeter, TransactionState.accountDeployable] at hh hdep
      rw [hh] at hdep
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hdep
      exact nonempty delegate hdep.2
    have hne : first.message.currentTarget ≠ address := by
      rintro rfl
      exact target holds1
    have fr := createsFresh_processCreateMessage hrun
    refine ⟨keepsIndicators_ofFrame
      (keepsIndicators_processCreateMessage nonempty target hrun)
      (pendingCodesValid_processCreateMessage hrun valid1) address holds1, fun mem => ?_⟩
    rcases fr.fresh address (by rwa [createdAccounts_ofFrame] at mem) fresh1 with h0 | h0
    · exact hcode1 h0.2
    · exact hne h0.symm
  · rename_i t hsome
    obtain ⟨⟨evm, _⟩, hrun, h⟩ := bind_ok_iff.mp h
    cases h
    -- A call runs code only at an account that holds code.
    have fr := createsFresh_processMessage hrun fun hs =>
      .inl (codeHash_prepareFirstFrame (by rw [hsome, ← recipient t hsome]) hfirst hs)
    refine ⟨keepsIndicators_ofFrame (keepsIndicators_processMessage nonempty hrun)
      (pendingCodesValid_processMessage hrun valid1) address holds1, fun mem => ?_⟩
    rcases fr.fresh address (by rwa [createdAccounts_ofFrame] at mem) fresh1 with h0 | h0
    · exact hcode1 h0.2
    · exact h0.elim

/-! ## The transaction -/

/-- From Cancun, a run of a transaction with a lawful meter keeps each indicator. -/
private theorem holdsIndicator_runTransaction {Meter : Type} [GasMeter Meter]
    [LawfulGasMeter Meter] (hfork : .dencun ≤ fork) {env : BlockEnvironment fork}
    {block : BlockState} {included : Included} {tx : Transaction} {out : TransactionOutput}
    (h : runTransaction Meter env block included tx = .ok out)
    (stored : IndicatorsStored (.ofBlock block)) (apart : AuthorizationsApart tx.authorizations)
    {address : Address} (holds : HoldsIndicator (.ofBlock block) address) :
    HoldsIndicator out.state address := by
  obtain ⟨target, bought, message, output, settled, htarget, hbought, hmessage, houtput, hsettle,
    hdelete, same⟩ := runTransaction_deletes_created hfork h
  -- The message of a transaction runs at its recipient.
  have recipient : ∀ to, ({ message with
      reservoir := (allocateGas fork tx included.intrinsicGas).reservoir } : Message fork).target =
        some to → to = ({ message with
          reservoir := (allocateGas fork tx included.intrinsicGas).reservoir } :
            Message fork).currentTarget := by
    intro to hto
    obtain ⟨hmt, hmc⟩ := target_transactionMessage hmessage
    dsimp only at hto ⊢
    rw [hmc]
    rw [hmt] at hto
    unfold messageTarget at htarget
    rw [hto] at htarget
    exact Except.ok.inj htarget
  -- The purchase of gas raises a nonce and takes a fee, and keeps every code.
  have holds1 : HoldsIndicator bought address := by
    obtain ⟨mid, h1, h2⟩ := bind_ok_iff.mp hbought
    refine holdsIndicator_modifyState h2 (fun _ _ hd => ?_)
      (holdsIndicator_modifyState h1 (fun _ _ hf => by cases hf; rfl) holds)
    split at hd
    · cases hd
      rfl
    · cases hd
  have stored1 : IndicatorsStored bought := by
    obtain ⟨mid, h1, h2⟩ := bind_ok_iff.mp hbought
    exact indicatorsStored_of_getCode (fun codeHash => by
      rw [TransactionState.getCode_modifyState h2, TransactionState.getCode_modifyState h1])
      stored
  -- A transaction starts with no created account, and the purchase of gas creates none.
  have fresh : address ∉ bought.createdAccounts := by
    obtain ⟨mid, h1, h2⟩ := bind_ok_iff.mp hbought
    rw [TransactionState.createdAccounts_modifyState h2,
      TransactionState.createdAccounts_modifyState h1]
    simp [TransactionState.ofBlock]
  obtain ⟨holds2, fresh2⟩ := holdsIndicator_processMessageCall stored.notEmpty recipient houtput
    ((pendingCode_buyGas hbought).trans rfl) apart stored1 holds1 fresh
  -- The settlement of gas keeps every code hash and every code.
  obtain ⟨-, -, hc, -, -, hcodes⟩ := settleGas_accounts hsettle address
  have holds3 := holdsIndicator_of_eq hc hcodes holds2
  -- From Cancun, the deletions change only accounts that the transaction created.
  have hacc := same.getAccount_eq (address := address) (by
    rw [Std.ExtTreeSet.mem_toList, createdAccounts_settleGas hsettle]
    exact fresh2)
  exact holdsIndicator_of_eq (by rw [hacc]) (getCode_deleteAccounts hdelete) holds3

/-- From Cancun, a transaction keeps each account that holds an indicator of EIP-7851.

Each code that its block state stores under the hash of an indicator must be an indicator.

No authorization of the transaction may store a code under the hash of an indicator. -/
theorem processTransaction_holdsIndicator (hfork : .dencun ≤ fork)
    {env : BlockEnvironment fork} {block : BlockState} {included : Included} {tx : Transaction}
    {out : TransactionOutput} (h : processTransaction env block included tx = .ok out)
    (stored : IndicatorsStored (.ofBlock block)) (apart : AuthorizationsApart tx.authorizations)
    {address : Address} (holds : HoldsIndicator (.ofBlock block) address) :
    HoldsIndicator out.state address := by
  rw [processTransaction_unfold] at h
  split at h
  · exact holdsIndicator_runTransaction hfork h stored apart holds
  · exact holdsIndicator_runTransaction hfork h stored apart holds

/-! ## The frame transaction -/

/-- Each step of a frame transaction keeps the indicator at `address`, which it does not create.

It keeps the block and the validity of the pending code hashes too.

No indicator of EIP-7851 may have the hash of the empty code. -/
private theorem frameSteps_holdsIndicator (parent : BlockState) (address : Address)
    (nonempty : IndicatorsNotEmpty) {blockEnv : BlockEnvironment fork} {env : FrameTxEnv}
    {gasPrice : Nat} {precompiles : Address → Option Address} (hfork : .hegota ≤ fork) :
    FrameSteps fork blockEnv env gasPrice precompiles fun s =>
      (FrameHasNonceOrCode False parent address s ∧ address ∉ s.createdAccounts) ∧
        HoldsIndicator s address := by
  have N := frameSteps_hasNonceOrCode_fresh (blockEnv := blockEnv) (env := env)
    (gasPrice := gasPrice) (precompiles := precompiles) (Nat.le_trans (by decide) hfork) parent
    address fun _ => nonempty
  exact {
    read a valid := ⟨N.read a valid.1, valid.2⟩
    clearTransient valid := ⟨N.clearTransient valid.1, valid.2⟩
    withReads valid h := ⟨N.withReads valid.1 h, valid.2⟩
    claim valid h :=
      have hc := proveClaim_sameWrites h
      ⟨N.claim valid.1 h, holdsIndicator_of_eq (by rw [hc.1.getAccount hc.2.1])
        (hc.1.getCode hc.2.1) valid.2⟩
    approve henv valid h := ⟨N.approve henv valid.1 h,
      rel_of_approved (P := fun a b => HoldsIndicator a address → HoldsIndicator b address)
        (fun _ h => h) (fun hab hbc h => hbc (hab h))
        (fun h => holdsIndicator_modifyState h fun _ _ hf => by cases hf; rfl)
        (fun h => holdsIndicator_modifyState h fun _ _ hf => by cases hf; rfl)
        (fun h => holdsIndicator_of_eq
          (by simp only [TransactionState.getAccount,
            TransactionState.getAccountOptional_setStorage h])
          (TransactionState.getCode_setStorage h))
        h valid.2⟩
    call valid hprep hrun := by
      refine ⟨N.call valid.1 hprep hrun, ?_⟩
      -- The first frame only records reads.
      have keeps : KeepsIndicators _ _ := framePrepare_rel (R := KeepsIndicators)
        KeepsIndicators.refl (fun hab hbc => hab.trans hbc) (fun _ _ _ h => h) hprep
      exact keepsIndicators_processMessage nonempty hrun address (keeps address valid.2)
    writePending valid hprep hrun hnone vrun :=
      ⟨N.writePending valid.1 hprep hrun hnone vrun.1,
        keepsIndicators_writePendingCode vrun.1.1.1 address vrun.2⟩
    restore vrun vpoint g := ⟨N.restore vrun.1 vpoint.1 g, by
      have hp := vrun.1.1.2.1.trans vpoint.1.1.2.1.symm
      exact holdsIndicator_of_eq
        (by simp only [TransactionState.getAccount,
          TransactionState.getAccountOptional_restoreTxState hp])
        (TransactionState.getCode_restoreTxState hp) vpoint.2⟩ }

/-- A frame transaction that passes its checks keeps each account that holds an indicator.

Such an account is never created, so its frames never mark it for deletion.

No indicator of EIP-7851 may have the hash of the empty code. -/
theorem processFrameTransaction_holdsIndicator
    {blockEnv : BlockEnvironment fork} {validation : FrameValidation} {env : FrameTxEnv}
    {fees : FrameFees} {baseFee blobBaseFee : Nat} {precompiles : Address → Option Address}
    {chainId : UInt64} {used : BlockGas} {block : BlockState} {tx : FrameTransaction}
    {included : FrameIncluded fork} {out : FrameTxOutput} {address : Address}
    (holds : HoldsIndicator (.ofBlock block) address) (nonempty : IndicatorsNotEmpty)
    (hcheck : checkFrameInclusion chainId blockEnv used (.ofBlock block) tx = .ok included)
    (h : processFrameTransaction fork blockEnv validation env fees baseFee blobBaseFee
      included.state precompiles = .ok out) :
    HoldsIndicator out.state address := by
  -- A frame transaction passes its checks only from Hegotá.
  have hfork : .hegota ≤ fork := included.since
  obtain ⟨hw, hp⟩ := checkFrameInclusion_sameWrites hcheck
  -- The account holds code, so it has a nonce or code.
  have hnc : HasNonceOrCode (.ofBlock block) address := by
    obtain ⟨delegate, hh, -⟩ := holds
    refine .inr ?_
    rw [hh]
    exact nonempty delegate
  -- The checks only read, and create no account.
  have vin : (FrameHasNonceOrCode False block address included.state ∧
      address ∉ included.state.createdAccounts) ∧ HoldsIndicator included.state address :=
    ⟨⟨⟨pendingCodesValid_of_pendingCode_eq_empty
      ((checkFrameInclusion_pendingCode hcheck).trans rfl), hp,
      .inr ((hw.keepsNonceOrCode hp).2 address hnc)⟩, by
        rw [checkFrameInclusion_createdAccounts hcheck]
        simp [TransactionState.ofBlock]⟩,
      holdsIndicator_of_eq (by rw [hw.getAccount hp]) (hw.getCode hp) holds⟩
  obtain ⟨run, payer, paid, hrun, -, hpaid, hdel⟩ := processFrameTransaction_eq_ok h
  -- The frames keep the indicator, and never create the account.
  have vrun := (frameSteps_holdsIndicator block address nonempty hfork).runFrames _ _ _ run
    hrun (FrameSteps.loopHas_start vin)
  -- The two credits change only balances.
  have vpaid : HoldsIndicator paid address := by
    obtain ⟨mid, hmid, hpaid⟩ := hpaid
    exact holdsIndicator_modifyState hpaid (fun _ _ hc => by rw [Account.credit_frame hc])
      (holdsIndicator_modifyState hmid (fun _ _ hc => by rw [Account.credit_frame hc]) vrun.2)
  -- The frames mark only created accounts, so the deletion keeps the account.
  have created := (markSteps_created (Nat.le_trans (by decide) hfork)).runFrames
    (Nat.le_trans (by decide) hfork) _ _ _ run hrun (loopMarks_start (fun _ h => nomatch h))
  have hacc := (sameOutside_deleteMarkedAccounts hdel).getAccount_eq
    (address := address) (by simpa using fun mem => vrun.1.2 (created address mem))
  exact holdsIndicator_of_eq (by rw [hacc]) (getCode_deleteMarkedAccounts hdel) vpaid

end EthLib.Execution.Transactions
