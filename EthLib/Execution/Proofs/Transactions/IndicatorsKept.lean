module

public import EthLib.Execution.Proofs.Evm.Call.IndicatorsKept
public import EthLib.Execution.Proofs.Evm.Call.IndicatorsStored
public import EthLib.Execution.Proofs.Transactions.FrameStorageInvariant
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

A transaction also keeps each code under the hash of an indicator an indicator.

That needs no authorization to store a code under such a hash.

No frame may output a code that collides with an indicator.

A [keyed account][key] can approve a `VERIFY` frame with its stored key.

As the sender, it can vouch, rotate its key or replace its indicator through set-delegate.

Other non-proof frames at an account with ECDSA disabled need a successful call.

[EIP-7851][eip7851] makes a disabled key final.

[eip7851]: https://github.com/ethereum/EIPs/blob/870c91f28b184b0d2202b796a16a3b32ec56d355/EIPS/eip-7851.md#specification
[key]: https://github.com/ethereum/EIPs/blob/9d3f9505124460a9c2bfe1b5e3a78b052c1b16c1/EIPS/eip-8141.md#account-key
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
    obtain ⟨_, rfl⟩ := prepareFirstFrame_create_steps htgt h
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
    obtain ⟨run, hfirst'⟩ := prepareFirstFrame_create_steps hnone hfirst
    have hdep := run.deployable
    have target : ¬HoldsIndicator first.state first.message.currentTarget := by
      rintro ⟨delegate, hh, -⟩
      rw [hfirst'] at hh
      simp only [FirstFrameCreateRun.result, FirstFrame.ofMeter,
        TransactionState.accountDeployable] at hh hdep
      rw [hh] at hdep
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hdep
      exact nonempty delegate hdep.2
    have hne : first.message.currentTarget ≠ address := by
      rintro rfl
      exact target holds1
    -- The first frame of a creation starts at an address with nonce 0.
    have fr := createsFresh_processCreateMessage
      (by rw [prepareFirstFrame_create_nonce hnone hfirst]; decide) hrun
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
      (FrameHasNonceOrCode parent address s ∧ address ∉ s.createdAccounts) ∧
        HoldsIndicator s address := by
  have N := frameSteps_hasNonceOrCode_fresh (blockEnv := blockEnv) (env := env)
    (gasPrice := gasPrice) (precompiles := precompiles) (Nat.le_trans (by decide) hfork) parent
    address fun _ => nonempty
  exact {
    read a valid := ⟨N.read a valid.1, valid.2⟩
    storageRead a key valid := ⟨N.storageRead a key valid.1, valid.2⟩
    vouch a key value valid := ⟨N.vouch a key value valid.1, valid.2⟩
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
    setKeyWord hf host read valid h :=
      ⟨N.setKeyWord hf host read valid.1 h, holdsIndicator_of_eq
        (by simp only [TransactionState.getAccount,
          TransactionState.getAccountOptional_setStorage h])
        (TransactionState.getCode_setStorage h) valid.2⟩
    setDelegate {state state' delegate} hf hz valid h := ⟨N.setDelegate hf hz valid.1 h, by
      obtain ⟨hself, hother⟩ := TransactionState.getAccount_setCode h
      by_cases he : address = env.tx.sender
      -- The sender holds the new indicator, which the write stores.
      · rw [he]
        exact ⟨delegate, by rw [hself], _,
          TransactionState.getCode_setCode_self h (nonempty delegate)⟩
      -- Every other account keeps its indicator, whose code stays readable.
      · obtain ⟨old, hhash, code, hcode⟩ := valid.2
        refine ⟨old, ?_, ?_⟩
        · simp only [TransactionState.getAccount, hother address he]
          exact hhash
        · by_cases hk : keccak256 (ecdsaDisabledIndicator old) =
              keccak256 (ecdsaDisabledIndicator delegate)
          · rw [hk]
            exact ⟨_, TransactionState.getCode_setCode_self h (nonempty delegate)⟩
          · exact ⟨code, (TransactionState.getCode_setCode_of_ne h hk).trans hcode⟩⟩
    restore vrun vpoint g := ⟨N.restore vrun.1 vpoint.1 g, by
      have hp := vrun.1.1.2.1.trans vpoint.1.1.2.1.symm
      exact holdsIndicator_of_eq
        (by simp only [TransactionState.getAccount,
          TransactionState.getAccountOptional_restoreTxState hp])
        (TransactionState.getCode_restoreTxState hp) vpoint.2⟩ }

/-- A frame transaction that passes its checks keeps each account that holds an indicator.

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
  have vin : (FrameHasNonceOrCode block address included.state ∧
      address ∉ included.state.createdAccounts) ∧ HoldsIndicator included.state address :=
    ⟨⟨⟨pendingCodesValid_of_pendingCode_eq_empty
      ((checkFrameInclusion_pendingCode hcheck).trans rfl), hp,
      (hw.keepsNonceOrCode hp).2 address hnc⟩, by
        rw [checkFrameInclusion_createdAccounts hcheck]
        simp [TransactionState.ofBlock]⟩,
      holdsIndicator_of_eq (by rw [hw.getAccount hp]) (hw.getCode hp) holds⟩
  obtain ⟨run, hrun, -, hpaid⟩ := processFrameTransaction_eq_ok h
  -- The frames keep the indicator, and never create the account.
  have vrun := (frameSteps_holdsIndicator block address nonempty hfork).runFrames _ _ _ run
    hrun (FrameSteps.loopHas_start vin)
  -- The two credits change only balances.
  obtain ⟨mid, hmid, hpaid⟩ := hpaid
  exact holdsIndicator_modifyState hpaid (fun _ _ hc => by rw [Account.credit_frame hc])
    (holdsIndicator_modifyState hmid (fun _ _ hc => by rw [Account.credit_frame hc]) vrun.2)

/-! ## The codes under the hashes of indicators -/

/-- No frame of the message of a transaction, with meter `Meter`, outputs an indicator collision.

The indicators are those of EIP-7851.

It is an assumption on Keccak-256: it fails only for an explicit collision. -/
def TransactionOutputsApartWith (Meter : Type) [GasMeter Meter] [LawfulGasMeter Meter]
    (env : BlockEnvironment fork)
    (block : State.BlockState) (included : Included) (tx : Transaction)
    (out : TransactionOutput) : Prop :=
  TransactionAll Meter (fun reached => IndicatorsApartFrom reached.output) env block included tx
    out

/-- No frame of the message of a transaction outputs a code that collides with an indicator.

It runs with the gas meter of its fork. -/
def TransactionOutputsApart (env : BlockEnvironment fork) (block : State.BlockState)
    (included : Included) (tx : Transaction) (out : TransactionOutput) : Prop :=
  (fork < .glamsterdam → TransactionOutputsApartWith Nat env block included tx out) ∧
    (.glamsterdam ≤ fork → TransactionOutputsApartWith StateGasMeter env block included tx out)

/-- The first frame of a message keeps the indicators stored.

Only its authorizations write. -/
private theorem indicatorsStored_prepareFirstFrame {Meter : Type} [GasMeter Meter]
    {chainId : Nat} {message : Message fork} {state : TransactionState} {substate : Substate}
    {auths : List Authorization} {paid : Std.ExtTreeSet Address} {first : FirstFrame fork Meter}
    (h : prepareFirstFrame (Meter := Meter) chainId message state substate auths paid =
      .ok first)
    (apart : AuthorizationsApart auths) (stored : IndicatorsStored state) :
    IndicatorsStored first.state := by
  cases htgt : message.target with
  | none =>
    obtain ⟨_, rfl⟩ := prepareFirstFrame_create_steps htgt h
    exact indicatorsStored_of_getCode (fun _ => rfl) stored
  | some target =>
    obtain ⟨done, hdone, s1, _, code, hs1, -, -, hframe⟩ :=
      prepareFirstFrame_call_eq_ok htgt h
    have hdone' := (keepsIndicators_foldlM_applyAuthorization apart hdone stored).2
    have h1 : IndicatorsStored s1 := by
      rw [hs1]
      split
      · exact indicatorsStored_of_getCode (fun _ => rfl) hdone'
      · exact hdone'
    rcases hframe with ⟨-, rfl⟩ | ⟨delegate, _, _, -, -, -, rfl⟩
    · exact indicatorsStored_of_getCode (fun _ => rfl) h1
    · exact indicatorsStored_of_getCode (fun _ => rfl) h1

/-- The write of the pending code hashes keeps every code. -/
private theorem getCode_writePendingCode (tx : TransactionState) (codeHash : Hash32) :
    (tx.writePendingCode fork).getCode codeHash = tx.getCode codeHash := by
  simp only [TransactionState.getCode, (TransactionState.writePendingCode_fields fork tx).1,
    (TransactionState.writePendingCode_fields fork tx).2.2.1]

/-- The output of a finished frame keeps the indicators stored. -/
private theorem indicatorsStored_ofFrame {Meter : Type} [GasMeter Meter]
    {evm : Evm fork Meter} {refund : Nat} {touched : Std.ExtTreeSet Address}
    (stored : IndicatorsStored evm.state) :
    IndicatorsStored (CallOutput.ofFrame evm refund touched).state := by
  rw [state_ofFrame]
  split
  · exact stored
  · exact indicatorsStored_of_getCode (getCode_writePendingCode _) stored

/-- A message keeps the indicators stored.

No authorization may store a code under the hash of an indicator.

No frame of its run may output a code that collides with an indicator.

A creation must run the code of no account. -/
theorem indicatorsStored_processMessageCall {Meter : Type} [GasMeter Meter]
    [LawfulGasMeter Meter] {chainId : Nat} {message : Message fork} {state : TransactionState}
    {substate : Substate} {auths : List Authorization} {paid : Std.ExtTreeSet Address}
    {output : CallOutput}
    (creates : message.target = none → message.codeAddress = none)
    (h : processMessageCall (Meter := Meter) chainId message state substate auths paid =
      .ok output)
    (apart : AuthorizationsApart auths)
    (outputs : CallAll (Meter := Meter) (fun reached => IndicatorsApartFrom reached.output)
      chainId message state substate auths paid)
    (stored : IndicatorsStored state) : IndicatorsStored output.state := by
  rw [processMessageCall_unfold] at h
  split at h
  · split at h
    · cases h
    -- A halt before the first frame only records reads.
    · cases h
      exact stored
  rename_i first hfirst
  have stored1 := indicatorsStored_prepareFirstFrame hfirst apart stored
  have far := outputs first hfirst
  unfold FirstFrame.start at far
  rw [(substate_prepareFirstFrame hfirst).2.2.1] at far
  split at h
  · rename_i hnone
    obtain ⟨⟨evm, _⟩, hrun, h⟩ := bind_ok_iff.mp h
    cases h
    rw [hnone] at far
    exact indicatorsStored_ofFrame (indicatorsStored_processCreateMessage hrun far
      (((transfer_prepareFirstFrame hfirst).2.2.2 hnone).trans (creates hnone)) stored1)
  · rename_i t hsome
    obtain ⟨⟨evm, _⟩, hrun, h⟩ := bind_ok_iff.mp h
    cases h
    rw [hsome] at far
    exact indicatorsStored_ofFrame (indicatorsStored_processMessage hrun far stored1)

/-- A run of a transaction with a lawful meter keeps the indicators stored. -/
private theorem indicatorsStored_runTransaction {Meter : Type} [GasMeter Meter]
    [LawfulGasMeter Meter] {env : BlockEnvironment fork} {block : BlockState}
    {included : Included} {tx : Transaction} {out : TransactionOutput}
    (h : runTransaction Meter env block included tx = .ok out)
    (apart : AuthorizationsApart tx.authorizations)
    (outputs : TransactionOutputsApartWith Meter env block included tx out)
    (stored : IndicatorsStored (.ofBlock block)) : IndicatorsStored out.state := by
  obtain ⟨target, bought, message, output, settled, run⟩ := runTransaction_eq_ok h
  obtain ⟨-, hbought, hmessage, houtput, -, hsettle, hdelete⟩ := id run
  -- The purchase of gas keeps every code.
  have stored1 : IndicatorsStored bought := by
    obtain ⟨mid, h1, h2⟩ := bind_ok_iff.mp hbought
    exact indicatorsStored_of_getCode (fun codeHash => by
      rw [TransactionState.getCode_modifyState h2, TransactionState.getCode_modifyState h1])
      stored
  -- The message of a transaction that creates runs the code of no account.
  have creates : ({ message with
      reservoir := (allocateGas fork tx included.intrinsicGas).reservoir } : Message fork).target =
        none → ({ message with
          reservoir := (allocateGas fork tx included.intrinsicGas).reservoir } :
            Message fork).codeAddress = none :=
    fun hnone => codeAddress_transactionMessage (message := message) hmessage hnone
  have stored2 := indicatorsStored_processMessageCall creates houtput apart (outputs run) stored1
  -- The settlement of gas and the deletions keep every code.
  obtain ⟨-, -, -, -, -, hcodes⟩ := settleGas_accounts hsettle target
  exact indicatorsStored_of_getCode (getCode_deleteAccounts hdelete)
    (indicatorsStored_of_getCode hcodes stored2)

/-- A transaction keeps each code under the hash of an indicator an indicator.

No authorization may store a code under the hash of an indicator.

No frame of its message may output a code that collides with an indicator. -/
theorem processTransaction_indicatorsStored {env : BlockEnvironment fork}
    {block : State.BlockState} {included : Included} {tx : Transaction}
    {out : TransactionOutput} (h : processTransaction env block included tx = .ok out)
    (apart : AuthorizationsApart tx.authorizations)
    (outputs : TransactionOutputsApart env block included tx out)
    (stored : IndicatorsStored (.ofBlock block)) : IndicatorsStored out.state := by
  by_cases hglam : .glamsterdam ≤ fork
  · rw [processTransaction_of_glamsterdam hglam] at h
    exact indicatorsStored_runTransaction h apart (outputs.2 hglam) stored
  · rw [processTransaction_of_lt_glamsterdam (Nat.lt_of_not_le hglam)] at h
    exact indicatorsStored_runTransaction h apart (outputs.1 (Nat.lt_of_not_le hglam)) stored

/-- No frame of the call of each frame outputs a code that collides with an indicator.

It reads the call of each frame that the loop reaches, from the state where the frames start.

The call starts from the loop state with the reads of the frame.

It is an assumption on Keccak-256: it fails only for an explicit collision. -/
def FrameOutputsApart (blockEnv : BlockEnvironment fork) (env : FrameTxEnv) (gasPrice : Nat)
    (precompiles : Address → Option Address) (state : TransactionState) : Prop :=
  ∀ index frame run, FramesVisit fork blockEnv env gasPrice precompiles env.tx.frames 0
      (.start env.tx state) index frame run →
    ∀ first : FirstFrame fork FrameGasMeter,
      prepareFirstFrame blockEnv.chainId.toNat
        (frameCall fork blockEnv env gasPrice precompiles index frame run).1
        (if frame.value ≠ 0 then
          (run.state.recordAccountRead (env.tx.resolveTarget frame)).recordAccountRead
            (frameOrigin env frame)
        else run.state.recordAccountRead (env.tx.resolveTarget frame))
        (frameCall fork blockEnv env gasPrice precompiles index frame run).2 []
        ((∅ : Std.ExtTreeSet Address).insert env.tx.sender) = .ok first →
      OutputsApart first.start

/-- The indicators are stored, in a state of the block `parent`. -/
private def FrameStored (parent : BlockState) (state : TransactionState) : Prop :=
  IndicatorsStored state ∧ state.blockState = parent

/-- A state with the same writes and the same block keeps the indicators stored. -/
private theorem FrameStored.of_sameWrites {parent : BlockState} {state state' : TransactionState}
    (h : SameWrites state' state) (hp : state'.blockState = state.blockState)
    (stored : FrameStored parent state) : FrameStored parent state' :=
  ⟨indicatorsStored_of_getCode (h.getCode hp) stored.1, hp.trans stored.2⟩

/-- An approval keeps every code and the block, so the indicators stored. -/
private theorem FrameStored.attemptApproval {parent : BlockState}
    {state state' : TransactionState} {view : FrameView} {pool pool' : Nat}
    {st st' : FrameTxState} {scope : Nat}
    (h : attemptApproval fork state view pool st scope = .approved state' pool' st')
    (stored : FrameStored parent state) : FrameStored parent state' :=
  ⟨indicatorsStored_of_getCode
      (rel_of_approved (P := fun a b => ∀ codeHash, b.getCode codeHash = a.getCode codeHash)
        (fun _ _ => rfl) (fun hab hbc codeHash => (hbc codeHash).trans (hab codeHash))
        (fun h => congrFun (TransactionState.getCode_modifyState h))
        (fun h => congrFun (TransactionState.getCode_modifyState h)) h) stored.1,
    (rel_of_approved (P := fun a b => b.blockState = a.blockState) (fun _ => rfl)
      (fun hab hbc => hbc.trans hab) TransactionState.blockState_incrementNonce
      TransactionState.blockState_setAccountBalance h).trans
      stored.2⟩

/-- A call with no authorization that runs at its target keeps the indicators stored.

No frame of its run may output a code that collides with an indicator. -/
private theorem FrameStored.call {parent : BlockState} {chainId : Nat} {message : Message fork}
    {state : TransactionState} {substate : Substate} {paid : Std.ExtTreeSet Address}
    {first : FirstFrame fork FrameGasMeter} {evm used}
    (htarget : message.target = some message.currentTarget)
    (hprep : prepareFirstFrame chainId message state substate [] paid = .ok first)
    (apart : OutputsApart first.start)
    (hrun : processMessage fork first.message first.state first.substate first.meter
      first.held = .ok ⟨evm, used⟩)
    (stored : FrameStored parent state) : FrameStored parent evm.state := by
  have stored1 := indicatorsStored_prepareFirstFrame hprep
    (fun _ hmem => absurd hmem List.not_mem_nil) stored.1
  have parent1 : first.state.blockState = state.blockState :=
    rel_prepareFirstFrame (R := fun a b => b.blockState = a.blockState) (fun _ => rfl)
      (fun hab hbc => hbc.trans hab) (fun _ _ => rfl) TransactionState.blockState_modifyState
      TransactionState.blockState_setCode hprep
  -- The run starts as a call.
  have far : OutputsApart (.call first.message first.state first.substate first.meter) := by
    unfold FirstFrame.start at apart
    rw [(substate_prepareFirstFrame hprep).2.2.1, htarget] at apart
    exact apart
  exact ⟨indicatorsStored_processMessage hrun far stored1,
    (blockState_processMessage hrun).trans (parent1.trans stored.2)⟩

/-- A write of an indicator as code keeps each code under the hash of an indicator an indicator. -/
private theorem indicatorsStored_setCode {tx tx' : TransactionState} {address delegate : Address}
    (h : tx.setCode fork address (ecdsaDisabledIndicator delegate) = .ok tx')
    (stored : IndicatorsStored tx) : IndicatorsStored tx' := by
  intro other c hc
  by_cases hk : keccak256 (ecdsaDisabledIndicator other) =
      keccak256 (ecdsaDisabledIndicator delegate)
  · by_cases he : keccak256 (ecdsaDisabledIndicator delegate) = EMPTY_CODE_HASH
    -- The empty code is read alike in both states.
    · rw [hk, he] at hc
      refine stored other c ?_
      rw [hk, he]
      simpa [TransactionState.getCode] using hc
    · rw [hk, TransactionState.getCode_setCode_self h he] at hc
      cases hc
      exact isEcdsaDisabledDelegation_ecdsaDisabledIndicator delegate
  · rw [TransactionState.getCode_setCode_of_ne h hk] at hc
    exact stored other c hc

/-- A frame keeps the indicators stored, and the block of its state.

No frame of the call of the frame may output a code that collides with an indicator. -/
private theorem executeFrame_frameStored {blockEnv : BlockEnvironment fork} {env : FrameTxEnv}
    {gasPrice : Nat} {precompiles : Address → Option Address} {index : Nat} {frame : Frame}
    {run : FrameRun} {outcome : FrameOutcome} {parent : BlockState}
    (apart : ∀ first : FirstFrame fork FrameGasMeter,
      prepareFirstFrame blockEnv.chainId.toNat
        (frameCall fork blockEnv env gasPrice precompiles index frame run).1
        (if frame.value ≠ 0 then
          (run.state.recordAccountRead (env.tx.resolveTarget frame)).recordAccountRead
            (frameOrigin env frame)
        else run.state.recordAccountRead (env.tx.resolveTarget frame))
        (frameCall fork blockEnv env gasPrice precompiles index frame run).2 []
        ((∅ : Std.ExtTreeSet Address).insert env.tx.sender) = .ok first →
      OutputsApart first.start)
    (stored : FrameStored parent run.state)
    (h : executeFrame fork blockEnv env gasPrice precompiles index frame run = .ok outcome) :
    FrameStored parent outcome.run.state := by
  -- The call of the frame runs at its target.
  have htarget : (frameCall fork blockEnv env gasPrice precompiles index frame run).1.target =
      some (frameCall fork blockEnv env gasPrice precompiles index frame run).1.currentTarget :=
    rfl
  unfold executeFrame at h
  dsimp only at h
  generalize env.tx.resolveTarget frame = target at h apart
  generalize frameOrigin env frame = origin at h apart
  -- The frame reads its target, then its caller when it sends value.
  have g1 : FrameStored parent (run.state.recordAccountRead target) :=
    stored.of_sameWrites (SameWrites.recordAccountRead _ _) rfl
  generalize hs2 : (if frame.value ≠ 0 then (run.state.recordAccountRead target).recordAccountRead
    origin else run.state.recordAccountRead target) = s2 at h apart
  have g2 : FrameStored parent s2 := by
    subst hs2
    split
    · exact g1.of_sameWrites (SameWrites.recordAccountRead _ _) rfl
    · exact g1
  -- A proof frame only reads.
  by_cases proof : frame.mode = .proof
  · rw [ite_eq_left proof] at h
    obtain ⟨⟨holds, state⟩, hc, h⟩ := bind_ok_iff.mp h
    cases h
    obtain ⟨hw, hp, -⟩ := proveClaim_sameWrites hc
    exact stored.of_sameWrites hw hp
  rw [ite_eq_right proof] at h
  by_cases short : frame.limits.execution.toNat <
      accountAccessCost fork (AccessKind.of target (frameWarm fork blockEnv run))
  · rw [ite_eq_left short] at h
    cases h
    exact stored
  rw [ite_eq_right short] at h
  rcases frameResult_cases h with ⟨-, h⟩ | ⟨-, h⟩
  · split at h
    · -- The default code approves only by an approval.
      rename_i hd
      cases h
      obtain ⟨scope, ha⟩ := verifyApproval_approved hd
      exact (g1.attemptApproval ha).of_sameWrites (KeyCheck.sameWrites _ _ _) rfl
    · cases h
      exact g1.of_sameWrites (KeyCheck.sameWrites _ _ _) rfl
    · cases h
      exact g1.of_sameWrites (KeyCheck.sameWrites _ _ _) rfl
    · cases h
  split at h
  · cases h
    exact g2
  -- A native vouch reads the current key and can write only to vouch storage.
  split at h
  · unfold Transactions.executeVouch at h
    dsimp only at h
    split at h
    · split at h <;> cases h <;> exact g2
    · cases h
      exact g2
  -- A keyed replacement stores one indicator or just records the paid reads.
  split at h
  · split at h
    · cases h
      exact g2.of_sameWrites (KeyCheck.sameWrites _ _ _) rfl
    · cases h
      exact g2.of_sameWrites (KeyCheck.sameWrites _ _ _) rfl
    · cases h
    · rename_i hw
      cases h
      obtain ⟨_, _, hset⟩ := keyedSetDelegateOperation_eq_written hw
      have kept : FrameStored parent _ :=
        ⟨indicatorsStored_setCode hset g2.1, (TransactionState.blockState_setCode hset).trans g2.2⟩
      exact kept.of_sameWrites (KeyCheck.sameWrites _ _ _) rfl
  split at h
  · cases h
    exact executeSetKey_preserves (P := FrameStored parent)
      (fun _ valid => valid.of_sameWrites (SameWrites.recordStorageRead _ _ _) rfl)
      (fun valid hset => ⟨indicatorsStored_setCode hset valid.1,
        (TransactionState.blockState_setCode hset).trans valid.2⟩)
      (fun _ _ valid hset => ⟨indicatorsStored_of_getCode
        (TransactionState.getCode_setStorage hset) valid.1,
        (TransactionState.blockState_setStorage hset).trans valid.2⟩) g2
  split at h
  · split at h
    · cases h
    · cases h
      exact g2.of_sameWrites (SameWrites.withReadsOf _ _) rfl
  · rename_i first hprep
    obtain ⟨⟨evm, used⟩, hrun, h⟩ := bind_ok_iff.mp h
    have g3 := FrameStored.call htarget hprep (apart first hprep) hrun g2
    split at h
    · -- A frame that succeeds writes the pending code hashes, which keeps every code.
      have g4 : FrameStored parent (evm.state.writePendingCode fork) :=
        ⟨indicatorsStored_of_getCode (getCode_writePendingCode _) g3.1,
          (TransactionState.blockState_writePendingCode fork _).trans g3.2⟩
      split at h
      -- The set-delegate operation rolls back to `s2`, or stores one more indicator.
      · split at h
        · cases h
          exact ⟨indicatorsStored_of_getCode
            (TransactionState.getCode_restoreTxState (g3.2.trans g2.2.symm)) g2.1, g3.2⟩
        · cases h
          exact ⟨indicatorsStored_of_getCode
            (TransactionState.getCode_restoreTxState (g3.2.trans g2.2.symm)) g2.1, g3.2⟩
        · cases h
        · rename_i hw
          cases h
          obtain ⟨_, -, -, -, -, -, -, -, hset⟩ := setDelegateOperation_eq_written hw
          exact ⟨indicatorsStored_setCode hset g4.1,
            (TransactionState.blockState_setCode hset).trans g4.2⟩
      · cases h
        exact g4
    · cases h
      exact g3

/-- A rollback keeps the indicators stored at the point, in the block of the loop state. -/
private theorem FrameStored.rollback {parent : BlockState} {run : FrameRun}
    {point : FrameCheckpoint} (grun : FrameStored parent run.state)
    (gpoint : FrameStored parent point.run.state) :
    FrameStored parent (run.rollback point).state :=
  ⟨indicatorsStored_of_getCode
    (TransactionState.getCode_restoreTxState (grun.2.trans gpoint.2.symm)) gpoint.1, grun.2⟩

/-- The loop state, and the point that it can roll back to, keep the indicators stored. -/
private def FrameLoopStored (parent : BlockState) (loop : FrameLoop) : Prop :=
  FrameStored parent loop.run.state ∧
    (∀ point, loop.batch = some point → FrameStored parent point.run.state)

/-- The frames from any index on keep the indicators stored.

No frame of the call of a frame that the loop reaches may output a code that collides. -/
private theorem runFrames_frameStored {blockEnv : BlockEnvironment fork} {env : FrameTxEnv}
    {gasPrice : Nat} {precompiles : Address → Option Address} {parent : BlockState} :
    ∀ (list : List Frame) (index : Nat) (loop : FrameLoop) (run : FrameRun),
      (∀ pos frame r,
        FramesVisit fork blockEnv env gasPrice precompiles list index loop pos frame r →
        ∀ first : FirstFrame fork FrameGasMeter,
          prepareFirstFrame blockEnv.chainId.toNat
            (frameCall fork blockEnv env gasPrice precompiles pos frame r).1
            (if frame.value ≠ 0 then
              (r.state.recordAccountRead (env.tx.resolveTarget frame)).recordAccountRead
                (frameOrigin env frame)
            else r.state.recordAccountRead (env.tx.resolveTarget frame))
            (frameCall fork blockEnv env gasPrice precompiles pos frame r).2 []
            ((∅ : Std.ExtTreeSet Address).insert env.tx.sender) = .ok first →
          OutputsApart first.start) →
      FrameLoopStored parent loop →
      runFrames fork blockEnv env gasPrice precompiles list index loop = .ok run →
      FrameStored parent run.state
  | [], _, loop, run, _, valid, h => by
    cases h
    exact valid.1
  | frame :: rest, index, loop0, run, apart, valid, h0 => by
    have unfolded := fun more =>
      runFrames.eq_2 fork blockEnv env gasPrice precompiles index loop0 frame more
    -- A frame with the atomic batch flag may open a batch at the loop state.
    have v1 : FrameLoopStored parent (if frame.flags.atomicBatch = true ∧
        loop0.batch.isNone = true then { loop0 with batch := some ⟨index, loop0.run⟩ }
        else loop0) := by
      split
      · refine ⟨valid.1, fun point hp => ?_⟩
        cases hp
        exact valid.1
      · exact valid
    -- The run of the frame is that of the loop state.
    have hrun0 : (if frame.flags.atomicBatch = true ∧ loop0.batch.isNone = true then
        { loop0 with batch := some ⟨index, loop0.run⟩ } else loop0).run = loop0.run := by
      split <;> rfl
    generalize (if frame.flags.atomicBatch = true ∧ loop0.batch.isNone = true then
      { loop0 with batch := some ⟨index, loop0.run⟩ } else loop0) = loop at v1 hrun0 unfolded
    by_cases hskip : loop.skip = true
    -- A frame of a failed batch never runs.
    · simp only [hskip, ↓reduceIte] at unfolded
      refine runFrames_frameStored rest (index + 1) _ run
        (fun pos f r hv => apart pos f r (.tail unfolded hv)) ?_ ((unfolded rest).symm.trans h0)
      unfold FrameLoopStored at v1 ⊢
      split
      · exact v1
      · exact ⟨v1.1, fun _ hp => nomatch hp⟩
    simp only [hskip, Bool.false_eq_true, ↓reduceIte] at unfolded
    -- A `SENDER` frame needs the approval of execution.
    by_cases hsend : frame.mode = FrameMode.sender ∧ !loop.run.st.senderApproved = true
    · have h := ((unfolded rest).trans (ite_eq_left hsend)).symm.trans h0
      cases h
    replace unfolded := fun more => (unfolded more).trans (ite_eq_right hsend)
    -- The frame runs after the transient storage goes.
    obtain ⟨outcome, hout, -⟩ := bind_ok_iff.mp ((unfolded rest).symm.trans h0)
    replace unfolded := fun more => (unfolded more).trans (by rw [hout])
    have vout : FrameStored parent outcome.run.state := by
      refine executeFrame_frameStored ?_ ?_ (mapError_ok_iff.mp hout)
      · have ap := apart index frame _ .here
        rw [← hrun0] at ap
        exact ap
      · exact v1.1
    -- A proof frame that fails makes the transaction invalid.
    by_cases hcf : frame.mode = FrameMode.proof ∧ outcome.receipt.status = FrameStatus.failure
    · have h := ((unfolded rest).trans (ite_eq_left hcf)).symm.trans h0
      cases h
    replace unfolded := fun more => (unfolded more).trans (ite_eq_right hcf)
    -- A `VERIFY` frame that fails makes the transaction invalid.
    by_cases hver : frame.mode = FrameMode.verify ∧ outcome.receipt.status = FrameStatus.failure
    · have h := ((unfolded rest).trans (ite_eq_left hver)).symm.trans h0
      cases h
    replace unfolded := fun more => (unfolded more).trans (ite_eq_right hver)
    refine runFrames_frameStored rest (index + 1) _ run
      (fun pos f r hv => apart pos f r (.tail unfolded hv)) ?_ ((unfolded rest).symm.trans h0)
    unfold FrameLoopStored at v1 ⊢
    -- A failed frame of a batch rolls back to the start of the batch.
    split
    · rename_i point hpoint
      have vback := FrameStored.rollback (point := point) vout (v1.2 _ hpoint)
      split
      · split
        · exact ⟨vback, fun _ hp => nomatch hp⟩
        · exact ⟨vback, v1.2⟩
      · split
        · exact ⟨vout, fun _ hp => nomatch hp⟩
        · exact ⟨vout, v1.2⟩
    · exact ⟨vout, v1.2⟩

/-- A frame transaction keeps each code under the hash of an indicator an indicator.

No frame of the call of a frame may output a code that collides with an indicator. -/
theorem processFrameTransaction_indicatorsStored {blockEnv : BlockEnvironment fork}
    {validation : FrameValidation} {env : FrameTxEnv} {fees : FrameFees}
    {baseFee blobBaseFee : Nat} {state : TransactionState}
    {precompiles : Address → Option Address} {out : FrameTxOutput}
    (apart : FrameOutputsApart blockEnv env fees.gasPrice precompiles state)
    (stored : IndicatorsStored state)
    (h : processFrameTransaction fork blockEnv validation env fees baseFee blobBaseFee state
      precompiles = .ok out) :
    IndicatorsStored out.state := by
  obtain ⟨run, hrun, -, hpaid⟩ := processFrameTransaction_eq_ok h
  -- The loop starts with no batch.
  have vrun := runFrames_frameStored (parent := state.blockState) _ _ _ run apart
    ⟨⟨stored, rfl⟩, fun _ hp => nomatch hp⟩ hrun
  -- The two credits keep every code.
  obtain ⟨mid, hmid, hpaid⟩ := hpaid
  exact indicatorsStored_of_getCode (congrFun (TransactionState.getCode_modifyState hpaid))
    (indicatorsStored_of_getCode (congrFun (TransactionState.getCode_modifyState hmid)) vrun.1)

/-! ## The default code of a frame -/

/-- A frame at an account whose key is disabled succeeds only when its call ends with no error.

Native verification, vouch, key rotation and wallet replacement at a keyed account are excluded.

The frame must be no proof frame, and the key disabled in the state where the frame starts. -/
theorem executeFrame_call_of_ecdsaDisabled {blockEnv : BlockEnvironment fork} {env : FrameTxEnv}
    {gasPrice : Nat} {precompiles : Address → Option Address} {index : Nat} {frame : Frame}
    {run : FrameRun} {outcome : FrameOutcome} (hmode : frame.mode ≠ .proof)
    (disabled : EcdsaDisabled run.state (env.tx.resolveTarget frame))
    -- A precompile or protocol verifier takes precedence over the stored key.
    (notKeyedVerify : frame.mode = .verify →
      frameHasPrecompile fork precompiles (env.tx.resolveTarget frame) = false →
      isProtocolVerifier fork (env.tx.resolveTarget frame) = false →
      isKeyedAccount fork run.state (env.tx.resolveTarget frame) = false)
    -- Replacing a keyed account's indicator also runs outside the EVM.
    (noKeyedSetDelegate : runsKeyedSetDelegate fork run.state env frame
      (env.tx.resolveTarget frame) precompiles = false)
    -- A native vouch also runs outside the EVM.
    (noVouch : runsDefaultOperation fork run.state env frame (env.tx.resolveTarget frame)
      precompiles VOUCH_SELECTOR = false)
    -- Rotating the key also runs in the default code.
    (noSetKey : runsDefaultOperation fork run.state env frame
      (env.tx.resolveTarget frame) precompiles SET_KEY_SELECTOR = false)
    (h : executeFrame fork blockEnv env gasPrice precompiles index frame run = .ok outcome)
    (success : outcome.receipt.status = .success) :
    ∃ first ended,
      framePrepare fork blockEnv env gasPrice precompiles index frame run
        (if frame.value ≠ 0 then
          (run.state.recordAccountRead (env.tx.resolveTarget frame)).recordAccountRead
            (frameOrigin env frame)
        else run.state.recordAccountRead (env.tx.resolveTarget frame)) = .ok first ∧
      processMessage fork first.message first.state first.substate first.meter first.held =
        .ok ended ∧
      ended.val.error = none := by
  obtain ⟨code, hcode, hd⟩ := disabled
  unfold executeFrame at h
  dsimp only at h
  -- The frame reads its target, then its caller when it sends value.
  generalize hs : (if frame.value ≠ 0 then
      (run.state.recordAccountRead (env.tx.resolveTarget frame)).recordAccountRead
        (frameOrigin env frame)
    else run.state.recordAccountRead (env.tx.resolveTarget frame)) = s2 at h ⊢
  generalize env.tx.resolveTarget frame =
    target at h hcode notKeyedVerify noKeyedSetDelegate noVouch noSetKey hs
  have inactiveVouch :
      runsDefaultOperation fork s2 env frame target precompiles VOUCH_SELECTOR = false := by
    subst s2
    split <;> exact noVouch
  have inactive : runsKeyedSetDelegate fork s2 env frame target precompiles = false := by
    subst s2
    split <;> exact noKeyedSetDelegate
  have noRotation : runsDefaultOperation fork s2 env frame target precompiles
      SET_KEY_SELECTOR = false := by
    subst s2
    split <;> exact noSetKey
  rw [ite_eq_right hmode] at h
  by_cases short : frame.limits.execution.toNat <
      accountAccessCost fork (AccessKind.of target (frameWarm fork blockEnv run))
  · rw [ite_eq_left short] at h
    cases h
    simp [failedReceipt] at success
  rw [ite_eq_right short] at h
  rcases frameResult_cases h with ⟨hguard, h⟩ | ⟨-, h⟩
  · -- A disabled key has an indicator, and this verification does not use the default account.
    obtain ⟨hv, hp, hproto, hempty | hk⟩ := hguard
    case inr =>
      have inactive : isKeyedAccount fork (run.state.recordAccountRead target) target = false :=
        notKeyedVerify hv hp (by simpa using hproto)
      rw [inactive] at hk
      cases hk
    simp only [TransactionState.getAccount_recordAccountRead] at hempty
    rw [hempty] at hcode
    simp only [TransactionState.getCode, ↓reduceIte, Except.ok.injEq] at hcode
    subst hcode
    simp [isEcdsaDisabledDelegation, DELEGATION_SIZE] at hd
  split at h
  · cases h
    simp at success
  rw [ite_eq_right (Bool.eq_false_iff.mp inactiveVouch),
    ite_eq_right (Bool.eq_false_iff.mp inactive),
    ite_eq_right (Bool.eq_false_iff.mp noRotation)] at h
  split at h
  · split at h
    · cases h
    · cases h
      simp [failedReceipt] at success
  · rename_i first hfirst
    obtain ⟨⟨evm, used⟩, hrun, h⟩ := bind_ok_iff.mp h
    split at h
    · rename_i herr
      exact ⟨first, ⟨evm, used⟩, hfirst, hrun, Option.isNone_iff_eq_none.mp herr⟩
    · cases h
      simp at success

end EthLib.Execution.Transactions
