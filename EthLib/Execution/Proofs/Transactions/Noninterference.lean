module

public import EthLib.Execution.Proofs.Transactions.Unfold
public import EthLib.Execution.Proofs.Evm.Call.NoninterferenceRun
public import EthLib.Execution.Proofs.Evm.Call.PendingRead
public import EthLib.Execution.Proofs.Transactions.Authorization
public import EthLib.Execution.Proofs.Transactions.Deletion
public import EthLib.Execution.Proofs.Transactions.CodeOrigin
public import EthLib.Execution.Proofs.Transactions.Process
public import EthLib.Execution.Proofs.Transactions.FirstFrameRel

/-!
# Proofs: the message of a transaction depends only on what it records

Run the message of a transaction on two states that agree on three sets.

The sets name accounts, slots and code hashes.

When the first run ends with every read in the sets, the second gives the same output.

The sets play the part of a block access list in [EIP-7928, Scope and Inclusion][bal].

[bal]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-7928.md#scope-and-inclusion
-/

@[expose] public section

namespace EthLib.Execution.Transactions

open EthLib.Base
open EthLib.Execution.Evm
open EthLib.Execution.State
open EthLib.Execution.State.TransactionState (AgreesOn)

variable {fork : Fork} {Meter : Type} [GasMeter Meter]

/-! ## The code of the message of a call -/

/-- The preparation of a call replaces the code of its message, so it ignores that code. -/
theorem prepareFirstFrame_withCode {chainId : Nat} {message : Message fork} {target : Address}
    (htarget : message.target = some target) (code : ByteArray) (state : TransactionState)
    (substate : Substate) (auths : List Authorization) (paid : Std.ExtTreeSet Address) :
    prepareFirstFrame (Meter := Meter) chainId { message with code } state substate auths paid =
      prepareFirstFrame chainId message state substate auths paid := by
  simp only [prepareFirstFrame, htarget]

/-- The message of a call ignores the code that it starts with. -/
theorem processMessageCall_withCode [LawfulGasMeter Meter] {chainId : Nat}
    {message : Message fork} {target : Address} (htarget : message.target = some target)
    (code : ByteArray) (state : TransactionState) (substate : Substate)
    (auths : List Authorization) (paid : Std.ExtTreeSet Address) :
    processMessageCall (Meter := Meter) chainId { message with code } state substate auths paid =
      processMessageCall (Meter := Meter) chainId message state substate auths paid := by
  simp only [processMessageCall_unfold, prepareFirstFrame_withCode htarget]

/-! ## Reads and lookups -/

section Helpers

variable {account : Address → Prop} {slot : Address → Bytes32 → Prop}
  {code : Hash32 → Prop}

/-- A record of an account read keeps every read. -/
private theorem readsLe_recordAccountRead (tx : TransactionState) (address : Address) :
    tx.ReadsLe (tx.recordAccountRead address) :=
  ⟨fun _ h => Std.ExtTreeSet.mem_insert.mpr (.inr h), fun _ _ h => h⟩

/-- A record of an account read holds that read. -/
private theorem mem_recordAccountRead (tx : TransactionState) (address : Address) :
    address ∈ (tx.recordAccountRead address).accountReads :=
  Std.ExtTreeSet.mem_insert_self

/-- An authorization that sets the code of its authority keeps every read. -/
private theorem readsLe_delegate {state state' : TransactionState} {authority : Address}
    {auth : Authorization} {refund : Nat}
    (h : delegate fork state authority auth = .ok (state', refund)) : state.ReadsLe state' := by
  obtain ⟨coded, hcode, h⟩ := bind_ok_iff.mp h
  obtain ⟨bumped, hnonce, h⟩ := bind_ok_iff.mp h
  cases h
  exact (readsLe_setCode hcode).trans (readsLe_modifyState hnonce)

/-- At an account in the sets, both states fetch the same code for its current code hash. -/
theorem getCode_getAccount_eq {block : BlockState}
    (covers : CoversBlock block account code) {tx other : TransactionState}
    (hagree : AgreesOn account slot code tx other) (horigin : CodeOrigin fork block tx)
    {address : Address} (ha : account address) :
    other.getCode (other.getAccount address).codeHash =
      tx.getCode (tx.getAccount address).codeHash := by
  rw [hagree.getAccount_eq (.inr ha)]
  refine hagree.getCode_eq ?_
  -- A code hash in the block is that of the account.
  rcases horigin.1 address with he | hw | heq | ⟨-, other, hp⟩
  · exact .inl he
  · exact .inr (.inl hw)
  · rw [heq]
    exact .inr (.inr (covers.code address ha))
  -- A block state has no pending code hash.
  · simp [TransactionState.ofBlock] at hp

/-- At an account in the sets, both states fetch the same code for its code hash in the block. -/
private theorem getCode_getPreStateAccount_eq {block : BlockState}
    (covers : CoversBlock block account code) {tx other : TransactionState}
    (hagree : AgreesOn account slot code tx other) (hblockState : tx.blockState = block)
    {address : Address} (ha : account address) :
    other.getCode (other.getPreStateAccount address).codeHash =
      tx.getCode (tx.getPreStateAccount address).codeHash := by
  rw [hagree.getPreStateAccount_eq ha]
  refine hagree.getCode_eq (.inr (.inr ?_))
  have : tx.getPreStateAccount address =
      (TransactionState.ofBlock block).getAccount address := by
    subst hblockState
    simp [TransactionState.getPreStateAccount, TransactionState.getAccount,
      TransactionState.getAccountOptional, TransactionState.ofBlock,
      TransactionState.getPreStateAccountOptional]
  rw [this]
  exact covers.code address ha

/-! ## The authorizations

The preparation reads each authority before it looks at its account. -/

/-- The state that a result ends with: that of its value, or that of its error. -/
private def outState {α : Type} (getState : α → TransactionState) :
    Except (EvmError × TransactionState) α → TransactionState
  | .ok a => getState a
  | .error (_, read) => read

/-- Two results of the authorizations are the same, up to their states, which agree. -/
private def DelegationsAgree (account : Address → Prop)
    (slot : Address → Bytes32 → Prop) (code : Hash32 → Prop) :
    Except (EvmError × TransactionState) (Delegations Meter) →
      Except (EvmError × TransactionState) (Delegations Meter) → Prop
  | .ok d, .ok d' => d' = { d with state := d'.state } ∧ AgreesOn account slot code
      d.state d'.state
  | .error (e, read), .error (e', read') => e' = e ∧ AgreesOn account slot code
      read read'
  | _, _ => False

/-- At an authority in the sets, both states accept an authorization alike. -/
private theorem authorityAccepts_eq {block : BlockState}
    (covers : CoversBlock block account code) {tx other : TransactionState}
    (hagree : AgreesOn account slot code tx other) (horigin : CodeOrigin fork block tx)
    {authority : Address} (ha : account authority)
    (auth : Authorization) :
    authorityAccepts other authority auth = authorityAccepts tx authority auth := by
  have hcode := getCode_getAccount_eq covers hagree horigin ha
  rw [hagree.getAccount_eq (.inr ha)] at hcode
  simp only [authorityAccepts, TransactionState.getAccountCode, hagree.getAccount_eq (.inr ha),
    hcode]

/-- At an authority in the sets, the payment of an authorization ignores the rest of the state. -/
private theorem payAuthorization_withState {block : BlockState}
    (covers : CoversBlock block account code) {done : Delegations Meter}
    {other : TransactionState} (hagree : AgreesOn account slot code done.state other)
    (hblockState : done.state.blockState = block) {authority : Address} (ha : account authority)
    (auth : Authorization) :
    payAuthorization fork { done with state := other } authority auth =
      (fun paid => { paid with state := other }) <$> payAuthorization fork done authority auth := by
  have hcharge : chargeAuthorization { done with state := other } authority auth =
      chargeAuthorization done authority auth := by
    simp only [chargeAuthorization, hagree.accountExists_eq (.inr ha),
      getCode_getPreStateAccount_eq covers hagree hblockState ha]
  unfold payAuthorization
  split
  · rw [hcharge]
    cases chargeAuthorization done authority auth <;> rfl
  · rfl

/-- At an authority in the sets, an authorization sets the code alike on agreeing states. -/
private theorem delegate_agrees {tx other : TransactionState}
    (hagree : AgreesOn account slot code tx other) {authority : Address}
    (ha : account authority) (auth : Authorization) :
    ExceptRel (fun p q : TransactionState × Nat => AgreesOn account slot code p.1 q.1 ∧
        q.2 = p.2)
      (delegate fork tx authority auth) (delegate fork other authority auth) := by
  unfold delegate
  rw [hagree.accountExists_eq (.inr ha)]
  refine ExceptRel.bind (hagree.setCode fork (.inr ha) _) fun hab _ _ => ?_
  refine ExceptRel.bind (hab.incrementNonce fork (.inr ha)) fun hcd _ _ => ?_
  exact ⟨hcd, rfl⟩

/-- One authorization with its reads in the sets gives the same result on an agreeing state. -/
private theorem applyAuthorization_agrees {block : BlockState}
    -- The code set holds the code hash in `block` of each account in the account set.
    (covers : CoversBlock block account code)
    -- The chain, the delegations so far, another state `other` and the authorization.
    {chainId : Nat} {done : Delegations Meter} {other : TransactionState} {auth : Authorization}
    -- The state of `done` agrees with `other` on the three sets.
    (hagree : AgreesOn account slot code done.state other)
    -- The block state of the state of `done` is `block`.
    (hblockState : done.state.blockState = block)
    -- Each account of that state has no code, a written code, or its code hash in `block`.
    (horigin : CodeOrigin fork block done.state)
    -- Every read recorded by the state that the first result ends with is in the sets.
    (hreads : ReadsIn account slot
      (outState Delegations.state (applyAuthorization fork chainId done auth))) :
    -- The results on both states are the same up to their states, which agree on the sets.
    DelegationsAgree account slot code (applyAuthorization fork chainId done auth)
      (applyAuthorization fork chainId { done with state := other } auth) := by
  unfold applyAuthorization at hreads ⊢
  cases hscope : authorizationInScope chainId auth
  · exact ⟨rfl, hagree⟩
  cases hrec : recoverAuthority auth with
  | none => exact ⟨rfl, hagree⟩
  | some authority =>
    simp only [hscope, hrec, ↓reduceIte] at hreads ⊢
    have hrecord := hagree.recordAccountRead authority
    have horigin' : CodeOrigin fork block (done.state.recordAccountRead authority) :=
      horigin.of_readsMore (.recordAccountRead _ _)
    have hmem := mem_recordAccountRead done.state authority
    cases hacc : authorityAccepts (done.state.recordAccountRead authority) authority auth with
    | error e =>
      simp only [hacc, Except.mapError, bind, Except.bind, outState, Function.comp] at hreads
      rw [authorityAccepts_eq covers hrecord horigin' (hreads.account _ hmem), hacc]
      exact ⟨rfl, hrecord⟩
    | ok accepts =>
      simp only [hacc, Except.mapError, bind, Except.bind] at hreads ⊢
      cases accepts with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, pure, Except.pure, outState] at hreads ⊢
        rw [authorityAccepts_eq covers hrecord horigin' (hreads.account _ hmem), hacc]
        exact ⟨rfl, hrecord⟩
      | true =>
        simp only [↓reduceIte] at hreads ⊢
        generalize hd : (⟨done.state.recordAccountRead authority, done.accessed.insert authority,
          done.refund, done.meter, done.paidWrites, done.delegated⟩ : Delegations Meter) = d
          at hreads ⊢
        have hin : ReadsIn account slot (done.state.recordAccountRead authority) := by
          refine ReadsIn.of_readsLe ?_ hreads
          cases hpay : payAuthorization fork d authority auth with
          | error e => exact .refl _
          | ok p =>
            have hp : p.state = done.state.recordAccountRead authority := by
              rw [(state_payAuthorization hpay).1, ← hd]
            cases hdel : delegate fork p.state authority auth with
            | error e =>
              simp only [hdel, outState, Function.comp]
              exact .refl _
            | ok sr =>
              obtain ⟨s, r⟩ := sr
              simp only [hdel, outState, pure, Except.pure]
              rw [← hp]
              exact readsLe_delegate hdel
        have ha : account authority := hin.account _ hmem
        have hd' : (⟨other.recordAccountRead authority, done.accessed.insert authority,
            done.refund, done.meter, done.paidWrites, done.delegated⟩ : Delegations Meter) =
            { d with state := other.recordAccountRead authority } := by
          rw [← hd]
        have hpay2 := payAuthorization_withState (fork := fork) covers (done := d)
          (other := other.recordAccountRead authority) (by rw [← hd]; exact hrecord)
          (by rw [← hd]; exact hblockState) ha auth
        rw [authorityAccepts_eq covers hrecord horigin' ha, hacc, hd', hpay2]
        simp only [↓reduceIte]
        cases hpay : payAuthorization fork d authority auth with
        | error e => exact ⟨rfl, hrecord⟩
        | ok p =>
          have hp : p.state = done.state.recordAccountRead authority := by
            rw [(state_payAuthorization hpay).1, ← hd]
          have hrel := delegate_agrees (fork := fork) hrecord ha auth
          rw [← hp] at hrel
          simp only [Functor.map, Except.map]
          cases hdel : delegate fork p.state authority auth with
          | error e =>
            cases hdel2 : delegate fork (other.recordAccountRead authority) authority auth <;>
              simp only [hdel, hdel2, ExceptRel] at hrel
            subst hrel
            exact ⟨rfl, hrecord⟩
          | ok sr =>
            cases hdel2 : delegate fork (other.recordAccountRead authority) authority auth with
            | error e => simp only [hdel, hdel2, ExceptRel] at hrel
            | ok sr' =>
              simp only [hdel, hdel2, ExceptRel] at hrel
              refine ⟨?_, hrel.1⟩
              simp only [hrel.2]

/-- One authorization keeps every read, whether it succeeds or fails. -/
private theorem readsLe_applyAuthorization {chainId : Nat} (done : Delegations Meter)
    (auth : Authorization) :
    done.state.ReadsLe
      (outState Delegations.state (applyAuthorization fork chainId done auth)) := by
  unfold applyAuthorization
  cases hscope : authorizationInScope chainId auth
  · exact .refl _
  cases hrec : recoverAuthority auth with
  | none => exact .refl _
  | some authority =>
    simp only [↓reduceIte]
    refine (readsLe_recordAccountRead _ authority).trans ?_
    cases hacc : authorityAccepts (done.state.recordAccountRead authority) authority auth with
    | error e => exact .refl _
    | ok accepts =>
      simp only [Except.mapError, bind, Except.bind]
      cases accepts with
      | false => exact .refl _
      | true =>
        simp only [↓reduceIte]
        generalize hd : (⟨done.state.recordAccountRead authority, done.accessed.insert authority,
          done.refund, done.meter, done.paidWrites, done.delegated⟩ : Delegations Meter) = d
        cases hpay : payAuthorization fork d authority auth with
        | error e => exact .refl _
        | ok p =>
          have hp : p.state = done.state.recordAccountRead authority := by
            rw [(state_payAuthorization hpay).1, ← hd]
          cases hdel : delegate fork p.state authority auth with
          | error e =>
            simp only [hdel, outState]
            exact .refl _
          | ok sr =>
            obtain ⟨s, r⟩ := sr
            simp only [hdel, outState, pure, Except.pure]
            rw [← hp]
            exact readsLe_delegate hdel

/-- The authorizations from a state keep every read, whether they succeed or fail. -/
private theorem readsLe_foldlM_applyAuthorization {chainId : Nat} :
    ∀ (auths : List Authorization) (start : Delegations Meter),
      start.state.ReadsLe
        (outState Delegations.state (auths.foldlM (applyAuthorization fork chainId) start))
  | [], _ => .refl _
  | auth :: rest, start => by
    have h1 := readsLe_applyAuthorization (fork := fork) (chainId := chainId) start auth
    simp only [List.foldlM_cons]
    cases happ : applyAuthorization fork chainId start auth with
    | error e =>
      rw [happ] at h1
      exact h1
    | ok next =>
      rw [happ] at h1
      exact h1.trans (readsLe_foldlM_applyAuthorization rest next)

/-- The authorizations with their reads in the sets give the same result on an agreeing state. -/
private theorem foldlM_applyAuthorization_agrees {block : BlockState}
    -- The code set holds the code hash in `block` of each account in the account set.
    (covers : CoversBlock block account code) {chainId : Nat} :
    -- The rest holds for any authorizations, start delegations `start` and state `other`.
    ∀ (auths : List Authorization) (start : Delegations Meter) (other : TransactionState),
      -- The state of `start` agrees with `other` on the three sets.
      AgreesOn account slot code start.state other →
      -- The block state of the state of `start` is `block`.
      start.state.blockState = block →
      -- Each account of that state has no code, a written code, or its code hash in `block`.
      CodeOrigin fork block start.state →
      -- Every read recorded by the state that the first fold ends with is in the sets.
      ReadsIn account slot
        (outState Delegations.state (auths.foldlM (applyAuthorization fork chainId) start)) →
      -- The folds from both states are the same up to their states, which agree on the sets.
      DelegationsAgree account slot code
        (auths.foldlM (applyAuthorization fork chainId) start)
        (auths.foldlM (applyAuthorization fork chainId) { start with state := other })
  | [], _, _, hagree, _, _, _ => ⟨rfl, hagree⟩
  | auth :: rest, start, other, hagree, hblockState, horigin, hreads => by
    simp only [List.foldlM_cons] at hreads ⊢
    have hstep := applyAuthorization_agrees (fork := fork) (auth := auth) (chainId := chainId)
      covers hagree
      hblockState horigin
    cases happ : applyAuthorization fork chainId start auth with
    | error er =>
      obtain ⟨e, read⟩ := er
      rw [happ] at hstep hreads
      have hstep := hstep hreads
      cases happ2 : applyAuthorization fork chainId { start with state := other } auth with
      | error er' =>
        rw [happ2] at hstep
        exact hstep
      | ok _ =>
        rw [happ2] at hstep
        exact hstep.elim
    | ok next =>
      rw [happ] at hstep hreads
      have hnext := ReadsIn.of_readsLe (readsLe_foldlM_applyAuthorization rest next) hreads
      have hstep := hstep hnext
      cases happ2 : applyAuthorization fork chainId { start with state := other } auth with
      | error _ =>
        rw [happ2] at hstep
        exact hstep.elim
      | ok next' =>
        rw [happ2] at hstep
        obtain ⟨hsame, hagree'⟩ := hstep
        have hkeeps := keepsCodeOrigin_applyAuthorization happ
        simp only [bind, Except.bind]
        rw [hsame]
        exact foldlM_applyAuthorization_agrees covers rest next next'.state hagree'
          (hkeeps.blockState.trans hblockState) (horigin.of_keepsCodeOrigin hkeeps) hreads

/-! ## The preparation

Each lookup of the preparation is at an account in the sets.

Both runs then prepare the same frame. -/

/-- Two results of the preparation are the same, up to their states, which agree. -/
private def FramesAgree (account : Address → Prop)
    (slot : Address → Bytes32 → Prop) (code : Hash32 → Prop) :
    Except (EvmError × TransactionState) (FirstFrame fork Meter) →
      Except (EvmError × TransactionState) (FirstFrame fork Meter) → Prop
  | .ok f, .ok f' => f' = { f with state := f'.state } ∧ AgreesOn account slot code
      f.state f'.state
  | .error (e, read), .error (e', read') => e' = e ∧ AgreesOn account slot code
      read read'
  | _, _ => False

/-- The end of the preparation of a call, from the state before the read of its recipient.

It reads the recipient, then its delegate, each before it fetches its code. -/
private def callRest (message : Message fork) (target : Address) (substate : Substate)
    (accessed : Std.ExtTreeSet Address) (refund : Nat) (state : TransactionState)
    (meter : Meter) : Except (EvmError × TransactionState) (FirstFrame fork Meter) := do
  let substate := { substate with accessedAddresses := accessed }
  let state := state.recordAccountRead target
  let code ← (state.getAccountCode target).mapError (.state ·, state)
  let code := firstFrameCode fork message.txEnv.frame.isSome target code
  match if fork ≥ .pectra ∧ !isProtocolVerifier fork target then delegatedAddress fork code
      else none with
  | some delegate =>
    let meter ← if fork ≥ .glamsterdam then
        (GasMeter.charge meter (accountAccessCost fork (.of delegate accessed))).mapError
          (·, state)
      else pure meter
    let state := state.recordAccountRead delegate
    let code ← (state.getAccountCode delegate).mapError (.state ·, state)
    let message := { message with code, codeAddress := some delegate, disablePrecompiles := true }
    let substate := { substate with accessedAddresses := accessed.insert delegate }
    return .ofMeter message state substate refund meter
  | none => return .ofMeter { message with code } state substate refund meter

/-- The preparation of a call, from the delegations that its authorizations end with. -/
private def callFrame (message : Message fork) (target : Address) (substate : Substate)
    (done : Delegations Meter) : Except (EvmError × TransactionState) (FirstFrame fork Meter) := do
  let meter := GasMeter.commit done.meter
  let state := if message.value ≠ 0 then done.state.recordAccountRead target else done.state
  let meter ←
    if fork ≥ .glamsterdam ∧ message.value ≠ 0 ∧ !state.isAccountAlive target then
      (GasMeter.chargeState meter GasCosts.NEW_ACCOUNT_STATE_GAS).mapError (·, state)
    else pure meter
  callRest message target substate done.accessed done.refund state meter

/-- The preparation of a call applies its authorizations, then the rest of the preparation. -/
private theorem prepareFirstFrame_call {chainId : Nat} {message : Message fork}
    {target : Address} (htarget : message.target = some target) (state : TransactionState)
    (substate : Substate) (auths : List Authorization) (paid : Std.ExtTreeSet Address) :
    prepareFirstFrame (Meter := Meter) chainId message state substate auths paid =
      applyAuthorizations fork chainId state substate.accessedAddresses
        (GasMeter.start message.gas message.reservoir) paid auths >>=
        callFrame message target substate := by
  cases message
  cases htarget
  simp only [prepareFirstFrame]
  congr 1

/-- The end of the preparation of a call keeps every read, with the read of its recipient. -/
private theorem readsLe_callRest {message : Message fork} {target : Address}
    {substate : Substate} {accessed : Std.ExtTreeSet Address} {refund : Nat}
    (state : TransactionState) (meter : Meter) :
    (state.recordAccountRead target).ReadsLe (outState FirstFrame.state
      (callRest message target substate accessed refund state meter)) := by
  unfold callRest TransactionState.getAccountCode
  simp only [bind, Except.bind, Except.mapError, pure, Except.pure]
  cases (state.recordAccountRead target).getCode
    ((state.recordAccountRead target).getAccount target).codeHash with
  | error e => exact .refl _
  | ok cd =>
    simp only
    cases (if fork ≥ .pectra ∧ !isProtocolVerifier fork target then
      delegatedAddress fork (firstFrameCode fork message.txEnv.frame.isSome target cd)
      else none) with
    | none => exact .refl _
    | some dg =>
      simp only
      have hdg := readsLe_recordAccountRead (state.recordAccountRead target) dg
      by_cases hg : fork ≥ .glamsterdam
      · simp only [hg, ↓reduceIte]
        cases GasMeter.charge meter (accountAccessCost fork (AccessKind.of dg accessed)) with
        | error e => exact .refl _
        | ok m =>
          simp only
          cases ((state.recordAccountRead target).recordAccountRead dg).getCode
            (((state.recordAccountRead target).recordAccountRead dg).getAccount dg).codeHash <;>
          exact hdg
      · simp only [hg, ↓reduceIte]
        cases ((state.recordAccountRead target).recordAccountRead dg).getCode
          (((state.recordAccountRead target).recordAccountRead dg).getAccount dg).codeHash <;>
        exact hdg

/-- The end of the preparation of a call with its reads in the sets agrees on agreeing states. -/
private theorem callRest_framesAgree {block : BlockState}
    -- The code set holds the code hash in `block` of each account in the account set.
    (covers : CoversBlock block account code)
    -- The message and its recipient `target`.
    {message : Message fork} {target : Address}
    -- The substate, the accessed addresses and a refund.
    {substate : Substate} {accessed : Std.ExtTreeSet Address} {refund : Nat}
    -- Two states `state` and `other`.
    {state other : TransactionState}
    -- The states `state` and `other` agree on the three sets.
    (hagree : AgreesOn account slot code state other)
    -- Each account of `state` has no code, a written code, or its code hash in `block`.
    (horigin : CodeOrigin fork block state)
    -- A meter that both runs start from.
    (meter : Meter)
    -- Every read recorded by the state that the first run ends with is in the sets.
    (hreads : ReadsIn account slot (outState FirstFrame.state
      (callRest message target substate accessed refund state meter))) :
    -- The runs on both states are the same up to their states, which agree on the sets.
    FramesAgree account slot code
      (callRest message target substate accessed refund state meter)
      (callRest message target substate accessed refund other meter) := by
  have hrecord := hagree.recordAccountRead target
  have horigin' : CodeOrigin fork block (state.recordAccountRead target) :=
    horigin.of_readsMore (.recordAccountRead _ _)
  have hin : ReadsIn account slot (state.recordAccountRead target) :=
    ReadsIn.of_readsLe (readsLe_callRest state meter) hreads
  have ht : account target := hin.account
    _ (mem_recordAccountRead _ _)
  unfold callRest TransactionState.getAccountCode at hreads ⊢
  simp only [bind, Except.bind, Except.mapError, pure, Except.pure] at hreads ⊢
  rw [getCode_getAccount_eq covers hrecord horigin' ht]
  cases hc : (state.recordAccountRead target).getCode
    ((state.recordAccountRead target).getAccount target).codeHash with
  | error e => exact ⟨rfl, hrecord⟩
  | ok cd =>
    rw [hc] at hreads
    simp only at hreads ⊢
    cases hd : (if fork ≥ .pectra ∧ !isProtocolVerifier fork target then
      delegatedAddress fork (firstFrameCode fork message.txEnv.frame.isSome target cd)
      else none) with
    | none => exact ⟨rfl, hrecord⟩
    | some dg =>
      rw [hd] at hreads
      simp only at hreads ⊢
      have hrecord2 := hrecord.recordAccountRead dg
      have horigin2 :
          CodeOrigin fork block ((state.recordAccountRead target).recordAccountRead dg) :=
        horigin'.of_readsMore (.recordAccountRead _ _)
      by_cases hg : fork ≥ .glamsterdam
      · simp only [hg, ↓reduceIte] at hreads ⊢
        cases hm : GasMeter.charge meter (accountAccessCost fork (AccessKind.of dg accessed)) with
        | error e => exact ⟨rfl, hrecord⟩
        | ok m =>
          rw [hm] at hreads
          simp only at hreads ⊢
          have hin2 : ∀ a,
              a ∈ ((state.recordAccountRead target).recordAccountRead dg).accountReads →
                account a := fun a ha => by
            refine hreads.account _ ?_
            cases ((state.recordAccountRead target).recordAccountRead dg).getCode
              (((state.recordAccountRead target).recordAccountRead dg).getAccount dg).codeHash <;>
            exact ha
          have hdg : account dg := hin2 _ (mem_recordAccountRead _ _)
          rw [getCode_getAccount_eq covers hrecord2 horigin2 hdg]
          cases ((state.recordAccountRead target).recordAccountRead dg).getCode
            (((state.recordAccountRead target).recordAccountRead dg).getAccount dg).codeHash <;>
          exact ⟨rfl, hrecord2⟩
      · simp only [hg, ↓reduceIte] at hreads ⊢
        have hin2 : ∀ a,
            a ∈ ((state.recordAccountRead target).recordAccountRead dg).accountReads →
              account a := fun a ha => by
          refine hreads.account _ ?_
          cases ((state.recordAccountRead target).recordAccountRead dg).getCode
            (((state.recordAccountRead target).recordAccountRead dg).getAccount dg).codeHash <;>
          exact ha
        have hdg : account dg := hin2 _ (mem_recordAccountRead _ _)
        rw [getCode_getAccount_eq covers hrecord2 horigin2 hdg]
        cases ((state.recordAccountRead target).recordAccountRead dg).getCode
          (((state.recordAccountRead target).recordAccountRead dg).getAccount dg).codeHash <;>
        exact ⟨rfl, hrecord2⟩

/-- The preparation of a call after its authorizations keeps every read, with its recipient. -/
private theorem readsLe_callFrame {message : Message fork} {target : Address}
    {substate : Substate} (done : Delegations Meter) :
    (done.state.recordAccountRead target).ReadsLe
      (outState FirstFrame.state (callFrame message target substate done)) := by
  unfold callFrame
  by_cases hv : message.value = 0
  · simp only [hv, ne_eq, not_true_eq_false, ↓reduceIte, false_and, and_false, pure,
      Except.pure, bind, Except.bind]
    exact readsLe_callRest _ _
  · simp only [hv, ne_eq, not_false_eq_true, ↓reduceIte, true_and, bind, Except.bind, pure,
      Except.pure, Except.mapError]
    split
    · cases GasMeter.chargeState (GasMeter.commit done.meter) GasCosts.NEW_ACCOUNT_STATE_GAS with
      | error e => exact .refl _
      | ok m => exact (readsLe_recordAccountRead _ _).trans (readsLe_callRest _ _)
    · exact (readsLe_recordAccountRead _ _).trans (readsLe_callRest _ _)

/-- A preparation of the first frame that stops keeps every read in the state that it stops with.

A creation stops after its read of the new address.

A call stops in its authorizations, or after them and its reads. -/
theorem readsLe_prepareFirstFrame_error {chainId : Nat} {message : Message fork}
    {state : TransactionState} {substate : Substate} {auths : List Authorization}
    {paid : Std.ExtTreeSet Address} {e : EvmError} {read : TransactionState}
    (h : prepareFirstFrame (Meter := Meter) chainId message state substate auths paid =
      .error (e, read)) :
    state.ReadsLe read := by
  cases htarget : message.target with
  | none =>
    have hr := readsLe_recordAccountRead state message.currentTarget
    unfold prepareFirstFrame at h
    rw [htarget] at h
    dsimp only at h
    split at h
    · split at h
      · rcases Base.bind_eq_error h with h | ⟨_, -, h⟩
        · obtain ⟨_, -, h⟩ := Base.mapError_eq_error h
          cases h
          exact hr
        · cases h
      · cases h
    · cases h
      exact hr
  | some target =>
    rw [prepareFirstFrame_call htarget] at h
    have hauth := readsLe_foldlM_applyAuthorization (Meter := Meter) (fork := fork)
      (chainId := chainId) auths
      ⟨state, substate.accessedAddresses, 0, GasMeter.start message.gas message.reservoir, paid, ∅⟩
    unfold applyAuthorizations at h
    rcases Base.bind_eq_error h with h | ⟨done, hdone, h⟩
    · rw [h] at hauth
      exact hauth
    · rw [hdone] at hauth
      have hrest := readsLe_callFrame (message := message) (target := target)
        (substate := substate) done
      rw [h] at hrest
      exact hauth.trans ((readsLe_recordAccountRead _ _).trans hrest)

/-- The preparation of a call after its authorizations agrees on agreeing states. -/
private theorem callFrame_framesAgree {block : BlockState}
    -- The code set holds the code hash in `block` of each account in the account set.
    (covers : CoversBlock block account code)
    -- The message and its recipient `target`.
    {message : Message fork}
    {target : Address}
    -- The substate, the delegations `done` after the authorizations, and another state `other`.
    {substate : Substate} {done : Delegations Meter}
    {other : TransactionState}
    -- The state of `done` agrees with `other` on the three sets.
    (hagree : AgreesOn account slot code done.state other)
    -- Each account of that state has no code, a written code, or its code hash in `block`.
    (horigin : CodeOrigin fork block done.state)
    -- Every read recorded by the state that the first run ends with is in the sets.
    (hreads : ReadsIn account slot (outState FirstFrame.state
      (callFrame message target substate done))) :
    -- The runs on both states are the same up to their states, which agree on the sets.
    FramesAgree account slot code (callFrame message target substate done)
      (callFrame message target substate { done with state := other }) := by
  have ht : account target :=
    (ReadsIn.of_readsLe (readsLe_callFrame done) hreads).account _ (mem_recordAccountRead _ _)
  have hrecord := hagree.recordAccountRead target
  have horigin' : CodeOrigin fork block (done.state.recordAccountRead target) :=
    horigin.of_readsMore (.recordAccountRead _ _)
  unfold callFrame at hreads ⊢
  by_cases hv : message.value = 0
  · simp only [hv, ne_eq, not_true_eq_false, ↓reduceIte, false_and, and_false, pure,
      Except.pure, bind, Except.bind] at hreads ⊢
    exact callRest_framesAgree covers hagree horigin _ hreads
  · simp only [hv, ne_eq, not_false_eq_true, ↓reduceIte, true_and, bind, Except.bind, pure,
      Except.pure, Except.mapError] at hreads ⊢
    rw [hrecord.isAccountAlive_eq (.inr ht)]
    split
    · rename_i hcond
      simp only [hcond] at hreads
      cases hc : GasMeter.chargeState (GasMeter.commit done.meter)
        GasCosts.NEW_ACCOUNT_STATE_GAS with
      | error e => exact ⟨rfl, hrecord⟩
      | ok m =>
        rw [hc] at hreads
        exact callRest_framesAgree covers hrecord horigin' m hreads
    · rename_i hcond
      simp only [hcond, ↓reduceIte] at hreads
      exact callRest_framesAgree covers hrecord horigin' _ hreads

/-- A preparation with its reads in the sets gives the same result on an agreeing state. -/
private theorem prepareFirstFrame_framesAgree {block : BlockState}
    -- The code set holds the code hash in `block` of each account in the account set.
    (covers : CoversBlock block account code)
    -- The chain, the message, and the states `state` and `other`.
    {chainId : Nat} {message : Message fork} {state other : TransactionState}
    -- The substate, the authorizations and the addresses whose writes are already paid.
    {substate : Substate} {auths : List Authorization} {paid : Std.ExtTreeSet Address}
    -- The states `state` and `other` agree on the three sets.
    (hagree : AgreesOn account slot code state other)
    -- The block state of `state` is `block`.
    (hblockState : state.blockState = block)
    -- Each account of `state` has no code, a written code, or its code hash in `block`.
    (horigin : CodeOrigin fork block state)
    -- Every read recorded by the state that the first preparation ends with is in the sets.
    (hreads : ReadsIn account slot (outState FirstFrame.state
      (prepareFirstFrame (Meter := Meter) chainId message state substate auths paid))) :
    -- The preparations on both states are the same up to their states, which agree on the sets.
    FramesAgree (Meter := Meter) account slot code
      (prepareFirstFrame chainId message state substate auths paid)
      (prepareFirstFrame chainId message other substate auths paid) := by
  cases htarget : message.target with
  | none =>
    unfold prepareFirstFrame at hreads ⊢
    rw [htarget] at hreads ⊢
    simp only [bind, Except.bind, Except.mapError, pure, Except.pure, throw, throwThe,
      MonadExceptOf.throw] at hreads ⊢
    have hrecord := hagree.recordAccountRead message.currentTarget
    generalize GasMeter.chargeState (GasMeter.start (Meter := Meter) message.gas message.reservoir)
      GasCosts.NEW_ACCOUNT_STATE_GAS = charged at hreads ⊢
    -- A creation reads its address before it checks that a contract may be deployed there.
    have ha : account message.currentTarget := by
      refine hreads.account _ ?_
      by_cases hd : (state.recordAccountRead message.currentTarget).accountDeployable
        message.currentTarget = true <;>
      by_cases hg : fork ≥ .glamsterdam ∧ (state.recordAccountRead
        message.currentTarget).getPreStateAccount message.currentTarget = EMPTY_ACCOUNT <;>
      cases charged <;> simp only [hd, hg, ↓reduceIte, outState, FirstFrame.ofMeter] <;>
      exact mem_recordAccountRead _ _
    have hdeploy : (other.recordAccountRead message.currentTarget).accountDeployable
        message.currentTarget = (state.recordAccountRead message.currentTarget).accountDeployable
        message.currentTarget :=
      hrecord.accountDeployable_eq (.inr ha)
    rw [hdeploy, hrecord.getPreStateAccount_eq ha]
    by_cases hd : (state.recordAccountRead message.currentTarget).accountDeployable
      message.currentTarget = true <;>
    by_cases hg : fork ≥ .glamsterdam ∧ (state.recordAccountRead
      message.currentTarget).getPreStateAccount message.currentTarget = EMPTY_ACCOUNT <;>
    cases charged <;> simp only [hd, hg, ↓reduceIte] <;>
    exact ⟨rfl, hrecord⟩
  | some target =>
    rw [prepareFirstFrame_call htarget] at hreads ⊢
    rw [prepareFirstFrame_call htarget]
    unfold applyAuthorizations at hreads ⊢
    have hfold := foldlM_applyAuthorization_agrees (fork := fork) (chainId := chainId) covers auths
      (⟨state, substate.accessedAddresses, 0, GasMeter.start message.gas message.reservoir, paid,
        ∅⟩ : Delegations Meter) other hagree hblockState horigin
    dsimp only at hfold
    cases hf : List.foldlM (applyAuthorization fork chainId)
      (⟨state, substate.accessedAddresses, 0, GasMeter.start message.gas message.reservoir, paid,
        ∅⟩ : Delegations Meter) auths with
    | error er =>
      obtain ⟨e, read⟩ := er
      rw [hf] at hreads hfold
      have hfold := hfold hreads
      cases hf2 : List.foldlM (applyAuthorization fork chainId)
        (⟨other, substate.accessedAddresses, 0, GasMeter.start message.gas message.reservoir, paid,
          ∅⟩ : Delegations Meter) auths with
      | error er' =>
        rw [hf2] at hfold
        exact hfold
      | ok _ =>
        rw [hf2] at hfold
        exact hfold.elim
    | ok done =>
      rw [hf] at hreads hfold
      have hk : KeepsCodeOrigin fork state done.state := keepsCodeOrigin_applyAuthorizations hf
      have hfold := hfold (ReadsIn.of_readsLe
        ((readsLe_recordAccountRead _ target).trans (readsLe_callFrame done)) hreads)
      cases hf2 : List.foldlM (applyAuthorization fork chainId)
        (⟨other, substate.accessedAddresses, 0, GasMeter.start message.gas message.reservoir, paid,
          ∅⟩ : Delegations Meter) auths with
      | error _ =>
        rw [hf2] at hfold
        exact hfold.elim
      | ok done' =>
        rw [hf2] at hfold
        obtain ⟨hsame, hagree'⟩ := hfold
        show FramesAgree account slot code (callFrame message target substate done)
          (callFrame message target substate done')
        rw [hsame]
        exact callFrame_framesAgree covers hagree' (horigin.of_keepsCodeOrigin hk) hreads

/-! ## The address and the output of a frame -/

/-- The output of a frame with another state differs from the output only in its state. -/
private theorem ofFrame_withState (evm : Evm fork Meter) (state : TransactionState)
    (refund : Nat) (touched : Std.ExtTreeSet Address) :
    CallOutput.ofFrame { evm with state } refund touched =
      { CallOutput.ofFrame evm refund touched with
        state := (CallOutput.ofFrame { evm with state } refund touched).state } := by
  unfold CallOutput.ofFrame
  dsimp only
  split <;> rfl

/-- The output of a frame has the reads of the frame. -/
private theorem readsIn_ofFrame {evm : Evm fork Meter} {refund : Nat}
    {touched : Std.ExtTreeSet Address}
    (h : ReadsIn account slot (CallOutput.ofFrame evm refund touched).state) :
    ReadsIn account slot evm.state := by
  rw [state_ofFrame] at h
  split at h
  · exact h
  · exact ReadsIn.of_readsLe (readsLe_writePendingCode _) h

/-- Two frames with agreeing states give outputs with agreeing states.

Each account with a pending code hash must be in the first set from Hegotá. -/
private theorem agreesOn_ofFrame {evm : Evm fork Meter} {state : TransactionState}
    {refund : Nat} {touched touched' : Std.ExtTreeSet Address}
    (hagree : AgreesOn account slot code evm.state state)
    (hpending : .hegota ≤ fork → ∀ address ∈ evm.state.pendingCode, account address) :
    AgreesOn account slot code (CallOutput.ofFrame evm refund touched).state
      (CallOutput.ofFrame { evm with state } refund touched').state := by
  rw [state_ofFrame, state_ofFrame]
  dsimp only
  split
  · exact hagree
  · exact hagree.writePendingCode fork fun hf a ha => .inr (hpending hf a ha)

end Helpers

/-! ## The pending code hashes

From Hegotá, SETSELFDELEGATE records a pending code hash for the account of its frame.

The end of the message adopts each one, so each such account must be in the sets.

That account was read when its frame started. -/

section Pending

/-- The preparation of the first frame keeps the invariant. -/
private theorem pendingRead_prepareFirstFrame {chainId : Nat} {message : Message fork}
    {state : TransactionState} {substate : Substate} {auths : List Authorization}
    {paid : Std.ExtTreeSet Address} {first : FirstFrame fork Meter}
    (h : prepareFirstFrame chainId message state substate auths paid = .ok first)
    (hp : PendingRead state) : PendingRead first.state :=
  PendingRead.of_readsLe
    (rel_prepareFirstFrame (R := TransactionState.ReadsLe) .refl (fun hab hbc => hab.trans hbc)
      readsLe_recordAccountRead readsLe_modifyState readsLe_setCode h)
    (pendingCode_prepareFirstFrame h) hp

end Pending

/-! ## The first frame -/

/-- A preparation that ends with its reads in the sets gives the same frame on an agreeing state. -/
theorem prepareFirstFrame_agrees {block : BlockState} {account : Address → Prop}
    -- The sets of slots and code hashes.
    {slot : Address → Bytes32 → Prop} {code : Hash32 → Prop}
    -- The code set holds the code hash in `block` of each account in the account set.
    (covers : CoversBlock block account code)
    -- The chain, the message, and the states `state` and `other`.
    {chainId : Nat} {message : Message fork} {state other : TransactionState}
    -- The substate, the authorizations and the addresses whose writes are already paid.
    {substate : Substate} {auths : List Authorization} {paid : Std.ExtTreeSet Address}
    -- The states `state` and `other` agree on the three sets.
    (hagree : AgreesOn account slot code state other)
    -- The block state of `state` is `block`.
    (hblockState : state.blockState = block)
    -- Each account of `state` has no code, a written code, or its code hash in `block`.
    (horigin : CodeOrigin fork block state)
    -- A first frame.
    {first : FirstFrame fork Meter}
    -- The preparation on `state` succeeds with `first`.
    (h : prepareFirstFrame chainId message state substate auths paid = .ok first)
    -- Every read that the state of `first` records is in the sets.
    (hreads : ReadsIn account slot first.state) :
    -- The preparation on `other` succeeds with a frame `first'`.
    ∃ first', prepareFirstFrame chainId message other substate auths paid = .ok first' ∧
      -- The frame `first'` is `first` with the state of `first'`.
      first' = { first with state := first'.state } ∧
      -- The states of the two frames agree on the sets.
      AgreesOn account slot code first.state first'.state := by
  have hfa := prepareFirstFrame_framesAgree covers (chainId := chainId) (message := message)
    (substate := substate) (auths := auths) (paid := paid) hagree hblockState horigin
    (by rw [h]; exact hreads)
  rw [h] at hfa
  cases h2 : prepareFirstFrame (Meter := Meter) chainId message other substate auths paid with
  | error _ =>
    rw [h2] at hfa
    exact hfa.elim
  | ok first' =>
    rw [h2] at hfa
    exact ⟨first', rfl, hfa⟩

/-- A preparation that stops with its reads in the sets stops alike on an agreeing state. -/
theorem prepareFirstFrame_agrees_error {block : BlockState}
    -- The sets of accounts, slots and code hashes.
    {account : Address → Prop} {slot : Address → Bytes32 → Prop} {code : Hash32 → Prop}
    -- The code set holds the code hash in `block` of each account in the account set.
    (covers : CoversBlock block account code)
    -- The chain, the message, and the states `state` and `other`.
    {chainId : Nat} {message : Message fork} {state other : TransactionState}
    -- The substate, the authorizations and the addresses whose writes are already paid.
    {substate : Substate} {auths : List Authorization} {paid : Std.ExtTreeSet Address}
    -- The states `state` and `other` agree on the three sets.
    (hagree : AgreesOn account slot code state other)
    -- The block state of `state` is `block`.
    (hblockState : state.blockState = block)
    -- Each account of `state` has no code, a written code, or its code hash in `block`.
    (horigin : CodeOrigin fork block state)
    -- An error and a state.
    {e : EvmError} {read : TransactionState}
    -- The preparation on `state` stops with the error `e` and the state `read`.
    (h : prepareFirstFrame (Meter := Meter) chainId message state substate auths paid =
      .error (e, read))
    -- Every read that `read` records is in the sets.
    (hreads : ReadsIn account slot read) :
    -- The preparation on `other` stops with the same error and a state `read'`.
    ∃ read', prepareFirstFrame (Meter := Meter) chainId message other substate auths paid =
        .error (e, read') ∧
      -- The states `read` and `read'` agree on the sets.
      AgreesOn account slot code read read' := by
  have hfa := prepareFirstFrame_framesAgree covers (chainId := chainId) (message := message)
    (substate := substate) (auths := auths) (paid := paid) hagree hblockState horigin
    (by rw [h]; exact hreads)
  rw [h] at hfa
  cases h2 : prepareFirstFrame (Meter := Meter) chainId message other substate auths paid with
  | error er =>
    obtain ⟨e', read'⟩ := er
    rw [h2] at hfa
    obtain ⟨rfl, hread⟩ := hfa
    exact ⟨read', rfl, hread⟩
  | ok _ =>
    rw [h2] at hfa
    exact hfa.elim

/-! ## The message

The run of a message depends only on what it records, so the two outputs agree. -/

/-- A message of a transaction with its reads in the sets gives the same output on agreeing states.

The two outputs differ only in their states, which agree.

In a frame transaction, the sets must hold what APPROVE reads. -/
theorem processMessageCall_agrees [LawfulGasMeter Meter] {block : BlockState}
    -- The sets of accounts, slots and code hashes.
    {account : Address → Prop} {slot : Address → Bytes32 → Prop} {code : Hash32 → Prop}
    -- The code set holds the code hash in `block` of each account in the account set.
    (covers : CoversBlock block account code)
    -- The chain, the message, and the states `state` and `other`.
    {chainId : Nat} {message : Message fork} {state other : TransactionState}
    -- The substate, the authorizations and the addresses whose writes are already paid.
    {substate : Substate} {auths : List Authorization} {paid : Std.ExtTreeSet Address}
    -- The states `state` and `other` agree on the three sets.
    (hagree : AgreesOn account slot code state other)
    -- The block state of `state` is `block`.
    (hblockState : state.blockState = block)
    -- Each account of `state` has no code, a written code, or its code hash in `block`.
    (horigin : CodeOrigin fork block state)
    -- From Hegotá, the message adopts each pending code hash, so its account must be read.
    (hpending : .hegota ≤ fork → ∀ address ∈ state.pendingCode, address ∈ state.accountReads)
    -- A call runs at its recipient: a target of the message is its current target.
    (recipient : ∀ target, message.target = some target → target = message.currentTarget)
    -- In a frame transaction, the sets must hold the sender that APPROVE reads.
    (hframe : FrameReadsIn account message.txEnv)
    {output : CallOutput}
    -- The message call on `state` succeeds with `output`.
    (h : processMessageCall (Meter := Meter) chainId message state substate auths paid =
      .ok output)
    -- Every read that the state of `output` records is in the sets.
    (hreads : ReadsIn account slot output.state) :
    -- The message call on `other` succeeds with an output `output'`.
    ∃ output', processMessageCall (Meter := Meter) chainId message other substate auths paid =
        .ok output' ∧
      -- The output `output'` is `output` with the state of `output'`.
      output' = { output with state := output'.state } ∧
      -- The states of the two outputs agree on the sets.
      AgreesOn account slot code output.state output'.state := by
  rw [processMessageCall_unfold] at h ⊢
  rcases hprep : prepareFirstFrame (Meter := Meter) chainId message state substate auths paid
    with ⟨e, read⟩ | first
  · rw [hprep] at h
    dsimp only at h
    split at h
    · cases h
    · rename_i halts
      cases h
      -- A preparation that halts returns its state so far, and both runs halt with the same error.
      obtain ⟨read', h2, hread⟩ := prepareFirstFrame_agrees_error covers hagree hblockState horigin
        hprep ⟨hreads.account, hreads.slot⟩
      rw [h2]
      dsimp only
      simp only [halts, Bool.false_eq_true, ↓reduceIte]
      exact ⟨_, rfl, rfl, hagree.withReadsOf hread.tracker⟩
  · rw [hprep] at h
    dsimp only at h
    have horigin1 := horigin.of_keepsCodeOrigin (keepsCodeOrigin_prepareFirstFrame hprep)
    -- The first frame keeps the transaction of the message.
    have hframe1 : FrameReadsIn account first.message.txEnv := by
      rw [txEnv_prepareFirstFrame hprep]
      exact hframe
    have hcurrent : first.message.currentTarget ∈ first.state.accountReads := by
      rw [(substate_prepareFirstFrame hprep).2.2.2]
      exact currentRead_prepareFirstFrame recipient hprep
    split at h
    · rename_i htarget
      obtain ⟨⟨evm, used⟩, hrun, h⟩ := bind_ok_iff.mp h
      cases h
      replace hreads := readsIn_ofFrame hreads
      -- Each account with a pending code hash at the end was read.
      have hpend : .hegota ≤ fork → ∀ a ∈ evm.state.pendingCode, account a := fun hf a ha =>
        hreads.account a (((processMessage_pendingRead _).2 _ _ _ _ _ rfl _ hrun).2 hcurrent
          (pendingRead_prepareFirstFrame hprep (hpending hf)) a ha)
      obtain ⟨first', h2, hsame, hfirst⟩ := prepareFirstFrame_agrees covers hagree hblockState
        horigin hprep (ReadsIn.of_readsLe (readsLe_processCreateMessage hrun) hreads)
      obtain ⟨⟨evm', used'⟩, hrun', hrest, hstate⟩ := processCreateMessage_agrees covers hframe1
        hfirst horigin1 hcurrent hrun hreads
      dsimp only at hrest hstate hreads
      rw [h2]
      dsimp only
      rw [hsame]
      dsimp only
      rw [hrun']
      dsimp only [bind, Except.bind, pure, Except.pure]
      generalize evm'.state = s' at hrest hstate
      subst hrest
      exact ⟨_, rfl, ofFrame_withState _ _ _ _, agreesOn_ofFrame hstate hpend⟩
    · rename_i target htarget
      obtain ⟨⟨evm, used⟩, hrun, h⟩ := bind_ok_iff.mp h
      cases h
      replace hreads := readsIn_ofFrame hreads
      -- Each account with a pending code hash at the end was read.
      have hpend : .hegota ≤ fork → ∀ a ∈ evm.state.pendingCode, account a := fun hf a ha =>
        hreads.account a (((processMessage_pendingRead _).1 _ _ _ _ _ rfl _ hrun).2 hcurrent
          (pendingRead_prepareFirstFrame hprep (hpending hf)) a ha)
      have hle := readsLe_processMessage hrun
      obtain ⟨first', h2, hsame,
        hfirst⟩ := prepareFirstFrame_agrees covers hagree hblockState horigin
        hprep (ReadsIn.of_readsLe hle hreads)
      obtain ⟨⟨evm', used'⟩, hrun', hrest, hstate⟩ := processMessage_agrees covers hframe1
        hfirst horigin1 hcurrent hrun hreads
      dsimp only at hrest hstate hreads hle
      have ht : account target := by
        refine hreads.account _ (hle.accountReads _ ?_)
        rw [recipient target htarget, ← (substate_prepareFirstFrame hprep).2.2.2]
        exact hcurrent
      rw [h2]
      dsimp only
      rw [hsame]
      dsimp only
      rw [hrun']
      dsimp only [bind, Except.bind, pure, Except.pure]
      generalize evm'.state = s' at hrest hstate
      subst hrest
      refine ⟨_, rfl, ?_, ?_⟩
      · dsimp only
        rw [hstate.accountExistsAndIsEmpty_eq (.inr ht)]
        exact ofFrame_withState _ _ _ _
      · exact agreesOn_ofFrame hstate hpend

end EthLib.Execution.Transactions
