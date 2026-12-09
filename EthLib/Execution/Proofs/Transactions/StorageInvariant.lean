module

public import EthLib.Execution.Proofs.Evm.Call.Fresh
public import EthLib.Execution.Proofs.Transactions.NoAccount
public import EthLib.Execution.Proofs.Evm.Call.StorageInvariant
public import EthLib.Execution.Proofs.Transactions.CodeRules
public import EthLib.Execution.Proofs.Transactions.Deletion
public import EthLib.Execution.Proofs.Transactions.StorageAt

/-!
# Proofs: an invariant of the storage of a contract holds over every transaction

Take an account that holds a given code, and an invariant of its storage.

From Cancun, if each call that runs that code there keeps the invariant, so does every transaction.

A frame transaction of EIP-8141 has its own theorem.

No frame and no authorization of the transaction may output or set a code that collides with it.
-/

@[expose] public section

namespace EthLib.Execution.Transactions

open EthLib.Base
open EthLib.Execution.Evm
open EthLib.Execution.State (EMPTY_ACCOUNT EMPTY_CODE_HASH TransactionState)
open EthLib.Execution.State.TransactionState
open Cryptography.Hash.Keccak (keccak256)

variable {fork : Fork} {Meter : Type} [GasMeter Meter] {address : Address} {code : ByteArray}
  {Inv : (Bytes32 → U256) → Prop}

/-! ## The account of the contract -/

/-- A record of a read keeps the account that holds `code`. -/
theorem keepsAt_recordAccountRead (tx : TransactionState) (other : Address) :
    KeepsAt address code tx (tx.recordAccountRead other) :=
  .of_eq rfl (fun _ => rfl) rfl

/-- The deletion of another account keeps the account that holds `code`. -/
theorem keepsAt_destroyAccount {tx : TransactionState} {other : Address} (hne : address ≠ other) :
    KeepsAt address code tx (tx.destroyAccount other) :=
  .of_eq (by simp only [getAccount, destroyAccount, getAccountOptional_setAccount_of_ne _ _ hne,
      getAccountOptional_destroyStorage])
    (fun _ => rfl) (funext fun key => by rw [getStorage_destroyAccount, ite_eq_right hne])

/-! ## The steps around the message -/

/-- An authorization keeps the account that holds `code`, which refuses it.

The code that the authorization sets must not collide with `code`. -/
theorem keepsAt_applyAuthorization (hyp : CodeHyp code) {chainId : Nat}
    {done done' : Delegations Meter} {auth : Authorization}
    (h : applyAuthorization fork chainId done auth = .ok done')
    (apart : ¬Collides code (delegationCode auth)) :
    KeepsAt address code done.state done'.state := by
  intro hold
  rcases applyAuthorization_cases h with rfl | ⟨authority, -, -, ⟨-, rfl⟩ |
    ⟨haccept, paid, state, refund, hpay, hdelegate, rfl⟩⟩
  · exact ⟨hold, rfl⟩
  · exact keepsAt_recordAccountRead _ _ hold
  · -- The account at `address` holds real code, so it refuses every authorization.
    have hne : address ≠ authority := by
      rintro rfl
      rw [authorityAccepts_of_code (by rw [hold.1]; exact hold.2) hyp.size_ne hyp.not_valid]
        at haccept
      cases haccept
    obtain ⟨hstate, -, -⟩ := state_payAuthorization hpay
    rw [hstate] at hdelegate
    obtain ⟨coded, hcode, hdelegate⟩ := bind_ok_iff.mp hdelegate
    obtain ⟨bumped, hnonce, hdelegate⟩ := bind_ok_iff.mp hdelegate
    cases hdelegate
    exact ((keepsAt_recordAccountRead _ _).trans
      ((keepsAt_setCode hyp hcode hne apart).trans (keepsAt_incrementNonce hyp hnonce))) hold

/-- Authorizations that succeed keep the account that holds `code`.

No code that they set may collide with `code`. -/
theorem keepsAt_foldlM_applyAuthorization (hyp : CodeHyp code) {chainId : Nat} :
    ∀ {auths : List Authorization} {start done : Delegations Meter},
      (∀ auth ∈ auths, ¬Collides code (delegationCode auth)) →
      auths.foldlM (applyAuthorization fork chainId) start = .ok done →
      KeepsAt address code start.state done.state
  | [], _, _, _, h => by
    cases h
    exact .refl _
  | _ :: _, _, _, apart, h => by
    obtain ⟨next, hnext, h⟩ := bind_ok_iff.mp h
    exact (keepsAt_applyAuthorization hyp hnext (apart _ List.mem_cons_self)).trans
      (keepsAt_foldlM_applyAuthorization hyp (fun auth hmem => apart auth (.tail _ hmem)) h)

/-- The first frame of a message keeps the account that holds `code`.

When the account holds `code` before it, the first frame runs `code` if it runs at `address`.

A creation keeps the code address of its message.

No code that an authorization sets may collide with `code`. -/
theorem prepareFirstFrame_keepsAt (hyp : CodeHyp code) {chainId : Nat} {message : Message fork}
    {state : TransactionState} {substate : Substate} {auths : List Authorization}
    {paid : Std.ExtTreeSet Address} {first : FirstFrame fork Meter}
    -- A call runs at its recipient, as the message of a transaction and a system call do.
    (recipient : ∀ target, message.target = some target → target = message.currentTarget)
    (delegations : ∀ auth ∈ auths, ¬Collides code (delegationCode auth))
    (h : prepareFirstFrame (Meter := Meter) chainId message state substate auths paid =
      .ok first) :
    KeepsAt address code state first.state ∧
      (HoldsCode address code state → RunsCode address code first.message) ∧
      (message.target = none → first.message.codeAddress = message.codeAddress) := by
  have hcur := (substate_prepareFirstFrame h).2.2.2
  cases htarget : message.target with
  | none =>
    -- A creation runs at its new address, which holds no code.
    obtain ⟨hdep, _, -, rfl⟩ := prepareFirstFrame_create_eq_ok htarget h
    refine ⟨keepsAt_recordAccountRead _ _, fun hold hat => ?_, fun _ => rfl⟩
    rw [hcur] at hat
    subst hat
    rw [show (state.recordAccountRead message.currentTarget).accountDeployable
      message.currentTarget = state.accountDeployable message.currentTarget from rfl,
      hold.not_deployable hyp] at hdep
    cases hdep
  | some target =>
    obtain ⟨done, hdone, read0, _, c, hread, -, hc, hframe⟩ :=
      prepareFirstFrame_call_eq_ok htarget h
    have hauth : KeepsAt address code state done.state :=
      keepsAt_foldlM_applyAuthorization hyp delegations hdone
    -- After the authorizations, the first frame only records reads.
    have base : KeepsAt address code state read0 := by
      rw [hread]
      split
      · exact hauth.trans (keepsAt_recordAccountRead _ _)
      · exact hauth
    have base' : KeepsAt address code state (read0.recordAccountRead target) :=
      base.trans (keepsAt_recordAccountRead _ _)
    -- A call to `address` reads the code that the account holds.
    have hcode : first.message.currentTarget = address → HoldsCode address code state →
        target = address ∧ c = code := by
      intro hat hold
      obtain rfl : target = address := (recipient target htarget).trans (hcur.symm.trans hat)
      have hold' := (base' hold).1
      rw [hold'.1, hold'.2] at hc
      cases hc
      exact ⟨rfl, rfl⟩
    rcases hframe with ⟨-, rfl⟩ | ⟨delegate, _, _, hdel, -, -, rfl⟩
    · refine ⟨base', fun hold hat => ?_, nofun⟩
      obtain ⟨rfl, rfl⟩ := hcode hat hold
      exact ⟨rfl, by simp [FirstFrame.ofMeter, htarget]⟩
    · refine ⟨base'.trans (keepsAt_recordAccountRead _ _), fun hold hat => ?_, nofun⟩
      -- A call to `address` finds no delegate, since its code names none.
      obtain ⟨rfl, rfl⟩ := hcode hat hold
      split at hdel
      · rw [hyp.noDelegate fork] at hdel
        cases hdel
      · cases hdel

/-- The purchase of gas keeps the account that holds `code`. -/
theorem keepsAt_buyGas (hyp : CodeHyp code) {env : BlockEnvironment fork}
    {state bought : TransactionState} {sender : Address} {tx : Transaction}
    (h : buyGas env state sender tx = .ok bought) : KeepsAt address code state bought := by
  obtain ⟨mid, h1, h2⟩ := bind_ok_iff.mp h
  refine (keepsAt_incrementNonce hyp h1).trans (keepsAt_modifyState hyp (fun _ _ hd => ?_) h2)
  split at hd
  · cases hd
    rfl
  · cases hd

/-- The settlement of gas keeps the account that holds `code`.

Before Paris, it may delete an empty beneficiary, and an account with code is not empty. -/
theorem keepsAt_settleGas (hyp : CodeHyp code) {env : BlockEnvironment fork}
    {state settled : TransactionState} {sender : Address} {tx : Transaction}
    {gasLeft refundCounter gasUsed : Nat}
    (h : settleGas env state sender tx gasLeft refundCounter = .ok (settled, gasUsed)) :
    KeepsAt address code state settled := by
  have credit : ∀ {s s' : TransactionState} {other : Address} {amount : Nat},
      creditEther fork s other amount = .ok s' → KeepsAt address code s s' := by
    intro s s' other amount hc
    unfold creditEther at hc
    split at hc
    · exact keepsAt_createEther hyp hc
    · cases hc
  unfold settleGas at h
  obtain ⟨mid, h1, h⟩ := bind_ok_iff.mp h
  obtain ⟨paid, h2, h⟩ := bind_ok_iff.mp h
  cases h
  refine (credit h1).trans ?_
  unfold payBeneficiary at h2
  split at h2
  · cases h2
    intro hold
    split
    · rename_i hempty
      have hne : address ≠ env.coinbase := by
        rintro rfl
        rw [hold.not_empty hyp] at hempty
        cases hempty
      exact keepsAt_destroyAccount hne hold
    · exact ⟨hold, rfl⟩
  · exact credit h2

/-- The deletion of the marked accounts keeps every code. -/
theorem getCode_deleteMarkedAccounts {state state' : TransactionState}
    {marked : Std.ExtTreeSet Address}
    (h : deleteMarkedAccounts fork state marked = .ok state') (codeHash : Hash32) :
    state'.getCode codeHash = state.getCode codeHash :=
  deleteMarkedAccounts_rel (R := fun a b => b.getCode codeHash = a.getCode codeHash)
    (fun _ => rfl) (fun hab hbc => hbc.trans hab)
    (fun _ _ _ hmid => by
      unfold getCode
      rw [TransactionState.parent_clearAccountPreservingBalance hmid]
      dsimp only [clearAccountPreservingBalance] at hmid
      rw [codeWrites_modifyState hmid]
      rfl)
    (fun _ _ _ _ => rfl) h

/-- The deletions at the end of a transaction keep every code. -/
theorem getCode_deleteAccounts {state state' : TransactionState} {output : CallOutput}
    (h : deleteAccounts fork state output = .ok state') (codeHash : Hash32) :
    state'.getCode codeHash = state.getCode codeHash := by
  have fold : ∀ (l : List Address) (init final : TransactionState),
      l.foldlM (fun state address =>
        if fork ≥ .glamsterdam then state.clearAccountPreservingBalance fork address
        else pure (state.destroyAccount address)) init = .ok final →
      final.parent = init.parent := by
    intro l
    induction l with
    | nil =>
      intro init final h
      cases h
      rfl
    | cons address rest ih =>
      intro init final h
      obtain ⟨mid, hmid, h⟩ := bind_ok_iff.mp h
      refine (ih mid final h).trans ?_
      split at hmid
      · dsimp only [clearAccountPreservingBalance] at hmid
        exact (State.TransactionState.parent_modifyState hmid).trans rfl
      · cases hmid
        rfl
  have destroy : ∀ (touched : List Address) (tx : TransactionState),
      (touched.foldl (fun tx address =>
        if tx.accountExistsAndIsEmpty address then tx.destroyAccount address else tx)
        tx).parent = tx.parent := by
    intro touched
    induction touched with
    | nil => intro _; rfl
    | cons address rest ih =>
      intro tx
      refine (ih _).trans ?_
      dsimp only
      split <;> rfl
  have hparent : state'.parent = state.parent := by
    unfold deleteAccounts deleteMarkedAccounts at h
    obtain ⟨deleted, hdeleted, h⟩ := bind_ok_iff.mp h
    cases h
    rw [Std.ExtTreeSet.foldlM_eq_foldlM_toList] at hdeleted
    refine Eq.trans ?_ (fold _ _ _ hdeleted)
    unfold destroyTouchedEmptyAccounts
    split
    · rfl
    · exact destroy _ _
  unfold getCode
  rw [codeWrites_deleteAccounts h, hparent]

variable (address code) in
/-- While `address` holds `code`, a pending code hash there is the hash of `code`. -/
def PendingKeeps (tx : TransactionState) : Prop :=
  ∀ codeHash, tx.pendingCode[address]? = some codeHash → HoldsCode address code tx →
    codeHash = keccak256 code

/-- The write of the pending code hashes keeps the invariant and the account at `address`.

From Hegotá, a pending code hash at `address` must be the hash of `code`. -/
theorem goodAt_writePendingCode {Inv : (Bytes32 → U256) → Prop} {tx : TransactionState}
    (good : GoodAt address code Inv tx) (pending : .hegota ≤ fork → PendingKeeps address code tx) :
    GoodAt address code Inv (tx.writePendingCode fork) := by
  by_cases hfork : fork < .hegota
  · rw [writePendingCode_of_lt _ hfork]
    exact good
  · refine writePendingCode_induction (P := GoodAt address code Inv) fork good
      (fun t other codeHash hother ht => ?_) (fun t ht => ?_)
    · by_cases hat : address = other
      · subst hat
        have heq : codeHash = keccak256 code :=
          pending (Nat.le_of_not_lt hfork) _ hother good.1
        rcases adoptCode_cases t address codeHash with h | ⟨account, hacc, hne, -⟩
        · rw [h]
          exact ht
        · exfalso
          apply hne
          have := ht.1.1
          simp only [getAccount, hacc, Option.getD_some] at this
          rw [this, heq]
      · exact ht.of_keepsAt (keepsAt_adoptCode hat)
    · exact ht.of_keepsAt (.of_eq rfl (fun _ => rfl) rfl)

/-! ## The message and the transaction -/

variable [LawfulGasMeter Meter]

variable (address code) in
/-- From Hegotá, the run of the first frame of a message keeps the pending code hash at `address`.

Otherwise the write of the pending code hashes at the end would change the code at `address`. -/
def RunKeepsPending (chainId : Nat) (message : Message fork) (state : TransactionState)
    (substate : Substate) (auths : List Authorization) (paid : Std.ExtTreeSet Address) : Prop :=
  .hegota ≤ fork → ∀ first : FirstFrame fork Meter,
    prepareFirstFrame chainId message state substate auths paid = .ok first →
      (message.target ≠ none → ∀ held ended,
        processMessage fork first.message first.state first.substate first.meter held = .ok ended →
          PendingKeeps address code ended.val.state) ∧
      (message.target = none → ∀ held ended,
        processCreateMessage fork first.message first.state first.substate first.meter held =
          .ok ended → PendingKeeps address code ended.val.state)

variable (address code) in
/-- The message of a transaction or a system call outputs or sets no code that collides with `code`.

No authorization sets such a code, and no frame of its run outputs one.

From Hegotá, its run keeps the pending code hash at `address`. -/
def CallApart (chainId : Nat) (message : Message fork) (state : TransactionState)
    (substate : Substate) (auths : List Authorization) (paid : Std.ExtTreeSet Address) : Prop :=
  (∀ auth ∈ auths, ¬Collides code (delegationCode auth)) ∧
    CallAll (Meter := Meter) (FrameApart code) chainId message state
      substate auths paid ∧
    RunKeepsPending (Meter := Meter) address code chainId message state substate auths paid

variable (Meter address code) in
/-- A transaction outputs or sets no code that collides with `code`, with the gas meter `Meter`.

No authorization sets such a code, and no frame of its message outputs one.

From Hegotá, its run keeps the pending code hash at `address`. -/
def TransactionApartWith (env : BlockEnvironment fork) (block : State.BlockState)
    (included : Included) (tx : Transaction) (out : TransactionOutput) : Prop :=
  (∀ auth ∈ tx.authorizations, ¬Collides code (delegationCode auth)) ∧
    TransactionAll Meter (FrameApart code) env block included tx out ∧
    ∀ {target bought message output settled},
      TransactionRun Meter env block included tx out target bought message output settled →
      RunKeepsPending (Meter := Meter) address code env.chainId.toNat
        { message with reservoir := (allocateGas fork tx included.intrinsicGas).reservoir } bought
        (startSubstate fork env.coinbase included.sender target tx) tx.authorizations
        (paidWrites included.sender target tx)

/-- The message of a transaction keeps the invariant and the account at `address`.

Each call that runs `code` at `address` must keep them.

The message must output or set no code that collides with `code`.

The transaction must not have created the account yet, and then it does not create it.

From Hegotá, no indicator of EIP-7851 may collide with `code`.

In a frame transaction with nonce keys, `Inv` must survive the writes of keyed-nonce slots. -/
theorem goodAt_processMessageCall (hyp : CodeHyp code)
    (indicators : .hegota ≤ fork → IndicatorsApartFrom code)
    (frames : FramesKeepCode address code fork Meter Inv) {chainId : Nat}
    {message : Message fork} {state : TransactionState} {substate : Substate}
    {auths : List Authorization} {paid : Std.ExtTreeSet Address} {output : CallOutput}
    (safe : ApproveSafe address Inv message)
    -- A call runs at its recipient, as the message of a transaction and a system call do.
    (recipient : ∀ target, message.target = some target → target = message.currentTarget)
    -- A creation runs the code of no account.
    (creates : message.target = none → message.codeAddress = none)
    (h : processMessageCall (Meter := Meter) chainId message state substate auths paid =
      .ok output)
    (apart : CallApart (Meter := Meter) address code chainId message state substate auths paid)
    (good : GoodAt address code Inv state) (fresh : address ∉ state.createdAccounts) :
    GoodAt address code Inv output.state ∧ address ∉ output.state.createdAccounts := by
  rw [processMessageCall_unfold] at h
  split at h
  · -- A halt before the first frame keeps the state, up to its reads.
    split at h
    · cases h
    · cases h
      exact ⟨good.of_keepsAt (.of_eq rfl (fun _ => rfl) rfl), fresh⟩
  · rename_i first hfirst
    obtain ⟨keeps, runs, hcodeAddress⟩ := prepareFirstFrame_keepsAt hyp recipient apart.1 hfirst
    -- No frame of the run of the first frame outputs a code that collides.
    have far := apart.2.1 first hfirst
    unfold FirstFrame.start at far
    rw [(substate_prepareFirstFrame hfirst).2.2.1] at far
    have good1 : GoodAt address code Inv first.state := good.of_keepsAt keeps
    -- The account holds code, so a message never creates it.
    have hcode1 : (first.state.getAccount address).codeHash ≠ EMPTY_CODE_HASH := by
      rw [good1.1.1]
      exact hyp.hash_ne
    have fresh1 : address ∉ first.state.createdAccounts := by
      rw [createdAccounts_prepareFirstFrame hfirst]
      exact fresh
    have runs1 := runs good.1
    -- The first frame runs in the transaction of the message.
    have safe1 : ApproveSafe address Inv first.message := by
      unfold ApproveSafe
      rw [txEnv_prepareFirstFrame hfirst]
      exact safe
    split at h
    · -- A creation goes to an address without code.
      rename_i hnone
      obtain ⟨⟨evm, _⟩, hrun, h⟩ := bind_ok_iff.mp h
      cases h
      have hne : first.message.currentTarget ≠ address := fun hat =>
        absurd ((substate_prepareFirstFrame hfirst).2.2.1.trans hnone) (runs1 hat).2
      have fr := createsFresh_processCreateMessage hrun
      rw [hnone] at far
      have good2 := goodAt_processCreateMessage hyp indicators frames safe1 hrun far
        ((hcodeAddress hnone).trans (creates hnone)) good1 hne
      refine ⟨?_, fun mem => ?_⟩
      · rw [state_ofFrame]
        split
        · exact good2
        · exact goodAt_writePendingCode good2 fun hf =>
            (apart.2.2 hf first hfirst).2 hnone _ _ hrun
      · rcases fr.fresh address (by rwa [createdAccounts_ofFrame] at mem) fresh1 with h0 | h0
        · exact hcode1 h0.2
        · exact hne h0.symm
    · rename_i t hsome
      obtain ⟨⟨evm, _⟩, hrun, h⟩ := bind_ok_iff.mp h
      cases h
      -- A call runs code only at an account that holds code.
      have fr := createsFresh_processMessage hrun fun hs =>
        .inl (codeHash_prepareFirstFrame (by rw [hsome, ← recipient t hsome]) hfirst hs)
      rw [hsome] at far
      have good2 := goodAt_processMessage hyp indicators frames safe1 hrun far good1 runs1
      refine ⟨?_, fun mem => ?_⟩
      · rw [state_ofFrame]
        split
        · exact good2
        · exact goodAt_writePendingCode good2 fun hf =>
            (apart.2.2 hf first hfirst).1 (by simp [hsome]) _ _ hrun
      · rcases fr.fresh address (by rwa [createdAccounts_ofFrame] at mem) fresh1 with h0 | h0
        · exact hcode1 h0.2
        · exact h0.elim

/-- From Cancun, a transaction keeps the invariant and the account at `address`.

Each call that runs `code` at `address` must keep them.

It runs with the gas meter `Meter`, and outputs or sets no code that collides with `code`.

From Hegotá, no indicator of EIP-7851 may collide with `code`. -/
theorem goodAt_runTransaction (hyp : CodeHyp code)
    (indicators : .hegota ≤ fork → IndicatorsApartFrom code)
    (frames : FramesKeepCode address code fork Meter Inv) (hfork : .dencun ≤ fork)
    {env : BlockEnvironment fork} {block : State.BlockState} {included : Included}
    {tx : Transaction} {out : TransactionOutput}
    (h : runTransaction Meter env block included tx = .ok out)
    (apart : TransactionApartWith Meter address code env block included tx out)
    (good : GoodAt address code Inv (.ofBlock block)) : GoodAt address code Inv out.state := by
  obtain ⟨target, bought, message, output, settled, htarget, hbought, hmessage, houtput, hsettle,
    hdelete, same⟩ := runTransaction_deletes_created hfork h
  -- The run of the message is the one that the hypothesis names.
  have far : CallApart (Meter := Meter) address code env.chainId.toNat
      { message with reservoir := (allocateGas fork tx included.intrinsicGas).reservoir } bought
      (startSubstate fork env.coinbase included.sender target tx) tx.authorizations
      (paidWrites included.sender target tx) := by
    obtain ⟨target', bought', message', output', settled', run⟩ := runTransaction_eq_ok h
    obtain rfl : target' = target := Except.ok.inj (run.1.symm.trans htarget)
    obtain rfl : bought' = bought := Except.ok.inj (run.2.1.symm.trans hbought)
    obtain rfl : message' = message := Except.ok.inj (run.2.2.1.symm.trans hmessage)
    exact ⟨apart.1, apart.2.1 run, apart.2.2 run⟩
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
  have good1 := good.of_keepsAt (keepsAt_buyGas hyp hbought)
  -- A transaction starts with no created account, and the purchase of gas creates none.
  have fresh : address ∉ bought.createdAccounts := by
    obtain ⟨mid, h1, h2⟩ := bind_ok_iff.mp hbought
    rw [createdAccounts_modifyState h2, createdAccounts_modifyState h1]
    simp [TransactionState.ofBlock]
  -- The message of a transaction that creates runs the code of no account.
  have creates : ({ message with
      reservoir := (allocateGas fork tx included.intrinsicGas).reservoir } : Message fork).target =
        none → ({ message with
          reservoir := (allocateGas fork tx included.intrinsicGas).reservoir } :
            Message fork).codeAddress = none :=
    fun hnone => codeAddress_transactionMessage (message := message) hmessage hnone
  obtain ⟨good2, fresh2⟩ :=
    goodAt_processMessageCall hyp indicators frames
      (.of_none (by show message.txEnv.frame = none; rw [txEnv_transactionMessage hmessage]))
      recipient creates houtput far good1 fresh
  have good3 : GoodAt address code Inv settled := good2.of_keepsAt (keepsAt_settleGas hyp hsettle)
  -- From Cancun, the deletions change only accounts that the transaction created.
  have hout := same address (by
    rw [Std.ExtTreeSet.mem_toList, createdAccounts_settleGas hsettle]
    exact fresh2)
  have hacc : out.state.getAccount address = settled.getAccount address := by
    simp only [getAccount, hout.1]
  obtain ⟨⟨hhash, hcode⟩, hinv⟩ := good3
  refine ⟨⟨by rw [hacc]; exact hhash, (getCode_deleteAccounts hdelete _).trans hcode⟩, ?_⟩
  rw [show out.state.getStorage address = settled.getStorage address from funext hout.2.1]
  exact hinv

variable (address code) in
/-- A transaction outputs or sets no code that collides with `code`.

It runs with the gas meter of its fork.

From Hegotá, its run keeps the pending code hash at `address`. -/
def TransactionApart (env : BlockEnvironment fork) (block : State.BlockState)
    (included : Included) (tx : Transaction) (out : TransactionOutput) : Prop :=
  (fork < .glamsterdam → TransactionApartWith Nat address code env block included tx out) ∧
    (.glamsterdam ≤ fork →
      TransactionApartWith StateGasMeter address code env block included tx out)

/-- From Cancun, a transaction keeps the invariant and the account at `address`.

Each call that runs `code` at `address` must keep them, with the gas meter of the fork.

The transaction must output or set no code that collides with `code`.

From Hegotá, no indicator of EIP-7851 may collide with `code`. -/
theorem goodAt_processTransaction (hyp : CodeHyp code)
    (indicators : .hegota ≤ fork → IndicatorsApartFrom code)
    (hfork : .dencun ≤ fork)
    (frames : fork < .glamsterdam → FramesKeepCode address code fork Nat Inv)
    (framesState : .glamsterdam ≤ fork → FramesKeepCode address code fork StateGasMeter Inv)
    {env : BlockEnvironment fork} {block : State.BlockState} {included : Included}
    {tx : Transaction} {out : TransactionOutput}
    (h : processTransaction env block included tx = .ok out)
    (apart : TransactionApart address code env block included tx out)
    (good : GoodAt address code Inv (.ofBlock block)) : GoodAt address code Inv out.state := by
  by_cases hglam : .glamsterdam ≤ fork
  · rw [processTransaction_of_glamsterdam hglam ] at h
    exact goodAt_runTransaction hyp indicators (framesState hglam) hfork h (apart.2 hglam) good
  · rw [processTransaction_of_lt_glamsterdam (Nat.lt_of_not_le hglam)] at h
    exact goodAt_runTransaction hyp indicators (frames (Nat.lt_of_not_le hglam)) hfork h
      (apart.1 (Nat.lt_of_not_le hglam)) good

end EthLib.Execution.Transactions
