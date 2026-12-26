module

public import EthLib.Execution.Proofs.Evm.Call.Fresh
public import EthLib.Execution.Proofs.Evm.Call.StorageInvariant
public import EthLib.Execution.Proofs.Transactions.CodeRules
public import EthLib.Execution.Proofs.Transactions.Deletion
public import EthLib.Execution.Proofs.Transactions.StorageAt

/-!
# Proofs: an invariant of the storage of a contract holds over every transaction

Take an account that holds a given code, and an invariant of its storage.

From Cancun, if each call that runs that code there keeps the invariant, so does every transaction.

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

/-- The first frame of a message keeps the account that holds `code`. -/
theorem prepareFirstFrame_keepsAt
    -- The code has a hash other than that of the empty code, and names no delegate.
    (hyp : CodeHyp code)
    -- Take the chain, the message, the state, the substate, the authorizations and the first frame.
    {chainId : Nat} {message : Message fork}
    {state : TransactionState} {substate : Substate} {auths : List Authorization}
    {paid : Std.ExtTreeSet Address} {first : FirstFrame fork Meter}
    -- A call runs at its recipient, as the message of a transaction and a system call do.
    (recipient : ∀ target, message.target = some target → target = message.currentTarget)
    -- No code that an authorization sets collides with `code`.
    (delegations : ∀ auth ∈ auths, ¬Collides code (delegationCode auth))
    -- The preparation of the first frame of the message succeeds with `first`.
    (h : prepareFirstFrame (Meter := Meter) chainId message state substate auths paid =
      .ok first) :
    -- The first frame keeps the code and the storage of the account that holds `code`.
    KeepsAt address code state first.state ∧
      -- When the account holds `code` before, a first frame at `address` is a call that runs it.
      (HoldsCode address code state → RunsCode address code first.message) ∧
      -- A creation keeps the code address of its message.
      (message.target = none → first.message.codeAddress = message.codeAddress) := by
  have hcur := (substate_prepareFirstFrame h).2.2.2
  cases htarget : message.target with
  | none =>
    -- A creation runs at its new address, which holds no code.
    obtain ⟨run, rfl⟩ := prepareFirstFrame_create_steps htarget h
    have hdep := run.deployable
    refine ⟨keepsAt_recordAccountRead _ _, fun hold hat => ?_, fun _ => rfl⟩
    rw [hcur] at hat
    subst hat
    rw [show (state.recordAccountRead message.currentTarget).accountDeployable
      message.currentTarget = state.accountDeployable message.currentTarget from rfl,
      hold.not_deployable hyp] at hdep
    cases hdep
  | some target =>
    obtain ⟨run, rfl⟩ := prepareFirstFrame_call_steps htarget h
    -- Name the read of the code of the recipient, as the rest of the proof rewrites it.
    have hc := run.codeOk
    have hauth : KeepsAt address code state run.done.state :=
      keepsAt_foldlM_applyAuthorization hyp delegations run.doneOk
    -- After the authorizations, the first frame only records reads.
    have base : KeepsAt address code state run.read :=
      run.read_of (hauth.trans (keepsAt_recordAccountRead _ _)) hauth
    have base' : KeepsAt address code state (run.read.recordAccountRead target) :=
      base.trans (keepsAt_recordAccountRead _ _)
    -- A call to `address` reads the code that the account holds.
    have hcode : message.currentTarget = address → HoldsCode address code state →
        target = address ∧ run.code = code := by
      intro hat hold
      obtain rfl : target = address := (recipient target htarget).trans hat
      have hold' := (base' hold).1
      rw [hold'.1, hold'.2] at hc
      cases hc
      exact ⟨rfl, rfl⟩
    -- The frame starts from the read of its code: of the recipient, or also of the delegate.
    refine run.result_of (fun _ => ?_) fun delegate _ hdel => ?_
    · refine ⟨base', fun hold hat => ?_, nofun⟩
      obtain ⟨rfl, rfl⟩ := hcode hat hold
      exact ⟨rfl, by simp [FirstFrame.ofMeter, htarget]⟩
    · refine ⟨base'.trans (keepsAt_recordAccountRead _ _), fun hold hat => ?_, nofun⟩
      -- A call to `address` finds no delegate, since its code names none.
      obtain ⟨rfl, rfl⟩ := hcode hat hold
      rw [hyp.noDelegateAt] at hdel
      cases hdel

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
    exact keepsAt_createEther hyp (creditEther_eq_ok hc).2
  obtain ⟨mid, h1, h2, rfl⟩ := settleGas_eq_ok_iff.mp h
  refine (credit h1).trans ?_
  rcases payBeneficiary_eq_ok_iff.mp h2 with ⟨-, -, -, rfl⟩ | ⟨-, h2⟩
  · intro hold
    split
    · rename_i hempty
      have hne : address ≠ env.coinbase := by
        rintro rfl
        rw [hold.not_empty hyp] at hempty
        cases hempty
      exact keepsAt_destroyAccount hne hold
    · exact ⟨hold, rfl⟩
  · exact credit h2

/-- The deletions at the end of a transaction keep every code. -/
theorem getCode_deleteAccounts {state state' : TransactionState} {output : CallOutput}
    (h : deleteAccounts fork state output = .ok state') (codeHash : Hash32) :
    state'.getCode codeHash = state.getCode codeHash := by
  unfold getCode
  rw [codeWrites_deleteAccounts h, blockState_deleteAccounts h]

/-! ## The message and the transaction -/

variable (code) in
/-- The message of a transaction or a system call outputs or sets no code that collides with `code`.

No authorization sets such a code, and no frame of its run outputs one. -/
def CallApart (chainId : Nat) (message : Message fork) (state : TransactionState)
    (substate : Substate) (auths : List Authorization) (paid : Std.ExtTreeSet Address) : Prop :=
  (∀ auth ∈ auths, ¬Collides code (delegationCode auth)) ∧
    CallAll (Meter := Meter) (fun reached => ¬Collides code reached.output) chainId message state
      substate auths paid

variable [LawfulGasMeter Meter]

variable (Meter code) in
/-- A transaction outputs or sets no code that collides with `code`, with the gas meter `Meter`.

No authorization sets such a code, and no frame of its message outputs one. -/
def TransactionApartWith (env : BlockEnvironment fork) (block : State.BlockState)
    (included : Included) (tx : Transaction) (out : TransactionOutput) : Prop :=
  (∀ auth ∈ tx.authorizations, ¬Collides code (delegationCode auth)) ∧
    TransactionAll Meter (fun reached => ¬Collides code reached.output) env block included tx out

/-- A message keeps the invariant under a predicate on the frames it reaches. -/
theorem goodAt_processMessageCall_of_all
    -- The code has a hash other than that of the empty code, and names no delegate.
    (hyp : CodeHyp code)
    -- Each call that runs the code keeps the invariant when its frames meet the predicate.
    {P : Evm fork Meter → Prop}
    (frames : FramesKeepCodeOn address code fork Meter Inv P)
    -- The predicate excludes a collision at each frame.
    (safe : ∀ r, P r → ¬Collides code r.output)
    -- Take the chain, the message, the state, the substate, the authorizations and the output.
    {chainId : Nat}
    {message : Message fork} {state : TransactionState} {substate : Substate}
    {auths : List Authorization} {paid : Std.ExtTreeSet Address} {output : CallOutput}
    -- A call runs at its recipient, as the message of a transaction and a system call do.
    (recipient : ∀ target, message.target = some target → target = message.currentTarget)
    -- A creation runs the code of no account.
    (creates : message.target = none → message.codeAddress = none)
    -- The message call gives `output`.
    (h : processMessageCall (Meter := Meter) chainId message state substate auths paid =
      .ok output)
    -- The authorizations set no code that collides.
    (auth : ∀ a ∈ auths, ¬Collides code (delegationCode a))
    -- Each frame of the message meets the predicate.
    (all : CallAll P chainId message state substate auths paid)
    -- Before the message, the account holds `code` and its storage meets the invariant.
    (good : GoodAt address code Inv state)
    -- The transaction has not created the account at `address`.
    (fresh : address ∉ state.createdAccounts) :
    -- After the message, the account holds `code` and its storage meets the invariant.
    GoodAt address code Inv output.state ∧
      -- The account at `address` is still not created by the transaction.
      address ∉ output.state.createdAccounts := by
  rcases processMessageCall_ok_cases h with
    ⟨_, _, _, _, hs⟩ | ⟨first, hfirst, hcase⟩
  · -- A halt before the first frame keeps the state, up to its reads.
    rw [hs]
    exact ⟨good.of_keepsAt (.of_eq rfl (fun _ => rfl) rfl), fresh⟩
  obtain ⟨keeps, runs, hcodeAddress⟩ := prepareFirstFrame_keepsAt hyp recipient auth hfirst
  -- No frame of the run of the first frame outputs a code that collides.
  have far := all first hfirst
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
  rcases hcase with ⟨hnone, evm, _, hrun, hs⟩ | ⟨_, hsome, evm, _, hrun, hs⟩
  · -- A creation goes to an address without code.
    have hne : first.message.currentTarget ≠ address := fun hat =>
      absurd ((substate_prepareFirstFrame hfirst).2.2.1.trans hnone) (runs1 hat).2
    -- The first frame of a creation starts at an address with nonce 0.
    have guard : (first.state.getAccount first.message.currentTarget).nonce ≠
        State.MAX_NONCE := by
      rw [prepareFirstFrame_create_nonce hnone hfirst]
      decide
    have fr := createsFresh_processCreateMessage guard hrun
    rw [hnone] at far
    rw [hs, state_ofFrame]
    refine ⟨((goodAt_processMessage_induction_of_reachesAll hyp frames safe first.message.gas).2
      _ _ _ _ _ rfl _ hrun).2.2 far
      ((hcodeAddress hnone).trans (creates hnone)) good1 hne, fun mem => ?_⟩
    rcases fr.fresh address mem fresh1 with h0 | h0
    · exact hcode1 h0.2
    · exact hne h0.symm
  · have fr := createsFresh_processMessage hrun
    rw [hsome] at far
    rw [hs, state_ofFrame]
    refine ⟨((goodAt_processMessage_induction_of_reachesAll hyp frames safe first.message.gas).1
      _ _ _ _ _ rfl _ hrun).2.2.2 far good1 runs1, fun mem => ?_⟩
    rcases fr.fresh address mem fresh1 with h0 | h0
    · exact hcode1 h0.2
    · exact h0.elim

/-- The message of a transaction keeps the invariant and the account at `address`. -/
theorem goodAt_processMessageCall
    -- The code has a hash other than that of the empty code, and names no delegate.
    (hyp : CodeHyp code)
    -- Each call that runs `code` at `address` keeps the invariant and the code.
    (frames : FramesKeepCode address code fork Meter Inv)
    -- Take the chain, the message, the state, the substate, the authorizations and the output.
    {chainId : Nat}
    {message : Message fork} {state : TransactionState} {substate : Substate}
    {auths : List Authorization} {paid : Std.ExtTreeSet Address} {output : CallOutput}
    -- A call runs at its recipient, as the message of a transaction and a system call do.
    (recipient : ∀ target, message.target = some target → target = message.currentTarget)
    -- A creation runs the code of no account.
    (creates : message.target = none → message.codeAddress = none)
    -- The message call gives `output`.
    (h : processMessageCall (Meter := Meter) chainId message state substate auths paid =
      .ok output)
    -- The message outputs or sets no code that collides with `code`.
    (apart : CallApart (Meter := Meter) code chainId message state substate auths paid)
    -- Before the message, the account holds `code` and its storage meets the invariant.
    (good : GoodAt address code Inv state)
    -- The transaction has not created the account at `address`.
    (fresh : address ∉ state.createdAccounts) :
    -- After the message, the account holds `code` and its storage meets the invariant.
    GoodAt address code Inv output.state ∧
      -- The account at `address` is still not created by the transaction.
      address ∉ output.state.createdAccounts :=
  goodAt_processMessageCall_of_all hyp frames (fun _ h => h) recipient creates h
    apart.1 apart.2 good fresh

/-- A transaction keeps the invariant under a predicate on the frames it reaches. -/
theorem goodAt_runTransaction_of_all
    -- The code has a hash other than that of the empty code and names no delegate.
    (hyp : CodeHyp code)
    -- Calls that run this code keep the invariant when their frames meet the predicate.
    {P : Evm fork Meter → Prop}
    (frames : FramesKeepCodeOn address code fork Meter Inv P)
    -- The predicate excludes a collision at each frame.
    (safe : ∀ r, P r → ¬Collides code r.output)
    -- From Cancun, the transaction deletes only accounts it created.
    (hfork : .dencun ≤ fork)
    -- The environment, block, inclusion, transaction and output.
    {env : BlockEnvironment fork} {block : State.BlockState} {included : Included}
    {tx : Transaction} {out : TransactionOutput}
    -- The transaction succeeds.
    (h : runTransaction Meter env block included tx = .ok out)
    -- The authorizations set no code that collides.
    (auth : ∀ a ∈ tx.authorizations, ¬Collides code (delegationCode a))
    -- All its frames meet the predicate.
    (all : TransactionAll Meter P env block included tx out)
    -- The account has the code and meets the invariant before the transaction.
    (good : GoodAt address code Inv (.ofBlock block)) :
    -- The account still has both after the transaction.
    GoodAt address code Inv out.state := by
  obtain ⟨target, bought, message, output, settled, htarget, hbought, hmessage, houtput, hsettle,
    hdelete, same⟩ := runTransaction_deletes_created hfork h
  let msg := { message with reservoir := (allocateGas fork tx included.intrinsicGas).reservoir }
  -- The run of the message is the one that the hypothesis names.
  have far : CallAll P env.chainId.toNat
      msg bought
      (startSubstate fork env.coinbase included.sender target tx) tx.authorizations
      (paidWrites included.sender target tx) := by
    obtain ⟨target', bought', message', output', settled', run⟩ := runTransaction_eq_ok h
    obtain rfl : target' = target := Except.ok.inj (run.1.symm.trans htarget)
    obtain rfl : bought' = bought := Except.ok.inj (run.2.1.symm.trans hbought)
    obtain rfl : message' = message := Except.ok.inj (run.2.2.1.symm.trans hmessage)
    exact all run
  -- The message of a transaction runs at its recipient.
  have recipient : ∀ t, msg.target = some t → t = msg.currentTarget :=
    recipient_of_transactionMessage (message := message) htarget hmessage
  have good1 := good.of_keepsAt (keepsAt_buyGas hyp hbought)
  -- A transaction starts with no created account, and the purchase of gas creates none.
  have fresh : address ∉ bought.createdAccounts := by
    obtain ⟨mid, h1, h2⟩ := bind_ok_iff.mp hbought
    rw [createdAccounts_modifyState h2, createdAccounts_modifyState h1]
    simp [TransactionState.ofBlock]
  -- The message of a transaction that creates runs the code of no account.
  have creates : msg.target = none → msg.codeAddress = none :=
    codeAddress_transactionMessage (message := message) hmessage
  obtain ⟨good2, fresh2⟩ :=
    goodAt_processMessageCall_of_all hyp frames safe recipient creates houtput auth far good1 fresh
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

/-- From Cancun, a transaction keeps the invariant and the account at `address`.

Each call that runs `code` at `address` must keep them.

It runs with the gas meter `Meter`, and outputs or sets no code that collides with `code`. -/
theorem goodAt_runTransaction (hyp : CodeHyp code)
    (frames : FramesKeepCode address code fork Meter Inv) (hfork : .dencun ≤ fork)
    {env : BlockEnvironment fork} {block : State.BlockState} {included : Included}
    {tx : Transaction} {out : TransactionOutput}
    (h : runTransaction Meter env block included tx = .ok out)
    (apart : TransactionApartWith Meter code env block included tx out)
    (good : GoodAt address code Inv (.ofBlock block)) : GoodAt address code Inv out.state :=
  goodAt_runTransaction_of_all hyp frames (fun _ h => h) hfork h apart.1 apart.2 good

variable (code) in
/-- A transaction outputs or sets no code that collides with `code`.

It runs with the gas meter of its fork. -/
def TransactionApart (env : BlockEnvironment fork) (block : State.BlockState)
    (included : Included) (tx : Transaction) (out : TransactionOutput) : Prop :=
  (fork < .glamsterdam → TransactionApartWith Nat code env block included tx out) ∧
    (.glamsterdam ≤ fork → TransactionApartWith StateGasMeter code env block included tx out)

/-- From Cancun, a transaction keeps the invariant and the account at `address`. -/
theorem goodAt_processTransaction
    -- The code has a hash other than that of the empty code, and names no delegate.
    (hyp : CodeHyp code)
    -- The fork is Cancun or later.
    (hfork : .dencun ≤ fork)
    -- Before Glamsterdam, each call that runs `code` at `address` keeps the invariant and the code.
    (frames : fork < .glamsterdam → FramesKeepCode address code fork Nat Inv)
    -- From Glamsterdam, each such call keeps them too, with the gas meter of Glamsterdam.
    (framesState : .glamsterdam ≤ fork → FramesKeepCode address code fork StateGasMeter Inv)
    -- Take the block, what the inclusion check gives, the transaction and its output.
    {env : BlockEnvironment fork} {block : State.BlockState} {included : Included}
    {tx : Transaction} {out : TransactionOutput}
    -- The transaction runs to `out`.
    (h : processTransaction env block included tx = .ok out)
    -- The transaction outputs or sets no code that collides with `code`.
    (apart : TransactionApart code env block included tx out)
    -- Before the transaction, the account holds `code` and its storage meets the invariant.
    (good : GoodAt address code Inv (.ofBlock block)) :
    -- After the transaction, the account holds `code` and its storage meets the invariant.
    GoodAt address code Inv out.state := by
  by_cases hglam : .glamsterdam ≤ fork
  · rw [processTransaction_of_glamsterdam hglam] at h
    exact goodAt_runTransaction hyp (framesState hglam) hfork h (apart.2 hglam) good
  · rw [processTransaction_of_lt_glamsterdam (Nat.lt_of_not_le hglam)] at h
    exact goodAt_runTransaction hyp (frames (Nat.lt_of_not_le hglam)) hfork h
      (apart.1 (Nat.lt_of_not_le hglam)) good

end EthLib.Execution.Transactions
