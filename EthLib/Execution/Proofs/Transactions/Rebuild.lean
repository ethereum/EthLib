module

public import EthLib.Execution.Proofs.Transactions.Unfold
public import EthLib.Execution.Proofs.Transactions.Authorization
public import EthLib.Execution.Proofs.Transactions.Deletion
public import EthLib.Execution.Proofs.Transactions.SettlementRebuild

/-!
# Proofs: a transaction from Dencun keeps what rebuilding its block state needs

A transaction buys its gas, applies its authorizations, runs its message and settles its gas.

Each of these keeps the rebuild property of the state on its block.

Sources:

- [EIP-7702][eip7702]: an authorization sets the code of its authority, then raises its nonce.
- [EIP-6780][eip6780]: the accounts that a transaction deletes at its end are ones it created.

[eip7702]: https://eips.ethereum.org/EIPS/eip-7702#behavior
[eip6780]: https://eips.ethereum.org/EIPS/eip-6780#specification
-/

@[expose] public section

namespace EthLib.Execution.Transactions

open EthLib.Base
open EthLib.Cryptography.Hash.Keccak (keccak256)
open EthLib.Execution.Evm
open EthLib.Execution.State

variable {fork : Fork} {Meter : Type} [GasMeter Meter]

/-! ## Helpers for one delegation -/

/-- A change of an account keeps the storage writes and wipes, or deletes the empty account. -/
theorem storage_modifyState {tx tx' : TransactionState} {address : Address}
    {f : Account → Except StateError Account} (h : tx.modifyState fork address f = .ok tx') :
    (tx'.storageWrites = tx.storageWrites ∧ tx'.storageClears = tx.storageClears) ∨
      (f (tx.getAccount address) = .ok EMPTY_ACCOUNT ∧
        tx'.storageWrites = tx.storageWrites.erase address ∧
        tx'.storageClears = tx.storageClears.insert address) := by
  obtain ⟨account, hf, rfl⟩ := TransactionState.modifyState_eq_ok_iff.mp h
  split
  · rename_i hdel
    have hempty : account = EMPTY_ACCOUNT := by
      have he := TransactionState.eq_empty_of_accountExistsAndIsEmpty
        (Bool.and_eq_true_iff.mp hdel).2
      simpa [TransactionState.getAccount, TransactionState.getAccountOptional_setAccount_self]
        using he
    subst hempty
    exact .inr ⟨hf, rfl, rfl⟩
  · exact .inl ⟨rfl, rfl⟩

/-- Setting a code keeps the storage writes and wipes, or deletes the account left empty. -/
theorem storage_setCode {tx tx' : TransactionState} {address : Address}
    {code : ByteArray} (h : tx.setCode fork address code = .ok tx') :
    (tx'.storageWrites = tx.storageWrites ∧ tx'.storageClears = tx.storageClears) ∨
      ({ tx.getAccount address with codeHash := keccak256 code } = EMPTY_ACCOUNT ∧
        tx'.storageWrites = tx.storageWrites.erase address ∧
        tx'.storageClears = tx.storageClears.insert address) := by
  dsimp only [TransactionState.setCode] at h
  split at h <;>
  · rcases storage_modifyState h with hs | ⟨hf, hs⟩
    · exact .inl hs
    · exact .inr ⟨Except.ok.inj hf, hs⟩

/-- Storage writes kept, or dropped at one address, keep the writes elsewhere. -/
private theorem slot_of_ne {tx tx' : TransactionState} {address other : Address}
    (hne : other ≠ address)
    (hs : (tx'.storageWrites = tx.storageWrites ∧ tx'.storageClears = tx.storageClears) ∨
      (tx'.storageWrites = tx.storageWrites.erase address ∧
        tx'.storageClears = tx.storageClears.insert address)) (key : Bytes32) :
    tx'.storageWrites.slot other key = tx.storageWrites.slot other key := by
  rcases hs with ⟨hw, -⟩ | ⟨hw, -⟩
  · rw [hw]
  · rw [hw]
    simp only [StorageMap.slot, Std.ExtTreeMap.getElem?_erase, Std.compare_eq_iff_eq,
      Ne.symm hne, ↓reduceIte]

/-- Setting a code keeps each returned code under its hash. -/
private theorem code_setCode {tx tx' : TransactionState} {address : Address} {code : ByteArray}
    (hvalid : ∀ hash bytes, tx.getCode hash = .ok bytes → keccak256 bytes = hash)
    (h : tx.setCode fork address code = .ok tx') :
    ∀ hash bytes, tx'.getCode hash = .ok bytes → keccak256 bytes = hash := by
  intro hash bytes hread
  by_cases heq : hash = keccak256 code
  · subst heq
    by_cases hempty_hash : keccak256 code = EMPTY_CODE_HASH
    · rw [hempty_hash] at hread ⊢
      have hok : tx'.getCode EMPTY_CODE_HASH = .ok .empty := by
        simp [TransactionState.getCode]
      rw [hok, Except.ok.injEq] at hread
      subst hread
      rfl
    · have hself := TransactionState.getCode_setCode_self h hempty_hash
      rw [hself, Except.ok.injEq] at hread
      subst hread
      rfl
  · rw [TransactionState.getCode_setCode_of_ne h heq] at hread
    exact hvalid hash bytes hread

/-- A delegation of an authority with no nonce or code keeps the rebuild property.

Setting the code may delete the authority and wipe its storage, but it was plain in the block. -/
private theorem rebuildState_delegate_of_plain {block : BlockState} {tx tx' : TransactionState}
    {authority : Address} {auth : Authorization} {refund : Nat}
    (valid : RebuildState block tx) (hplain : ¬HasNonceOrCode tx authority)
    (h : delegate fork tx authority auth = .ok (tx', refund)) :
    RebuildState block tx' ∧ KeepsNonceOrCode tx tx' := by
  obtain ⟨-, hself, hother⟩ := delegate_eq_ok h
  obtain ⟨coded, hcode, h⟩ := bind_ok_iff.mp h
  obtain ⟨bumped, hnonce, h⟩ := bind_ok_iff.mp h
  simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, -⟩ := h
  -- The authority has nonce 0, so it is not at the greatest nonce, before or after the code.
  have guard : (tx.getAccount authority).nonce ≠ MAX_NONCE := by
    rw [(not_hasNonceOrCode_iff.mp hplain).1]
    decide
  have guard' : (coded.getAccount authority).nonce ≠ MAX_NONCE := by
    rw [(TransactionState.getAccount_setCode hcode).1]
    exact guard
  have hnc_self : HasNonceOrCode bumped authority := by
    left
    rw [hself]
    exact UInt64.pos_iff_ne_zero.mpr (nonce_add_one_ne_zero guard)
  have hacc : ∀ other, other ≠ authority → bumped.getAccount other = tx.getAccount other := by
    intro other hne
    simp only [TransactionState.getAccount, hother other hne]
  have hp : bumped.blockState = tx.blockState :=
    (TransactionState.blockState_incrementNonce hnonce).trans
      (TransactionState.blockState_setCode hcode)
  have hcreated : bumped.createdAccounts = tx.createdAccounts :=
    (TransactionState.createdAccounts_modifyState hnonce).trans
      (TransactionState.createdAccounts_setCode hcode)
  have hstore : (bumped.storageWrites = tx.storageWrites ∧
        bumped.storageClears = tx.storageClears) ∨
      (bumped.storageWrites = tx.storageWrites.erase authority ∧
        bumped.storageClears = tx.storageClears.insert authority) := by
    have hbump : bumped.storageWrites = coded.storageWrites ∧
        bumped.storageClears = coded.storageClears := by
      rcases storage_modifyState hnonce with hs | ⟨hf, -⟩
      · exact hs
      · have hn := congrArg Account.nonce (Except.ok.inj hf)
        simp only [EMPTY_ACCOUNT] at hn
        exact absurd hn (nonce_add_one_ne_zero guard')
    rw [hbump.1, hbump.2]
    -- From Paris, setting the code deletes an account that it leaves empty, with its storage.
    exact (storage_setCode hcode).imp id fun hs => hs.2
  -- The authority had neither a nonce nor code, so the new code and the new nonce keep both.
  refine ⟨⟨⟨hp.trans valid.blockState, ?_, ?_, ?_, ?_⟩, ?_⟩,
    (keepsNonceOrCode_setCode_of_not_hasNonceOrCode hplain hcode).trans
      (keepsNonceOrCode_incrementNonce guard' hnonce)⟩
  · intro hash bytes hread
    rw [TransactionState.getCode_modifyState hnonce] at hread
    exact code_setCode valid.code hcode hash bytes hread
  · intro other hnot
    have hne : other ≠ authority := fun heq => hnot (heq ▸ hnc_self)
    have hnot' : ¬HasNonceOrCode tx other :=
      fun hc => hnot ((HasNonceOrCode.congr (hacc other hne)).mpr hc)
    obtain ⟨hb0, hslot⟩ := valid.plain other hnot'
    refine ⟨hb0, fun key => ?_⟩
    rw [slot_of_ne hne hstore key]
    exact hslot key
  · intro other hmem
    rcases hstore with ⟨-, hc⟩ | ⟨-, hc⟩
    · exact valid.clears other (hc ▸ hmem)
    · rw [hc, Std.ExtTreeSet.mem_insert, Std.compare_eq_iff_eq] at hmem
      rcases hmem with rfl | hmem
      -- The wiped authority was plain, so it had no nonce or code in the block.
      · exact (valid.plain _ hplain).1
      · exact valid.clears other hmem
  · intro other code hn hc hv
    have hne : other ≠ authority := by
      rintro rfl
      rw [hself] at hn
      exact nonce_add_one_ne_zero guard hn
    rw [hacc other hne] at hn hc ⊢
    exact valid.delegations other code hn hc hv
  · intro other hmem
    exact valid.created other (hcreated ▸ hmem)

/-- An authority that takes an authorization and has nonce 0 has no nonce or code.

Its code reads as empty or as a delegation indicator, and no account with nonce 0 holds one. -/
private theorem not_hasNonceOrCode_of_authorityAccepts {block : BlockState}
    {tx : TransactionState} {authority : Address} {auth : Authorization}
    (valid : RebuildState block tx) (haccept : authorityAccepts tx authority auth = .ok true)
    (hn0 : (tx.getAccount authority).nonce = 0) : ¬HasNonceOrCode tx authority := by
  rintro (hn | hc)
  · exact absurd (hn0 ▸ hn) (by decide)
  unfold authorityAccepts TransactionState.getAccountCode at haccept
  cases hcode : tx.getCode (tx.getAccount authority).codeHash with
  | error e => simp [hcode, bind, Except.bind] at haccept
  | ok code =>
    simp only [hcode, bind, Except.bind, pure, Except.pure, Except.ok.injEq, Bool.and_eq_true,
      Bool.or_eq_true, decide_eq_true_eq] at haccept
    have hhash := valid.code _ code hcode
    rcases haccept.1 with hsize | hdel
    · have hempty : code = .empty := by
        obtain ⟨data⟩ := code
        simp only [ByteArray.size, Array.size_eq_zero_iff] at hsize
        subst hsize
        rfl
      subst hempty
      exact hc hhash.symm
    -- No account with nonce 0 holds a delegation.
    · exact valid.delegations authority code hn0 hc hdel hhash

/-- One authorization keeps the rebuild property, lowers no nonce and keeps each nonce or code. -/
private theorem applyAuthorization_rebuildState {block : BlockState} {chainId : Nat}
    {auth : Authorization} {done done' : Delegations Meter}
    (valid : RebuildState block done.state)
    (h : applyAuthorization fork chainId done auth = .ok done') :
    RebuildState block done'.state ∧ KeepsNonceOrCode done.state done'.state := by
  rcases applyAuthorization_cases h with rfl | ⟨authority, hscope, -, ⟨-, rfl⟩ |
    ⟨haccept, paid, state, refund, hpay, hdelegate, rfl⟩⟩
  · exact ⟨valid, .refl _⟩
  · exact ⟨valid.of_sameWrites (SameWrites.recordAccountRead _ _) rfl rfl,
      (SameWrites.recordAccountRead _ _).keepsNonceOrCode rfl⟩
  · obtain ⟨hstate, -, -⟩ := state_payAuthorization hpay
    rw [hstate] at hdelegate
    dsimp only at hdelegate ⊢
    have vrec : RebuildState block (done.state.recordAccountRead authority) :=
      valid.of_sameWrites (SameWrites.recordAccountRead _ _) rfl rfl
    have krec : KeepsNonceOrCode done.state (done.state.recordAccountRead authority) :=
      (SameWrites.recordAccountRead _ _).keepsNonceOrCode rfl
    -- The authorization sets the code of its authority and then raises its nonce, by EIP-7702.
    by_cases hn : 1 ≤ ((done.state.recordAccountRead authority).getAccount authority).nonce
    · obtain ⟨coded, hcode, h2⟩ := bind_ok_iff.mp hdelegate
      obtain ⟨bumped, hnonce, h3⟩ := bind_ok_iff.mp h2
      simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h3
      obtain ⟨rfl, -⟩ := h3
      obtain ⟨v1, k1⟩ := vrec.setCode hn hcode
      -- The authority holds the nonce of the authorization, which is below the greatest nonce.
      have guard : (coded.getAccount authority).nonce ≠ MAX_NONCE := by
        rw [(TransactionState.getAccount_setCode hcode).1,
          TransactionState.getAccount_recordAccountRead]
        show (done.state.getAccount authority).nonce ≠ MAX_NONCE
        rw [nonce_of_authorityAccepts haccept]
        exact UInt64.ne_of_lt (nonce_lt_of_authorizationInScope hscope)
      obtain ⟨v2, k2, -⟩ := v1.incrementNonce guard hnonce
      exact ⟨v2, krec.trans (k1.trans k2)⟩
    · have hn0 : ((done.state.recordAccountRead authority).getAccount authority).nonce = 0 :=
      Classical.byContradiction fun h0 => hn (UInt64.pos_iff_ne_zero.mpr h0)
      have hplain := not_hasNonceOrCode_of_authorityAccepts vrec haccept hn0
      obtain ⟨v, k⟩ := rebuildState_delegate_of_plain vrec hplain hdelegate
      exact ⟨v, krec.trans k⟩

/-- A run of authorizations keeps the rebuild property and each nonce or code. -/
private theorem foldlM_applyAuthorization_rebuildState {block : BlockState} {chainId : Nat} :
    ∀ {auths : List Authorization} {start done : Delegations Meter},
      auths.foldlM (applyAuthorization fork chainId) start = .ok done →
      RebuildState block start.state →
      RebuildState block done.state ∧ KeepsNonceOrCode start.state done.state
  | [], _, _, h, valid => by
    cases h
    exact ⟨valid, .refl _⟩
  | _ :: _, _, _, h, valid => by
    obtain ⟨next, hnext, h⟩ := bind_ok_iff.mp h
    obtain ⟨v1, k1⟩ := applyAuthorization_rebuildState valid hnext
    obtain ⟨v2, k2⟩ := foldlM_applyAuthorization_rebuildState h v1
    exact ⟨v2, k1.trans k2⟩

/-! ## The authorizations -/

/-- Applying the authorizations of a transaction keeps the rebuild property.

It lowers no nonce, and keeps a nonce or code wherever there was one. -/
theorem applyAuthorizations_rebuildState {block : BlockState} {chainId : Nat}
    {state : TransactionState} {accessed : Std.ExtTreeSet Address} {meter : Meter}
    {paid : Std.ExtTreeSet Address} {auths : List Authorization} {done : Delegations Meter}
    (valid : RebuildState block state)
    (h : applyAuthorizations fork chainId state accessed meter paid auths = .ok done) :
    RebuildState block done.state ∧ KeepsNonceOrCode state done.state :=
  foldlM_applyAuthorization_rebuildState h valid

/-! ## The message -/

/-- Preparing the first frame keeps the rebuild property and the nonce or code of the caller. -/
theorem prepareFirstFrame_rebuildState {block : BlockState} {chainId : Nat}
    {message : Message fork} {state : TransactionState} {substate : Substate}
    {auths : List Authorization} {paid : Std.ExtTreeSet Address} {first : FirstFrame fork Meter}
    -- The state has the rebuild property on the block.
    (valid : RebuildState block state)
    -- The caller has a positive nonce or holds code.
    (hcaller : HasNonceOrCode state message.caller)
    -- A call runs at its recipient.
    (htarget : ∀ target, message.target = some target → message.currentTarget = target)
    -- The first frame of the message starts as `first`.
    (h : prepareFirstFrame (Meter := Meter) chainId message state substate auths paid =
      .ok first) :
    -- The state of the frame has the rebuild property.
    RebuildState block first.state ∧
      -- The caller of the frame has a positive nonce or holds code in that state.
      HasNonceOrCode first.state first.message.caller ∧
      -- For a creation, a contract may be deployed at the address that the frame runs at.
      (message.target = none →
        first.state.accountDeployable first.message.currentTarget = true) ∧
      -- A call that runs code runs it at an account with a positive nonce or code.
      (message.target ≠ none → first.message.code.size ≠ 0 →
        HasNonceOrCode first.state first.message.currentTarget) := by
  cases htgt : message.target with
  | none =>
    obtain ⟨run, rfl⟩ := prepareFirstFrame_create_steps htgt h
    exact ⟨valid.of_sameWrites (SameWrites.recordAccountRead _ _) rfl rfl, hcaller,
      fun _ => run.deployable, fun hne => absurd rfl hne⟩
  | some target =>
    have hcur : message.currentTarget = target := htarget target htgt
    obtain ⟨run, rfl⟩ := prepareFirstFrame_call_steps htgt h
    -- Name the read of the code of the recipient, as the rest of the proof rewrites it.
    have hread := run.codeOk
    obtain ⟨vdone, kdone⟩ := applyAuthorizations_rebuildState valid run.doneOk
    -- The read of the recipient, if the call makes one, keeps writes, block state and creations.
    have hsw1 : SameWrites run.read run.done.state ∧ run.read.blockState =
      run.done.state.blockState ∧
        run.read.createdAccounts = run.done.state.createdAccounts :=
      run.read_of ⟨SameWrites.recordAccountRead _ _, rfl, rfl⟩ ⟨SameWrites.refl _, rfl, rfl⟩
    have v1 : RebuildState block run.read := vdone.of_sameWrites hsw1.1 hsw1.2.1 hsw1.2.2
    have k1 : KeepsNonceOrCode state run.read :=
      kdone.trans (hsw1.1.keepsNonceOrCode hsw1.2.1)
    have v2 : RebuildState block (run.read.recordAccountRead target) :=
      v1.of_sameWrites (SameWrites.recordAccountRead _ _) rfl rfl
    have k2 : KeepsNonceOrCode state (run.read.recordAccountRead target) :=
      k1.trans ((SameWrites.recordAccountRead _ _).keepsNonceOrCode rfl)
    have hhash : run.code ≠ .empty →
        HasNonceOrCode (run.read.recordAccountRead target) target := by
      intro hne
      refine .inr fun hh => hne ?_
      rw [hh] at hread
      simp only [TransactionState.getCode, ↓reduceIte, Except.ok.injEq] at hread
      exact hread.symm
    -- The frame starts from the read of its code: of the recipient, or also of the delegate.
    refine run.result_of (fun _ => ?_) fun delegate _ hdel => ?_
    · refine ⟨v2, k2.2 _ hcaller, nofun, fun _ hsize => ?_⟩
      dsimp only [FirstFrame.ofMeter]
      rw [hcur]
      refine hhash fun hempty => hsize ?_
      dsimp only [FirstFrame.ofMeter] at hsize ⊢
      rw [hempty]
      rfl
    · -- The code of the recipient names the delegate, so it is not empty.
      have hcode_ne : run.code ≠ .empty := by
        intro hempty
        rw [hempty] at hdel
        rw [delegateOf_eq_none delegatedAddress_empty] at hdel
        cases hdel
      have v3 :
          RebuildState block ((run.read.recordAccountRead target).recordAccountRead delegate) :=
        v2.of_sameWrites (SameWrites.recordAccountRead _ _) rfl rfl
      have k3 : KeepsNonceOrCode (run.read.recordAccountRead target)
          ((run.read.recordAccountRead target).recordAccountRead delegate) :=
        (SameWrites.recordAccountRead _ _).keepsNonceOrCode rfl
      refine ⟨v3, k3.2 _ (k2.2 _ hcaller), nofun, fun _ _ => ?_⟩
      dsimp only [FirstFrame.ofMeter]
      rw [hcur]
      exact k3.2 _ (hhash hcode_ne)

/-- From Spurious Dragon, the message of a transaction keeps the rebuild property. -/
theorem processMessageCall_rebuildState [LawfulGasMeter Meter]
    -- The fork is Spurious Dragon or later.
    (hfork : .spuriousDragon ≤ fork) {block : BlockState} {chainId : Nat}
    {message : Message fork} {state : TransactionState} {substate : Substate}
    {auths : List Authorization} {paid : Std.ExtTreeSet Address} {output : CallOutput}
    -- The state has the rebuild property on the block.
    (valid : RebuildState block state)
    -- The caller has a positive nonce or holds code.
    (hcaller : HasNonceOrCode state message.caller)
    -- A call runs at its recipient, as the message of a transaction does.
    (htarget : ∀ target, message.target = some target → message.currentTarget = target)
    -- The message call gives `output`.
    (h : processMessageCall (Meter := Meter) chainId message state substate auths paid =
      .ok output) :
    -- The state after the message has the rebuild property.
    RebuildState block output.state := by
  rcases processMessageCall_ok_cases h with
    ⟨_, _, _, _, hs⟩ | ⟨first, hprep, hcase⟩
  · rw [hs]
    exact valid.of_sameWrites (SameWrites.withReadsOf _ _) rfl rfl
  obtain ⟨vfirst, hcf, hdep, hcode⟩ := prepareFirstFrame_rebuildState valid hcaller htarget hprep
  rcases hcase with ⟨hnone, evm, _, hrun, hs⟩ | ⟨_, hsome, evm, _, hrun, hs⟩
  · rw [hs, state_ofFrame]
    exact (processCreateMessage_rebuildState hfork vfirst (hdep hnone) (.inr hcf) hrun).1
  · rw [hs, state_ofFrame]
    have hne : message.target ≠ none := by rw [hsome]; exact Option.some_ne_none _
    exact (processMessage_rebuildState hfork vfirst (hcode hne) (.inr hcf) hrun).1

/-! ## The deletions -/

/-- Dropping the writes of one address keeps the writes of every other address. -/
private theorem slot_erase (writes : StorageMap) (address other : Address) (key : Bytes32) :
    StorageMap.slot (writes.erase address) other key =
      if address = other then none else writes.slot other key := by
  simp only [StorageMap.slot, Std.ExtTreeMap.getElem?_erase, Std.compare_eq_iff_eq]
  split <;> rfl

/-- A wipe of one account with no nonce or code in the block keeps what the end needs. -/
private theorem _root_.EthLib.Execution.Evm.RebuildEnd.of_wipe
    {block : BlockState} {tx tx' : TransactionState}
    {address : Address}
    -- The state `tx` keeps what the end of a transaction needs.
    (valid : RebuildEnd block tx)
    -- The account at `address` has neither a positive nonce nor code in the block.
    (hblock : ¬HasNonceOrCode (TransactionState.ofBlock block) address)
    -- The wipe keeps the block state.
    (hp : tx'.blockState = tx.blockState)
    -- The wipe returns the same code under each hash.
    (hcode : tx'.getCode = tx.getCode)
    -- Every other account stays.
    (hacc : ∀ other, other ≠ address → tx'.getAccount other = tx.getAccount other)
    -- The account is left with no writes, and the writes of every other account stay.
    (hslot : ∀ other key, tx'.storageWrites.slot other key =
      if address = other then none else tx.storageWrites.slot other key)
    -- The account is left with no code.
    (hhash : (tx'.getAccount address).codeHash = EMPTY_CODE_HASH)
    -- Each storage cleared after the wipe is at `address`, or was already cleared in `tx`.
    (hclears : ∀ other, other ∈ tx'.storageClears →
      other = address ∨ other ∈ tx.storageClears) :
    -- The state after the wipe keeps what the end needs.
    RebuildEnd block tx' := by
  refine ⟨hp.trans valid.blockState, fun hash code hread => valid.code hash code (hcode ▸ hread),
    fun other hempty => ?_, fun other hmem => ?_, fun other code hn hc hv => ?_⟩
  · by_cases hne : address = other
    · subst hne
      exact ⟨hblock, fun key => by simp only [hslot, ↓reduceIte]⟩
    · obtain ⟨hb0, hwrites⟩ := valid.plain other
        (fun hc => hempty ((HasNonceOrCode.congr (hacc other (Ne.symm hne))).mpr hc))
      exact ⟨hb0, fun key => by simp only [hslot, hne, ↓reduceIte, hwrites key]⟩
  · rcases hclears other hmem with rfl | hmem
    · exact hblock
    · exact valid.clears other hmem
  · have hne : other ≠ address := by
      rintro rfl
      exact hc hhash
    rw [hacc other hne] at hn hc ⊢
    exact valid.delegations other code hn hc hv

/-- Deleting an account with no nonce or code in the block keeps what the end needs. -/
private theorem _root_.EthLib.Execution.Evm.RebuildEnd.destroyAccount
    {block : BlockState} {tx : TransactionState}
    {address : Address} (valid : RebuildEnd block tx)
    (hblock : ¬HasNonceOrCode (TransactionState.ofBlock block) address) :
    RebuildEnd block (tx.destroyAccount address) := by
  refine valid.of_wipe hblock rfl rfl (fun other hne => ?_)
    (fun other key => slot_erase _ _ _ _) ?_ (fun other hmem => ?_)
  · simp only [TransactionState.getAccount_destroyAccount, hne, ↓reduceIte]
  · simp only [TransactionState.getAccount_destroyAccount, ↓reduceIte]
    rfl
  · simp only [TransactionState.destroyAccount, TransactionState.setAccount,
      TransactionState.destroyStorage, Std.ExtTreeSet.mem_insert, Std.compare_eq_iff_eq] at hmem
    rcases hmem with rfl | hmem
    · exact .inl rfl
    · exact .inr hmem

/-- Clearing an account with no nonce or code in the block keeps what the end needs. -/
private theorem _root_.EthLib.Execution.Evm.RebuildEnd.clearAccountPreservingBalance
    {block : BlockState}
    {tx tx' : TransactionState} {address : Address} (valid : RebuildEnd block tx)
    (hblock : ¬HasNonceOrCode (TransactionState.ofBlock block) address)
    (h : tx.clearAccountPreservingBalance fork address = .ok tx') :
    RebuildEnd block tx' := by
  have hm : (tx.destroyStorage address).modifyState fork address
      (fun account => .ok { account with nonce := 0, codeHash := EMPTY_CODE_HASH }) = .ok tx' := h
  refine valid.of_wipe hblock (TransactionState.blockState_clearAccountPreservingBalance h)
    (by rw [TransactionState.getCode_modifyState hm]; rfl) (fun other hne => ?_)
    (fun other key => ?_) ?_ (fun other hmem => ?_)
  · simp only [TransactionState.getAccount,
      TransactionState.getAccountOptional_modifyState_of_ne hm hne,
      TransactionState.getAccountOptional_destroyStorage]
  -- The wipe drops the writes of the account, and a deletion after it drops them again.
  · rcases storage_modifyState hm with ⟨hw, -⟩ | ⟨-, hw, -⟩
    · rw [hw]
      exact slot_erase _ _ _ _
    · rw [hw, slot_erase]
      by_cases hne : address = other
      · simp only [hne, ↓reduceIte]
      · simp only [hne, ↓reduceIte]
        exact (slot_erase _ _ _ _).trans (by simp only [hne, ↓reduceIte])
  · rw [TransactionState.getAccount_clearAccountPreservingBalance h]
  · have hmid : ∀ x, x ∈ (tx.destroyStorage address).storageClears →
        x = address ∨ x ∈ tx.storageClears := by
      intro x hx
      simp only [TransactionState.destroyStorage, Std.ExtTreeSet.mem_insert,
        Std.compare_eq_iff_eq] at hx
      rcases hx with rfl | hx
      · exact .inl rfl
      · exact .inr hx
    rcases storage_modifyState hm with ⟨-, hc⟩ | ⟨-, -, hc⟩
    · exact hmid other (hc ▸ hmem)
    · rw [hc, Std.ExtTreeSet.mem_insert, Std.compare_eq_iff_eq] at hmem
      rcases hmem with rfl | hmem
      · exact .inl rfl
      · exact hmid other hmem

/-- Deleting the accounts of a transaction keeps what its end needs. -/
theorem deleteAccounts_rebuildEnd {block : BlockState}
    {state state' : TransactionState} {output : CallOutput}
    -- The state has the rebuild property on the block.
    (valid : RebuildState block state)
    -- Each account to delete is one that the transaction created, as it is from Dencun.
    (hcreated : ∀ address ∈ output.accountsToDelete, address ∈ state.createdAccounts)
    -- No account is touched, as from Paris.
    (htouched : ∀ address, address ∉ output.touchedAccounts)
    -- The deletions give the state `state'`.
    (h : deleteAccounts fork state output = .ok state') :
    -- The state after the deletions keeps what the end needs, though a balance may go.
    RebuildEnd block state' := by
  refine deleteAccounts_invariant (RebuildEnd block) h valid.toRebuildEnd ?_ ?_
  -- Each account to delete was created in the transaction.
  --
  -- So it had no nonce or code in the block.
  · intro _ address _ marked kept hclear
    exact kept.clearAccountPreservingBalance
      (valid.created address (hcreated address marked)) hclear
  · intro _ address mem kept
    rcases mem with marked | touched
    · exact kept.destroyAccount (valid.created address (hcreated address marked))
    -- No account is touched.
    · exact absurd touched.1 (htouched address)

/-! ## The transaction -/

/-- A run of a transaction meets the hypotheses on the start of its message. -/
theorem TransactionRun.messageReady [LawfulGasMeter Meter] {env : BlockEnvironment fork}
    {block : BlockState} {included : Included} {tx : Transaction} {out : TransactionOutput}
    {target : Address} {bought : TransactionState} {message : Message fork}
    {output : CallOutput} {settled : TransactionState}
    -- Each code read in its block state has its hash.
    (code : ∀ hash code, (TransactionState.ofBlock block).getCode hash = .ok code →
      keccak256 code = hash)
    -- That state holds no delegation indicator at an account with nonce 0.
    (delegations : DelegationsHaveNonce (.ofBlock block))
    -- The nonce of the sender is not the greatest nonce of EIP-2681.
    (guard : ((TransactionState.ofBlock block).getAccount included.sender).nonce ≠ MAX_NONCE)
    -- The run takes its steps with these values.
    (h : TransactionRun Meter env block included tx out target bought message output settled) :
    -- After the purchase of gas, the state has the rebuild property.
    RebuildState block bought ∧
      -- The caller has a positive nonce or holds code in that state.
      HasNonceOrCode bought message.caller ∧
      -- A call of the run goes to its recipient.
      (∀ t, message.target = some t → message.currentTarget = t) := by
  obtain ⟨hTarget, hBought, hMessage, -⟩ := h
  -- Buying the gas keeps the rebuild property, and raises the nonce of the sender.
  obtain ⟨vb, -, hnonce⟩ :=
    buyGas_rebuildState (RebuildState.ofBlock code delegations) guard hBought
  refine ⟨vb, caller_transactionMessage hMessage ▸ .inl hnonce, fun t ht => ?_⟩
  -- A call of a transaction runs at its recipient.
  exact (recipient_of_transactionMessage hTarget hMessage t ht).symm

/-- From Dencun, a run of a transaction with any gas meter keeps what its end needs. -/
private theorem runTransaction_rebuildEnd [LawfulGasMeter Meter]
    -- The fork is Dencun or later.
    (hfork : .dencun ≤ fork)
    {env : BlockEnvironment fork} {block : BlockState} {included : Included}
    {tx : Transaction} {output : TransactionOutput}
    -- Each code read in the block state has its Keccak-256 hash.
    (code : ∀ hash code, (TransactionState.ofBlock block).getCode hash = .ok code →
      keccak256 code = hash)
    -- That state holds no delegation indicator at an account with nonce 0.
    (delegations : DelegationsHaveNonce (.ofBlock block))
    -- The nonce of the sender is not the greatest nonce of EIP-2681.
    (guard : ((TransactionState.ofBlock block).getAccount included.sender).nonce ≠ MAX_NONCE)
    -- The run with the meter gives `output`.
    (h : runTransaction Meter env block included tx = .ok output) :
    -- The state at the end keeps what the end of a transaction needs.
    RebuildEnd block output.state := by
  obtain ⟨target, bought, message, out, settled, hrun⟩ := runTransaction_eq_ok h
  -- Buying the gas keeps the rebuild property of the state on its block.
  obtain ⟨vb, hcaller, htarget⟩ := hrun.messageReady code delegations guard
  obtain ⟨-, -, -, hOutput, -, hSettle, hDeleted⟩ := hrun
  -- So do its authorizations and its message.
  have vout := processMessageCall_rebuildState (Nat.le_trans (by decide) hfork)
    (message := { message with reservoir := (allocateGas fork tx included.intrinsicGas).reservoir })
    vb hcaller htarget hOutput
  -- So does the settlement of the gas.
  obtain ⟨vs, -⟩ := settleGas_rebuildState (Nat.le_trans (by decide) hfork) vout hSettle
  refine deleteAccounts_rebuildEnd vs (fun address hmem => ?_) (fun address hmem => ?_)
    hDeleted
  -- At the end, the transaction deletes the accounts that destroyed themselves, by EIP-6780.
  --
  -- Each was created in the same transaction.
  · rw [createdAccounts_settleGas hSettle]
    exact accountsToDelete_processMessageCall hfork hOutput
      (fun _ hm => by simp at hm) address hmem
  -- From Paris, the message touches no account.
  --
  -- So the transaction deletes no other account.
  · have hstart := touchedAccounts_processMessageCall (Nat.le_trans (by decide) hfork) hOutput
      address hmem
    simp at hstart

/-- From Dencun, a transaction keeps what its end needs.

Each code read in the block state before it must have its hash.

That state must hold no delegation at an account with nonce 0. -/
theorem processTransaction_rebuildEnd (hfork : .dencun ≤ fork) {env : BlockEnvironment fork}
    {block : BlockState} {included : Included} {tx : Transaction} {output : TransactionOutput}
    (code : ∀ hash code, (TransactionState.ofBlock block).getCode hash = .ok code →
      keccak256 code = hash)
    (delegations : DelegationsHaveNonce (.ofBlock block))
    -- The transaction runs to `output`.
    (h : processTransaction env block included tx = .ok output)
    -- The nonce of the sender is not the greatest nonce of EIP-2681.
    (guard : ((TransactionState.ofBlock block).getAccount included.sender).nonce ≠ MAX_NONCE) :
    RebuildEnd block output.state := by
  rw [processTransaction_unfold] at h
  split at h
  · exact runTransaction_rebuildEnd hfork code delegations guard h
  · exact runTransaction_rebuildEnd hfork code delegations guard h

end EthLib.Execution.Transactions
