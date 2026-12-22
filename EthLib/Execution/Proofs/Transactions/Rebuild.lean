module

public import EthLib.Execution.Proofs.Evm.Call.Codes
public import EthLib.Execution.Proofs.Transactions.Unfold
public import EthLib.Execution.Proofs.Transactions.Authorization
public import EthLib.Execution.Proofs.Transactions.Deletion
public import EthLib.Execution.Proofs.Transactions.EcdsaDisabled
public import EthLib.Execution.Proofs.Transactions.FirstFrameRel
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
  dsimp only [TransactionState.setCode, TransactionState.storeCode] at h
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

/-- Setting a code changes only the code read at its hash, to it, unless it is empty. -/
private theorem getCode_setCode_cases {tx tx' : TransactionState} {address : Address}
    {code : ByteArray} (h : tx.setCode fork address code = .ok tx') (hash : Hash32) :
    tx'.getCode hash = tx.getCode hash ∨
      hash = keccak256 code ∧ code ≠ .empty ∧ tx'.getCode hash = .ok code := by
  by_cases heq : hash = keccak256 code
  · subst heq
    by_cases he : keccak256 code = EMPTY_CODE_HASH
    · left
      rw [he, getCode_empty_hash, getCode_empty_hash]
    · refine .inr ⟨rfl, fun hc => he (by rw [hc]; rfl), TransactionState.getCode_setCode_self h he⟩
  · exact .inl (TransactionState.getCode_setCode_of_ne h heq)

/-- The code that an authorization sets is a delegation indicator, unless it is empty. -/
private theorem isValidDelegation_delegationCode {auth : Authorization}
    (h : delegationCode auth ≠ .empty) : isValidDelegation (delegationCode auth) = true := by
  unfold delegationCode at h ⊢
  by_cases ha : auth.address = NULL_ADDRESS
  · simp [ha] at h
  · simp only [ha, ↓reduceIte]
    exact isValidDelegation_delegationIndicator _

/-- No code that a state returns at the hash of an indicator in `auths` collides with it.

Before a transaction, those codes are the union of two sets.

One is the codes of the state before the block.

The other is the codes that the block wrote.

So they are finitely many.

SETSELFDELEGATE, by [EIP-7851][eip7851], makes this needed from Hegotá.

It is an assumption on Keccak-256: it fails only for an explicit collision.

It can give an account with nonce 0 the hash of its indicator.

An authorization would then store its own indicator under that hash, if the two hashes collide.

[eip7851]: https://github.com/ethereum/EIPs/blob/870c91f28b184b0d2202b796a16a3b32ec56d355/EIPS/eip-7851.md#setselfdelegate
-/
def IndicatorsApart (auths : List Authorization) (tx : TransactionState) : Prop :=
  ∀ auth ∈ auths, ∀ code, tx.getCode (keccak256 (delegationCode auth)) = .ok code →
    code = delegationCode auth ∨ keccak256 code ≠ keccak256 (delegationCode auth)

/-- Each code that is no indicator, read at the hash of an indicator in `auths`, is that one. -/
private def IndicatorsKept (auths : List Authorization) (tx : TransactionState) : Prop :=
  ∀ auth ∈ auths, ∀ stored, tx.getCode (keccak256 (delegationCode auth)) = .ok stored →
    isValidDelegation stored = false → stored = delegationCode auth

/-- With each code read under its hash, apart indicators keep their codes. -/
private theorem IndicatorsApart.kept {auths : List Authorization} {tx : TransactionState}
    (apart : IndicatorsApart auths tx)
    (code : ∀ hash bytes, tx.getCode hash = .ok bytes → keccak256 bytes = hash) :
    IndicatorsKept auths tx :=
  fun auth mem stored hread _ =>
    (apart auth mem stored hread).resolve_right fun hne => hne (code _ _ hread)

/-- Each code that a delegation leaves is the code before, or the indicator at its hash. -/
private theorem getCode_delegate {tx tx' : TransactionState} {authority : Address}
    {auth : Authorization} {refund : Nat}
    (h : delegate fork tx authority auth = .ok (tx', refund)) (hash : Hash32) :
    tx'.getCode hash = tx.getCode hash ∨
      hash = keccak256 (delegationCode auth) ∧ delegationCode auth ≠ .empty ∧
        tx'.getCode hash = .ok (delegationCode auth) := by
  obtain ⟨coded, hcode, h⟩ := bind_ok_iff.mp h
  obtain ⟨bumped, hnonce, h⟩ := bind_ok_iff.mp h
  simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, -⟩ := h
  rw [TransactionState.getCode_modifyState hnonce]
  exact getCode_setCode_cases hcode hash

/-- An authorization keeps the codes of the indicators still to run. -/
private theorem IndicatorsKept.applyAuthorization {chainId : Nat} {auths : List Authorization}
    {auth : Authorization} {done done' : Delegations Meter}
    (kept : IndicatorsKept auths done.state)
    (h : applyAuthorization fork chainId done auth = .ok done') :
    IndicatorsKept auths done'.state := by
  rcases applyAuthorization_cases h with rfl | ⟨authority, -, -, ⟨-, rfl⟩ |
    ⟨-, paid, state, refund, hpay, hdelegate, rfl⟩⟩
  · exact kept
  · exact kept
  · obtain ⟨hstate, -, -⟩ := state_payAuthorization hpay
    rw [hstate] at hdelegate
    intro other mem stored hread hv
    rcases getCode_delegate hdelegate (keccak256 (delegationCode other)) with hsame | ⟨-, hne, hnew⟩
    · exact kept other mem stored (hsame ▸ hread) hv
    -- A new code is an indicator.
    · rw [hnew, Except.ok.injEq] at hread
      subst hread
      rw [isValidDelegation_delegationCode hne] at hv
      cases hv

/-- A delegation of an authority with no nonce or code keeps the rebuild property.

Setting the code may delete the authority and wipe its storage, but it was plain in the block.

From Hegotá, a code that is no indicator at the hash of the indicator must be that indicator. -/
private theorem rebuildState_delegate_of_plain {block : BlockState} {tx tx' : TransactionState}
    {authority : Address} {auth : Authorization} {refund : Nat}
    (here : .hegota ≤ fork → ∀ stored, tx.getCode (keccak256 (delegationCode auth)) = .ok stored →
      isValidDelegation stored = false → stored = delegationCode auth)
    (valid : RebuildState fork block tx) (hplain : ¬HasNonceOrCode tx authority)
    (h : delegate fork tx authority auth = .ok (tx', refund)) :
    RebuildState fork block tx' ∧ KeepsNonceOrCode tx tx' := by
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
  · -- The authority ends with a nonce, so only the other accounts matter.
    refine ⟨fun hfork other code hn hc hv => ?_, fun hfork other hn => ?_⟩
    · have hne : other ≠ authority := by
        rintro rfl
        rw [hself] at hn
        exact nonce_add_one_ne_zero guard hn
      rw [hacc other hne] at hn hc ⊢
      exact valid.delegations.1 hfork other code hn hc hv
    · have hne : other ≠ authority := by
        rintro rfl
        rw [hself] at hn
        exact nonce_add_one_ne_zero guard hn
      rw [hacc other hne] at hn ⊢
      obtain ⟨old, hold, hv⟩ := valid.delegations.2 hfork other hn
      rw [TransactionState.getCode_modifyState hnonce]
      rcases getCode_setCode_cases hcode (tx.getAccount other).codeHash with hsame | ⟨heq, -, hnew⟩
      · rw [hsame]
        exact ⟨old, hold, hv⟩
      -- The indicator lands where a code that is no indicator was, so it is that code.
      · rw [hnew]
        rw [heq] at hold
        exact ⟨_, rfl, here hfork old hold hv ▸ hv⟩
  · intro other hmem
    exact valid.created other (hcreated ▸ hmem)

/-- An authority that takes an authorization and has nonce 0 has no nonce or code.

Its code reads as empty or as a delegation indicator, and no account with nonce 0 holds one. -/
private theorem not_hasNonceOrCode_of_authorityAccepts {block : BlockState}
    {tx : TransactionState} {authority : Address} {auth : Authorization}
    (valid : RebuildState fork block tx) (haccept : authorityAccepts tx authority auth = .ok true)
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
    · rw [valid.delegations.codes valid.code authority code hn0 hcode] at hdel
      cases hdel

/-- One authorization keeps the rebuild property, lowers no nonce and keeps each nonce or code. -/
private theorem applyAuthorization_rebuildState {block : BlockState} {chainId : Nat}
    {auth : Authorization} {done done' : Delegations Meter}
    (here : .hegota ≤ fork → ∀ stored,
      done.state.getCode (keccak256 (delegationCode auth)) = .ok stored →
      isValidDelegation stored = false → stored = delegationCode auth)
    (valid : RebuildState fork block done.state)
    (h : applyAuthorization fork chainId done auth = .ok done') :
    RebuildState fork block done'.state ∧ KeepsNonceOrCode done.state done'.state := by
  rcases applyAuthorization_cases h with rfl | ⟨authority, hscope, -, ⟨-, rfl⟩ |
    ⟨haccept, paid, state, refund, hpay, hdelegate, rfl⟩⟩
  · exact ⟨valid, .refl _⟩
  · exact ⟨valid.of_sameWrites (SameWrites.recordAccountRead _ _) rfl rfl,
      (SameWrites.recordAccountRead _ _).keepsNonceOrCode rfl⟩
  · obtain ⟨hstate, -, -⟩ := state_payAuthorization hpay
    rw [hstate] at hdelegate
    dsimp only at hdelegate ⊢
    have vrec : RebuildState fork block (done.state.recordAccountRead authority) :=
      valid.of_sameWrites (SameWrites.recordAccountRead _ _) rfl rfl
    have krec : KeepsNonceOrCode done.state (done.state.recordAccountRead authority) :=
      (SameWrites.recordAccountRead _ _).keepsNonceOrCode rfl
    -- The authorization sets the code of its authority and then raises its nonce, by EIP-7702.
    by_cases hn : 1 ≤ ((done.state.recordAccountRead authority).getAccount authority).nonce
    · obtain ⟨coded, hcode, h2⟩ := bind_ok_iff.mp hdelegate
      obtain ⟨bumped, hnonce, h3⟩ := bind_ok_iff.mp h2
      simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h3
      obtain ⟨rfl, -⟩ := h3
      obtain ⟨v1, k1⟩ := vrec.setCode hn (fun hfork => .inr (here hfork)) hcode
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
      obtain ⟨v, k⟩ := rebuildState_delegate_of_plain
        (tx := done.state.recordAccountRead authority) here vrec hplain hdelegate
      exact ⟨v, krec.trans k⟩

/-- A run of authorizations keeps the rebuild property and each nonce or code. -/
private theorem foldlM_applyAuthorization_rebuildState {block : BlockState} {chainId : Nat} :
    ∀ {auths : List Authorization} {start done : Delegations Meter},
      (.hegota ≤ fork → IndicatorsKept auths start.state) →
      auths.foldlM (applyAuthorization fork chainId) start = .ok done →
      RebuildState fork block start.state →
      RebuildState fork block done.state ∧ KeepsNonceOrCode start.state done.state
  | [], _, _, _, h, valid => by
    cases h
    exact ⟨valid, .refl _⟩
  | auth :: _, _, _, kept, h, valid => by
    obtain ⟨next, hnext, h⟩ := bind_ok_iff.mp h
    obtain ⟨v1, k1⟩ := applyAuthorization_rebuildState
      (fun hfork => kept hfork auth List.mem_cons_self) valid hnext
    obtain ⟨v2, k2⟩ := foldlM_applyAuthorization_rebuildState
      (fun hfork => IndicatorsKept.applyAuthorization
        (fun other mem => kept hfork other (List.mem_cons_of_mem _ mem)) hnext) h v1
    exact ⟨v2, k1.trans k2⟩

/-! ## The authorizations -/

/-- Applying the authorizations of a transaction keeps the rebuild property.

It lowers no nonce, and keeps a nonce or code wherever there was one.

From Hegotá, no code that the state returns may collide with an indicator of the list. -/
theorem applyAuthorizations_rebuildState {block : BlockState} {chainId : Nat}
    {state : TransactionState} {accessed : Std.ExtTreeSet Address} {meter : Meter}
    {paid : Std.ExtTreeSet Address} {auths : List Authorization} {done : Delegations Meter}
    (apart : .hegota ≤ fork → IndicatorsApart auths state)
    (valid : RebuildState fork block state)
    (h : applyAuthorizations fork chainId state accessed meter paid auths = .ok done) :
    RebuildState fork block done.state ∧ KeepsNonceOrCode state done.state :=
  foldlM_applyAuthorization_rebuildState (fun hfork => (apart hfork).kept valid.code) h valid

/-! ## The message -/

/-- Preparing the first frame keeps the rebuild property, and a nonce or code of the caller.

A call that runs code runs it at a target with a nonce or code. -/
theorem prepareFirstFrame_rebuildState_of_caller {block : BlockState} {chainId : Nat}
    {message : Message fork} {state : TransactionState} {substate : Substate}
    {auths : List Authorization} {paid : Std.ExtTreeSet Address} {first : FirstFrame fork Meter}
    (apart : .hegota ≤ fork → IndicatorsApart auths state) (valid : RebuildState fork block state)
    (htarget : ∀ target, message.target = some target → message.currentTarget = target)
    (h : prepareFirstFrame (Meter := Meter) chainId message state substate auths paid =
      .ok first) :
    RebuildState fork block first.state ∧
      (HasNonceOrCode state message.caller → HasNonceOrCode first.state first.message.caller) ∧
      (message.target = none →
        first.state.accountDeployable first.message.currentTarget = true) ∧
      (message.target ≠ none → first.message.code.size ≠ 0 →
        HasNonceOrCode first.state first.message.currentTarget) := by
  cases htgt : message.target with
  | none =>
    obtain ⟨run, rfl⟩ := prepareFirstFrame_create_steps htgt h
    exact ⟨valid.of_sameWrites (SameWrites.recordAccountRead _ _) rfl rfl, id,
      fun _ => run.deployable, fun hne => absurd rfl hne⟩
  | some target =>
    have hcur : message.currentTarget = target := htarget target htgt
    obtain ⟨run, rfl⟩ := prepareFirstFrame_call_steps htgt h
    -- Name the read of the code of the recipient, as the rest of the proof rewrites it.
    have hread := run.codeOk
    obtain ⟨vdone, kdone⟩ := applyAuthorizations_rebuildState apart valid run.doneOk
    -- The read of the recipient, if the call makes one, keeps writes, parent and created accounts.
    have hsw1 : SameWrites run.read run.done.state ∧
        run.read.blockState = run.done.state.blockState ∧
        run.read.createdAccounts = run.done.state.createdAccounts :=
      run.read_of ⟨SameWrites.recordAccountRead _ _, rfl, rfl⟩ ⟨SameWrites.refl _, rfl, rfl⟩
    have v1 : RebuildState fork block run.read := vdone.of_sameWrites hsw1.1 hsw1.2.1 hsw1.2.2
    have k1 : KeepsNonceOrCode state run.read :=
      kdone.trans (hsw1.1.keepsNonceOrCode hsw1.2.1)
    have v2 : RebuildState fork block (run.read.recordAccountRead target) :=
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
    · refine ⟨v2, k2.2 _, nofun, fun _ hsize => ?_⟩
      dsimp only [FirstFrame.ofMeter]
      rw [hcur]
      refine hhash fun hempty => hsize ?_
      dsimp only [FirstFrame.ofMeter] at hsize ⊢
      rw [hempty, firstFrameCode_empty]
      rfl
    · -- The code of the recipient names the delegate, so it is not empty.
      have hcode_ne : run.code ≠ .empty := by
        intro hempty
        rw [hempty, firstFrameCode_empty, delegatedAddress_empty, ite_self] at hdel
        cases hdel
      have v3 : RebuildState fork block
          ((run.read.recordAccountRead target).recordAccountRead delegate) :=
        v2.of_sameWrites (SameWrites.recordAccountRead _ _) rfl rfl
      have k3 : KeepsNonceOrCode (run.read.recordAccountRead target)
          ((run.read.recordAccountRead target).recordAccountRead delegate) :=
        (SameWrites.recordAccountRead _ _).keepsNonceOrCode rfl
      refine ⟨v3, fun hcaller => k3.2 _ (k2.2 _ hcaller), nofun, fun _ _ => ?_⟩
      dsimp only [FirstFrame.ofMeter]
      rw [hcur]
      exact k3.2 _ (hhash hcode_ne)

/-- Preparing the first frame keeps the rebuild property and the nonce or code of the caller. -/
theorem prepareFirstFrame_rebuildState {block : BlockState} {chainId : Nat}
    {message : Message fork} {state : TransactionState} {substate : Substate}
    {auths : List Authorization} {paid : Std.ExtTreeSet Address} {first : FirstFrame fork Meter}
    -- From Hegotá, no code at the hash of an indicator in `auths` collides with that indicator.
    (apart : .hegota ≤ fork → IndicatorsApart auths state)
    -- The state has the rebuild property on the block.
    (valid : RebuildState fork block state)
    -- The caller has a positive nonce or holds code.
    (hcaller : HasNonceOrCode state message.caller)
    -- A call runs at its recipient.
    (htarget : ∀ target, message.target = some target → message.currentTarget = target)
    -- The first frame of the message starts as `first`.
    (h : prepareFirstFrame (Meter := Meter) chainId message state substate auths paid =
      .ok first) :
    RebuildState fork block first.state ∧ HasNonceOrCode first.state first.message.caller ∧
      -- For a creation, a contract may be deployed at the address that the frame runs at.
      (message.target = none →
        first.state.accountDeployable first.message.currentTarget = true) ∧
      -- A call that runs code runs it at an account with a positive nonce or code.
      (message.target ≠ none → first.message.code.size ≠ 0 →
        -- The caller of the frame has a positive nonce or holds code in that state.
        HasNonceOrCode first.state first.message.currentTarget) :=
  let ⟨v, k, hdep, hcode⟩ := prepareFirstFrame_rebuildState_of_caller apart valid htarget h
  ⟨v, k hcaller, hdep, hcode⟩

/-! ## The pending code hashes

From Hegotá, SETSELFDELEGATE records the hash of an indicator of EIP-7851 as pending.

That indicator is no indicator of EIP-7702, whose marker differs.

The end of the message adopts each pending code hash, at an account that may have nonce 0. -/

section Pending

/-- Each code read at a pending code hash is no indicator of EIP-7702. -/
def PendingApart (tx : TransactionState) : Prop :=
  ∀ (address : Address) (codeHash : Hash32), tx.pendingCode[address]? = some codeHash →
    ∀ code, tx.getCode codeHash = .ok code → isValidDelegation code = false

/-- The same pending code hashes and the same codes keep the invariant. -/
theorem PendingApart.of_same {tx tx' : TransactionState}
    (hp : tx'.pendingCode = tx.pendingCode) (hc : ∀ hash, tx'.getCode hash = tx.getCode hash)
    (h : PendingApart tx) : PendingApart tx' := by
  intro address codeHash hpend code hread
  rw [hp] at hpend
  rw [hc] at hread
  exact h address codeHash hpend code hread

/-- The second state has the block of the first, and from Hegotá keeps the invariant. -/
private abbrev ApartKept (fork : Fork) (a b : TransactionState) : Prop :=
  b.blockState = a.blockState ∧ (.hegota ≤ fork → PendingApart a → PendingApart b)

/-- A change that keeps the block, the pending code hashes and every code keeps the relation. -/
private theorem apartKept_of_same {a b : TransactionState} (hpar : b.blockState = a.blockState)
    (hp : b.pendingCode = a.pendingCode) (hc : ∀ hash, b.getCode hash = a.getCode hash) :
    ApartKept fork a b :=
  ⟨hpar, fun _ => PendingApart.of_same hp hc⟩

/-- The relation is transitive. -/
private theorem ApartKept.trans {a b c : TransactionState} (hab : ApartKept fork a b)
    (hbc : ApartKept fork b c) : ApartKept fork a c :=
  ⟨hbc.1.trans hab.1, fun hf v => hbc.2 hf (hab.2 hf v)⟩

/-- A move of the balance of a destroyed account keeps the pending code hashes and every code. -/
private theorem same_selfdestructTransfer {tx tx' : TransactionState}
    {originator beneficiary : Address}
    (h : selfdestructTransfer fork tx originator beneficiary = .ok tx') :
    tx'.pendingCode = tx.pendingCode ∧ tx'.getCode = tx.getCode := by
  unfold selfdestructTransfer at h
  split at h
  · obtain ⟨mid, h1, h⟩ := bind_ok_iff.mp h
    split at h
    · exact ⟨(TransactionState.pendingCode_modifyState h).trans
          (TransactionState.pendingCode_moveEther h1),
        (TransactionState.getCode_modifyState h).trans (TransactionState.getCode_moveEther h1)⟩
    · cases h
      exact ⟨TransactionState.pendingCode_moveEther h1, TransactionState.getCode_moveEther h1⟩
  · obtain ⟨mid, h1, h⟩ := bind_ok_iff.mp h
    exact ⟨(TransactionState.pendingCode_modifyState h).trans
        (TransactionState.pendingCode_modifyState h1),
      (TransactionState.getCode_modifyState h).trans (TransactionState.getCode_modifyState h1)⟩

/-- Each write of a step keeps the relation. -/
private theorem stepRules_apartKept :
    StepRules fork (fun a b : Evm fork Meter => ApartKept fork a.state b.state) where
  trans hab hbc := hab.trans hbc
  static h := apartKept_of_same h.tracker.blockState
    ((congrArg TransactionState.pendingCode h.tracker.rest).trans rfl) h.tracker.getCode
  sstore _ _ _ _ h _ := apartKept_of_same (TransactionState.blockState_setStorage h)
    (TransactionState.pendingCode_setStorage h) (TransactionState.getCode_setStorage h)
  tstore _ _ _ := ⟨rfl, fun _ v => v⟩
  vouch _ _ _ := ⟨rfl, fun _ v => v⟩
  log _ hs _ _ _ := by
    rw [hs]
    exact ⟨rfl, fun _ v => v⟩
  selfdestruct _ _ h := by
    obtain ⟨⟨-, st, hst⟩, rfl⟩ := finishSelfdestruct_steps h
    obtain ⟨hp, hc⟩ := same_selfdestructTransfer hst
    exact apartKept_of_same (blockState_selfdestructTransfer hst) hp (congrFun hc)
  incrementNonce _ _ _ h := apartKept_of_same (TransactionState.blockState_incrementNonce h)
    (TransactionState.pendingCode_modifyState h) (congrFun (TransactionState.getCode_modifyState h))
  -- The new pending code hash is that of an indicator of EIP-7851, stored under it.
  selfDelegate _ evm delegate _ _ _ _ := by
    refine ⟨(selfDelegateState_fields _ _ _).1, fun _ v address codeHash hpend stored hread => ?_⟩
    have hind : isValidDelegation (ecdsaDisabledIndicator delegate) = false :=
      isValidDelegation_eq_false_of_isEcdsaDisabledDelegation
        (isEcdsaDisabledDelegation_ecdsaDisabledIndicator delegate)
    rcases getCode_selfDelegateState evm.state evm.message.currentTarget delegate codeHash with
      e | ⟨-, -, e⟩
    -- The code under the hash did not change.
    · rw [e] at hread
      rw [pendingCode_selfDelegateState] at hpend
      obtain ⟨k, hk⟩ : ∃ k : Hash32, k = keccak256 (ecdsaDisabledIndicator delegate) := ⟨_, rfl⟩
      rw [← hk, Std.ExtTreeMap.getElem?_insert] at hpend
      split at hpend
      · have hc : codeHash = k := (Option.some.inj hpend).symm
        -- The hash is that of the indicator: its code is empty, or the indicator.
        by_cases he : codeHash = EMPTY_CODE_HASH
        · rw [he, getCode_empty_hash] at hread
          cases hread
          exact isValidDelegation_empty
        · have hself := getCode_selfDelegateState_self evm.state evm.message.currentTarget
            delegate (by rw [← hk, ← hc]; exact he)
          rw [← hk, ← hc, e, hread] at hself
          cases hself
          exact hind
      · exact v address codeHash hpend stored hread
    -- The code under the hash is the indicator.
    · rw [e] at hread
      cases hread
      exact hind
  incorporate h := by
    rw [state_incorporateChild]
    exact h

/-- A successful APPROVE keeps the relation. -/
private theorem apartKept_approveStep {evm after : Evm fork Meter}
    (h : approveStep evm = .ok after) : ApartKept fork evm.state after.state :=
  rel_approveStep (P := ApartKept fork) (fun _ => ⟨rfl, fun _ v => v⟩)
    (fun hab hbc => hab.trans hbc)
    (fun h => apartKept_of_same (TransactionState.blockState_incrementNonce h)
      (TransactionState.pendingCode_modifyState h)
      (congrFun (TransactionState.getCode_modifyState h)))
    (fun h => apartKept_of_same (TransactionState.blockState_modifyState h)
      (TransactionState.pendingCode_modifyState h)
      (congrFun (TransactionState.getCode_modifyState h))) h

/-- The state that a message enters keeps the relation with the state it is sent from. -/
private theorem apartKept_entered {message : Message fork} {state entry : TransactionState}
    {substate entrySubstate : Substate}
    (h : Entered fork message state substate entry entrySubstate) : ApartKept fork state entry := by
  have start : ApartKept fork state (startState fork message state) := by
    unfold startState
    split
    · refine apartKept_of_same ?_ ?_ (TransactionState.getCode_touchAccount state _) <;>
      · unfold TransactionState.touchAccount
        split <;> rfl
    · exact ⟨rfl, fun _ v => v⟩
  rcases h with ⟨-, rfl, -⟩ | ⟨-, moved, -⟩
  · exact start
  · exact start.trans (apartKept_of_same (TransactionState.blockState_moveEther moved)
      (TransactionState.pendingCode_moveEther moved)
      (congrFun (TransactionState.getCode_moveEther moved)))

/-- The preparation of a creation keeps the relation. -/
private theorem apartKept_prepareCreation {tx tx' : TransactionState} {address : Address}
    (h : prepareCreation fork tx address = .ok tx') : ApartKept fork tx tx' := by
  have marked : ApartKept fork tx ((tx.destroyStorage address).markAccountCreated address) :=
    ⟨rfl, fun _ v => v⟩
  unfold prepareCreation at h
  split at h
  · have hn := mapError_ok_iff.mp h
    exact marked.trans (apartKept_of_same (TransactionState.blockState_incrementNonce hn)
      (TransactionState.pendingCode_modifyState hn)
      (congrFun (TransactionState.getCode_modifyState hn)))
  · cases h
    exact marked

/-- A rollback to a snapshot of the same block brings back its invariant. -/
private theorem apartKept_restoreTxState {snapshot tx : TransactionState}
    (hpar : tx.blockState = snapshot.blockState) :
    ApartKept fork snapshot (tx.restoreTxState snapshot) :=
  apartKept_of_same hpar rfl (TransactionState.getCode_restoreTxState hpar)

/-- A successful deposit of code keeps the relation from the state before the creation. -/
private theorem apartKept_depositCode {state : TransactionState} {evm after : Evm fork Meter}
    (kept : ApartKept fork state evm.state) (h : depositCode fork state evm = .ok after) :
    ApartKept fork state after.state := by
  rcases depositCode_cases_rules h with hs | hs | ⟨hrules, hs⟩ | ⟨codeHash, -, hs⟩
  · rw [hs]
    exact apartKept_restoreTxState kept.1
  · rw [hs]
    exact kept
  -- From London, a deployed code does not start with 0xef, so it is no indicator.
  · refine kept.trans ⟨TransactionState.blockState_setCode hs, fun hf v => ?_⟩
    intro address codeHash hpend code hread
    rw [TransactionState.pendingCode_setCode hs] at hpend
    rcases getCode_setCode_cases hs codeHash with heq | ⟨-, -, heq⟩
    · rw [heq] at hread
      exact v address codeHash hpend code hread
    · rw [heq] at hread
      cases hread
      cases hv : isValidDelegation evm.output with
      | false => rfl
      | true =>
        exact absurd (getElem?_zero_of_isValidDelegation hv)
          (hrules.2 (Nat.le_trans (by decide) hf))
  -- A deposit of a pending indicator keeps every code, and clears one pending code hash.
  · rw [hs]
    refine kept.trans ⟨TransactionState.blockState_adoptCode _ _ _, fun _ v => ?_⟩
    intro address pending hpend code hread
    obtain ⟨-, -, -, -, -, -, -, -, hpc⟩ :=
      TransactionState.adoptCode_fields evm.state evm.message.currentTarget codeHash
    have hpend' : evm.state.pendingCode[address]? = some pending := by
      simp only [TransactionState.clearPendingCode, Std.ExtTreeMap.getElem?_erase, hpc] at hpend
      split at hpend
      · cases hpend
      · exact hpend
    exact v address pending hpend' code
      ((EthLib.Execution.Transactions.getCode_adoptCode _ _ _ _).symm.trans hread)

/-- Every successful call and creation keeps the relation from the state it starts from.

The proof is by strong induction on the gas of the message, for calls and creations together. -/
private theorem processMessage_apartKept [LawfulGasMeter Meter] (n : Nat) :
    (∀ (message : Message fork) (state : TransactionState) (substate : Substate) (meter : Meter)
      (held : GasMeter.gasHeld meter ≤ message.gas), message.gas = n →
      ∀ ended, processMessage fork message state substate meter held = .ok ended →
        ApartKept fork state ended.val.state) ∧
    (∀ (message : Message fork) (state : TransactionState) (substate : Substate) (meter : Meter)
      (held : GasMeter.gasHeld meter ≤ message.gas), message.gas = n →
      ∀ ended, processCreateMessage fork message state substate meter held = .ok ended →
        ApartKept fork state ended.val.state) :=
  (stepRules_apartKept (fork := fork) (Meter := Meter)).processMessage_of_approve
    apartKept_approveStep
    (M := fun _ state _ _ ended => ApartKept fork state ended.state)
    (fun {message state _ _ _ _ _} hentry hrun => by
      have entered : ApartKept fork state _ := (apartKept_entered hentry).trans hrun
      unfold rollbackOnError
      split
      · exact apartKept_restoreTxState entered.1
      · exact entered)
    (fun hp hm hd => apartKept_depositCode ((apartKept_prepareCreation hp).trans hm) hd)
    (fun h => h) n

/-- From Hegotá, a successful call keeps each pending code apart from the indicators. -/
theorem PendingApart.processMessage [LawfulGasMeter Meter] (hfork : .hegota ≤ fork)
    {message : Message fork} {state : TransactionState} {substate : Substate} {meter : Meter}
    {held : GasMeter.gasHeld meter ≤ message.gas} {ended}
    (h : Evm.processMessage fork message state substate meter held = .ok ended)
    (apart : PendingApart state) : PendingApart ended.val.state :=
  ((processMessage_apartKept _).1 _ _ _ _ _ rfl _ h).2 hfork apart

/-- From Hegotá, a successful creation keeps each pending code apart from the indicators. -/
theorem PendingApart.processCreateMessage [LawfulGasMeter Meter] (hfork : .hegota ≤ fork)
    {message : Message fork} {state : TransactionState} {substate : Substate} {meter : Meter}
    {held : GasMeter.gasHeld meter ≤ message.gas} {ended}
    (h : Evm.processCreateMessage fork message state substate meter held = .ok ended)
    (apart : PendingApart state) : PendingApart ended.val.state :=
  ((processMessage_apartKept _).2 _ _ _ _ _ rfl _ h).2 hfork apart

/-- From Hegotá, the write of the pending code hashes keeps the property.

Each pending code hash is that of an indicator of EIP-7851, and names code that the state holds.

That code is no indicator of EIP-7702.

No indicator of EIP-7851 may have the hash of the empty code. -/
theorem _root_.EthLib.Execution.Evm.RebuildState.writePendingCode_of
    {block : BlockState} {tx : TransactionState} (valid : RebuildState fork block tx)
    (pending : .hegota ≤ fork → PendingCodesValid tx ∧ PendingApart tx)
    (nonempty : .hegota ≤ fork → IndicatorsNotEmpty) :
    RebuildState fork block (tx.writePendingCode fork) := by
  by_cases hfork : fork < .hegota
  · rw [TransactionState.writePendingCode_of_lt tx hfork]
    exact valid
  have hf : .hegota ≤ fork := Nat.le_of_not_lt hfork
  obtain ⟨pv, pa⟩ := pending hf
  refine (TransactionState.writePendingCode_induction
    (P := fun t => RebuildState fork block t ∧ t.getCode = tx.getCode) fork ⟨valid, rfl⟩
    ?_ ?_).1
  · intro t address codeHash hp ⟨vt, ht⟩
    obtain ⟨-, code, hread⟩ := pv address codeHash hp
    refine ⟨(vt.adoptCode hf (ht ▸ hread) (pa address codeHash hp code hread)
      (pv.ne_empty (nonempty hf) hp)).1, ?_⟩
    funext hash
    rw [getCode_adoptCode, ht]
  -- Clearing the pending code hashes changes no account, code or write.
  · intro t ⟨vt, ht⟩
    exact ⟨vt.of_sameWrites ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl, ht⟩

end Pending

/-- From Spurious Dragon, the message of a transaction keeps the rebuild property. -/
theorem processMessageCall_rebuildState [LawfulGasMeter Meter]
    -- The fork is Spurious Dragon or later.
    (hfork : .spuriousDragon ≤ fork) {block : BlockState}
    {chainId : Nat}
    {message : Message fork} {state : TransactionState} {substate : Substate}
    {auths : List Authorization} {paid : Std.ExtTreeSet Address} {output : CallOutput}
    (apart : .hegota ≤ fork → IndicatorsApart auths state)
    (hpending : .hegota ≤ fork → state.pendingCode = ∅)
    (nonempty : .hegota ≤ fork → IndicatorsNotEmpty)
    -- The state has the rebuild property on the block.
    (valid : RebuildState fork block state)
    -- A call runs at its recipient, as the message of a transaction does.
    (htarget : ∀ target, message.target = some target → message.currentTarget = target)
    (h : processMessageCall (Meter := Meter) chainId message state substate auths paid =
      .ok output) :
    -- The state after the message has the rebuild property.
    RebuildState fork block output.state := by
  rcases processMessageCall_ok_cases h with
    ⟨_, _, _, _, hs⟩ | ⟨first, hprep, hcase⟩
  · rw [hs]
    exact valid.of_sameWrites (SameWrites.withReadsOf _ _) rfl rfl
  obtain ⟨vfirst, -, hdep, hcode⟩ :=
    prepareFirstFrame_rebuildState_of_caller apart valid htarget hprep
  -- From Hegotá, the first frame holds no pending code hash.
  have hempty : .hegota ≤ fork → first.state.pendingCode = ∅ := fun hf =>
    (pendingCode_prepareFirstFrame hprep).trans (hpending hf)
  have vpend : .hegota ≤ fork → PendingCodesValid first.state ∧ PendingApart first.state :=
    fun hf => ⟨pendingCodesValid_of_pendingCode_eq_empty (hempty hf), fun _ _ hp => by
      simp [hempty hf] at hp⟩
  -- A successful end writes the pending code hashes.
  have hframe : ∀ {evm : Evm fork Meter} {r : Nat} {t : Std.ExtTreeSet Address},
      RebuildState fork block evm.state →
      (.hegota ≤ fork → PendingCodesValid evm.state ∧ PendingApart evm.state) →
      RebuildState fork block (CallOutput.ofFrame evm r t).state := by
    intro evm r t v p
    rw [state_ofFrame]
    split
    · exact v
    · exact v.writePendingCode_of p nonempty
  rcases hcase with ⟨hnone, evm, _, hrun, hs⟩ | ⟨_, hsome, evm, _, hrun, hs⟩
  · rw [hs]
    exact hframe (processCreateMessage_rebuildState hfork vfirst (hdep hnone) hrun).1
      fun hf => ⟨pendingCodesValid_processCreateMessage hrun (vpend hf).1,
        ((processMessage_apartKept _).2 _ _ _ _ _ rfl _ hrun).2 hf (vpend hf).2⟩
  · rw [hs]
    have hne : message.target ≠ none := by rw [hsome]; exact Option.some_ne_none _
    exact hframe (processMessage_rebuildState hfork vfirst (hcode hne) hrun).1
      fun hf => ⟨pendingCodesValid_processMessage hrun (vpend hf).1,
        ((processMessage_apartKept _).1 _ _ _ _ _ rfl _ hrun).2 hf (vpend hf).2⟩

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
    (valid : RebuildEnd fork block tx)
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
    RebuildEnd fork block tx' := by
  refine ⟨hp.trans valid.blockState, fun hash code hread => valid.code hash code (hcode ▸ hread),
    fun other hempty => ?_, fun other hmem => ?_,
    ⟨fun hfork other code hn hc hv => ?_, fun hfork other hn => ?_⟩⟩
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
    exact valid.delegations.1 hfork other code hn hc hv
  · -- The wiped account holds the empty code.
    by_cases hne : other = address
    · subst hne
      rw [hhash, hcode, getCode_empty_hash]
      exact ⟨_, rfl, isValidDelegation_empty⟩
    · rw [hacc other hne, hcode]
      rw [hacc other hne] at hn
      exact valid.delegations.2 hfork other hn

/-- Deleting an account with no nonce or code in the block keeps what the end needs. -/
private theorem _root_.EthLib.Execution.Evm.RebuildEnd.destroyAccount
    {block : BlockState} {tx : TransactionState}
    {address : Address} (valid : RebuildEnd fork block tx)
    (hblock : ¬HasNonceOrCode (TransactionState.ofBlock block) address) :
    RebuildEnd fork block (tx.destroyAccount address) := by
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
    {tx tx' : TransactionState} {address : Address} (valid : RebuildEnd fork block tx)
    (hblock : ¬HasNonceOrCode (TransactionState.ofBlock block) address)
    (h : tx.clearAccountPreservingBalance fork address = .ok tx') :
    RebuildEnd fork block tx' := by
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

/-- The deletions of a list of accounts keep what the end needs.

Each account in the list had no nonce or code in the block. -/
private theorem foldlM_delete_rebuildEnd {block : BlockState} {l : List Address}
    (hblock : ∀ address ∈ l, ¬HasNonceOrCode (TransactionState.ofBlock block) address) :
    ∀ {l' : List Address} {init final : TransactionState}, l' ⊆ l →
      l'.foldlM (fun state address =>
        if fork ≥ .glamsterdam then state.clearAccountPreservingBalance fork address
        else pure (state.destroyAccount address)) init = .ok final →
      RebuildEnd fork block init → RebuildEnd fork block final
  | [], _, _, _, h, valid => by
    cases h
    exact valid
  | address :: rest, _, _, hsub, h, valid => by
    obtain ⟨mid, hmid, h⟩ := bind_ok_iff.mp h
    have hplain := hblock address (hsub List.mem_cons_self)
    have vmid : RebuildEnd fork block mid := by
      split at hmid
      · exact valid.clearAccountPreservingBalance hplain hmid
      · cases hmid
        exact valid.destroyAccount hplain
    exact foldlM_delete_rebuildEnd hblock (fun x hx => hsub (List.mem_cons_of_mem _ hx)) h vmid

/-- Deleting accounts with no nonce or code in the block keeps what a transaction end needs. -/
theorem deleteMarkedAccounts_rebuildEnd {block : BlockState} {state state' : TransactionState}
    {marked : Std.ExtTreeSet Address} (valid : RebuildEnd fork block state)
    (hblock : ∀ address ∈ marked, ¬HasNonceOrCode (TransactionState.ofBlock block) address)
    (h : deleteMarkedAccounts fork state marked = .ok state') : RebuildEnd fork block state' := by
  unfold deleteMarkedAccounts at h
  rw [Std.ExtTreeSet.foldlM_eq_foldlM_toList] at h
  exact foldlM_delete_rebuildEnd (l := marked.toList)
    (fun address hmem => hblock address (Std.ExtTreeSet.mem_toList.mp hmem))
    (List.Subset.refl _) h valid

/-- Deleting the accounts of a transaction keeps what its end needs.

Each account to delete must be one that the transaction created, as it is from Dencun.

No account may be touched, as from Paris. -/
theorem deleteAccounts_rebuildEnd {block : BlockState}
    {state state' : TransactionState} {output : CallOutput}
    -- The state has the rebuild property on the block.
    (valid : RebuildState fork block state)
    -- Each account to delete is one that the transaction created, as it is from Dencun.
    (hcreated : ∀ address ∈ output.accountsToDelete, address ∈ state.createdAccounts)
    -- No account is touched, as from Paris.
    (htouched : ∀ address, address ∉ output.touchedAccounts)
    -- The deletions give the state `state'`.
    (h : deleteAccounts fork state output = .ok state') :
    -- The state after the deletions keeps what the end needs, though a balance may go.
    RebuildEnd fork block state' := by
  unfold deleteAccounts at h
  obtain ⟨deleted, hdeleted, h⟩ := bind_ok_iff.mp h
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  -- Each account to delete was created in the transaction.
  --
  -- So it had no nonce or code in the block.
  have vdel := deleteMarkedAccounts_rebuildEnd valid.toRebuildEnd
    (fun address hmem => valid.created address (hcreated address hmem)) hdeleted
  -- No account is touched, so no touched empty account goes.
  have hnil : output.touchedAccounts.toList = [] := by
    cases hl : output.touchedAccounts.toList with
    | nil => rfl
    | cons x rest =>
      have hx : x ∈ output.touchedAccounts.toList := by rw [hl]; exact List.mem_cons_self
      exact absurd (Std.ExtTreeSet.mem_toList.mp hx) (htouched x)
  rw [hnil]
  unfold TransactionState.destroyTouchedEmptyAccounts
  split
  · exact vdel
  · exact vdel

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
    (delegations : DelegationsHaveNonce fork (.ofBlock block))
    -- The nonce of the sender is not the greatest nonce of EIP-2681.
    (guard : ((TransactionState.ofBlock block).getAccount included.sender).nonce ≠ MAX_NONCE)
    -- The run takes its steps with these values.
    (h : TransactionRun Meter env block included tx out target bought message output settled) :
    -- After the purchase of gas, the state has the rebuild property.
    RebuildState fork block bought ∧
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

/-- Buying gas keeps every code read, since it raises a nonce and takes a fee. -/
theorem getCode_buyGas {env : BlockEnvironment fork} {state state' : TransactionState}
    {sender : Address} {tx : Transaction} (h : buyGas env state sender tx = .ok state') :
    state'.getCode = state.getCode := by
  unfold buyGas at h
  obtain ⟨mid, h1, h2⟩ := bind_ok_iff.mp h
  exact (TransactionState.getCode_modifyState h2).trans (TransactionState.getCode_modifyState h1)

/-- Buying gas keeps the indicators apart from the codes read. -/
theorem IndicatorsApart.buyGas {env : BlockEnvironment fork} {state state' : TransactionState}
    {sender : Address} {tx : Transaction} {auths : List Authorization}
    (apart : IndicatorsApart auths state) (h : buyGas env state sender tx = .ok state') :
    IndicatorsApart auths state' := by
  unfold IndicatorsApart
  rw [getCode_buyGas h]
  exact apart

/-- From Dencun, a run of a transaction with any gas meter keeps what its end needs.

From Hegotá, no indicator of EIP-7851 may have the hash of the empty code. -/
private theorem runTransaction_rebuildEnd [LawfulGasMeter Meter]
    -- The fork is Dencun or later.
    (hfork : .dencun ≤ fork)
    {env : BlockEnvironment fork} {block : BlockState}
    {included : Included}
    {tx : Transaction} {output : TransactionOutput}
    (apart : .hegota ≤ fork → IndicatorsApart tx.authorizations (.ofBlock block))
    (nonempty : .hegota ≤ fork → IndicatorsNotEmpty)
    -- Each code read in the block state has its Keccak-256 hash.
    (code : ∀ hash code, (TransactionState.ofBlock block).getCode hash = .ok code →
      keccak256 code = hash)
    -- That state holds no delegation indicator at an account with nonce 0.
    (delegations : DelegationsHaveNonce fork (.ofBlock block))
    -- The nonce of the sender is not the greatest nonce of EIP-2681.
    (guard : ((TransactionState.ofBlock block).getAccount included.sender).nonce ≠ MAX_NONCE)
    -- The run with the meter gives `output`.
    (h : runTransaction Meter env block included tx = .ok output) :
    -- The state at the end keeps what the end of a transaction needs.
    RebuildEnd fork block output.state := by
  obtain ⟨target, bought, message, out, settled, hrun⟩ := runTransaction_eq_ok h
  -- Buying the gas keeps the rebuild property of the state on its block.
  obtain ⟨vb, -, htarget⟩ := hrun.messageReady code delegations guard
  have plain := hrun.plain (allocateGas fork tx included.intrinsicGas).reservoir
  obtain ⟨-, hBought, -, hOutput, -, hSettle, hDeleted⟩ := hrun
  -- So do its authorizations and its message, on the codes of the block state.
  have vout := processMessageCall_rebuildState (Nat.le_trans (by decide) hfork)
    (fun hfork => (apart hfork).buyGas hBought)
    (fun _ => pendingCode_buyGas hBought) nonempty
    (message := { message with reservoir := (allocateGas fork tx included.intrinsicGas).reservoir })
    vb htarget hOutput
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

That state must hold no delegation at an account with nonce 0.

From Hegotá, no code that it returns may collide with an indicator that the transaction lists.

From Hegotá, no indicator of EIP-7851 may have the hash of the empty code. -/
theorem processTransaction_rebuildEnd (hfork : .dencun ≤ fork)
    {env : BlockEnvironment fork}
    {block : BlockState} {included : Included} {tx : Transaction} {output : TransactionOutput}
    (apart : .hegota ≤ fork → IndicatorsApart tx.authorizations (.ofBlock block))
    (nonempty : .hegota ≤ fork → IndicatorsNotEmpty)
    (code : ∀ hash code, (TransactionState.ofBlock block).getCode hash = .ok code →
      keccak256 code = hash)
    (delegations : DelegationsHaveNonce fork (.ofBlock block))
    -- The transaction runs to `output`.
    (h : processTransaction env block included tx = .ok output)
    -- The nonce of the sender is not the greatest nonce of EIP-2681.
    (guard : ((TransactionState.ofBlock block).getAccount included.sender).nonce ≠ MAX_NONCE) :
    RebuildEnd fork block output.state := by
  rw [processTransaction_unfold] at h
  split at h
  · exact runTransaction_rebuildEnd hfork apart nonempty code delegations guard h
  · exact runTransaction_rebuildEnd hfork apart nonempty code delegations guard h

end EthLib.Execution.Transactions
