module

public import EthLib.Base.Except
public import EthLib.Base.Proofs.MapM
public import EthLib.Execution.Proofs.Evm.Call.Delegation
public import EthLib.Execution.Proofs.Evm.Gas.StateGas
public import EthLib.Execution.Proofs.State.CodeAvailability
public import EthLib.Execution.Proofs.State.Frame
public import EthLib.Execution.Proofs.State.Tracker
public import EthLib.Execution.Transactions.Authorization

/-!
# Proofs: the authorizations of a set code transaction

The theorems say what an authorization does to its authority and to the other accounts.

They also say what it does to the gas meter and to the refund.

They then say when the authorizations of a list succeed, and what one authority holds after them.

They also say that an authorization repeated right after itself changes nothing.
-/

@[expose] public section

namespace EthLib.Execution.Transactions

open EthLib.Base
open EthLib.Cryptography.Secp256k1
open EthLib.Execution.Evm (GasMeter delegatedAddress delegatedAddress_delegationIndicator
  isValidDelegation)
open EthLib.Execution.Evm.GasCosts (ACCOUNT_WRITE AUTH_BASE_STATE_GAS NEW_ACCOUNT_STATE_GAS)
open EthLib.Execution.State (EMPTY_CODE_HASH TransactionState)
open EthLib.Execution.State.TransactionState

variable {fork : Fork} {chainId : Nat} {Meter : Type} [GasMeter Meter]
  {done done' : Delegations Meter} {auth : Authorization} {authority : Address}

/-! ## The code an authorization sets -/

/-- An authorization to the zero address sets no code. -/
theorem delegationCode_of_eq_null (h : auth.address = NULL_ADDRESS) :
    delegationCode auth = .empty := by
  simp only [delegationCode, h, ↓reduceIte]

/-- The code an authorization to another address sets delegates to that address. -/
theorem delegatedAddress_delegationCode (h : auth.address ≠ NULL_ADDRESS) :
    delegatedAddress (delegationCode auth) = some auth.address := by
  simp only [delegationCode, h, ↓reduceIte]
  exact delegatedAddress_delegationIndicator _

/-! ## A valid authorization -/

/-- Taking an authorization sets the code of the authority and adds one to its nonce. -/
theorem delegate_eq_ok {state state' : TransactionState} {refund : Nat}
    -- Taking the authorization leaves the state `state'` and the refund `refund`.
    (h : delegate fork state authority auth = .ok (state', refund)) :
    -- Up to BPO5, the refund is 12500 when the authority has an account; otherwise it is 0.
    refund = (if fork < .glamsterdam ∧ state.accountExists authority then 12500 else 0) ∧
      -- The authority keeps its balance, adds one to its nonce and takes the hash of the new code.
      state'.getAccount authority = { state.getAccount authority with
        nonce := (state.getAccount authority).nonce + 1
        codeHash := Cryptography.Hash.Keccak.keccak256 (delegationCode auth) } ∧
      -- Every other address keeps its account, or its absence of one.
      ∀ other, other ≠ authority →
        state'.getAccountOptional other = state.getAccountOptional other := by
  obtain ⟨coded, hcode, h⟩ := bind_ok_iff.mp h
  obtain ⟨bumped, hnonce, h⟩ := bind_ok_iff.mp h
  cases h
  obtain ⟨hcode_self, -⟩ := getAccount_setCode hcode
  obtain ⟨hnonce_self, -⟩ := getAccount_incrementNonce hnonce
  refine ⟨rfl, ?_, fun other hne =>
    ((sameOutside_setCode hcode).trans (sameOutside_incrementNonce hnonce) other
      (by simpa using hne)).1⟩
  rw [hnonce_self, hcode_self]

/-- Taking an authorization leaves every other address with or without an account as before.

So it changes no refund of a later authorization for another authority. -/
theorem accountExists_delegate_of_ne {state state' : TransactionState} {refund : Nat}
    {other : Address} (h : delegate fork state authority auth = .ok (state', refund))
    (hne : other ≠ authority) : state'.accountExists other = state.accountExists other := by
  simp only [accountExists, (delegate_eq_ok h).2.2 other hne]

/-- Taking an authorization never fails.

Up to BPO5, the refund is 12500 exactly when the authority has an account. -/
theorem delegate_isOk (state : TransactionState) :
    ∃ state', delegate fork state authority auth = .ok (state',
      if fork < .glamsterdam ∧ state.accountExists authority then 12500 else 0) := by
  obtain ⟨coded, hcode⟩ := setCode_isOk fork state authority (delegationCode auth)
  obtain ⟨bumped, hnonce⟩ := incrementNonce_isOk fork coded authority
  exact ⟨bumped, by simp only [delegate, hcode, hnonce, bind, Except.bind, pure, Except.pure]; rfl⟩

/-- Taking an authorization changes no account, storage or transient storage but the authority's.

It also keeps the block state. -/
theorem sameOutside_delegate {state state' : TransactionState} {refund : Nat}
    (h : delegate fork state authority auth = .ok (state', refund)) :
    SameOutside [authority] state state' ∧ state'.blockState = state.blockState := by
  obtain ⟨coded, hcode, h⟩ := bind_ok_iff.mp h
  obtain ⟨bumped, hnonce, h⟩ := bind_ok_iff.mp h
  cases h
  exact ⟨((sameOutside_setCode hcode).trans (sameOutside_incrementNonce hnonce)).mono (by simp),
    (blockState_incrementNonce hnonce).trans (blockState_setCode hcode)⟩

/-- Taking an authorization keeps the code under every hash but the hash of the code it sets. -/
theorem getCode_delegate_of_ne {state state' : TransactionState} {refund : Nat}
    (h : delegate fork state authority auth = .ok (state', refund)) {codeHash : Hash32}
    (hne : codeHash ≠ Cryptography.Hash.Keccak.keccak256 (delegationCode auth)) :
    state'.getCode codeHash = state.getCode codeHash := by
  obtain ⟨coded, hcode, h⟩ := bind_ok_iff.mp h
  obtain ⟨bumped, hnonce, h⟩ := bind_ok_iff.mp h
  cases h
  rw [getCode_modifyState hnonce, getCode_setCode_of_ne hcode hne]

/-- Taking an authorization stores the code it sets under the hash of that code.

The hash must differ from the hash of the empty code. -/
theorem getCode_delegate_self {state state' : TransactionState} {refund : Nat}
    (h : delegate fork state authority auth = .ok (state', refund))
    (hne : Cryptography.Hash.Keccak.keccak256 (delegationCode auth) ≠ EMPTY_CODE_HASH) :
    state'.getCode (Cryptography.Hash.Keccak.keccak256 (delegationCode auth)) =
      .ok (delegationCode auth) := by
  obtain ⟨coded, hcode, h⟩ := bind_ok_iff.mp h
  obtain ⟨bumped, hnonce, h⟩ := bind_ok_iff.mp h
  cases h
  rw [getCode_modifyState hnonce, getCode_setCode_self hcode hne]

/-! ## What an authorization pays -/

/-- Up to BPO5, an accepted authorization pays nothing before it applies. -/
theorem payAuthorization_of_lt_glamsterdam (hfork : fork < .glamsterdam) :
    payAuthorization fork done authority auth = .ok done := by
  have hpre : ¬fork ≥ .glamsterdam := Nat.not_le_of_lt hfork
  simp only [payAuthorization, hpre, ↓reduceIte]

/-- From Glamsterdam, an authorization pays exactly when its charge succeeds. -/
theorem payAuthorization_eq_ok_iff
    -- The fork is Glamsterdam or later.
    (hfork : .glamsterdam ≤ fork) :
    -- The authorization pays and leaves `done'`.
    payAuthorization fork done authority auth = .ok done' ↔
      -- That holds exactly when its charge succeeds with a meter `meter`.
      ∃ meter, chargeAuthorization done authority auth = .ok meter ∧
        -- Then `done'` keeps the state, the accesses and the refund, and takes that meter.
        done' = { done with
          meter
          -- The write to the authority is recorded as paid.
          paidWrites := done.paidWrites.insert authority
          -- The authority is recorded as delegated unless the authorization is to the zero address.
          delegated := if auth.address ≠ NULL_ADDRESS then done.delegated.insert authority
            else done.delegated } := by
  simp only [payAuthorization, hfork, ↓reduceIte]
  constructor
  · intro h
    obtain ⟨meter, hmeter, h⟩ := bind_ok_iff.mp h
    cases h
    exact ⟨meter, hmeter, rfl⟩
  · rintro ⟨meter, hmeter, rfl⟩
    simp only [hmeter, bind, Except.bind, pure, Except.pure]

/-- The payment of an authorization keeps the state, the accesses and the refund, at every fork. -/
theorem state_payAuthorization (h : payAuthorization fork done authority auth = .ok done') :
    done'.state = done.state ∧ done'.accessed = done.accessed ∧ done'.refund = done.refund := by
  by_cases hfork : .glamsterdam ≤ fork
  · obtain ⟨meter, -, rfl⟩ := (payAuthorization_eq_ok_iff hfork).mp h
    exact ⟨rfl, rfl, rfl⟩
  · rw [payAuthorization_of_lt_glamsterdam (Nat.lt_of_not_le hfork), Except.ok.injEq] at h
    subst h
    exact ⟨rfl, rfl, rfl⟩

/-- From Glamsterdam, an authorization that pays records the write to its authority as paid.

It also records the authority as delegated when it sets a delegation indicator.

So a later authorization for the same authority pays neither again. -/
theorem mem_payAuthorization (hfork : .glamsterdam ≤ fork)
    (h : payAuthorization fork done authority auth = .ok done') :
    authority ∈ done'.paidWrites ∧
      (auth.address ≠ NULL_ADDRESS → authority ∈ done'.delegated) ∧
      done'.state = done.state := by
  obtain ⟨_, -, rfl⟩ := (payAuthorization_eq_ok_iff hfork).mp h
  refine ⟨Std.ExtTreeSet.mem_insert_self, fun hset => ?_, rfl⟩
  simp only [ne_eq, hset, not_false_eq_true, ↓reduceIte]
  exact Std.ExtTreeSet.mem_insert_self

/-- From Glamsterdam, an existing authority whose write and indicator are paid pays nothing more.

The authority's code before the transaction must be readable. -/
theorem meter_payAuthorization_of_paid {code : ByteArray} (hfork : .glamsterdam ≤ fork)
    (hexists : done.state.accountExists authority = true)
    (hpaid : authority ∈ done.paidWrites)
    (hset : auth.address = NULL_ADDRESS ∨ authority ∈ done.delegated)
    (hcode : done.state.getCode (done.state.getPreStateAccount authority).codeHash = .ok code) :
    ∃ done', payAuthorization fork done authority auth = .ok done' ∧ done'.meter = done.meter := by
  rcases hset with hnull | hdel
  · simp [payAuthorization, chargeAuthorization, hfork, hexists, hpaid, hcode, hnull,
      Except.mapError, bind, Except.bind, pure, Except.pure]
  · simp [payAuthorization, chargeAuthorization, hfork, hexists, hpaid, hcode, hdel,
      Except.mapError, bind, Except.bind, pure, Except.pure]

/-- A record of a read changes no answer of an authority. -/
theorem authorityAccepts_recordAccountRead (state : TransactionState) (address : Address) :
    authorityAccepts (state.recordAccountRead address) authority auth =
      authorityAccepts state authority auth := rfl

/-- An accepted authorization reads and accesses the authority, pays, delegates and refunds. -/
theorem applyAuthorization_of_accepts_of_pay {paid : Delegations Meter}
    -- The authorization names this chain or every chain, with a nonce below 2^64 - 1.
    (hscope : authorizationInScope chainId auth = true)
    -- Its signature recovers to `authority`.
    (hrecover : recoverAuthority auth = some authority)
    -- The authority accepts it: its code is empty or an indicator, and the nonces match.
    (haccept : authorityAccepts done.state authority auth = .ok true)
    -- The payment, from the delegations with the read and access of the authority, leaves `paid`.
    (hpay : payAuthorization fork { done with
      state := done.state.recordAccountRead authority
      accessed := done.accessed.insert authority } authority auth = .ok paid) :
    -- It delegates in `paid` and adds the refund; an error comes with the state that has the read.
    applyAuthorization fork chainId done auth =
      ((delegate fork paid.state authority auth).mapError
          fun e => (.state e, done.state.recordAccountRead authority)).map
        fun (state, refund) => { paid with state := state, refund := paid.refund + refund } := by
  simp only [applyAuthorization, hscope, hrecover, ↓reduceIte, authorityAccepts_recordAccountRead,
    haccept, hpay, Except.mapError, bind, Except.bind]
  cases delegate fork paid.state authority auth <;> rfl

/-- An accepted authorization whose payment fails stops the authorizations with that error. -/
theorem applyAuthorization_of_payAuthorization_error {e : Evm.EvmError}
    -- The authorization names this chain or every chain, with a nonce below 2^64 - 1.
    (hscope : authorizationInScope chainId auth = true)
    -- Its signature recovers to `authority`.
    (hrecover : recoverAuthority auth = some authority)
    -- The authority accepts it: its code is empty or an indicator, and the nonces match.
    (haccept : authorityAccepts done.state authority auth = .ok true)
    -- The payment, from the delegations with the read and the access of the authority, fails.
    (hpay : payAuthorization fork { done with
      state := done.state.recordAccountRead authority
      accessed := done.accessed.insert authority } authority auth = .error e) :
    -- The authorization fails with that error and the state that has the read of the authority.
    applyAuthorization fork chainId done auth =
      .error (e, done.state.recordAccountRead authority) := by
  simp only [applyAuthorization, hscope, hrecover, ↓reduceIte, authorityAccepts_recordAccountRead,
    haccept, hpay, Except.mapError, bind, Except.bind]

/-- An authority whose code cannot be read stops the authorizations with that error.

The error comes with the state that has the read of the authority. -/
theorem applyAuthorization_of_authorityAccepts_error {e : State.StateError}
    (hscope : authorizationInScope chainId auth = true)
    (hrecover : recoverAuthority auth = some authority)
    (haccept : authorityAccepts done.state authority auth = .error e) :
    applyAuthorization fork chainId done auth =
      .error (.state e, done.state.recordAccountRead authority) := by
  have hread : authorityAccepts (done.state.recordAccountRead authority) authority auth =
      .error e := haccept
  simp only [applyAuthorization, hscope, hrecover, ↓reduceIte, hread, Except.mapError, bind,
    Except.bind]
  rfl

/-- Up to BPO5, an accepted authorization accesses and delegates the authority, and refunds. -/
theorem applyAuthorization_of_accepts
    -- The fork is before Glamsterdam.
    (hfork : fork < .glamsterdam)
    -- The authorization names this chain or every chain, with a nonce below 2^64 - 1.
    (hscope : authorizationInScope chainId auth = true)
    -- Its signature recovers to `authority`.
    (hrecover : recoverAuthority auth = some authority)
    -- The authority accepts it: its code is empty or an indicator, and the nonces match.
    (haccept : authorityAccepts done.state authority auth = .ok true) :
    -- It reads, accesses and delegates the authority and adds the refund; errors carry the read.
    applyAuthorization fork chainId done auth =
      ((delegate fork (done.state.recordAccountRead authority) authority auth).mapError
          fun e => (.state e, done.state.recordAccountRead authority)).map
        fun (state, refund) =>
          { done with
            state := state
            accessed := done.accessed.insert authority
            refund := done.refund + refund } := by
  rw [applyAuthorization_of_accepts_of_pay hscope hrecover haccept
    (payAuthorization_of_lt_glamsterdam hfork)]

/-- Up to BPO5, after an accepted authorization to the zero address, the authority has no code. -/
theorem codeHash_applyAuthorization_of_eq_null (hfork : fork < .glamsterdam)
    (hscope : authorizationInScope chainId auth = true)
    (hrecover : recoverAuthority auth = some authority)
    (haccept : authorityAccepts done.state authority auth = .ok true)
    (hnull : auth.address = NULL_ADDRESS)
    (h : applyAuthorization fork chainId done auth = .ok done') :
    (done'.state.getAccount authority).codeHash = EMPTY_CODE_HASH := by
  rw [applyAuthorization_of_accepts hfork hscope hrecover haccept] at h
  cases hdelegate : delegate fork (done.state.recordAccountRead authority) authority auth with
  | error e => simp [hdelegate, Except.map, Except.mapError] at h
  | ok result =>
    simp only [hdelegate, Except.map, Except.mapError, Except.ok.injEq] at h
    subst h
    rw [(delegate_eq_ok hdelegate).2.1, delegationCode_of_eq_null hnull]
    rfl

/-- Up to BPO5, an accepted authorization refunds 12500 exactly when its authority exists. -/
theorem refund_applyAuthorization_of_accepts (hfork : fork < .glamsterdam)
    (hscope : authorizationInScope chainId auth = true)
    (hrecover : recoverAuthority auth = some authority)
    (haccept : authorityAccepts done.state authority auth = .ok true)
    (h : applyAuthorization fork chainId done auth = .ok done') :
    done'.refund = done.refund + if done.state.accountExists authority then 12500 else 0 := by
  rw [applyAuthorization_of_accepts hfork hscope hrecover haccept] at h
  cases hdelegate : delegate fork (done.state.recordAccountRead authority) authority auth with
  | error e => simp [hdelegate, Except.map, Except.mapError] at h
  | ok result =>
    simp only [hdelegate, Except.map, Except.mapError, Except.ok.injEq] at h
    subst h
    rw [(delegate_eq_ok hdelegate).1]
    simp only [hfork, true_and]
    rfl

/-! ## The ranges of the parity of `y`, `r` and `s`

Here `n` is the order of the secp256k1 group. -/

/-- A parity of `y` above 1 names no authority. -/
theorem recoverAuthority_yParity_gt (h : 1 < auth.yParity.toNat) :
    recoverAuthority auth = none := by
  have hy : ¬ (auth.yParity.toNat < 2 ∧ 0 < auth.r.toNat ∧ auth.r.toNat < Fn.modulus ∧
      0 < auth.s.toNat ∧ Ecdsa.isLowS auth.s.toNat = true) := by omega
  simp only [recoverAuthority, hy, ↓reduceIte]

/-- A first integer of 0 names no authority. -/
theorem recoverAuthority_r_zero (h : auth.r.toNat = 0) :
    recoverAuthority auth = none := by
  have hr : ¬ (auth.yParity.toNat < 2 ∧ 0 < auth.r.toNat ∧ auth.r.toNat < Fn.modulus ∧
      0 < auth.s.toNat ∧ Ecdsa.isLowS auth.s.toNat = true) := by omega
  simp only [recoverAuthority, hr, ↓reduceIte]

/-- A first integer of `n` or more names no authority. -/
theorem recoverAuthority_r_ge (h : Fn.modulus ≤ auth.r.toNat) :
    recoverAuthority auth = none := by
  have hr : ¬ (auth.yParity.toNat < 2 ∧ 0 < auth.r.toNat ∧ auth.r.toNat < Fn.modulus ∧
      0 < auth.s.toNat ∧ Ecdsa.isLowS auth.s.toNat = true) := by omega
  simp only [recoverAuthority, hr, ↓reduceIte]

/-- A first integer outside `[1, n - 1]` names no authority. -/
theorem recoverAuthority_r_out (h : auth.r.toNat = 0 ∨ Fn.modulus ≤ auth.r.toNat) :
    recoverAuthority auth = none :=
  h.elim recoverAuthority_r_zero recoverAuthority_r_ge

/-- A second integer of 0 names no authority. -/
theorem recoverAuthority_s_zero (h : auth.s.toNat = 0) :
    recoverAuthority auth = none := by
  have hs : ¬ (auth.yParity.toNat < 2 ∧ 0 < auth.r.toNat ∧ auth.r.toNat < Fn.modulus ∧
      0 < auth.s.toNat ∧ Ecdsa.isLowS auth.s.toNat = true) := by omega
  simp only [recoverAuthority, hs, ↓reduceIte]

/-- A second integer above `n / 2` names no authority. -/
theorem recoverAuthority_high_s (h : Fn.modulus / 2 < auth.s.toNat) :
    recoverAuthority auth = none := by
  have hs : ¬ (auth.yParity.toNat < 2 ∧ 0 < auth.r.toNat ∧ auth.r.toNat < Fn.modulus ∧
      0 < auth.s.toNat ∧ Ecdsa.isLowS auth.s.toNat = true) := by
    simp only [Ecdsa.isLowS, decide_eq_true_eq]
    omega
  simp only [recoverAuthority, hs, ↓reduceIte]

/-! ## A skipped authorization -/

/-- An authorization in scope has a nonce below `2^64 - 1`, the bound of EIP-2681. -/
theorem nonce_lt_of_authorizationInScope (h : authorizationInScope chainId auth = true) :
    auth.nonce < State.MAX_NONCE := by
  simp only [authorizationInScope, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.2

/-- An authorization out of scope, such as one with a nonce of `2^64 - 1`, changes nothing. -/
theorem applyAuthorization_of_not_inScope (h : authorizationInScope chainId auth = false) :
    applyAuthorization fork chainId done auth = .ok done := by
  simp only [applyAuthorization, h, Bool.false_eq_true, ↓reduceIte]

/-- An authorization for another chain changes nothing. -/
theorem applyAuthorization_of_chainId_ne (hzero : auth.chainId.toNat ≠ 0)
    (hchain : auth.chainId.toNat ≠ chainId) :
    applyAuthorization fork chainId done auth = .ok done :=
  applyAuthorization_of_not_inScope (by simp [authorizationInScope, hzero, hchain])

/-- An authorization with no valid signature changes nothing. -/
theorem applyAuthorization_of_recoverAuthority_none (h : recoverAuthority auth = none) :
    applyAuthorization fork chainId done auth = .ok done := by
  unfold applyAuthorization
  split <;> simp only [h]

/-- A parity of `y`, an `r` or an `s` out of range changes nothing. -/
theorem applyAuthorization_of_out_of_range
    (h : 1 < auth.yParity.toNat ∨ auth.r.toNat = 0 ∨ Fn.modulus ≤ auth.r.toNat ∨
      auth.s.toNat = 0 ∨ Fn.modulus / 2 < auth.s.toNat) :
    applyAuthorization fork chainId done auth = .ok done := by
  apply applyAuthorization_of_recoverAuthority_none
  rcases h with hy | hr | hr | hs0 | hshigh
  · exact recoverAuthority_yParity_gt hy
  · exact recoverAuthority_r_out (.inl hr)
  · exact recoverAuthority_r_out (.inr hr)
  · exact recoverAuthority_s_zero hs0
  · exact recoverAuthority_high_s hshigh

/-- A parity of `y`, an `r` or an `s` out of range leaves the state and its records as they were. -/
theorem eq_of_applyAuthorization_of_out_of_range
    (h : 1 < auth.yParity.toNat ∨ auth.r.toNat = 0 ∨ Fn.modulus ≤ auth.r.toNat ∨
      auth.s.toNat = 0 ∨ Fn.modulus / 2 < auth.s.toNat)
    (happly : applyAuthorization fork chainId done auth = .ok done') :
    done' = done := by
  rw [applyAuthorization_of_out_of_range h, Except.ok.injEq] at happly
  exact happly.symm

/-- An authorization that its authority refuses only marks the authority as accessed and read. -/
theorem applyAuthorization_of_refused (hscope : authorizationInScope chainId auth = true)
    (hrecover : recoverAuthority auth = some authority)
    (hrefuse : authorityAccepts done.state authority auth = .ok false) :
    applyAuthorization fork chainId done auth =
      .ok { done with
        state := done.state.recordAccountRead authority
        accessed := done.accessed.insert authority } := by
  simp only [applyAuthorization, hscope, hrecover, ↓reduceIte, authorityAccepts_recordAccountRead,
    hrefuse, Except.mapError, bind, Except.bind, Bool.false_eq_true, pure, Except.pure]

/-- An authority whose code can be read refuses an authorization with another nonce. -/
theorem authorityAccepts_of_nonce_ne {state : TransactionState} {code : ByteArray}
    (hcode : state.getCode (state.getAccount authority).codeHash = .ok code)
    (hnonce : (state.getAccount authority).nonce ≠ auth.nonce) :
    authorityAccepts state authority auth = .ok false := by
  simp [authorityAccepts, getAccountCode, hcode, hnonce, bind, Except.bind, pure, Except.pure]

/-- An authorization with a wrong nonce only marks its authority as accessed and read. -/
theorem applyAuthorization_of_nonce_ne {code : ByteArray}
    -- The authorization names this chain or every chain, with a nonce below 2^64 - 1.
    (hscope : authorizationInScope chainId auth = true)
    -- Its signature recovers to `authority`.
    (hrecover : recoverAuthority auth = some authority)
    -- The code of the authority is readable; a missing code makes the authorization fail instead.
    (hcode : done.state.getCode (done.state.getAccount authority).codeHash = .ok code)
    -- The nonce of the authority differs from the nonce of the authorization.
    (hnonce : (done.state.getAccount authority).nonce ≠ auth.nonce) :
    -- The authorization succeeds, with the read and the access of the authority as its only change.
    applyAuthorization fork chainId done auth =
      .ok { done with
        state := done.state.recordAccountRead authority
        accessed := done.accessed.insert authority } :=
  applyAuthorization_of_refused hscope hrecover (authorityAccepts_of_nonce_ne hcode hnonce)

/-- An authority refuses every authorization when its code is neither empty nor an indicator.

Its code must be readable. -/
theorem authorityAccepts_of_code {state : TransactionState} {code : ByteArray}
    (hcode : state.getCode (state.getAccount authority).codeHash = .ok code)
    (hsize : code.size ≠ 0) (hindicator : isValidDelegation code = false) :
    authorityAccepts state authority auth = .ok false := by
  simp [authorityAccepts, getAccountCode, hcode, hsize, hindicator, bind, Except.bind, pure,
    Except.pure]

/-- An authorization whose authority has real code only marks the authority as accessed and read. -/
theorem applyAuthorization_of_code {code : ByteArray}
    -- The authorization names this chain or every chain, with a nonce below 2^64 - 1.
    (hscope : authorizationInScope chainId auth = true)
    -- Its signature recovers to `authority`.
    (hrecover : recoverAuthority auth = some authority)
    -- The code of the authority is `code`.
    (hcode : done.state.getCode (done.state.getAccount authority).codeHash = .ok code)
    -- That code is not empty.
    (hsize : code.size ≠ 0)
    -- Nor is it a delegation indicator, so it is real code.
    (hindicator : isValidDelegation code = false) :
    -- The authorization succeeds, with the read and the access of the authority as its only change.
    applyAuthorization fork chainId done auth =
      .ok { done with
        state := done.state.recordAccountRead authority
        accessed := done.accessed.insert authority } :=
  applyAuthorization_of_refused hscope hrecover (authorityAccepts_of_code hcode hsize hindicator)

/-! ## Every authorization that succeeds -/

/-- An authorization that its authority accepts pays, then delegates the authority. -/
theorem applyAuthorization_of_accepts_eq_ok
    -- The authorization succeeds and leaves `done'`.
    (h : applyAuthorization fork chainId done auth = .ok done')
    -- The authorization names this chain or every chain, with a nonce below 2^64 - 1.
    (hscope : authorizationInScope chainId auth = true)
    -- Its signature recovers to `authority`.
    (hrecover : recoverAuthority auth = some authority)
    -- The authority accepts it: its code is empty or an indicator, and the nonces match.
    (haccept : authorityAccepts done.state authority auth = .ok true) :
    -- The payment, from the delegations with the read and the access, leaves some `paid`.
    ∃ paid state refund,
      payAuthorization fork { done with
        state := done.state.recordAccountRead authority
        accessed := done.accessed.insert authority } authority auth = .ok paid ∧
      -- Taking the authorization from the state of `paid` leaves `state` and `refund`.
      delegate fork paid.state authority auth = .ok (state, refund) ∧
      -- The result is `paid` with that state and with the refund added.
      done' = { paid with state := state, refund := paid.refund + refund } := by
  cases hpay : payAuthorization fork { done with
      state := done.state.recordAccountRead authority
      accessed := done.accessed.insert authority } authority auth with
  | error e =>
    rw [applyAuthorization_of_payAuthorization_error hscope hrecover haccept hpay] at h
    cases h
  | ok paid =>
    obtain ⟨state, hdelegate⟩ := delegate_isOk (fork := fork) (authority := authority)
      (auth := auth) paid.state
    rw [applyAuthorization_of_accepts_of_pay hscope hrecover haccept hpay, hdelegate] at h
    exact ⟨paid, state, _, rfl, hdelegate, (Except.ok.inj h).symm⟩

/-- An authorization that succeeds is skipped, refused or accepted. -/
theorem applyAuthorization_cases
    -- The authorization applies and leaves `done'`.
    (h : applyAuthorization fork chainId done auth = .ok done') :
    -- A skipped authorization keeps the delegations.
    done' = done ∨
      -- Otherwise, for some `authority`, the authorization names this chain or every chain.
      ∃ authority, authorizationInScope chainId auth = true ∧
      -- Its signature recovers to `authority`.
      recoverAuthority auth = some authority ∧
      -- Either the authority refuses it.
      ((authorityAccepts done.state authority auth = .ok false ∧
          -- Then the result only marks the authority as accessed and read.
          done' = { done with
            state := done.state.recordAccountRead authority
            accessed := done.accessed.insert authority }) ∨
        -- Or the authority accepts it.
        (authorityAccepts done.state authority auth = .ok true ∧
          -- Then some `paid`, `state` and `refund` satisfy the three parts below.
          ∃ paid state refund,
            -- The payment, from the delegations with that read and access, leaves `paid`.
            payAuthorization fork { done with
              state := done.state.recordAccountRead authority
              accessed := done.accessed.insert authority } authority auth = .ok paid ∧
            -- The delegation then applies the authorization to the state of `paid`, with `refund`.
            delegate fork paid.state authority auth = .ok (state, refund) ∧
            -- The result is `paid` with the new state and with the refund added.
            done' = { paid with state := state, refund := paid.refund + refund })) := by
  cases hscope : authorizationInScope chainId auth
  · rw [applyAuthorization_of_not_inScope hscope] at h
    exact .inl (Except.ok.inj h).symm
  cases hrecover : recoverAuthority auth with
  | none =>
    rw [applyAuthorization_of_recoverAuthority_none hrecover] at h
    exact .inl (Except.ok.inj h).symm
  | some authority =>
    refine .inr ⟨authority, rfl, rfl, ?_⟩
    cases haccept : authorityAccepts done.state authority auth with
    | error e =>
      rw [applyAuthorization_of_authorityAccepts_error hscope hrecover haccept] at h
      cases h
    | ok accepts =>
      cases accepts
      · rw [applyAuthorization_of_refused hscope hrecover haccept] at h
        exact .inl ⟨rfl, (Except.ok.inj h).symm⟩
      · exact .inr ⟨rfl, applyAuthorization_of_accepts_eq_ok h hscope hrecover haccept⟩

/-! ## An address with real code

Real code is neither empty nor a delegation indicator.

An address with real code refuses every authorization, so the authorizations keep it. -/

/-- An authorization keeps an address with real code. -/
theorem applyAuthorization_keeps {address : Address} {code : ByteArray}
    -- The authorization succeeds and leaves `done'`.
    (h : applyAuthorization fork chainId done auth = .ok done')
    -- The code of the address is `code`.
    (hcode : done.state.getCode (done.state.getAccount address).codeHash = .ok code)
    -- That code is not empty.
    (hsize : code.size ≠ 0)
    -- Nor is it a delegation indicator, so it is real code.
    (hindicator : isValidDelegation code = false)
    -- The hash of the code it sets is not the address's code hash, unless Keccak-256 collides.
    (hhash : Cryptography.Hash.Keccak.keccak256 (delegationCode auth) ≠
      (done.state.getAccount address).codeHash) :
    -- The address keeps its account.
    done'.state.getAccountOptional address = done.state.getAccountOptional address ∧
      -- It keeps its storage.
      (∀ key, done'.state.getStorage address key = done.state.getStorage address key) ∧
      -- It keeps its transient storage.
      (∀ key, done'.state.getTransientStorage address key =
        done.state.getTransientStorage address key) ∧
      -- Its code stays under its hash.
      done'.state.getCode (done.state.getAccount address).codeHash = .ok code := by
  rcases applyAuthorization_cases h with rfl | ⟨authority, -, -, ⟨-, rfl⟩ |
    ⟨haccept, paid, state, refund, hpay, hdelegate, rfl⟩⟩
  · exact ⟨rfl, fun _ => rfl, fun _ => rfl, hcode⟩
  · exact ⟨rfl, fun _ => rfl, fun _ => rfl, hcode⟩
  · have hne : address ≠ authority := by
      rintro rfl
      rw [authorityAccepts_of_code hcode hsize hindicator] at haccept
      cases haccept
    obtain ⟨hstate, -, -⟩ := state_payAuthorization hpay
    obtain ⟨haccount, hstorage, htransient⟩ :=
      (sameOutside_delegate hdelegate).1 address (by simpa using hne)
    rw [hstate] at haccount hstorage htransient
    refine ⟨haccount, hstorage, htransient, ?_⟩
    -- The set code is stored under its hash, over any code with that hash, so the hashes differ.
    rw [getCode_delegate_of_ne hdelegate (Ne.symm hhash), hstate]
    exact hcode

/-- The authorizations of a list keep an address with real code. -/
theorem foldlM_applyAuthorization_keeps {address : Address} {code : ByteArray}
    -- The code is not empty.
    (hsize : code.size ≠ 0)
    -- Nor is it a delegation indicator, so it is real code.
    (hindicator : isValidDelegation code = false) :
    -- Take any list of authorizations, and any delegations at its start and at its end.
    ∀ {auths : List Authorization} {start done : Delegations Meter},
      -- The authorizations of the list succeed from `start` and leave `done`.
      auths.foldlM (applyAuthorization fork chainId) start = .ok done →
      -- The code of the address at the start is `code`.
      start.state.getCode (start.state.getAccount address).codeHash = .ok code →
      -- No authorization of the list sets a code whose hash is the code hash of the address.
      (∀ auth ∈ auths, Cryptography.Hash.Keccak.keccak256 (delegationCode auth) ≠
        (start.state.getAccount address).codeHash) →
      -- The address keeps its account.
      done.state.getAccountOptional address = start.state.getAccountOptional address ∧
        -- It keeps its storage.
        (∀ key, done.state.getStorage address key = start.state.getStorage address key) ∧
        -- It keeps its transient storage.
        (∀ key, done.state.getTransientStorage address key =
          start.state.getTransientStorage address key) ∧
        -- Its code stays under its hash.
        done.state.getCode (start.state.getAccount address).codeHash = .ok code
  | [], _, _, h, hcode, _ => by
    cases h
    exact ⟨rfl, fun _ => rfl, fun _ => rfl, hcode⟩
  | auth :: rest, start, done, h, hcode, hhash => by
    obtain ⟨next, hnext, h⟩ := bind_ok_iff.mp h
    obtain ⟨haccount, hstorage, htransient, hcode'⟩ :=
      applyAuthorization_keeps hnext hcode hsize hindicator (hhash auth List.mem_cons_self)
    have hsame : next.state.getAccount address = start.state.getAccount address := by
      simp only [getAccount, haccount]
    rw [← hsame] at hcode'
    obtain ⟨haccount', hstorage', htransient', hcode''⟩ :=
      foldlM_applyAuthorization_keeps hsize hindicator h hcode'
        (fun a ha => hsame ▸ hhash a (List.mem_cons_of_mem _ ha))
    exact ⟨haccount'.trans haccount, fun key => (hstorage' key).trans (hstorage key),
      fun key => (htransient' key).trans (htransient key), hsame ▸ hcode''⟩

/-! ## The accessed addresses -/

/-- A tuple that succeeds adds exactly its authority, once steps 1 to 3 of [EIP-7702][auth] pass.

[auth]: https://eips.ethereum.org/EIPS/eip-7702#behavior -/
theorem mem_accessed_applyAuthorization_iff {address : Address}
    (h : applyAuthorization fork chainId done auth = .ok done') :
    address ∈ done'.accessed ↔ address ∈ done.accessed ∨
      authorizationInScope chainId auth = true ∧ recoverAuthority auth = some address := by
  cases scope : authorizationInScope chainId auth
  · rw [applyAuthorization_of_not_inScope scope] at h
    cases h
    simp
  cases recovered : recoverAuthority auth with
  | none =>
    rw [applyAuthorization_of_recoverAuthority_none recovered] at h
    cases h
    simp
  | some authority =>
    -- Step 4 precedes both checks of the authority, so even a refusal adds it.
    have added : done'.accessed = done.accessed.insert authority := by
      cases accepts : authorityAccepts done.state authority auth with
      | error e =>
        rw [applyAuthorization_of_authorityAccepts_error scope recovered accepts] at h
        cases h
      | ok b =>
        cases b
        · rw [applyAuthorization_of_refused scope recovered accepts] at h
          cases h
          rfl
        · obtain ⟨paid, _, _, pay, _, rfl⟩ :=
            applyAuthorization_of_accepts_eq_ok h scope recovered accepts
          exact (state_payAuthorization pay).2.1
    rw [added, Std.ExtTreeSet.mem_insert, Std.compare_eq_iff_eq]
    simp only [Option.some.injEq, true_and, or_comm]

/-- The fold adds exactly the authorities recovered from tuples in scope. -/
theorem mem_accessed_foldlM_applyAuthorization_iff {address : Address}
    {auths : List Authorization} {start done : Delegations Meter}
    (h : auths.foldlM (applyAuthorization fork chainId) start = .ok done) :
    address ∈ done.accessed ↔ address ∈ start.accessed ∨
      ∃ auth ∈ auths, authorizationInScope chainId auth = true ∧
        recoverAuthority auth = some address := by
  induction auths generalizing start with
  | nil =>
    cases h
    simp
  | cons auth rest ih =>
    obtain ⟨next, step, tail⟩ := bind_ok_iff.mp h
    rw [ih tail, mem_accessed_applyAuthorization_iff step]
    simp only [List.mem_cons, or_and_right, exists_or, exists_eq_left, or_assoc]

/-- An authorization that succeeds keeps every accessed address. -/
theorem mem_accessed_applyAuthorization {address : Address}
    (h : applyAuthorization fork chainId done auth = .ok done') (mem : address ∈ done.accessed) :
    address ∈ done'.accessed :=
  (mem_accessed_applyAuthorization_iff h).mpr (.inl mem)

/-- The authorizations of a list that succeed keep every accessed address. -/
theorem mem_accessed_foldlM_applyAuthorization {address : Address} :
    ∀ {auths : List Authorization} {start done : Delegations Meter},
      auths.foldlM (applyAuthorization fork chainId) start = .ok done →
      address ∈ start.accessed → address ∈ done.accessed :=
  fun h mem => (mem_accessed_foldlM_applyAuthorization_iff h).mpr (.inl mem)

/-! ## The meter up to BPO5 -/

/-- Up to BPO5, an authorization keeps the meter. -/
theorem meter_applyAuthorization_of_lt_glamsterdam (hfork : fork < .glamsterdam)
    (h : applyAuthorization fork chainId done auth = .ok done') : done'.meter = done.meter := by
  rcases applyAuthorization_cases h with rfl | ⟨authority, -, -, ⟨-, rfl⟩ |
    ⟨-, paid, state, refund, hpay, -, rfl⟩⟩
  · rfl
  · rfl
  · rw [payAuthorization_of_lt_glamsterdam hfork, Except.ok.injEq] at hpay
    subst hpay
    rfl

/-- Up to BPO5, the authorizations of a list keep the meter. -/
theorem meter_foldlM_applyAuthorization_of_lt_glamsterdam (hfork : fork < .glamsterdam) :
    ∀ {auths : List Authorization} {start done : Delegations Meter},
      auths.foldlM (applyAuthorization fork chainId) start = .ok done → done.meter = start.meter :=
  fun {_ _ _} => foldlM_ok_rel (fun a b : Delegations Meter => b.meter = a.meter)
    (fun _ => rfl) (fun one two => two.trans one)
    (fun _ _ _ hstep => meter_applyAuthorization_of_lt_glamsterdam hfork hstep)

/-! ## The meter of the authorizations

A relation of meters that each charge keeps holds across the authorizations, at every fork.
-/

section Meter

variable {Q : Meter → Meter → Prop} (refl : ∀ meter, Q meter meter)
  (trans : ∀ {a b c}, Q a b → Q b c → Q a c)
  (charge : ∀ {meter after : Meter} {amount : Nat}, GasMeter.charge meter amount = .ok after →
    Q meter after)
  (chargeState : ∀ {meter after : Meter} {amount : Nat},
    GasMeter.chargeState meter amount = .ok after → Q meter after)

include refl trans charge chargeState

/-- The charge of an authorization keeps a relation of meters that each charge keeps. -/
private theorem meter_chargeAuthorization {done : Delegations Meter} {authority : Address}
    {auth : Authorization} {m : Meter} (h : chargeAuthorization done authority auth = .ok m) :
    Q done.meter m := by
  unfold chargeAuthorization at h
  dsimp only [bind, Except.bind, pure, Except.pure] at h
  repeat' split at h
  all_goals first | (cases h; done) | skip
  all_goals
    try simp only [Except.ok.injEq] at h
    try subst h
    first
    | exact refl _
    | exact chargeState h
    | exact chargeState (by assumption)
    | exact charge (by assumption)
    | exact trans (charge (by assumption)) (chargeState h)
    | exact trans (chargeState (by assumption)) (chargeState h)
    | exact trans (chargeState (by assumption)) (charge (by assumption))
    | exact trans (chargeState (by assumption)) (trans (charge (by assumption)) (chargeState h))

/-- The payment of an authorization keeps a relation of meters that each charge keeps. -/
private theorem meter_payAuthorization {done paid : Delegations Meter} {authority : Address}
    {auth : Authorization} (h : payAuthorization fork done authority auth = .ok paid) :
    Q done.meter paid.meter := by
  unfold payAuthorization at h
  split at h
  · dsimp only [bind, Except.bind, pure, Except.pure] at h
    split at h
    · cases h
    · rename_i m hm
      cases h
      exact meter_chargeAuthorization refl trans charge chargeState hm
  · cases h
    exact refl _

/-- An authorization keeps a relation of meters that each charge keeps. -/
theorem meter_applyAuthorization {chainId : Nat} {done done' : Delegations Meter}
    {auth : Authorization} (h : applyAuthorization fork chainId done auth = .ok done') :
    Q done.meter done'.meter := by
  rcases applyAuthorization_cases h with rfl | ⟨authority, -, -, ⟨-, rfl⟩ |
    ⟨-, paid, state, refund, hpay, -, rfl⟩⟩
  · exact refl _
  · exact refl _
  · exact (meter_payAuthorization refl trans charge chargeState hpay :)

/-- The authorizations keep a relation of meters that each charge keeps. -/
theorem meter_applyAuthorizations {chainId : Nat} {state : TransactionState}
    {accessed paid : Std.ExtTreeSet Address} {meter : Meter} {auths : List Authorization}
    {done : Delegations Meter}
    (h : applyAuthorizations fork chainId state accessed meter paid auths = .ok done) :
    Q meter done.meter :=
  foldlM_ok_rel (fun a b : Delegations Meter => Q a.meter b.meter)
    (fun d => refl d.meter) (fun one two => trans one two)
    (fun _ _ _ hstep => meter_applyAuthorization refl trans charge chargeState hstep) h

end Meter

/-! ## The refund of the authorizations -/

/-- An authorization adds at most 12500 gas to the refund up to BPO5, and none from Glamsterdam.

The 12500 is `PER_EMPTY_ACCOUNT_COST - PER_AUTH_BASE_COST` of step 7 of [EIP-7702][eip7702].

From Glamsterdam, [EIP-2780][eip2780] drops that refund.

[eip7702]: https://eips.ethereum.org/EIPS/eip-7702#behavior
[eip2780]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-2780.md#interactions-with-other-eips
-/
theorem refund_applyAuthorization_le {done done' : Delegations Meter} {auth : Authorization}
    -- The authorization succeeds, from `done` to `done'`.
    (h : applyAuthorization fork chainId done auth = .ok done') :
    done'.refund ≤ done.refund + if fork < .glamsterdam then 12500 else 0 := by
  rcases applyAuthorization_cases h with rfl | ⟨authority, -, -, ⟨-, rfl⟩ |
    ⟨-, paid, state, refund, hpay, hdelegate, rfl⟩⟩
  · omega
  · simp
  · -- The payment keeps the refund, and the delegation adds 12500 or 0.
    rw [(state_payAuthorization hpay).2.2, (delegate_eq_ok hdelegate).1]
    dsimp only
    split <;> split <;> simp_all

/-- The authorizations add at most 12500 gas each to the refund up to BPO5.

The 12500 is the refund of step 7 of [EIP-7702][eip7702].

From Glamsterdam, [EIP-2780][eip2780] drops that refund, so they add none.

[eip7702]: https://eips.ethereum.org/EIPS/eip-7702#behavior
[eip2780]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-2780.md#interactions-with-other-eips
-/
theorem refund_applyAuthorizations_le {state : TransactionState}
    {accessed paid : Std.ExtTreeSet Address} {meter : Meter} {auths : List Authorization}
    {done : Delegations Meter}
    -- The authorizations of the transaction succeed and leave `done`.
    (h : applyAuthorizations fork chainId state accessed meter paid auths = .ok done) :
    done.refund ≤ (if fork < .glamsterdam then 12500 else 0) * auths.length := by
  -- The fold starts with no refund, and each step adds at most the bound.
  have := foldlM_ok_le_add_sum (·.refund) (fun _ => if fork < .glamsterdam then 12500 else 0)
    (fun _ _ _ hstep => refund_applyAuthorization_le hstep) h
  simpa [List.map_const', List.sum_replicate_nat, Nat.mul_comm] using this

/-! ## The authorizations succeed

No statement here assumes anything of the recovery of an authority.

The state must hold the code of every account.

From Glamsterdam, it must also hold the code of every account before the transaction. -/

/-- Taking an authorization keeps every code that the state holds. -/
theorem exists_getCode_delegate {state state' : TransactionState} {refund : Nat}
    (h : delegate fork state authority auth = .ok (state', refund)) {codeHash : Hash32}
    (hcode : ∃ code, state.getCode codeHash = .ok code) :
    ∃ code, state'.getCode codeHash = .ok code := by
  obtain ⟨coded, hset, h⟩ := bind_ok_iff.mp h
  obtain ⟨bumped, hnonce, h⟩ := bind_ok_iff.mp h
  cases h
  rw [getCode_modifyState hnonce]
  exact exists_getCode_setCode hset hcode

/-- Taking an authorization keeps the code of every account in the state. -/
theorem hasCodes_delegate {state state' : TransactionState} {refund : Nat}
    (h : delegate fork state authority auth = .ok (state', refund)) (hcodes : HasCodes state) :
    HasCodes state' := by
  obtain ⟨coded, hset, h⟩ := bind_ok_iff.mp h
  obtain ⟨bumped, hnonce, h⟩ := bind_ok_iff.mp h
  cases h
  exact hasCodes_modifyState hnonce (hasCodes_setCode hset hcodes)
    (fun _ hbump => .inl (by cases hbump; rfl))

/-- Taking an authorization keeps the code of every account before the transaction in the state. -/
theorem hasPreCodes_delegate {state state' : TransactionState} {refund : Nat}
    (h : delegate fork state authority auth = .ok (state', refund)) (hpre : HasPreCodes state) :
    HasPreCodes state' := by
  obtain ⟨coded, hset, h⟩ := bind_ok_iff.mp h
  obtain ⟨bumped, hnonce, h⟩ := bind_ok_iff.mp h
  cases h
  exact hasPreCodes_modifyState hnonce (hasPreCodes_setCode hset hpre)

/-- An authorization keeps the code of every current account available. -/
theorem hasCodes_applyAuthorization (h : applyAuthorization fork chainId done auth = .ok done')
    (hcodes : HasCodes done.state) : HasCodes done'.state := by
  rcases applyAuthorization_cases h with rfl | ⟨authority, -, -, ⟨-, rfl⟩ |
    ⟨-, paid, state, refund, hpay, hdelegate, rfl⟩⟩
  · exact hcodes
  · exact hcodes
  · obtain ⟨hstate, -, -⟩ := state_payAuthorization hpay
    exact hasCodes_delegate hdelegate (by rw [hstate]; exact hcodes)

/-- An authorization keeps the code of every account before the transaction in the state. -/
theorem hasPreCodes_applyAuthorization (h : applyAuthorization fork chainId done auth = .ok done')
    (hpre : HasPreCodes done.state) : HasPreCodes done'.state := by
  rcases applyAuthorization_cases h with rfl | ⟨authority, -, -, ⟨-, rfl⟩ |
    ⟨-, paid, state, refund, hpay, hdelegate, rfl⟩⟩
  · exact hpre
  · exact hpre
  · obtain ⟨hstate, -, -⟩ := state_payAuthorization hpay
    exact hasPreCodes_delegate hdelegate (by rw [hstate]; exact hpre)

/-- One authorization succeeds when each payment it may make succeeds.

The state must hold the code of every account, and the result keeps that fact.

The resulting meter meets `Q` when the meter before and the meter after each payment meet it. -/
theorem applyAuthorization_isOk_of_pay (Q : Meter → Prop) (hQ : Q done.meter)
    (hcodes : HasCodes done.state)
    (hpay : ∀ authority, ∃ paid, payAuthorization fork { done with
      state := done.state.recordAccountRead authority
      accessed := done.accessed.insert authority } authority auth = .ok paid ∧ Q paid.meter) :
    ∃ done', applyAuthorization fork chainId done auth = .ok done' ∧ HasCodes done'.state ∧
      Q done'.meter := by
  cases hscope : authorizationInScope chainId auth
  · exact ⟨done, applyAuthorization_of_not_inScope hscope, hcodes, hQ⟩
  cases hrecover : recoverAuthority auth with
  | none => exact ⟨done, applyAuthorization_of_recoverAuthority_none hrecover, hcodes, hQ⟩
  | some authority =>
    obtain ⟨code, hcode⟩ := hcodes authority
    cases haccept : authorityAccepts done.state authority auth with
    | error e =>
      simp [authorityAccepts, getAccountCode, hcode, bind, Except.bind, pure, Except.pure]
        at haccept
    | ok accepts =>
      cases accepts
      · exact ⟨_, applyAuthorization_of_refused hscope hrecover haccept, hcodes, hQ⟩
      · obtain ⟨paid, hpaid, hmeter⟩ := hpay authority
        obtain ⟨hstate, -, -⟩ := state_payAuthorization hpaid
        obtain ⟨state, hdelegate⟩ := delegate_isOk (fork := fork) (authority := authority)
          (auth := auth) paid.state
        have hcodes' := hasCodes_delegate hdelegate (by rw [hstate]; exact hcodes)
        have happly := applyAuthorization_of_accepts_of_pay (chainId := chainId) hscope hrecover
          haccept hpaid
        rw [hdelegate] at happly
        exact ⟨_, happly, hcodes', hmeter⟩

/-- Whether every charge of at most the execution gas left succeeds and takes at most its amount.

It holds for a charge of execution gas and for a charge of state gas.

Neither charge raises the execution gas left. -/
def ChargesWithin (Meter : Type) [GasMeter Meter] : Prop :=
  ∀ (meter : Meter) (amount : Nat), amount ≤ GasMeter.gasLeft meter →
    (∃ after, GasMeter.charge meter amount = .ok after ∧
      GasMeter.gasLeft meter - amount ≤ GasMeter.gasLeft after ∧
      GasMeter.gasLeft after ≤ GasMeter.gasLeft meter) ∧
    (∃ after, GasMeter.chargeState meter amount = .ok after ∧
      GasMeter.gasLeft meter - amount ≤ GasMeter.gasLeft after ∧
      GasMeter.gasLeft after ≤ GasMeter.gasLeft meter)

/-- The meter of every fork up to BPO5 charges within the gas left. -/
theorem chargesWithin_nat : ChargesWithin Nat := by
  intro meter amount h
  have hlt : ¬meter < amount := Nat.not_lt_of_le h
  exact ⟨⟨meter - amount, by simp [GasMeter.charge, hlt], by simp [GasMeter.gasLeft],
      by simp [GasMeter.gasLeft]⟩,
    ⟨meter - amount, by simp [GasMeter.chargeState, hlt], by simp [GasMeter.gasLeft],
      by simp [GasMeter.gasLeft]⟩⟩

/-- The meter of EIP-8037 charges within the gas left.

A charge of state gas takes the reservoir first, so it may take less execution gas. -/
theorem chargesWithin_stateGasMeter : ChargesWithin Evm.StateGasMeter := by
  intro meter amount h
  simp only [GasMeter.gasLeft] at h ⊢
  refine ⟨?_, ?_⟩
  · exact ⟨_, Evm.StateGasMeter.charge_eq_ok_iff.mpr ⟨h, rfl⟩, Nat.le_refl _, Nat.sub_le _ _⟩
  · simp only [GasMeter.chargeState, Evm.StateGasMeter.chargeState]
    by_cases hreservoir : amount ≤ meter.reservoir
    · simp only [hreservoir, ↓reduceIte]
      exact ⟨_, rfl, Nat.sub_le _ _, Nat.le_refl _⟩
    · have hsum : amount ≤ meter.reservoir + meter.gasLeft := by omega
      simp only [hreservoir, hsum, ↓reduceIte]
      exact ⟨_, rfl, Nat.sub_le_sub_left (Nat.sub_le _ _) _, Nat.sub_le _ _⟩

/-- The charge of an authorization succeeds and takes at most 227790 execution gas. -/
theorem chargeAuthorization_isOk
    -- The meter charges within the gas left.
    (hcharges : ChargesWithin Meter) {code : ByteArray}
    -- The code of the authority before the transaction is readable.
    (hcode : done.state.getCode (done.state.getPreStateAccount authority).codeHash = .ok code)
    -- At least 227790 is left: 183600 for a new account, 9000 for a write, 35190 for an indicator.
    (hgas : NEW_ACCOUNT_STATE_GAS + ACCOUNT_WRITE + AUTH_BASE_STATE_GAS ≤
      GasMeter.gasLeft done.meter) :
    -- The charge succeeds with a meter `meter`.
    ∃ meter, chargeAuthorization done authority auth = .ok meter ∧
      -- It takes at most 227790 execution gas.
      GasMeter.gasLeft done.meter - (NEW_ACCOUNT_STATE_GAS + ACCOUNT_WRITE + AUTH_BASE_STATE_GAS) ≤
        GasMeter.gasLeft meter ∧
      -- The gas left does not grow.
      GasMeter.gasLeft meter ≤ GasMeter.gasLeft done.meter := by
  -- The first part is 183600 of state gas, charged for a new account.
  obtain ⟨m1, h1, l1, u1⟩ : ∃ m1, (if done.state.accountExists authority then pure done.meter
      else GasMeter.chargeState done.meter NEW_ACCOUNT_STATE_GAS : Except Evm.EvmError Meter) =
        .ok m1 ∧
      GasMeter.gasLeft done.meter - NEW_ACCOUNT_STATE_GAS ≤ GasMeter.gasLeft m1 ∧
      GasMeter.gasLeft m1 ≤ GasMeter.gasLeft done.meter := by
    split
    · exact ⟨_, rfl, Nat.sub_le _ _, Nat.le_refl _⟩
    · exact (hcharges done.meter _ (by omega)).2
  -- The second part is 9000, charged for the first write of the account.
  obtain ⟨m2, h2, l2, u2⟩ : ∃ m2, (if authority ∈ done.paidWrites then pure m1
      else GasMeter.charge m1 ACCOUNT_WRITE : Except Evm.EvmError Meter) = .ok m2 ∧
      GasMeter.gasLeft m1 - ACCOUNT_WRITE ≤ GasMeter.gasLeft m2 ∧
      GasMeter.gasLeft m2 ≤ GasMeter.gasLeft m1 := by
    split
    · exact ⟨_, rfl, Nat.sub_le _ _, Nat.le_refl _⟩
    · exact (hcharges m1 _ (by omega)).1
  -- The third part is 35190 of state gas, charged for a new delegation indicator.
  obtain ⟨m3, h3, l3, u3⟩ : ∃ m3, (if auth.address ≠ NULL_ADDRESS ∧ !isValidDelegation code ∧
      authority ∉ done.delegated then GasMeter.chargeState m2 AUTH_BASE_STATE_GAS
      else pure m2 : Except Evm.EvmError Meter) = .ok m3 ∧
      GasMeter.gasLeft m2 - AUTH_BASE_STATE_GAS ≤ GasMeter.gasLeft m3 ∧
      GasMeter.gasLeft m3 ≤ GasMeter.gasLeft m2 := by
    split
    · exact (hcharges m2 _ (by omega)).2
    · exact ⟨_, rfl, Nat.sub_le _ _, Nat.le_refl _⟩
  refine ⟨m3, ?_, by omega, by omega⟩
  unfold chargeAuthorization
  by_cases hexists : done.state.accountExists authority = true <;>
    by_cases hpaid : authority ∈ done.paidWrites <;>
    simp only [hexists, hpaid, ↓reduceIte, Bool.false_eq_true] at h1 h2 ⊢ <;>
    simp only [h1, h2, hcode, Except.mapError, bind, Except.bind] <;>
    exact h3

/-- One authorization succeeds, and from Glamsterdam it takes at most 227790 execution gas. -/
theorem applyAuthorization_isOk
    -- From Glamsterdam, the meter charges within the gas left.
    (hcharges : .glamsterdam ≤ fork → ChargesWithin Meter)
    -- From Glamsterdam, the meter holds at least 227790 gas.
    (hgas : .glamsterdam ≤ fork →
      NEW_ACCOUNT_STATE_GAS + ACCOUNT_WRITE + AUTH_BASE_STATE_GAS ≤ GasMeter.gasLeft done.meter)
    -- The state holds the code of every account.
    (hcodes : HasCodes done.state)
    -- From Glamsterdam, the state also holds the code of every account before the transaction.
    (hpre : .glamsterdam ≤ fork → HasPreCodes done.state) :
    -- The authorization succeeds and leaves `done'`.
    ∃ done', applyAuthorization fork chainId done auth = .ok done' ∧
      -- The result still holds the code of every account.
      HasCodes done'.state ∧
      -- It takes at most 227790 execution gas.
      GasMeter.gasLeft done.meter - (NEW_ACCOUNT_STATE_GAS + ACCOUNT_WRITE + AUTH_BASE_STATE_GAS) ≤
        GasMeter.gasLeft done'.meter ∧
      -- The gas left does not grow.
      GasMeter.gasLeft done'.meter ≤ GasMeter.gasLeft done.meter :=
  applyAuthorization_isOk_of_pay
    (fun meter => GasMeter.gasLeft done.meter -
        (NEW_ACCOUNT_STATE_GAS + ACCOUNT_WRITE + AUTH_BASE_STATE_GAS) ≤ GasMeter.gasLeft meter ∧
      GasMeter.gasLeft meter ≤ GasMeter.gasLeft done.meter)
    ⟨Nat.sub_le _ _, Nat.le_refl _⟩ hcodes fun authority => by
      by_cases hfork : .glamsterdam ≤ fork
      · obtain ⟨code, hcode⟩ := hpre hfork authority
        obtain ⟨meter, hmeter, hlow, hhigh⟩ :=
          chargeAuthorization_isOk (done := { done with
            state := done.state.recordAccountRead authority
            accessed := done.accessed.insert authority }) (auth := auth) (hcharges hfork) hcode
            (hgas hfork)
        exact ⟨_, (payAuthorization_eq_ok_iff hfork).mpr ⟨meter, hmeter, rfl⟩, hlow, hhigh⟩
      · exact ⟨_, payAuthorization_of_lt_glamsterdam (Nat.lt_of_not_le hfork),
          Nat.sub_le _ _, Nat.le_refl _⟩

/-- The authorizations of a list succeed. -/
theorem foldlM_applyAuthorization_isOk
    -- From Glamsterdam, the meter charges within the gas left.
    (hcharges : .glamsterdam ≤ fork → ChargesWithin Meter) :
    -- Take any list of authorizations, and any delegations at its start.
    ∀ (auths : List Authorization) {start : Delegations Meter},
      -- From Glamsterdam, the meter holds at least 227790 times the length of the list.
      (.glamsterdam ≤ fork → (NEW_ACCOUNT_STATE_GAS + ACCOUNT_WRITE + AUTH_BASE_STATE_GAS) *
        auths.length ≤ GasMeter.gasLeft start.meter) →
      -- The state holds the code of every account.
      HasCodes start.state →
      -- From Glamsterdam, it also holds the code of every account before the transaction.
      (.glamsterdam ≤ fork → HasPreCodes start.state) →
      -- The authorizations succeed and leave `done`.
      ∃ done, auths.foldlM (applyAuthorization fork chainId) start = .ok done ∧
        -- They take at most 227790 execution gas times the length of the list.
        GasMeter.gasLeft start.meter - (NEW_ACCOUNT_STATE_GAS + ACCOUNT_WRITE +
          AUTH_BASE_STATE_GAS) * auths.length ≤ GasMeter.gasLeft done.meter ∧
        -- The gas left does not grow.
        GasMeter.gasLeft done.meter ≤ GasMeter.gasLeft start.meter
  | [], start, _, _, _ => ⟨start, rfl, Nat.sub_le _ _, Nat.le_refl _⟩
  | auth :: rest, start, hgas, hcodes, hpre => by
    simp only [List.length_cons, Nat.mul_succ] at hgas ⊢
    obtain ⟨next, hnext, hcodes', hlow, hhigh⟩ :=
      applyAuthorization_isOk (chainId := chainId) (auth := auth) hcharges
        (fun hfork => Nat.le_trans (Nat.le_add_left _ _) (hgas hfork)) hcodes hpre
    obtain ⟨done, h, hlow', hhigh'⟩ :=
      foldlM_applyAuthorization_isOk hcharges rest
        (fun hfork => by
          have hall := hgas hfork
          generalize (NEW_ACCOUNT_STATE_GAS + ACCOUNT_WRITE + AUTH_BASE_STATE_GAS) * rest.length =
            rest_gas at hall ⊢
          generalize NEW_ACCOUNT_STATE_GAS + ACCOUNT_WRITE + AUTH_BASE_STATE_GAS = one at hall hlow
          omega) hcodes' fun hfork => hasPreCodes_applyAuthorization hnext (hpre hfork)
    refine ⟨done, by simp only [List.foldlM_cons, hnext, bind, Except.bind, h], ?_, by omega⟩
    generalize (NEW_ACCOUNT_STATE_GAS + ACCOUNT_WRITE + AUTH_BASE_STATE_GAS) * rest.length =
      rest_gas at hlow' ⊢
    generalize NEW_ACCOUNT_STATE_GAS + ACCOUNT_WRITE + AUTH_BASE_STATE_GAS = one at hlow ⊢
    omega

/-- Up to BPO5, one authorization succeeds over any meter.

The state must hold the code of every account, and the result keeps that fact. -/
theorem applyAuthorization_isOk_of_lt_glamsterdam (hfork : fork < .glamsterdam)
    (hcodes : HasCodes done.state) :
    ∃ done', applyAuthorization fork chainId done auth = .ok done' ∧ HasCodes done'.state := by
  have hpre : ¬.glamsterdam ≤ fork := Nat.not_le_of_lt hfork
  obtain ⟨done', h, hcodes', -⟩ := applyAuthorization_isOk (chainId := chainId) (auth := auth)
    (absurd · hpre) (absurd · hpre) hcodes (absurd · hpre)
  exact ⟨done', h, hcodes'⟩

/-- Up to BPO5, the authorizations of every list succeed over any meter.

The state must hold the code of every account. -/
theorem foldlM_applyAuthorization_isOk_of_lt_glamsterdam (hfork : fork < .glamsterdam)
    (auths : List Authorization) {start : Delegations Meter} (hcodes : HasCodes start.state) :
    ∃ done, auths.foldlM (applyAuthorization fork chainId) start = .ok done := by
  have hpre : ¬.glamsterdam ≤ fork := Nat.not_le_of_lt hfork
  obtain ⟨done, h, -⟩ := foldlM_applyAuthorization_isOk (chainId := chainId) (absurd · hpre) auths
    (absurd · hpre) hcodes (absurd · hpre)
  exact ⟨done, h⟩

/-- Up to BPO5, an authorization fails only with an error that aborts the whole run.

That error comes from a missing code. -/
theorem aborts_of_applyAuthorization_of_lt_glamsterdam (hfork : fork < .glamsterdam)
    {e : Evm.EvmError × TransactionState}
    (h : applyAuthorization fork chainId done auth = .error e) : e.1.aborts = true := by
  cases hscope : authorizationInScope chainId auth
  · rw [applyAuthorization_of_not_inScope hscope] at h
    cases h
  cases hrecover : recoverAuthority auth with
  | none =>
    rw [applyAuthorization_of_recoverAuthority_none hrecover] at h
    cases h
  | some authority =>
    cases haccept : authorityAccepts done.state authority auth with
    | error e' =>
      rw [applyAuthorization_of_authorityAccepts_error hscope hrecover haccept] at h
      cases h
      rfl
    | ok accepts =>
      cases accepts
      · rw [applyAuthorization_of_refused hscope hrecover haccept] at h
        cases h
      · obtain ⟨state, hdelegate⟩ := delegate_isOk (fork := fork) (authority := authority)
          (auth := auth) (done.state.recordAccountRead authority)
        rw [applyAuthorization_of_accepts hfork hscope hrecover haccept, hdelegate] at h
        simp [Except.mapError, Except.map] at h

/-- Up to BPO5, the authorizations of a list fail only with an error that aborts the whole run. -/
theorem aborts_of_foldlM_applyAuthorization_of_lt_glamsterdam (hfork : fork < .glamsterdam) :
    ∀ {auths : List Authorization} {start : Delegations Meter}
      {e : Evm.EvmError × TransactionState},
      auths.foldlM (applyAuthorization fork chainId) start = .error e → e.1.aborts = true
  | [], _, _, h => by cases h
  | auth :: rest, start, e, h => by
    rcases bind_eq_error h with hstep | ⟨next, -, h⟩
    · exact aborts_of_applyAuthorization_of_lt_glamsterdam hfork hstep
    · exact aborts_of_foldlM_applyAuthorization_of_lt_glamsterdam hfork h

/-- The charge of an authorization fails out of gas, or on the missing code of the authority.

That code is the one before the transaction.

It charges with a lawful meter, whose charges fail only out of gas. -/
theorem chargeAuthorization_error [Evm.LawfulGasMeter Meter] {e : Evm.EvmError}
    (h : chargeAuthorization done authority auth = .error e) :
    e = .outOfGas ∨
      e = .state (.missingCode (done.state.getPreStateAccount authority).codeHash) := by
  unfold chargeAuthorization at h
  dsimp only [bind, Except.bind, pure, Except.pure] at h
  -- Each failed step is a charge of the lawful meter, or the read of the code before.
  repeat' split at h
  all_goals first | (cases h; done) | skip
  all_goals
    try simp only [Except.error.injEq] at h
    try subst h
    first
    | exact .inl (Evm.LawfulGasMeter.chargeState_error (by assumption))
    | exact .inl (Evm.LawfulGasMeter.charge_error (by assumption))
    | (obtain ⟨stateError, hcode, rfl⟩ := mapError_eq_error (by assumption)
       rw [error_getCode hcode]
       exact .inr rfl)

/-- An authorization fails only out of gas from Glamsterdam, or when a code is missing.

Its charges come from [EIP-2780][eip2780], from Glamsterdam; before, it pays nothing.

It charges with a lawful meter, whose charges fail only out of gas.

[eip2780]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-2780.md#eip-7702-authorization-processing -/
theorem applyAuthorization_error [Evm.LawfulGasMeter Meter]
    {e : Evm.EvmError × TransactionState}
    -- The authorization fails with the error `e.1`, with the state `e.2`.
    (h : applyAuthorization fork chainId done auth = .error e) :
    -- Either the fork is Glamsterdam or later and the gas ran out.
    (.glamsterdam ≤ fork ∧ e.1 = .outOfGas) ∨
      -- Or the code at some hash is missing from the state.
      ∃ codeHash, e.1 = .state (.missingCode codeHash) := by
  cases hscope : authorizationInScope chainId auth
  · rw [applyAuthorization_of_not_inScope hscope] at h
    cases h
  cases hrecover : recoverAuthority auth with
  | none =>
    rw [applyAuthorization_of_recoverAuthority_none hrecover] at h
    cases h
  | some authority =>
    cases haccept : authorityAccepts done.state authority auth with
    | error stateError =>
      rw [applyAuthorization_of_authorityAccepts_error hscope hrecover haccept] at h
      cases h
      -- The authority's code is missing.
      unfold authorityAccepts at haccept
      rcases bind_eq_error haccept with hcode | ⟨_, -, haccept⟩
      · exact .inr ⟨_, by rw [error_getCode hcode]⟩
      · cases haccept
    | ok accepts =>
      cases accepts
      · rw [applyAuthorization_of_refused hscope hrecover haccept] at h
        cases h
      -- The payment fails, or the delegation fails on a missing code.
      cases hpay : payAuthorization fork { done with
          state := done.state.recordAccountRead authority
          accessed := done.accessed.insert authority } authority auth with
      | error payError =>
        rw [applyAuthorization_of_payAuthorization_error hscope hrecover haccept hpay] at h
        cases h
        -- Before Glamsterdam the payment never fails, and from it only its charge fails.
        by_cases hfork : .glamsterdam ≤ fork
        · simp only [payAuthorization, hfork, ↓reduceIte] at hpay
          rcases bind_eq_error hpay with hcharge | ⟨_, -, hpay⟩
          · rcases chargeAuthorization_error hcharge with hgas | hstate
            · exact .inl ⟨hfork, hgas⟩
            · exact .inr ⟨_, hstate⟩
          · cases hpay
        · rw [payAuthorization_of_lt_glamsterdam (Nat.lt_of_not_le hfork)] at hpay
          cases hpay
      | ok paid =>
        obtain ⟨state, hdelegate⟩ := delegate_isOk (fork := fork) (authority := authority)
          (auth := auth) paid.state
        rw [applyAuthorization_of_accepts_of_pay hscope hrecover haccept hpay, hdelegate] at h
        cases h

/-- The authorizations of a list fail only out of gas from Glamsterdam, or when a code is missing.

They charge with a lawful meter, whose charges fail only out of gas. -/
theorem foldlM_applyAuthorization_error [Evm.LawfulGasMeter Meter] :
    -- For every list of authorizations, start and error.
    ∀ {auths : List Authorization} {start : Delegations Meter}
      {e : Evm.EvmError × TransactionState},
      -- The authorizations, from `start`, fail with the error `e.1`.
      auths.foldlM (applyAuthorization fork chainId) start = .error e →
      -- Either the fork is Glamsterdam or later and the gas ran out.
      (.glamsterdam ≤ fork ∧ e.1 = .outOfGas) ∨
        -- Or the code at some hash is missing from the state.
        ∃ codeHash, e.1 = .state (.missingCode codeHash)
  | [], _, _, h => by cases h
  | auth :: rest, start, e, h => by
    rcases bind_eq_error h with hstep | ⟨next, -, h⟩
    · exact applyAuthorization_error hstep
    · exact foldlM_applyAuthorization_error h

/-! ## One authority across a list

An authority whose code is empty or a delegation indicator keeps code of that kind.

Each authorization sets code of that kind.

Its account after the list then depends only on its own account at the start. -/

/-- The authorizations of a list that an authority accepts, in order, from a starting nonce.

The authority accepts exactly this list when its code is empty or a delegation indicator.

No code is read here. -/
def acceptedBy (chainId : Nat) (authority : Address) : UInt64 → List Authorization →
    List Authorization
  | _, [] => []
  | nonce, auth :: rest =>
    -- An authorization counts when it is in scope on the chain and is signed by the authority.
    --
    -- Its nonce must also be the nonce of the authority at that point.
    if authorizationInScope chainId auth = true ∧ recoverAuthority auth = some authority ∧
        nonce = auth.nonce then
      -- Each one that counts adds one to that nonce.
      auth :: acceptedBy chainId authority (nonce + 1) rest
    else acceptedBy chainId authority nonce rest

/-- A start nonce plus the number of accepted authorizations does not wrap in 64 bits.

Each accepted authorization carries the running nonce, and its scope bounds it below `2^64 - 1`. -/
theorem toNat_add_length_acceptedBy (chainId : Nat) (authority : Address) :
    ∀ (start : UInt64) (auths : List Authorization),
      (start + .ofNat (acceptedBy chainId authority start auths).length).toNat =
        start.toNat + (acceptedBy chainId authority start auths).length
  | start, [] => by
    simp only [acceptedBy, List.length_nil]
    rw [show UInt64.ofNat 0 = 0 from rfl, UInt64.add_zero]
    rfl
  | start, auth :: rest => by
    by_cases hc : authorizationInScope chainId auth = true ∧
        recoverAuthority auth = some authority ∧ start = auth.nonce
    · have hne : start ≠ State.MAX_NONCE :=
        UInt64.ne_of_lt (hc.2.2 ▸ nonce_lt_of_authorizationInScope hc.1)
      have ih := toNat_add_length_acceptedBy chainId authority (start + 1) rest
      simp only [acceptedBy, ite_eq_left_of_eq_true _ _ (eq_true hc), List.length_cons]
      generalize (acceptedBy chainId authority (start + 1) rest).length = count at ih ⊢
      have hsum : start + UInt64.ofNat (count + 1) = start + 1 + UInt64.ofNat count := by
        rw [UInt64.ofNat_add, UInt64.ofNat_one, UInt64.add_assoc, UInt64.add_comm 1]
      rw [hsum, ih, State.nonce_add_one_toNat hne]
      omega
    · simp only [acceptedBy, hc, ↓reduceIte]
      exact toNat_add_length_acceptedBy chainId authority start rest

/-- An authority accepts no authorization of a list exactly when it signed none for its nonce.

One out of scope, for another chain or at the greatest nonce, does not count. -/
theorem acceptedBy_eq_nil_iff {nonce : UInt64} : ∀ {auths : List Authorization},
    acceptedBy chainId authority nonce auths = [] ↔
      ∀ auth ∈ auths, authorizationInScope chainId auth = true →
        recoverAuthority auth = some authority → auth.nonce ≠ nonce
  | [] => by simp [acceptedBy]
  | auth :: rest => by
    by_cases signed : authorizationInScope chainId auth = true ∧
        recoverAuthority auth = some authority ∧ nonce = auth.nonce
    -- The first authorization counts, so the list of accepted ones is not empty.
    · obtain ⟨scope, recovered, rfl⟩ := signed
      simp only [acceptedBy, scope, recovered, and_self, ↓reduceIte, reduceCtorEq, false_iff]
      exact fun h => h auth List.mem_cons_self scope recovered rfl
    -- The first authorization does not count, so the nonce stays for the rest.
    · simp only [acceptedBy, signed, ↓reduceIte, acceptedBy_eq_nil_iff, List.forall_mem_cons]
      exact ⟨fun h => ⟨fun scope recovered same => signed ⟨scope, recovered, same.symm⟩, h⟩,
        fun h => h.2⟩

/-- The code hash after a list of accepted authorizations, from the code hash `codeHash`.

It is the hash of the code that the last one sets, or `codeHash` for an empty list. -/
def delegatedCodeHash (accepted : List Authorization) (codeHash : Hash32) : Hash32 :=
  accepted.foldl (fun _ auth => Cryptography.Hash.Keccak.keccak256 (delegationCode auth)) codeHash

/-- The code that an authorization sets is empty or a delegation indicator. -/
theorem delegationCode_delegable (auth : Authorization) :
    ((delegationCode auth).size = 0 || isValidDelegation (delegationCode auth)) = true := by
  unfold delegationCode
  split
  · rfl
  · simp [Evm.isValidDelegation_delegationIndicator]

/-- The code under a hash reads back, and it is empty or a delegation indicator. -/
private def ReadsDelegable (state : TransactionState) (codeHash : Hash32) : Prop :=
  ∃ code, state.getCode codeHash = .ok code ∧ (code.size = 0 || isValidDelegation code) = true

/-- After a delegation, the code under the hash of the code it sets is of the right kind.

The code under any other hash reads as before. -/
private theorem readsDelegable_delegate {state state' : TransactionState} {refund : Nat}
    (h : delegate fork state authority auth = .ok (state', refund)) (codeHash : Hash32)
    (hold : codeHash ≠ Cryptography.Hash.Keccak.keccak256 (delegationCode auth) →
      ReadsDelegable state codeHash) :
    ReadsDelegable state' codeHash := by
  by_cases hset : codeHash = Cryptography.Hash.Keccak.keccak256 (delegationCode auth)
  · subst hset
    by_cases hempty : Cryptography.Hash.Keccak.keccak256 (delegationCode auth) = EMPTY_CODE_HASH
    · refine ⟨.empty, ?_, rfl⟩
      rw [hempty]
      simp [getCode]
    · exact ⟨_, getCode_delegate_self h hempty, delegationCode_delegable auth⟩
  · obtain ⟨code, hcode, hok⟩ := hold hset
    exact ⟨code, (getCode_delegate_of_ne h hset).trans hcode, hok⟩

/-- An authority that accepts an authorization has the nonce of the authorization. -/
theorem nonce_of_authorityAccepts {state : TransactionState}
    (h : authorityAccepts state authority auth = .ok true) :
    (state.getAccount authority).nonce = auth.nonce := by
  unfold authorityAccepts getAccountCode at h
  cases hcode : state.getCode (state.getAccount authority).codeHash with
  | error e => simp [hcode, bind, Except.bind] at h
  | ok code =>
    simp only [hcode, bind, Except.bind, pure, Except.pure, Except.ok.injEq, Bool.and_eq_true,
      decide_eq_true_eq] at h
    exact h.2

/-- An accepted authorization in scope adds one to the nonce of its authority.

It sets the code that the authorization names, and keeps the rest of the account.

That code is the delegation indicator, or no code for the zero address.

The payment changes no account, so the authority is read as it was before the authorization. -/
theorem authority_applyAuthorization (h : applyAuthorization fork chainId done auth = .ok done')
    (hscope : authorizationInScope chainId auth = true)
    (hrecover : recoverAuthority auth = some authority)
    (haccept : authorityAccepts done.state authority auth = .ok true) :
    done'.state.getAccount authority = { done.state.getAccount authority with
      nonce := (done.state.getAccount authority).nonce + 1
      codeHash := Cryptography.Hash.Keccak.keccak256 (delegationCode auth) } := by
  obtain ⟨paid, state, refund, hpay, hdelegate, rfl⟩ :=
    applyAuthorization_of_accepts_eq_ok h hscope hrecover haccept
  obtain ⟨hstate, -, -⟩ := state_payAuthorization hpay
  obtain ⟨-, haccount, -⟩ := delegate_eq_ok hdelegate
  rw [hstate] at haccount
  exact haccount

/-- An authorization keeps the code of the right kind under each hash. -/
private theorem readsDelegable_applyAuthorization
    (h : applyAuthorization fork chainId done auth = .ok done') {codeHash : Hash32}
    (hcode : ReadsDelegable done.state codeHash) : ReadsDelegable done'.state codeHash := by
  rcases applyAuthorization_cases h with rfl | ⟨authority, -, -, ⟨-, rfl⟩ |
    ⟨-, paid, state, refund, hpay, hdelegate, rfl⟩⟩
  · exact hcode
  · exact hcode
  · obtain ⟨hstate, -, -⟩ := state_payAuthorization hpay
    exact readsDelegable_delegate hdelegate codeHash fun _ => hstate ▸ hcode

/-- A delegation keeps the storage of its authority, unless setting the code deletes the account.

From Paris, a write that leaves an account empty deletes it, with its storage.

Setting the code leaves it empty only with a nonce of 0, a balance of 0 and the empty code hash.

The nonce then grows, so the account that the delegation leaves is not empty. -/
theorem getStorage_delegate {state state' : TransactionState} {refund : Nat}
    (h : delegate fork state authority auth = .ok (state', refund))
    -- The nonce of the authority is not the greatest nonce of EIP-2681.
    (guard : (state.getAccount authority).nonce ≠ State.MAX_NONCE)
    (hkeep : fork < .paris ∨ (state.getAccount authority).nonce ≠ 0 ∨
      (state.getAccount authority).balance ≠ 0 ∨
      Cryptography.Hash.Keccak.keccak256 (delegationCode auth) ≠ EMPTY_CODE_HASH)
    (key : Bytes32) : state'.getStorage authority key = state.getStorage authority key := by
  obtain ⟨coded, hcode, h⟩ := bind_ok_iff.mp h
  obtain ⟨bumped, hnonce, h⟩ := bind_ok_iff.mp h
  cases h
  obtain ⟨hcode_self, -⟩ := getAccount_setCode hcode
  obtain ⟨hnonce_self, -⟩ := getAccount_incrementNonce hnonce
  have hbumped : state'.getAccount authority ≠ State.EMPTY_ACCOUNT := by
    rw [hnonce_self]
    intro he
    have := congrArg State.Account.nonce he
    simp only [State.EMPTY_ACCOUNT] at this
    rw [(getAccount_setCode hcode).1] at this
    exact State.nonce_add_one_ne_zero guard this
  have hcoded : fork < .paris ∨ coded.getAccount authority ≠ State.EMPTY_ACCOUNT := by
    rcases hkeep with hp | hk
    · exact .inl hp
    · refine .inr fun he => ?_
      rw [hcode_self] at he
      have h1 := congrArg State.Account.nonce he
      have h2 := congrArg State.Account.balance he
      have h3 := congrArg State.Account.codeHash he
      simp only [State.EMPTY_ACCOUNT] at h1 h2 h3
      rcases hk with hk | hk | hk
      · exact hk h1
      · exact hk h2
      · exact hk h3
  rw [getStorage_modifyState_self hnonce (.inr hbumped) key,
    getStorage_setCode_self hcode hcoded key]

/-- One authorization, seen from an authority whose code is empty or a delegation indicator. -/
private theorem account_applyAuthorization
    -- The authorization succeeds and leaves `done'`.
    (h : applyAuthorization fork chainId done auth = .ok done')
    -- The code of the authority is readable, and empty or a delegation indicator.
    (hcode : ReadsDelegable done.state (done.state.getAccount authority).codeHash) :
    -- Suppose the authorization counts: it names this chain or every chain.
    (authorizationInScope chainId auth = true ∧
        -- Its signature recovers to the authority.
        recoverAuthority auth = some authority ∧
        -- Its nonce is the nonce of the authority.
        (done.state.getAccount authority).nonce = auth.nonce →
      -- Then it delegates the authority and adds one to its nonce; the rest of the account stays.
      done'.state.getAccount authority = { done.state.getAccount authority with
        nonce := (done.state.getAccount authority).nonce + 1
        codeHash := Cryptography.Hash.Keccak.keccak256 (delegationCode auth) } ∧
      -- The code under the new code hash is readable, and empty or a delegation indicator.
      ReadsDelegable done'.state (Cryptography.Hash.Keccak.keccak256 (delegationCode auth)) ∧
      -- Suppose setting the code cannot delete the account: the fork is before Paris.
      (fork < .paris ∨
          -- Or the nonce of the authority is not 0.
          (done.state.getAccount authority).nonce ≠ 0 ∨
          -- Or the balance of the authority is not 0.
          (done.state.getAccount authority).balance ≠ 0 ∨
          -- Or the hash of the code set is not the empty code hash.
          Cryptography.Hash.Keccak.keccak256 (delegationCode auth) ≠ EMPTY_CODE_HASH →
        -- Then every storage slot of the authority stays.
        ∀ key, done'.state.getStorage authority key = done.state.getStorage authority key)) ∧
    -- Suppose instead that the authorization does not count for the authority.
    (¬(authorizationInScope chainId auth = true ∧ recoverAuthority auth = some authority ∧
        (done.state.getAccount authority).nonce = auth.nonce) →
      -- Then the account of the authority stays.
      done'.state.getAccount authority = done.state.getAccount authority ∧
        -- Its storage stays too.
        ∀ key, done'.state.getStorage authority key = done.state.getStorage authority key) := by
  refine ⟨fun ⟨hscope, hrecover, hnonce⟩ => ?_, fun hnot => ?_⟩
  · obtain ⟨code, hget, hok⟩ := hcode
    have haccept : authorityAccepts done.state authority auth = .ok true := by
      simp only [authorityAccepts, getAccountCode, hget, bind, Except.bind, pure, Except.pure, hok,
          hnonce,
        decide_true, Bool.and_self]
    refine ⟨authority_applyAuthorization h hscope hrecover haccept, ?_⟩
    obtain ⟨paid, state, refund, hpay, hdelegate, rfl⟩ :=
      applyAuthorization_of_accepts_eq_ok h hscope hrecover haccept
    obtain ⟨hstate, -, -⟩ := state_payAuthorization hpay
    refine ⟨readsDelegable_delegate hdelegate _ fun hne => absurd rfl hne, fun hkeep key => ?_⟩
    -- The nonce of the authority is the nonce of the authorization, below `2^64 - 1`.
    have guard : (done.state.getAccount authority).nonce ≠ State.MAX_NONCE := by
      rw [hnonce]
      exact UInt64.ne_of_lt (nonce_lt_of_authorizationInScope hscope)
    rw [getStorage_delegate hdelegate (by rw [hstate]; exact guard) (by rw [hstate]; exact hkeep)
      key, hstate]
    rfl
  · rcases applyAuthorization_cases h with rfl | ⟨other, hscope, hrecover, ⟨-, rfl⟩ |
      ⟨haccept, paid, state, refund, hpay, hdelegate, rfl⟩⟩
    · exact ⟨rfl, fun _ => rfl⟩
    · exact ⟨rfl, fun _ => rfl⟩
    · by_cases hsame : other = authority
      · subst hsame
        exact absurd ⟨hscope, hrecover, nonce_of_authorityAccepts haccept⟩ hnot
      · obtain ⟨hstate, -, -⟩ := state_payAuthorization hpay
        have hout := (sameOutside_delegate hdelegate).1 authority (by simpa using Ne.symm hsame)
        refine ⟨?_, fun key => ?_⟩
        · rw [(sameOutside_delegate hdelegate).1.getAccount_eq (by simpa using Ne.symm hsame),
            hstate]
          rfl
        · rw [hout.2.1 key, hstate]
          rfl

/-- Authorizations that succeed, seen from an authority with code of the right kind. -/
private theorem foldlM_applyAuthorization_account :
    -- Take any list of authorizations, and any delegations at its start and at its end.
    ∀ {auths : List Authorization} {start done : Delegations Meter},
      -- The authorizations of the list succeed from `start` and leave `done`.
      auths.foldlM (applyAuthorization fork chainId) start = .ok done →
      -- The code of the authority is readable, and empty or a delegation indicator.
      ReadsDelegable start.state (start.state.getAccount authority).codeHash →
      -- The authority keeps its balance, and its nonce grows by one per accepted authorization.
      done.state.getAccount authority = { start.state.getAccount authority with
        nonce := (start.state.getAccount authority).nonce +
          .ofNat (acceptedBy chainId authority
            (start.state.getAccount authority).nonce auths).length
        -- Its code hash is that of the last accepted one's code, or stays if none is accepted.
        codeHash := delegatedCodeHash
          (acceptedBy chainId authority (start.state.getAccount authority).nonce auths)
          (start.state.getAccount authority).codeHash }
  | [], _, _, h, _ => by
    cases h
    simp only [acceptedBy, List.length_nil]
    rw [show UInt64.ofNat 0 = 0 from rfl, UInt64.add_zero]
    rfl
  | auth :: rest, start, done, h, hcode => by
    obtain ⟨next, hnext, h⟩ := bind_ok_iff.mp h
    obtain ⟨hyes, hno⟩ := account_applyAuthorization hnext hcode
    by_cases hcount : authorizationInScope chainId auth = true ∧
        recoverAuthority auth = some authority ∧
        (start.state.getAccount authority).nonce = auth.nonce
    · obtain ⟨haccount, hreads, -⟩ := hyes hcount
      have ih := foldlM_applyAuthorization_account h (by rw [haccount]; exact hreads)
      rw [ih, haccount]
      simp only [acceptedBy, ite_eq_left_of_eq_true _ _ (eq_true hcount), List.length_cons,
        delegatedCodeHash]
      congr 1
      rw [UInt64.ofNat_add, UInt64.ofNat_one, UInt64.add_assoc, UInt64.add_comm 1]
    · have haccount := (hno hcount).1
      have ih := foldlM_applyAuthorization_account h
        (by rw [haccount]; exact readsDelegable_applyAuthorization hnext hcode)
      rw [ih, haccount]
      simp only [acceptedBy, hcount, ↓reduceIte]

/-- Authorizations that succeed leave an authority with one more nonce per accepted one. -/
theorem foldlM_applyAuthorization_authority {code : ByteArray} {auths : List Authorization}
    -- The delegations at the start and at the end.
    {start done : Delegations Meter}
    -- The authorizations of the list succeed from `start` and leave `done`.
    (h : auths.foldlM (applyAuthorization fork chainId) start = .ok done)
    -- The code of the authority at the start is `code`.
    (hcode : start.state.getCode (start.state.getAccount authority).codeHash = .ok code)
    -- The code of the authority is empty or a delegation indicator at the start.
    (hdelegable : (code.size = 0 || isValidDelegation code) = true) :
    -- The authority keeps its balance, and its nonce grows by one per accepted authorization.
    done.state.getAccount authority = { start.state.getAccount authority with
      nonce := (start.state.getAccount authority).nonce +
        .ofNat (acceptedBy chainId authority (start.state.getAccount authority).nonce auths).length
      -- Its code hash is that of the last accepted one's code, or stays if none is accepted.
      codeHash := delegatedCodeHash
        (acceptedBy chainId authority (start.state.getAccount authority).nonce auths)
        (start.state.getAccount authority).codeHash } :=
  foldlM_applyAuthorization_account h ⟨code, hcode, hdelegable⟩

/-! ## The refund by authority

[EIP-7702, Behavior][behavior] credits a nonempty authority before raising its nonce.

[behavior]: https://eips.ethereum.org/EIPS/eip-7702#behavior
-/

/-- The distinct authorities recovered from tuples in scope, including those that refuse. -/
def recoveredAuthorities (chainId : Nat) (auths : List Authorization) : List Address :=
  ((auths.filter (authorizationInScope chainId)).filterMap recoverAuthority).eraseDups

/-- Each authority has readable code, and no tuple can replace real code under its hash. -/
def AuthorizationCodes (chainId : Nat) (state : TransactionState)
    (auths : List Authorization) : Prop :=
  ∀ address ∈ recoveredAuthorities chainId auths,
    ∃ code, state.getAccountCode address = .ok code ∧
      -- A write under the same hash is harmless when the code already permits delegation.
      (code.size ≠ 0 → isValidDelegation code = false →
        ∀ auth ∈ auths, Cryptography.Hash.Keccak.keccak256 (delegationCode auth) ≠
          (state.getAccount address).codeHash)

/-- How many tuples an authority with readable, stable code accepts from its starting nonce. -/
def acceptedCount (chainId : Nat) (state : TransactionState) (auths : List Authorization)
    (address : Address) : Nat :=
  -- Step 5 checks for empty code or a delegation indicator, which step 8 preserves.
  if (state.getAccountCode address).toOption.any fun code =>
      code.size = 0 || isValidDelegation code then
    -- Steps 6 and 9 advance the nonce for the next tuple only on acceptance.
    (acceptedBy chainId address (state.getAccount address).nonce auths).length
  else 0

/-- The authorization credit up to BPO5 from the state after buying gas and the original list.

It is the gain of the refund counter, before the cap of EIP-3529.

It assumes readable code and no replacement of real code under its hash.

The sender's nonce already includes the transaction increment. -/
def authorizationRefund (chainId : Nat) (state : TransactionState)
    (auths : List Authorization) : Nat :=
  ((recoveredAuthorities chainId auths).map fun address =>
    -- Step 7 credits `PER_EMPTY_ACCOUNT_COST - PER_AUTH_BASE_COST`, 25000 - 12500 gas.
    --
    -- It credits nothing when the tuple creates the account.
    12500 * (acceptedCount chainId state auths address -
      if state.accountExists address then 0 else 1)).sum

/-- Each authority gains exactly one nonce per acceptance, even if a tuple clears its code. -/
theorem nonce_foldlM_applyAuthorization_eq_add_acceptedCount
    -- The original list and the delegations before and after it.
    {auths : List Authorization} {start finish : Delegations Meter}
    -- The authorities have readable code and real code stays under its hash.
    (codes : AuthorizationCodes chainId start.state auths)
    -- The list succeeds.
    (h : auths.foldlM (applyAuthorization fork chainId) start = .ok finish)
    -- The authority occurs in the list.
    (mem : authority ∈ recoveredAuthorities chainId auths) :
    -- The nonce increase is the count from the starting state, without wraparound.
    (finish.state.getAccount authority).nonce.toNat =
      (start.state.getAccount authority).nonce.toNat +
        acceptedCount chainId start.state auths authority := by
  obtain ⟨code, read, stable⟩ := codes authority mem
  simp only [acceptedCount, read, Except.toOption, Option.any]
  by_cases ok : (code.size = 0 || isValidDelegation code) = true
  · rw [ite_eq_left ok, foldlM_applyAuthorization_authority h read ok]
    exact toNat_add_length_acceptedBy _ _ _ _
  · -- Real code rules out every acceptance, even with matching nonces.
    have real : code.size ≠ 0 ∧ isValidDelegation code = false := by simpa using ok
    have kept := (foldlM_applyAuthorization_keeps real.1 real.2 h read
      (stable real.1 real.2)).1
    simp only [ite_eq_right ok, getAccount, kept, Nat.add_zero]

/-! ## The storage of an authority -/

/-- An authority keeps its storage through authorizations that succeed, unless one deletes it. -/
private theorem foldlM_applyAuthorization_storage_of_readsDelegable :
    -- Take any list of authorizations, and any delegations at its start and at its end.
    ∀ {auths : List Authorization} {start done : Delegations Meter},
      -- The authorizations of the list succeed from `start` and leave `done`.
      auths.foldlM (applyAuthorization fork chainId) start = .ok done →
      -- The code of the authority is readable, and empty or a delegation indicator at the start.
      ReadsDelegable start.state (start.state.getAccount authority).codeHash →
      -- Either the fork is before Paris; from Paris a write that empties an account deletes it.
      (fork < .paris ∨
        -- Or the nonce of the authority at the start is not 0.
        (start.state.getAccount authority).nonce ≠ 0 ∨
        -- Or its balance at the start is not 0.
        (start.state.getAccount authority).balance ≠ 0 ∨
        -- Or the first accepted authorization, if any, sets code whose hash is not the empty one.
        ∀ first ∈ (acceptedBy chainId authority (start.state.getAccount authority).nonce
          auths).head?,
          Cryptography.Hash.Keccak.keccak256 (delegationCode first) ≠ EMPTY_CODE_HASH) →
      -- Every storage slot of the authority stays.
      ∀ key, done.state.getStorage authority key = start.state.getStorage authority key
  | [], _, _, h, _, _, _ => by
    cases h
    rfl
  | auth :: rest, start, done, h, hcode, hkeep, key => by
    obtain ⟨next, hnext, h⟩ := bind_ok_iff.mp h
    obtain ⟨hyes, hno⟩ := account_applyAuthorization hnext hcode
    by_cases hcount : authorizationInScope chainId auth = true ∧
        recoverAuthority auth = some authority ∧
        (start.state.getAccount authority).nonce = auth.nonce
    · obtain ⟨haccount, hreads, hstorage⟩ := hyes hcount
      have hfirst : fork < .paris ∨ (start.state.getAccount authority).nonce ≠ 0 ∨
          (start.state.getAccount authority).balance ≠ 0 ∨
          Cryptography.Hash.Keccak.keccak256 (delegationCode auth) ≠ EMPTY_CODE_HASH := by
        rcases hkeep with hp | hk | hk | hk
        · exact .inl hp
        · exact .inr (.inl hk)
        · exact .inr (.inr (.inl hk))
        · exact .inr (.inr (.inr (hk auth (by simp [acceptedBy, hcount]))))
      rw [← hstorage hfirst key]
      refine foldlM_applyAuthorization_storage_of_readsDelegable h
        (by rw [haccount]; exact hreads) (.inr (.inl ?_)) key
      rw [haccount]
      -- The nonce of the authority is the nonce of the authorization, below `2^64 - 1`.
      have guard : (start.state.getAccount authority).nonce ≠ State.MAX_NONCE :=
        hcount.2.2 ▸ UInt64.ne_of_lt (nonce_lt_of_authorizationInScope hcount.1)
      exact State.nonce_add_one_ne_zero guard
    · obtain ⟨haccount, hstorage⟩ := hno hcount
      rw [← hstorage key]
      refine foldlM_applyAuthorization_storage_of_readsDelegable h
        (by rw [haccount]; exact readsDelegable_applyAuthorization hnext hcode) ?_ key
      rw [haccount]
      simpa only [acceptedBy, hcount, ↓reduceIte] using hkeep

/-- Authorizations that succeed keep an authority's storage, unless the first one deletes it. -/
theorem foldlM_applyAuthorization_storage {code : ByteArray} {auths : List Authorization}
    -- The delegations at the start and at the end.
    {start done : Delegations Meter}
    -- The authorizations of the list succeed from `start` and leave `done`.
    (h : auths.foldlM (applyAuthorization fork chainId) start = .ok done)
    -- The code of the authority at the start is `code`.
    (hcode : start.state.getCode (start.state.getAccount authority).codeHash = .ok code)
    -- That code is empty or a delegation indicator.
    (hdelegable : (code.size = 0 || isValidDelegation code) = true)
    -- Either the fork is before Paris; from Paris a write that empties an account deletes it.
    (hkeep : fork < .paris ∨
      -- Or the nonce of the authority at the start is not 0.
      (start.state.getAccount authority).nonce ≠ 0 ∨
      -- Or its balance at the start is not 0.
      (start.state.getAccount authority).balance ≠ 0 ∨
      -- Or the first accepted authorization, if any, sets code whose hash is not the empty one.
      ∀ first ∈ (acceptedBy chainId authority (start.state.getAccount authority).nonce auths).head?,
        -- The zero address sets the empty code; an indicator passes unless Keccak-256 collides.
        Cryptography.Hash.Keccak.keccak256 (delegationCode first) ≠ EMPTY_CODE_HASH)
    -- Take any storage slot `key`.
    (key : Bytes32) :
    -- The slot of the authority stays.
    done.state.getStorage authority key = start.state.getStorage authority key :=
  -- Each accepted authorization adds one to the nonce, so only the first can delete the authority.
  foldlM_applyAuthorization_storage_of_readsDelegable h ⟨code, hcode, hdelegable⟩ hkeep key

/-! ## The balances

Of all account fields, [EIP-7702][eip7702] lets an authorization set only a code and a nonce.

Any gas that it charges comes from the meter, not from a balance.

So every balance stays.

[eip7702]: https://eips.ethereum.org/EIPS/eip-7702#behavior
-/

/-- An authorization that succeeds keeps every balance. -/
theorem balance_applyAuthorization (h : applyAuthorization fork chainId done auth = .ok done')
    (address : Address) :
    (done'.state.getAccount address).balance = (done.state.getAccount address).balance := by
  rcases applyAuthorization_cases h with rfl | ⟨authority, -, -, ⟨-, rfl⟩ |
    ⟨-, paid, state, refund, hpay, hdelegate, rfl⟩⟩
  · rfl
  · simp
  · obtain ⟨hstate, -, -⟩ := state_payAuthorization hpay
    rw [hstate] at hdelegate
    obtain ⟨-, hself, hother⟩ := delegate_eq_ok hdelegate
    by_cases same : address = authority
    -- The authority takes a new nonce and a new code, and keeps its balance.
    · subst same
      rw [hself]
      simp
    -- Every other account stays.
    · have := hother address same
      unfold TransactionState.getAccount at this ⊢
      rw [this]
      simp

/-- Authorizations that succeed keep every balance. -/
theorem balance_foldlM_applyAuthorization (address : Address) :
    ∀ {auths : List Authorization} {start done : Delegations Meter},
      auths.foldlM (applyAuthorization fork chainId) start = .ok done →
      (done.state.getAccount address).balance = (start.state.getAccount address).balance :=
  fun {_ _ _} => foldlM_ok_rel (fun a b : Delegations Meter =>
      (b.state.getAccount address).balance = (a.state.getAccount address).balance)
    (fun _ => rfl) (fun one two => two.trans one)
    (fun _ _ _ h => balance_applyAuthorization h address)

/-! ## A repeated authorization

An accepted authorization adds one to the nonce of its authority.

So the same authorization, applied again, fails the nonce check of step 6 and changes nothing.

The access and the read of step 4 are already recorded. -/

/-- Recording an account read that the reads hold already keeps the state. -/
private theorem recordAccountRead_of_mem {state : TransactionState} {address : Address}
    (h : address ∈ state.accountReads) : state.recordAccountRead address = state := by
  have hreads : state.accountReads.insert address = state.accountReads := by
    ext other
    simp only [Std.ExtTreeSet.mem_insert, Std.compare_eq_iff_eq]
    exact ⟨fun hmem => hmem.elim (· ▸ h) id, .inr⟩
  simp only [TransactionState.recordAccountRead, hreads]

/-- Inserting an address twice into a set of addresses is inserting it once. -/
private theorem insert_insert_self (addresses : Std.ExtTreeSet Address) (address : Address) :
    (addresses.insert address).insert address = addresses.insert address := by
  ext other
  simp only [Std.ExtTreeSet.mem_insert]
  exact or_self_left

/-- A delegation records a read of its authority. -/
private theorem mem_accountReads_delegate {state state' : TransactionState} {refund : Nat}
    (h : delegate fork state authority auth = .ok (state', refund)) :
    authority ∈ state'.accountReads := by
  obtain ⟨coded, -, h⟩ := bind_ok_iff.mp h
  obtain ⟨bumped, hnonce, h⟩ := bind_ok_iff.mp h
  cases h
  exact mem_accountReads_modifyState hnonce

/-- After an authority accepts an authorization, it refuses every authorization at that nonce.

The authorization has added one to the nonce of the authority, so the nonce check of step 6 fails.

This is the protection of EIP-7702 against the replay of an authorization. -/
theorem authorityAccepts_applyAuthorization_eq_false
    -- The authorization applies and leaves `done'`.
    (h : applyAuthorization fork chainId done auth = .ok done')
    -- It names this chain or every chain, with a nonce below 2^64 - 1.
    (hscope : authorizationInScope chainId auth = true)
    -- Its signature recovers to `authority`.
    (hrecover : recoverAuthority auth = some authority)
    -- The authority accepts it in `done`.
    (haccept : authorityAccepts done.state authority auth = .ok true)
    -- Another authorization carries the same nonce, whatever it delegates to.
    {other : Authorization} (hsame : other.nonce = auth.nonce) :
    -- The authority refuses that authorization in `done'`.
    authorityAccepts done'.state authority other = .ok false := by
  have hself := authority_applyAuthorization h hscope hrecover haccept
  -- The nonce of the authority is the nonce of the authorization, below `2^64 - 1`.
  have hnonce := nonce_of_authorityAccepts haccept
  have guard : (done.state.getAccount authority).nonce ≠ State.MAX_NONCE := by
    rw [hnonce]
    exact UInt64.ne_of_lt (nonce_lt_of_authorizationInScope hscope)
  -- So the nonce after the authorization, one more, is not that nonce.
  have hnonce_ne : (done'.state.getAccount authority).nonce ≠ other.nonce := by
    rw [hself, hsame, ← hnonce]
    intro heq
    have hnat := congrArg UInt64.toNat heq
    rw [State.nonce_add_one_toNat guard] at hnat
    omega
  -- The code that the authorization sets is readable under its hash.
  obtain ⟨paid, state, refund, hpay, hdelegate, rfl⟩ :=
    applyAuthorization_of_accepts_eq_ok h hscope hrecover haccept
  by_cases hempty : Cryptography.Hash.Keccak.keccak256 (delegationCode auth) = EMPTY_CODE_HASH
  · refine authorityAccepts_of_nonce_ne (code := .empty) ?_ hnonce_ne
    simp [hself, TransactionState.getCode, hempty]
  · refine authorityAccepts_of_nonce_ne (code := delegationCode auth) ?_ hnonce_ne
    rw [hself]
    exact getCode_delegate_self hdelegate hempty

/-- Applying an authorization again, right after it applies without error, changes nothing.

An accepted one is then refused by the nonce check, and pays no more refund. -/
theorem applyAuthorization_repeat
    -- The authorization applies without error and leaves `done'`.
    (h : applyAuthorization fork chainId done auth = .ok done') :
    -- Applying it again to `done'` leaves `done'`.
    applyAuthorization fork chainId done' auth = .ok done' := by
  rcases applyAuthorization_cases h with rfl | ⟨authority, hscope, hrecover,
    ⟨hrefuse, rfl⟩ | ⟨haccept, paid, state, refund, hpay, hdelegate, rfl⟩⟩
  -- A skipped authorization is skipped again.
  · exact h
  -- A refused one is refused again, and its access and read are already recorded.
  · rw [applyAuthorization_of_refused hscope hrecover
      (by rw [authorityAccepts_recordAccountRead]; exact hrefuse)]
    simp only [recordAccountRead_of_mem ((mem_accountReads_recordAccountRead _ _ _).mpr (.inl rfl)),
      insert_insert_self]
  -- An accepted one has added one to the nonce of its authority, so it is now refused.
  · have hrefuse := authorityAccepts_applyAuthorization_eq_false h hscope hrecover haccept rfl
    obtain ⟨-, hacc, -⟩ := state_payAuthorization hpay
    rw [applyAuthorization_of_refused hscope hrecover hrefuse]
    simp only [recordAccountRead_of_mem (mem_accountReads_delegate hdelegate), hacc,
      insert_insert_self]

/-- Two equal authorizations next to each other in a list give the result of one.

This holds from any delegations, after any authorizations before them. -/
theorem foldlM_applyAuthorization_append_cons_cons_self (front rest : List Authorization) :
    -- Applying `front`, the authorization twice, then `rest` is applying it once there.
    (front ++ auth :: auth :: rest).foldlM (applyAuthorization fork chainId) done =
      (front ++ auth :: rest).foldlM (applyAuthorization fork chainId) done := by
  simp only [List.foldlM_append]
  congr 1
  funext start
  cases hfirst : applyAuthorization fork chainId start auth with
  | error e => simp [List.foldlM_cons, hfirst, bind, Except.bind]
  | ok next => simp [List.foldlM_cons, hfirst, applyAuthorization_repeat hfirst, bind, Except.bind]

/-! ## The hash that an authority signs -/

/-- The hash that an authority signs ignores the parity, `r` and `s`. -/
theorem authorizationHash_signature (auth : Authorization) (yParity : UInt8) (r s : U256) :
    authorizationHash { auth with yParity := yParity, r := r, s := s } = authorizationHash auth :=
  rfl

end EthLib.Execution.Transactions
