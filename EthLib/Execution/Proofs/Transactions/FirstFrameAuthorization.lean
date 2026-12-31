module

public import EthLib.Cryptography.Hash.Collision
public import EthLib.Execution.Proofs.Transactions.Authorization
public import EthLib.Execution.Transactions.Process
import EthLib.Base.Proofs.List

/-!
# Proofs: first-frame code and entry gas from EIP-7702 authorizations

From Glamsterdam, the accepted authorizations of a call fix the code of its first frame.

They also fix the gas and reservoir left at entry, and the gas below which the frame cannot start.

The closed form also covers the case where the preparation runs out of gas.

A collision of Keccak-256 with a delegation code is the only exception.

Sources: [EIP-7702][eip7702], the charges of [EIP-2780][eip2780], and [EIP-8037][eip8037].

[eip7702]: https://eips.ethereum.org/EIPS/eip-7702#behavior
[eip2780]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-2780.md#eip-7702-authorization-processing
[eip8037]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-8037.md#transaction-level-gas-accounting-reservoir-model
-/

@[expose] public section

namespace EthLib.Execution.Transactions

open EthLib.Base EthLib.Execution.Evm EthLib.Execution.Evm.GasCosts
open EthLib.Execution.State
open EthLib.Cryptography.Hash (IsCollision)
open EthLib.Cryptography.Hash.Keccak (keccak256)
open TransactionState

private abbrev StateDelegations := Delegations StateGasMeter
/-- The code, gas left and reservoir left of a first frame, or the error that stops it. -/
private abbrev EntryView := Except EvmError (Prod ByteArray (Prod Nat Nat))

/-- Charge execution gas `e` and state gas `s`, the reservoir first, then enter with code `b`. -/
private def chargeEntry (b : ByteArray) (e s : Nat) (m : StateGasMeter) : EntryView :=
  let need := e + (s - m.reservoir)
  if m.gasLeft < need then .error .outOfGas
  else .ok (b, m.gasLeft - need, m.reservoir - s)

private theorem charge_bind_chargeEntry (b : ByteArray) (e s n : Nat) (m : StateGasMeter) :
    (m.charge n >>= chargeEntry b e s) = chargeEntry b (n + e) s m := by
  unfold StateGasMeter.charge
  split
  all_goals simp only [bind, Except.bind, chargeEntry]
  all_goals repeat' split
  all_goals try simp only [Except.ok.injEq, Prod.mk.injEq, true_and, and_true, Nat.sub_sub]
  all_goals first | rfl | omega

private theorem chargeState_bind_chargeEntry (b : ByteArray) (e s n : Nat) (m : StateGasMeter) :
    (m.chargeState n >>= chargeEntry b e s) = chargeEntry b e (n + s) m := by
  unfold StateGasMeter.chargeState
  repeat' split
  all_goals simp only [bind, Except.bind, chargeEntry]
  all_goals repeat' split
  all_goals try simp only [Except.ok.injEq, Prod.mk.injEq, true_and, and_true, Nat.sub_sub]
  all_goals first | rfl | omega

variable {f : Fork} {c : Nat} {d : Delegations StateGasMeter} {x : Authorization}
  {xs : List Authorization}
  {a t : Address} {st z : TransactionState} {u : List Address}

/-- The code of an account now, or no code when it cannot be read. -/
private def currentCode (st : TransactionState) (a : Address) :=
  (st.getAccountCode a).toOption.getD ByteArray.empty

/-- The code of an account before the transaction, or no code when it cannot be read. -/
private def preCode (st : TransactionState) (a : Address) :=
  (st.getCode (st.getPreStateAccount a).codeHash).toOption.getD ByteArray.empty

private theorem getAccountCode_eq_currentCode (hc : HasCodes st) (a : Address) :
    st.getAccountCode a = .ok (currentCode st a) := by
  unfold currentCode getAccountCode
  cases hc a with
  | intro b hb =>
    rw [hb]
    rfl

private theorem getCode_eq_preCode (hp : HasPreCodes st) (a : Address) :
    st.getCode (st.getPreStateAccount a).codeHash = .ok (preCode st a) := by
  unfold preCode
  cases hp a with
  | intro b hb =>
    rw [hb]
    rfl

/-- The authorizations that an authority accepts in order, if its code allows any. -/
private def acceptedFor (c : Nat) (st : TransactionState) (xs : List Authorization) (a : Address) :=
  if (currentCode st a).size = 0 ∨ isValidDelegation (currentCode st a) = true then
    acceptedBy c a (st.getAccount a).nonce xs
  else []

/-- The authorities that the authorizations in scope recover, in order, with repeats. -/
private def authorities (c : Nat) (xs : List Authorization) :=
  (xs.filter (authorizationInScope c)).filterMap recoverAuthority

/-- The write charge of an authority with accepted authorizations `ys`. -/
private def authWriteGas (d : StateDelegations) (a : Address) (ys : List Authorization) :=
  if ys.isEmpty = true ∨ a ∈ d.paidWrites then 0 else ACCOUNT_WRITE

/-- The state gas of an authority with accepted authorizations `ys`: account and indicator. -/
private def authStateGas (d : StateDelegations) (a : Address) (ys : List Authorization) :=
  (if ys.isEmpty = true ∨ d.state.accountExists a = true then 0 else NEW_ACCOUNT_STATE_GAS) +
    (if (ys.any (fun y => y.address != NULL_ADDRESS) && !isValidDelegation (preCode d.state a))
        ∧ a ∉ d.delegated then AUTH_BASE_STATE_GAS else 0)

private theorem chargeAuthorization_bind_chargeEntry (hp : HasPreCodes d.state) (a : Address)
    (x : Authorization) (b : ByteArray) (e s : Nat) :
    (chargeAuthorization d a x >>= chargeEntry b e s) =
      chargeEntry b (authWriteGas d a [x] + e) (authStateGas d a [x] + s) d.meter := by
  unfold chargeAuthorization authStateGas authWriteGas
  rw [getCode_eq_preCode hp]
  by_cases h : d.state.accountExists a = true
  all_goals by_cases w : a ∈ d.paidWrites
  all_goals by_cases i : (x.address ≠ NULL_ADDRESS ∧ !isValidDelegation (preCode d.state a) ∧
    a ∉ d.delegated)
  all_goals simp only [h, w, Bool.false_eq_true, ite_true, ite_false, Except.mapError,
    List.isEmpty_cons, List.any_cons, List.any_nil, Bool.or_false, false_or, bne_iff_ne,
    Bool.and_eq_true, ne_eq, and_assoc,
    bind_assoc, pure_bind, GasMeter.charge, GasMeter.chargeState, ok_bind]
  all_goals first | simp only [ite_eq_left i] | simp only [ite_eq_right i]
  all_goals simp only [pure_bind, charge_bind_chargeEntry, chargeState_bind_chargeEntry,
    Nat.add_assoc, Nat.zero_add, Nat.add_zero]

/-- The code stored under the hash of each proposed delegation code is that code. -/
private def StoredCodesAgree (st : TransactionState) (xs : List Authorization) :=
  ∀ y, y ∈ xs → ∀ b, st.getCode (keccak256 (delegationCode y)) = .ok b →
    b = delegationCode y

/-- Two proposed delegation codes with the same hash are equal. -/
private def DelegationHashesAgree (xs : List Authorization) :=
  ∀ y, y ∈ xs → ∀ w, w ∈ xs →
    keccak256 (delegationCode y) = keccak256 (delegationCode w) →
      delegationCode y = delegationCode w

variable {r : Nat}

private theorem getCode_delegate_installed (hd : delegate f st a x = .ok (z, r))
    (hs : StoredCodesAgree st (x :: xs)) :
    z.getCode (keccak256 (delegationCode x)) = .ok (delegationCode x) := by
  by_cases he : keccak256 (delegationCode x) = EMPTY_CODE_HASH
  · have h (s : TransactionState) : s.getCode (keccak256 (delegationCode x)) = .ok .empty := by
      simp only [getCode, he, ite_true]
    exact (h z).trans (congrArg Except.ok (hs x List.mem_cons_self _ (h st)))
  exact getCode_delegate_self hd he

private theorem getCode_delegate_kept (hd : delegate f st a x = .ok (z, r))
    (hs : StoredCodesAgree st (x :: xs))
    {k : Hash32} {b : ByteArray} (h : st.getCode k = .ok b) : z.getCode k = .ok b := by
  by_cases he : k = keccak256 (delegationCode x)
  · subst k
    rw [hs x List.mem_cons_self b h, getCode_delegate_installed hd hs]
  rw [getCode_delegate_of_ne hd he, h]

private theorem storedCodesAgree_delegate (hd : delegate f st a x = .ok (z, r))
    (hs : StoredCodesAgree st (x :: xs))
    (hw : DelegationHashesAgree (x :: xs)) : StoredCodesAgree z xs := by
  intro y hy b hb
  have hy' := List.mem_cons_of_mem x hy
  by_cases he : keccak256 (delegationCode y) = keccak256 (delegationCode x)
  · rw [he, getCode_delegate_installed hd hs] at hb
    exact (Except.ok.inj hb).symm.trans (hw x List.mem_cons_self y hy' he.symm)
  rw [getCode_delegate_of_ne hd he] at hb
  exact hs y hy' b hb

/-- The delegations after the read and the access of an authority. -/
private abbrev recordAuthority (d : StateDelegations) (a : Address) : StateDelegations :=
  { d with state := d.state.recordAccountRead a, accessed := d.accessed.insert a }

/-- The delegations after an accepted authorization from `a`, except the meter. -/
private def recordDelegation (d : StateDelegations) (a : Address) (x : Authorization)
    (z : TransactionState) (r : Nat) : StateDelegations :=
  { d with state := z, accessed := d.accessed.insert a, refund := d.refund + r
           paidWrites := d.paidWrites.insert a
           delegated := if x.address ≠ NULL_ADDRESS then d.delegated.insert a else d.delegated }

/-- An address is warm when it is in the set or in the list. -/
private def unionAccessKind (s : Std.ExtTreeSet Address) (us : List Address) (a : Address) :
    AccessKind :=
  if a ∈ s ∨ a ∈ us then .warm else .cold

private theorem unionAccessKind_cons (s : Std.ExtTreeSet Address) (a : Address)
    (us : List Address) :
    unionAccessKind s (a :: us) = unionAccessKind (s.insert a) us := by
  funext b
  simp [unionAccessKind, Std.ExtTreeSet.mem_insert, eq_comm (a := a), or_left_comm, or_assoc]

/-- The code of an account once its accepted authorizations apply. -/
private def finalCode (st : TransactionState) (pick : Address → List Authorization)
    (a : Address) :=
  (pick a).foldl (fun _ y => delegationCode y) (currentCode st a)

/-- An account that is not alive and that no accepted authorization touches. -/
private def staysEmpty (st : TransactionState) (pick : Address → List Authorization)
    (a : Address) :=
  !st.isAccountAlive a && (pick a).isEmpty

/-- The closed form of the first frame of a call, before the authorizations `xs`. -/
private def predictedEntry (c : Nat) (msg : Message f) (t : Address) (u : List Address)
    (xs : List Authorization) (d : StateDelegations) :=
  let pick := acceptedFor c d.state xs
  let installed := finalCode d.state pick
  let recipientCode := firstFrameCode f msg.txEnv.frame.isSome t (installed t)
  let route := if isProtocolVerifier f t then none else delegatedAddress f recipientCode
  let access := (route.map fun b =>
    accountAccessCost f (unionAccessKind d.accessed (authorities c xs) b)).getD 0
  let creation := if msg.value ≠ 0 ∧ staysEmpty d.state pick t then NEW_ACCOUNT_STATE_GAS else 0
  chargeEntry (route.elim recipientCode installed)
    ((u.map fun b => authWriteGas d b (pick b)).sum + access)
    ((u.map fun b => authStateGas d b (pick b)).sum + creation)

private theorem sum_map_eq_add_of_eq_off {g h : Address → Nat} {n : Nat} (hu : u.Nodup)
    (ha : a ∈ u) (off : ∀ b, b ≠ a → g b = h b) (onA : g a = n + h a) :
    (u.map g).sum = n + (u.map h).sum := by
  have eq := sum_map_add_eq_of_eq_off off hu ha
  omega

private theorem alive_delegate (hd : delegate f st a x = .ok (z, r))
    (guard : (st.getAccount a).nonce ≠ MAX_NONCE) :
    z.isAccountAlive a = true ∧ z.accountExists a = true := by
  have ne : (z.getAccount a) ≠ EMPTY_ACCOUNT := by
    rw [(delegate_eq_ok hd).2.1]
    intro he
    exact nonce_add_one_ne_zero guard (congrArg Account.nonce he)
  have h : z.isAccountAlive a = true := by
    cases h : z.isAccountAlive a with
    | false => exact False.elim (ne (isAccountAlive_eq_false_iff_getAccount_eq_empty.mp h))
    | true => rfl
  refine And.intro h ?_
  unfold isAccountAlive at h
  unfold accountExists
  cases he : z.getAccountOptional a
  all_goals simp [he] at h
  rfl

private theorem authStateGas_cons (existsA : z.accountExists a = true)
    (he : preCode z a = preCode d.state a) (ys : List Authorization) :
    authStateGas d a (x :: ys) =
      authStateGas d a [x] + authStateGas (recordDelegation d a x z r) a ys := by
  by_cases hz : x.address = NULL_ADDRESS
  all_goals simp [authStateGas, recordDelegation, he, existsA, hz]

private theorem authorityAccepts_eq_ok_true_iff (hc : HasCodes st) :
    authorityAccepts st a x = .ok true ↔
      ((currentCode st a).size = 0 ∨ isValidDelegation (currentCode st a) = true) ∧
      (st.getAccount a).nonce = x.nonce := by
  simp [authorityAccepts, getAccountCode_eq_currentCode hc, bind, Except.bind, pure, Except.pure]

private theorem authStateGas_recordDelegation_of_ne
    (hd : delegate f (d.state.recordAccountRead a) a x = .ok (z, r))
    {b : Address} (hb : b ≠ a) (he : preCode z b = preCode d.state b) (ys : List Authorization) :
    authStateGas d b ys = authStateGas (recordDelegation d a x z r) b ys := by
  have hx : z.accountExists b = d.state.accountExists b := by
    rw [accountExists_delegate_of_ne hd hb]
    rfl
  by_cases hz : x.address = NULL_ADDRESS
  all_goals simp [authStateGas, recordDelegation, hx, he, hz, Std.ExtTreeSet.mem_insert, Ne.symm hb]

private theorem predictedEntry_cons_accepted (msg : Message f) (t : Address)
    -- The tracked authority list has no duplicates and contains `a`.
    (hu : u.Nodup) (ha : a ∈ u)
    -- The current and pre-transaction accounts have readable code.
    (hc : HasCodes d.state) (hp : HasPreCodes d.state)
    -- Every proposed write agrees with stored bytes at its hash.
    (hs : StoredCodesAgree d.state (x :: xs))
    -- The head authorization is in scope and recovers `a`.
    (hi : authorizationInScope c x = true) (hr : recoverAuthority x = some a)
    -- Authority `a` accepts the authorization.
    (hy : authorityAccepts d.state a x = .ok true)
    -- Delegating authority `a` succeeds with state `z` and refund `r`.
    (hd : delegate f (d.state.recordAccountRead a) a x = .ok (z, r)) :
    -- Charging the head authorization commutes with the closed-form prediction.
    predictedEntry c msg t u (x :: xs) d d.meter =
      (chargeAuthorization (recordAuthority d a) a x >>=
        predictedEntry c msg t u xs (recordDelegation d a x z r)) := by
  let p := acceptedFor c d.state (x :: xs)
  let q := acceptedFor c z xs
  let n := recordDelegation d a x z r
  have hy' := (authorityAccepts_eq_ok_true_iff hc).mp hy
  have guard : (d.state.getAccount a).nonce ≠ MAX_NONCE := by
    rw [hy'.2]
    exact UInt64.ne_of_lt (nonce_lt_of_authorizationInScope hi)
  have alive := alive_delegate hd guard
  have same (b : Address) (hb : b ≠ a) : z.getAccount b = d.state.getAccount b := by
    unfold getAccount
    rw [(delegate_eq_ok hd).2.2 b hb]
    rfl
  have hold (b : Address) (hb : b ≠ a) : currentCode z b = currentCode d.state b := by
    have h : z.getAccountCode b = .ok (currentCode d.state b) := by
      rw [getAccountCode, same b hb]
      exact getCode_delegate_kept hd hs (getAccountCode_eq_currentCode hc b)
    unfold currentCode
    rw [h]
    rfl
  have pre (b : Address) : preCode z b = preCode d.state b := by
    have h : z.getCode (z.getPreStateAccount b).codeHash = .ok (preCode d.state b) := by
      have eq : z.getPreStateAccount b = d.state.getPreStateAccount b := by
        simp only [getPreStateAccount, getPreStateAccountOptional, (sameOutside_delegate hd).2]
        rfl
      rw [eq]
      exact getCode_delegate_kept hd hs (getCode_eq_preCode hp b)
    unfold preCode
    rw [h]
    rfl
  have newCode : currentCode z a = delegationCode x := by
    unfold currentCode getAccountCode
    rw [(delegate_eq_ok hd).2.1]
    simp only [getCode_delegate_installed hd hs]
    rfl
  have head : p a = x :: q a := by
    have hel := delegationCode_delegable x
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hel
    simp only [p, q, acceptedFor, ite_eq_left hy'.1, acceptedBy, hi, hr, hy'.2, newCode, hel,
      (delegate_eq_ok hd).2.1, getAccount_recordAccountRead, and_self, ite_true]
  have off (b : Address) (hb : b ≠ a) : p b = q b := by
    simp [p, q, acceptedFor, hold b hb, same b hb, acceptedBy, hi, hr, Ne.symm hb]
  have load : finalCode d.state p = finalCode z q := by
    funext b
    by_cases hb : b = a
    · subst b
      simp only [finalCode, head, List.foldl_cons, newCode]
    simp only [finalCode, off b hb, hold b hb]
  have dead : staysEmpty d.state p t = staysEmpty z q t := by
    by_cases h : t = a
    · subst t
      simp [staysEmpty, head, alive.1]
    simp only [staysEmpty, off t h, isAccountAlive, (delegate_eq_ok hd).2.2 t h,
      getAccountOptional_recordAccountRead]
  have writes : (u.map fun b => authWriteGas d b (p b)).sum =
      authWriteGas d a [x] + (u.map fun b => authWriteGas n b (q b)).sum := by
    apply sum_map_eq_add_of_eq_off hu ha
    · intro b hb
      simp [off b hb, authWriteGas, n, recordDelegation, Std.ExtTreeSet.mem_insert, Ne.symm hb]
    simp [head, authWriteGas, n, recordDelegation]
  have states : (u.map fun b => authStateGas d b (p b)).sum =
      authStateGas d a [x] + (u.map fun b => authStateGas n b (q b)).sum := by
    apply sum_map_eq_add_of_eq_off hu ha
    · intro b hb
      rw [off b hb]
      exact authStateGas_recordDelegation_of_ne hd hb (pre b) _
    rw [head]
    exact authStateGas_cons alive.2 (pre a) _
  have recs : authorities c (x :: xs) = a :: authorities c xs := by simp [authorities, hi, hr]
  unfold predictedEntry
  dsimp only
  rw [load, dead, writes, states, recs, unionAccessKind_cons, Nat.add_assoc, Nat.add_assoc,
    chargeAuthorization_bind_chargeEntry (d := recordAuthority d a) hp]
  rfl

private theorem authorities_acceptedFor_of_skipped
    (h : authorizationInScope c x = false ∨ recoverAuthority x = none) :
    authorities c (x :: xs) = authorities c xs ∧
      acceptedFor c st (x :: xs) = acceptedFor c st xs := by
  cases h with
  | inl hi =>
    constructor
    · simp [authorities, hi]
    funext b
    simp [acceptedFor, acceptedBy, hi]
  | inr hr =>
    constructor
    · cases hi : authorizationInScope c x
      all_goals simp [authorities, hi, hr]
    funext b
    simp [acceptedFor, acceptedBy, hr]

private theorem acceptedFor_of_refused (hi : authorizationInScope c x = true)
    (hr : recoverAuthority x = some a)
    (hc : HasCodes st) (hy : authorityAccepts st a x = .ok false) :
    acceptedFor c st (x :: xs) = acceptedFor c st xs := by
  funext b
  by_cases hb : b = a
  · subst b
    unfold acceptedFor
    split
    · next hel =>
        have hn : (st.getAccount a).nonce ≠ x.nonce := by
          intro eq
          have h := (authorityAccepts_eq_ok_true_iff hc).mpr (And.intro hel eq)
          rw [hy] at h
          cases h
        simp [acceptedBy, hn]
    rfl
  simp [acceptedFor, acceptedBy, hi, hr, Ne.symm hb]

private theorem applyAuthorization_of_accepted
    -- The fork is Glamsterdam or later.
    (hf : Fork.glamsterdam ≤ f)
    -- The authorization is in scope.
    (hi : authorizationInScope c x = true)
    -- It recovers `a`, and `a` accepts it.
    (hr : recoverAuthority x = some a) (hy : authorityAccepts d.state a x = .ok true)
    -- Delegating `a` succeeds with state `z` and refund `r`.
    (hd : delegate f (d.state.recordAccountRead a) a x = .ok (z, r)) :
    -- The step charges the authorization and records the delegation under the new meter.
    applyAuthorization f c d x =
      ((chargeAuthorization (recordAuthority d a) a x).mapError
        (fun e => (e, d.state.recordAccountRead a))).map
        (fun m => { recordDelegation d a x z r with meter := m }) := by
  unfold recordAuthority
  simp only [applyAuthorization, hi, hr, ite_true, authorityAccepts_recordAccountRead, hy,
    Except.mapError, bind, Except.bind, payAuthorization, hf]
  cases chargeAuthorization
    { d with state := d.state.recordAccountRead a, accessed := d.accessed.insert a } a x
  all_goals simp only [pure, Except.pure, hd, Except.map, recordDelegation]

private abbrev PrepareError := Prod EvmError TransactionState

/-- The code, gas left and reservoir left of a prepared first frame, or its error. -/
private def entryView (out : Except PrepareError (FirstFrame f StateGasMeter)) : EntryView :=
  (out.mapError Prod.fst).map (fun fr => (fr.message.code, fr.meter.gasLeft, fr.meter.reservoir))

private theorem entryView_foldlM (msg : Message f) (t : Address)
    -- The fork is at least Glamsterdam.
    (hf : Fork.glamsterdam ≤ f)
    -- The tracked authority list is duplicate-free and covers all recovered authorities.
    (hu : u.Nodup) (cover : ∀ b, b ∈ authorities c xs → b ∈ u)
    -- Current and pre-transaction codes are readable and proposed writes agree on hashes.
    (hc : HasCodes d.state) (hp : HasPreCodes d.state) (hs : StoredCodesAgree d.state xs)
    (hw : DelegationHashesAgree xs)
    -- The continuation after all authorizations.
    (k : StateDelegations → Except PrepareError (FirstFrame f StateGasMeter))
    -- The continuation matches the empty-list prediction on any readable state.
    (ok : ∀ n : StateDelegations, HasCodes n.state →
      entryView (k n) = predictedEntry c msg t u [] n n.meter) :
    -- Folding all authorizations then running `k` matches the closed-form prediction.
    entryView (xs.foldlM (applyAuthorization f c) d >>= k) =
      predictedEntry c msg t u xs d d.meter := by
  induction xs generalizing d with
  | nil => exact ok d hc
  | cons x xs ih =>
    have hs' : StoredCodesAgree d.state xs := fun y h => hs y (List.mem_cons_of_mem x h)
    have hw' : DelegationHashesAgree xs := fun y h w k =>
      hw y (List.mem_cons_of_mem x h) w (List.mem_cons_of_mem x k)
    rw [List.foldlM_cons]
    have skip (h : authorizationInScope c x = false ∨ recoverAuthority x = none)
        (he : applyAuthorization f c d x = .ok d) :
        entryView ((applyAuthorization f c d x >>= fun n =>
          xs.foldlM (applyAuthorization f c) n) >>= k) =
            predictedEntry c msg t u (x :: xs) d d.meter := by
      have eq := authorities_acceptedFor_of_skipped (st := d.state) (xs := xs) h
      rw [eq.1] at cover
      rw [he, ok_bind, ih cover hc hp hs' hw']
      simp only [predictedEntry, eq.1, eq.2]
    cases hi : authorizationInScope c x with
    | false => exact skip (.inl hi) (applyAuthorization_of_not_inScope hi)
    | true =>
      cases hr : recoverAuthority x with
      | none => exact skip (.inr hr) (applyAuthorization_of_recoverAuthority_none hr)
      | some a =>
        have recs : authorities c (x :: xs) = a :: authorities c xs := by simp [authorities, hi, hr]
        rw [recs] at cover
        have tail (b : Address) (hb : b ∈ authorities c xs) :=
          cover b (List.mem_cons_of_mem a hb)
        cases hy : authorityAccepts d.state a x with
        | error e =>
          simp [authorityAccepts, getAccountCode_eq_currentCode hc, bind, Except.bind, pure,
            Except.pure] at hy
        | ok yes =>
          cases yes with
          | false =>
            rw [applyAuthorization_of_refused hi hr hy, ok_bind,
              ih tail (d := recordAuthority d a) hc hp hs' hw']
            simp only [predictedEntry, acceptedFor_of_refused hi hr hc hy (xs := xs), recs,
              unionAccessKind_cons]
            rfl
          | true =>
            cases delegate_isOk (fork := f) (authority := a) (auth := x)
                (d.state.recordAccountRead a) with
            | intro z hd =>
              rw [predictedEntry_cons_accepted msg t hu (cover a List.mem_cons_self) hc hp hs hi hr
                  hy hd,
                applyAuthorization_of_accepted hf hi hr hy hd]
              cases chargeAuthorization (recordAuthority d a) a x with
              | error e => rfl
              | ok m =>
                exact ih tail (d := { recordDelegation d a x z _ with meter := m })
                  (hasCodes_delegate hd hc) (hasPreCodes_delegate hd hp)
                  (storedCodesAgree_delegate hd hs hw) hw'

/-- The delegate that a call to `t` resolves, if any. -/
private def delegateRoute (msg : Message f) (st : TransactionState) (t : Address) :=
  if isProtocolVerifier f t then none
  else delegatedAddress f (firstFrameCode f msg.txEnv.frame.isSome t (currentCode st t))

/-- The access charge of the delegate, if any. -/
private def delegateAccessGas (msg : Message f) (d : StateDelegations) (t : Address) :=
  ((delegateRoute msg d.state t).map fun b => accountAccessCost f (.of b d.accessed)).getD 0

private theorem predictedEntry_nil (c : Nat) (msg : Message f) (t : Address) (u : List Address)
    (d : StateDelegations) :
    -- With no authorizations left, prediction reduces to account creation and delegate access.
    predictedEntry c msg t u [] d d.meter =
      let recipientCode := firstFrameCode f msg.txEnv.frame.isSome t (currentCode d.state t)
      ((if msg.value ≠ 0 ∧ d.state.isAccountAlive t = false then
          d.meter.commit.chargeState NEW_ACCOUNT_STATE_GAS else pure d.meter.commit) >>=
        chargeEntry ((delegateRoute msg d.state t).elim recipientCode (currentCode d.state))
          (delegateAccessGas msg d t) 0) := by
  have nil : acceptedFor c d.state [] = fun _ => [] := by
    funext a
    simp [acceptedFor, acceptedBy]
  have clear (a : Address) : authStateGas d a [] = 0 := by simp [authStateGas]
  have free (a : Address) : authWriteGas d a [] = 0 := by simp [authWriteGas]
  simp only [predictedEntry, nil, clear, free, List.map_const', List.sum_replicate_nat,
    Nat.mul_zero, Nat.zero_add, finalCode, List.foldl_nil, staysEmpty,
    List.isEmpty_nil, Bool.and_true, Bool.not_eq_true']
  have eq : unionAccessKind d.accessed (authorities c []) =
      fun b => AccessKind.of b d.accessed := by
    funext b
    simp [unionAccessKind, authorities, AccessKind.of]
  rw [eq]
  by_cases h : msg.value ≠ 0 ∧ d.state.isAccountAlive t = false
  · simp only [ite_eq_left h, chargeState_bind_chargeEntry, Nat.add_zero]
    rfl
  simp only [ite_eq_right h, pure_bind]
  rfl

private theorem chargeEntry_zero_state (b : ByteArray) (cost : Nat) (m : StateGasMeter) :
    chargeEntry b cost 0 m = (m.charge cost >>= fun n => .ok (b, n.gasLeft, n.reservoir)) := by
  simp only [chargeEntry, StateGasMeter.charge, Nat.zero_sub, Nat.add_zero, Nat.sub_zero]
  split
  all_goals rfl

private theorem entryView_prepareFirstFrame {msg : Message f} (sub : Substate)
    (paid : Std.ExtTreeSet Address)
    -- The destination is a call target on a fork with two gas pools.
    (hf : Fork.glamsterdam ≤ f) (ht : msg.target = some t)
    -- Both views of the accounts have readable code.
    (hc : HasCodes st) (hp : HasPreCodes st)
    -- Writes agree with the initial store and with each other at equal hashes.
    (hs : StoredCodesAgree st xs) (hw : DelegationHashesAgree xs) (c : Nat) :
    -- The first frame matches the closed form over the distinct recovered authorities.
    entryView (prepareFirstFrame c msg st sub xs paid) =
      let m := StateGasMeter.start msg.gas msg.reservoir
      predictedEntry c msg t (authorities c xs).eraseDups xs
        { state := st, accessed := sub.accessedAddresses, refund := 0, meter := m,
          paidWrites := paid, delegated := {} } m := by
  simp only [prepareFirstFrame, ht, applyAuthorizations]
  refine entryView_foldlM msg t hf (nodup_eraseDups _) (fun _ hb => List.mem_eraseDups.mpr hb)
    hc hp hs hw _ ?_
  intro n hn
  rw [predictedEntry_nil]
  have hpec : f ≥ Fork.pectra := Nat.le_trans (by decide : Fork.pectra ≤ Fork.glamsterdam) hf
  have route : (if f ≥ Fork.pectra ∧ !isProtocolVerifier f t then
      delegatedAddress f (firstFrameCode f msg.txEnv.frame.isSome t (currentCode n.state t))
      else none) = delegateRoute msg n.state t := by
    cases hv : isProtocolVerifier f t
    all_goals simp [delegateRoute, hv, hpec]
  let s := if msg.value ≠ 0 then n.state.recordAccountRead t else n.state
  have alive : s.isAccountAlive t = n.state.isAccountAlive t := by
    unfold s
    split
    all_goals rfl
  have read (b : Address) : s.getAccountCode b = .ok (currentCode n.state b) := by
    unfold s
    split
    all_goals exact getAccountCode_eq_currentCode hn b
  have record (y : TransactionState) (b j : Address) :
      (y.recordAccountRead b).getAccountCode j = y.getAccountCode j := rfl
  dsimp only [s] at alive read
  simp only [hf, true_and, alive, record, read, route, GasMeter.commit, ite_true, ok_bind,
    GasMeter.chargeState, GasMeter.charge, delegateAccessGas, Except.mapError]
  simp only [Bool.not_eq_true']
  cases h : delegateRoute msg n.state t
  all_goals split
  case' none.isTrue => cases n.meter.commit.chargeState NEW_ACCOUNT_STATE_GAS
  case' some.isTrue => cases n.meter.commit.chargeState NEW_ACCOUNT_STATE_GAS
  all_goals simp only [Option.map, Option.getD, ok_bind, pure_bind, chargeEntry_zero_state]
  all_goals try rfl
  case some.isTrue.ok =>
    rename_i b _ m
    cases m.charge (accountAccessCost f (.of b n.accessed))
    all_goals rfl
  case some.isFalse =>
    rename_i b _
    cases n.meter.commit.charge (accountAccessCost f (.of b n.accessed))
    all_goals rfl

/-- A delegation code of the authorizations that shares its Keccak-256 hash with other bytes.

The other bytes are the code stored under that hash, or another delegation code of the list. -/
def DelegationCodeCollision (state : TransactionState) (auths : List Authorization) : Prop :=
  ∃ auth ∈ auths, ∃ other,
    -- The other bytes are stored under the hash, or set by another authorization of the list.
    (state.getCode (keccak256 (delegationCode auth)) = .ok other ∨
      ∃ auth' ∈ auths, delegationCode auth' = other) ∧
    -- They differ from the delegation code and have the same hash.
    IsCollision keccak256 (delegationCode auth, other)

/-- From Glamsterdam, accepted authorizations fix the first-frame code and gas of a call.

They give the code, the gas and reservoir left, and the out-of-gas threshold.

The only exception is a delegation code that collides under Keccak-256. -/
theorem prepareFirstFrame_call_code_gas_eq {fork : Fork} (chainId : Nat) (msg : Message fork)
    (target : Address) (st : TransactionState) (sub : Substate) (xs : List Authorization)
    -- The addresses whose account write is already paid, such as the sender.
    (paid : Std.ExtTreeSet Address)
    -- The fork is Glamsterdam or later, and the message calls `target`.
    (hf : Fork.glamsterdam ≤ fork) (ht : msg.target = some target)
    -- The current and pre-transaction accounts have readable code.
    (hc : HasCodes st) (hp : HasPreCodes st)
    -- Each stored code is keyed by its Keccak-256 hash.
    (hashed : ∀ hash code, st.getCode hash = .ok code → keccak256 code = hash) :
    -- Recovery warms an address even when its account refuses the authorization.
    let recovered :=
      ((xs.filter (authorizationInScope chainId)).filterMap recoverAuthority).eraseDups
    -- The current code of an account, or no code when it cannot be read.
    let code := fun a => (st.getAccountCode a).toOption.getD ByteArray.empty
    -- The code of an account before the transaction.
    let prior := fun a =>
      (st.getCode (st.getPreStateAccount a).codeHash).toOption.getD ByteArray.empty
    -- An authority with empty code or a delegation indicator accepts authorizations in nonce order.
    let chosen := fun a =>
      bif (code a).size == 0 || isValidDelegation (code a) then
        acceptedBy chainId a (st.getAccount a).nonce xs
      else []
    -- The code of an account once its accepted authorizations apply.
    let installed := fun a => (chosen a).foldl (fun _ x => delegationCode x) (code a)
    -- Each authority pays for at most one write, one account and one new indicator.
    let writes := (recovered.map fun a =>
      bif (chosen a).isEmpty || paid.contains a then 0 else ACCOUNT_WRITE).sum
    -- The state gas of each authority: a new account and a new delegation indicator.
    let authState := (recovered.map fun a =>
      (bif (chosen a).isEmpty || st.accountExists a then 0 else NEW_ACCOUNT_STATE_GAS) +
      (bif (chosen a).any (fun x => x.address != NULL_ADDRESS) && !isValidDelegation (prior a)
       then AUTH_BASE_STATE_GAS else 0)).sum
    -- An accepted authorization makes the recipient live, even when it clears code.
    let creation := bif msg.value != 0 && (!st.isAccountAlive target && (chosen target).isEmpty)
      then NEW_ACCOUNT_STATE_GAS else 0
    -- Resolve at most one delegation after selecting the recipient code for this frame.
    let recipientCode := firstFrameCode fork msg.txEnv.frame.isSome target (installed target)
    let route := bif isProtocolVerifier fork target then none
      else delegatedAddress fork recipientCode
    -- The delegate is warm if it was accessed before or is a recovered authority.
    let access := (route.map fun a => accountAccessCost fork
      (bif sub.accessedAddresses.contains a || recovered.contains a then .warm else .cold)).getD 0
    -- The reservoir pays the state gas first, and the gas left pays the rest.
    let need := writes + access + (authState + creation - msg.reservoir)
    (((prepareFirstFrame (Meter := StateGasMeter) chainId msg st sub xs paid).mapError
        Prod.fst).map (fun f => (f.message.code, f.meter.gasLeft, f.meter.reservoir)) =
      -- The preparation runs out of gas exactly when the gas is below the threshold.
      if msg.gas < need then .error .outOfGas
      -- Otherwise it gives the installed or delegate code, the gas left and the reservoir left.
      else .ok (route.elim recipientCode installed, msg.gas - need,
        msg.reservoir - (authState + creation))) ∨
    -- Or a delegation code of the list collides with other bytes under Keccak-256.
    DelegationCodeCollision st xs := by
  by_cases collision : DelegationCodeCollision st xs
  · exact .inr collision
  refine .inl ?_
  -- Without a collision, every stored code and every pair of proposals agree at equal hashes.
  have hs : StoredCodesAgree st xs := fun x hx old hold =>
    Classical.byContradiction fun ne =>
      collision ⟨x, hx, old, .inl hold, Ne.symm ne, (hashed _ _ hold).symm⟩
  have hw : DelegationHashesAgree xs := fun x hx y hy he =>
    Classical.byContradiction fun ne => collision ⟨x, hx, _, .inr ⟨y, hy, rfl⟩, ne, he⟩
  dsimp only
  have h := entryView_prepareFirstFrame (msg := msg) sub paid hf ht hc hp hs hw chainId
  rw [entryView] at h
  rw [h]
  have emp (a : Address) : a ∉ ({} : Std.ExtTreeSet Address) := by simp
  simp only [predictedEntry, authStateGas, emp, not_false_eq_true, and_true, staysEmpty,
    Bool.and_eq_true, Bool.not_eq_true', unionAccessKind, Bool.cond_eq_ite, Bool.or_eq_true,
    Std.ExtTreeSet.contains_iff_mem, List.contains_iff_mem, List.mem_eraseDups, bne_iff_ne,
    beq_iff_eq]
  rfl

end EthLib.Execution.Transactions
