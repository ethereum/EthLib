module

public import EthLib.Base.Proofs.List
public import EthLib.Execution.Proofs.Transactions.Authorization
public import EthLib.Execution.Transactions.Process

/-!
# Proofs: first-frame code and entry gas from EIP-7702 authorizations

From Glamsterdam, `prepareFirstFrame` with `StateGasMeter` is determined by accepted authorizations.

Sources: [EIP-7702][eip7702] and [EIP-8037][eip8037].

[eip7702]: https://eips.ethereum.org/EIPS/eip-7702
[eip8037]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-8037.md#transaction-level-gas-accounting-reservoir-model
-/

@[expose] public section

namespace EthLib.Execution.Transactions

open EthLib.Base EthLib.Execution.Evm EthLib.Execution.Evm.GasCosts
open EthLib.Execution.Transactions EthLib.Execution.State
open EthLib.Cryptography.Hash.Keccak (keccak256)
open TransactionState

private abbrev D := Delegations StateGasMeter
private abbrev Output := Except EvmError (Prod ByteArray (Prod Nat Nat))

private def due (b : ByteArray) (e s : Nat) (m : StateGasMeter) : Output :=
  let need := e + (s - m.reservoir)
  if m.gasLeft < need then .error .outOfGas
  else .ok (b, m.gasLeft - need, m.reservoir - s)

private theorem execBill (b : ByteArray) (e s n : Nat) (m : StateGasMeter) :
    (m.charge n >>= due b e s) = due b (n + e) s m := by
  unfold StateGasMeter.charge
  split
  all_goals simp only [bind, Except.bind, due]
  all_goals repeat' split
  all_goals try simp only [Except.ok.injEq, Prod.mk.injEq, true_and, and_true, Nat.sub_sub]
  all_goals first | rfl | omega

private theorem stateBill (b : ByteArray) (e s n : Nat) (m : StateGasMeter) :
    (m.chargeState n >>= due b e s) = due b e (n + s) m := by
  unfold StateGasMeter.chargeState
  repeat' split
  all_goals simp only [bind, Except.bind, due]
  all_goals repeat' split
  all_goals try simp only [Except.ok.injEq, Prod.mk.injEq, true_and, and_true, Nat.sub_sub]
  all_goals first | rfl | omega

variable {f : Fork} {c : Nat} {d : Delegations StateGasMeter} {x : Authorization}
  {xs : List Authorization}
  {a t : Address} {st z : TransactionState} {u : List Address}

private def code (st : TransactionState) (a : Address) :=
  (st.getAccountCode a).toOption.getD ByteArray.empty

private def prior (st : TransactionState) (a : Address) :=
  (st.getCode (st.getPreStateAccount a).codeHash).toOption.getD ByteArray.empty

private theorem readCode (hc : HasCodes st) (a : Address) :
    st.getAccountCode a = .ok (code st a) := by
  unfold code getAccountCode
  cases hc a with
  | intro b hb =>
    rw [hb]
    rfl

private theorem readPrior (hp : HasPreCodes st) (a : Address) :
    st.getCode (st.getPreStateAccount a).codeHash = .ok (prior st a) := by
  unfold prior
  cases hp a with
  | intro b hb =>
    rw [hb]
    rfl

private def chosen (c : Nat) (st : TransactionState) (xs : List Authorization) (a : Address) :=
  if (code st a).size = 0 \/ isValidDelegation (code st a) = true then
    acceptedBy c a (st.getAccount a).nonce xs
  else []

private def seen (c : Nat) (xs : List Authorization) :=
  (xs.filter (authorizationInScope c)).filterMap recoverAuthority

private def writeCost (d : D) (a : Address) (ys : List Authorization) :=
  if ys.isEmpty = true \/ Membership.mem d.paidWrites a then 0 else ACCOUNT_WRITE

private def stateCost (d : D) (a : Address) (ys : List Authorization) :=
  (if ys.isEmpty = true \/ d.state.accountExists a = true then 0 else NEW_ACCOUNT_STATE_GAS) +
    (if (ys.any (fun y => y.address != NULL_ADDRESS) && !isValidDelegation (prior d.state a))
        /\ Not (Membership.mem d.delegated a) then AUTH_BASE_STATE_GAS else 0)

private def extra (d : D) (a : Address) (x : Authorization) :=
  (if d.state.accountExists a then 0 else NEW_ACCOUNT_STATE_GAS) +
    (if Ne x.address NULL_ADDRESS /\ !isValidDelegation (prior d.state a) /\
        Not (Membership.mem d.delegated a) then AUTH_BASE_STATE_GAS else 0)

private def firstWrite (d : D) (a : Address) :=
  if Membership.mem d.paidWrites a then 0 else ACCOUNT_WRITE

private theorem okBind {A B E : Type} (v : A) (k : A -> Except E B) :
    (Except.ok v >>= k) = k v := rfl

private theorem payBill (hp : HasPreCodes d.state) (a : Address) (x : Authorization)
    (b : ByteArray) (e s : Nat) :
    (chargeAuthorization d a x >>= due b e s) =
      due b (firstWrite d a + e) (extra d a x + s) d.meter := by
  unfold chargeAuthorization extra firstWrite
  rw [readPrior hp]
  by_cases h : d.state.accountExists a = true
  all_goals by_cases w : Membership.mem d.paidWrites a
  all_goals by_cases i : (Ne x.address NULL_ADDRESS /\ !isValidDelegation (prior d.state a) /\
    Not (Membership.mem d.delegated a))
  all_goals simp only [h, w, Bool.false_eq_true, ite_true, ite_false, Except.mapError,
    bind_assoc, pure_bind, GasMeter.charge, GasMeter.chargeState, okBind]
  all_goals first | simp only [ite_eq_left i] | simp only [ite_eq_right i]
  all_goals simp only [pure_bind, execBill, stateBill, Nat.add_assoc, Nat.zero_add, Nat.add_zero]

private def Safe (st : TransactionState) (xs : List Authorization) :=
  forall y, Membership.mem xs y -> forall b, st.getCode (keccak256 (delegationCode y)) = .ok b ->
    b = delegationCode y

private def Agree (xs : List Authorization) :=
  forall y, Membership.mem xs y -> forall w, Membership.mem xs w ->
    keccak256 (delegationCode y) = keccak256 (delegationCode w) ->
      delegationCode y = delegationCode w

variable {r : Nat}

private theorem installedCode (hd : delegate f st a x = .ok (z, r))
    (hs : Safe st (x :: xs)) :
    z.getCode (keccak256 (delegationCode x)) = .ok (delegationCode x) := by
  by_cases he : keccak256 (delegationCode x) = EMPTY_CODE_HASH
  { have h (s : TransactionState) : s.getCode (keccak256 (delegationCode x)) = .ok .empty := by
      simp only [getCode, he, ite_true]
    exact (h z).trans (congrArg Except.ok (hs x List.mem_cons_self _ (h st))) }
  exact getCode_delegate_self hd he

private theorem kept (hd : delegate f st a x = .ok (z, r)) (hs : Safe st (x :: xs))
    {k : Hash32} {b : ByteArray} (h : st.getCode k = .ok b) : z.getCode k = .ok b := by
  by_cases he : k = keccak256 (delegationCode x)
  { subst k
    rw [hs x List.mem_cons_self b h, installedCode hd hs] }
  rw [getCode_delegate_of_ne hd he, h]

private theorem safeTail (hd : delegate f st a x = .ok (z, r)) (hs : Safe st (x :: xs))
    (hw : Agree (x :: xs)) : Safe z xs := by
  intro y hy b hb
  have hy' := List.mem_cons_of_mem x hy
  by_cases he : keccak256 (delegationCode y) = keccak256 (delegationCode x)
  { rw [he, installedCode hd hs] at hb
    exact (Except.ok.inj hb).symm.trans (hw x List.mem_cons_self y hy' he.symm) }
  rw [getCode_delegate_of_ne hd he] at hb
  exact hs y hy' b hb

private abbrev touch (d : D) (a : Address) : D :=
  { d with state := d.state.recordAccountRead a, accessed := d.accessed.insert a }

private def recordWrite (d : D) (a : Address) (x : Authorization) (z : TransactionState)
    (r : Nat) : D :=
  { d with state := z, accessed := d.accessed.insert a, refund := d.refund + r
           paidWrites := d.paidWrites.insert a
           delegated := if Ne x.address NULL_ADDRESS then d.delegated.insert a else d.delegated }

private def accessKind (s : Std.ExtTreeSet Address) (us : List Address) (a : Address) :
    AccessKind :=
  if Membership.mem s a \/ Membership.mem us a then .warm else .cold

private theorem accessInsert (s : Std.ExtTreeSet Address) (a : Address) (us : List Address) :
    accessKind s (a :: us) = accessKind (s.insert a) us := by
  funext b
  simp [accessKind, Std.ExtTreeSet.mem_insert, eq_comm (a := a), or_left_comm, or_assoc]

private def loaded (st : TransactionState) (pick : Address -> List Authorization) (a : Address) :=
  (pick a).foldl (fun _ y => delegationCode y) (code st a)

private def vacant (st : TransactionState) (pick : Address -> List Authorization) (a : Address) :=
  !st.isAccountAlive a && (pick a).isEmpty

private def predict (c : Nat) (msg : Message f) (t : Address) (u : List Address)
    (xs : List Authorization) (d : D) :=
  let pick := chosen c d.state xs
  let installed := loaded d.state pick
  let recipientCode := firstFrameCode f msg.txEnv.frame.isSome t (installed t)
  let route := if isProtocolVerifier f t then none else delegatedAddress f recipientCode
  let access := (route.map fun b =>
    accountAccessCost f (accessKind d.accessed (seen c xs) b)).getD 0
  let creation := if Ne msg.value 0 /\ vacant d.state pick t then NEW_ACCOUNT_STATE_GAS else 0
  due (route.elim recipientCode installed)
    ((u.map fun b => writeCost d b (pick b)).sum + access)
    ((u.map fun b => stateCost d b (pick b)).sum + creation)

private theorem sumStep {g h : Address -> Nat} {n : Nat} (hu : u.Nodup)
    (ha : Membership.mem u a) (off : forall b, Ne b a -> g b = h b) (onA : g a = n + h a) :
    (u.map g).sum = n + (u.map h).sum := by
  have eq := sum_map_add_eq_of_eq_off off hu ha
  omega

private theorem live (hd : delegate f st a x = .ok (z, r))
    (guard : Ne (st.getAccount a).nonce MAX_NONCE) :
    z.isAccountAlive a = true /\ z.accountExists a = true := by
  have ne : Ne (z.getAccount a) EMPTY_ACCOUNT := by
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

private theorem stepCost (existsA : z.accountExists a = true)
    (he : prior z a = prior d.state a) (ys : List Authorization) :
    stateCost d a (x :: ys) = extra d a x + stateCost (recordWrite d a x z r) a ys := by
  by_cases hz : x.address = NULL_ADDRESS
  all_goals simp [stateCost, extra, recordWrite, he, existsA, hz]

private theorem accepts (hc : HasCodes st) :
    authorityAccepts st a x = .ok true <->
      ((code st a).size = 0 \/ isValidDelegation (code st a) = true) /\
      (st.getAccount a).nonce = x.nonce := by
  simp [authorityAccepts, readCode hc, bind, Except.bind, pure, Except.pure]

private theorem otherCost (hd : delegate f (d.state.recordAccountRead a) a x = .ok (z, r))
    {b : Address} (hb : Ne b a) (he : prior z b = prior d.state b) (ys : List Authorization) :
    stateCost d b ys = stateCost (recordWrite d a x z r) b ys := by
  have hx : z.accountExists b = d.state.accountExists b := by
    rw [accountExists_delegate_of_ne hd hb]
    rfl
  by_cases hz : x.address = NULL_ADDRESS
  all_goals simp [stateCost, recordWrite, hx, he, hz, Std.ExtTreeSet.mem_insert, Ne.symm hb]

private theorem consume (msg : Message f) (t : Address)
    -- The tracked authority list has no duplicates and contains `a`.
    (hu : u.Nodup) (ha : Membership.mem u a)
    -- The current and pre-transaction accounts have readable code.
    (hc : HasCodes d.state) (hp : HasPreCodes d.state)
    -- Every proposed write agrees with stored bytes at its hash.
    (hs : Safe d.state (x :: xs))
    -- The head authorization is in scope and recovers `a`.
    (hi : authorizationInScope c x = true) (hr : recoverAuthority x = some a)
    -- Authority `a` accepts the authorization.
    (hy : authorityAccepts d.state a x = .ok true)
    -- Delegating authority `a` succeeds with state `z` and refund `r`.
    (hd : delegate f (d.state.recordAccountRead a) a x = .ok (z, r)) :
    -- Charging the head authorization commutes with the closed-form prediction.
    predict c msg t u (x :: xs) d d.meter =
      (chargeAuthorization (touch d a) a x >>= predict c msg t u xs (recordWrite d a x z r)) := by
  let p := chosen c d.state (x :: xs)
  let q := chosen c z xs
  let n := recordWrite d a x z r
  have hy' := (accepts hc).mp hy
  have guard : Ne (d.state.getAccount a).nonce MAX_NONCE := by
    rw [hy'.2]
    exact UInt64.ne_of_lt (nonce_lt_of_authorizationInScope hi)
  have alive := live hd guard
  have same (b : Address) (hb : Ne b a) : z.getAccount b = d.state.getAccount b := by
    unfold getAccount
    rw [(delegate_eq_ok hd).2.2 b hb]
    rfl
  have hold (b : Address) (hb : Ne b a) : code z b = code d.state b := by
    have h : z.getAccountCode b = .ok (code d.state b) := by
      rw [getAccountCode, same b hb]
      exact kept hd hs (readCode hc b)
    unfold code
    rw [h]
    rfl
  have pre (b : Address) : prior z b = prior d.state b := by
    have h : z.getCode (z.getPreStateAccount b).codeHash = .ok (prior d.state b) := by
      have eq : z.getPreStateAccount b = d.state.getPreStateAccount b := by
        simp only [getPreStateAccount, getPreStateAccountOptional, (sameOutside_delegate hd).2]
        rfl
      rw [eq]
      exact kept hd hs (readPrior hp b)
    unfold prior
    rw [h]
    rfl
  have newCode : code z a = delegationCode x := by
    unfold code getAccountCode
    rw [(delegate_eq_ok hd).2.1]
    simp only [installedCode hd hs]
    rfl
  have head : p a = x :: q a := by
    have hel := delegationCode_delegable x
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hel
    simp only [p, q, chosen, ite_eq_left hy'.1, acceptedBy, hi, hr, hy'.2, newCode, hel,
      (delegate_eq_ok hd).2.1, getAccount_recordAccountRead, and_self, ite_true]
  have off (b : Address) (hb : Ne b a) : p b = q b := by
    simp [p, q, chosen, hold b hb, same b hb, acceptedBy, hi, hr, Ne.symm hb]
  have load : loaded d.state p = loaded z q := by
    funext b
    by_cases hb : b = a
    { subst b
      simp only [loaded, head, List.foldl_cons, newCode] }
    simp only [loaded, off b hb, hold b hb]
  have dead : vacant d.state p t = vacant z q t := by
    by_cases h : t = a
    { subst t
      simp [vacant, head, alive.1] }
    simp only [vacant, off t h, isAccountAlive, (delegate_eq_ok hd).2.2 t h,
      getAccountOptional_recordAccountRead]
  have writes : (u.map fun b => writeCost d b (p b)).sum =
      firstWrite d a + (u.map fun b => writeCost n b (q b)).sum := by
    apply sumStep hu ha
    { intro b hb
      simp [off b hb, writeCost, n, recordWrite, Std.ExtTreeSet.mem_insert, Ne.symm hb] }
    simp [head, writeCost, n, recordWrite, firstWrite]
  have states : (u.map fun b => stateCost d b (p b)).sum =
      extra d a x + (u.map fun b => stateCost n b (q b)).sum := by
    apply sumStep hu ha
    { intro b hb
      rw [off b hb]
      exact otherCost hd hb (pre b) _ }
    rw [head]
    exact stepCost alive.2 (pre a) _
  have recs : seen c (x :: xs) = a :: seen c xs := by simp [seen, hi, hr]
  unfold predict
  dsimp only
  rw [load, dead, writes, states, recs, accessInsert, Nat.add_assoc, Nat.add_assoc,
    payBill (d := touch d a) hp]
  rfl

private theorem skipped (h : authorizationInScope c x = false \/ recoverAuthority x = none) :
    seen c (x :: xs) = seen c xs /\ chosen c st (x :: xs) = chosen c st xs := by
  cases h with
  | inl hi =>
    constructor
    { simp [seen, hi] }
    funext b
    simp [chosen, acceptedBy, hi]
  | inr hr =>
    constructor
    { cases hi : authorizationInScope c x
      all_goals simp [seen, hi, hr] }
    funext b
    simp [chosen, acceptedBy, hr]

private theorem refused (hi : authorizationInScope c x = true) (hr : recoverAuthority x = some a)
    (hc : HasCodes st) (hy : authorityAccepts st a x = .ok false) :
    chosen c st (x :: xs) = chosen c st xs := by
  funext b
  by_cases hb : b = a
  { subst b
    unfold chosen
    split
    { next hel =>
        have hn : Ne (st.getAccount a).nonce x.nonce := by
          intro eq
          have h := (accepts hc).mpr (And.intro hel eq)
          rw [hy] at h
          cases h
        simp [acceptedBy, hn] }
    rfl }
  simp [chosen, acceptedBy, hi, hr, Ne.symm hb]

private theorem accepted (hf : Fork.glamsterdam <= f) (hi : authorizationInScope c x = true)
    (hr : recoverAuthority x = some a) (hy : authorityAccepts d.state a x = .ok true)
    (hd : delegate f (d.state.recordAccountRead a) a x = .ok (z, r)) :
    applyAuthorization f c d x =
      ((chargeAuthorization (touch d a) a x).mapError
        (fun e => (e, d.state.recordAccountRead a))).map
        (fun m => { recordWrite d a x z r with meter := m }) := by
  unfold touch
  simp only [applyAuthorization, hi, hr, ite_true, authorityAccepts_recordAccountRead, hy,
    Except.mapError, bind, Except.bind, payAuthorization, hf]
  cases chargeAuthorization
    { d with state := d.state.recordAccountRead a, accessed := d.accessed.insert a } a x
  all_goals simp only [pure, Except.pure, hd, Except.map, recordWrite]

private abbrev Errors := Prod EvmError TransactionState

private def viewFrame (out : Except Errors (FirstFrame f StateGasMeter)) : Output :=
  (out.mapError Prod.fst).map (fun fr => (fr.message.code, fr.meter.gasLeft, fr.meter.reservoir))

private theorem foldBill (msg : Message f) (t : Address)
    -- The fork is at least Glamsterdam.
    (hf : Fork.glamsterdam <= f)
    -- The tracked authority list is duplicate-free and covers all recovered authorities.
    (hu : u.Nodup) (cover : forall b, Membership.mem (seen c xs) b -> Membership.mem u b)
    -- Current and pre-transaction codes are readable and proposed writes agree on hashes.
    (hc : HasCodes d.state) (hp : HasPreCodes d.state) (hs : Safe d.state xs) (hw : Agree xs)
    -- The continuation after all authorizations.
    (k : D -> Except Errors (FirstFrame f StateGasMeter))
    -- The continuation matches the empty-list prediction on any readable state.
    (ok : forall n : D, HasCodes n.state -> viewFrame (k n) = predict c msg t u [] n n.meter) :
    -- Folding all authorizations then running `k` matches the closed-form prediction.
    viewFrame (xs.foldlM (applyAuthorization f c) d >>= k) = predict c msg t u xs d d.meter := by
  induction xs generalizing d with
  | nil => exact ok d hc
  | cons x xs ih =>
    have hs' : Safe d.state xs := fun y h => hs y (List.mem_cons_of_mem x h)
    have hw' : Agree xs := fun y h w k =>
      hw y (List.mem_cons_of_mem x h) w (List.mem_cons_of_mem x k)
    rw [List.foldlM_cons]
    have skip (h : authorizationInScope c x = false \/ recoverAuthority x = none)
        (he : applyAuthorization f c d x = .ok d) :
        viewFrame ((applyAuthorization f c d x >>= fun n =>
          xs.foldlM (applyAuthorization f c) n) >>= k) = predict c msg t u (x :: xs) d d.meter := by
      have eq := skipped (st := d.state) (xs := xs) h
      rw [eq.1] at cover
      rw [he, okBind, ih cover hc hp hs' hw']
      simp only [predict, eq.1, eq.2]
    cases hi : authorizationInScope c x with
    | false => exact skip (.inl hi) (applyAuthorization_of_not_inScope hi)
    | true =>
      cases hr : recoverAuthority x with
      | none => exact skip (.inr hr) (applyAuthorization_of_recoverAuthority_none hr)
      | some a =>
        have recs : seen c (x :: xs) = a :: seen c xs := by simp [seen, hi, hr]
        rw [recs] at cover
        have tail (b : Address) (hb : Membership.mem (seen c xs) b) :=
          cover b (List.mem_cons_of_mem a hb)
        cases hy : authorityAccepts d.state a x with
        | error e =>
          simp [authorityAccepts, readCode hc, bind, Except.bind, pure, Except.pure] at hy
        | ok yes =>
          cases yes with
          | false =>
            rw [applyAuthorization_of_refused hi hr hy, okBind,
              ih tail (d := touch d a) hc hp hs' hw']
            simp only [predict, refused hi hr hc hy (xs := xs), recs, accessInsert]
            rfl
          | true =>
            cases delegate_isOk (fork := f) (authority := a) (auth := x)
                (d.state.recordAccountRead a) with
            | intro z hd =>
              rw [consume msg t hu (cover a List.mem_cons_self) hc hp hs hi hr hy hd,
                accepted hf hi hr hy hd]
              cases chargeAuthorization (touch d a) a x with
              | error e => rfl
              | ok m =>
                exact ih tail (d := { recordWrite d a x z _ with meter := m })
                  (hasCodes_delegate hd hc) (hasPreCodes_delegate hd hp) (safeTail hd hs hw) hw'

private theorem zeroBill (u : List Address) : (u.map fun _ => 0).sum = 0 := by
  induction u with
  | nil => rfl
  | cons b bs ih => rw [List.map_cons, List.sum_cons, ih, Nat.zero_add]

private def routeTo (msg : Message f) (st : TransactionState) (t : Address) :=
  if isProtocolVerifier f t then none
  else delegatedAddress f (firstFrameCode f msg.txEnv.frame.isSome t (code st t))

private def lookupCost (msg : Message f) (d : D) (t : Address) :=
  ((routeTo msg d.state t).map fun b => accountAccessCost f (.of b d.accessed)).getD 0

private theorem nilBill (c : Nat) (msg : Message f) (t : Address) (u : List Address) (d : D) :
    -- With no authorizations left, prediction reduces to account creation and delegate access.
    predict c msg t u [] d d.meter =
      let recipientCode := firstFrameCode f msg.txEnv.frame.isSome t (code d.state t)
      ((if Ne msg.value 0 /\ d.state.isAccountAlive t = false then
          d.meter.commit.chargeState NEW_ACCOUNT_STATE_GAS else pure d.meter.commit) >>=
        due ((routeTo msg d.state t).elim recipientCode (code d.state))
          (lookupCost msg d t) 0) := by
  have nil : chosen c d.state [] = fun _ => [] := by
    funext a
    simp [chosen, acceptedBy]
  have clear (a : Address) : stateCost d a [] = 0 := by simp [stateCost]
  have free (a : Address) : writeCost d a [] = 0 := by simp [writeCost]
  simp only [predict, nil, clear, free, zeroBill, Nat.zero_add, loaded, List.foldl_nil, vacant,
    List.isEmpty_nil, Bool.and_true, Bool.not_eq_true']
  have eq : accessKind d.accessed (seen c []) = fun b => AccessKind.of b d.accessed := by
    funext b
    simp [accessKind, seen, AccessKind.of]
  rw [eq]
  by_cases h : Ne msg.value 0 /\ d.state.isAccountAlive t = false
  { simp only [ite_eq_left h, stateBill, Nat.add_zero]
    rfl }
  simp only [ite_eq_right h, pure_bind]
  rfl

private theorem finishBill (b : ByteArray) (cost : Nat) (m : StateGasMeter) :
    due b cost 0 m = (m.charge cost >>= fun n => .ok (b, n.gasLeft, n.reservoir)) := by
  simp only [due, StateGasMeter.charge, Nat.zero_sub, Nat.add_zero, Nat.sub_zero]
  split
  all_goals rfl

private theorem entry {msg : Message f} (sub : Substate) (paid : Std.ExtTreeSet Address)
    -- The destination is a call target on a fork with two gas pools.
    (hf : Fork.glamsterdam <= f) (ht : msg.target = some t)
    -- Both views of the accounts have readable code.
    (hc : HasCodes st) (hp : HasPreCodes st)
    -- Writes agree with the initial store and with each other at equal hashes.
    (hs : Safe st xs) (hw : Agree xs) (c : Nat) :
    -- The fresh meter faces the total demand over distinct recovered authorities.
    viewFrame (prepareFirstFrame c msg st sub xs paid) =
      let m := StateGasMeter.start msg.gas msg.reservoir
      predict c msg t (seen c xs).eraseDups xs
        { state := st, accessed := sub.accessedAddresses, refund := 0, meter := m,
          paidWrites := paid, delegated := {} } m := by
  simp only [prepareFirstFrame, ht, applyAuthorizations]
  refine foldBill msg t hf (nodup_eraseDups _) (fun _ hb => List.mem_eraseDups.mpr hb)
    hc hp hs hw _ ?_
  intro n hn
  rw [nilBill]
  have hpec : f >= Fork.pectra := Nat.le_trans (by decide : Fork.pectra <= Fork.glamsterdam) hf
  have route : (if f >= Fork.pectra /\ !isProtocolVerifier f t then
      delegatedAddress f (firstFrameCode f msg.txEnv.frame.isSome t (code n.state t))
      else none) = routeTo msg n.state t := by
    cases hv : isProtocolVerifier f t
    all_goals simp [routeTo, hv, hpec]
  let s := if Ne msg.value 0 then n.state.recordAccountRead t else n.state
  have alive : s.isAccountAlive t = n.state.isAccountAlive t := by
    unfold s
    split
    all_goals rfl
  have read (b : Address) : s.getAccountCode b = .ok (code n.state b) := by
    unfold s
    split
    all_goals exact readCode hn b
  have record (y : TransactionState) (b j : Address) :
      (y.recordAccountRead b).getAccountCode j = y.getAccountCode j := rfl
  dsimp only [s] at alive read
  simp only [hf, true_and, alive, record, read, route, GasMeter.commit, ite_true, okBind,
    GasMeter.chargeState, GasMeter.charge, lookupCost, Except.mapError]
  simp only [Bool.not_eq_true']
  cases h : routeTo msg n.state t
  all_goals split
  case' none.isTrue => cases n.meter.commit.chargeState NEW_ACCOUNT_STATE_GAS
  case' some.isTrue => cases n.meter.commit.chargeState NEW_ACCOUNT_STATE_GAS
  all_goals simp only [Option.map, Option.getD, okBind, pure_bind, finishBill]
  all_goals try rfl
  case some.isTrue.ok =>
    rename_i b _ m
    cases m.charge (accountAccessCost f (.of b n.accessed))
    all_goals rfl
  case some.isFalse =>
    rename_i b _
    cases n.meter.commit.charge (accountAccessCost f (.of b n.accessed))
    all_goals rfl

/-- Authorizations determine the first-frame code and least gas for a Glamsterdam call. -/
theorem prepareFirstFrame_call_code_gas_eq {fork : Fork} (chainId : Nat) (msg : Message fork)
    (target : Address)
    (st : TransactionState) (sub : Substate) (xs : List Authorization)
    (paid : Std.ExtTreeSet Address)
    -- The call pays for accepted writes from the two pools.
    (hf : Fork.glamsterdam <= fork) (ht : msg.target = some target)
    -- The current and pre-transaction accounts have readable code.
    (hc : HasCodes st) (hp : HasPreCodes st)
    -- Proposed writes agree with stored bytes at their own hashes.
    (hs : forall x, Membership.mem xs x -> forall old,
      st.getCode (keccak256 (delegationCode x)) = .ok old -> old = delegationCode x)
    -- Two proposals in this list agree if they write the same hash.
    (hw : forall x, Membership.mem xs x -> forall y, Membership.mem xs y ->
      keccak256 (delegationCode x) = keccak256 (delegationCode y) ->
        delegationCode x = delegationCode y) :
    -- Recovery warms an address even when its account refuses the tuple.
    let recovered :=
      ((xs.filter (authorizationInScope chainId)).filterMap recoverAuthority).eraseDups
    let code := fun a => (st.getAccountCode a).toOption.getD ByteArray.empty
    let prior := fun a =>
      (st.getCode (st.getPreStateAccount a).codeHash).toOption.getD ByteArray.empty
    -- Only an eligible authority follows its nonce sequence.
    let chosen := fun a =>
      bif (code a).size == 0 || isValidDelegation (code a) then
        acceptedBy chainId a (st.getAccount a).nonce xs
      else []
    let installed := fun a => (chosen a).foldl (fun _ x => delegationCode x) (code a)
    -- Each authority pays for at most one write, one account and one new indicator.
    let writes := (recovered.map fun a =>
      bif (chosen a).isEmpty || paid.contains a then 0 else ACCOUNT_WRITE).sum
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
    let access := (route.map fun a => accountAccessCost fork
      (bif sub.accessedAddresses.contains a || recovered.contains a then .warm else .cold)).getD 0
    -- The exact threshold leaves zero execution gas at equality.
    forall g r : Nat,
      let need := writes + access + (authState + creation - r)
      ((prepareFirstFrame (Meter := StateGasMeter) chainId { msg with gas := g, reservoir := r }
        st sub xs paid).mapError Prod.fst).map
          (fun f => (f.message.code, f.meter.gasLeft, f.meter.reservoir)) =
        if g < need then .error .outOfGas
        else .ok (route.elim recipientCode installed, g - need, r - (authState + creation)) := by
  dsimp only
  intro g r
  have h := entry (msg := { msg with gas := g, reservoir := r }) sub paid hf ht hc hp hs hw chainId
  rw [viewFrame] at h
  rw [h]
  have emp (a : Address) : Not (Membership.mem ({} : Std.ExtTreeSet Address) a) := by simp
  simp only [predict, stateCost, emp, not_false_eq_true, and_true, vacant, Bool.and_eq_true,
    Bool.not_eq_true', accessKind, Bool.cond_eq_ite, Bool.or_eq_true,
    Std.ExtTreeSet.contains_iff_mem, List.contains_iff_mem, List.mem_eraseDups, bne_iff_ne,
    beq_iff_eq]
  rfl

end EthLib.Execution.Transactions
