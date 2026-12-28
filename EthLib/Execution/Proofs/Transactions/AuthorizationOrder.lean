module

public import EthLib.Cryptography.Hash.Collision
public import EthLib.Execution.Proofs.Transactions.CounterMeter
public import EthLib.Execution.Proofs.Transactions.FirstFrame

/-!
# Proofs: reordering EIP-7702 authorizations

[EIP-7702][eip7702] applies the authorizations of a transaction in the order of its list.

A new order that keeps the tuples of each authority in their order prepares the same first frame.

It assumes that the state holds each code under its hash, and the code of every account.

From Glamsterdam it also assumes the code of every account before the transaction.

The only exception is a Keccak-256 collision of a delegation code.

[eip7702]: https://eips.ethereum.org/EIPS/eip-7702#behavior
-/

@[expose] public section

namespace EthLib.Execution.Transactions

open EthLib.Base EthLib.Execution.Evm EthLib.Execution.State EthLib.Execution.Transactions
open EthLib.Execution.Evm.GasCosts
open EthLib.Execution.State.TransactionState
open EthLib.Cryptography.Hash EthLib.Cryptography.Hash.Keccak
open Std (ExtTreeSet ExtTreeMap)

/-! ## The collision case -/

/-- Some code that an authorization sets collides under Keccak-256.

The other code is set by another authorization, or held by the state under that hash. -/
def DelegationCodesCollide (state : TransactionState) (auths : List Authorization) : Prop :=
  ∃ auth ∈ auths,
    -- Two authorizations of the list set different codes with one hash.
    (∃ other ∈ auths, IsCollision keccak256 (delegationCode auth, delegationCode other)) ∨
    -- Or the state holds different code under the hash of the code that one sets.
    ∃ code, state.getCode (keccak256 (delegationCode auth)) = .ok code ∧
      IsCollision keccak256 (code, delegationCode auth)

/-- Authorizations that all set one code collide nowhere, if the state holds no other code there. -/
theorem not_delegationCodesCollide_of_eq {state : TransactionState} {auths : List Authorization}
    {code : ByteArray}
    -- Every authorization of the list sets the code `code`.
    (same : ∀ auth ∈ auths, delegationCode auth = code)
    -- The state holds no other code under its hash.
    (held : ∀ stored, state.getCode (keccak256 code) = .ok stored → stored = code) :
    -- No authorization of the list gives a collision.
    ¬ DelegationCodesCollide state auths := by
  rintro ⟨auth, mem, ⟨other, mem', distinct, -⟩ | ⟨stored, hstored, distinct, -⟩⟩
  · exact distinct (by rw [same auth mem, same other mem'])
  · rw [same auth mem] at hstored distinct
    exact distinct (held stored hstored)

/-! ## Maps that two writes leave in either order -/

private theorem treeMap_insert_comm {K V : Type} [Ord K] [Std.TransOrd K] [Std.LawfulEqOrd K]
    (m : ExtTreeMap K V) {a b : K} (x y : V)
    (ne : a ≠ b) : (m.insert a x).insert b y = (m.insert b y).insert a x := by
  apply ExtTreeMap.ext_getElem?
  intro k
  simp only [ExtTreeMap.getElem?_insert]
  split <;> split <;> first | rfl | simp_all

private theorem treeSet_insert_comm (m : ExtTreeSet Address) (a b : Address) :
    (m.insert a).insert b = (m.insert b).insert a := by
  apply ExtTreeSet.ext_mem
  intro k
  simp only [ExtTreeSet.mem_insert, or_left_comm]

private theorem treeMap_insert_insert {V : Type} (m : ExtTreeMap Address V) (a : Address)
    (x y : V) : (m.insert a x).insert a y = m.insert a y := by
  apply ExtTreeMap.ext_getElem?
  intro k
  simp only [ExtTreeMap.getElem?_insert]
  split <;> rfl

private theorem treeSet_insert_insert (m : ExtTreeSet Address) (a : Address) :
    (m.insert a).insert a = m.insert a := by
  apply ExtTreeSet.ext_mem
  intro k
  simp only [ExtTreeSet.mem_insert, or_self_left]

-- A wipe records the keys of the pending writes as reads, then erases the writes.
private theorem destroyStorage_comm (s : TransactionState) {a b : Address} (ne : a ≠ b) :
    (s.destroyStorage a).destroyStorage b = (s.destroyStorage b).destroyStorage a := by
  have he : (s.storageWrites.erase a).erase b = (s.storageWrites.erase b).erase a := by
    apply ExtTreeMap.ext_getElem?
    intro k
    simp only [ExtTreeMap.getElem?_erase]
    split <;> split <;> rfl
  simp only [destroyStorage, he, treeSet_insert_comm s.storageClears a b]
  simp [ExtTreeMap.getD_erase, ExtTreeMap.getD_insert, ne, Ne.symm ne,
    treeMap_insert_comm _ _ _ ne]

/-! ## The state after one authorization -/

-- The code map after a code is set: the empty code is never stored.
private def storeCode (m : ExtTreeMap Hash32 ByteArray) (code : ByteArray) :=
  let h : Hash32 := keccak256 code
  if h = EMPTY_CODE_HASH then m else m.insert h code

private theorem storeCode_comm (m : ExtTreeMap Hash32 ByteArray) (x y : ByteArray)
    (hc : keccak256 x = keccak256 y → x = y) :
    storeCode (storeCode m x) y = storeCode (storeCode m y) x := by
  by_cases he : keccak256 x = keccak256 y
  · rw [hc he]
  dsimp only [storeCode]
  split <;> split <;> first | rfl | exact treeMap_insert_comm m x y he

-- The writes of a delegation: the account, its read, the code, and a wipe when `wipe` holds.
private def writeAuthority (s : TransactionState) (a : Address) (code : ByteArray) (v : Account)
    (wipe : Bool) :=
  let r := if wipe then s.destroyStorage a else s
  { r with accountWrites := s.accountWrites.insert a (some v)
           accountReads := s.accountReads.insert a
           codeWrites := storeCode s.codeWrites code }

private theorem writeAuthority_comm (s : TransactionState) {a b : Address} (x y : ByteArray)
    (v w : Account) (p q : Bool) (ne : a ≠ b) (hc : keccak256 x = keccak256 y → x = y) :
    writeAuthority (writeAuthority s a x v p) b y w q =
      writeAuthority (writeAuthority s b y w q) a x v p := by
  have hw := destroyStorage_comm s ne
  have hw1 := congrArg TransactionState.storageWrites hw
  have hw2 := congrArg TransactionState.storageReads hw
  have hw3 := congrArg TransactionState.storageClears hw
  simp only [destroyStorage] at hw1 hw2 hw3
  cases p <;> cases q <;>
    simp only [writeAuthority, Bool.false_eq_true, ↓reduceIte, destroyStorage, hw1, hw2, hw3,
      treeSet_insert_comm s.accountReads a b, treeMap_insert_comm _ _ _ ne, storeCode_comm _ x y hc]

-- From Paris, setting the code deletes an empty account before the nonce rises.
private def wipesAuthority (fork : Fork) (v : Account) (x : ByteArray) : Bool :=
  let u := { v with codeHash := keccak256 x }
  fork ≥ .paris && (u.nonce = 0 && u.codeHash = EMPTY_CODE_HASH && u.balance = 0)

private theorem delegate_eq_writeAuthority {fork : Fork} {s s' : TransactionState} {a : Address}
    {t : Authorization} {r : Nat} (hmax : (s.getAccount a).nonce < MAX_NONCE)
    (h : delegate fork (s.recordAccountRead a) a t = .ok (s', r)) :
    s' = writeAuthority s a (delegationCode t) { s.getAccount a with
        nonce := (s.getAccount a).nonce + 1, codeHash := keccak256 (delegationCode t) }
        (wipesAuthority fork (s.getAccount a) (delegationCode t)) := by
  obtain ⟨mid, hcode, h⟩ := bind_ok_iff.mp h
  obtain ⟨fin, hnonce, h⟩ := bind_ok_iff.mp h
  cases h
  have eq := (getAccount_setCode hcode).1
  obtain ⟨v, hv, rfl⟩ := modifyState_eq_ok_iff.mp hnonce
  cases hv
  rw [eq, getAccount_recordAccountRead]
  have hne := nonce_add_one_ne_zero (UInt64.ne_of_lt hmax)
  simp only [accountExistsAndIsEmpty, getAccountOptional_setAccount_self,
    hne, decide_false, Bool.false_and, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
  -- Naming the hash as a key of the code map lets the store match the closed form of one write.
  dsimp only [setCode] at hcode
  obtain ⟨ch, hch⟩ : ∃ ch : Hash32, ch = keccak256 (delegationCode t) := ⟨_, rfl⟩
  rw [← hch] at hcode
  have hcode2 : modifyState fork { s.recordAccountRead a with
      codeWrites := storeCode (s.recordAccountRead a).codeWrites (delegationCode t) } a
      (fun account => .ok { account with codeHash := ch }) = .ok mid := by
    simp only [storeCode, ← hch]
    split at hcode <;> rename_i h0 <;> simp only [h0, ↓reduceIte] at hcode ⊢ <;> exact hcode
  obtain ⟨w, hw, rfl⟩ := modifyState_eq_ok_iff.mp hcode2
  cases hw
  subst hch
  generalize delegationCode t = x
  simp only [accountExistsAndIsEmpty, getAccountOptional_setAccount_self]
  cases hp : wipesAuthority fork (s.getAccount a) x <;> split <;> rename_i hh
  all_goals try (exfalso; first | exact Bool.false_ne_true (hp.symm.trans hh) | exact hh hp)
  all_goals
    simp only [writeAuthority, Bool.false_eq_true, ↓reduceIte, storeCode, destroyAccount,
      destroyStorage, TransactionState.recordAccountRead, setAccount, treeMap_insert_insert,
      treeSet_insert_insert]

/-! ## The charges of one authorization -/

local notation "StateDelegations" => Delegations StateGasMeter

-- Only the part of the state charge above the reservoir competes with execution gas.
private def chargeSplit (m : StateGasMeter) (e s : Nat) : Except EvmError StateGasMeter :=
  if e + (s - m.reservoir) ≤ m.gasLeft then
    .ok { m with
      gasLeft := m.gasLeft - (e + (s - m.reservoir))
      reservoir := m.reservoir - s, spill := m.spill + (s - m.reservoir) }
  else .error .outOfGas

private theorem chargeSplit_bind (m : StateGasMeter) (e s i t : Nat) :
    (chargeSplit m e s >>= fun z => chargeSplit z i t) = chargeSplit m (e + i) (s + t) := by
  unfold chargeSplit
  split
  · simp only [ok_bind]
    split <;> split <;> try rfl
    all_goals first
      | omega
      | (simp only [Except.ok.injEq, StateGasMeter.mk.injEq, and_true, true_and]; omega)
  · split <;> first | rfl | omega

private theorem chargeState_eq_chargeSplit (m : StateGasMeter) (s : Nat) :
    GasMeter.chargeState m s = chargeSplit m 0 s := by
  simp only [GasMeter.chargeState, StateGasMeter.chargeState, chargeSplit]
  split <;> split <;> try split
  all_goals first
    | rfl
    | omega
    | (simp only [Except.ok.injEq, StateGasMeter.mk.injEq, and_true, true_and]; omega)

private theorem charge_eq_chargeSplit (m : StateGasMeter) (e : Nat) :
    GasMeter.charge m e = chargeSplit m e 0 := by
  simp only [GasMeter.charge, StateGasMeter.charge, chargeSplit, Nat.zero_sub, Nat.add_zero,
    Nat.sub_zero]
  split <;> split <;> first | rfl | omega

private theorem chargeSplit_zero (m : StateGasMeter) : chargeSplit m 0 0 = .ok m := by
  simp [chargeSplit]

variable {f : Fork} {c : Nat} {a b : Address} {x y : Authorization}

-- From Glamsterdam, the execution and state gas that an accepted authorization pays.
private def authorizationCharges (f : Fork) (d : StateDelegations) (a : Address)
    (x : Authorization) (w : Bool) (k : ByteArray) : Nat × Nat :=
  if w ∧ .glamsterdam ≤ f then
    (if a ∈ d.paidWrites then 0 else ACCOUNT_WRITE,
     (if d.state.accountExists a then 0 else NEW_ACCOUNT_STATE_GAS) +
     if x.address ≠ NULL_ADDRESS ∧ !isValidDelegation k ∧ a ∉ d.delegated then
       AUTH_BASE_STATE_GAS else 0)
  else (0, 0)

private theorem chargeAuthorization_eq_chargeSplit {d : StateDelegations} (hf : .glamsterdam ≤ f)
    {k : ByteArray} (h : d.state.getCode (d.state.getPreStateAccount a).codeHash = .ok k) :
    chargeAuthorization d a x =
      chargeSplit d.meter (authorizationCharges f d a x true k).1
        (authorizationCharges f d a x true k).2 := by
  have hb : ∀ p : Except EvmError StateGasMeter, (p >>= fun r => Except.ok r) = p := by
    intro p; cases p <;> rfl
  by_cases he : d.state.accountExists a = true <;> by_cases hw : a ∈ d.paidWrites <;>
    simp only [chargeAuthorization, authorizationCharges, hf, and_self, he, hw, ↓reduceIte, h,
      Except.mapError, chargeState_eq_chargeSplit, charge_eq_chargeSplit, pure, Except.pure,
      ok_bind, Bool.false_eq_true] <;>
    split <;> simp only [chargeSplit_bind, Nat.zero_add, Nat.add_zero, chargeSplit_zero, hb]

/-! ## One authorization in closed form -/

private def stateAfter (f : Fork) (s : TransactionState) (a : Address) (x : Authorization)
    (w : Bool) :=
  if w then writeAuthority s a (delegationCode x) { s.getAccount a with
      nonce := (s.getAccount a).nonce + 1, codeHash := keccak256 (delegationCode x) }
      (wipesAuthority f (s.getAccount a) (delegationCode x))
  else s.recordAccountRead a

-- Up to BPO5 an accepted authority with an account is refunded; from Glamsterdam it pays.
private def delegationsAfter (f : Fork) (d : StateDelegations) (a : Address) (x : Authorization)
    (w : Bool) (m : StateGasMeter) : StateDelegations :=
  { d with state := stateAfter f d.state a x w
           accessed := d.accessed.insert a
           refund := d.refund +
             if w ∧ f < .glamsterdam ∧ d.state.accountExists a then 12500 else 0
           paidWrites := if w ∧ .glamsterdam ≤ f then d.paidWrites.insert a else d.paidWrites
           delegated := if w ∧ .glamsterdam ≤ f ∧ x.address ≠ NULL_ADDRESS then
             d.delegated.insert a else d.delegated
           meter := m }

private theorem delegate_recordAccountRead (s : TransactionState) (a : Address) (x : Authorization)
    (hmax : (s.getAccount a).nonce < MAX_NONCE) :
    delegate f (s.recordAccountRead a) a x = .ok (stateAfter f s a x true,
      if f < .glamsterdam ∧ s.accountExists a then 12500 else 0) := by
  obtain ⟨s', h⟩ :=
    delegate_isOk (fork := f) (authority := a) (auth := x) (s.recordAccountRead a)
  rw [h, delegate_eq_writeAuthority hmax h]
  rfl

-- A refused authorization pays nothing, but records the read and warms the authority.
private theorem applyAuthorization_eq_ok_iff_chargeSplit (hs : authorizationInScope c x = true)
    (hr : recoverAuthority x = some a) {d u : StateDelegations} {w : Bool}
    (hw : authorityAccepts d.state a x = .ok w) {k : ByteArray}
    (hk : .glamsterdam ≤ f → d.state.getCode (d.state.getPreStateAccount a).codeHash = .ok k) :
    applyAuthorization f c d x = .ok u ↔ ∃ m,
      chargeSplit d.meter (authorizationCharges f d a x w k).1
        (authorizationCharges f d a x w k).2 = .ok m ∧ u = delegationsAfter f d a x w m := by
  cases w
  · rw [applyAuthorization_of_refused hs hr hw]
    simp only [authorizationCharges, Bool.false_eq_true, false_and, ↓reduceIte, chargeSplit_zero]
    constructor
    · rintro ⟨⟩
      exact ⟨_, rfl, rfl⟩
    · rintro ⟨_, ⟨⟩, rfl⟩
      rfl
  have hmax : (d.state.getAccount a).nonce < MAX_NONCE :=
    (nonce_of_authorityAccepts hw).symm ▸ nonce_lt_of_authorizationInScope hs
  let z := { d with state := d.state.recordAccountRead a, accessed := d.accessed.insert a }
  -- Up to BPO5 the payment keeps the delegations; from Glamsterdam it charges the meter.
  have hpay : ∀ paid, payAuthorization f z a x = .ok paid ↔ ∃ m,
      chargeSplit d.meter (authorizationCharges f d a x true k).1
        (authorizationCharges f d a x true k).2 = .ok m ∧
      paid = { z with meter := m
                      paidWrites := if .glamsterdam ≤ f then z.paidWrites.insert a
                        else z.paidWrites
                      delegated := if .glamsterdam ≤ f ∧ x.address ≠ NULL_ADDRESS then
                        z.delegated.insert a else z.delegated } := by
    intro paid
    by_cases hf : .glamsterdam ≤ f
    · rw [payAuthorization_eq_ok_iff hf, chargeAuthorization_eq_chargeSplit (d := z) hf (hk hf)]
      simp only [hf, ↓reduceIte, true_and]
      exact Iff.rfl
    · rw [payAuthorization_of_lt_glamsterdam (Nat.lt_of_not_le hf)]
      simp only [authorizationCharges, hf, and_false, ↓reduceIte, chargeSplit_zero,
        Except.ok.injEq, false_and, exists_eq_left']
      constructor <;> intro h <;> subst h <;> rfl
  constructor
  · intro h
    obtain ⟨p, s, r, hp, hd, rfl⟩ := applyAuthorization_of_accepts_eq_ok h hs hr hw
    obtain ⟨m, hm, rfl⟩ := (hpay p).mp hp
    change delegate f (d.state.recordAccountRead a) a x = _ at hd
    rw [delegate_recordAccountRead _ _ _ hmax] at hd
    cases hd
    refine ⟨m, hm, ?_⟩
    by_cases hf : .glamsterdam ≤ f <;> simp [delegationsAfter, hf, z]
  · rintro ⟨m, hm, rfl⟩
    rw [applyAuthorization_of_accepts_of_pay hs hr hw ((hpay _).mpr ⟨m, hm, rfl⟩)]
    by_cases hf : .glamsterdam ≤ f <;>
      simp [z, delegate_recordAccountRead _ _ _ hmax, Except.mapError, Except.map,
        delegationsAfter, hf]

/-! ## Two authorizations of different authorities -/

-- The state holds no different code under the hash of the code that `x` sets.
private def NoOtherCode (s : TransactionState) (x : Authorization) :=
  ∀ k, s.getCode (keccak256 (delegationCode x)) = .ok k → k = delegationCode x

-- Two authorizations whose codes share a hash set the same code.
private def NoCodeCollision (x y : Authorization) :=
  keccak256 (delegationCode x) = keccak256 (delegationCode y) →
    delegationCode x = delegationCode y

-- An authorization keeps the code under every hash, except the code it stores under its own.
private theorem getCode_applyAuthorization {Meter : Type} [GasMeter Meter] {d u : Delegations Meter}
    (h : applyAuthorization f c d x = .ok u) (hash : Hash32) :
    u.state.getCode hash = d.state.getCode hash ∨
      hash = keccak256 (delegationCode x) ∧ u.state.getCode hash = .ok (delegationCode x) := by
  rcases applyAuthorization_cases h with rfl | ⟨a, -, -, ⟨-, rfl⟩ |
    ⟨-, paid, s, r, hp, hd, rfl⟩⟩
  · exact .inl rfl
  · exact .inl rfl
  change s.getCode _ = _ ∨ _
  rw [(state_payAuthorization hp).1] at hd
  by_cases he : hash = keccak256 (delegationCode x)
  · by_cases h0 : hash = EMPTY_CODE_HASH
    · exact .inl (by simp only [getCode, h0, ↓reduceIte])
    subst he
    exact .inr ⟨rfl, getCode_delegate_self hd h0⟩
  · exact .inl (getCode_delegate_of_ne hd he)

private theorem getAccount_stateAfter_of_ne {s : TransactionState} {w : Bool} (ne : b ≠ a) :
    (stateAfter f s a x w).getAccountOptional b = s.getAccountOptional b ∧
    (stateAfter f s a x w).getPreStateAccount b = s.getPreStateAccount b := by
  cases w
  · exact ⟨rfl, rfl⟩
  have hbs : (if wipesAuthority f (s.getAccount a) (delegationCode x) = true then
      s.destroyStorage a else s).blockState = s.blockState := by split <;> rfl
  constructor
  · simp only [stateAfter, ↓reduceIte, writeAuthority, getAccountOptional,
      ExtTreeMap.getElem?_insert, Std.LawfulEqOrd.compare_eq_iff_eq, Ne.symm ne, hbs]
  · simp only [stateAfter, ↓reduceIte, writeAuthority, getPreStateAccount,
      getPreStateAccountOptional, hbs]

-- An authorization at `a` keeps what an authorization at `b` reads and pays.
private theorem delegationsAfter_of_ne {d : StateDelegations} {w z : Bool} {m : StateGasMeter}
    -- The two authorities differ.
    (ne : b ≠ a)
    -- The state holds no other code under the hash of the code that `x` sets.
    (hx : NoOtherCode d.state x)
    -- The state holds the code of every account.
    (hc : HasCodes d.state)
    -- Applying `x` gives the closed form.
    (happ : applyAuthorization f c d x = .ok (delegationsAfter f d a x w m)) {k : ByteArray}
    -- From Glamsterdam, the code of `b` before the transaction is `k`.
    (hk : .glamsterdam ≤ f → d.state.getCode (d.state.getPreStateAccount b).codeHash = .ok k) :
    -- Name the delegations after `x`.
    let e := delegationsAfter f d a x w m
    -- The authority `b` takes or refuses `y` as before.
    authorityAccepts e.state b y = authorityAccepts d.state b y ∧
    -- Its code before the transaction stays `k`.
    (.glamsterdam ≤ f → e.state.getCode (e.state.getPreStateAccount b).codeHash = .ok k) ∧
    -- It pays as before.
    authorizationCharges f e b y z k = authorizationCharges f d b y z k := by
  obtain ⟨ho, hp⟩ := getAccount_stateAfter_of_ne (s := d.state) (x := x) (w := w) ne
  -- Every code that the state holds stays, since `x` stores no other code under a hash in use.
  have keep : ∀ {h k}, d.state.getCode h = .ok k →
      (stateAfter f d.state a x w).getCode h = .ok k := by
    intro h k hk
    rcases getCode_applyAuthorization happ h with he | ⟨rfl, he⟩
    · exact he.trans hk
    · exact he.trans (congrArg Except.ok (hx k hk).symm)
  obtain ⟨code, hcode⟩ := hc b
  have ha : (stateAfter f d.state a x w).getAccount b = d.state.getAccount b := by
    rw [getAccount, ho]; rfl
  refine ⟨?_, ?_, ?_⟩
  · simp only [delegationsAfter, authorityAccepts, getAccountCode, ha]
    rw [keep hcode, hcode]
  · intro hf
    simp only [delegationsAfter, hp]
    exact keep (hk hf)
  · have he : (stateAfter f d.state a x w).accountExists b = d.state.accountExists b :=
      congrArg Option.isSome ho
    have pw : b ∈ (delegationsAfter f d a x w m).paidWrites ↔ b ∈ d.paidWrites := by
      simp only [delegationsAfter]; split <;> simp [ExtTreeSet.mem_insert, ne.symm]
    have dg : b ∈ (delegationsAfter f d a x w m).delegated ↔ b ∈ d.delegated := by
      simp only [delegationsAfter]; split <;> simp [ExtTreeSet.mem_insert, ne.symm]
    simp only [delegationsAfter] at pw dg
    simp only [authorizationCharges, delegationsAfter, he, pw, dg]

private theorem stateAfter_comm {s : TransactionState} {w z : Bool} (ne : a ≠ b)
    (h : NoCodeCollision x y) :
    stateAfter f (stateAfter f s a x w) b y z = stateAfter f (stateAfter f s b y z) a x w := by
  have ha : (stateAfter f s a x w).getAccount b = s.getAccount b := by
    rw [getAccount, (getAccount_stateAfter_of_ne ne.symm).1]; rfl
  have hb : (stateAfter f s b y z).getAccount a = s.getAccount a := by
    rw [getAccount, (getAccount_stateAfter_of_ne ne).1]; rfl
  cases w <;> cases z
  · simp only [stateAfter, Bool.false_eq_true, ↓reduceIte, TransactionState.recordAccountRead,
      treeSet_insert_comm s.accountReads a b]
  all_goals try
    (simp only [stateAfter, Bool.false_eq_true, ↓reduceIte, getAccount_recordAccountRead]
     simp only [writeAuthority, TransactionState.recordAccountRead,
      treeSet_insert_comm s.accountReads a b]
     split <;> rfl)
  simp only [stateAfter, ↓reduceIte] at ha hb ⊢
  rw [ha, hb]
  exact writeAuthority_comm _ _ _ _ _ _ _ ne h

private theorem delegationsAfter_comm {d : StateDelegations} {w z : Bool} {m n : StateGasMeter}
    (ne : a ≠ b) (h : NoCodeCollision x y) (o : StateGasMeter) :
    delegationsAfter f (delegationsAfter f d a x w m) b y z o =
      delegationsAfter f (delegationsAfter f d b y z n) a x w o := by
  have ea : (stateAfter f d.state a x w).accountExists b = d.state.accountExists b :=
    congrArg Option.isSome (getAccount_stateAfter_of_ne ne.symm).1
  have eb : (stateAfter f d.state b y z).accountExists a = d.state.accountExists a :=
    congrArg Option.isSome (getAccount_stateAfter_of_ne ne).1
  simp only [delegationsAfter, stateAfter_comm ne h, treeSet_insert_comm d.accessed a b, ea, eb]
  cases w <;> cases z <;> by_cases h1 : x.address = NULL_ADDRESS <;>
    by_cases h2 : y.address = NULL_ADDRESS <;> by_cases hf : .glamsterdam ≤ f <;>
    simp [h1, h2, hf, treeSet_insert_comm d.paidWrites a b,
      treeSet_insert_comm d.delegated a b, Nat.add_right_comm]

private theorem authorityAccepts_isOk {s : TransactionState} (hc : HasCodes s) (a : Address)
    (x : Authorization) : ∃ w, authorityAccepts s a x = .ok w := by
  obtain ⟨k, hk⟩ := hc a
  simp only [authorityAccepts, getAccountCode, hk, ok_bind]
  exact ⟨_, rfl⟩

-- The intermediate meter of the other order comes from reversing the combined charge.
private theorem applyAuthorization_swap {d u v : StateDelegations} (hc : HasCodes d.state)
    (hp : .glamsterdam ≤ f → HasPreCodes d.state) (hx : NoOtherCode d.state x)
    (hy : NoOtherCode d.state y)
    (h : NoCodeCollision x y)
    (apart : ∀ a, recoverAuthority x = some a → recoverAuthority y ≠ some a)
    (hu : applyAuthorization f c d x = .ok u) (hv : applyAuthorization f c u y = .ok v) :
    ∃ e, applyAuthorization f c d y = .ok e ∧ applyAuthorization f c e x = .ok v := by
  cases sx : authorizationInScope c x
  · rw [applyAuthorization_of_not_inScope sx] at hu
    cases hu; exact ⟨_, hv, applyAuthorization_of_not_inScope sx⟩
  cases sy : authorizationInScope c y
  · rw [applyAuthorization_of_not_inScope sy] at hv
    cases hv; exact ⟨_, applyAuthorization_of_not_inScope sy, hu⟩
  rcases rx : recoverAuthority x with _ | a
  · rw [applyAuthorization_of_recoverAuthority_none rx] at hu
    cases hu; exact ⟨_, hv, applyAuthorization_of_recoverAuthority_none rx⟩
  rcases ry : recoverAuthority y with _ | b
  · rw [applyAuthorization_of_recoverAuthority_none ry] at hv
    cases hv; exact ⟨_, applyAuthorization_of_recoverAuthority_none ry, hu⟩
  have ne : a ≠ b := by rintro rfl; exact apart a rx ry
  obtain ⟨w, hw⟩ := authorityAccepts_isOk hc a x
  obtain ⟨z, hz⟩ := authorityAccepts_isOk hc b y
  -- Up to BPO5 the code before the transaction is never read.
  have pre : ∀ a, ∃ k, .glamsterdam ≤ f →
      d.state.getCode (d.state.getPreStateAccount a).codeHash = .ok k := by
    intro a
    by_cases hf : .glamsterdam ≤ f
    · exact (hp hf a).imp fun _ h _ => h
    · exact ⟨.empty, fun h => absurd h hf⟩
  obtain ⟨p, ha⟩ := pre a
  obtain ⟨q, hb⟩ := pre b
  obtain ⟨m, hm, rfl⟩ := (applyAuthorization_eq_ok_iff_chargeSplit sx rx hw ha).mp hu
  obtain ⟨h1, h2, h3⟩ := delegationsAfter_of_ne (y := y) (z := z) ne.symm hx hc hu hb
  obtain ⟨o, ho, rfl⟩ := (applyAuthorization_eq_ok_iff_chargeSplit sy ry (h1.trans hz) h2).mp hv
  rw [h3] at ho
  have rev : (chargeSplit d.meter (authorizationCharges f d b y z q).1
      (authorizationCharges f d b y z q).2 >>= fun n =>
      chargeSplit n (authorizationCharges f d a x w p).1
        (authorizationCharges f d a x w p).2) = .ok o := by
    rw [chargeSplit_bind, Nat.add_comm, Nat.add_comm (authorizationCharges f d b y z q).2,
      ← chargeSplit_bind, hm, ok_bind]
    exact ho
  obtain ⟨n, hn, hl⟩ := bind_ok_iff.mp rev
  have he := (applyAuthorization_eq_ok_iff_chargeSplit sy ry hz hb).mpr ⟨n, hn, rfl⟩
  refine ⟨_, he, ?_⟩
  obtain ⟨h4, h5, h6⟩ := delegationsAfter_of_ne (y := x) (z := w) ne hy hc he ha
  exact (applyAuthorization_eq_ok_iff_chargeSplit sx rx (h4.trans hw) h5).mpr
    ⟨o, by rw [h6]; exact hl, delegationsAfter_comm ne h o⟩

/-! ## Moving authorizations through a list -/

-- The invariant ranges over a fixed list, so it survives as tuples move inside it.
private def ReorderInvariant (f : Fork) (L : List Authorization) (d : StateDelegations) : Prop :=
  HasCodes d.state ∧ (.glamsterdam ≤ f → HasPreCodes d.state) ∧
    (∀ x ∈ L, NoOtherCode d.state x) ∧
    ∀ x ∈ L, ∀ y ∈ L, NoCodeCollision x y

variable {L xs ys p q : List Authorization} {d u v : StateDelegations}

private theorem reorderInvariant_applyAuthorization (g : ReorderInvariant f L d) (mem : x ∈ L)
    (h : applyAuthorization f c d x = .ok u) : ReorderInvariant f L u := by
  refine ⟨hasCodes_applyAuthorization h g.1,
    fun hf => hasPreCodes_applyAuthorization h (g.2.1 hf), ?_, g.2.2.2⟩
  intro y hy k hk
  rcases getCode_applyAuthorization h (keccak256 (delegationCode y)) with he | ⟨he, hs⟩
  · exact g.2.2.1 y hy k (he ▸ hk)
  · rw [hs] at hk
    cases hk
    exact g.2.2.2 x mem y hy he.symm

private theorem foldlM_move_front (g : ReorderInvariant f L d) (hx : x ∈ L) (hp : p ⊆ L)
    (dis : ∀ y ∈ p, ∀ a, recoverAuthority y = some a → recoverAuthority x ≠ some a)
    (h : (p ++ x :: q).foldlM (applyAuthorization f c) d = .ok v) :
    (x :: (p ++ q)).foldlM (applyAuthorization f c) d = .ok v := by
  induction p generalizing d with
  | nil => exact h
  | cons y p ih =>
    have hy : y ∈ L := hp (by simp)
    rw [List.cons_append, List.foldlM_cons] at h
    obtain ⟨e, he, h⟩ := bind_ok_iff.mp h
    have hi := ih (reorderInvariant_applyAuthorization g hy he)
      (fun _ ht => hp (List.mem_cons_of_mem _ ht)) (fun _ ht => dis _ (List.mem_cons_of_mem _ ht)) h
    rw [List.foldlM_cons] at hi
    obtain ⟨j, hj, ht⟩ := bind_ok_iff.mp hi
    obtain ⟨r, hr, hrj⟩ := applyAuthorization_swap g.1 g.2.1 (g.2.2.1 y hy) (g.2.2.1 x hx)
      (g.2.2.2 y hy x hx) (dis y (by simp)) he hj
    rw [List.cons_append, List.foldlM_cons, hr, ok_bind, List.foldlM_cons, hrj, ok_bind]
    exact ht

-- The first tuple of the new order crosses no earlier tuple of its own authority.
private theorem foldlM_of_perm (g : ReorderInvariant f L d) (sub : ys ⊆ L) (perm : xs.Perm ys)
    (order : ∀ a : Address,
      xs.filter (fun t => decide (recoverAuthority t = some a)) =
      ys.filter (fun t => decide (recoverAuthority t = some a)))
    (h : xs.foldlM (applyAuthorization f c) d = .ok v) :
    ys.foldlM (applyAuthorization f c) d = .ok v := by
  induction ys generalizing xs d with
  | nil => rw [perm.eq_nil] at h; exact h
  | cons x ys ih =>
    have hx : x ∈ L := sub (List.mem_cons.mpr (.inl rfl))
    -- Split the old order at the first tuple of the authority of `x`, or anywhere without one.
    obtain ⟨p, q, rfl, hn⟩ : ∃ p q, xs = p ++ x :: q ∧
        ∀ a, recoverAuthority x = some a →
        ∀ t ∈ p, recoverAuthority t ≠ some a := by
      rcases hr : recoverAuthority x with _ | b
      · obtain ⟨p, q, he⟩ :=
          List.append_of_mem (perm.mem_iff.mpr (List.mem_cons.mpr (.inl rfl)))
        exact ⟨p, q, he, by intro a h; cases h⟩
      have hb := order b
      rw [List.filter_cons_of_pos (by simp [hr])] at hb
      obtain ⟨p, q, he, hp, -, -⟩ := List.filter_eq_cons_iff.mp hb
      exact ⟨p, q, he, fun a h t ht => by cases h; simpa using hp t ht⟩
    have hp : p ⊆ L := fun _ ht => sub (perm.subset (List.mem_append.mpr (.inl ht)))
    have hm := foldlM_move_front g hx hp (fun y hy a hya hxa => hn a hxa y hy hya) h
    rw [List.foldlM_cons] at hm ⊢
    obtain ⟨e, he, hq⟩ := bind_ok_iff.mp hm
    refine bind_ok_iff.mpr ⟨e, he, ih (reorderInvariant_applyAuthorization g hx he)
      (fun _ ht => sub (List.mem_cons_of_mem _ ht)) (List.perm_middle.symm.trans perm).cons_inv
      ?_ hq⟩
    intro a
    specialize order a
    by_cases ha : recoverAuthority x = some a
    · have hnil : p.filter (fun t => decide (recoverAuthority t = some a)) = [] :=
        List.filter_eq_nil_iff.mpr fun t ht => by simpa using hn a ha t ht
      simpa [List.filter_append, List.filter_cons, ha, hnil] using order
    · simpa [List.filter_append, List.filter_cons, ha] using order

/-! ## The first frame -/

-- A creation never reads the list, and a call reads only what the authorizations leave.
private theorem prepareFirstFrame_of_same_delegations {Meter : Type} [GasMeter Meter]
    {msg : Message f} {s : TransactionState} {sub : Substate} {paid : ExtTreeSet Address}
    {first : FirstFrame f Meter}
    -- Every result of the old list is a result of the new one.
    (go : ∀ v : Delegations Meter, applyAuthorizations f c s sub.accessedAddresses
        (GasMeter.start msg.gas msg.reservoir) paid xs = .ok v →
      applyAuthorizations f c s sub.accessedAddresses
        (GasMeter.start msg.gas msg.reservoir) paid ys = .ok v)
    -- The old list prepares the frame.
    (h : prepareFirstFrame c msg s sub xs paid = .ok first) :
    -- So does the new one.
    prepareFirstFrame c msg s sub ys paid = .ok first := by
  cases ht : msg.target with
  | none =>
    simp only [prepareFirstFrame, ht] at h ⊢
    exact h
  | some a =>
    obtain ⟨r, rfl⟩ := prepareFirstFrame_call_steps ht h
    exact prepareFirstFrame_call_eq_result { r with doneOk := go r.done r.doneOk }

-- Without a collision, the state and every pair of tuples meet the invariant of the moves.
private theorem applyAuthorizations_of_perm {s : TransactionState}
    -- Each code that the state holds is stored under its hash.
    (hashed : ∀ hash code, s.getCode hash = .ok code → keccak256 code = hash)
    -- The state holds the code of every account, and from Glamsterdam the code before.
    (hc : HasCodes s) (hp : .glamsterdam ≤ f → HasPreCodes s)
    -- The new list holds the same tuples, each as many times.
    (perm : xs.Perm ys)
    -- The tuples of each recovered authority come in the same order.
    (order : ∀ a : Address,
      xs.filter (fun t => decide (recoverAuthority t = some a)) =
      ys.filter (fun t => decide (recoverAuthority t = some a)))
    -- No delegation code collides.
    (nc : ¬ DelegationCodesCollide s xs) {accessed paid : ExtTreeSet Address}
    {meter : StateGasMeter} (v : StateDelegations) :
    -- The two orders give the same delegations.
    applyAuthorizations f c s accessed meter paid xs = .ok v ↔
      applyAuthorizations f c s accessed meter paid ys = .ok v := by
  have g : ReorderInvariant f xs
      { state := s, accessed, refund := 0, meter, paidWrites := paid, delegated := ∅ } := by
    refine ⟨hc, hp, fun t mt k hk => ?_, fun t mt u mu he => ?_⟩
    · exact Classical.byContradiction fun hne =>
        nc ⟨t, mt, .inr ⟨k, hk, hne, hashed _ _ hk⟩⟩
    · exact Classical.byContradiction fun hne => nc ⟨t, mt, .inl ⟨u, mu, hne, he⟩⟩
  exact ⟨foldlM_of_perm g perm.symm.subset perm order,
    foldlM_of_perm g (List.Subset.refl xs) perm.symm fun a => (order a).symm⟩

/-- A new order of the authorizations that keeps each authority's tuples in order keeps the frame.

It holds with the meter of Glamsterdam, unless a delegation code collides under Keccak-256. -/
theorem prepareFirstFrame_eq_ok_iff_of_perm {fork : Fork} {chainId : Nat} {msg : Message fork}
    {state : TransactionState}
    -- Assumed of the state: each code it holds is stored under its Keccak-256 hash.
    (hashed : ∀ hash code, state.getCode hash = .ok code → keccak256 code = hash)
    -- Assumed of it too: it holds the code of every account.
    (hc : HasCodes state)
    -- From Glamsterdam, it also holds the code of every account before the transaction.
    (hp : .glamsterdam ≤ fork → HasPreCodes state)
    -- The two preparations start with the same substate and paid writes.
    (sub : Substate) (paid : ExtTreeSet Address) {xs ys : List Authorization}
    -- The new list holds the same tuples, each as many times.
    (perm : xs.Perm ys)
    -- The tuples of each recovered authority come in the same order.
    (order : ∀ a : Address,
      xs.filter (fun t => decide (recoverAuthority t = some a)) =
      ys.filter (fun t => decide (recoverAuthority t = some a)))
    -- A frame, with its meter.
    (first : FirstFrame fork StateGasMeter) :
    -- A delegation code collides with another or with a code of the state.
    DelegationCodesCollide state xs ∨
      -- Or one order prepares that frame exactly when the other does.
      (prepareFirstFrame chainId msg state sub xs paid = .ok first ↔
        prepareFirstFrame chainId msg state sub ys paid = .ok first) := by
  by_cases nc : DelegationCodesCollide state xs
  · exact .inl nc
  refine .inr ⟨?_, ?_⟩
  · exact prepareFirstFrame_of_same_delegations fun v h =>
      (applyAuthorizations_of_perm hashed hc hp perm order nc v).mp h
  · exact prepareFirstFrame_of_same_delegations fun v h =>
      (applyAuthorizations_of_perm hashed hc hp perm order nc v).mpr h

/-- Up to BPO5, a new order that keeps each authority's tuples in order keeps the frame.

It holds with every meter, unless a delegation code collides under Keccak-256. -/
theorem prepareFirstFrame_eq_ok_iff_of_perm_of_lt_glamsterdam {Meter : Type} [GasMeter Meter]
    {fork : Fork} {chainId : Nat} {msg : Message fork} {state : TransactionState}
    -- The fork comes before Glamsterdam.
    (hf : fork < .glamsterdam)
    -- Assumed of the state: each code it holds is stored under its Keccak-256 hash.
    (hashed : ∀ hash code, state.getCode hash = .ok code → keccak256 code = hash)
    -- Assumed of it too: it holds the code of every account.
    (hc : HasCodes state)
    -- The two preparations start with the same substate and paid writes.
    (sub : Substate) (paid : ExtTreeSet Address) {xs ys : List Authorization}
    -- The new list holds the same tuples, each as many times.
    (perm : xs.Perm ys)
    -- The tuples of each recovered authority come in the same order.
    (order : ∀ a : Address,
      xs.filter (fun t => decide (recoverAuthority t = some a)) =
      ys.filter (fun t => decide (recoverAuthority t = some a)))
    -- A frame, with its meter.
    (first : FirstFrame fork Meter) :
    -- A delegation code collides with another or with a code of the state.
    DelegationCodesCollide state xs ∨
      -- Or one order prepares that frame exactly when the other does.
      (prepareFirstFrame chainId msg state sub xs paid = .ok first ↔
        prepareFirstFrame chainId msg state sub ys paid = .ok first) := by
  by_cases nc : DelegationCodesCollide state xs
  · exact .inl nc
  refine .inr ?_
  have hp : .glamsterdam ≤ fork → HasPreCodes state := fun h => absurd h (Nat.not_le_of_lt hf)
  -- The authorizations never read the meter, so they run as with the meter of Glamsterdam.
  let start : Meter := GasMeter.start msg.gas msg.reservoir
  have lift : ∀ auths : List Authorization, applyAuthorizations fork chainId state
      sub.accessedAddresses start paid auths = Delegations.mapMeter (fun _ => start) <$>
      applyAuthorizations fork chainId state sub.accessedAddresses
        (GasMeter.start (Meter := StateGasMeter) msg.gas msg.reservoir) paid auths :=
    fun auths => applyAuthorizations_mapMeter hf (fun _ => start) chainId state _ _ paid auths
  have go : ∀ {xs ys : List Authorization}, (∀ v : StateDelegations,
      applyAuthorizations fork chainId state sub.accessedAddresses
        (GasMeter.start msg.gas msg.reservoir) paid xs = .ok v →
      applyAuthorizations fork chainId state sub.accessedAddresses
        (GasMeter.start msg.gas msg.reservoir) paid ys = .ok v) →
      ∀ v : Delegations Meter, applyAuthorizations fork chainId state sub.accessedAddresses
        start paid xs = .ok v →
      applyAuthorizations fork chainId state sub.accessedAddresses start paid ys = .ok v := by
    intro xs ys run v h
    rw [lift] at h ⊢
    cases hrun : applyAuthorizations fork chainId state sub.accessedAddresses
      (GasMeter.start (Meter := StateGasMeter) msg.gas msg.reservoir) paid xs with
    | error e => rw [hrun] at h; cases h
    | ok w => rw [hrun] at h; rw [run w hrun]; exact h
  exact ⟨prepareFirstFrame_of_same_delegations
      (go fun v => (applyAuthorizations_of_perm hashed hc hp perm order nc v).mp),
    prepareFirstFrame_of_same_delegations
      (go fun v => (applyAuthorizations_of_perm hashed hc hp perm order nc v).mpr)⟩

/-- Two neighbouring tuples of different authorities swap and keep each authority's order. -/
theorem filter_recoverAuthority_swap {p q : List Authorization} {x y : Authorization}
    -- The two tuples recover no common authority.
    (apart : ∀ a, recoverAuthority x = some a → recoverAuthority y ≠ some a) (a : Address) :
    -- Each authority sees its tuples in the same order.
    (p ++ x :: y :: q).filter (fun t => decide (recoverAuthority t = some a)) =
      (p ++ y :: x :: q).filter (fun t => decide (recoverAuthority t = some a)) := by
  by_cases hx : recoverAuthority x = some a
  · simp [List.filter_append, hx, apart a hx]
  · by_cases hy : recoverAuthority y = some a <;> simp [List.filter_append, hx, hy]

end EthLib.Execution.Transactions
