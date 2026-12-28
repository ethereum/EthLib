module

public import EthLib.Execution.Proofs.Transactions.Authorization
public import EthLib.Execution.Proofs.Transactions.FirstFrame

/-!
# Proofs: stable EIP-7702 authority shuffles

Permuting an EIP-7702 authorization list while keeping per-authority order keeps first call frames.
-/

@[expose] public section

namespace EthLib.Execution.Transactions

open EthLib.Base EthLib.Execution.Evm EthLib.Execution.State EthLib.Execution.Transactions
open EthLib.Execution.Evm.GasCosts
open EthLib.Execution.State.TransactionState EthLib.Cryptography.Hash.Keccak
open Std (ExtTreeSet ExtTreeMap)

private theorem insertPair {K V : Type} [Ord K] [Std.TransOrd K] [Std.LawfulEqOrd K]
    (m : ExtTreeMap K V) {a b : K} (x y : V)
    (ne : a ≠ b) : (m.insert a x).insert b y = (m.insert b y).insert a x := by
  apply ExtTreeMap.ext_getElem?
  intro k
  simp only [ExtTreeMap.getElem?_insert]
  split <;> split <;> first | rfl | simp_all

private theorem putPair (m : ExtTreeSet Address) (a b : Address) :
    (m.insert a).insert b = (m.insert b).insert a := by
  apply ExtTreeSet.ext_mem
  intro k
  simp [ExtTreeSet.mem_insert, or_left_comm]

-- A clear records the keys of pending writes as reads before it erases the writes.
private theorem wipePair (s : TransactionState) {a b : Address} (ne : a ≠ b) :
    (s.destroyStorage a).destroyStorage b = (s.destroyStorage b).destroyStorage a := by
  have he : (s.storageWrites.erase a).erase b = (s.storageWrites.erase b).erase a := by
    apply ExtTreeMap.ext_getElem?
    intro k
    simp only [ExtTreeMap.getElem?_erase]
    split <;> split <;> rfl
  simp only [destroyStorage, he, putPair s.storageClears a b]
  simp [ExtTreeMap.getD_erase, ExtTreeMap.getD_insert, ne, Ne.symm ne, insertPair _ _ _ ne]

private def save (m : ExtTreeMap Hash32 ByteArray) (x : ByteArray) :=
  let h : Hash32 := keccak256 x
  if h = EMPTY_CODE_HASH then m else m.insert h x

private theorem codePair (m : ExtTreeMap Hash32 ByteArray) (x y : ByteArray)
    (hc : keccak256 x = keccak256 y → x = y) : save (save m x) y = save (save m y) x := by
  by_cases he : keccak256 x = keccak256 y
  · rw [hc he]
  dsimp only [save]
  split <;> split <;> first | rfl | exact insertPair m x y he

private def edit (s : TransactionState) (a : Address) (x : ByteArray) (v : Account) (wipe : Bool) :=
  let r := if wipe then s.destroyStorage a else s
  { r with accountWrites := s.accountWrites.insert a (some v)
           accountReads := s.accountReads.insert a
           codeWrites := save s.codeWrites x }

private theorem editPair (s : TransactionState) {a b : Address} (x y : ByteArray) (v w : Account)
    (p q : Bool) (ne : a ≠ b) (hc : keccak256 x = keccak256 y → x = y) :
    edit (edit s a x v p) b y w q = edit (edit s b y w q) a x v p := by
  have hw := wipePair s ne
  have hw1 := congrArg TransactionState.storageWrites hw
  have hw2 := congrArg TransactionState.storageReads hw
  have hw3 := congrArg TransactionState.storageClears hw
  simp only [destroyStorage] at hw1 hw2 hw3
  cases p <;> cases q <;>
    simp only [edit, Bool.false_eq_true, ↓reduceIte, destroyStorage, hw1, hw2, hw3,
      putPair s.accountReads a b, insertPair _ _ _ ne, codePair _ x y hc]

private theorem replaceLast {V : Type} (m : ExtTreeMap Address V) (a : Address) (x y : V) :
    (m.insert a x).insert a y = m.insert a y := by
  apply ExtTreeMap.ext_getElem?
  intro k
  simp only [ExtTreeMap.getElem?_insert]
  split <;> rfl

private theorem readLast (m : ExtTreeSet Address) (a : Address) :
    (m.insert a).insert a = m.insert a := by
  apply ExtTreeSet.ext_mem
  intro k
  simp [ExtTreeSet.mem_insert]

-- Setting code can delete an empty account before the nonce increment recreates it.
private def wipeAt (fork : Fork) (v : Account) (x : ByteArray) : Bool :=
  let u := { v with codeHash := keccak256 x }
  fork ≥ .paris && (u.nonce = 0 && u.codeHash = EMPTY_CODE_HASH && u.balance = 0)

private theorem normalize {fork : Fork} {s s' : TransactionState} {a : Address}
    {t : Authorization} {r : Nat} (hmax : (s.getAccount a).nonce < MAX_NONCE)
    (h : delegate fork (s.recordAccountRead a) a t = .ok (s', r)) :
    s' = edit s a (delegationCode t) { s.getAccount a with
        nonce := (s.getAccount a).nonce + 1, codeHash := keccak256 (delegationCode t) }
        (wipeAt fork (s.getAccount a) (delegationCode t)) := by
  obtain ⟨mid, hcode, h⟩ := bind_ok_iff.mp h
  obtain ⟨fin, hnonce, h⟩ := bind_ok_iff.mp h
  cases h
  have eq := (getAccount_setCode hcode).1
  obtain ⟨v, hv, rfl⟩ := modifyState_eq_ok_iff.mp hnonce
  cases hv
  rw [eq, getAccount_recordAccountRead]
  have hne : (s.getAccount a).nonce + 1 ≠ 0 := by
    intro h0
    have h1 : ((s.getAccount a).nonce + 1).toNat = 0 := congrArg UInt64.toNat h0
    have hlt : (s.getAccount a).nonce.toNat < MAX_NONCE.toNat := hmax
    rw [UInt64.toNat_add] at h1
    change (s.getAccount a).nonce.toNat < 2 ^ 64 - 1 at hlt
    change ((s.getAccount a).nonce.toNat + 1) % 2 ^ 64 = 0 at h1
    omega
  simp only [accountExistsAndIsEmpty, getAccountOptional_setAccount_self,
    hne, decide_false, Bool.false_and, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
  have hcode2 : modifyState fork { s.recordAccountRead a with
      codeWrites := save (s.recordAccountRead a).codeWrites (delegationCode t) } a
      (fun account => .ok { account with codeHash := keccak256 (delegationCode t) }) = .ok mid := by
    unfold setCode at hcode
    dsimp only [save]
    let ch : Hash32 := keccak256 (delegationCode t)
    change modifyState fork
      (if ch = EMPTY_CODE_HASH then s.recordAccountRead a
        else { s.recordAccountRead a with
          codeWrites := (s.recordAccountRead a).codeWrites.insert ch (delegationCode t) }) a
      (fun account => Except.ok { account with codeHash := ch }) = Except.ok mid at hcode
    change modifyState fork { s.recordAccountRead a with
      codeWrites := if ch = EMPTY_CODE_HASH then (s.recordAccountRead a).codeWrites
        else (s.recordAccountRead a).codeWrites.insert ch (delegationCode t) } a
      (fun account => Except.ok { account with codeHash := ch }) = Except.ok mid
    by_cases h0 : ch = EMPTY_CODE_HASH
    · simp only [h0, ↓reduceIte] at hcode ⊢
      exact hcode
    · simp only [h0, ↓reduceIte] at hcode ⊢
      exact hcode
  obtain ⟨w, hw, rfl⟩ := modifyState_eq_ok_iff.mp hcode2
  cases hw
  generalize delegationCode t = x
  simp only [accountExistsAndIsEmpty, getAccountOptional_setAccount_self]
  cases hp : wipeAt fork (s.getAccount a) x <;> split <;> rename_i hh
  all_goals try (exfalso; first | exact Bool.false_ne_true (hp.symm.trans hh) | exact hh hp)
  all_goals
    simp only [edit, Bool.false_eq_true, ↓reduceIte, save, destroyAccount, destroyStorage,
      TransactionState.recordAccountRead, setAccount, replaceLast, readLast]

local notation "D" => Delegations StateGasMeter
local notation "M" => StateGasMeter

-- Only the part of the state charge above the reservoir competes with execution gas.
private def bill (m : M) (e s : Nat) : Except EvmError M :=
  if e + (s - m.reservoir) ≤ m.gasLeft then
    .ok { m with
      gasLeft := m.gasLeft - (e + (s - m.reservoir))
      reservoir := m.reservoir - s, spill := m.spill + (s - m.reservoir) }
  else .error .outOfGas

private theorem bill_add (m : M) (e s i t : Nat) :
    (bill m e s >>= fun z => bill z i t) = bill m (e + i) (s + t) := by
  unfold bill
  split
  · simp only [ok_bind]
    split <;> split <;> try rfl
    all_goals first
      | omega
      | (simp only [Except.ok.injEq, StateGasMeter.mk.injEq, and_true, true_and]; omega)
  · split <;> first | rfl | omega

private theorem bill_state (m : M) (s : Nat) : GasMeter.chargeState m s = bill m 0 s := by
  simp only [GasMeter.chargeState, StateGasMeter.chargeState, bill]
  split <;> split <;> try split
  all_goals first
    | rfl
    | omega
    | (simp only [Except.ok.injEq, StateGasMeter.mk.injEq, and_true, true_and]; omega)

private theorem bill_exec (m : M) (e : Nat) : GasMeter.charge m e = bill m e 0 := by
  simp [GasMeter.charge, StateGasMeter.charge, bill]
  split <;> split <;> first | rfl | omega

private theorem bill_free (m : M) : bill m 0 0 = .ok m := by simp [bill]

variable {f : Fork} {c : Nat} {a b : Address} {x y : Authorization} {d u v : D}

private def cost (d : D) (a : Address) (x : Authorization) (w : Bool) (k : ByteArray) : Nat × Nat :=
  if w then
    (if a ∈ d.paidWrites then 0 else ACCOUNT_WRITE,
     (if d.state.accountExists a then 0 else NEW_ACCOUNT_STATE_GAS) +
     if x.address ≠ NULL_ADDRESS ∧ !isValidDelegation k ∧ a ∉ d.delegated then
       AUTH_BASE_STATE_GAS else 0)
  else (0, 0)

private theorem charge_eq {k : ByteArray}
    (h : d.state.getCode (d.state.getPreStateAccount a).codeHash = .ok k) :
    chargeAuthorization d a x = bill d.meter (cost d a x true k).1 (cost d a x true k).2 := by
  have hb : ∀ p : Except EvmError M, (p >>= fun r => Except.ok r) = p := by
    intro p; cases p <;> rfl
  by_cases he : d.state.accountExists a = true <;> by_cases hw : a ∈ d.paidWrites <;>
    simp only [chargeAuthorization, cost, he, hw, ↓reduceIte, h, Except.mapError,
      bill_state, bill_exec, pure, Except.pure, ok_bind, Bool.false_eq_true] <;>
    split <;> simp only [bill_add, Nat.zero_add, Nat.add_zero, bill_free, hb]

private def changed (f : Fork) (s : TransactionState) (a : Address) (x : Authorization)
    (w : Bool) :=
  if w then edit s a (delegationCode x) { s.getAccount a with
      nonce := (s.getAccount a).nonce + 1, codeHash := keccak256 (delegationCode x) }
      (wipeAt f (s.getAccount a) (delegationCode x))
  else s.recordAccountRead a

private def act (f : Fork) (d : D) (a : Address) (x : Authorization) (w : Bool) (m : M) : D :=
  { d with state := changed f d.state a x w
           accessed := d.accessed.insert a
           paidWrites := if w then d.paidWrites.insert a else d.paidWrites
           delegated := if w ∧ x.address ≠ NULL_ADDRESS then d.delegated.insert a else d.delegated
           meter := m }

private theorem installed (hf : .glamsterdam ≤ f) (s : TransactionState) (a : Address)
    (x : Authorization) (hmax : (s.getAccount a).nonce < MAX_NONCE) :
    delegate f (s.recordAccountRead a) a x = .ok (changed f s a x true, 0) := by
  obtain ⟨s', h⟩ := delegate_isOk (fork := f) (authority := a) (auth := x) (s.recordAccountRead a)
  have hlt : ¬f < .glamsterdam := Nat.not_lt.mpr hf
  rw [h, normalize hmax h, ite_eq_right (fun h => hlt h.1)]
  rfl

-- A refused authorization pays nothing but records the read and warms the authority.
private theorem step (hf : .glamsterdam ≤ f) (hs : authorizationInScope c x = true)
    (hr : recoverAuthority x = some a) {w : Bool} (hw : authorityAccepts d.state a x = .ok w)
    {k : ByteArray} (hk : d.state.getCode (d.state.getPreStateAccount a).codeHash = .ok k) :
    applyAuthorization f c d x = .ok u ↔ ∃ m,
      bill d.meter (cost d a x w k).1 (cost d a x w k).2 = .ok m ∧ u = act f d a x w m := by
  cases w
  · rw [applyAuthorization_of_refused hs hr hw]
    simp [cost, bill_free, act, changed, eq_comm]
  let z := { d with state := d.state.recordAccountRead a, accessed := d.accessed.insert a }
  have hz : chargeAuthorization z a x =
      bill d.meter (cost d a x true k).1 (cost d a x true k).2 := charge_eq (d := d) hk
  rw [← hz]
  have hmax : (d.state.getAccount a).nonce < MAX_NONCE := by
    have hlt : x.nonce < MAX_NONCE := by
      simp only [authorizationInScope, Bool.and_eq_true, decide_eq_true_eq] at hs
      exact hs.2
    simp only [authorityAccepts, bind, Except.bind] at hw
    cases hgc : d.state.getAccountCode a with
    | error e => simp [hgc] at hw
    | ok code =>
      simp only [hgc, pure, Except.pure, Except.ok.injEq, Bool.and_eq_true,
        decide_eq_true_eq] at hw
      rw [hw.2]
      exact hlt
  constructor
  · intro h
    obtain ⟨p, s, r, hp, hd, rfl⟩ := applyAuthorization_of_accepts_eq_ok h hs hr hw
    obtain ⟨m, hm, rfl⟩ := (payAuthorization_eq_ok_iff hf).mp hp
    change delegate f (d.state.recordAccountRead a) a x = _ at hd
    rw [installed hf _ _ _ hmax] at hd
    cases hd
    exact ⟨m, hm, by simp [act]⟩
  · rintro ⟨m, hm, rfl⟩
    have hp := (payAuthorization_eq_ok_iff (done := z) (authority := a) (auth := x) hf).mpr
      ⟨m, hm, rfl⟩
    rw [applyAuthorization_of_accepts_of_pay hs hr hw hp]
    simp only [z, installed hf _ _ _ hmax, Except.mapError, Except.map, act, true_and, ↓reduceIte,
      Nat.add_zero]

private def fits (s : TransactionState) (x : Authorization) :=
  ∀ k, s.getCode (keccak256 (delegationCode x)) = .ok k → k = delegationCode x

private def agree (x y : Authorization) :=
  keccak256 (delegationCode x) = keccak256 (delegationCode y) → delegationCode x = delegationCode y

variable {s : TransactionState} {w z : Bool} {m n : M} {L : List Authorization}

-- The code store is shared even when the authorities differ.
private theorem keep (hx : fits s x) {h : Hash32} {k : ByteArray}
    (hk : s.getCode h = .ok k) : (changed f s a x w).getCode h = .ok k := by
  cases w
  · exact hk
  have hbs : (if wipeAt f (s.getAccount a) (delegationCode x) = true then s.destroyStorage a
      else s).blockState = s.blockState := by split <;> rfl
  by_cases h0 : h = EMPTY_CODE_HASH
  · subst h0
    simp only [getCode, ↓reduceIte] at hk ⊢
    exact hk
  · let hxHash : Hash32 := keccak256 (delegationCode x)
    by_cases he : h = hxHash
    · subst he
      have eqk := hx k hk
      subst eqk
      have hins : (s.codeWrites.insert hxHash (delegationCode x))[hxHash]? =
          some (delegationCode x) := ExtTreeMap.getElem?_insert_self
      simp only [changed, ↓reduceIte, edit, save, getCode, h0]
      change (match (if hxHash = EMPTY_CODE_HASH then s.codeWrites
          else s.codeWrites.insert hxHash (delegationCode x))[hxHash]? with
        | some code => Except.ok code
        | none => match (if wipeAt f (s.getAccount a) (delegationCode x) = true then
            s.destroyStorage a else s).blockState.codeWrites[hxHash]? with
          | some code => Except.ok code
          | none => (if wipeAt f (s.getAccount a) (delegationCode x) = true then
            s.destroyStorage a else s).blockState.preState.getCode hxHash) =
        Except.ok (delegationCode x)
      simp only [h0, ↓reduceIte]
      exact congrArg (fun o => match o with
        | some code => Except.ok code
        | none => match (if wipeAt f (s.getAccount a) (delegationCode x) = true then
            s.destroyStorage a else s).blockState.codeWrites[hxHash]? with
          | some code => Except.ok code
          | none => (if wipeAt f (s.getAccount a) (delegationCode x) = true then
            s.destroyStorage a else s).blockState.preState.getCode hxHash) hins
    · simp only [changed, ↓reduceIte, edit, save, getCode, h0, hbs] at hk ⊢
      by_cases h1 : hxHash = EMPTY_CODE_HASH
      · simp only [hxHash] at h1
        simp only [h1, ↓reduceIte]
        exact hk
      · have hne : (s.codeWrites.insert hxHash (delegationCode x))[h]? = s.codeWrites[h]? := by
          simp only [ExtTreeMap.getElem?_insert, Std.LawfulEqOrd.compare_eq_iff_eq,
            Ne.symm he, ↓reduceIte]
        simp only [hxHash] at h1 hne
        simp only [h1, ↓reduceIte, hne]
        exact hk

private theorem other (ne : b ≠ a) :
    (changed f s a x w).getAccountOptional b = s.getAccountOptional b ∧
    (changed f s a x w).getPreStateAccount b = s.getPreStateAccount b := by
  cases w
  · exact ⟨rfl, rfl⟩
  have hbs : (if wipeAt f (s.getAccount a) (delegationCode x) = true then s.destroyStorage a
      else s).blockState = s.blockState := by split <;> rfl
  constructor
  · simp only [changed, ↓reduceIte, edit, getAccountOptional, ExtTreeMap.getElem?_insert,
      Std.LawfulEqOrd.compare_eq_iff_eq, Ne.symm ne, ↓reduceIte, hbs]
  · simp only [changed, ↓reduceIte, edit, getPreStateAccount, getPreStateAccountOptional, hbs]

private theorem localStep (ne : b ≠ a) (hx : fits d.state x)
    (hc : HasCodes d.state) {k : ByteArray}
    (hk : d.state.getCode (d.state.getPreStateAccount b).codeHash = .ok k) :
    let e := act f d a x w m
    authorityAccepts e.state b y = authorityAccepts d.state b y ∧
    e.state.getCode (e.state.getPreStateAccount b).codeHash = .ok k ∧
    cost e b y z k = cost d b y z k := by
  obtain ⟨ho, hp⟩ := other (s := d.state) (x := x) (w := w) ne
  obtain ⟨code, hcode⟩ := hc b
  have ha : (changed f d.state a x w).getAccount b = d.state.getAccount b := by
    rw [getAccount, ho]; rfl
  refine ⟨?_, ?_, ?_⟩
  · simp only [act, authorityAccepts, getAccountCode, ha, keep (a := a) (w := w) hx hcode, hcode]
  · simp only [act, hp]
    exact keep hx hk
  · have he : (act f d a x w m).state.accountExists b = d.state.accountExists b :=
      congrArg Option.isSome ho
    have pw : b ∈ (act f d a x w m).paidWrites ↔ b ∈ d.paidWrites := by
      cases w <;> simp [act, ExtTreeSet.mem_insert, ne.symm]
    have dg : b ∈ (act f d a x w m).delegated ↔ b ∈ d.delegated := by
      simp only [act]; split <;> simp [ExtTreeSet.mem_insert, ne.symm]
    simp only [cost, he, pw, dg]

private theorem changedPair (ne : a ≠ b) (h : agree x y) :
    changed f (changed f s a x w) b y z = changed f (changed f s b y z) a x w := by
  have ha : (changed f s a x w).getAccount b = s.getAccount b := by
    rw [getAccount, (other ne.symm).1]; rfl
  have hb : (changed f s b y z).getAccount a = s.getAccount a := by
    rw [getAccount, (other ne).1]; rfl
  cases w <;> cases z
  · simp only [changed, Bool.false_eq_true, ↓reduceIte, TransactionState.recordAccountRead,
      putPair s.accountReads a b]
  · simp only [changed, Bool.false_eq_true, ↓reduceIte, getAccount_recordAccountRead]
    simp only [edit, TransactionState.recordAccountRead, putPair s.accountReads a b]
    split <;> rfl
  · simp only [changed, Bool.false_eq_true, ↓reduceIte, getAccount_recordAccountRead]
    simp only [edit, TransactionState.recordAccountRead, putPair s.accountReads a b]
    split <;> rfl
  · simp only [changed, ↓reduceIte] at ha hb ⊢
    rw [ha, hb]
    exact editPair _ _ _ _ _ _ _ ne h

private theorem actPair (ne : a ≠ b) (h : agree x y) (o : M) :
    act f (act f d a x w m) b y z o = act f (act f d b y z n) a x w o := by
  simp only [act, changedPair ne h, putPair d.accessed a b]
  cases w <;> cases z <;> by_cases h1 : x.address = NULL_ADDRESS <;>
    by_cases h2 : y.address = NULL_ADDRESS <;>
    simp [h1, h2, putPair d.paidWrites a b, putPair d.delegated a b]

private theorem answer (hc : HasCodes s) (a : Address) (x : Authorization) :
    ∃ w, authorityAccepts s a x = .ok w := by
  obtain ⟨k, hk⟩ := hc a
  simp only [authorityAccepts, getAccountCode, hk, ok_bind]
  exact ⟨_, rfl⟩

private theorem exchange (hf : .glamsterdam ≤ f) (hc : HasCodes d.state)
    (hp : HasPreCodes d.state) (hx : fits d.state x) (hy : fits d.state y) (h : agree x y)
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
  obtain ⟨w, hw⟩ := answer hc a x
  obtain ⟨z, hz⟩ := answer hc b y
  obtain ⟨p, ha⟩ := hp a
  obtain ⟨q, hb⟩ := hp b
  obtain ⟨m, hm, rfl⟩ := (step hf sx rx hw ha).mp hu
  obtain ⟨h1, h2, h3⟩ := localStep (y := y) (w := w) (z := z) (m := m) ne.symm hx hc hb
  obtain ⟨o, ho, rfl⟩ := (step hf sy ry (h1.trans hz) h2).mp hv
  rw [h3] at ho
  -- Reverse the combined charge to obtain the intermediate meter in the other order.
  have rev : (bill d.meter (cost d b y z q).1 (cost d b y z q).2 >>= fun n =>
      bill n (cost d a x w p).1 (cost d a x w p).2) = .ok o := by
    rw [bill_add, Nat.add_comm, Nat.add_comm (cost d b y z q).2, ← bill_add, hm, ok_bind]
    exact ho
  obtain ⟨n, hn, hl⟩ := bind_ok_iff.mp rev
  refine ⟨_, (step hf sy ry hz hb).mpr ⟨n, hn, rfl⟩, ?_⟩
  obtain ⟨h4, h5, h6⟩ := localStep (y := x) (w := z) (z := w) (m := n) ne hy hc ha
  exact (step hf sx rx (h4.trans hw) h5).mpr ⟨o, by rw [h6]; exact hl, actPair ne h o⟩

-- Keep the original list fixed so that a prefix can move past a later authorization.
private def good (L : List Authorization) (d : D) : Prop :=
  HasCodes d.state ∧ HasPreCodes d.state ∧ (∀ x ∈ L, fits d.state x) ∧
    ∀ x ∈ L, ∀ y ∈ L, agree x y

private theorem advance (g : good L d) (mem : x ∈ L)
    (h : applyAuthorization f c d x = .ok u) : good L u := by
  refine ⟨hasCodes_applyAuthorization h g.1, hasPreCodes_applyAuthorization h g.2.1, ?_, g.2.2.2⟩
  intro y hy k hk
  rcases applyAuthorization_cases h with rfl | ⟨a, -, -, ⟨-, rfl⟩ |
    ⟨-, paid, s, r, hp, hd, rfl⟩⟩
  · exact g.2.2.1 y hy k hk
  · exact g.2.2.1 y hy k hk
  change s.getCode _ = _ at hk
  rw [(state_payAuthorization hp).1] at hd
  by_cases he : keccak256 (delegationCode y) = keccak256 (delegationCode x)
  · rw [he] at hk
    by_cases h0 : keccak256 (delegationCode x) = EMPTY_CODE_HASH
    · apply g.2.2.1 y hy k
      rw [he, h0]
      rw [h0] at hk
      simpa only [getCode, ↓reduceIte] using hk
    rw [getCode_delegate_self hd h0] at hk
    exact (Except.ok.inj hk).symm.trans (g.2.2.2 x mem y hy he.symm)
  rw [getCode_delegate_of_ne hd he] at hk
  exact g.2.2.1 y hy k hk

variable {xs ys p q : List Authorization}

private theorem pull (hf : .glamsterdam ≤ f) (g : good L d) (hx : x ∈ L) (hp : p ⊆ L)
    (dis : ∀ y ∈ p, ∀ a, recoverAuthority y = some a → recoverAuthority x ≠ some a)
    (h : (p ++ x :: q).foldlM (applyAuthorization f c) d = .ok v) :
    (x :: (p ++ q)).foldlM (applyAuthorization f c) d = .ok v := by
  induction p generalizing d with
  | nil => exact h
  | cons y p ih =>
    have hy : y ∈ L := hp (by simp)
    rw [List.cons_append, List.foldlM_cons] at h
    obtain ⟨e, he, h⟩ := bind_ok_iff.mp h
    have hi := ih (advance g hy he) (fun _ ht => hp (List.mem_cons_of_mem _ ht))
      (fun _ ht => dis _ (List.mem_cons_of_mem _ ht)) h
    rw [List.foldlM_cons] at hi
    obtain ⟨j, hj, ht⟩ := bind_ok_iff.mp hi
    obtain ⟨r, hr, hrj⟩ := exchange hf g.1 g.2.1 (g.2.2.1 y hy) (g.2.2.1 x hx)
      (g.2.2.2 y hy x hx) (dis y (by simp)) he hj
    rw [List.cons_append, List.foldlM_cons, hr, ok_bind, List.foldlM_cons, hrj, ok_bind]
    exact ht

private theorem locate (test : Authorization → Bool) (h : xs.filter test = x :: ys) :
    ∃ p q, xs = p ++ x :: q ∧ p.filter test = [] := by
  induction xs with
  | nil => cases h
  | cons y xs ih =>
    by_cases hy : test y = true
    · rw [List.filter_cons_of_pos hy] at h
      cases h; exact ⟨[], _, rfl, rfl⟩
    rw [List.filter_cons_of_neg hy] at h
    obtain ⟨p, q, he, hn⟩ := ih h
    exact ⟨y :: p, q, by rw [List.cons_append, he], by rw [List.filter_cons_of_neg hy, hn]⟩

private theorem found (hm : x ∈ xs) (order : ∀ a : Address,
    xs.filter (fun t => decide (recoverAuthority t = some a)) =
    (x :: ys).filter (fun t => decide (recoverAuthority t = some a))) :
    ∃ p q, xs = p ++ x :: q ∧ ∀ a, recoverAuthority x = some a →
      p.filter (fun t => decide (recoverAuthority t = some a)) = [] := by
  rcases hr : recoverAuthority x with _ | b
  · obtain ⟨p, q, he⟩ := List.append_of_mem hm
    exact ⟨p, q, he, by intro a h; cases h⟩
  have h := order b
  rw [List.filter_cons_of_pos (by simp [hr])] at h
  obtain ⟨p, q, he, hn⟩ := locate _ h
  exact ⟨p, q, he, fun a h => by cases h; exact hn⟩

-- The first tuple in the destination crosses no earlier tuple of its own authority.
private theorem transport (hf : .glamsterdam ≤ f) (g : good L d) (includeY : ys ⊆ L)
    (perm : xs.Perm ys) (order : ∀ a : Address,
      xs.filter (fun t => decide (recoverAuthority t = some a)) =
      ys.filter (fun t => decide (recoverAuthority t = some a)))
    (h : xs.foldlM (applyAuthorization f c) d = .ok v) :
    ys.foldlM (applyAuthorization f c) d = .ok v := by
  induction ys generalizing xs d with
  | nil => rw [perm.eq_nil] at h; exact h
  | cons x ys ih =>
    have hx : x ∈ L := includeY (by simp)
    obtain ⟨p, q, rfl, hn⟩ := found (perm.mem_iff.mpr (by simp)) order
    have hp : p ⊆ L := fun _ ht => includeY (perm.subset (List.mem_append.mpr (.inl ht)))
    have hd : ∀ y ∈ p, ∀ a, recoverAuthority y = some a → recoverAuthority x ≠ some a := by
      intro y hy a hya hxa
      exact List.filter_eq_nil_iff.mp (hn a hxa) y hy (by simp [hya])
    have hm := pull hf g hx hp hd h
    rw [List.foldlM_cons] at hm ⊢
    obtain ⟨e, he, hq⟩ := bind_ok_iff.mp hm
    refine bind_ok_iff.mpr ⟨e, he, ih (advance g hx he)
      (fun _ ht => includeY (List.mem_cons_of_mem _ ht))
      (List.perm_middle.symm.trans perm).cons_inv ?_ hq⟩
    intro a
    specialize order a
    by_cases ha : recoverAuthority x = some a
    · simpa [List.filter_append, List.filter_cons, ha, hn a ha] using order
    simpa [List.filter_append, List.filter_cons, ha] using order

private theorem liftCall {msg : Message f} {sub : Substate} {paid : ExtTreeSet Address}
    -- A call takes its code from the state after authorization.
    {first : FirstFrame f M} (hc : msg.target.isSome = true)
    -- The new list gives the same result whenever the original fold succeeds.
    (go : ∀ v : D, applyAuthorizations f c s sub.accessedAddresses
        (GasMeter.start msg.gas msg.reservoir) paid xs = .ok v →
      applyAuthorizations f c s sub.accessedAddresses
        (GasMeter.start msg.gas msg.reservoir) paid ys = .ok v)
    -- The original preparation succeeds.
    (h : prepareFirstFrame c msg s sub xs paid = .ok first) :
    -- The same frame starts with the new list.
    prepareFirstFrame c msg s sub ys paid = .ok first := by
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp hc
  obtain ⟨r, rfl⟩ := prepareFirstFrame_call_steps ha h
  -- The remaining charges and code resolution depend on the fold result, not the list.
  let t : FirstFrameCallRun (Meter := M) c msg s sub ys paid a :=
    { r with doneOk := go r.done r.doneOk }
  exact prepareFirstFrame_call_eq_result t

/-- Stable EIP-7702 shuffles preserve successful first call frames from Glamsterdam. -/
theorem prepareFirstFrame_eq_ok_iff_of_perm {fork : Fork}
    -- The first frame pays the accepted authorizations from Glamsterdam.
    (hf : .glamsterdam ≤ fork) {chainId : Nat}
    -- The message calls an address rather than creating a contract.
    {msg : Message fork} (hcall : msg.target.isSome = true)
    -- Both the current code and the code before the transaction are readable.
    {state : TransactionState} (hc : HasCodes state) (hp : HasPreCodes state)
    -- The two preparations start with the same substate and paid writes.
    (sub : Substate) (paid : Std.ExtTreeSet Address) {xs ys : List Authorization}
    -- Every tuple occurs the same number of times.
    (perm : xs.Perm ys)
    -- Filtering by any recovered authority gives the same ordered list of tuples.
    (order : ∀ a : Address,
      xs.filter (fun t => decide (recoverAuthority t = some a)) =
      ys.filter (fun t => decide (recoverAuthority t = some a)))
    -- A delegation cannot overwrite different bytes at its hash.
    (stored : ∀ t ∈ xs, ∀ code,
      state.getCode (keccak256 (delegationCode t)) = .ok code → code = delegationCode t)
    -- Two delegations in the list agree if they share a code hash.
    (shared : ∀ t ∈ xs, ∀ u ∈ xs,
      keccak256 (delegationCode t) = keccak256 (delegationCode u) →
      delegationCode t = delegationCode u)
    -- Fix a complete frame, including its meter.
    (first : FirstFrame fork StateGasMeter) :
    -- Success in either order gives that frame in the other order.
    prepareFirstFrame chainId msg state sub xs paid = .ok first ↔
      prepareFirstFrame chainId msg state sub ys paid = .ok first := by
  have g : good xs {
      state, accessed := sub.accessedAddresses, refund := 0
      meter := GasMeter.start msg.gas msg.reservoir, paidWrites := paid, delegated := ∅ } :=
    ⟨hc, hp, stored, shared⟩
  constructor
  · exact liftCall hcall (fun _ h => transport hf g perm.symm.subset perm order h)
  · exact liftCall hcall (fun _ h => transport hf g (List.Subset.refl xs) perm.symm
      (fun a => (order a).symm) h)

end EthLib.Execution.Transactions
