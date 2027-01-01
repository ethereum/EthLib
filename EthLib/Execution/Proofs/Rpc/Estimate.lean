module

public import EthLib.Execution.Rpc.Account
public import EthLib.Execution.Rpc.Estimate
import EthLib.Base.Proofs.U256
import EthLib.Execution.Proofs.Rpc.Call
import EthLib.Execution.Proofs.Transactions.Validity

/-!
# Proofs: `eth_estimateGas` and `eth_createAccessList`

The estimate is a gas limit with which the call completes.

The method fails exactly when `eth_call` fails at the gas limit of the search, with the same error.

It is the least positive such limit when the limits that complete form an interval.

The result of `eth_createAccessList` lists what the call read or wrote.

Its gas used and its error are those of the call with that list.

Both methods ignore the type of the request, as `eth_call` does.
-/

public section

namespace EthLib.Execution.Rpc

namespace ChainView

open EthLib.Execution.Evm.GasCosts (TX_MAX_GAS_LIMIT)

variable {v : ChainView} {tx : GenericTransaction} {p : BlockParam} {c : CallChoices}

/-- The search answers at most its upper bound. -/
theorem searchGas_le (lo hi : Nat) : v.searchGas tx p c lo hi ≤ hi := by
  induction lo, hi using searchGas.induct v tx p c with
  | case1 lo hi h mid hmid ih =>
    dsimp only [mid] at hmid ih
    rw [searchGas]
    simp only [h, hmid, ↓reduceIte]
    omega
  | case2 lo hi h mid hmid ih =>
    dsimp only [mid] at hmid ih
    rw [searchGas]
    simp only [h, hmid, ↓reduceIte]
    exact ih
  | case3 lo hi h =>
    rw [searchGas]
    simp only [h, ↓reduceIte, Nat.le_refl]

/-- The search answers a limit with which the call completes, when it completes at the bound. -/
theorem searchGas_completes {lo hi : Nat} (h : v.Completes tx p c hi) :
    v.Completes tx p c (v.searchGas tx p c lo hi) := by
  induction lo, hi using searchGas.induct v tx p c with
  | case1 lo hi hlt mid hmid ih =>
    dsimp only [mid] at hmid ih
    rw [searchGas]
    simp only [hlt, hmid, ↓reduceIte]
    exact ih hmid
  | case2 lo hi hlt mid hmid ih =>
    dsimp only [mid] at hmid ih
    rw [searchGas]
    simp only [hlt, hmid, ↓reduceIte]
    exact ih h
  | case3 lo hi hlt =>
    rw [searchGas]
    simp only [hlt, ↓reduceIte]
    exact h

/-- The search answers at most each limit above `lo` with which the call completes.

It needs the call to complete at `hi`, and the limits that complete to form an interval. -/
theorem searchGas_least
    (hconv : ∀ a b d, a ≤ b → b ≤ d → v.Completes tx p c a → v.Completes tx p c d →
      v.Completes tx p c b)
    {lo hi g : Nat} (hhi : v.Completes tx p c hi) (hg : lo < g) (hc : v.Completes tx p c g) :
    v.searchGas tx p c lo hi ≤ g := by
  induction lo, hi using searchGas.induct v tx p c with
  | case1 lo hi hlt mid hmid ih =>
    dsimp only [mid] at hmid ih
    rw [searchGas]
    simp only [hlt, hmid, ↓reduceIte]
    exact ih hmid hg
  | case2 lo hi hlt mid hmid ih =>
    dsimp only [mid] at hmid ih
    rw [searchGas]
    simp only [hlt, hmid, ↓reduceIte]
    refine ih hhi (Nat.lt_of_not_le fun hle => hmid (hconv g _ hi hle ?_ hc hhi))
    omega
  | case3 lo hi hlt =>
    rw [searchGas]
    simp only [hlt, ↓reduceIte]
    omega

/-- Two requests that complete with the same gas limits give the same search. -/
private theorem searchGas_congr {tx' : GenericTransaction}
    (hc : ∀ g, v.Completes tx p c g ↔ v.Completes tx' p c g) (lo hi : Nat) :
    v.searchGas tx p c lo hi = v.searchGas tx' p c lo hi := by
  rw [searchGas, searchGas]
  split
  · by_cases h : v.Completes tx' p c ((lo + hi) / 2)
    · rw [ite_eq_left ((hc _).mpr h), ite_eq_left h]
      exact searchGas_congr hc lo _
    · rw [ite_eq_right (fun h' => h ((hc _).mp h')), ite_eq_right h]
      exact searchGas_congr hc _ hi
  · rfl
termination_by hi - lo

/-- A call completes with gas limit `g` exactly when `eth_call` answers data at that limit. -/
theorem completes_iff {g : Nat} :
    v.Completes tx p c g ↔ ∃ out, v.ethCall { tx with gas := some g } p c = .ok out := by
  simp only [Completes, ethCall_eq_ok_iff, runCall_eq_ok]
  constructor
  · rintro ⟨s, o, ⟨hs, hr⟩, he⟩
    exact ⟨o.output, s, o, hs, hr, he, rfl⟩
  · rintro ⟨_, s, o, hs, hr, he, -⟩
    exact ⟨s, o, ⟨hs, hr⟩, he⟩

/-- An estimate comes from a prepared call that completes at its gas limit.

It is the answer of the search from 0 to that limit. -/
private theorem estimateGas_ok {g : Nat} (h : v.estimateGas tx p c = .ok g) :
    ∃ gas s, v.estimateRequestGas tx.gas p = .ok gas ∧
      v.prepareCall { tx with gas } p c = .ok s ∧ v.Completes tx p c s.transaction.gas.toNat ∧
        g = v.searchGas tx p c 0 s.transaction.gas.toNat := by
  unfold estimateGas at h
  rcases hg : v.estimateRequestGas tx.gas p with e | gas
  · simp [hg, bind, Except.bind] at h
  simp only [hg, bind, Except.bind] at h
  rcases hs : v.prepareCall { tx with gas } p c with e | s
  · simp [hs] at h
  simp only [hs] at h
  rcases hr : v.runCall { tx with gas := some s.transaction.gas.toNat } p c with e | ⟨s', o⟩
  · simp [hr] at h
  simp only [hr] at h
  rcases ha : callAnswer o with e | out
  · simp [ha] at h
  simp only [ha, pure, Except.pure, Except.ok.injEq] at h
  subst h
  have hdone : o.error = none := by
    unfold callAnswer at ha
    split at ha <;> simp_all
  exact ⟨gas, s, rfl, hs, ⟨s', o, hr, hdone⟩, rfl⟩

/-- The estimate is a gas limit with which the call completes.

It is at most the gas limit of the call prepared with the gas that the estimate requests. -/
theorem estimateGas_completes {g : Nat} (h : v.estimateGas tx p c = .ok g) :
    v.Completes tx p c g ∧ ∃ gas s, v.estimateRequestGas tx.gas p = .ok gas ∧
      v.prepareCall { tx with gas } p c = .ok s ∧ g ≤ s.transaction.gas.toNat := by
  obtain ⟨gas, s, hg, hs, hdone, rfl⟩ := estimateGas_ok h
  exact ⟨searchGas_completes hdone, gas, s, hg, hs, searchGas_le _ _⟩

/-- The gas that an estimate requests where EIP-7825 is active and EIP-8037 is not. -/
theorem estimateRequestGas_of_capped {r : BlockRecord} {gas : Option Nat}
    (hr : v.resolve p = .ok (some r)) (hf : .fusaka ≤ r.fork ∧ r.fork < .glamsterdam) :
    v.estimateRequestGas gas p =
      .ok (some (min TX_MAX_GAS_LIMIT (gas.getD r.block.header.gasLimit))) := by
  simp [estimateRequestGas, ofBlock, hr, hf, bind, Except.bind]

/-- The gas that an estimate requests at a block where the cap of EIP-7825 does not apply. -/
private theorem estimateRequestGas_of_uncapped {r : BlockRecord} {gas : Option Nat}
    (hr : v.resolve p = .ok (some r)) (hf : ¬(.fusaka ≤ r.fork ∧ r.fork < .glamsterdam)) :
    v.estimateRequestGas gas p = .ok gas := by
  simp [estimateRequestGas, ofBlock, hr, hf, bind, Except.bind]

/-- Where EIP-7825 is active and EIP-8037 is not, the estimate is at most `2^24`. -/
theorem estimateGas_le_cap {r : BlockRecord} {g : Nat}
    (hr : v.resolve p = .ok (some r)) (hf : .fusaka ≤ r.fork ∧ r.fork < .glamsterdam)
    (h : v.estimateGas tx p c = .ok g) : g ≤ TX_MAX_GAS_LIMIT := by
  obtain ⟨-, gas, s, hg, hs, hle⟩ := estimateGas_completes h
  rw [estimateRequestGas_of_capped hr hf, Except.ok.injEq] at hg
  subst gas
  rw [prepareCall_gas_of_some hs rfl] at hle
  exact Nat.le_trans hle (Nat.min_le_left _ _)

/-- Where EIP-7825 is active and EIP-8037 is not, a gas above `2^24` estimates as `2^24`. -/
theorem estimateGas_gas_above_cap {r : BlockRecord} {g : Nat}
    (hr : v.resolve p = .ok (some r)) (hf : .fusaka ≤ r.fork ∧ r.fork < .glamsterdam)
    (hg : TX_MAX_GAS_LIMIT ≤ g) :
    v.estimateGas { tx with gas := some g } p c =
      v.estimateGas { tx with gas := some TX_MAX_GAS_LIMIT } p c := by
  have hsearch (x : Option Nat) (lo hi : Nat) :
      v.searchGas { tx with gas := x } p c lo hi = v.searchGas tx p c lo hi :=
    searchGas_congr (tx := { tx with gas := x }) (tx' := tx) (fun _ => Iff.rfl) lo hi
  unfold estimateGas
  simp only [estimateRequestGas_of_capped hr hf, Option.getD_some, Nat.min_eq_left hg,
    Nat.min_self, hsearch]

/-- The estimate is at most each positive gas limit with which the call completes.

This holds when the limits with which the call completes form an interval.

Code that reads the gas left can break that hypothesis. -/
theorem estimateGas_least
    (hconv : ∀ a b d, a ≤ b → b ≤ d → v.Completes tx p c a → v.Completes tx p c d →
      v.Completes tx p c b)
    {g g' : Nat} (h : v.estimateGas tx p c = .ok g) (hpos : 0 < g')
    (hc : v.Completes tx p c g') : g ≤ g' := by
  obtain ⟨-, s, -, -, hdone, rfl⟩ := estimateGas_ok h
  exact searchGas_least hconv hdone hpos hc

/-- The estimate fails exactly when the call with the gas that it requests fails, with that error.
-/
theorem estimateGas_eq_error_iff {gas : Option Nat} {e : Serialization.JsonRpc.RpcError}
    (hg : v.estimateRequestGas tx.gas p = .ok gas) :
    v.estimateGas tx p c = .error e ↔ v.ethCall { tx with gas } p c = .error e := by
  unfold estimateGas ethCall
  simp only [hg, bind, Except.bind]
  rcases hs : v.prepareCall { tx with gas } p c with e' | s
  · simp [hs, runCall, bind, Except.bind]
  dsimp only
  rw [show v.runCall { tx with gas := some s.transaction.gas.toNat } p c =
      v.runCall { tx with gas } p c from runCall_gas_self hs]
  rcases v.runCall { tx with gas } p c with e' | ⟨s', o⟩
  · simp
  simp only
  rcases callAnswer o with e' | out <;> simp [pure, Except.pure]

/-- Where the cap of EIP-7825 does not apply, the estimate fails exactly as `eth_call` fails.

That includes a block parameter that names no block. -/
theorem estimateGas_eq_error_iff_of_uncapped {e : Serialization.JsonRpc.RpcError}
    (hf : ∀ r, v.resolve p = .ok (some r) → ¬(.fusaka ≤ r.fork ∧ r.fork < .glamsterdam)) :
    v.estimateGas tx p c = .error e ↔ v.ethCall tx p c = .error e := by
  rcases hr : v.resolve p with e' | _ | r
  · simp [estimateGas, estimateRequestGas, ethCall, runCall, prepareCall, ofBlock, hr, bind,
      Except.bind]
  · simp [estimateGas, estimateRequestGas, ethCall, runCall, prepareCall, ofBlock, hr, bind,
      Except.bind, throw, throwThe, MonadExceptOf.throw]
  · exact estimateGas_eq_error_iff (estimateRequestGas_of_uncapped hr (hf r hr))

/-- At the cap, the estimate fails exactly as the call at `2^24` fails, a revert of code 3 included.

This holds where EIP-7825 is active and EIP-8037 is not.

The gas of the request, or else the block gas limit, must be at least `2^24`. -/
theorem estimateGas_eq_error_iff_at_cap {r : BlockRecord} {e : Serialization.JsonRpc.RpcError}
    (hr : v.resolve p = .ok (some r)) (hf : .fusaka ≤ r.fork ∧ r.fork < .glamsterdam)
    (hle : TX_MAX_GAS_LIMIT ≤ tx.gas.getD r.block.header.gasLimit) :
    v.estimateGas tx p c = .error e ↔
      v.ethCall { tx with gas := some TX_MAX_GAS_LIMIT } p c = .error e :=
  estimateGas_eq_error_iff (by rw [estimateRequestGas_of_capped hr hf, Nat.min_eq_left hle])

/-- With one gas less than the answer of the search, the call does not complete, or that gas is 0.

It needs `lo` below `hi`, and `lo` to be 0 or a limit with which the call does not complete. -/
theorem searchGas_pred_not_completes {lo hi : Nat} (hlt : lo < hi)
    (hlo : lo = 0 ∨ ¬ v.Completes tx p c lo) :
    v.searchGas tx p c lo hi - 1 = 0 ∨ ¬ v.Completes tx p c (v.searchGas tx p c lo hi - 1) := by
  induction lo, hi using searchGas.induct v tx p c with
  | case1 lo hi h mid hmid ih =>
    dsimp only [mid] at hmid ih
    rw [searchGas]
    simp only [h, hmid, ↓reduceIte]
    exact ih (by omega) hlo
  | case2 lo hi h mid hmid ih =>
    dsimp only [mid] at hmid ih
    rw [searchGas]
    simp only [h, hmid, ↓reduceIte]
    exact ih (by omega) (Or.inr hmid)
  | case3 lo hi h =>
    rw [searchGas]
    simp only [h, ↓reduceIte]
    have : hi - 1 = lo := by omega
    rw [this]
    exact hlo

/-- The call does not complete with one gas less than the estimate.

That holds unless the estimate is at most 1. -/
theorem estimateGas_pred_not_completes {g : Nat} (h : v.estimateGas tx p c = .ok g) :
    g ≤ 1 ∨ ¬ v.Completes tx p c (g - 1) := by
  obtain ⟨-, s, -, -, -, rfl⟩ := estimateGas_ok h
  rcases Nat.eq_zero_or_pos s.transaction.gas.toNat with h0 | hpos
  · left
    rw [h0, searchGas]
    simp
  · rcases searchGas_pred_not_completes (v := v) (tx := tx) (p := p) (c := c) hpos (Or.inl rfl)
      with h1 | h1
    · left
      omega
    · exact Or.inr h1

/-- The estimate is a positive threshold from which the call completes up to the search limit. -/
theorem estimateGas_eq_of_completes_iff {upper least : Nat}
    -- The estimator supplies an explicit upper limit.
    (hgas : v.estimateRequestGas tx.gas p = .ok (some upper))
    -- The threshold is positive.
    (hpos : 0 < least)
    -- The threshold is within the search range.
    (hle : least ≤ upper)
    -- Up to that limit the call completes exactly from the threshold on.
    (hinterval : ∀ g ≤ upper, v.Completes tx p c g ↔ least ≤ g) :
    -- The estimate equals the threshold.
    v.estimateGas tx p c = .ok least := by
  cases h : v.estimateGas tx p c with
  | error e =>
    have he := (estimateGas_eq_error_iff hgas).mp h
    obtain ⟨out, hu⟩ := completes_iff.mp ((hinterval upper (Nat.le_refl _)).mpr hle)
    rw [hu] at he
    contradiction
  | ok ans =>
    obtain ⟨hc, gas, s, hg, hs, hle⟩ := estimateGas_completes h
    cases hg.symm.trans hgas
    rw [prepareCall_gas_of_some hs rfl] at hle
    have lower := (hinterval ans hle).mp hc
    -- A larger answer would also complete with one gas less.
    have eq : ans = least := by
      rcases estimateGas_pred_not_completes h with small | short
      · omega
      · have := mt (hinterval (ans - 1) (by omega)).mpr short
        omega
    rw [eq]

/-- The result of `eth_createAccessList` reports the call with its own access list.

The fork of the call is Berlin or later, and the list is what that call read or wrote.

The gas used and the error message are those of the call with that list. -/
theorem createAccessList_eq_ok {r : AccessListResult} (h : v.createAccessList tx p c = .ok r) :
    ∃ s₁ o₁, v.runCall tx p c = .ok (s₁, o₁) ∧ .berlin ≤ s₁.fork ∧
      r.accessList = accessedList s₁ o₁ ∧ ∃ s o,
        v.runCall { tx with accessList := some r.accessList } p c = .ok (s, o) ∧
        r.gasUsed = callGasUsed s o ∧ r.error = callErrorMessage o := by
  unfold createAccessList at h
  rcases h1 : v.runCall tx p c with e | ⟨s₁, o₁⟩
  · simp [h1, bind, Except.bind] at h
  simp only [h1, bind, Except.bind] at h
  refine ⟨s₁, o₁, rfl, ?_⟩
  by_cases hf : .berlin ≤ s₁.fork
  · simp only [hf, Base.ensure, ↓reduceIte] at h
    rcases h2 : v.runCall { tx with accessList := some (accessedList s₁ o₁) } p c
      with e | ⟨s, o⟩
    · simp [h2] at h
    simp only [h2, pure, Except.pure, Except.ok.injEq] at h
    subst h
    exact ⟨hf, rfl, s, o, h2, rfl, rfl⟩
  · simp [hf, Base.ensure] at h

/-- Before Berlin, `eth_createAccessList` rejects a request whose call runs, with code -32000. -/
theorem createAccessList_before_berlin {s : CallSetup} {o : Transactions.CallOutput}
    (h : v.runCall tx p c = .ok (s, o)) (hf : s.fork < .berlin) :
    v.createAccessList tx p c = .error (callRuleError "no access list before Berlin") := by
  have hf' : ¬(.berlin ≤ s.fork) := Nat.not_le.mpr hf
  simp [createAccessList, h, hf', Base.ensure, bind, Except.bind]

/-- `eth_estimateGas` ignores the type of the request: any type gives the answer of no type. -/
theorem estimateGas_type (type : Option UInt8) :
    v.estimateGas { tx with type } p c = v.estimateGas tx p c := by
  have hprepare (gas : Option Nat) :
      v.prepareCall { tx with type, gas } p c = v.prepareCall { tx with gas } p c := rfl
  have hrun : ∀ g, v.runCall { { tx with type } with gas := some g } p c =
      v.runCall { tx with gas := some g } p c := fun _ => rfl
  have hsearch (lo hi : Nat) : v.searchGas { tx with type } p c lo hi = v.searchGas tx p c lo hi :=
    searchGas_congr (tx := { tx with type }) (tx' := tx) (fun _ => Iff.rfl) lo hi
  unfold estimateGas
  cases v.estimateRequestGas tx.gas p <;>
    simp only [bind, Except.bind, hprepare, hrun, hsearch]

/-- An estimate for a sender whose nonce after the block `r` is `2^64 - 1` gives no gas limit. -/
theorem estimateGas_ne_ok_of_nonce_eq_max {r : BlockRecord} {g : Nat}
    -- The parameter names the block `r`.
    (hr : v.resolve p = .ok (some r))
    -- The sender has the nonce `2^64 - 1` after `r`.
    (hnonce : (r.account (tx.sender.getD c.sender)).nonce = State.MAX_NONCE) :
    -- The method gives no gas limit.
    v.estimateGas tx p c ≠ .ok g := by
  intro h
  obtain ⟨_, _, -, hs, -, -⟩ := estimateGas_ok h
  exact UInt64.lt_irrefl _ (hnonce ▸ prepareCall_nonce_lt hr hs)

/-- An access list for a sender whose nonce after the block `r` is `2^64 - 1` gives no answer. -/
theorem createAccessList_ne_ok_of_nonce_eq_max {r : BlockRecord} {a : AccessListResult}
    -- The parameter names the block `r`.
    (hr : v.resolve p = .ok (some r))
    -- The sender has the nonce `2^64 - 1` after `r`.
    (hnonce : (r.account (tx.sender.getD c.sender)).nonce = State.MAX_NONCE) :
    -- The method gives no access list.
    v.createAccessList tx p c ≠ .ok a := by
  intro h
  obtain ⟨_, _, hrun, -⟩ := createAccessList_eq_ok h
  exact UInt64.lt_irrefl _ (hnonce ▸ prepareCall_nonce_lt hr (runCall_eq_ok.mp hrun).1)

/-- `eth_createAccessList` ignores the type of the request: any type gives the answer of no type.
-/
theorem createAccessList_type (type : Option UInt8) :
    v.createAccessList { tx with type } p c = v.createAccessList tx p c := rfl


/-! ## Gas budget and size bounds of `eth_createAccessList` -/

section AccessListBudget

open EthLib.Base
open EthLib.Serialization.JsonRpc
open EthLib.Execution.Evm
open EthLib.Execution.Evm.GasCosts
open EthLib.Execution.Transactions

variable {fork : Fork} {al : List Access}

private inductive Replaces (al : List Access) : Transaction → Transaction → Prop where
  | legacy (t : LegacyTransaction) (id : UInt64) :
    Replaces al (.legacy t) (.accessList
      { chainId := id, nonce := t.nonce, gasPrice := t.gasPrice, gas := t.gas, to := t.to,
        value := t.value, data := t.data, accessList := al, yParity := 0, r := 0, s := 0 })
  | priced (t : AccessListTransaction) :
    Replaces al (.accessList t) (.accessList { t with accessList := al })
  | market (t : FeeMarketTransaction) :
    Replaces al (.feeMarket t) (.feeMarket { t with accessList := al })
  | blob (t : BlobTransaction) :
    Replaces al (.blob t) (.blob { t with accessList := al })
  | code (t : SetCodeTransaction) :
    Replaces al (.setCode t) (.setCode { t with accessList := al })

private theorem kinds (tx : GenericTransaction) (al : List Access) :
    -- The request ignores its explicit transaction type.
    let before := {tx with type := none}.kind
    -- A new list gives the second call a type of at least 1.
    let after := {tx with type := none, accessList := some al}.kind
    -- A legacy request gains a list and every other type stays the same.
    (before = some .legacy ∧ after = some .accessList) ∨
    (before = some .accessList ∧ after = some .accessList) ∨
    (before = some .feeMarket ∧ after = some .feeMarket) ∨
    (before = some .blob ∧ after = some .blob) ∨
    (before = some .setCode ∧ after = some .setCode) := by
  simp only [GenericTransaction.kind, GenericTransaction.inferredKind]
  repeat' split
  all_goals simp_all

private theorem read_gas {gas : Nat} {w : U256} (read : callWord "gas" gas = .ok w) :
    w.toNat = gas := by
  unfold callWord at read
  cases h : U256.ofNat? gas with
  | none => simp [h] at read
  | some v =>
    rw [h] at read
    cases read
    exact (U256.ofNat?_eq_some_iff.mp h).symm

-- Pair each original transaction with its replacement at the given gas limit.
private def Pairs (a : List Access) (gas : Nat)
    (x y : Except RpcError Transaction) : Prop :=
  ∀ t, x = .ok t →
    t.gas.toNat = gas ∧ ∃ u, y = .ok u ∧ Replaces a t u

-- Each shared check passes the same value on to the rest of the two conversions.
private theorem Pairs.step {α : Type} {x y : Except RpcError α}
    {f g : α → Except RpcError Transaction} {gas : Nat}
    (same : ∀ w, x = .ok w → y = .ok w)
    (rest : ∀ w, x = .ok w → Pairs al gas (f w) (g w)) :
    Pairs al gas (x >>= f) (y >>= g) := by
  intro t ok
  obtain ⟨w, read, next⟩ := bind_ok_iff.mp ok
  obtain ⟨bound, u, out, rel⟩ := rest w read t next
  exact ⟨bound, u, bind_ok_iff.mpr ⟨w, same w read, out⟩, rel⟩

private theorem convert {id : UInt64} {nonce gas fee : Nat} {t : Transaction}
    (made : {tx with type := none}.toTransaction id nonce gas fee = .ok t) (al : List Access) :
    t.gas.toNat = gas ∧
      ∃ u, {tx with type := none, accessList := some al}.toTransaction id nonce gas fee = .ok u ∧
        Replaces al t u := by
  suffices h : Pairs al gas ({tx with type := none}.toTransaction id nonce gas fee)
      ({tx with type := none, accessList := some al}.toTransaction id nonce gas fee) from
    h t made
  clear made t
  rcases kinds tx al with ⟨before, after⟩ | ⟨before, after⟩ | ⟨before, after⟩ |
    ⟨before, after⟩ | ⟨before, after⟩
  all_goals
    unfold GenericTransaction.toTransaction
    simp only [before, after, reduceCtorEq, ↓reduceIte]
    cases tx.chainId <;> simp only
  all_goals
    repeat' (
      apply Pairs.step
      · intro w read
        first | exact read | cases w; rfl
      intro w read)
    first
    | change Pairs al gas (.ok _) (.ok _)
    | cases tx.to <;> simp only
  all_goals
    repeat' (
      apply Pairs.step
      · exact fun _ read => read
      intro w read)
    intro t done
    cases done
  all_goals
    refine ⟨read_gas (by assumption), _, rfl, ?_⟩
    constructor

private theorem Replaces.testsPriorityCap {t u : Transaction} (h : Replaces al t u) :
    (decide (u.type ≠ .legacy) && decide (u.type ≠ .accessList)) =
      (decide (t.type ≠ .legacy) && decide (t.type ≠ .accessList)) := by
  cases h <;> rfl

private theorem Replaces.active {t u : Transaction} (h : Replaces al t u)
    (start : Fork.berlin ≤ fork) (old : t.type.since ≤ fork) : u.type.since ≤ fork := by
  cases h <;> first | exact old | exact start

private theorem Replaces.cap {t u : Transaction} (h : Replaces al t u) :
    u.maxFeePerGas = t.maxFeePerGas := by
  cases h <;> rfl

private theorem Replaces.value {t u : Transaction} (h : Replaces al t u) :
    u.value = t.value := by
  cases h <;> rfl

private theorem Replaces.destination {t u : Transaction} (h : Replaces al t u)
    (sender : Address) (nonce : Nat) :
    messageTarget sender nonce u = messageTarget sender nonce t := by
  cases h <;> rfl

private theorem Replaces.buy {t u : Transaction} (h : Replaces al t u)
    (env : BlockEnvironment fork) (state : EthLib.Execution.State.TransactionState)
    (sender : Address) : buyGas env state sender u = buyGas env state sender t := by
  cases h <;> rfl

private theorem use_step {α : Type} {x : Except RpcError α}
    {f : α → Except RpcError CallSetup} {s : CallSetup} {p : Prop}
    (ok : x >>= f = .ok s) (next : ∀ a, x = .ok a → f a = .ok s → p) : p := by
  obtain ⟨a, pass, rest⟩ := bind_ok_iff.mp ok
  exact next a pass rest

private theorem branches {p : Prop} [Decidable p] {yes no : Except RpcError CallSetup}
    {s : CallSetup} (done : (if p then yes else no) = .ok s) :
    (p ∧ yes = .ok s) ∨ (¬p ∧ no = .ok s) := by
  by_cases h : p <;> simp_all

private theorem prepare_with_list {ce : CallEnvironment} {state : EthLib.Execution.State.State}
    {c : CallChoices} {s : CallSetup}
    -- The request has already prepared successfully.
    (first : prepareCallIn tx ce state c = .ok s)
    -- The fork supports access lists.
    (berlin : Fork.berlin ≤ s.fork) (al : List Access) :
    -- The new transaction carries the proposed list.
    ∃ u, Replaces al s.transaction u ∧
      -- Prepare that request on the same state.
      let retry := prepareCallIn {tx with accessList := some al} ce state c
      -- Of all the checks, only the required gas can change.
      if minimumGas s.fork s.sender u ≤ s.transaction.gas.toNat then
        ∃ setup, retry = .ok setup
      else retry = .error intrinsicGasTooLow.toRpcError := by
  unfold prepareCallIn at first
  repeat' (refine use_step first ?_; clear first; intro w pass first)
  -- The two calls name the same fees and check the same priority cap.
  split at first
  all_goals rcases branches first with ⟨branch, first⟩ | ⟨branch, first⟩
  all_goals
    repeat' (refine use_step first ?_; clear first; intro w pass first)
  all_goals simp only [pure, Except.pure, Except.ok.injEq] at first
  all_goals
    subst s
    simp only [GenericTransaction.namesFee] at *
    obtain ⟨gas, u, made, rel⟩ := convert (tx := tx) (by assumption) al
    refine ⟨u, rel, ?_⟩
    unfold prepareCallIn
    simp only [GenericTransaction.namesFee, bind, Except.bind, gas]
    rw (config := {transparency := .default}) [made]
    simp_all only [↓reduceIte, Bool.false_eq_true, rel.testsPriorityCap, rel.cap, rel.value,
      rel.destination, rel.buy]
    have active := rel.active berlin (ensure_ok_iff.mp (by assumption))
    have check : ensure (u.type.since ≤ ce.fork)
        (callRuleError "a field is not active at the fork of the block") = .ok () :=
      ensure_ok_iff.mpr active
    rw (config := {transparency := .default}) [check]
    split
    · cases recipient : u.to <;>
        simp [ensure, transactionStart, transactionMessage, recipient, bind, Except.bind,
          pure, Except.pure, Except.mapError]
    · rfl

/-! ## How many addresses and keys fit? -/

private def keyCount (a : List Access) : Nat :=
  (a.map (·.slots.length)).sum

private theorem bytes_eq (a : List Access) :
    accessListBytes a = 20 * a.length + 32 * keyCount a := by
  unfold accessListBytes keyCount
  induction a with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons] at *
    omega

private def ordinaryGas (fork : Fork) (sender : Address) (t : Transaction) : Nat :=
  baseCost fork sender t + dataCost fork t.data +
    (if t.to.isNone then createCost fork t.data.size else 0) +
    authorizationCost fork * t.authorizations.length

private def ordinaryFloor (fork : Fork) (sender : Address) (t : Transaction) : Nat :=
  baseCost fork sender t + (if fork ≥ .glamsterdam then 16 else 10) * floorTokens fork t.data

/-- The minimum gas required when replacing the access list of a transaction. -/
@[expose] def replacementMinimumGas (fork : Fork) (sender : Address) (t : Transaction)
    (a : List Access) : Nat :=
  let n := a.length
  let k := (a.map (·.slots.length)).sum
  let ordinary := baseCost fork sender t + dataCost fork t.data +
    (if t.to.isNone then createCost fork t.data.size else 0) +
    authorizationCost fork * t.authorizations.length
  let baseFloor := baseCost fork sender t +
    (if fork ≥ .glamsterdam then 16 else 10) * floorTokens fork t.data
  let extra := if fork ≥ .glamsterdam then 4180 * n + 4048 * k else 2400 * n + 1900 * k
  let regular := ordinary + extra
  let floor := baseFloor +
    if fork ≥ .glamsterdam then 1280 * n + 2048 * k else 0
  if fork ≥ .pectra then max regular floor else regular

private theorem price (fork : Fork) (a : List Access) :
    accessListCost fork a + accessListDataCost fork a =
      (if fork ≥ .glamsterdam then 4180 * a.length + 4048 * keyCount a
       else 2400 * a.length + 1900 * keyCount a) ∧
    accessListDataCost fork a =
      if fork ≥ .glamsterdam then 1280 * a.length + 2048 * keyCount a else 0 := by
  have cost : accessListCost fork a =
      (if fork ≥ .glamsterdam then 2900 else 2400) * a.length +
      (if fork ≥ .glamsterdam then 2000 else 1900) * keyCount a := by
    cases fork <;> rfl
  rw [cost]
  by_cases h : fork ≥ .glamsterdam
  · simp only [accessListDataCost_of_glamsterdam_le h, bytes_eq, h, ↓reduceIte]
    omega
  · simp [accessListDataCost, h]

private theorem Replaces.minimum {t u : Transaction} (h : Replaces al t u)
    (fork : Fork) (sender : Address) :
    minimumGas fork sender u = replacementMinimumGas fork sender t al := by
  have same : ordinaryGas fork sender u = ordinaryGas fork sender t ∧
      ordinaryFloor fork sender u = ordinaryFloor fork sender t ∧ u.accesses = al := by
    cases h <;> exact ⟨rfl, rfl, rfl⟩
  have decompose : intrinsicGas fork sender u = ordinaryGas fork sender u +
      (accessListCost fork al + accessListDataCost fork al) := by
    rw [intrinsicGas_eq, same.2.2]
    unfold ordinaryGas
    omega
  have floor : calldataFloor fork sender u =
      ordinaryFloor fork sender u + accessListDataCost fork al := by
    rw [calldataFloor, same.2.2]
    rfl
  rw [minimumGas, decompose, floor, same.1, same.2.1, (price fork al).1, (price fork al).2]
  rfl

variable {v : ChainView} {p : BlockParam} {c : CallChoices} {s : CallSetup} {o : CallOutput}

private theorem first_setup (first : v.runCall tx p c = .ok (s, o)) :
    v.prepareCall tx p c = .ok s := by
  unfold runCall at first
  obtain ⟨s', eq, rest⟩ := bind_ok_iff.mp first
  obtain ⟨_, _, out⟩ := bind_ok_iff.mp rest
  cases out
  exact eq

private theorem retry (first : v.prepareCall tx p c = .ok s) (berlin : Fork.berlin ≤ s.fork)
    (a : List Access) :
    let next := v.prepareCall {tx with accessList := some a} p c
    if replacementMinimumGas s.fork s.sender s.transaction a ≤ s.transaction.gas.toNat then
      ∃ setup, next = .ok setup
    else next = .error intrinsicGasTooLow.toRpcError := by
  unfold prepareCall ofBlock at first ⊢
  cases resolved : v.resolve p with
  | error e =>
    rw [resolved] at first
    cases first
  | ok found =>
    rw [resolved] at first
    cases found with
    | none => cases first
    | some r =>
      obtain ⟨u, rep, outcome⟩ := prepare_with_list (tx := tx) (ce := c.environment v r)
        (state := r.postState) (c := c) first berlin a
      rw [← rep.minimum]
      exact outcome

private theorem abort_ne (reason : EvmError) : (abortError reason).code ≠ 800 := by
  cases reason <;> first | exact (show (-32603 : Int) ≠ 800 by decide)
                         | exact (show (4444 : Int) ≠ 800 by decide)

private theorem result_for_budget
    -- The first call yields a list.
    (first : v.runCall tx p c = .ok (s, o))
    -- Its fork supports a second call with that list.
    (berlin : Fork.berlin ≤ s.fork) :
    -- The first call tells us the list to use.
    let built := accessedList s o
    -- Compute the gas required by a list.
    let need := replacementMinimumGas s.fork s.sender s.transaction
    -- Compare it with the original gas limit.
    let gas := s.transaction.gas.toNat
    -- A shortfall gives the intrinsic gas error and accounts for every such error.
    ((∃ e, v.createAccessList tx p c = .error e ∧ e.code = 800) ↔ gas < need built) ∧
      -- Every answer contains the list computed by the first call, within budget.
      ∀ answer, v.createAccessList tx p c = .ok answer →
        answer.accessList = built ∧ need answer.accessList ≤ gas := by
  intro built need gas
  have second := retry (first_setup first) berlin built
  change (if need built ≤ gas then _ else _) at second
  unfold createAccessList
  rw [first]
  simp only [berlin, ensure, ↓reduceIte, bind, Except.bind, pure, Except.pure]
  by_cases room : need built ≤ gas
  · rw [ite_eq_left room] at second
    obtain ⟨setup, ready⟩ := second
    unfold built at ready
    cases ran : setup.run with
    | error e =>
      simp [runCall, ready, ran, bind, Except.bind, Except.mapError, Nat.not_lt.mpr room,
        abort_ne]
    | ok output =>
      simp [runCall, ready, ran, bind, Except.bind, Except.mapError, Nat.not_lt.mpr room,
        pure, Except.pure, built, room]
  · rw [ite_eq_right room] at second
    unfold built at second
    simp [runCall, second, bind, Except.bind, Nat.lt_of_not_le room]
    rfl

-- A nonempty list pays for at least one address.
--
-- Each additional address costs more than a key and occupies fewer bytes.
private theorem bound {sender : Address} {t : Transaction}
    -- The access list fits the original gas limit.
    (room : replacementMinimumGas fork sender t al ≤ t.gas.toNat) :
    -- Use that gas limit to bound the list.
    let g := t.gas.toNat
    -- Count the address entries.
    let n := al.length
    -- Count their keys.
    let k := keyCount al
    -- The first address costs at least 16180 gas with the base from Glamsterdam.
    if fork ≥ .glamsterdam then
      12000 + 4180 * n + 4048 * k ≤ g ∧
      -- Spend the rest at the lower price per key.
      accessListBytes al ≤ if 16180 ≤ g then 20 + 32 * ((g - 16180) / 4048) else 0
    else
      -- Earlier forks charge at least 23400 gas with the first address.
      21000 + 2400 * n + 1900 * k ≤ g ∧
      -- A key costs 1900 gas in this case.
      accessListBytes al ≤ if 23400 ≤ g then 20 + 32 * ((g - 23400) / 1900) else 0 := by
  have first : ordinaryGas fork sender t +
      (if fork ≥ .glamsterdam then 4180 * al.length + 4048 * keyCount al
       else 2400 * al.length + 1900 * keyCount al) ≤ t.gas.toNat := by
    by_cases floor : fork ≥ .pectra <;> simp only [replacementMinimumGas, floor, ↓reduceIte] at room
    · exact Nat.le_trans (Nat.le_max_left _ _) room
    · exact room
  have empty : al.length = 0 → keyCount al = 0 := by
    intro zero
    simp [keyCount, List.length_eq_zero_iff.mp zero]
  dsimp only
  rw [bytes_eq]
  unfold ordinaryGas at first
  by_cases h : fork ≥ .glamsterdam
  · have base : 12000 ≤ baseCost fork sender t := TX_BASE_COST_le_baseCost fork sender t
    rw [ite_eq_left h] at first ⊢
    have entries : al.length - 1 + keyCount al ≤ (t.gas.toNat - 16180) / 4048 := by
      rw [Nat.le_div_iff_mul_le (by decide)]
      omega
    split <;> omega
  · rw [ite_eq_right h, baseCost_of_lt_glamsterdam (Nat.lt_of_not_le h), TX_BASE] at first
    rw [ite_eq_right h]
    have entries : al.length - 1 + keyCount al ≤ (t.gas.toNat - 23400) / 1900 := by
      rw [Nat.le_div_iff_mul_le (by decide)]
      omega
    split <;> omega

/-- From Berlin, replacing the access list of a prepared call succeeds iff it fits the gas limit. -/
theorem prepareCall_with_accessList
    -- The original call prepares to `s`.
    (first : v.prepareCall tx p c = .ok s)
    -- Access lists are active at the fork of the call.
    (berlin : Fork.berlin ≤ s.fork)
    -- Any replacement access list.
    (a : List Access) :
    -- The second preparation with the replacement list.
    let next := v.prepareCall { tx with accessList := some a } p c
    -- Preparation succeeds when the replacement fits the original gas limit, else gives code 800.
    if replacementMinimumGas s.fork s.sender s.transaction a ≤ s.transaction.gas.toNat then
      ∃ setup, next = .ok setup
    else next = .error intrinsicGasTooLow.toRpcError :=
  retry first berlin a

/-- From Berlin, `eth_createAccessList` gives code 800 iff the collected list exceeds the limit. -/
theorem createAccessList_intrinsicGasTooLow_iff
    -- The original call runs, possibly with an error in its output.
    (first : v.runCall tx p c = .ok (s, o))
    -- Access lists are active at the fork of the call.
    (berlin : Fork.berlin ≤ s.fork) :
    -- Code 800 is returned exactly when the collected list needs more gas than the call limit.
    (∃ e, v.createAccessList tx p c = .error e ∧ e.code = 800) ↔
      s.transaction.gas.toNat <
        replacementMinimumGas s.fork s.sender s.transaction (accessedList s o) :=
  (result_for_budget first berlin).1

/-- From Berlin, a list returned by `eth_createAccessList` fits the gas limit of the call. -/
theorem replacementMinimumGas_createAccessList_le {answer : AccessListResult}
    -- The original call runs, possibly with an error in its output.
    (first : v.runCall tx p c = .ok (s, o))
    -- Access lists are active at the fork of the call.
    (berlin : Fork.berlin ≤ s.fork)
    -- The method returns `answer`.
    (ok : v.createAccessList tx p c = .ok answer) :
    -- Both applicable gas checks fit the original gas limit.
    replacementMinimumGas s.fork s.sender s.transaction answer.accessList ≤
      s.transaction.gas.toNat :=
  ((result_for_budget first berlin).2 answer ok).2

/-- From Glamsterdam, the call gas limit bounds the bytes of a returned access list. -/
theorem accessListBytes_createAccessList_le_of_glamsterdam {answer : AccessListResult}
    -- The original call runs, possibly with an error in its output.
    (first : v.runCall tx p c = .ok (s, o))
    -- The fork is Glamsterdam or later.
    (glam : Fork.glamsterdam ≤ s.fork)
    -- The method returns `answer`.
    (ok : v.createAccessList tx p c = .ok answer) :
    -- Above the first address at 16180 gas, at most 32 bytes fit per 4048 gas.
    let g := s.transaction.gas.toNat
    accessListBytes answer.accessList ≤
      if 16180 ≤ g then 20 + 32 * ((g - 16180) / 4048) else 0 := by
  have room := replacementMinimumGas_createAccessList_le first
    (Nat.le_trans (by decide) glam) ok
  have h := bound room
  simp only [glam, ↓reduceIte] at h
  exact h.2

/-- Before Glamsterdam, the call gas limit bounds the bytes of a returned access list. -/
theorem accessListBytes_createAccessList_le_of_lt_glamsterdam {answer : AccessListResult}
    -- The original call runs, possibly with an error in its output.
    (first : v.runCall tx p c = .ok (s, o))
    -- Access lists are active at the fork of the call.
    (berlin : Fork.berlin ≤ s.fork)
    -- The fork is before Glamsterdam.
    (lt : s.fork < Fork.glamsterdam)
    -- The method returns `answer`.
    (ok : v.createAccessList tx p c = .ok answer) :
    -- Above the first address at 23400 gas, at most 32 bytes fit per 1900 gas.
    let g := s.transaction.gas.toNat
    accessListBytes answer.accessList ≤
      if 23400 ≤ g then 20 + 32 * ((g - 23400) / 1900) else 0 := by
  have room := replacementMinimumGas_createAccessList_le first berlin ok
  have h := bound room
  have hnot : ¬(s.fork ≥ Fork.glamsterdam) := Nat.not_le.mpr lt
  simp only [hnot, ↓reduceIte] at h
  exact h.2

end AccessListBudget

end ChainView

/-- The error message of a call is absent exactly when its message ends without an error. -/
theorem callErrorMessage_eq_none {o : Transactions.CallOutput} :
    callErrorMessage o = none ↔ o.error = none := by
  unfold callErrorMessage callAnswer
  rcases o.error with _ | (_ | _) <;> simp

/-- An address is in the result of `eth_createAccessList` exactly when the method keeps it. -/
theorem mem_accessedList_iff {s : CallSetup} {o : Transactions.CallOutput} {a : Base.Address} :
    a ∈ (accessedList s o).map (·.account) ↔
      -- The call read or wrote the address or its storage.
      a ∈ accessedAddresses o ∧
      -- It has a storage key, or it is none of the addresses left out without one.
      ((accessedKeys o).getD a ∅ ≠ ∅ ∨ leftOutUnlessKeyed s a = false) := by
  simp only [accessedList, List.mem_map, List.mem_filterMap, Std.ExtTreeSet.mem_toList]
  constructor
  · rintro ⟨x, ⟨b, hb, hx⟩, rfl⟩
    split at hx
    · cases hx
    · cases hx
      rename_i hKeep
      refine ⟨hb, ?_⟩
      by_cases hk : (accessedKeys o).getD b ∅ = ∅
      · exact .inr (by simpa [Std.ExtTreeSet.isEmpty_toList, hk] using hKeep)
      · exact .inl hk
  · rintro ⟨ha, hKeep⟩
    refine ⟨{ account := a, slots := ((accessedKeys o).getD a ∅).toList }, ⟨a, ha, ?_⟩, rfl⟩
    rcases hKeep with hk | hk
    · simp [Std.ExtTreeSet.isEmpty_toList, hk]
    · simp [hk]

end EthLib.Execution.Rpc
