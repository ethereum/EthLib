module

public import EthLib.Execution.Rpc.Account
public import EthLib.Execution.Rpc.Estimate
import EthLib.Execution.Proofs.Rpc.Call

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
