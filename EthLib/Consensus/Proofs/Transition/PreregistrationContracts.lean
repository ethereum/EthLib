module

public import EthLib.Consensus.Transition.BuilderRequests
public import EthLib.Consensus.Transition.ParentPayload
import EthLib.Consensus.Proofs.Transition.BuilderRequests
import EthLib.Consensus.Proofs.Transition.Preregistrations

/-!
# Proofs: the contracts of the preregistrations

- The expiry of the preregistrations, and a deposit that meets one, at every fork.
- With one record per key, expiry first changes a deposit exactly when an expired record rejects it.
- The preregistration requests of a payload from PQ, in closed form: which requests store a record.
- Before PQ the state has no records, so each of these rules leaves it as it is.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Cryptography.Xmss

variable {preset : Preset} {fork : Base.Fork}

/-- The expiry keeps each preregistration that expires after the epoch of the latest bid.

The kept records stay in order, and every other field of the state stays.

Before PQ the state has no records, so nothing changes. -/
theorem processPreregistrationExpiry_eq_filter (state : BeaconState preset fork) :
    processPreregistrationExpiry state = { state with
      validatorPreregistrations := fun pq =>
        ⟨(state.validatorPreregistrations pq).data.filter fun record =>
          computeEpochAtSlot preset
              (state.latestExecutionPayloadBid (Nat.le_trans (by decide) pq)).slot <
            record.expiryEpoch⟩
      builderPreregistrations := fun pq =>
        ⟨(state.builderPreregistrations pq).data.filter fun record =>
          computeEpochAtSlot preset
              (state.latestExecutionPayloadBid (Nat.le_trans (by decide) pq)).slot <
            record.expiryEpoch⟩ } := by
  unfold processPreregistrationExpiry
  split
  · rfl
  · rename_i notPq
    cases state
    congr 1 <;> exact funext fun pq => absurd pq notPq

/-- A deposit request meets the preregistrations exactly when the first record of its key matches.

The key is the leanXMSS key that the 48-byte key field of the request names.

The record matches when it has the credentials of the request.

Its VRF root must also be the first 36 bytes of the signature field.

The state then drops every record of that key, keeping the others in order.

Every other field stays; before PQ, or without a record of the key, the state stays. -/
theorem usePreregistration_eq_some_iff {state after : BeaconState preset fork}
    {request : DepositRequest} :
    usePreregistration state request = some after ↔
      (∀ (pq : .pq ≤ fork) (record : ValidatorPreregistration),
        (state.validatorPreregistrations pq).data.find?
            (·.pubkey == computeDepositPubkey request.pubkey.bytes) = some record →
          request.withdrawalCredentials = record.withdrawalCredentials ∧
            (Vector.ofFn fun i : Fin 36 => request.signature[i.val]) = record.vrfRoot) ∧
        after = { state with validatorPreregistrations := fun pq =>
          ⟨(state.validatorPreregistrations pq).data.filter
            (·.pubkey != computeDepositPubkey request.pubkey.bytes)⟩ } := by
  by_cases pq : Fork.pq ≤ fork
  · simp only [forall_prop_of_true pq]
    unfold usePreregistration
    rw [dite_eq_left pq]
    dsimp only
    split
    · rename_i record found
      simp only [found, Option.some.injEq, forall_eq']
      split
      · rename_i agree
        exact ⟨fun h => ⟨agree, (Option.some.inj h).symm⟩, fun h => congrArg some h.2.symm⟩
      · rename_i differ
        exact ⟨fun h => (nomatch h), fun h => absurd h.1 differ⟩
    · rename_i missing
      have keep : ∀ h : Fork.pq ≤ fork, (state.validatorPreregistrations h).data.filter
          (·.pubkey != computeDepositPubkey request.pubkey.bytes) =
            (state.validatorPreregistrations h).data := fun _ =>
        Array.filter_eq_self.mpr fun record member => by
          simpa using Array.find?_eq_none.mp missing record member
      simp only [missing, reduceCtorEq, false_implies, implies_true, true_and,
        Option.some.injEq, keep]
      exact ⟨fun h => h.symm, fun h => h.symm⟩
  · simp only [forall_prop_of_false pq, true_and]
    have same : ({ state with validatorPreregistrations := fun pq =>
        ⟨(state.validatorPreregistrations pq).data.filter
          (·.pubkey != computeDepositPubkey request.pubkey.bytes)⟩ } :
          BeaconState preset fork) = state := by
      cases state
      congr 1
      exact funext fun h => absurd h pq
    rw [same]
    unfold usePreregistration
    rw [dite_eq_right pq]
    exact ⟨fun h => (Option.some.inj h).symm, fun h => congrArg some h.symm⟩

/-- A builder deposit meets the preregistrations exactly when the first record of its key matches.

The record matches when it has the credentials of the request.

The key is the leanXMSS key that the 48-byte key field of the request names.

The state then drops every record of that key, keeping the others in order.

Every other field stays; before PQ, or without a record of the key, the state stays. -/
theorem useBuilderPreregistration_eq_some_iff {state after : BeaconState preset fork}
    {request : BuilderDepositRequest} :
    useBuilderPreregistration state request = some after ↔
      (∀ (pq : .pq ≤ fork) (record : BuilderPreregistration),
        (state.builderPreregistrations pq).data.find?
            (·.pubkey == computeDepositPubkey request.pubkey.bytes) = some record →
          request.withdrawalCredentials = record.withdrawalCredentials) ∧
        after = { state with builderPreregistrations := fun pq =>
          ⟨(state.builderPreregistrations pq).data.filter
            (·.pubkey != computeDepositPubkey request.pubkey.bytes)⟩ } := by
  by_cases pq : Fork.pq ≤ fork
  · simp only [forall_prop_of_true pq]
    unfold useBuilderPreregistration
    rw [dite_eq_left pq]
    dsimp only
    split
    · rename_i record found
      simp only [found, Option.some.injEq, forall_eq']
      split
      · rename_i agree
        exact ⟨fun h => ⟨agree, (Option.some.inj h).symm⟩, fun h => congrArg some h.2.symm⟩
      · rename_i differ
        exact ⟨fun h => (nomatch h), fun h => absurd h.1 differ⟩
    · rename_i missing
      have keep : ∀ h : Fork.pq ≤ fork, (state.builderPreregistrations h).data.filter
          (·.pubkey != computeDepositPubkey request.pubkey.bytes) =
            (state.builderPreregistrations h).data := fun _ =>
        Array.filter_eq_self.mpr fun record member => by
          simpa using Array.find?_eq_none.mp missing record member
      simp only [missing, reduceCtorEq, false_implies, implies_true, true_and,
        Option.some.injEq, keep]
      exact ⟨fun h => h.symm, fun h => h.symm⟩
  · simp only [forall_prop_of_false pq, true_and]
    have same : ({ state with builderPreregistrations := fun pq =>
        ⟨(state.builderPreregistrations pq).data.filter
          (·.pubkey != computeDepositPubkey request.pubkey.bytes)⟩ } :
          BeaconState preset fork) = state := by
      cases state
      congr 1
      exact funext fun h => absurd h pq
    rw [same]
    unfold useBuilderPreregistration
    rw [dite_eq_right pq]
    exact ⟨fun h => (Option.some.inj h).symm, fun h => congrArg some h.symm⟩

/-- From PQ, a successful builder deposit removes every preregistration of its key, or none.

It removes them when its credentials carry the builder prefix and match the first such record. -/
theorem processBuilderDepositRequest_preregistrations {config : Config}
    {checks : SignatureChecks} {state after : BeaconState preset fork}
    {gloas : .glamsterdam ≤ fork} {request : BuilderDepositRequest}
    (computed : processBuilderDepositRequest config checks state gloas request = .ok after)
    (pq : .pq ≤ fork) :
    let records := (state.builderPreregistrations pq).data
    let key := computeDepositPubkey request.pubkey.bytes
    (after.builderPreregistrations pq).data =
      if isBuilderWithdrawalCredential request.withdrawalCredentials = true ∧
          (records.find? (·.pubkey == key)).any
            (request.withdrawalCredentials = ·.withdrawalCredentials) then
        records.filter (·.pubkey != key)
      else records := by
  dsimp only
  cases credential : isBuilderWithdrawalCredential request.withdrawalCredentials
  · rw [processBuilderDepositRequest_of_not_builder credential] at computed
    cases computed
    simp
  cases used : useBuilderPreregistration state request with
  | none =>
    -- The first record of the key has other credentials, so nothing changes.
    rw [processBuilderDepositRequest_of_unused used] at computed
    cases computed
    split
    · rename_i matched
      obtain ⟨record, found, agree⟩ := (Option.any_eq_true _ _).mp matched.2
      simp [useBuilderPreregistration, pq, found, of_decide_eq_true agree] at used
    · rfl
  | some base =>
    rw [processBuilderDepositRequest_of_used credential used] at computed
    obtain ⟨_, rfl, -⟩ := applyBuilderDeposit_builders computed
    obtain ⟨agree, rfl⟩ := useBuilderPreregistration_eq_some_iff.mp used
    cases found : (state.builderPreregistrations pq).data.find?
        (·.pubkey == computeDepositPubkey request.pubkey.bytes) with
    | none =>
      -- Without a record of the key, the filter keeps every record.
      simp only [Option.any_none, Bool.false_eq_true, and_false, ↓reduceIte]
      exact Array.filter_eq_self.mpr fun record member => by
        simpa using Array.find?_eq_none.mp found record member
    | some record => simp [agree pq record found]

/-! ## A deposit before or after the expiry -/

/-- A filter that keeps the first match of a search keeps it as the first match. -/
private theorem find?_filter_of_find?_eq_some {α : Type} {rows : Array α} {test keep : α → Bool}
    {record : α} (found : rows.find? test = some record) (kept : keep record) :
    (rows.filter keep).find? test = some record := by
  rw [Array.find?_filter]
  grind [Array.find?_eq_some_iff_getElem]

/-- A filter that drops the one element of a key leaves no element of that key. -/
private theorem find?_filter_eq_none {α K : Type} [BEq K] [LawfulBEq K] {rows : Array α}
    {key : α → K} {k : K} {keep : α → Bool} {record : α}
    (nodup : (rows.toList.map key).Nodup) (found : rows.find? (key · == k) = some record)
    (dropped : keep record = false) :
    (rows.filter keep).find? (key · == k) = none := by
  rw [Array.find?_filter, Array.find?_eq_none]
  intro row member
  have same : key record = k := by simpa using Array.find?_some found
  -- Distinct keys make the record the only element of its key.
  have distinct := List.pairwise_map.mp nodup
  have inj := List.Pairwise.forall_of_forall_of_flip (R := fun x y => key x = key y → x = y)
    (fun _ _ _ => rfl) (distinct.imp fun ne same => absurd same ne)
    (distinct.imp fun ne same => absurd same.symm ne) (Array.mem_toList_iff.mpr member)
    (Array.mem_toList_iff.mpr (Array.mem_of_find?_eq_some found))
  grind

/-- The expiry commutes with dropping the validator records of one key. -/
private theorem processPreregistrationExpiry_filter_pubkey (state : BeaconState preset fork)
    (pubkey : XMSSPubkey) :
    processPreregistrationExpiry { state with validatorPreregistrations := fun pq =>
        ⟨(state.validatorPreregistrations pq).data.filter (·.pubkey != pubkey)⟩ } =
      { processPreregistrationExpiry state with validatorPreregistrations := fun pq =>
        ⟨((processPreregistrationExpiry state).validatorPreregistrations pq).data.filter
          (·.pubkey != pubkey)⟩ } := by
  simp only [processPreregistrationExpiry_eq_filter, Array.filter_filter, Bool.and_comm]

/-- From PQ, a deposit meets a live record the same way before or after the expiry.

A record is live while the epoch of the latest bid is before its expiry epoch.

The two orders then give the same state, or both reject the deposit. -/
theorem usePreregistration_processPreregistrationExpiry_of_lt {state : BeaconState preset fork}
    {request : DepositRequest} {record : ValidatorPreregistration} (pq : .pq ≤ fork)
    (found : (state.validatorPreregistrations pq).data.find?
      (·.pubkey == computeDepositPubkey request.pubkey.bytes) = some record)
    (live : computeEpochAtSlot preset
        (state.latestExecutionPayloadBid (Nat.le_trans (by decide) pq)).slot <
      record.expiryEpoch) :
    usePreregistration (processPreregistrationExpiry state) request =
      (usePreregistration state request).map processPreregistrationExpiry := by
  have kept := find?_filter_of_find?_eq_some
    (keep := fun record => decide (computeEpochAtSlot preset
      (state.latestExecutionPayloadBid (Nat.le_trans (by decide) pq)).slot < record.expiryEpoch))
    found (decide_eq_true live)
  rw [processPreregistrationExpiry_eq_filter state]
  simp only [usePreregistration, pq, ↓reduceDIte, found, kept]
  split
  -- A deposit that matches drops the records of its key, which commutes with the expiry.
  · rw [Option.map_some, processPreregistrationExpiry_filter_pubkey,
      processPreregistrationExpiry_eq_filter]
  · rfl

/-- From PQ, after the expiry removes the one record of a deposit's key, the deposit passes.

It then changes no record. -/
theorem usePreregistration_processPreregistrationExpiry_of_le {state : BeaconState preset fork}
    {request : DepositRequest} {record : ValidatorPreregistration} (pq : .pq ≤ fork)
    (nodup : ((state.validatorPreregistrations pq).data.toList.map (·.pubkey)).Nodup)
    (found : (state.validatorPreregistrations pq).data.find?
      (·.pubkey == computeDepositPubkey request.pubkey.bytes) = some record)
    (expired : record.expiryEpoch ≤ computeEpochAtSlot preset
        (state.latestExecutionPayloadBid (Nat.le_trans (by decide) pq)).slot) :
    usePreregistration (processPreregistrationExpiry state) request =
      some (processPreregistrationExpiry state) := by
  have gone := find?_filter_eq_none (keep := fun record => decide (computeEpochAtSlot preset
      (state.latestExecutionPayloadBid (Nat.le_trans (by decide) pq)).slot < record.expiryEpoch))
    nodup found (decide_eq_false (UInt64.not_lt.mpr expired))
  rw [processPreregistrationExpiry_eq_filter state]
  simp only [usePreregistration, pq, ↓reduceDIte, gone]

/-- From PQ, expiry first changes a deposit's outcome exactly when an expired record rejects it.

The other order runs the deposit, then the expiry.

Each key must have at most one record, which the requests, the deposits and the expiry keep. -/
theorem usePreregistration_processPreregistrationExpiry_ne_iff {state : BeaconState preset fork}
    {request : DepositRequest} (pq : .pq ≤ fork)
    (nodup : ((state.validatorPreregistrations pq).data.toList.map (·.pubkey)).Nodup) :
    usePreregistration (processPreregistrationExpiry state) request ≠
        (usePreregistration state request).map processPreregistrationExpiry ↔
      usePreregistration state request = none ∧ ∃ record,
        (state.validatorPreregistrations pq).data.find?
            (·.pubkey == computeDepositPubkey request.pubkey.bytes) = some record ∧
          record.expiryEpoch ≤ computeEpochAtSlot preset
            (state.latestExecutionPayloadBid (Nat.le_trans (by decide) pq)).slot := by
  cases found : (state.validatorPreregistrations pq).data.find?
      (·.pubkey == computeDepositPubkey request.pubkey.bytes) with
  -- Without a record of the key, both orders pass and change no record.
  | none =>
    have before : usePreregistration state request = some state := by
      simp only [usePreregistration, pq, ↓reduceDIte, found]
    have gone : ((state.validatorPreregistrations pq).data.filter fun record =>
        computeEpochAtSlot preset
          (state.latestExecutionPayloadBid (Nat.le_trans (by decide) pq)).slot <
            record.expiryEpoch).find?
        (·.pubkey == computeDepositPubkey request.pubkey.bytes) = none := by
      rw [Array.find?_filter]
      grind [Array.find?_eq_none]
    have after : usePreregistration (processPreregistrationExpiry state) request =
        some (processPreregistrationExpiry state) := by
      rw [processPreregistrationExpiry_eq_filter state]
      simp only [usePreregistration, pq, ↓reduceDIte, gone]
    simp [before, after]
  | some record =>
    by_cases live : computeEpochAtSlot preset
        (state.latestExecutionPayloadBid (Nat.le_trans (by decide) pq)).slot < record.expiryEpoch
    -- A live record gives the same outcome in both orders.
    · rw [usePreregistration_processPreregistrationExpiry_of_lt pq found live]
      simp [UInt64.not_le.mpr live]
    -- After the expiry the deposit passes, so the orders differ when the record rejects it.
    · have expired := UInt64.not_lt.mp live
      rw [usePreregistration_processPreregistrationExpiry_of_le pq nodup found expired]
      cases rejected : usePreregistration state request with
      | none => simp [expired]
      -- A deposit that matches drops the record, as the expiry does.
      | some after =>
        have erased := (usePreregistration_eq_some_iff.mp rejected).2
        have kept := (usePreregistration_eq_some_iff.mp
          (usePreregistration_processPreregistrationExpiry_of_le pq nodup found expired)).2
        simp only [Option.map_some, ne_eq, Option.some.injEq, reduceCtorEq, false_and,
          iff_false]
        rw [erased, processPreregistrationExpiry_filter_pubkey, ← kept]
        exact fun differ => differ rfl

/-! ## The requests of a payload -/

/-- The first element of each key in a list, in their order. -/
private def firstOfKeys {R K : Type} [BEq K] (key : R → K) (list : List R) : List R :=
  (list.zipIdx.filter fun (x, i) => list.findIdx (key · == key x) == i).map (·.1)

/-- A new last element joins the first ones of each key exactly when its key is new. -/
private theorem firstOfKeys_append_singleton {R K : Type} [BEq K] [LawfulBEq K] (key : R → K)
    (list : List R) (last : R) :
    firstOfKeys key (list ++ [last]) =
      firstOfKeys key list ++ if list.any (key · == key last) then [] else [last] := by
  unfold firstOfKeys
  rw [List.zipIdx_append, List.filter_append, List.map_append]
  congr 1
  · congr 1
    apply List.filter_congr
    rintro ⟨x, i⟩ member
    have found : list.findIdx (key · == key x) < list.length :=
      List.findIdx_lt_length_of_exists ⟨x, List.fst_mem_of_mem_zipIdx member, by simp⟩
    simp only [List.findIdx_append, found, ↓reduceIte]
  · have bound := @List.findIdx_lt_length _ (key · == key last) list
    by_cases old : list.any (key · == key last) = true
    · have lt : list.findIdx (key · == key last) < list.length := bound.mpr (by simpa using old)
      simp [List.findIdx_append, lt, old, Nat.ne_of_lt lt]
    · have ge : ¬list.findIdx (key · == key last) < list.length := fun h =>
        old (by simpa using bound.mp h)
      simp [List.findIdx_append, ge, old]

/-- The first elements of each key have the keys of the list. -/
private theorem any_firstOfKeys {R K : Type} [BEq K] [LawfulBEq K] (key : R → K)
    (list : List R) (k : K) :
    (firstOfKeys key list).any (key · == k) = list.any (key · == k) := by
  obtain ⟨rev, rfl⟩ : ∃ rev : List R, list = rev.reverse := ⟨list.reverse, by simp⟩
  induction rev with
  | nil => rfl
  | cons last rev ih =>
    rw [List.reverse_cons, firstOfKeys_append_singleton, List.any_append, ih, List.any_append]
    split
    · rename_i old
      by_cases same : key last = k
      · subst same
        simp [old]
      · simp [same]
    · rfl

/-- A fold that stores the first eligible element of each new key, while there is room. -/
private theorem foldlM_firstOfKeys {σ ε R K : Type} [BEq K] [LawfulBEq K] [DecidableEq R]
    {key : R → K} {eligible : R → Bool} {room : Nat} {fits : Prop} {_ : Decidable fits} {err : ε}
    {step : σ → R → Except ε σ} {stored : List R → σ} {init : σ} (start : stored [] = init)
    (store : ∀ list request, eligible request = true → list.length < room →
      (∀ x ∈ list, key x ≠ key request) → fits →
        step (stored list) request = .ok (stored (list ++ [request])))
    (fail : ∀ list request, eligible request = true → list.length < room →
      (∀ x ∈ list, key x ≠ key request) → ¬fits → step (stored list) request = .error err)
    (skip : ∀ list request,
      ¬(eligible request = true ∧ list.length < room ∧ ∀ x ∈ list, key x ≠ key request) →
        step (stored list) request = .ok (stored list))
    (requests : List R) :
    requests.foldlM step init =
      if fits ∨ (firstOfKeys key (requests.filter eligible)).take room = [] then
        .ok (stored ((firstOfKeys key (requests.filter eligible)).take room))
      else .error err := by
  subst start
  obtain ⟨rev, rfl⟩ : ∃ rev : List R, requests = rev.reverse := ⟨requests.reverse, by simp⟩
  induction rev with
  | nil =>
    show List.foldlM step (stored []) [] = if fits ∨ (firstOfKeys key []).take room = [] then
      .ok (stored ((firstOfKeys key []).take room)) else .error err
    rw [show firstOfKeys key ([] : List R) = [] from rfl, List.take_nil, ite_eq_left (Or.inr rfl)]
    rfl
  | cons request rev ih =>
    rw [List.reverse_cons]
    generalize rev.reverse = front at ih ⊢
    -- The stored list after the request.
    have grow : (firstOfKeys key ((front ++ [request]).filter eligible)).take room =
        (firstOfKeys key (front.filter eligible)).take room ++
          if eligible request = true ∧ (firstOfKeys key (front.filter eligible)).length < room ∧
            (front.filter eligible).any (key · == key request) = false then [request]
          else [] := by
      rw [List.filter_append, List.filter_cons, List.filter_nil]
      by_cases kept : eligible request = true
      · rw [ite_eq_left kept, firstOfKeys_append_singleton, List.take_append]
        congr 1
        by_cases old : (front.filter eligible).any (key · == key request) = true
        · rw [ite_eq_left old, List.take_nil, ite_eq_right]
          exact fun h => nomatch old.symm.trans h.2.2
        · rw [ite_eq_right old]
          by_cases space : (firstOfKeys key (front.filter eligible)).length < room
          · rw [ite_eq_left]
            · exact List.take_of_length_le (by simp; omega)
            · exact ⟨kept, space, by simpa using old⟩
          · rw [ite_eq_right, Nat.sub_eq_zero_of_le (Nat.le_of_not_lt space), List.take_zero]
            exact fun h => space h.2.1
      · rw [ite_eq_right kept, List.append_nil, ite_eq_right, List.append_nil]
        exact fun h => kept h.1
    -- The checks of the request on the stored list.
    have checks : (eligible request = true ∧
          ((firstOfKeys key (front.filter eligible)).take room).length < room ∧
          ∀ x ∈ (firstOfKeys key (front.filter eligible)).take room, key x ≠ key request) ↔
        (eligible request = true ∧ (firstOfKeys key (front.filter eligible)).length < room ∧
          (front.filter eligible).any (key · == key request) = false) := by
      rw [← any_firstOfKeys, List.length_take]
      constructor
      · rintro ⟨kept, space, fresh⟩
        have space' : (firstOfKeys key (front.filter eligible)).length < room := by omega
        rw [List.take_of_length_le (Nat.le_of_lt space')] at fresh
        exact ⟨kept, space', by simpa using fresh⟩
      · rintro ⟨kept, space, fresh⟩
        rw [List.take_of_length_le (Nat.le_of_lt space)]
        exact ⟨kept, by omega, by simpa using fresh⟩
    have one : ∀ s, [request].foldlM step s = step s request := fun s => by
      simp only [List.foldlM_cons, List.foldlM_nil]
      cases step s request <;> rfl
    have okBind : ∀ (s : σ) (f : σ → Except ε σ), (Except.ok s >>= f) = f s := fun _ _ => rfl
    simp only [List.foldlM_append, one]
    rw [ih]
    by_cases ok : fits ∨ (firstOfKeys key (front.filter eligible)).take room = []
    · rw [ite_eq_left ok, okBind, grow]
      by_cases new : eligible request = true ∧
          (firstOfKeys key (front.filter eligible)).length < room ∧
          (front.filter eligible).any (key · == key request) = false
      · rw [ite_eq_left new]
        obtain ⟨kept, space, fresh⟩ := checks.mpr new
        by_cases enough : fits
        · rw [store _ _ kept space fresh enough, ite_eq_left (Or.inl enough)]
        · rw [fail _ _ kept space fresh enough, ite_eq_right]
          simp [enough]
      · rw [ite_eq_right new, List.append_nil, ite_eq_left ok,
          skip _ _ (fun h => new (checks.mp h))]
    · rw [ite_eq_right ok, ite_eq_right]
      · rfl
      · rw [grow]
        exact fun h => ok (h.imp id fun e => (List.append_eq_nil_iff.mp e).1)

/-- From PQ, the validator preregistration requests of a list, from any state, in closed form. -/
private theorem foldlM_processValidatorPreregistrationRequest (pq : .pq ≤ fork)
    (state : BeaconState preset fork) (requests : Array ValidatorPreregistrationRequest) :
    let records := (state.validatorPreregistrations pq).data
    let eligible := requests.toList.filter fun request =>
      !records.any (·.pubkey == request.pubkey) &&
        (findValidatorByPubkey state (requestPubkey request.pubkey)).isNone &&
        !isPendingXmssKey (state.pendingDeposits (Nat.le_trans (by decide) pq)).data
          request.pubkey
    let stored := (firstOfKeys (·.pubkey) eligible).take
      (preset.PREREGISTRATIONS_LIMIT.toNat - records.size)
    requests.foldlM (processValidatorPreregistrationRequest · pq ·) state =
      if (getCurrentEpoch state).toNat + preset.PREREGISTRATION_EXPIRY_EPOCHS.toNat < 2 ^ 64 ∨
          stored = [] then
        .ok { state with
          validatorPreregistrations := fun _ => ⟨records ++ (stored.map fun request =>
            ({ pubkey := request.pubkey
               withdrawalCredentials := request.withdrawalCredentials
               vrfRoot := request.vrfRoot
               expiryEpoch := getCurrentEpoch state + preset.PREREGISTRATION_EXPIRY_EPOCHS } :
              ValidatorPreregistration)).toArray⟩ }
      else .error (.accessor (.arith .overflow)) := by
  intro records eligible stored
  let upd : List ValidatorPreregistrationRequest → BeaconState preset fork := fun list =>
    { state with
      validatorPreregistrations := fun _ => ⟨records ++ (list.map fun request =>
        ({ pubkey := request.pubkey
           withdrawalCredentials := request.withdrawalCredentials
           vrfRoot := request.vrfRoot
           expiryEpoch := getCurrentEpoch state + preset.PREREGISTRATION_EXPIRY_EPOCHS } :
          ValidatorPreregistration)).toArray⟩ }
  -- The checks of a request on a stored list.
  have checks : ∀ list (request : ValidatorPreregistrationRequest),
      (((upd list).validatorPreregistrations pq).data.size <
            preset.PREREGISTRATIONS_LIMIT.toNat ∧
          (∀ record ∈ ((upd list).validatorPreregistrations pq).data,
            record.pubkey ≠ request.pubkey) ∧
          findValidatorByPubkey (upd list) (requestPubkey request.pubkey) = none ∧
          isPendingXmssKey ((upd list).pendingDeposits (Nat.le_trans (by decide) pq)).data
            request.pubkey = false) ↔
        ((!records.any (·.pubkey == request.pubkey) &&
            (findValidatorByPubkey state (requestPubkey request.pubkey)).isNone &&
            !isPendingXmssKey (state.pendingDeposits (Nat.le_trans (by decide) pq)).data
              request.pubkey) = true ∧
          list.length < preset.PREREGISTRATIONS_LIMIT.toNat - records.size ∧
          ∀ x ∈ list, x.pubkey ≠ request.pubkey) := by
    intro list request
    simp only [upd, Array.size_append, List.size_toArray, List.length_map, Array.mem_append,
      List.mem_toArray, List.mem_map, Bool.and_eq_true, Bool.not_eq_true', Array.any_eq_false',
      beq_iff_eq, Option.isNone_iff_eq_none]
    constructor
    · rintro ⟨size, fresh, none, pending⟩
      exact ⟨⟨⟨fun record member => fresh record (.inl member), none⟩, pending⟩, by omega,
        fun x member same => fresh _ (.inr ⟨x, member, rfl⟩) same⟩
    · rintro ⟨⟨⟨fresh, none⟩, pending⟩, space, new⟩
      refine ⟨by omega, ?_, none, pending⟩
      rintro record (member | ⟨x, member, rfl⟩)
      · exact fresh record member
      · exact new x member
  rw [← Array.foldlM_toList]
  refine foldlM_firstOfKeys (stored := upd) (key := (·.pubkey)) ?_ ?_ ?_ ?_ requests.toList
  · simp only [upd, List.map_nil, Array.append_empty]
    rfl
  · intro list request kept space new enough
    obtain ⟨size, fresh, none, pending⟩ := (checks list request).mpr ⟨kept, space, new⟩
    refine processValidatorPreregistrationRequest_eq_ok_iff.mpr
      (.inl ⟨size, fresh, none, pending, enough, ?_⟩)
    simp only [upd, List.map_append, List.map_cons, List.map_nil, ← List.push_toArray,
      Array.append_push]
    rfl
  · intro list request kept space new enough
    obtain ⟨size, fresh, none, pending⟩ := (checks list request).mpr ⟨kept, space, new⟩
    exact processValidatorPreregistrationRequest_eq_error_iff.mpr
      ⟨size, fresh, none, pending, Nat.le_of_not_lt enough, rfl⟩
  · intro list request rejected
    exact processValidatorPreregistrationRequest_eq_ok_iff.mpr
      (.inr ⟨fun h => rejected ((checks list request).mp h), rfl⟩)

/-- From PQ, the builder preregistration requests of a list, after any validator records. -/
private theorem foldlM_processBuilderPreregistrationRequest (pq : .pq ≤ fork)
    (state : BeaconState preset fork) (validators : .pq ≤ fork → ValidatorPreregistrations)
    (requests : Array BuilderPreregistrationRequest) :
    let records := (state.builderPreregistrations pq).data
    let eligible := requests.toList.filter fun request =>
      !records.any (·.pubkey == request.pubkey) &&
        (findBuilderByPubkey state (Nat.le_trans (by decide) pq)
          (requestPubkey request.pubkey)).isNone
    let stored := (firstOfKeys (·.pubkey) eligible).take
      (preset.PREREGISTRATIONS_LIMIT.toNat - records.size)
    requests.foldlM (processBuilderPreregistrationRequest · pq ·)
        { state with validatorPreregistrations := validators } =
      if (getCurrentEpoch state).toNat + preset.PREREGISTRATION_EXPIRY_EPOCHS.toNat < 2 ^ 64 ∨
          stored = [] then
        .ok { state with
          validatorPreregistrations := validators
          builderPreregistrations := fun _ => ⟨records ++ (stored.map fun request =>
            ({ pubkey := request.pubkey
               withdrawalCredentials := request.withdrawalCredentials
               expiryEpoch := getCurrentEpoch state + preset.PREREGISTRATION_EXPIRY_EPOCHS } :
              BuilderPreregistration)).toArray⟩ }
      else .error (.accessor (.arith .overflow)) := by
  intro records eligible stored
  let upd : List BuilderPreregistrationRequest → BeaconState preset fork := fun list =>
    { state with
      validatorPreregistrations := validators
      builderPreregistrations := fun _ => ⟨records ++ (list.map fun request =>
        ({ pubkey := request.pubkey
           withdrawalCredentials := request.withdrawalCredentials
           expiryEpoch := getCurrentEpoch state + preset.PREREGISTRATION_EXPIRY_EPOCHS } :
          BuilderPreregistration)).toArray⟩ }
  -- The checks of a request on a stored list.
  have checks : ∀ list (request : BuilderPreregistrationRequest),
      (((upd list).builderPreregistrations pq).data.size <
            preset.PREREGISTRATIONS_LIMIT.toNat ∧
          (∀ record ∈ ((upd list).builderPreregistrations pq).data,
            record.pubkey ≠ request.pubkey) ∧
          findBuilderByPubkey (upd list) (Nat.le_trans (by decide) pq)
            (requestPubkey request.pubkey) = none) ↔
        ((!records.any (·.pubkey == request.pubkey) &&
            (findBuilderByPubkey state (Nat.le_trans (by decide) pq)
              (requestPubkey request.pubkey)).isNone) = true ∧
          list.length < preset.PREREGISTRATIONS_LIMIT.toNat - records.size ∧
          ∀ x ∈ list, x.pubkey ≠ request.pubkey) := by
    intro list request
    simp only [upd, Array.size_append, List.size_toArray, List.length_map, Array.mem_append,
      List.mem_toArray, List.mem_map, Bool.and_eq_true, Bool.not_eq_true', Array.any_eq_false',
      beq_iff_eq, Option.isNone_iff_eq_none]
    constructor
    · rintro ⟨size, fresh, none⟩
      exact ⟨⟨fun record member => fresh record (.inl member), none⟩, by omega,
        fun x member same => fresh _ (.inr ⟨x, member, rfl⟩) same⟩
    · rintro ⟨⟨fresh, none⟩, space, new⟩
      refine ⟨by omega, ?_, none⟩
      rintro record (member | ⟨x, member, rfl⟩)
      · exact fresh record member
      · exact new x member
  rw [← Array.foldlM_toList]
  refine foldlM_firstOfKeys (stored := upd) (key := (·.pubkey)) ?_ ?_ ?_ ?_ requests.toList
  · simp only [upd, List.map_nil, Array.append_empty]
    rfl
  · intro list request kept space new enough
    obtain ⟨size, fresh, none⟩ := (checks list request).mpr ⟨kept, space, new⟩
    refine processBuilderPreregistrationRequest_eq_ok_iff.mpr
      (.inl ⟨size, fresh, none, enough, ?_⟩)
    simp only [upd, List.map_append, List.map_cons, List.map_nil, ← List.push_toArray,
      Array.append_push]
    rfl
  · intro list request kept space new enough
    obtain ⟨size, fresh, none⟩ := (checks list request).mpr ⟨kept, space, new⟩
    exact processBuilderPreregistrationRequest_eq_error_iff.mpr
      ⟨size, fresh, none, Nat.le_of_not_lt enough, rfl⟩
  · intro list request rejected
    exact processBuilderPreregistrationRequest_eq_ok_iff.mpr
      (.inr ⟨fun h => rejected ((checks list request).mp h), rfl⟩)

/-- From PQ, the preregistration requests of a payload, in closed form.

A validator request is eligible when no record, no validator and no pending deposit has its key.

The stored ones are the first eligible request of each key, in order.

The list takes as many as it has room for below `PREREGISTRATIONS_LIMIT`.

A builder request is eligible when no record and no builder has its key.

The same rule picks the stored builder requests.

Each stored record expires `PREREGISTRATION_EXPIRY_EPOCHS` after the current epoch.

The requests fail exactly when some record is stored and that epoch overflows 64 bits. -/
theorem processParentPreregistrations_eq_ok_iff (pq : .pq ≤ fork)
    {state after : BeaconState preset fork} {requests : ExecutionRequests preset fork} :
    processParentPreregistrations state requests = .ok after ↔
      let records := (state.validatorPreregistrations pq).data
      let builderRecords := (state.builderPreregistrations pq).data
      let eligible := (requests.validatorPreregistrations pq).data.toList.filter fun request =>
        !records.any (·.pubkey == request.pubkey) &&
          (findValidatorByPubkey state (requestPubkey request.pubkey)).isNone &&
          !isPendingXmssKey (state.pendingDeposits (Nat.le_trans (by decide) pq)).data
            request.pubkey
      let builderEligible := (requests.builderPreregistrations pq).data.toList.filter
        fun request => !builderRecords.any (·.pubkey == request.pubkey) &&
          (findBuilderByPubkey state (Nat.le_trans (by decide) pq)
            (requestPubkey request.pubkey)).isNone
      let stored := ((eligible.zipIdx.filter fun (request, i) =>
          eligible.findIdx (·.pubkey == request.pubkey) == i).map (·.1)).take
        (preset.PREREGISTRATIONS_LIMIT.toNat - records.size)
      let builderStored := ((builderEligible.zipIdx.filter fun (request, i) =>
          builderEligible.findIdx (·.pubkey == request.pubkey) == i).map (·.1)).take
        (preset.PREREGISTRATIONS_LIMIT.toNat - builderRecords.size)
      let expiry := getCurrentEpoch state + preset.PREREGISTRATION_EXPIRY_EPOCHS
      ((getCurrentEpoch state).toNat + preset.PREREGISTRATION_EXPIRY_EPOCHS.toNat < 2 ^ 64 ∨
          stored = [] ∧ builderStored = []) ∧
        after = { state with
          validatorPreregistrations := fun _ => ⟨records ++ (stored.map fun request =>
            ({ pubkey := request.pubkey
               withdrawalCredentials := request.withdrawalCredentials
               vrfRoot := request.vrfRoot
               expiryEpoch := expiry } : ValidatorPreregistration)).toArray⟩
          builderPreregistrations := fun _ => ⟨builderRecords ++ (builderStored.map fun request =>
            ({ pubkey := request.pubkey
               withdrawalCredentials := request.withdrawalCredentials
               expiryEpoch := expiry } : BuilderPreregistration)).toArray⟩ } := by
  have okBind : ∀ (s : BeaconState preset fork)
      (f : BeaconState preset fork → Except TransitionError (BeaconState preset fork)),
      (Except.ok s >>= f) = f s := fun _ _ => rfl
  simp only [processParentPreregistrations, pq, ↓reduceDIte]
  rw [foldlM_processValidatorPreregistrationRequest pq]
  split
  · rename_i validatorsFit
    rw [okBind, foldlM_processBuilderPreregistrationRequest pq]
    split
    · rename_i buildersFit
      exact ⟨fun h => ⟨validatorsFit.elim .inl fun empty => buildersFit.elim .inl
          fun builderEmpty => .inr ⟨empty, builderEmpty⟩, (Except.ok.inj h).symm⟩,
        fun h => congrArg _ h.2.symm⟩
    · rename_i buildersFail
      exact ⟨fun h => (nomatch h),
        fun h => absurd (h.1.elim .inl fun empty => .inr empty.2) buildersFail⟩
  · rename_i validatorsFail
    exact ⟨fun h => (nomatch h),
      fun h => absurd (h.1.elim .inl fun empty => .inr empty.1) validatorsFail⟩

end EthLib.Consensus
