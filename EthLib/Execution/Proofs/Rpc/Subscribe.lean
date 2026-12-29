module

public import EthLib.Execution.Rpc.Subscribe
public import EthLib.Execution.Proofs.Rpc.FilterChanges
import EthLib.Serialization.Proofs.JsonRpc

/-!
# Proofs: subscriptions between two chain views

The logs that a subscription pushes are exactly the log changes of its filter.

Between a view and itself, with the same arrivals, no subscription pushes anything.

A cancel answers true exactly when the subscription was active.

After a cancel, nothing is sent under its identifier.

Every answer keeps the identifiers fresh, so a new subscription never takes an active identifier.
-/

public section

namespace EthLib.Execution.Rpc

open EthLib.Base (Hash32)
open EthLib.Serialization.JsonRpc (RpcError quantityJson quantityJson_inj toList_mkObj)

/-- A receipts filter whose transaction hashes have the value `null` does not read. -/
theorem receiptsFilterOfJson_isOk_of_null {j : Lean.Json} {fs : List (String × Lean.Json)}
    -- The value is an object with the members `fs`.
    (hfs : Serialization.JsonRpc.members "transaction receipts filter" j = .ok fs)
    -- The object gives the transaction hashes the value `null`.
    (hnull : fs.lookup "transactionHashes" = some .null) :
    -- No filter reads from it.
    (receiptsFilterOfJson j).isOk = false := by
  unfold receiptsFilterOfJson
  rw [hfs]
  cases Serialization.JsonRpc.onlyKeys "transaction receipts filter" ["transactionHashes"] j <;>
    simp [hnull, Except.isOk, Except.toBool, bind, Except.bind, Serialization.JsonRpc.array,
      Serialization.JsonRpc.reject, throw, throwThe, MonadExceptOf.throw, Functor.map, Except.map]

/-- The logs that a subscription pushes are the log changes of its filter, in the same order. -/
theorem SubscriptionKind.notifications_logs_eq_ok_iff {f : Filter} {old new : ChainView}
    {oldArrivals newArrivals : List PoolTransaction} {out : List Lean.Json} :
    (SubscriptionKind.logs f).notifications old new oldArrivals newArrivals = .ok out ↔
      ∃ cs, f.changes old new = .ok cs ∧ out = cs.map fun c => logInfoJson c.removed c.log := by
  simp only [SubscriptionKind.notifications]
  cases f.changes old new with
  | error e => simp [Functor.map, Except.map]
  | ok cs =>
    simp only [Functor.map, Except.map, Except.ok.injEq]
    exact ⟨fun h => ⟨cs, rfl, h.symm⟩, fun ⟨_, hc, h⟩ => by cases hc; exact h.symm⟩

/-- The transactions that a subscription sees enter are those appended to the arrivals. -/
theorem freshTransactions_append (old added : List PoolTransaction) :
    freshTransactions old (old ++ added) = added := by
  simp [freshTransactions]

/-- No transaction arrives between a list of arrivals and itself. -/
theorem freshTransactions_self (arrivals : List PoolTransaction) :
    freshTransactions arrivals arrivals = [] := by
  simpa using freshTransactions_append arrivals []

/-- Between a view and itself, with the same arrivals, a subscription of any kind pushes nothing. -/
theorem SubscriptionKind.notifications_self (k : SubscriptionKind) (v : ChainView)
    (arrivals : List PoolTransaction) :
    k.notifications v v arrivals arrivals = .ok [] := by
  cases k with
  | newHeads => simp [SubscriptionKind.notifications, ChainView.enteredBlocks_self]
  | logs f =>
    simp [SubscriptionKind.notifications, Filter.changes_self, Functor.map, Except.map]
  | newPendingTransactions full =>
    simp [SubscriptionKind.notifications, freshTransactions_self]
  | transactionReceipts hashes =>
    simp [SubscriptionKind.notifications, ChainView.enteredBlocks_self]
    rfl

/-- Between a view and itself, with the same arrivals, a table of subscriptions pushes nothing. -/
theorem SubscriptionTable.notifications_self (s : SubscriptionTable) (v : ChainView)
    (arrivals : List PoolTransaction) : s.notifications v v arrivals arrivals = .ok [] := by
  unfold SubscriptionTable.notifications
  -- Each subscription gives no notification.
  have hEach : ∀ l : List (Nat × SubscriptionKind),
      l.mapM (fun (p : Nat × SubscriptionKind) => do
        return (← p.2.notifications v v arrivals arrivals).map (subscriptionNotification p.1)) =
        .ok (l.map fun _ => []) := by
    intro l
    induction l with
    | nil => rfl
    | cons p rest ih =>
      rw [List.mapM_cons, ih, SubscriptionKind.notifications_self]
      rfl
  rw [hEach]
  simp [Functor.map, Except.map]

namespace SubscriptionTable

/-- Every active identifier is below the next one. -/
def Fresh (s : SubscriptionTable) : Prop :=
  ∀ p ∈ s.active, p.1 < s.nextId

/-- The empty table is fresh. -/
theorem fresh_empty : ({} : SubscriptionTable).Fresh := by
  simp [Fresh]

/-- A subscription keeps the identifiers fresh. -/
theorem subscribe_fresh {s : SubscriptionTable} (hs : s.Fresh) (k : SubscriptionKind) :
    (s.subscribe k).2.Fresh := by
  intro p hp
  simp only [subscribe, List.mem_cons] at hp ⊢
  rcases hp with rfl | hp
  · exact Nat.lt_succ_self _
  · exact Nat.lt_succ_of_lt (hs p hp)

/-- In a fresh table, the identifier of a new subscription named no subscription before. -/
theorem find_subscribe_eq_none {s : SubscriptionTable} (hs : s.Fresh) (k : SubscriptionKind) :
    s.find (s.subscribe k).1 = none := by
  simp only [find, subscribe, List.lookup_eq_none_iff]
  intro p hp
  simpa using Nat.ne_of_gt (hs p hp)

/-- A new subscription is found under the identifier that it returns. -/
theorem find_subscribe (s : SubscriptionTable) (k : SubscriptionKind) :
    (s.subscribe k).2.find (s.subscribe k).1 = some k := by
  simp [find, subscribe]

/-- A new subscription takes the next identifier, and the next identifier rises by one. -/
theorem subscribe_nextId (s : SubscriptionTable) (k : SubscriptionKind) :
    (s.subscribe k).1 = s.nextId ∧ (s.subscribe k).2.nextId = s.nextId + 1 :=
  ⟨rfl, rfl⟩

/-- A cancel answers true exactly when the table holds a subscription with that identifier. -/
theorem unsubscribe_fst_iff (s : SubscriptionTable) (id : Nat) :
    (s.unsubscribe id).1 = true ↔ ∃ k, (id, k) ∈ s.active := by
  simp only [unsubscribe, find]
  induction s.active with
  | nil => simp
  | cons p rest ih =>
    obtain ⟨i, k⟩ := p
    by_cases hi : id = i
    · subst hi
      simp [List.lookup]
    · have : (id == i) = false := by simpa using hi
      simp only [List.lookup, this, ih, List.mem_cons, Prod.mk.injEq]
      exact ⟨fun ⟨k', hk⟩ => ⟨k', .inr hk⟩, fun ⟨k', hk⟩ => hk.elim (fun h => absurd h.1 hi)
        fun hk => ⟨k', hk⟩⟩

/-- After a cancel, no subscription has that identifier. -/
theorem find_unsubscribe (s : SubscriptionTable) (id : Nat) :
    (s.unsubscribe id).2.find id = none :=
  List.lookup_filter_bne_self s.active id

/-- A cancel leaves the subscriptions of the other identifiers as they were. -/
theorem find_unsubscribe_of_ne (s : SubscriptionTable) {id id' : Nat} (hne : id' ≠ id) :
    (s.unsubscribe id).2.find id' = s.find id' :=
  List.lookup_filter_bne_of_ne s.active hne

/-- A cancel keeps the identifiers fresh. -/
theorem unsubscribe_fresh {s : SubscriptionTable} (hs : s.Fresh) (id : Nat) :
    (s.unsubscribe id).2.Fresh :=
  fun p hp => hs p (List.mem_filter.mp hp).1

/-- `eth_subscribe` with a kind that reads subscribes it, and answers its identifier. -/
theorem dispatch_subscribe {s : SubscriptionTable} {params : List Lean.Json}
    {k : SubscriptionKind} (h : subscriptionKind params = .ok k) :
    s.dispatch "eth_subscribe" params =
      some (.ok (quantityJson (s.subscribe k).1), (s.subscribe k).2) := by
  simp [dispatch, h, subscribe]

/-- `eth_unsubscribe` with an identifier that reads cancels it, and says whether it was active. -/
theorem dispatch_unsubscribe {s : SubscriptionTable} {params : List Lean.Json} {id : Nat}
    (h : readId params = .ok id) :
    s.dispatch "eth_unsubscribe" params =
      some (.ok (.bool (s.unsubscribe id).1), (s.unsubscribe id).2) := by
  simp [dispatch, h, unsubscribe]

/-- A subscription method that fails leaves the table as it was. -/
theorem dispatch_eq_of_error {s s' : SubscriptionTable} {method : String}
    {params : List Lean.Json} {e : RpcError}
    (h : s.dispatch method params = some (.error e, s')) : s' = s := by
  unfold dispatch at h
  split at h
  · split at h <;> simp_all
  · split at h <;> simp_all
  · simp at h

/-- A subscription method keeps the identifiers fresh. -/
theorem dispatch_fresh {s s' : SubscriptionTable} (hs : s.Fresh) {method : String}
    {params : List Lean.Json} {result : Except RpcError Lean.Json}
    (h : s.dispatch method params = some (result, s')) : s'.Fresh := by
  unfold dispatch at h
  split at h
  · split at h <;> obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    · exact subscribe_fresh hs _
    · exact hs
  · split at h <;> obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    · exact unsubscribe_fresh hs _
    · exact hs
  · simp at h

/-- Every answer of a node with subscriptions keeps their identifiers fresh. -/
theorem answer_fresh {s : SubscriptionTable} (hs : s.Fresh) (v : ChainView) (r : Request) :
    (s.answer v r).2.Fresh := by
  unfold answer
  cases hd : s.dispatch r.method r.params with
  | none => exact hs
  | some p => exact dispatch_fresh hs hd

/-- A node with subscriptions keeps their identifiers fresh over a request or a batch. -/
theorem serve_fresh {s : SubscriptionTable} (hs : s.Fresh) (v : ChainView)
    (request : Except String Lean.Json) : (s.serve v request).2.Fresh :=
  ChainView.serveWith_preserves (P := Fresh) (fun r _ hs => answer_fresh hs v r) request hs

/-- Two notifications are equal only under the same identifier. -/
private theorem subscriptionNotification_inj {i i' : Nat} {r r' : Lean.Json}
    (h : subscriptionNotification i r = subscriptionNotification i' r') : i = i' := by
  unfold subscriptionNotification at h
  -- The object holds the parameters under their name, so both parameter objects are equal.
  obtain ⟨kvs, ho, -, hm, -⟩ := toList_mkObj (pairs := [("jsonrpc", ("2.0" : Lean.Json)),
    ("method", ("eth_subscription" : Lean.Json)),
    ("params", Lean.Json.mkObj [("subscription", quantityJson i), ("result", r)])]) (by simp)
  obtain ⟨kvs', ho', -, hm', -⟩ := toList_mkObj (pairs := [("jsonrpc", ("2.0" : Lean.Json)),
    ("method", ("eth_subscription" : Lean.Json)),
    ("params", Lean.Json.mkObj [("subscription", quantityJson i'), ("result", r')])]) (by simp)
  rw [ho, ho'] at h
  cases h
  have hp := (hm' _).mp ((hm _).mpr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    List.mem_cons_self)))
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil] at hp
  have hpe : Lean.Json.mkObj [("subscription", quantityJson i), ("result", r)] =
      Lean.Json.mkObj [("subscription", quantityJson i'), ("result", r')] := by
    rcases hp with ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, h⟩ | h
    · exact absurd h (by decide)
    · exact absurd h (by decide)
    · exact h
    · simp at h
  -- The parameters hold the identifier under its name, and its encoding is injective.
  obtain ⟨kvs2, ho2, -, hm2, -⟩ := toList_mkObj (pairs := [("subscription", quantityJson i),
    ("result", r)]) (by simp)
  obtain ⟨kvs2', ho2', -, hm2', -⟩ := toList_mkObj (pairs := [("subscription", quantityJson i'),
    ("result", r')]) (by simp)
  rw [ho2, ho2'] at hpe
  cases hpe
  have hq := (hm2' _).mp ((hm2 _).mpr List.mem_cons_self)
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil] at hq
  rcases hq with ⟨-, h⟩ | ⟨h, -⟩ | h
  · exact quantityJson_inj.mp h
  · exact absurd h (by decide)
  · simp at h

/-- Each notification of the table is one an active subscription gives, under its identifier. -/
theorem mem_notifications {s : SubscriptionTable} {old new : ChainView}
    {oldArrivals newArrivals : List PoolTransaction} {out : List Lean.Json}
    (h : s.notifications old new oldArrivals newArrivals = .ok out) {j : Lean.Json}
    (hj : j ∈ out) :
    ∃ p ∈ s.active, ∃ rs, p.2.notifications old new oldArrivals newArrivals = .ok rs ∧
      ∃ r ∈ rs, j = subscriptionNotification p.1 r := by
  unfold notifications at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  split at h
  · cases h
  · rename_i each hm
    cases h
    -- The notification sits in the list of one subscription.
    obtain ⟨l, hl, hjl⟩ := List.mem_flatten.mp hj
    obtain ⟨p, hp, hf⟩ := EthLib.Base.mapM_ok_mem hm l hl
    split at hf
    · cases hf
    · rename_i rs hrs
      cases hf
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hjl
      exact ⟨p, List.mem_reverse.mp hp, rs, hrs, r, hr, rfl⟩

/-- After a cancel, the table sends no notification under the cancelled identifier. -/
theorem notifications_unsubscribe {s : SubscriptionTable} {id : Nat} {old new : ChainView}
    {oldArrivals newArrivals : List PoolTransaction} {out : List Lean.Json}
    (h : (s.unsubscribe id).2.notifications old new oldArrivals newArrivals = .ok out)
    {j : Lean.Json} (hj : j ∈ out) (r : Lean.Json) : j ≠ subscriptionNotification id r := by
  obtain ⟨p, hp, -, -, r', -, rfl⟩ := mem_notifications h hj
  have hne : p.1 ≠ id := by simpa using (List.mem_filter.mp hp).2
  exact fun he => hne (subscriptionNotification_inj he)

/-- A subscription method never lowers the next identifier. -/
theorem dispatch_nextId_le {s s' : SubscriptionTable} {method : String}
    {params : List Lean.Json} {result : Except RpcError Lean.Json}
    (h : s.dispatch method params = some (result, s')) : s.nextId ≤ s'.nextId := by
  unfold dispatch at h
  split at h
  · split at h <;> obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    · exact Nat.le_succ _
    · exact Nat.le_refl _
  · split at h <;> obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj h) <;> exact Nat.le_refl _
  · simp at h

/-- Another method is answered by the chain view, and leaves the table as it was. -/
theorem answer_of_dispatch_eq_none {s : SubscriptionTable} {v : ChainView} {r : Request}
    (h : s.dispatch r.method r.params = none) :
    s.answer v r = ({ id := r.id, outcome := v.dispatchMethod r.method r.params }, s) := by
  simp [answer, h]

/-- Every answer of a node with subscriptions keeps or raises the next identifier. -/
theorem answer_nextId_le (s : SubscriptionTable) (v : ChainView) (r : Request) :
    s.nextId ≤ (s.answer v r).2.nextId := by
  unfold answer
  cases hd : s.dispatch r.method r.params with
  | none => exact Nat.le_refl _
  | some p => exact dispatch_nextId_le hd

/-- A node with subscriptions never lowers the next identifier. -/
theorem serve_nextId_le (s : SubscriptionTable) (v : ChainView)
    (request : Except String Lean.Json) : s.nextId ≤ (s.serve v request).2.nextId :=
  ChainView.serveWith_preserves (P := fun t : SubscriptionTable => s.nextId ≤ t.nextId)
    (fun r t ht => Nat.le_trans ht (answer_nextId_le t v r)) request (Nat.le_refl _)

end SubscriptionTable

end EthLib.Execution.Rpc
