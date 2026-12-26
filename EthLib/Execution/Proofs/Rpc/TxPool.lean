module

public import EthLib.Execution.Rpc.TxPool
import EthLib.Base.Proofs.List
import EthLib.Execution.Proofs.Rpc.TransactionInfo
import Batteries.Data.List.Lemmas

/-!
# Proofs: the split of a transaction pool, and the lookup by hash with a pool

The pending nonces of a sender run without a gap from the next nonce of its account.

The pool lists one transaction per sender and nonce, and each is pending or queued, never both.

A lookup by hash finds a pool transaction only when no canonical block has one of that hash.
-/

public section

namespace EthLib.Execution.Rpc

open EthLib.Base

/-! ## The run of nonces -/

/-- A nonce lies in the run from `start` exactly when every nonce up to it is in the list.

The run looks at `fuel` nonces at most. -/
private theorem lt_nonceRun_iff {nonces : List Nat} {fuel start n : Nat} (h : start ≤ n) :
    n < start + nonceRun nonces fuel start ↔
      n < start + fuel ∧ ∀ k, start ≤ k → k ≤ n → k ∈ nonces := by
  induction fuel generalizing start with
  | zero => simp [nonceRun]; omega
  | succ fuel ih =>
    by_cases hs : start ∈ nonces
    · simp only [nonceRun, hs, ite_true]
      rcases Nat.eq_or_lt_of_le h with rfl | hlt
      · -- The first nonce of the run is in the list.
        refine ⟨fun _ => ⟨by omega, fun k hk hk' => ?_⟩, fun _ => by omega⟩
        obtain rfl : k = start := by omega
        exact hs
      · -- Past the first nonce, the run from the next nonce decides.
        have := ih (start := start + 1) (by omega)
        constructor
        · intro hn
          obtain ⟨hf, hall⟩ := this.mp (by omega)
          refine ⟨by omega, fun k hk hk' => ?_⟩
          rcases Nat.eq_or_lt_of_le hk with rfl | hk
          · exact hs
          · exact hall k (by omega) hk'
        · rintro ⟨hf, hall⟩
          have := this.mpr ⟨by omega, fun k hk hk' => hall k (by omega) hk'⟩
          omega
    · simp only [nonceRun, hs, ite_false]
      constructor
      · intro hn; omega
      · rintro ⟨-, hall⟩
        exact absurd (hall start (Nat.le_refl _) h) hs

/-- A list of `m` nonces holds at most `m` nonces one after another. -/
private theorem lt_add_length_of_forall_mem {nonces : List Nat} {start n : Nat} (h : start ≤ n)
    (hall : ∀ k, start ≤ k → k ≤ n → k ∈ nonces) : n < start + nonces.length := by
  -- The nonces from `start` to `n` are distinct and all in the list.
  have hsub : List.range' start (n + 1 - start) ⊆ nonces := by
    intro k hk
    rw [List.mem_range'_1] at hk
    exact hall k hk.1 (by omega)
  have := (List.nodup_range' (s := start) (n := n + 1 - start)).length_le_of_subset hsub
  simp only [List.length_range'] at this
  omega

/-- A nonce is a nonce of a sender in the pool exactly when a transaction of the pool has both. -/
private theorem mem_senderNonces {pool : List PoolTransaction} {sender : Address} {k : Nat} :
    k ∈ senderNonces pool sender ↔ ∃ u ∈ pool, u.sender = sender ∧ u.nonce = k := by
  simp [senderNonces, and_assoc]

/-! ## Pending transactions -/

/-- A transaction is pending exactly when its nonce is at least the next nonce of its account.

Its sender must also have a pool transaction at each nonce from that next nonce up to its own. -/
theorem isPending_iff {pool : List PoolTransaction} {nextNonceOf : Address → Nat}
    {t : PoolTransaction} :
    isPending pool nextNonceOf t = true ↔
      nextNonceOf t.sender ≤ t.nonce ∧
        ∀ k, nextNonceOf t.sender ≤ k → k ≤ t.nonce →
          ∃ u ∈ pool, u.sender = t.sender ∧ u.nonce = k := by
  simp only [isPending, pendingRun, Bool.and_eq_true, decide_eq_true_eq]
  -- The run of the nonces of the sender decides.
  constructor
  · rintro ⟨h, hn⟩
    refine ⟨h, fun k hk hk' => mem_senderNonces.mp ?_⟩
    exact ((lt_nonceRun_iff h).mp (of_decide_eq_true hn)).2 k hk hk'
  · rintro ⟨h, hall⟩
    have hall' : ∀ k, nextNonceOf t.sender ≤ k → k ≤ t.nonce → k ∈ senderNonces pool t.sender :=
      fun k hk hk' => mem_senderNonces.mpr (hall k hk hk')
    exact ⟨h, decide_eq_true ((lt_nonceRun_iff h).mpr ⟨lt_add_length_of_forall_mem h hall', hall'⟩)⟩

/-! ## One transaction per sender and nonce -/

/-- The same sender and nonce, read as the same sender and the same nonce. -/
private theorem senderAndNonce_eq_iff {t u : PoolTransaction} :
    t.senderAndNonce = u.senderAndNonce ↔ t.sender = u.sender ∧ t.nonce = u.nonce := by
  simp [PoolTransaction.senderAndNonce]

/-- Each listed transaction is a transaction of the pool. -/
theorem mem_of_mem_keepFirst {pool : List PoolTransaction} {t : PoolTransaction}
    (h : t ∈ keepFirst pool) : t ∈ pool :=
  (List.eraseDupsBy_sublist (l := pool)).subset h

/-- Each transaction of the pool has a listed transaction with its sender and its nonce. -/
theorem exists_mem_keepFirst {pool : List PoolTransaction} {u : PoolTransaction} (h : u ∈ pool) :
    ∃ t ∈ keepFirst pool, t.sender = u.sender ∧ t.nonce = u.nonce := by
  -- The senders and nonces of the listed transactions are those of the pool.
  have : u.senderAndNonce ∈ (pool.map (·.senderAndNonce)).eraseDups :=
    List.mem_eraseDups.mpr (List.mem_map_of_mem h)
  rw [← map_eraseDupsBy] at this
  obtain ⟨t, ht, hk⟩ := List.mem_map.mp this
  exact ⟨t, ht, senderAndNonce_eq_iff.mp hk⟩

/-- No two listed transactions have the same sender and the same nonce. -/
theorem pairwise_keepFirst (pool : List PoolTransaction) :
    (keepFirst pool).Pairwise fun t u => ¬(t.sender = u.sender ∧ t.nonce = u.nonce) := by
  -- The senders and nonces of the listed transactions come once each.
  have := List.nodup_eraseDups (l := pool.map (·.senderAndNonce))
  rw [← map_eraseDupsBy] at this
  exact (List.pairwise_map.mp this).imp fun hne he => hne (senderAndNonce_eq_iff.mpr he)

/-- A listed transaction comes first in the pool among those with its sender and its nonce. -/
theorem exists_eq_append_of_mem_keepFirst {pool : List PoolTransaction} {t : PoolTransaction}
    (h : t ∈ keepFirst pool) :
    ∃ front back, pool = front ++ t :: back ∧
      ∀ u ∈ front, ¬(u.sender = t.sender ∧ u.nonce = t.nonce) := by
  obtain ⟨front, back, rfl, hfront⟩ := eq_append_cons_of_mem_eraseDupsBy _ _ h
  exact ⟨front, back, rfl, fun u hu he => hfront u hu (senderAndNonce_eq_iff.mpr he)⟩

/-! ## The split -/

/-- A listed transaction is pending or queued, never both, from the next nonce of its account. -/
theorem mem_pending_iff_not_mem_queued {pool : List PoolTransaction} {nextNonceOf : Address → Nat}
    {t : PoolTransaction} (h : t ∈ keepFirst pool) (hn : nextNonceOf t.sender ≤ t.nonce) :
    t ∈ (poolSplit pool nextNonceOf).pending ↔ t ∉ (poolSplit pool nextNonceOf).queued := by
  simp [poolSplit, List.mem_filter, isQueued, h, hn]

/-- A transaction is queued exactly when it is listed and its sender misses a nonce in the pool.

That nonce lies between the next nonce of the account and the nonce of the transaction. -/
theorem mem_queued_iff {pool : List PoolTransaction} {nextNonceOf : Address → Nat}
    {t : PoolTransaction} :
    t ∈ (poolSplit pool nextNonceOf).queued ↔
      t ∈ keepFirst pool ∧ nextNonceOf t.sender ≤ t.nonce ∧
        ∃ k, nextNonceOf t.sender ≤ k ∧ k ≤ t.nonce ∧
          ∀ u ∈ pool, u.sender = t.sender → u.nonce ≠ k := by
  simp only [poolSplit, List.mem_filter, isQueued, Bool.and_eq_true, decide_eq_true_eq,
    Bool.not_eq_true', ← Bool.not_eq_true, isPending_iff]
  constructor
  · rintro ⟨hm, hn, hp⟩
    -- Without a transaction at every nonce, some nonce in the range is missing.
    refine ⟨hm, hn, Classical.byContradiction fun hc => hp ⟨hn, fun k hk hk' => ?_⟩⟩
    exact Classical.byContradiction fun hu =>
      hc ⟨k, hk, hk', fun u hu' hs hnk => hu ⟨u, hu', hs, hnk⟩⟩
  · rintro ⟨hm, hn, k, hk, hk', hmiss⟩
    refine ⟨hm, hn, fun ⟨_, hall⟩ => ?_⟩
    obtain ⟨u, hu, hus, hun⟩ := hall k hk hk'
    exact hmiss u hu hus hun

/-- A transaction below the next nonce of its account is neither pending nor queued. -/
theorem not_mem_split_of_lt {pool : List PoolTransaction} {nextNonceOf : Address → Nat}
    {t : PoolTransaction} (h : t.nonce < nextNonceOf t.sender) :
    t ∉ (poolSplit pool nextNonceOf).pending ∧ t ∉ (poolSplit pool nextNonceOf).queued := by
  simp [poolSplit, List.mem_filter, isPending, isQueued, Nat.not_le.mpr h]

/-- The pending nonces of a sender have no gap: they run from the next nonce of the account.

Below a pending transaction, each nonce down to that next nonce also has a pending transaction. -/
theorem exists_pending_of_le {pool : List PoolTransaction} {nextNonceOf : Address → Nat}
    {t : PoolTransaction} (ht : t ∈ (poolSplit pool nextNonceOf).pending) {k : Nat}
    (hk : nextNonceOf t.sender ≤ k) (hk' : k ≤ t.nonce) :
    ∃ u ∈ (poolSplit pool nextNonceOf).pending, u.sender = t.sender ∧ u.nonce = k := by
  obtain ⟨-, hp⟩ := List.mem_filter.mp ht
  obtain ⟨-, hall⟩ := isPending_iff.mp hp
  -- The pool holds a transaction of the sender with nonce `k`, and one of them is listed.
  obtain ⟨w, hw, hws, hwn⟩ := hall k hk hk'
  obtain ⟨u, hu, hus, hun⟩ := exists_mem_keepFirst hw
  refine ⟨u, List.mem_filter.mpr ⟨hu, isPending_iff.mpr ⟨?_, fun j hj hj' => ?_⟩⟩, ?_, ?_⟩
  · rw [hus, hws, hun, hwn]; exact hk
  · rw [hus, hws] at hj ⊢
    exact hall j hj (by omega)
  · rw [hus, hws]
  · rw [hun, hwn]

/-! ## The lookup by hash -/

namespace ChainView

open EthLib.Execution.Transactions (transactionHash)

variable {v : ChainView} {pool : List PoolTransaction} {hash : Hash32}

/-- With a pool, a lookup by hash finds a transaction in a block exactly when it does without one.

So the pool never hides the block that includes a transaction. -/
theorem transactionByHashWithPool_eq_included_iff {info : TransactionInfo} :
    v.transactionByHashWithPool pool hash = .ok (some (.included info)) ↔
      v.transactionByHash hash = .ok (some info) := by
  unfold transactionByHashWithPool
  rcases v.transactionByHash hash with _ | _ | _ <;>
    simp [bind, Except.bind, pure, Except.pure]

/-- With a pool, a lookup by hash finds a pool transaction exactly in one case.

No canonical block has a transaction of that hash, and it is the first of the pool with it. -/
theorem transactionByHashWithPool_eq_pooled_iff {t : PoolTransaction} :
    v.transactionByHashWithPool pool hash = .ok (some (.pooled t)) ↔
      (∀ r ∈ v.canonical, ∀ tx ∈ r.block.transactions, transactionHash tx ≠ .ok hash) ∧
        t.hash = hash ∧ ∃ front back, pool = front ++ t :: back ∧ ∀ u ∈ front, u.hash ≠ hash := by
  rw [← transactionByHash_eq_none_iff]
  unfold transactionByHashWithPool
  rcases v.transactionByHash hash with _ | _ | _ <;>
    simp [bind, Except.bind, pure, Except.pure, List.find?_eq_some_iff_append]

/-- With a pool, a lookup by hash finds nothing exactly when nothing has that hash.

No transaction of a canonical block has it, and no transaction of the pool has it. -/
theorem transactionByHashWithPool_eq_none_iff :
    v.transactionByHashWithPool pool hash = .ok none ↔
      (∀ r ∈ v.canonical, ∀ tx ∈ r.block.transactions, transactionHash tx ≠ .ok hash) ∧
        ∀ t ∈ pool, t.hash ≠ hash := by
  rw [← transactionByHash_eq_none_iff]
  unfold transactionByHashWithPool
  rcases v.transactionByHash hash with _ | _ | _ <;>
    simp [bind, Except.bind, pure, Except.pure]

/-- With a pool, a lookup by hash fails exactly when the lookup in the canonical blocks fails. -/
theorem transactionByHashWithPool_eq_error_iff {e : Serialization.JsonRpc.RpcError} :
    v.transactionByHashWithPool pool hash = .error e ↔ v.transactionByHash hash = .error e := by
  unfold transactionByHashWithPool
  rcases v.transactionByHash hash with _ | _ | _ <;>
    simp [bind, Except.bind, pure, Except.pure]

end ChainView

end EthLib.Execution.Rpc
