module

import EthLib.Execution.Proofs.Rpc.TxPool
public import EthLib.Execution.Rpc.TxPool
import EthLib.Base.Proofs.Json.Object
import Batteries.Data.List.Lemmas
import EthLib.Execution.Proofs.Rpc.Request
import EthLib.Serialization.Proofs.JsonRpc

/-!
# Proofs: the txpool answers across a change of the head

The `txpool_content` answer determines the split of the pool into pending and queued.

The split determines the answer of every txpool method.

A new next nonce of a sender changes the split exactly when it crosses a pooled nonce.

Here a pooled nonce is crossed when it lies between the old and the new next nonce, both included.

Source: [`pool.yaml`][pool] at commit `074c220` of execution-apis.

[pool]: https://github.com/ethereum/execution-apis/blob/074c220c6a19b89f5c75642c23a44e036c35a60c/src/txpool/pool.yaml
-/

public section

open Lean (Json)
open EthLib.Base
open EthLib.Execution.Rpc
open EthLib.Serialization.JsonRpc

namespace EthLib.Execution.Rpc

/-! ## Reading the keys of a content reply -/

private theorem sender_key_inj {a b : Address} (h : hexString a.toList = hexString b.toList) :
    a = b := by
  have ha := fixedBytes_hexString "address" 20 a true
  rw [h, fixedBytes_hexString] at ha
  exact (Except.ok.inj ha).symm

private theorem nonce_key_inj {n m : Nat} (h : toString n = toString m) : n = m := by
  have read := congrArg (fun s : String => Nat.ofDigitChars 10 s.toList 0) h
  simpa only [Nat.toString_eq_repr, Nat.toList_repr, Nat.ofDigitChars_ten_toDigits] using read

private theorem name_of_read {pairs : List (String × Json)} {name : String} {value : Json}
    (h : (Json.mkObj pairs).getObjVal? name = .ok value) : name ∈ pairs.map Prod.fst := by
  apply Classical.byContradiction
  intro absent
  rw [EthLib.Base.Json.getObjVal?_mkObj_of_not_mem absent] at h
  contradiction

private theorem read_sender {xs : List PoolTransaction} {a : Address}
    (ha : a ∈ xs.map (·.sender)) :
    (byAddressJson xs).getObjVal? (hexString a.toList) =
      .ok (byNonceJson (xs.filter (·.sender == a))) := by
  apply EthLib.Base.Json.getObjVal?_mkObj
  · apply List.pairwise_map.mpr
    exact (List.nodup_eraseDups).imp fun h e => h (sender_key_inj e)
  · exact List.mem_map.mpr ⟨a, List.mem_eraseDups.mpr ha, rfl⟩

private theorem same_sender_map {xs ys : List PoolTransaction} {a : Address}
    (same : byAddressJson xs = byAddressJson ys) (ha : a ∈ xs.map (·.sender)) :
    byNonceJson (xs.filter (·.sender == a)) = byNonceJson (ys.filter (·.sender == a)) := by
  have found := read_sender ha
  rw [same] at found
  have key := name_of_read found
  simp only [List.map_map, Function.comp_def, List.mem_map, List.mem_eraseDups] at key
  obtain ⟨b, hb, he⟩ := key
  have eq : b = a := sender_key_inj he
  subst b
  rw [read_sender (xs := ys) (a := a) (List.mem_map.mpr hb)] at found
  exact (Except.ok.inj found).symm

/-- Equal content maps hold, for each transaction of the first, one with its sender and nonce. -/
private theorem key_of_same_map {xs ys : List PoolTransaction}
    (distinct : xs.Pairwise fun t u => ¬(t.sender = u.sender ∧ t.nonce = u.nonce))
    (same : byAddressJson xs = byAddressJson ys) {t : PoolTransaction} (ht : t ∈ xs) :
    ∃ u ∈ ys, u.sender = t.sender ∧ u.nonce = t.nonce := by
  have other := same_sender_map same (List.mem_map_of_mem ht)
  have found : (byNonceJson (xs.filter (·.sender == t.sender))).getObjVal? (toString t.nonce) =
      .ok (pendingTransactionJson t) := by
    apply EthLib.Base.Json.getObjVal?_mkObj
    · apply List.pairwise_map.mpr
      apply (distinct.filter _).imp_of_mem
      intro x y hx hy different eq
      have h1 := beq_iff_eq.mp (List.mem_filter.mp hx).2
      have h2 := beq_iff_eq.mp (List.mem_filter.mp hy).2
      exact different ⟨h1.trans h2.symm, nonce_key_inj eq⟩
    · exact List.mem_map.mpr ⟨t, List.mem_filter.mpr ⟨ht, by simp⟩, rfl⟩
  rw [other] at found
  have key := name_of_read found
  simp only [List.map_map, Function.comp_def, List.mem_map, List.mem_filter, beq_iff_eq] at key
  obtain ⟨u, ⟨hu, hs⟩, hn⟩ := key
  exact ⟨u, hu, hs, nonce_key_inj hn⟩

private theorem read_content (s : PoolSplit) :
    (poolContentJson s).getObjVal? "pending" = .ok (byAddressJson s.pending) ∧
    (poolContentJson s).getObjVal? "queued" = .ok (byAddressJson s.queued) := by
  constructor <;> apply EthLib.Base.Json.getObjVal?_mkObj <;> simp

private theorem content_maps {s t : PoolSplit} (h : poolContentJson s = poolContentJson t) :
    byAddressJson s.pending = byAddressJson t.pending ∧
    byAddressJson s.queued = byAddressJson t.queued := by
  obtain ⟨hp, hq⟩ := read_content s
  rw [h, (read_content t).1] at hp
  rw [h, (read_content t).2] at hq
  exact ⟨(Except.ok.inj hp).symm, (Except.ok.inj hq).symm⟩

/-! ## Which changes of the next nonce are visible -/

/-- A live key in the first split cannot lie below the other next nonce. -/
private theorem live_le {pool : List PoolTransaction} {f g : Address → Nat}
    (same : poolContentJson (poolSplit pool f) = poolContentJson (poolSplit pool g))
    {t : PoolTransaction} (ht : t ∈ pool) (hf : f t.sender ≤ t.nonce) :
    g t.sender ≤ t.nonce := by
  obtain ⟨u, hu, hs, hn⟩ := exists_mem_keepFirst ht
  obtain ⟨hp, hq⟩ := content_maps same
  have live : f u.sender ≤ u.nonce := by rw [hs, hn]; exact hf
  by_cases pending : u ∈ (poolSplit pool f).pending
  · obtain ⟨w, hw, hw1, hw2⟩ :=
      key_of_same_map ((pairwise_keepFirst pool).filter _) hp pending
    have bound := (isPending_iff.mp (List.mem_filter.mp hw).2).1
    rwa [hw1, hw2, hs, hn] at bound
  · have queued : u ∈ (poolSplit pool f).queued :=
      Classical.byContradiction fun h => pending ((mem_pending_iff_not_mem_queued hu live).mpr h)
    obtain ⟨w, hw, hw1, hw2⟩ :=
      key_of_same_map ((pairwise_keepFirst pool).filter _) hq queued
    have bound := (mem_queued_iff.mp hw).2.1
    rwa [hw1, hw2, hs, hn] at bound

/-- A key at the next nonce is pending and witnesses the start of the run in both views. -/
private theorem start_eq {pool : List PoolTransaction} {f g : Address → Nat}
    (same : poolContentJson (poolSplit pool f) = poolContentJson (poolSplit pool g))
    {t : PoolTransaction} (ht : t ∈ pool) (hf : f t.sender = t.nonce) :
    g t.sender = t.nonce := by
  obtain ⟨u, hu, hs, hn⟩ := exists_mem_keepFirst ht
  have start : f u.sender = u.nonce := by rw [hs, hn, hf]
  have pending : u ∈ (poolSplit pool f).pending := by
    refine List.mem_filter.mpr ⟨hu, isPending_iff.mpr ⟨Nat.le_of_eq start, ?_⟩⟩
    intro k h1 h2
    exact ⟨u, mem_of_mem_keepFirst hu, rfl, by omega⟩
  obtain ⟨w, hw, hw1, hw2⟩ :=
    key_of_same_map ((pairwise_keepFirst pool).filter _) (content_maps same).1 pending
  obtain ⟨le, run⟩ := isPending_iff.mp (List.mem_filter.mp hw).2
  obtain ⟨z, hz, hzs, hzn⟩ := run _ (Nat.le_refl _) le
  have gl : g z.sender ≤ z.nonce := by rw [hzs, hzn]; exact Nat.le_refl _
  have bound := live_le same.symm hz gl
  rw [hzs, hzn, hw1, hs, hf] at bound
  rw [hw1, hw2, hs, hn] at le
  exact Nat.le_antisymm le bound

private def Outside (pool : List PoolTransaction) (f g : Address → Nat) : Prop :=
  ∀ t ∈ pool, f t.sender = g t.sender ∨
    t.nonce < min (f t.sender) (g t.sender) ∨ max (f t.sender) (g t.sender) < t.nonce

private theorem outside_of_content {pool : List PoolTransaction} {f g : Address → Nat}
    (same : poolContentJson (poolSplit pool f) = poolContentJson (poolSplit pool g)) :
    Outside pool f g := by
  intro t ht
  have h1 := live_le same ht
  have h2 := live_le same.symm ht
  have h3 := start_eq same ht
  have h4 := start_eq same.symm ht
  omega

/-- When both endpoints are absent, neither can start a pending run. -/
private theorem split_of_outside {pool : List PoolTransaction} {f g : Address → Nat}
    (h : Outside pool f g) : poolSplit pool f = poolSplit pool g := by
  have same : ∀ t ∈ keepFirst pool, isPending pool f t = isPending pool g t ∧
      isQueued pool f t = isQueued pool g t := by
    intro t ht
    by_cases he : f t.sender = g t.sender
    · simp only [isQueued, isPending, he, and_self]
    · have absent : ∀ k : Address → Nat,
          k t.sender = f t.sender ∨ k t.sender = g t.sender → isPending pool k t ≠ true := by
        intro k endpoint ready
        obtain ⟨le, run⟩ := isPending_iff.mp ready
        obtain ⟨u, hu, hs, hn⟩ := run _ (Nat.le_refl _) le
        have stop := h u hu
        rw [hs, hn] at stop
        omega
      have left := absent f (Or.inl rfl)
      have right := absent g (Or.inr rfl)
      have stop := h t (mem_of_mem_keepFirst ht)
      have bound : (f t.sender ≤ t.nonce) = (g t.sender ≤ t.nonce) := propext (by omega)
      simp [isQueued, left, right, bound]
  unfold poolSplit
  rw [List.filter_congr (fun t ht => (same t ht).1),
    List.filter_congr (fun t ht => (same t ht).2)]

/-! ## Comparing the actual JSON responses -/

private theorem serve_single (v : ChainView) (pool : List PoolTransaction) (r : Request) :
    v.servePool pool (.ok (requestJson r)) = some (responseJson (v.answerPool pool r)) := by
  have read := request_requestJson r
  obtain ⟨kvs, obj, _, _, hid, _⟩ := request_eq_ok_iff.mp read
  rw [obj] at read ⊢
  have hn : ChainView.isNotification (.obj kvs) = false := by
    simp [ChainView.isNotification, hid]
  delta ChainView.servePool ChainView.serveWith
  dsimp only
  unfold ChainView.answerJsonWith
  rw [hn, ite_eq_right (by decide), read]
  rfl

/-- Two views that split the pool alike give the same answer to every txpool method. -/
theorem servePool_eq_of_poolSplitAtHead_eq {v w : ChainView} {pool : List PoolTransaction}
    -- The two views split the pool alike.
    (same : v.poolSplitAtHead pool = w.poolSplitAtHead pool) {r : Request}
    -- The request calls one of the three txpool methods.
    (hm : r.method ∈ ["txpool_content", "txpool_status", "txpool_contentFrom"]) :
    v.servePool pool (.ok (requestJson r)) = w.servePool pool (.ok (requestJson r)) := by
  rw [serve_single, serve_single]
  have answer : v.answerPool pool r = w.answerPool pool r := by
    obtain ⟨i, method, ps⟩ := r
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl
    · exact congrArg (fun s =>
        Response.mk i (ChainView.noParams ps .null *> pure (poolContentJson s))) same
    · exact congrArg (fun s =>
        Response.mk i (ChainView.noParams ps .null *> pure (poolStatusJson s))) same
    · exact congrArg (fun s => Response.mk i (ChainView.oneParam ps fun j => do
        let a ← ChainView.readParam (address "address") j
        return poolContentFromJson s a)) same
  rw [answer]

private theorem content_of_serve {v w : ChainView} {pool : List PoolTransaction}
    {id : RequestId}
    (h : v.servePool pool (.ok (requestJson { id, method := "txpool_content" })) =
      w.servePool pool (.ok (requestJson { id, method := "txpool_content" }))) :
    poolContentJson (v.poolSplitAtHead pool) = poolContentJson (w.poolSplitAtHead pool) := by
  rw [serve_single, serve_single] at h
  have same := congrArg response (Option.some.inj h)
  rw [response_responseJson, response_responseJson] at same
  have outcome := congrArg Response.outcome (Except.ok.inj same)
  exact Except.ok.inj outcome

/-! ## The split at two next nonces -/

/-- Two maps of next nonces split a pool alike exactly when no change crosses a pooled nonce.

A change of a sender crosses each of its nonces from the old value to the new, both included. -/
theorem poolSplit_eq_iff {pool : List PoolTransaction} {f g : Address → Nat} :
    poolSplit pool f = poolSplit pool g ↔
      -- For each transaction, the next nonce of its sender stays, or its nonce lies outside.
      ∀ t ∈ pool, f t.sender = g t.sender ∨
        t.nonce < min (f t.sender) (g t.sender) ∨ max (f t.sender) (g t.sender) < t.nonce :=
  ⟨fun same => outside_of_content (congrArg poolContentJson same), split_of_outside⟩

/-- Two views give the same `txpool_content` answer exactly when they split the pool alike. -/
theorem servePool_txpoolContent_eq_iff {v w : ChainView} {pool : List PoolTransaction}
    {id : RequestId} :
    -- The two views give the same answer to `txpool_content` with no parameter.
    v.servePool pool (.ok (requestJson { id, method := "txpool_content" })) =
        w.servePool pool (.ok (requestJson { id, method := "txpool_content" })) ↔
      -- The two views split the pool alike.
      v.poolSplitAtHead pool = w.poolSplitAtHead pool :=
  ⟨fun same => poolSplit_eq_iff.mpr (outside_of_content (content_of_serve same)),
    fun same => servePool_eq_of_poolSplitAtHead_eq same (by simp)⟩

end EthLib.Execution.Rpc
