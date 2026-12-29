module

public import EthLib.Execution.Proofs.Rpc.TxPool
public import EthLib.Execution.Rpc.TxPool
import EthLib.Base.Proofs.Json.Object
import Batteries.Data.List.Lemmas
import EthLib.Base.Proofs.List
import EthLib.Execution.Proofs.Rpc.Request
import EthLib.Serialization.Proofs.JsonRpc

/-!
# Proofs: shortest txpool_content probes for bounded head-nonce changes

For bounded head-nonce changes, a `txpool_content` suite reduces to a minimal probe pool.

Source: Ethereum JSON-RPC `txpool_content` (`Execution/Rpc/TxPool.lean`).
-/

@[expose] public section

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

/-- A nonce key survives even if the values of different records are equal as JSON. -/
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

private theorem serve_of_split {v w : ChainView} {pool : List PoolTransaction}
    (same : v.poolSplitAtHead pool = w.poolSplitAtHead pool) (r : Request)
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

/-- Every fixture is run separately with the same prepared records on both views. -/
private def Replies (v w : ChainView) (suite : List (List PoolTransaction)) : Prop :=
  ∀ pool ∈ suite, ∀ r : Request,
    r.method ∈ ["txpool_content", "txpool_status", "txpool_contentFrom"] →
      v.servePool pool (.ok (requestJson r)) = w.servePool pool (.ok (requestJson r))

private def nextAt (v : ChainView) (a : Address) : Nat :=
  (v.head.account a).nonce.toNat

/-- The obstruction is per input record, so concatenation introduces no new obstruction. -/
private theorem replies_iff {v w : ChainView} {suite : List (List PoolTransaction)} :
    Replies v w suite ↔ Outside suite.flatten (nextAt v) (nextAt w) := by
  constructor
  · intro eq t ht
    obtain ⟨pool, hp, hmem⟩ := List.mem_flatten.mp ht
    have read := eq pool hp { id := .null, method := "txpool_content" } (by simp)
    exact outside_of_content (f := nextAt v) (g := nextAt w) (pool := pool)
      (content_of_serve read) t hmem
  · intro h pool hp
    apply serve_of_split
    exact split_of_outside (pool := pool) (f := nextAt v) (g := nextAt w)
      (fun t ht => h t (List.mem_flatten.mpr ⟨pool, hp, ht⟩))

private theorem combined_iff (v w : ChainView) (suite : List (List PoolTransaction))
    (id : RequestId) :
    let probe := requestJson { id, method := "txpool_content" }
    v.servePool suite.flatten (.ok probe) = w.servePool suite.flatten (.ok probe) ↔
      Replies v w suite := by
  intro probe
  rw [replies_iff]
  constructor
  · intro h
    exact outside_of_content (content_of_serve (v := v) (w := w) (pool := suite.flatten)
      (id := id) h)
  · intro h
    exact serve_of_split (v := v) (w := w) (split_of_outside h)
      { id, method := "txpool_content" } (by simp)

/-! ## The least set of accounts at the head -/

open EthLib.Execution.State (Account EMPTY_ACCOUNT)

private def required (v : ChainView) (pool : List PoolTransaction) : List Address :=
  ((pool.filter fun t => decide (0 < nextAt v t.sender ∧ t.nonce ≤ nextAt v t.sender)).map
    (·.sender)).eraseDups

private theorem required_iff {v : ChainView} {pool : List PoolTransaction} {a : Address} :
    a ∈ required v pool ↔
      0 < nextAt v a ∧ ∃ t ∈ pool, t.sender = a ∧ t.nonce ≤ nextAt v a := by
  simp only [required, List.mem_eraseDups, List.mem_map, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨t, ⟨ht, hp, hn⟩, rfl⟩
    exact ⟨hp, t, ht, rfl, hn⟩
  · rintro ⟨hp, t, ht, rfl, hn⟩
    exact ⟨t, ⟨ht, hp, hn⟩, rfl⟩

private theorem required_present {v w : ChainView} {pool : List PoolTransaction}
    (h : Outside pool (nextAt v) (nextAt w)) {a : Address} (ha : a ∈ required v pool) :
    0 < nextAt w a ∧ (w.head.postState.getAccountOptional a).isSome = true := by
  obtain ⟨hp, t, ht, rfl, hn⟩ := required_iff.mp ha
  have cut := h t ht
  have pos : 0 < nextAt w t.sender := by omega
  refine ⟨pos, ?_⟩
  cases read : w.head.postState.getAccountOptional t.sender with
  | some => rfl
  | none => simp [nextAt, BlockRecord.account, read, EMPTY_ACCOUNT] at pos

private def fixtureAccounts (v : ChainView) (keys : List Address) :
    Std.ExtTreeMap Address Account :=
  keys.foldr (fun a m => m.insert a { EMPTY_ACCOUNT with nonce := (v.head.account a).nonce }) ∅

private theorem fixtureAccounts_read (v : ChainView) (keys : List Address) (a : Address) :
    (fixtureAccounts v keys)[a]? =
      if a ∈ keys then some { EMPTY_ACCOUNT with nonce := (v.head.account a).nonce } else none := by
  induction keys with
  | nil => simp [fixtureAccounts]
  | cons k rest ih =>
    change ((fixtureAccounts v rest).insert k
      { EMPTY_ACCOUNT with nonce := (v.head.account k).nonce })[a]? = _
    simp only [Std.ExtTreeMap.getElem?_insert, Std.LawfulEqOrd.compare_eq_iff_eq, ih]
    by_cases he : k = a
    · subst k
      simp
    · simp [he, Ne.symm he]

/-- Build a single canonical record with just the selected accounts in its post-state. -/
private theorem one_block (v : ChainView) (suite : List (List PoolTransaction)) :
    ∃ w : ChainView, w.canonical.length = 1 ∧ Replies v w suite ∧
      ∀ a, w.head.postState.getAccountOptional a =
        if a ∈ required v suite.flatten then
          some { EMPTY_ACCOUNT with nonce := (v.head.account a).nonce }
        else none := by
  let keys := required v suite.flatten
  let record := { v.head with postState :=
    { accounts := fixtureAccounts v keys, storage := ∅, code := ∅ } }
  let w : ChainView :=
    { v with
      canonical := [record], nonempty := by simp, history := [], side := [], pending := none }
  have read : ∀ a, w.head.postState.getAccountOptional a =
      if a ∈ keys then some { EMPTY_ACCOUNT with nonce := (v.head.account a).nonce } else none :=
    fun a => fixtureAccounts_read v keys a
  refine ⟨w, rfl, replies_iff.mpr ?_, read⟩
  intro t ht
  have next : nextAt w t.sender =
      if t.sender ∈ keys then nextAt v t.sender else 0 := by
    change ((w.head.postState.getAccountOptional t.sender).getD EMPTY_ACCOUNT).nonce.toNat = _
    rw [read]
    split <;> rfl
  rw [next]
  split
  · exact Or.inl rfl
  · rename_i absent
    have miss : ¬(0 < nextAt v t.sender ∧ t.nonce ≤ nextAt v t.sender) :=
      fun h => absent (required_iff.mpr ⟨h.1, t, ht, rfl, h.2⟩)
    omega

/-! ## A pool of nearest nonces -/

/-- Keep the closest occupied nonce on either side, or just the next nonce if occupied. -/
private def nearest (pool : List PoolTransaction) (f : Address → Nat) (t : PoolTransaction) :
    Bool :=
  pool.all fun u => decide (u.sender ≠ t.sender ∨ u.nonce < min (f t.sender) t.nonce ∨
    max (f t.sender) t.nonce < u.nonce ∨ u.nonce = t.nonce)

private def selected (pool : List PoolTransaction) (f : Address → Nat) :=
  (keepFirst pool).filter (nearest pool f)

private theorem selected_sublist (pool : List PoolTransaction) (f : Address → Nat) :
    (selected pool f).Sublist pool :=
  List.filter_sublist.trans (List.eraseDupsBy_sublist)

private theorem nearest_iff {pool : List PoolTransaction} {f : Address → Nat} {t} :
    nearest pool f t = true ↔ ∀ u ∈ pool, u.sender = t.sender →
      min (f t.sender) t.nonce ≤ u.nonce → u.nonce ≤ max (f t.sender) t.nonce →
        u.nonce = t.nonce := by
  simp only [nearest, List.all_eq_true, decide_eq_true_eq]
  constructor
  · intro h u hu hs lo hi
    have stop := (h u hu).resolve_left (fun ne => ne hs)
    omega
  · intro h u hu
    by_cases hs : u.sender = t.sender
    · have stop := h u hu hs
      omega
    · exact Or.inl hs

/-- Every occupied nonce has a selected one between it and the reference nonce. -/
private theorem covered (pool : List PoolTransaction) (f : Address → Nat)
    (t : PoolTransaction) (ht : t ∈ pool) :
    ∃ u ∈ selected pool f, u.sender = t.sender ∧ min (f t.sender) t.nonce ≤ u.nonce ∧
      u.nonce ≤ max (f t.sender) t.nonce := by
  by_cases near : nearest pool f t = true
  · obtain ⟨u, hu, hs, hn⟩ := exists_mem_keepFirst ht
    have same : nearest pool f u = true := by
      rw [nearest_iff, hs, hn]
      exact nearest_iff.mp near
    exact ⟨u, List.mem_filter.mpr ⟨hu, same⟩, hs, by omega, by omega⟩
  · have closer : ∃ x ∈ pool, x.sender = t.sender ∧ min (f t.sender) t.nonce ≤ x.nonce ∧
        x.nonce ≤ max (f t.sender) t.nonce ∧ x.nonce ≠ t.nonce := by
      apply Classical.byContradiction
      intro none
      exact near (nearest_iff.mpr fun x hx hs lo hi =>
        Classical.byContradiction fun ne => none ⟨x, hx, hs, lo, hi, ne⟩)
    obtain ⟨x, hx, hs, lo, hi, ne⟩ := closer
    obtain ⟨u, hu, su, l, r⟩ := covered pool f x hx
    rw [hs] at l r
    exact ⟨u, hu, su.trans hs, by omega, by omega⟩
termination_by max (f t.sender) t.nonce - min (f t.sender) t.nonce
decreasing_by rw [hs]; omega

private theorem outside_selected (pool : List PoolTransaction) (f g : Address → Nat) :
    Outside (selected pool f) f g ↔ Outside pool f g := by
  constructor
  · intro h t ht
    obtain ⟨u, hu, hs, lo, hi⟩ := covered pool f t ht
    have test := h u hu
    rw [hs] at test
    omega
  · exact fun h t ht => h t ((selected_sublist pool f).subset ht)

/-! ## Necessity by changing one account -/

/-- Test just one sender at any natural account nonce in the pinned model. -/
private theorem move_one (v : ChainView) (a : Address) (m : Nat) (hm : m < 2 ^ 64) :
    ∃ w : ChainView, ∀ b, nextAt w b = if b = a then m else nextAt v b := by
  let accounts := v.head.postState.accounts.insert a
    { EMPTY_ACCOUNT with nonce := UInt64.ofNat m }
  let r := { v.head with postState := { v.head.postState with accounts := accounts } }
  let w : ChainView := { v with canonical := [r], nonempty := by simp }
  refine ⟨w, ?_⟩
  intro b
  change (accounts[b]?.getD EMPTY_ACCOUNT).nonce.toNat = _
  simp only [accounts, Std.ExtTreeMap.getElem?_insert, Std.LawfulEqOrd.compare_eq_iff_eq]
  by_cases h : b = a
  · subst b
    simp [Nat.mod_eq_of_lt hm]
  · simp [h, Ne.symm h]
    rfl

private def Within (lo hi f : Address → Nat) : Prop :=
  ∀ a, lo a ≤ f a ∧ f a ≤ hi a

/-- A fixed sender and a key outside its window cannot distinguish allowed heads. -/
private def active (pool : List PoolTransaction) (lo hi : Address → Nat) :=
  pool.filter fun t => decide (lo t.sender < hi t.sender ∧
    lo t.sender ≤ t.nonce ∧ t.nonce ≤ hi t.sender)

private theorem outside_active (pool : List PoolTransaction) {lo hi f g : Address → Nat}
    (hf : Within lo hi f) (hg : Within lo hi g) :
    Outside (active pool lo hi) f g ↔ Outside pool f g := by
  constructor
  · intro h t ht
    by_cases inside : lo t.sender < hi t.sender ∧
        lo t.sender ≤ t.nonce ∧ t.nonce ≤ hi t.sender
    · exact h t (List.mem_filter.mpr ⟨ht, decide_eq_true inside⟩)
    · have start := hf t.sender
      have stop := hg t.sender
      omega
  · exact fun h t ht => h t (List.mem_filter.mp ht).1

private theorem outside_key {pool : List PoolTransaction} {f g : Address → Nat}
    (h : Outside pool f g) {a : Address} {k : Nat} (hk : (a,k) ∈ pool.map (·.senderAndNonce)) :
    f a = g a ∨ k < min (f a) (g a) ∨ max (f a) (g a) < k := by
  obtain ⟨u, hu, he⟩ := List.mem_map.mp hk
  have hs : u.sender = a := congrArg Prod.fst he
  have hn : u.nonce = k := congrArg Prod.snd he
  rw [← hs, ← hn]
  exact h u hu

private theorem outside_subset {pool other : List PoolTransaction} {f g : Address → Nat}
    (keys : other.map (·.senderAndNonce) ⊆ pool.map (·.senderAndNonce))
    (h : Outside pool f g) : Outside other f g :=
  fun _ ht => outside_key h (keys (List.mem_map_of_mem ht))

/-- An occupied reference key can be replaced by its immediate neighbours on movable sides. -/
private def Covers (small other : List PoolTransaction) (lo hi f : Address → Nat) : Prop :=
  let keys := other.map (·.senderAndNonce)
  ∀ t ∈ small, t.senderAndNonce ∈ keys ∨
    (t.nonce = f t.sender ∧
      (lo t.sender < t.nonce → (t.sender, t.nonce - 1) ∈ keys) ∧
      (t.nonce < hi t.sender → (t.sender, t.nonce + 1) ∈ keys))

private theorem outside_of_covers {small other : List PoolTransaction} {lo hi f g : Address → Nat}
    (hg : Within lo hi g) (covers : Covers small other lo hi f) (ho : Outside other f g) :
    Outside small f g := by
  intro t ht
  rcases covers t ht with key | ⟨atRef, left, right⟩
  · exact outside_key ho key
  · have bounds := hg t.sender
    by_cases down : g t.sender < t.nonce
    · have miss := outside_key ho (left (by omega))
      omega
    by_cases up : t.nonce < g t.sender
    · have miss := outside_key ho (right (by omega))
      omega
    · omega

/-- Move one sender to a permitted nonce. A detector must hit the same closed interval. -/
private theorem interval_hit {v : ChainView} {pool other : List PoolTransaction}
    -- The reference view lies in the window and every upper bound fits in 64 bits.
    {lo hi : Address → Nat} (start : Within lo hi (nextAt v)) (hcap : ∀ a, hi a < 2 ^ 64)
    -- Every in-window view outside `other` is also outside `pool`.
    (detect : ∀ w : ChainView, Within lo hi (nextAt w) →
      Outside other (nextAt v) (nextAt w) → Outside pool (nextAt v) (nextAt w))
    -- Take a pool transaction and a permitted target nonce.
    {t : PoolTransaction} (ht : t ∈ pool) (m : Nat)
    -- The target nonce lies within the sender's window.
    (inRange : lo t.sender ≤ m ∧ m ≤ hi t.sender)
    -- The move changes the sender's nonce and crosses `t.nonce`.
    (move : nextAt v t.sender ≠ m ∧ min (nextAt v t.sender) m ≤ t.nonce ∧
      t.nonce ≤ max (nextAt v t.sender) m) :
    -- Some record in `other` for the same sender lies in that closed interval.
    ∃ u ∈ other, u.sender = t.sender ∧ min (nextAt v t.sender) m ≤ u.nonce ∧
      u.nonce ≤ max (nextAt v t.sender) m := by
  obtain ⟨w, hw⟩ := move_one v t.sender m (Nat.lt_of_le_of_lt inRange.2 (hcap t.sender))
  have stop : Within lo hi (nextAt w) := by
    intro b
    rw [hw]
    split
    · rename_i eq
      exact eq.symm ▸ inRange
    · exact start b
  apply Classical.byContradiction
  intro missing
  have ho : Outside other (nextAt v) (nextAt w) := by
    intro u hu
    rw [hw]
    by_cases hs : u.sender = t.sender
    · rw [ite_eq_left hs, hs]
      have gap : ¬(min (nextAt v t.sender) m ≤ u.nonce ∧
          u.nonce ≤ max (nextAt v t.sender) m) := fun h => missing ⟨u, hu, hs, h⟩
      omega
    · rw [ite_eq_right hs]
      exact Or.inl rfl
  have missed := detect w stop ho t ht
  rw [hw, ite_eq_left rfl] at missed
  omega

private theorem key_mem {xs : List PoolTransaction} {u : PoolTransaction}
    {a : Address} {k : Nat} (hu : u ∈ xs) (hs : u.sender = a) (hn : u.nonce = k) :
    (a, k) ∈ xs.map (·.senderAndNonce) :=
  List.mem_map.mpr ⟨u, hu, Prod.ext hs hn⟩

/-- A valid detector covers every selected key or its adjacent neighbours at the reference. -/
private theorem covers_of_detector {v : ChainView} {pool other : List PoolTransaction}
    {lo hi : Address → Nat} (start : Within lo hi (nextAt v)) (hcap : ∀ a, hi a < 2 ^ 64)
    (keys : other.map (·.senderAndNonce) ⊆ pool.map (·.senderAndNonce))
    (detect : ∀ w : ChainView, Within lo hi (nextAt w) →
      Outside other (nextAt v) (nextAt w) → Outside pool (nextAt v) (nextAt w)) :
    Covers (selected (active pool lo hi) (nextAt v)) other lo hi (nextAt v) := by
  intro t ht
  obtain ⟨mem, good⟩ := List.mem_filter.mp ((selected_sublist _ _).subset ht)
  simp only [decide_eq_true_eq] at good
  have limits := start t.sender
  have hit := interval_hit start hcap detect mem
  by_cases present : t.senderAndNonce ∈ other.map (·.senderAndNonce)
  · exact Or.inl present
  by_cases atRef : t.nonce = nextAt v t.sender
  · refine Or.inr ⟨atRef, ?_, ?_⟩
    · intro down
      obtain ⟨u, hu, hs, l, r⟩ := hit (t.nonce - 1) (by omega) (by omega)
      have ne : u.nonce ≠ t.nonce := fun eq => present (key_mem hu hs eq)
      exact key_mem hu hs (by omega)
    · intro up
      obtain ⟨u, hu, hs, l, r⟩ := hit (t.nonce + 1) (by omega) (by omega)
      have ne : u.nonce ≠ t.nonce := fun eq => present (key_mem hu hs eq)
      exact key_mem hu hs (by omega)
  · obtain ⟨u, hu, hs, l, r⟩ := hit t.nonce good.2 (by omega)
    obtain ⟨x, hx, key⟩ := List.mem_map.mp (keys (List.mem_map_of_mem hu))
    have hsx : x.sender = t.sender := (congrArg Prod.fst key).trans hs
    have hnx : x.nonce = u.nonce := congrArg Prod.snd key
    have hx' : x ∈ active pool lo hi := by
      apply List.mem_filter.mpr
      refine ⟨hx, decide_eq_true ?_⟩
      rw [hsx, hnx]
      omega
    have forced := nearest_iff.mp (List.mem_filter.mp ht).2 x hx' hsx (by omega) (by omega)
    exact Or.inl (key_mem hu hs (hnx.symm.trans forced))

/-- A selected reference key always has at least one permitted direction of movement. -/
private theorem forced {pool other : List PoolTransaction} {lo hi f : Address → Nat}
    (covers : Covers (selected (active pool lo hi) f) other lo hi f)
    {t : PoolTransaction} (ht : t ∈ selected (active pool lo hi) f) :
    ∃ u ∈ other, u.sender = t.sender ∧ (t.nonce ≠ f t.sender → u.nonce = t.nonce) := by
  rcases covers t ht with key | ⟨eq, left, right⟩
  · obtain ⟨u, hu, he⟩ := List.mem_map.mp key
    exact ⟨u, hu, congrArg Prod.fst he, fun _ => congrArg Prod.snd he⟩
  · have good := (List.mem_filter.mp ((selected_sublist _ _).subset ht)).2
    simp only [decide_eq_true_eq] at good
    have someKey : ∃ k, (t.sender, k) ∈ other.map (·.senderAndNonce) := by
      by_cases down : lo t.sender < t.nonce
      · exact ⟨_, left down⟩
      · exact ⟨_, right (by omega)⟩
    obtain ⟨k, hk⟩ := someKey
    obtain ⟨u, hu, he⟩ := List.mem_map.mp hk
    exact ⟨u, hu, congrArg Prod.fst he, fun ne => False.elim (ne eq)⟩

/-- A side of the reference nonce, merging both sides when the reference itself occurs. -/
private def side (pool : List PoolTransaction) (f : Address → Nat) (t : PoolTransaction) :
    Address × Bool :=
  (t.sender, decide (t.nonce < f t.sender ∧ f t.sender ∉ senderNonces pool t.sender))

private theorem side_nodup (pool : List PoolTransaction) (f : Address → Nat) :
    ((selected pool f).map (side pool f)).Nodup := by
  apply List.nodup_iff_pairwise_ne.mpr
  apply List.pairwise_map.mpr
  apply ((pairwise_keepFirst pool).filter (nearest pool f)).imp_of_mem
  intro x y hx hy diff eq
  have hs : x.sender = y.sender := congrArg Prod.fst eq
  have ne : x.nonce ≠ y.nonce := fun h => diff ⟨hs, h⟩
  obtain ⟨hx1, hx2⟩ := List.mem_filter.mp hx
  obtain ⟨hy1, hy2⟩ := List.mem_filter.mp hy
  have hxy := nearest_iff.mp hx2 y (mem_of_mem_keepFirst hy1) hs.symm
  have hyx := nearest_iff.mp hy2 x (mem_of_mem_keepFirst hx1) hs
  rw [hs] at hxy
  have gap : f y.sender ∉ senderNonces pool y.sender := by
    intro h
    simp only [senderNonces, List.mem_map, List.mem_filter, beq_iff_eq] at h
    obtain ⟨t, ⟨ht, hts⟩, htn⟩ := h
    have tx := nearest_iff.mp hx2 t ht (hts.trans hs.symm)
    have ty := nearest_iff.mp hy2 t ht hts
    rw [hs] at tx
    omega
  simp [side, hs, gap] at eq
  omega

private theorem at_most_two (pool : List PoolTransaction) (f : Address → Nat) (a : Address) :
    ((selected pool f).filter (·.sender == a)).length ≤ 2 := by
  let xs := (selected pool f).filter (·.sender == a)
  have nd : (xs.map (side pool f)).Nodup :=
    List.Nodup.sublist (List.filter_sublist.map _) (side_nodup pool f)
  have sub : xs.map (side pool f) ⊆ [(a, true), (a, false)] := by
    intro pair hp
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hp
    have hs := beq_iff_eq.mp (List.mem_filter.mp ht).2
    unfold side
    rw [hs]
    cases decide (t.nonce < f a ∧ f a ∉ senderNonces pool a) <;> simp
  simpa only [xs, List.length_map, List.length_cons, List.length_nil]
    using nd.length_le_of_subset sub

/-- Every distinct selected side needs one record, including after a sender restriction. -/
private theorem count_bound {v : ChainView} {pool other : List PoolTransaction}
    (works : ∀ t ∈ selected pool (nextAt v), ∃ u ∈ other, u.sender = t.sender ∧
      (t.nonce ≠ nextAt v t.sender → u.nonce = t.nonce)) (keep : Address → Bool) :
    ((selected pool (nextAt v)).filter fun t => keep t.sender).length ≤
      (other.filter fun t => keep t.sender).length := by
  let xs := (selected pool (nextAt v)).filter fun t => keep t.sender
  let ys := other.filter fun t => keep t.sender
  let tag := side pool (nextAt v)
  have nd : (xs.map tag).Nodup :=
    List.Nodup.sublist (List.filter_sublist.map _) (side_nodup pool (nextAt v))
  have sub : xs.map tag ⊆ ys.map tag := by
    intro pair hp
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hp
    obtain ⟨chosen, kept⟩ := List.mem_filter.mp ht
    obtain ⟨u, hu, hs, hn⟩ := works t chosen
    refine List.mem_map.mpr ⟨u, List.mem_filter.mpr ⟨hu, hs.symm ▸ kept⟩, ?_⟩
    by_cases eq : t.nonce = nextAt v t.sender
    · have occupied : nextAt v t.sender ∈ senderNonces pool t.sender := by
        exact List.mem_map.mpr ⟨t, List.mem_filter.mpr
          ⟨(selected_sublist _ _).subset chosen, by simp⟩, eq⟩
      simp [tag, side, hs, occupied]
    · simp only [tag, side, hs, hn eq]
  simpa only [List.length_map] using nd.length_le_of_subset sub

private theorem probe_iff (v w : ChainView) (pool : List PoolTransaction) (id : RequestId) :
    let probe := requestJson { id, method := "txpool_content" }
    v.servePool pool (.ok probe) = w.servePool pool (.ok probe) ↔
      Outside pool (nextAt v) (nextAt w) := by
  intro probe
  constructor
  · exact fun h => outside_of_content
      (content_of_serve (v := v) (w := w) (pool := pool) (id := id) h)
  · exact fun h => serve_of_split (v := v) (w := w) (split_of_outside h)
      { id, method := "txpool_content" } (by simp)

/-- Characterize minimum `txpool_content` probes for bounded head-nonce changes.

For each sender nonce window, keeping at most two nearest records yields a shortest probe. -/
theorem servePool_window_probes
    -- Take the reference chain view, the suite of transaction pools, and the JSON-RPC request ID.
    (v : ChainView) (suite : List (List PoolTransaction)) (id : RequestId) :
    -- Flatten the suite and read head nonces at the reference view.
    let pool := suite.flatten
    let n := fun a => (v.head.account a).nonce.toNat
    let probe := requestJson { id, method := "txpool_content" }
    let same := fun xs (w : ChainView) =>
      v.servePool xs (.ok probe) = w.servePool xs (.ok probe)
    let agrees := fun w : ChainView =>
      ∀ xs ∈ suite, ∀ r : Request,
        r.method ∈ ["txpool_content", "txpool_status", "txpool_contentFrom"] →
          v.servePool xs (.ok (requestJson r)) = w.servePool xs (.ok (requestJson r))
    let keys := ((pool.filter fun t => decide (0 < n t.sender ∧ t.nonce ≤ n t.sender)).map
      (·.sender)).eraseDups
    -- Suite agreement reduces to one combined `txpool_content` call, an interval test, and `keys`.
    (∀ w : ChainView,
      -- One combined `txpool_content` call decides agreement across the whole suite.
      (same pool w ↔ agrees w) ∧
      -- Agreement holds iff no pool nonce lies between the reference and candidate head nonces.
      (agrees w ↔ ∀ t ∈ pool,
        let m := (w.head.account t.sender).nonce.toNat
        n t.sender = m ∨ t.nonce < min (n t.sender) m ∨ max (n t.sender) m < t.nonce) ∧
      -- Every required sender remains present with a positive head nonce.
      (agrees w → ∀ a ∈ keys, 0 < (w.head.account a).nonce.toNat ∧
        (w.head.postState.getAccountOptional a).isSome = true)) ∧
    -- A single-block view storing only `keys` agrees with `v` on the whole suite.
    (∃ w : ChainView, w.canonical.length = 1 ∧ agrees w ∧
      ∀ a, w.head.postState.getAccountOptional a =
        if a ∈ keys then some { EMPTY_ACCOUNT with nonce := (v.head.account a).nonce }
        else none) ∧
    -- For any 64-bit closed nonce windows containing the reference nonces:
    ∀ lo hi : Address → Nat, (∀ a, lo a ≤ n a ∧ n a ≤ hi a) → (∀ a, hi a < 2 ^ 64) →
      let live := pool.filter fun t => decide (lo t.sender < hi t.sender ∧
        lo t.sender ≤ t.nonce ∧ t.nonce ≤ hi t.sender)
      let small := (keepFirst live).filter fun t =>
        live.all fun u => decide (u.sender ≠ t.sender ∨ u.nonce < min (n t.sender) t.nonce ∨
          max (n t.sender) t.nonce < u.nonce ∨ u.nonce = t.nonce)
      let count := fun (xs : List PoolTransaction) (a : Address) =>
        (xs.filter (·.sender == a)).length
      let works := fun xs => ∀ w : ChainView,
        (∀ a, lo a ≤ (w.head.account a).nonce.toNat ∧ (w.head.account a).nonce.toNat ≤ hi a) →
          (same xs w ↔ agrees w)
      -- `small` is a sublist of `pool`, holds at most 2 records per sender, and decides agreement.
      small.Sublist pool ∧ (∀ a, count small a ≤ 2) ∧ works small ∧
      -- Any other probe using keys from `pool` works iff it covers `small`, and is no shorter.
      ∀ other : List PoolTransaction,
        let ks := other.map (·.senderAndNonce)
        ks ⊆ pool.map (·.senderAndNonce) →
          -- Exact coverage characterization for valid replacement probes.
          (works other ↔ ∀ t ∈ small, t.senderAndNonce ∈ ks ∨
            (t.nonce = n t.sender ∧
              (lo t.sender < t.nonce → (t.sender, t.nonce - 1) ∈ ks) ∧
              (t.nonce < hi t.sender → (t.sender, t.nonce + 1) ∈ ks))) ∧
          -- Total and per-sender minimality of `small`.
          (works other → small.length ≤ other.length ∧ ∀ a, count small a ≤ count other a) := by
  intro pool n probe same agrees keys
  refine ⟨?_, one_block v suite, ?_⟩
  · exact fun w => ⟨combined_iff v w suite id, replies_iff,
      fun h _ ha => required_present (replies_iff.mp h) ha⟩
  intro lo hi start hcap live small count works
  change Within lo hi (nextAt v) at start
  have selected_iff (w : ChainView) (stop : Within lo hi (nextAt w)) :
      Outside small n (nextAt w) ↔ agrees w :=
    (outside_selected live n (nextAt w)).trans
      ((outside_active pool start stop).trans replies_iff.symm)
  refine ⟨(selected_sublist live n).trans List.filter_sublist, at_most_two live n, ?_, ?_⟩
  · exact fun w stop => (probe_iff v w small id).trans (selected_iff w stop)
  intro other ks subset
  have criterion : works other ↔ Covers small other lo hi n := by
    constructor
    · intro valid
      apply covers_of_detector start hcap subset
      intro w stop h
      exact replies_iff.mp ((valid w stop).mp ((probe_iff v w other id).mpr h))
    · intro covers w stop
      constructor
      · intro sameOther
        exact (selected_iff w stop).mp
          (outside_of_covers stop covers ((probe_iff v w other id).mp sameOther))
      · intro all
        exact (probe_iff v w other id).mpr (outside_subset subset (replies_iff.mp all))
  refine ⟨criterion, ?_⟩
  intro valid
  have hits := criterion.mp valid
  have bound := count_bound (v := v) (pool := live) (other := other)
    (fun _ ht => forced (pool := pool) (lo := lo) (hi := hi) hits ht)
  refine ⟨?_, fun a => bound (· == a)⟩
  have all (xs : List PoolTransaction) : xs.filter (fun _ => true) = xs :=
    List.filter_eq_self.mpr fun _ _ => rfl
  have h := bound (fun _ => true)
  rw [all, all] at h
  exact h

end EthLib.Execution.Rpc

