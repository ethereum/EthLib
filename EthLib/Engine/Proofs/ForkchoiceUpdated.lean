module

public import EthLib.Engine.ForkchoiceUpdated
public import EthLib.Base.Except
public import EthLib.Engine.Proofs.Json
import EthLib.Base.Proofs.Toolchain.JsonBasic
import EthLib.Base.Proofs.ByteOrder
import EthLib.Base.Proofs.List
public import EthLib.Base.Proofs.ByHash
public import EthLib.Base.Proofs.Except

/-!
# Proofs: the parameters, the head and the payload attributes of `engine_forkchoiceUpdated`

An update is syncing, invalid, valid or an error, and each case has its own theorem.

The decoders read back the parameters, the attributes and the response that the writers write.

The bytes that the ID of a build hashes determine its head and its attributes, at one fork.
-/

public section

namespace EthLib.Engine

open EthLib.Base
open EthLib.Serialization.JsonRpc (field field_eq_ok_iff fields fixedBytes hasExactly paramsArray
  dataJson quantityJson listJson optionJson fields_mkObj hasExactly_of_perm field_of_perm
  lookup_of_mem fixedBytes_hexString uint64 uint64_toDigits address array
  fixedBytes_dataJson address_dataJson lookup_of_perm)
open EthLib.Execution.Rpc (withdrawal withdrawalJson)
open EthLib.Engine.Json (liftM_ok exists_sinceOfOption_iff sinceValue_of_sinceOfOption)

variable {transition : TransitionConfiguration} {tree : PayloadTree} {finalized : Option Hash32}
  {state : ForkchoiceState} {config : ChainConfig}

/-- Each hash of the ancestors of a block is held by the tree. -/
theorem lookup_of_mem_ancestors {fuel : Nat} {start h : Hash32}
    (hMem : h ∈ ancestors tree fuel start) : ∃ p, tree[h]? = some p := by
  induction fuel generalizing start with
  | zero => simp [ancestors] at hMem
  | succ fuel ih =>
    unfold ancestors at hMem
    split at hMem
    · rename_i p hp
      rcases List.mem_cons.mp hMem with rfl | hMem
      · exact ⟨p, hp⟩
      · exact ih hMem
    · simp at hMem

variable (tree) in
/-- Walking at most `fuel` steps collects at most `fuel` ancestors. -/
theorem length_ancestors_le (fuel : Nat) (start : Hash32) :
    (ancestors tree fuel start).length ≤ fuel := by
  induction fuel generalizing start with
  | zero => exact Nat.zero_le _
  | succ fuel ih =>
    unfold ancestors
    cases tree[start]? with
    | none => exact Nat.zero_le _
    | some payload =>
      simp only [List.length_cons]
      exact Nat.succ_le_succ (ih payload.parentHash)

variable (tree) in
/-- The walk with less fuel is a prefix of the walk with more fuel. -/
theorem ancestors_prefix_of_le {fuel fuel' : Nat} (start : Hash32) (moreFuel : fuel ≤ fuel') :
    ancestors tree fuel start <+: ancestors tree fuel' start := by
  induction fuel generalizing fuel' start with
  | zero => exact List.nil_prefix
  | succ fuel ih =>
    obtain ⟨fuel'', rfl⟩ : ∃ k, fuel' = k + 1 := ⟨fuel' - 1, by omega⟩
    unfold ancestors
    cases tree[start]? with
    | none => exact List.nil_prefix
    | some payload =>
      obtain ⟨tail, htail⟩ := ih (fuel' := fuel'') payload.parentHash (by omega)
      exact ⟨tail, by simp [← htail]⟩

/-- Once the walk stops short of its fuel, any fuel above its length gives the same walk. -/
theorem ancestors_eq_of_length_lt {fuel fuel' : Nat} {start : Hash32}
    -- The walk with `fuel` reaches a block that the tree does not hold.
    (ended : (ancestors tree fuel start).length < fuel)
    -- The fuel `fuel'` exceeds the length of that walk, but may be below `fuel`.
    (enoughFuel : (ancestors tree fuel start).length < fuel') :
    ancestors tree fuel' start = ancestors tree fuel start := by
  induction fuel generalizing fuel' start with
  | zero => omega
  | succ fuel ih =>
    obtain ⟨fuel'', rfl⟩ : ∃ k, fuel' = k + 1 := ⟨fuel' - 1, by omega⟩
    unfold ancestors at ended enoughFuel ⊢
    cases hlookup : tree[start]? with
    | none => rfl
    | some payload =>
      simp only [hlookup, List.length_cons] at ended enoughFuel ⊢
      rw [ih (fuel' := fuel'') (start := payload.parentHash) (by omega) (by omega)]

variable (tree) in
/-- A walk with less fuel takes the first hashes of a walk with more fuel. -/
theorem ancestors_eq_take_of_le (start : Hash32) {fuel fuel' : Nat} (moreFuel : fuel ≤ fuel') :
    ancestors tree fuel start = (ancestors tree fuel' start).take fuel := by
  induction fuel generalizing start fuel' with
  | zero => simp [ancestors]
  | succ fuel ih =>
    obtain ⟨fuel'', rfl⟩ : ∃ k, fuel' = k + 1 := ⟨fuel' - 1, by omega⟩
    unfold ancestors
    cases tree[start]? with
    | none => simp
    | some payload => simp [ih payload.parentHash (fuel' := fuel'') (by omega)]

/-- A walk through a block continues, after it, as the walk from the parent of that block. -/
theorem ancestors_parentHash_eq_take {start hash : Hash32} {p : KnownPayload}
    {left rest : List Hash32}
    -- The tree holds the block `p` at `hash`.
    (lookup : tree[hash]? = some p)
    -- With any fuel, the walk from `start` reads the first hashes of `left`, `hash`, then `rest`.
    (walk : ∀ n, ancestors tree n start = (left ++ hash :: rest).take n) (n : Nat) :
    -- The walk from the parent of `p` reads the first hashes of `rest`.
    ancestors tree n p.parentHash = rest.take n := by
  induction left generalizing start with
  | nil =>
    have h := walk (n + 1)
    cases hs : tree[start]? with
    | none => simp [ancestors, hs] at h
    | some q =>
      simp only [ancestors, hs, List.nil_append, List.take_succ_cons, List.cons.injEq] at h
      obtain ⟨rfl, h⟩ := h
      rw [hs] at lookup
      cases lookup
      exact h
  | cons a left ih =>
    cases hs : tree[start]? with
    | none => simpa [ancestors, hs] using walk 1
    | some q =>
      apply ih (start := q.parentHash)
      intro k
      have h := walk (k + 1)
      simp only [ancestors, hs, List.cons_append, List.take_succ_cons, List.cons.injEq] at h
      exact h.2

/-- A block that the tree holds is the first block of its chain. -/
theorem chainOf_head {h : Hash32} {p : KnownPayload} (hp : tree[h]? = some p) :
    (chainOf tree h).head? = some h := by
  have hLen : 0 < tree.size :=
    ByHash.length_le_size (hashes := [h]) (by simp) fun _ hx =>
    Std.TreeMap.mem_iff_isSome_getElem?.mpr (by simp at hx; simp [hx, hp])
  obtain ⟨n, hn⟩ : ∃ n, tree.size = n + 1 := ⟨tree.size - 1, by omega⟩
  simp [chainOf, hn, ancestors, hp]

/-- A walk on the chain of a block gives the first answer of its test on the ancestors. -/
theorem findOnChain_eq {β : Type}
    (test : (block : Hash32) → (payload : KnownPayload) → Option β) (fuel : Nat)
    (hash : Hash32) :
    findOnChain tree test fuel hash =
      (ancestors tree fuel hash).findSome? fun h => (tree[h]?).bind (test h) := by
  induction fuel generalizing hash with
  | zero => rfl
  | succ fuel ih =>
    unfold findOnChain ancestors
    cases hp : tree[hash]? with
    | none => rfl
    | some p =>
      cases ht : test hash p with
      | some answer => simp [hp, ht]
      | none => simp [hp, ht, ih]

/-- An answer found on a chain walk stays the same with more fuel. -/
theorem findOnChain_eq_some_of_le {β : Type}
    {test : (block : Hash32) → (payload : KnownPayload) → Option β}
    {fuel fuel' : Nat} {hash : Hash32} {answer : β} (moreFuel : fuel ≤ fuel')
    (found : findOnChain tree test fuel hash = some answer) :
    findOnChain tree test fuel' hash = some answer := by
  rw [findOnChain_eq] at found ⊢
  -- The walk with less fuel is a prefix of the walk with more fuel, so it finds the same answer.
  exact (ancestors_prefix_of_le tree hash moreFuel).findSome?_eq_some found

/-- A test that misses on a walk that ends before its fuel runs out misses at every fuel. -/
theorem findOnChain_eq_none_of_length_lt {β : Type}
    {test : (block : Hash32) → (payload : KnownPayload) → Option β}
    {fuel : Nat} {hash : Hash32}
    (missed : findOnChain tree test fuel hash = none)
    (ended : (ancestors tree fuel hash).length < fuel) (fuel' : Nat) :
    findOnChain tree test fuel' hash = none := by
  rw [findOnChain_eq] at missed ⊢
  rcases Nat.le_total fuel fuel' with moreFuel | lessFuel
  -- With more fuel, the walk is the same.
  · rwa [ancestors_eq_of_length_lt ended (Nat.lt_of_lt_of_le ended moreFuel)]
  -- With less fuel, the walk is a prefix of the walk that misses.
  · exact (ancestors_prefix_of_le tree hash lessFuel).findSome?_eq_none missed

/-- The latest valid block is the first valid block of the chain. -/
theorem latestValidOnChain_eq (h : Hash32) :
    latestValidOnChain tree h = (chainOf tree h).find? fun x => (tree[x]?).any (·.valid) := by
  unfold latestValidOnChain chainOf
  rw [findOnChain_eq]
  generalize ancestors tree tree.size h = l
  induction l with
  | nil => rfl
  | cons x rest ih =>
    cases hp : tree[x]? with
    | none => simp [hp, ih]
    | some p => cases hv : p.valid <;> simp [hp, hv, ih]

/-- The latest totals of proof of work are the first totals on the chain. -/
theorem latestPow_eq (h : Hash32) :
    latestPow tree h =
      (chainOf tree h).findSome? fun x => (tree[x]?).bind (·.powTotalDifficulty) := by
  unfold latestPow chainOf
  rw [findOnChain_eq]

/-- A block is on the chain of another exactly when that chain holds it. -/
theorem onChainOf_eq (top hash : Hash32) :
    onChainOf tree top hash = (chainOf tree top).contains hash := by
  unfold onChainOf chainOf
  rw [findOnChain_eq]
  have hHeld : ∀ x ∈ ancestors tree tree.size top, ∃ p, tree[x]? = some p :=
    fun _ hx => lookup_of_mem_ancestors hx
  generalize ancestors tree tree.size top = l at hHeld
  induction l with
  | nil => rfl
  | cons x rest ih =>
    obtain ⟨p, hp⟩ := hHeld x (by simp)
    have ih := ih fun y hy => hHeld y (by simp [hy])
    by_cases hx : x = hash
    · subst hx
      simp [hp]
    · simp [hp, hx, ih, Ne.symm hx]

/-- The latest valid block of a chain is a valid block of that chain. -/
theorem latestValidOnChain_spec {h v : Hash32} (hv : latestValidOnChain tree h = some v) :
    v ∈ chainOf tree h ∧ (tree[v]?).any (·.valid) = true := by
  rw [latestValidOnChain_eq] at hv
  have hValid := List.find?_some hv
  exact ⟨List.mem_of_find?_eq_some hv, hValid⟩

/-- The latest valid block of a chain is its valid block nearest the head.

Every block between the head and it is invalid. -/
theorem latestValidOnChain_eq_some_iff {h v : Hash32} :
    latestValidOnChain tree h = some v ↔
      ∃ (i : Nat) (hi : i < (chainOf tree h).length), (chainOf tree h)[i] = v ∧
        (tree[v]?).any (·.valid) = true ∧
        ∀ (j : Nat) (hj : j < i), (tree[(chainOf tree h)[j]]?).any (·.valid) = false := by
  rw [latestValidOnChain_eq]
  rw [List.find?_eq_some_iff_getElem]
  constructor
  · rintro ⟨hv, i, hi, rfl, hj⟩
    exact ⟨i, hi, rfl, hv, fun j hj' => by simpa using hj j hj'⟩
  · rintro ⟨i, hi, rfl, hv, hj⟩
    exact ⟨hv, i, hi, rfl, fun j hj' => by simpa using hj j hj'⟩

/-- A chain has no latest valid block exactly when none of its blocks is valid. -/
theorem latestValidOnChain_eq_none_iff {h : Hash32} :
    latestValidOnChain tree h = none ↔ ∀ x ∈ chainOf tree h, (tree[x]?).any (·.valid) = false := by
  rw [latestValidOnChain_eq]
  simp [List.find?_eq_none]

/-- Each block of the ancestors of a block, after the first, is the parent of the one before. -/
theorem getElem?_succ_ancestors {fuel : Nat} {start b : Hash32} {i : Nat}
    (h : (ancestors tree fuel start)[i + 1]? = some b) :
    ∃ a p, (ancestors tree fuel start)[i]? = some a ∧ tree[a]? = some p ∧
      b = p.parentHash := by
  induction fuel generalizing start i with
  | zero => simp [ancestors] at h
  | succ fuel ih =>
    cases hp : tree[start]? with
    | none => simp [ancestors, hp] at h
    | some p =>
      simp only [ancestors, hp, List.getElem?_cons_succ] at h ⊢
      cases i with
      | zero =>
        -- The second block is the first of the ancestors of the parent, so it is the parent.
        refine ⟨start, p, rfl, hp, ?_⟩
        cases hf : fuel with
        | zero => simp [hf, ancestors] at h
        | succ fuel' =>
          rw [hf] at h
          cases hq : tree[p.parentHash]? with
          | none => simp [ancestors, hq] at h
          | some q => simp [ancestors, hq] at h; exact h.symm
      | succ i =>
        simp only [List.getElem?_cons_succ]
        exact ih h

/-- Each block of the chain of a block, after the first, is the parent of the one before. -/
theorem getElem?_succ_chainOf {h b : Hash32} {i : Nat} (hb : (chainOf tree h)[i + 1]? = some b) :
    ∃ a p, (chainOf tree h)[i]? = some a ∧ tree[a]? = some p ∧ b = p.parentHash :=
  getElem?_succ_ancestors hb

/-- A walk that meets a hash meets it within the size of the tree. -/
theorem mem_chainOf_of_mem_ancestors {fuel : Nat} {start hash : Hash32}
    (met : hash ∈ ancestors tree fuel start) : hash ∈ chainOf tree start := by
  -- Take the first place of the hash in the walk.
  have found : (ancestors tree fuel start).idxOf hash < (ancestors tree fuel start).length :=
    List.idxOf_lt_length_iff.mpr met
  have atPlace :
      (ancestors tree fuel start)[(ancestors tree fuel start).idxOf hash]? = some hash := by
    rw [List.getElem?_eq_getElem found, List.getElem_idxOf found]
  have earlier {j : Nat} (before : j < (ancestors tree fuel start).idxOf hash) :
      (ancestors tree fuel start)[j]? ≠ some hash := by
    intro atJ
    have differs := List.not_of_lt_findIdx before
    obtain ⟨_, rfl⟩ := List.getElem?_eq_some_iff.mp atJ
    simp at differs
  generalize (ancestors tree fuel start).idxOf hash = place at atPlace earlier
  -- Two equal entries before the hash would repeat it before its first place.
  have shift : ∀ t a b, a < b → b + t ≤ place →
      (ancestors tree fuel start)[a]? = (ancestors tree fuel start)[b]? →
      (ancestors tree fuel start)[a + t]? = (ancestors tree fuel start)[b + t]? := by
    intro t
    induction t with
    | zero => exact fun _ _ _ _ same => same
    | succ t ih =>
      intro a b lt le same
      have prev := ih a b lt (by omega) same
      have inside : place < (ancestors tree fuel start).length :=
        (List.getElem?_eq_some_iff.mp atPlace).1
      obtain ⟨x, xAt⟩ : ∃ x, (ancestors tree fuel start)[a + t + 1]? = some x :=
        ⟨_, List.getElem?_eq_getElem (by omega)⟩
      obtain ⟨y, yAt⟩ : ∃ y, (ancestors tree fuel start)[b + t + 1]? = some y :=
        ⟨_, List.getElem?_eq_getElem (by omega)⟩
      obtain ⟨u, p, uAt, pFound, rfl⟩ := getElem?_succ_ancestors xAt
      obtain ⟨v, q, vAt, qFound, rfl⟩ := getElem?_succ_ancestors yAt
      rw [uAt, vAt, Option.some.injEq] at prev
      subst prev
      rw [pFound, Option.some.injEq] at qFound
      subst qFound
      exact xAt.trans yAt.symm
  have distinct : ((ancestors tree fuel start).take (place + 1)).Nodup := by
    refine (List.pairwise_iff_getElem.mpr fun a b aInside inside lt equal => ?_ :
      List.Pairwise (· ≠ ·) _)
    have same : ((ancestors tree fuel start).take (place + 1))[a]? =
        ((ancestors tree fuel start).take (place + 1))[b]? := by
      rw [List.getElem?_eq_getElem aInside, List.getElem?_eq_getElem inside, equal]
    rw [List.length_take] at inside
    rw [List.getElem?_take_of_lt (by omega), List.getElem?_take_of_lt (by omega)] at same
    have moved := shift (place - b) a b lt (by omega) same
    rw [show b + (place - b) = place by omega, atPlace] at moved
    exact earlier (by omega) moved
  -- So the walk to the hash has at most as many blocks as the tree.
  have short : place + 1 ≤ tree.size := by
    have inside := (List.getElem?_eq_some_iff.mp atPlace).1
    have := ByHash.length_le_size (m := tree) distinct fun h mem => by
      obtain ⟨p, found⟩ := lookup_of_mem_ancestors (List.mem_of_mem_take mem)
      exact Std.TreeMap.mem_iff_isSome_getElem?.mpr (by simp [found])
    rw [List.length_take] at this
    omega
  have atMost := length_ancestors_le tree fuel start
  have inside := (List.getElem?_eq_some_iff.mp atPlace).1
  rw [ancestors_eq_take_of_le tree start (Nat.le_max_left fuel tree.size),
    List.getElem?_take_of_lt (by omega)] at atPlace
  rw [chainOf, ancestors_eq_take_of_le tree start (Nat.le_max_right fuel tree.size)]
  refine List.mem_of_getElem? (i := place) ?_
  rw [List.getElem?_take_of_lt (by omega)]
  exact atPlace

/-- The chain of the parent of a held block is on the chain of that block. -/
theorem mem_chainOf_of_parent {top hash : Hash32} {p : KnownPayload}
    (held : tree[top]? = some p) (onParent : hash ∈ chainOf tree p.parentHash) :
    hash ∈ chainOf tree top := by
  refine mem_chainOf_of_mem_ancestors (fuel := tree.size + 1) ?_
  rw [ancestors, held]
  exact List.mem_cons_of_mem _ onParent

/-- A block that the tree holds is on its own chain. -/
theorem mem_chainOf_self {hash : Hash32} {known : KnownPayload}
    (held : tree[hash]? = some known) : hash ∈ chainOf tree hash :=
  List.mem_of_mem_head? (chainOf_head held)

/-- The latest valid hash of a block is zero, or a valid payload of its chain.

So it is never the hash of a held block of proof of work, unless that hash is zero. -/
theorem latestValidHash_spec {h v : Hash32} (hv : latestValidHash tree h = some v) :
    v = ZERO_HASH ∨
      v ∈ chainOf tree h ∧ ∃ p, tree[v]? = some p ∧ p.valid = true ∧ p.isPow = false := by
  unfold latestValidHash at hv
  cases hl : latestValidOnChain tree h with
  | none => simp [hl] at hv
  | some w =>
    simp only [hl, Option.map_some, Option.some.injEq] at hv
    obtain ⟨hmem, hvalid⟩ := latestValidOnChain_spec hl
    cases hk : tree[w]? with
    | none => simp [hk] at hvalid
    | some p =>
      by_cases hpow : p.isPow = true
      · left
        simp only [hk, hpow, Option.any_some, ↓reduceIte] at hv
        exact hv.symm
      · right
        simp only [hk, hpow, Option.any_some, Bool.false_eq_true, ↓reduceIte] at hv
        subst hv
        exact ⟨hmem, p, hk, by simpa [hk] using hvalid, by simpa using hpow⟩

/-- The latest valid hash is that of the latest valid block, or zero for a block of proof of work.
-/
theorem latestValidHash_eq_some_iff {h v : Hash32} :
    latestValidHash tree h = some v ↔ ∃ w p, latestValidOnChain tree h = some w ∧
      tree[w]? = some p ∧ v = if p.isPow then ZERO_HASH else w := by
  unfold latestValidHash
  cases hl : latestValidOnChain tree h with
  | none => simp
  | some w =>
    obtain ⟨-, hvalid⟩ := latestValidOnChain_spec hl
    cases hk : tree[w]? with
    | none => simp [hk] at hvalid
    | some p =>
      simp only [Option.map_some, hk, Option.any_some, Option.some.injEq]
      constructor
      · rintro rfl
        exact ⟨w, p, rfl, hk, rfl⟩
      · rintro ⟨w', p', rfl, hp', rfl⟩
        rw [hk] at hp'
        cases hp'
        rfl

/-- The latest valid hash is zero when the latest valid block is of proof of work. -/
theorem latestValidHash_of_isPow {h v : Hash32} {p : KnownPayload}
    (hv : latestValidOnChain tree h = some v) (hp : tree[v]? = some p) (hPow : p.isPow = true) :
    latestValidHash tree h = some ZERO_HASH := by
  simp [latestValidHash, hv, hp, hPow]

/-- On the chain of a held block of proof of work, the most recent such block is itself. -/
theorem latestPow_of_lookup {h : Hash32} {p : KnownPayload} {totals : Nat × Nat}
    (hp : tree[h]? = some p) (hPow : p.powTotalDifficulty = some totals) :
    latestPow tree h = some totals := by
  have hc := chainOf_head (tree := tree) hp
  obtain ⟨rest, hrest⟩ : ∃ rest, chainOf tree h = h :: rest := by
    cases hch : chainOf tree h with
    | nil => simp [hch] at hc
    | cons a rest =>
      simp only [hch, List.head?_cons, Option.some.injEq] at hc
      exact ⟨rest, by rw [hc]⟩
  simp [latestPow_eq, hrest, hp, hPow]

/-- A tree that holds two distinct blocks has at least two entries. -/
theorem two_le_size_of_lookup {a b : Hash32} {p q : KnownPayload}
    (ha : tree[a]? = some p) (hb : tree[b]? = some q) (hne : a ≠ b) :
    2 ≤ tree.size :=
  ByHash.length_le_size (hashes := [a, b]) (by simp [hne]) fun _ hx =>
    Std.TreeMap.mem_iff_isSome_getElem?.mpr
      (by simp at hx; rcases hx with rfl | rfl <;> simp [ha, hb])

/-- On the chain of a held payload, the latest totals of proof of work are those of its parent.

The tree must hold the parent, as a block of proof of work. -/
theorem latestPow_of_parent {h : Hash32} {p q : KnownPayload} {totals : Nat × Nat}
    (hp : tree[h]? = some p) (hPayload : p.powTotalDifficulty = none)
    (hq : tree[p.parentHash]? = some q) (hPow : q.powTotalDifficulty = some totals) :
    latestPow tree h = some totals := by
  have hne : h ≠ p.parentHash := by
    rintro rfl
    rw [hp] at hq
    cases hq
    simp [hPayload] at hPow
  obtain ⟨n, hn⟩ : ∃ n, tree.size = n + 2 :=
    ⟨tree.size - 2, by have := two_le_size_of_lookup hp hq hne; omega⟩
  simp [latestPow_eq, chainOf, hn, ancestors, hp, hq, hPayload, hPow]

/-- The check on the chain of a held block of proof of work is the check of that block. -/
theorem chainPassesTerminalCheck_of_lookup {h : Hash32} {p : KnownPayload}
    {totalDifficulty parentTotalDifficulty : Nat} (hp : tree[h]? = some p)
    (hPow : p.powTotalDifficulty = some (totalDifficulty, parentTotalDifficulty)) :
    chainPassesTerminalCheck transition tree h =
      isTerminalPowBlock transition totalDifficulty parentTotalDifficulty := by
  simp [chainPassesTerminalCheck, latestPow_of_lookup hp hPow]

/-- The update is syncing exactly when the tree does not hold the head. -/
theorem forkchoiceUpdated_syncing_iff {result : ForkchoiceUpdate}
    (h : forkchoiceUpdated transition tree finalized state = .ok result) :
    result.payloadStatus.status = .syncing ↔ tree[state.headBlockHash]? = none := by
  unfold forkchoiceUpdated at h
  cases hp : tree[state.headBlockHash]? with
  | none =>
    simp only [hp, pure, Except.pure, Except.ok.injEq] at h
    subst h
    simp
  | some p =>
    simp only [reduceCtorEq, iff_false]
    simp only [hp] at h
    repeat' split at h
    all_goals first
      | (simp only [pure, Except.pure, Except.ok.injEq] at h; subst h; simp)
      | simp [throw, throwThe, MonadExceptOf.throw] at h

/-- A held head whose chain fails the terminal block check is invalid, with the zero hash.

The head does not change. -/
theorem forkchoiceUpdated_of_not_terminal {p : KnownPayload}
    (hp : tree[state.headBlockHash]? = some p)
    (hTerminal : chainPassesTerminalCheck transition tree state.headBlockHash = false) :
    forkchoiceUpdated transition tree finalized state =
      .ok
        { payloadStatus := { status := .invalid, latestValidHash := some ZERO_HASH }
          head := none } := by
  simp [forkchoiceUpdated, hp, hTerminal, pure, Except.pure]

/-- A head of proof of work that is not terminal is invalid, with the zero hash.

The head does not change. -/
theorem forkchoiceUpdated_of_pow_not_terminal {p : KnownPayload}
    -- The total difficulty of the head and that of its parent.
    {totalDifficulty parentTotalDifficulty : Nat}
    -- The tree holds the head as `p`.
    (hp : tree[state.headBlockHash]? = some p)
    -- The head is a block of proof of work, with these total difficulties.
    (hPow : p.powTotalDifficulty = some (totalDifficulty, parentTotalDifficulty))
    -- These total difficulties do not make the head a terminal block of proof of work.
    (hTerminal : isTerminalPowBlock transition totalDifficulty parentTotalDifficulty = false) :
    -- The update is invalid with a zero latest valid hash, and the head does not change.
    forkchoiceUpdated transition tree finalized state =
      .ok
        { payloadStatus := { status := .invalid, latestValidHash := some ZERO_HASH }
          head := none } := by
  exact forkchoiceUpdated_of_not_terminal hp
    (by rw [chainPassesTerminalCheck_of_lookup hp hPow, hTerminal])

/-- A held payload whose held parent is a proof of work block that is not terminal is invalid. -/
theorem forkchoiceUpdated_of_parent_not_terminal {p q : KnownPayload}
    -- The total difficulty of the parent and that of its own parent.
    {totalDifficulty parentTotalDifficulty : Nat}
    -- The tree holds the head as `p`.
    (hp : tree[state.headBlockHash]? = some p)
    -- The head is a payload, not a block of proof of work.
    (hPayload : p.powTotalDifficulty = none)
    -- The tree holds the parent of the head as `q`.
    (hq : tree[p.parentHash]? = some q)
    -- The parent is a block of proof of work, with its total difficulty and its parent's.
    (hPow : q.powTotalDifficulty = some (totalDifficulty, parentTotalDifficulty))
    -- These total difficulties do not make the parent a terminal block of proof of work.
    (hTerminal : isTerminalPowBlock transition totalDifficulty parentTotalDifficulty = false) :
    -- The update is invalid with a zero latest valid hash, and the head does not change.
    forkchoiceUpdated transition tree finalized state =
      .ok
        { payloadStatus := { status := .invalid, latestValidHash := some ZERO_HASH }
          head := none } :=
  forkchoiceUpdated_of_not_terminal hp
    (by simp [chainPassesTerminalCheck, latestPow_of_parent hp hPayload hq hPow, hTerminal])

/-- A valid update of a head not below the known finalized block selects that head. -/
theorem forkchoiceUpdated_valid {result : ForkchoiceUpdate}
    -- The update succeeds with `result`.
    (h : forkchoiceUpdated transition tree finalized state = .ok result)
    -- The status of `result` is valid.
    (hValid : result.payloadStatus.status = .valid)
    -- The head is not below the known finalized block.
    (hAbove : belowFinalized tree finalized state.headBlockHash = false) :
    -- The tree holds the head, and the head is valid.
    (∃ p, tree[state.headBlockHash]? = some p ∧ p.valid = true) ∧
      -- The chain of the head passes the terminal block check.
      chainPassesTerminalCheck transition tree state.headBlockHash = true ∧
      -- Once the transition block is finalized, neither the safe nor the finalized hash is zero.
      zeroAfterTransition tree finalized state = false ∧
      -- The result is valid, with the head as its latest valid hash and as the new head.
      result =
        { payloadStatus := { status := .valid, latestValidHash := some state.headBlockHash }
          head := some state.headBlockHash } ∧
      -- The safe block is zero, which stands for no block, or on the chain of the head.
      zeroOrOnChainOf tree state.headBlockHash state.safeBlockHash = true ∧
      -- The finalized block is zero, which stands for no block, or on the chain of the head.
      zeroOrOnChainOf tree state.headBlockHash state.finalizedBlockHash = true := by
  unfold forkchoiceUpdated at h
  cases hp : tree[state.headBlockHash]? with
  | none =>
    simp only [hp, pure, Except.pure, Except.ok.injEq] at h
    subst h
    simp at hValid
  | some p =>
    simp only [hp] at h
    by_cases hT : chainPassesTerminalCheck transition tree state.headBlockHash = true
    · by_cases hv : p.valid = true
      · by_cases hz : zeroAfterTransition tree finalized state = true
        · simp [hT, hv, hAbove, hz, throw, throwThe, MonadExceptOf.throw] at h
        · by_cases hc : zeroOrOnChainOf tree state.headBlockHash state.safeBlockHash = true ∧
              zeroOrOnChainOf tree state.headBlockHash state.finalizedBlockHash = true
          · simp only [hT, hv, hAbove, hz, hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
              Bool.and_self, pure, Except.pure, Except.ok.injEq] at h
            subst h
            exact ⟨⟨p, rfl, hv⟩, hT, by simpa using hz, rfl, hc.1, hc.2⟩
          · simp [hT, hv, hAbove, hz, hc, throw, throwThe, MonadExceptOf.throw] at h
      · simp only [hT, hv, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.not_false,
          pure, Except.pure, Except.ok.injEq] at h
        subst h
        simp at hValid
    · simp only [hT, Bool.not_false, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at h
      subst h
      simp at hValid

/-- A valid head below the known finalized block is valid, and the head does not change.

Its chain must pass the terminal block check.

Neither the safe nor the finalized block of the request is checked. -/
theorem forkchoiceUpdated_of_belowFinalized {p : KnownPayload}
    -- The tree holds the head as `p`.
    (hp : tree[state.headBlockHash]? = some p)
    -- The head is valid.
    (hValid : p.valid = true)
    -- The chain of the head passes the terminal block check.
    (hTerminal : chainPassesTerminalCheck transition tree state.headBlockHash = true)
    -- The head is below the known finalized block.
    (hBelow : belowFinalized tree finalized state.headBlockHash = true) :
    -- The update is valid, with the head as its latest valid hash, and the head does not change.
    forkchoiceUpdated transition tree finalized state =
      .ok
        { payloadStatus := { status := .valid, latestValidHash := some state.headBlockHash }
          head := none } := by
  simp [forkchoiceUpdated, hp, hValid, hTerminal, hBelow, pure, Except.pure]

/-- An update is valid with no new head exactly for a valid head below the known finalized block.

The chain of that head passes the terminal block check.

This is the answer of step 2, with the head as the latest valid block. -/
theorem forkchoiceUpdated_valid_none_iff {result : ForkchoiceUpdate} :
    -- The update succeeds with `result`, which is valid and applies no head, exactly when:
    (forkchoiceUpdated transition tree finalized state = .ok result ∧
        result.payloadStatus.status = .valid ∧ result.head = none) ↔
      -- The tree holds the head, and the head is valid.
      (∃ p, tree[state.headBlockHash]? = some p ∧ p.valid = true) ∧
        -- The chain of the head passes the terminal block check.
        chainPassesTerminalCheck transition tree state.headBlockHash = true ∧
        -- The head is below the known finalized block.
        belowFinalized tree finalized state.headBlockHash = true ∧
        -- The result is valid, with the head as its latest valid hash, and applies no head.
        result =
          { payloadStatus := { status := .valid, latestValidHash := some state.headBlockHash }
            head := none } := by
  unfold forkchoiceUpdated
  cases hp : tree[state.headBlockHash]? with
  | none =>
    simp [pure, Except.pure]
    rintro rfl
    simp
  | some p =>
    by_cases hT : chainPassesTerminalCheck transition tree state.headBlockHash = true
    · by_cases hv : p.valid = true
      · by_cases hb : belowFinalized tree finalized state.headBlockHash = true
        · simp only [hT, hv, hb, Bool.not_true, Bool.false_eq_true, ↓reduceIte, pure,
            Except.pure, Except.ok.injEq]
          simp only [Option.some.injEq, exists_eq_left', hv, true_and]
          constructor
          · rintro ⟨rfl, -, -⟩
            rfl
          · rintro rfl
            simp
        · by_cases hz : zeroAfterTransition tree finalized state = true
          · simp [hT, hv, hb, hz, throw, throwThe, MonadExceptOf.throw]
          · by_cases hc : zeroOrOnChainOf tree state.headBlockHash state.safeBlockHash = true ∧
                zeroOrOnChainOf tree state.headBlockHash state.finalizedBlockHash = true
            · simp [hT, hv, hb, hz, hc, pure, Except.pure]
              rintro rfl
              simp
            · simp [hT, hv, hb, hz, hc, throw, throwThe, MonadExceptOf.throw]
      · simp [hT, hv, pure, Except.pure]
        rintro rfl
        simp
    · simp [hT, pure, Except.pure]
      rintro rfl
      simp

/-- An invalid head that the tree holds is invalid, with the latest valid hash of its chain.

Its chain must pass the terminal block check. -/
theorem forkchoiceUpdated_of_invalid {p : KnownPayload}
    -- The tree holds the head as `p`.
    (hp : tree[state.headBlockHash]? = some p)
    -- The head is invalid.
    (hInvalid : p.valid = false)
    -- The chain of the head passes the terminal block check.
    (hTerminal : chainPassesTerminalCheck transition tree state.headBlockHash = true) :
    -- The update is invalid, with the latest valid hash of the chain, and the head does not change.
    forkchoiceUpdated transition tree finalized state =
      .ok
        { payloadStatus :=
            { status := .invalid
              latestValidHash := latestValidHash tree state.headBlockHash }
          head := none } := by
  simp [forkchoiceUpdated, hp, hInvalid, hTerminal, pure, Except.pure]

/-- An update of a head that the tree does not hold is syncing, and the head does not change. -/
theorem forkchoiceUpdated_of_unknown (hNone : tree[state.headBlockHash]? = none) :
    forkchoiceUpdated transition tree finalized state =
        .ok { payloadStatus := { status := .syncing, latestValidHash := none }, head := none } := by
  simp [forkchoiceUpdated, hNone, pure, Except.pure]

/-- A valid head with its safe and finalized blocks zero or on its chain becomes the head. -/
theorem forkchoiceUpdated_of_zeroOrOnChainOf {p : KnownPayload}
    -- The tree holds the head as `p`.
    (hp : tree[state.headBlockHash]? = some p)
    -- The head is valid.
    (hValid : p.valid = true)
    -- The chain of the head passes the terminal block check.
    (hTerminal : chainPassesTerminalCheck transition tree state.headBlockHash = true)
    -- The head is not below the known finalized block.
    (hAbove : belowFinalized tree finalized state.headBlockHash = false)
    -- Once the transition block is finalized, neither the safe nor the finalized hash is zero.
    (hZero : zeroAfterTransition tree finalized state = false)
    -- The safe block is zero or on the chain of the head.
    (hSafe : zeroOrOnChainOf tree state.headBlockHash state.safeBlockHash = true)
    -- The finalized block is zero or on the chain of the head.
    (hFinalized : zeroOrOnChainOf tree state.headBlockHash state.finalizedBlockHash = true) :
    -- The update is valid, with the head as its latest valid hash and as the new head.
    forkchoiceUpdated transition tree finalized state =
      .ok
        { payloadStatus := { status := .valid, latestValidHash := some state.headBlockHash }
          head := some state.headBlockHash } := by
  simp [forkchoiceUpdated, hp, hValid, hTerminal, hAbove, hZero, hSafe, hFinalized, pure,
    Except.pure]

/-- After the transition, a zero safe or finalized hash is an invalid forkchoice state. -/
theorem forkchoiceUpdated_zero_after_transition {p : KnownPayload}
    -- The tree holds the head as `p`.
    (hp : tree[state.headBlockHash]? = some p)
    -- The head is valid.
    (hValid : p.valid = true)
    -- The chain of the head passes the terminal block check.
    (hTerminal : chainPassesTerminalCheck transition tree state.headBlockHash = true)
    -- The head is not below the known finalized block.
    (hAbove : belowFinalized tree finalized state.headBlockHash = false)
    -- The transition block is finalized.
    (hTransition : transitionFinalized tree finalized = true)
    -- The safe or the finalized hash is zero.
    (hZero : state.safeBlockHash = ZERO_HASH ∨ state.finalizedBlockHash = ZERO_HASH) :
    -- The update fails with the error of an invalid forkchoice state, with those two hashes.
    forkchoiceUpdated transition tree finalized state =
      .error (.invalidForkchoiceState state.safeBlockHash state.finalizedBlockHash) := by
  have hz : zeroAfterTransition tree finalized state = true := by
    rcases hZero with hZero | hZero <;> simp [zeroAfterTransition, hTransition, hZero]
  simp [forkchoiceUpdated, hp, hValid, hTerminal, hAbove, hz, throw, throwThe,
    MonadExceptOf.throw]

/-- An update fails in one case only. -/
theorem forkchoiceUpdated_eq_error_iff {e : EngineError} :
    -- The update fails with the error `e` exactly when the parts below hold.
    forkchoiceUpdated transition tree finalized state = .error e ↔
      -- The error is that of an invalid forkchoice state, with the safe and finalized hashes.
      e = .invalidForkchoiceState state.safeBlockHash state.finalizedBlockHash ∧
        -- The tree holds the head, and the head is valid.
        ∃ p, tree[state.headBlockHash]? = some p ∧ p.valid = true ∧
          -- The chain of the head passes the terminal block check.
          chainPassesTerminalCheck transition tree state.headBlockHash = true ∧
          -- The head is not below the known finalized block.
          belowFinalized tree finalized state.headBlockHash = false ∧
          -- The transition block is finalized, and the safe or the finalized hash is zero.
          (zeroAfterTransition tree finalized state = true ∨
            -- Or the safe or the finalized block is neither zero nor on the chain of the head.
            ¬(zeroOrOnChainOf tree state.headBlockHash state.safeBlockHash = true ∧
              zeroOrOnChainOf tree state.headBlockHash state.finalizedBlockHash = true)) := by
  unfold forkchoiceUpdated
  cases hp : tree[state.headBlockHash]? with
  | none => simp [pure, Except.pure]
  | some p =>
    by_cases hT : chainPassesTerminalCheck transition tree state.headBlockHash = true
    · by_cases hv : p.valid = true
      · by_cases hb : belowFinalized tree finalized state.headBlockHash = true
        · simp [hT, hv, hb, pure, Except.pure]
        · by_cases hz : zeroAfterTransition tree finalized state = true
          · simp [hT, hv, hb, hz, throw, throwThe, MonadExceptOf.throw]
            exact eq_comm
          · by_cases hc : zeroOrOnChainOf tree state.headBlockHash state.safeBlockHash = true ∧
                zeroOrOnChainOf tree state.headBlockHash state.finalizedBlockHash = true
            · simp [hT, hv, hb, hz, hc, pure, Except.pure]
            · simp [hT, hv, hb, hz, hc, throw, throwThe, MonadExceptOf.throw]
              exact eq_comm
      · simp [hT, hv, pure, Except.pure]
    · simp [hT, pure, Except.pure]

/-- Without a known finalized block, no head is below it. -/
@[simp] theorem belowFinalized_none (h : Hash32) : belowFinalized tree none h = false := rfl

/-! ## The parameters -/

/-- The forkchoice state decodes exactly when its object holds exactly its three fields. -/
theorem forkchoiceStateOfJson_eq_ok_iff {j : Lean.Json} {s : ForkchoiceState} :
    -- The value decodes as the state `s` exactly when the parts below hold.
    forkchoiceStateOfJson j = .ok s ↔
      -- The value is an object, and `fs` are its fields whose value is not `null`.
      ∃ fs, fields "forkchoiceState" j = .ok fs ∧
        -- These fields are exactly the head, the safe and the finalized hash.
        hasExactly fs ["headBlockHash", "safeBlockHash", "finalizedBlockHash"] = true ∧
        -- The field of the head hash holds a value `head`.
        ∃ head safe finalized, fs.lookup "headBlockHash" = some head ∧
          -- The field of the safe hash holds a value `safe`.
          fs.lookup "safeBlockHash" = some safe ∧
          -- The field of the finalized hash holds a value `finalized`.
          fs.lookup "finalizedBlockHash" = some finalized ∧
          -- The value `head` decodes as 32 bytes, the head hash of `s`.
          fixedBytes "headBlockHash" 32 head true = .ok s.headBlockHash ∧
          -- The value `safe` decodes as 32 bytes, the safe hash of `s`.
          fixedBytes "safeBlockHash" 32 safe true = .ok s.safeBlockHash ∧
          -- The value `finalized` decodes as 32 bytes, the finalized hash of `s`.
          fixedBytes "finalizedBlockHash" 32 finalized true = .ok s.finalizedBlockHash := by
  unfold forkchoiceStateOfJson
  simp only [bind_ok_iff, Json.liftM_eq_ok_iff]
  constructor
  · rintro ⟨fs, hfs, h⟩
    by_cases hc : hasExactly fs ["headBlockHash", "safeBlockHash", "finalizedBlockHash"] = true
    · rw [ite_eq_left hc] at h
      simp only [bind_ok_iff, Json.liftM_eq_ok_iff, field_eq_ok_iff] at h
      obtain ⟨head, hl1, h1, hf1, safe, hl2, h2, hf2, fin, hl3, h3, hf3, hs⟩ := h
      cases hs
      exact ⟨fs, hfs, hc, head, safe, fin, hl1, hl2, hl3, hf1, hf2, hf3⟩
    -- An object with other fields fails with an invalid parameter, never with a state.
    · rw [ite_eq_right hc, bind_ok_iff] at h
      obtain ⟨_, hInvalid, -⟩ := h
      cases hInvalid
  · rintro ⟨fs, hfs, hc, head, safe, fin, hl1, hl2, hl3, hf1, hf2, hf3⟩
    refine ⟨fs, hfs, ?_⟩
    rw [ite_eq_left hc]
    simp only [bind_ok_iff, Json.liftM_eq_ok_iff, field_eq_ok_iff]
    exact ⟨head, hl1, _, hf1, safe, hl2, _, hf2, fin, hl3, _, hf3, rfl⟩

/-- The parameters are those that the decoder with the custody columns gives, without the columns.
-/
theorem forkchoiceUpdatedParams_eq_map (version : Nat) (params : Lean.Json) :
    forkchoiceUpdatedParams version params =
      (fun r => (r.1, r.2.1)) <$> forkchoiceUpdatedParamsWithCustody version params := by
  unfold forkchoiceUpdatedParams
  cases forkchoiceUpdatedParamsWithCustody version params <;> rfl

/-- The parameters decode with their custody columns exactly when they form a JSON array. -/
theorem forkchoiceUpdatedParamsWithCustody_eq_ok_iff {version : Nat} {params : Lean.Json}
    -- A result: a state, attributes or none, and custody columns or none.
    {r : ForkchoiceState × Option Lean.Json × Option (Vector UInt8 16)} :
    -- The parameters decode as `r` exactly when the parts below hold.
    forkchoiceUpdatedParamsWithCustody version params = .ok r ↔
      -- There are JSON values of the state, the attributes and the columns, and `s` and `columns`.
      ∃ stateJson attributes custody s columns,
        -- The parameters are an array of the state and then the attributes.
        ((params = .arr #[stateJson, attributes] ∨
            -- Or they are an array of the state alone, and the absent attributes read as `null`.
            params = .arr #[stateJson] ∧ attributes = .null) ∧
            -- In both of these cases the absent custody columns read as `null`.
            custody = .null ∨
          -- Or, from version 4, they are an array of the state, the attributes and the columns.
          4 ≤ version ∧ params = .arr #[stateJson, attributes, custody]) ∧
        -- The value of the state decodes as `s`.
        forkchoiceStateOfJson stateJson = .ok s ∧
        -- The value of the custody columns decodes as `columns`, and `null` gives none.
        custodyColumnsOfJson custody = .ok columns ∧
        -- The attributes are `null`, and the result is `s`, no attributes and `columns`.
        (attributes = .null ∧ r = (s, none, columns) ∨
          -- Or the attributes are an object, and the result is `s`, that object and `columns`.
          ∃ kvs, attributes = .obj kvs ∧ r = (s, some (.obj kvs), columns)) := by
  have hNull : custodyColumnsOfJson .null = .ok none := rfl
  unfold forkchoiceUpdatedParamsWithCustody
  cases params with
  | arr items =>
    obtain ⟨l⟩ := items
    match l with
    | [stateJson, attributes] =>
      cases hs : forkchoiceStateOfJson stateJson <;> cases attributes <;>
        simp [paramsArray, hs, hNull, bind, Except.bind, pure, Except.pure, eq_comm,
          and_assoc]
    | [stateJson, attributes, custody] =>
      by_cases h4 : 4 ≤ version
      · cases hs : forkchoiceStateOfJson stateJson <;> cases hc : custodyColumnsOfJson custody <;>
          cases attributes <;>
          simp [paramsArray, h4, hs, hc, bind, Except.bind, pure, Except.pure, and_assoc] <;>
          exact eq_comm
      · simp [paramsArray, h4, bind, Except.bind, pure, Except.pure]
    | [stateJson] =>
      cases hs : forkchoiceStateOfJson stateJson <;>
        simp [paramsArray, hs, hNull, bind, Except.bind, pure, Except.pure, and_assoc]
      exact eq_comm
    | [] => simp [paramsArray, bind, Except.bind, pure, Except.pure]
    | _ :: _ :: _ :: _ :: _ => simp [paramsArray, bind, Except.bind, pure, Except.pure]
  | _ => simp [paramsArray, bind, Except.bind]

/-- The parameters decode exactly when they are a JSON array of the state and the attributes. -/
theorem forkchoiceUpdatedParams_eq_ok_iff {version : Nat} {params : Lean.Json}
    -- A result: a state, and attributes or none.
    {r : ForkchoiceState × Option Lean.Json} :
    -- The parameters decode as `r` exactly when the parts below hold.
    forkchoiceUpdatedParams version params = .ok r ↔
      -- There are JSON values for the state, the attributes and the custody columns, and `s`.
      ∃ stateJson attributes custody s,
        -- The parameters are an array of the state and then the attributes.
        ((params = .arr #[stateJson, attributes] ∨
            -- Or they are an array of the state alone, and the absent attributes read as `null`.
            params = .arr #[stateJson] ∧ attributes = .null) ∧
            -- In both of these cases the absent custody columns read as `null`.
            custody = .null ∨
          -- Or, from version 4, the custody columns follow the state and the attributes.
          4 ≤ version ∧ params = .arr #[stateJson, attributes, custody]) ∧
        -- The first value decodes as the forkchoice state `s`.
        forkchoiceStateOfJson stateJson = .ok s ∧
        -- The value of the custody columns decodes.
        (∃ columns, custodyColumnsOfJson custody = .ok columns) ∧
        -- The attributes are `null`, and the result is `s` with no payload attributes.
        (attributes = .null ∧ r = (s, none) ∨
          -- Or the attributes are an object, and the result is `s` with that object.
          ∃ kvs, attributes = .obj kvs ∧ r = (s, some (.obj kvs))) := by
  rw [forkchoiceUpdatedParams_eq_map]
  constructor
  · intro h
    cases hw : forkchoiceUpdatedParamsWithCustody version params with
    | error e =>
      rw [hw] at h
      cases h
    | ok r' =>
      rw [hw] at h
      cases h
      obtain ⟨stateJson, attributes, custody, s, columns, hShape, hs, hc, hr⟩ :=
        forkchoiceUpdatedParamsWithCustody_eq_ok_iff.mp hw
      refine ⟨stateJson, attributes, custody, s, hShape, hs, ⟨columns, hc⟩, ?_⟩
      rcases hr with ⟨ha, rfl⟩ | ⟨kvs, ha, rfl⟩
      · exact .inl ⟨ha, rfl⟩
      · exact .inr ⟨kvs, ha, rfl⟩
  · rintro ⟨stateJson, attributes, custody, s, hShape, hs, ⟨columns, hc⟩, hr⟩
    have hw : forkchoiceUpdatedParamsWithCustody version params = .ok (r.1, r.2, columns) := by
      apply forkchoiceUpdatedParamsWithCustody_eq_ok_iff.mpr
      refine ⟨stateJson, attributes, custody, s, columns, hShape, hs, hc, ?_⟩
      rcases hr with ⟨ha, rfl⟩ | ⟨kvs, ha, rfl⟩
      · exact .inl ⟨ha, rfl⟩
      · exact .inr ⟨kvs, ha, rfl⟩
    rw [hw]
    rfl

/-- Payload attributes that are neither `null` nor an object are an invalid parameter.

That holds for every version and every forkchoice state that decodes.

The error comes before any rule reads the payload tree. -/
theorem forkchoiceUpdatedParams_not_object {version : Nat} {stateJson attributes : Lean.Json}
    {s : ForkchoiceState} (hs : forkchoiceStateOfJson stateJson = .ok s)
    (hNull : attributes ≠ .null) (hObj : ∀ kvs, attributes ≠ .obj kvs) :
    forkchoiceUpdatedParams version (.arr #[stateJson, attributes]) =
      .error (.invalidParams "payloadAttributes: not an object") := by
  unfold forkchoiceUpdatedParams forkchoiceUpdatedParamsWithCustody
  cases attributes <;> simp_all [paramsArray, bind, Except.bind, pure, Except.pure]

/-- From version 4, custody columns that decode leave the parameters as they are without them. -/
theorem forkchoiceUpdatedParams_custody {version : Nat} (four : 4 ≤ version)
    {stateJson attributes custody : Lean.Json} {columns : Option (Vector UInt8 16)}
    (decoded : custodyColumnsOfJson custody = .ok columns) :
    forkchoiceUpdatedParams version (.arr #[stateJson, attributes, custody]) =
      forkchoiceUpdatedParams version (.arr #[stateJson, attributes]) := by
  have hNull : custodyColumnsOfJson .null = .ok none := rfl
  cases hs : forkchoiceStateOfJson stateJson <;> cases attributes <;>
    simp [forkchoiceUpdatedParams, forkchoiceUpdatedParamsWithCustody, paramsArray, four, decoded,
      hNull, hs, bind, Except.bind, pure, Except.pure]

/-- From version 4, a request whose parameters decode gives the columns of its third value.

That value is 16 bytes, which give those columns, or `null`, which gives none. -/
theorem forkchoiceUpdatedCustody_of_decoded {version : Nat} (four : 4 ≤ version)
    {stateJson attributes custody : Lean.Json} {s : ForkchoiceState}
    {columns : Option (Vector UInt8 16)} (hs : forkchoiceStateOfJson stateJson = .ok s)
    (ha : attributes = .null ∨ ∃ kvs, attributes = .obj kvs)
    (decoded : custodyColumnsOfJson custody = .ok columns) :
    forkchoiceUpdatedCustody version (.arr #[stateJson, attributes, custody]) = columns := by
  have hp : ∃ r, forkchoiceUpdatedParamsWithCustody version
      (.arr #[stateJson, attributes, custody]) = .ok (s, r, columns) := by
    rcases ha with rfl | ⟨kvs, rfl⟩
    · exact ⟨none, forkchoiceUpdatedParamsWithCustody_eq_ok_iff.mpr
        ⟨stateJson, .null, custody, s, columns, .inr ⟨four, rfl⟩, hs, decoded, .inl ⟨rfl, rfl⟩⟩⟩
    · exact ⟨some (.obj kvs), forkchoiceUpdatedParamsWithCustody_eq_ok_iff.mpr
        ⟨stateJson, .obj kvs, custody, s, columns, .inr ⟨four, rfl⟩, hs, decoded,
          .inr ⟨kvs, rfl, rfl⟩⟩⟩
  obtain ⟨r, hp⟩ := hp
  unfold forkchoiceUpdatedCustody
  rw [hp]

/-- A request gives custody columns exactly when, from version 4, its three values decode. -/
theorem forkchoiceUpdatedCustody_eq_some_iff {version : Nat} {params : Lean.Json}
    -- The 16 bytes of custody columns.
    {columns : Vector UInt8 16} :
    -- The request gives the custody columns `columns` exactly when the parts below hold.
    forkchoiceUpdatedCustody version params = some columns ↔
      -- There are JSON values for the state, the attributes and the columns, and a state `s`.
      ∃ stateJson attributes custody s,
        -- The version is at least 4.
        4 ≤ version ∧
        -- The parameters are an array of the state, the attributes and the custody columns.
        params = .arr #[stateJson, attributes, custody] ∧
        -- The value of the state decodes as `s`.
        forkchoiceStateOfJson stateJson = .ok s ∧
        -- The attributes are `null` or an object.
        (attributes = .null ∨ ∃ kvs, attributes = .obj kvs) ∧
        -- The third value is the 16 bytes of `columns`, and not `null`.
        custodyColumnsOfJson custody = .ok (some columns) := by
  have hNull : custodyColumnsOfJson .null = .ok none := rfl
  unfold forkchoiceUpdatedCustody
  constructor
  · intro h
    split at h
    · next state attributes custody hp =>
      subst h
      obtain ⟨stateJson, attributesJson, custodyJson, s, decoded, hShape, hs, hc, hr⟩ :=
        forkchoiceUpdatedParamsWithCustody_eq_ok_iff.mp hp
      -- The columns of the third value are those of the result.
      have hcol : decoded = some columns := by
        rcases hr with ⟨-, hr⟩ | ⟨_, -, hr⟩ <;> simp only [Prod.mk.injEq] at hr <;>
          exact hr.2.2.symm
      subst hcol
      rcases hShape with ⟨-, rfl⟩ | ⟨four, rfl⟩
      · rw [hNull] at hc
        cases hc
      · refine ⟨stateJson, attributesJson, custodyJson, s, four, rfl, hs, ?_, hc⟩
        rcases hr with ⟨ha, -⟩ | ⟨kvs, ha, -⟩
        · exact .inl ha
        · exact .inr ⟨kvs, ha⟩
    · cases h
  · rintro ⟨stateJson, attributes, custody, s, four, rfl, hs, ha, hc⟩
    exact forkchoiceUpdatedCustody_of_decoded four hs ha hc

/-- Before version 4, a request gives no custody columns. -/
theorem forkchoiceUpdatedCustody_of_lt_four {version : Nat} (h : version < 4)
    (params : Lean.Json) : forkchoiceUpdatedCustody version params = none := by
  cases hc : forkchoiceUpdatedCustody version params with
  | none => rfl
  | some columns =>
    obtain ⟨-, -, -, -, four, -⟩ := forkchoiceUpdatedCustody_eq_some_iff.mp hc
    exact absurd four (Nat.not_le.mpr h)

/-- A request whose parameters do not decode gives no custody columns. -/
theorem forkchoiceUpdatedCustody_of_error {version : Nat} {params : Lean.Json} {e : EngineError}
    (h : forkchoiceUpdatedParams version params = .error e) :
    forkchoiceUpdatedCustody version params = none := by
  rw [forkchoiceUpdatedParams_eq_map] at h
  unfold forkchoiceUpdatedCustody
  split
  · next hp =>
    rw [hp] at h
    cases h
  · rfl

/-- In version 4, custody columns that decode never change the answer of the method.

The answer is the same as without them. -/
theorem forkchoiceUpdatedCall_custody {stateJson attributes custody : Lean.Json}
    {columns : Option (Vector UInt8 16)} (decoded : custodyColumnsOfJson custody = .ok columns) :
    forkchoiceUpdatedCall config transition 4 tree finalized
        (.arr #[stateJson, attributes, custody]) =
      forkchoiceUpdatedCall config transition 4 tree finalized (.arr #[stateJson, attributes]) := by
  simp only [forkchoiceUpdatedCall, forkchoiceUpdatedParams_custody (Nat.le_refl 4) decoded]

/-- Without payload attributes, every version of the method gives the same answer.

So version 4 answers as version 3. -/
theorem forkchoiceUpdatedCall_of_null {version version' : Nat} {stateJson : Lean.Json} :
    forkchoiceUpdatedCall config transition version tree finalized (.arr #[stateJson, .null]) =
      forkchoiceUpdatedCall config transition version' tree finalized
        (.arr #[stateJson, .null]) := by
  cases hs : forkchoiceStateOfJson stateJson <;>
    simp [forkchoiceUpdatedCall, forkchoiceUpdatedParams, forkchoiceUpdatedParamsWithCustody,
      paramsArray, custodyColumnsOfJson, hs, bind, Except.bind, pure, Except.pure]

/-- Version 4 with custody columns that decode and no attributes answers as version 3. -/
theorem forkchoiceUpdatedCall_four_of_null {stateJson custody : Lean.Json}
    {columns : Option (Vector UInt8 16)} (decoded : custodyColumnsOfJson custody = .ok columns) :
    forkchoiceUpdatedCall config transition 4 tree finalized (.arr #[stateJson, .null, custody]) =
      forkchoiceUpdatedCall config transition 3 tree finalized (.arr #[stateJson, .null]) := by
  rw [forkchoiceUpdatedCall_custody decoded, forkchoiceUpdatedCall_of_null]

/-- A key listed in an exact field set has a lookup entry. -/
private theorem lookup_of_hasExactly {fs : List (String × Lean.Json)} {keys : List String}
    {key : String} (exactFields : hasExactly fs keys = true) (keyListed : key ∈ keys) :
    ∃ value, fs.lookup key = some value := by
  have each := (Bool.and_eq_true_iff.mp exactFields).2
  have there := List.all_eq_true.mp each key keyListed
  obtain ⟨p, hp, same⟩ := List.any_eq_true.mp there
  cases found : fs.lookup key with
  | some value => exact ⟨value, rfl⟩
  | none =>
    have missing := List.lookup_eq_none_iff.mp found p hp
    have equal : p.1 = key := by simpa using same
    simp [equal] at missing

/-- Every field returned by `fields` has a non-null JSON value. -/
private theorem isNull_eq_false_of_fields {wire : Lean.Json} {fs : List (String × Lean.Json)}
    {key : String} {v : Lean.Json}
    (decoded : fields "payloadAttributes" wire = .ok fs) (lk : fs.lookup key = some v) :
    v.isNull = false := by
  obtain ⟨front, rest, rfl, _⟩ := List.lookup_eq_some_iff.mp lk
  have mem : (key, v) ∈ front ++ (key, v) :: rest := by simp
  cases wire <;> try cases decoded
  rename_i tree
  have eq : tree.toList.filter (fun entry => !entry.2.isNull) = front ++ (key, v) :: rest :=
    Except.ok.inj decoded
  rw [← eq] at mem
  simpa using (List.mem_filter.mp mem).2

/-- Keeping the five shared fields of an accepted V4 payload attributes object decodes as V3. -/
theorem payloadAttributesOfJson_four_to_three {wire : Lean.Json} {upper : Bool}
    {src : PayloadAttributes .glamsterdam}
    -- The raw JSON object decodes as version 4 payload attributes.
    (accepted : payloadAttributesOfJson 4 wire upper = .ok src) :
    -- The raw object has decoded fields `fs` and a V3 projection `low`.
    ∃ (fs : List (String × Lean.Json)) (low : PayloadAttributes .dencun),
      -- `fs` are the non-null fields of `wire`.
      fields "payloadAttributes" wire = .ok fs ∧
      -- Keeping only the five V3 fields decodes as `low` under version 3.
      payloadAttributesOfJson 3
        (Lean.Json.mkObj (attributesFieldsV3.map fun key => (key, (fs.lookup key).getD .null)))
        upper = .ok low ∧
      -- The timestamp matches.
      low.timestamp = src.timestamp ∧
      -- The RANDAO mix matches.
      low.prevRandao = src.prevRandao ∧
      -- The suggested fee recipient matches.
      low.suggestedFeeRecipient = src.suggestedFeeRecipient ∧
      -- The withdrawals match.
      low.withdrawals (by decide) = src.withdrawals (by decide) ∧
      -- The parent beacon block root matches.
      low.parentBeaconBlockRoot (by decide) = src.parentBeaconBlockRoot (by decide) := by
  unfold payloadAttributesOfJson at accepted
  obtain ⟨fs, decoded, accepted⟩ := Base.bind_ok_iff.mp accepted
  have fieldsOk : fields "payloadAttributes" wire = .ok fs := Base.mapError_ok_iff.mp decoded
  rw [show attributesFields 4 = attributesFieldsV4 by rfl] at accepted
  have gate : hasExactly fs attributesFieldsV4 = true := by
    by_cases good : hasExactly fs attributesFieldsV4 = true
    · exact good
    · simp [good, Json.invalid, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at accepted
  obtain ⟨t, ht⟩ := lookup_of_hasExactly gate (key := "timestamp") (by decide)
  obtain ⟨r, hr⟩ := lookup_of_hasExactly gate (key := "prevRandao") (by decide)
  obtain ⟨f, hf⟩ := lookup_of_hasExactly gate (key := "suggestedFeeRecipient") (by decide)
  obtain ⟨w, hw⟩ := lookup_of_hasExactly gate (key := "withdrawals") (by decide)
  obtain ⟨p, hp⟩ := lookup_of_hasExactly gate (key := "parentBeaconBlockRoot") (by decide)
  let pairs := [("timestamp", t), ("prevRandao", r), ("suggestedFeeRecipient", f),
    ("withdrawals", w), ("parentBeaconBlockRoot", p)]
  have distinct : pairs.Pairwise (fun a b => a.1 ≠ b.1) := by
    simp [pairs, List.pairwise_cons]
  have present : ∀ entry ∈ pairs, entry.2.isNull = false := by
    intro e mem
    simp only [pairs, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl
    · exact isNull_eq_false_of_fields fieldsOk ht
    · exact isNull_eq_false_of_fields fieldsOk hr
    · exact isNull_eq_false_of_fields fieldsOk hf
    · exact isNull_eq_false_of_fields fieldsOk hw
    · exact isNull_eq_false_of_fields fieldsOk hp
  obtain ⟨small, smallOk, perm⟩ := fields_mkObj "payloadAttributes" distinct present
  have reduced : hasExactly small attributesFieldsV3 = true := hasExactly_of_perm perm
  have lookupSmall k := lookup_of_perm perm distinct k
  let proj := Lean.Json.mkObj pairs
  have projection : proj =
      Lean.Json.mkObj (attributesFieldsV3.map fun key => (key, (fs.lookup key).getD .null)) := by
    simp [proj, pairs, attributesFieldsV3, attributesFieldsV2, attributesFieldsV1, ht, hr, hf, hw,
      hp]
  let low : PayloadAttributes .dencun :=
    { timestamp := src.timestamp, prevRandao := src.prevRandao,
      suggestedFeeRecipient := src.suggestedFeeRecipient,
      withdrawals := fun _ => src.withdrawals (by decide),
      parentBeaconBlockRoot := fun _ => src.parentBeaconBlockRoot (by decide),
      slotNumber := fun h => absurd h (by decide), targetGasLimit := fun h => absurd h (by decide) }
  refine ⟨fs, low, fieldsOk, ?_, rfl, rfl, rfl, rfl, rfl⟩
  rw [← projection]
  have decodedFields (key : String) : small.lookup key = pairs.lookup key := lookupSmall key
  have tsmall : small.lookup "timestamp" = some t := by simp [decodedFields, pairs, List.lookup]
  have rsmall : small.lookup "prevRandao" = some r := by simp [decodedFields, pairs, List.lookup]
  have fsmall : small.lookup "suggestedFeeRecipient" = some f := by
    simp [decodedFields, pairs, List.lookup]
  have wsmall : small.lookup "withdrawals" = some w := by simp [decodedFields, pairs, List.lookup]
  have psmall : small.lookup "parentBeaconBlockRoot" = some p := by
    simp [decodedFields, pairs, List.lookup]
  have ssmall : small.lookup "slotNumber" = none := by simp [decodedFields, pairs, List.lookup]
  have gsmall : small.lookup "targetGasLimit" = none := by simp [decodedFields, pairs, List.lookup]
  obtain ⟨s, hs⟩ := lookup_of_hasExactly gate (key := "slotNumber") (by decide)
  obtain ⟨g, hg⟩ := lookup_of_hasExactly gate (key := "targetGasLimit") (by decide)
  have smallLift : liftM (fields "payloadAttributes" proj) =
      (Except.ok small : Json.Decode _) := by
    change (fields "payloadAttributes" (Lean.Json.mkObj pairs)).mapError EngineError.invalidParams =
      .ok small
    rw [smallOk]
    rfl
  unfold payloadAttributesOfJson
  rw [smallLift, show attributesFields 3 = attributesFieldsV3 by rfl]
  simp only [bind, Except.bind, reduced, ↓reduceIte] at accepted ⊢
  simp only [gate, ↓reduceIte, field, optionalField, ht, hr, hf, hw, hp, hs, hg, liftM,
    pure, Except.pure] at accepted
  simp only [field, optionalField, tsmall, rsmall, fsmall, wsmall, psmall, ssmall, gsmall,
    liftM, pure, Except.pure]
  simp only [Functor.map, MonadLift.monadLift, MonadLiftT.monadLift, Except.map,
    Json.lift, Except.mapError] at accepted ⊢
  cases htime : uint64 "timestamp" t (upper := upper) <;>
    simp [htime] at accepted ⊢
  cases hprev : fixedBytes "prevRandao" 32 r (upper := upper) <;> simp [hprev] at accepted ⊢
  cases hfee : address "suggestedFeeRecipient" f <;> simp [hfee] at accepted ⊢
  cases hwithdrawals : array "withdrawals" (Execution.Rpc.withdrawal (upper := upper)) w <;>
    simp [hwithdrawals] at accepted ⊢
  cases hroot : fixedBytes "parentBeaconBlockRoot" 32 p (upper := upper) <;>
    simp [hroot] at accepted ⊢
  all_goals cases hslot : uint64 "slotNumber" s (upper := upper)
  all_goals cases hgas : uint64 "targetGasLimit" g (upper := upper)
  all_goals simp [hslot, hgas, Json.sinceOfOption,
    show Fork.shapella ≤ attributesForkOfVersion 4 by decide,
    show Fork.dencun ≤ attributesForkOfVersion 4 by decide,
    show Fork.glamsterdam ≤ attributesForkOfVersion 4 by decide,
    show Fork.shapella ≤ attributesForkOfVersion 3 by decide,
    show Fork.dencun ≤ attributesForkOfVersion 3 by decide,
    show ¬ Fork.glamsterdam ≤ attributesForkOfVersion 3 by decide, pure, Except.pure] at accepted ⊢
  cases accepted
  rfl

/-- Attributes without exactly the fields of a version of their structure do not decode at it. -/
theorem payloadAttributesOfJson_wrong_fields {v : Nat} {j : Lean.Json} {upper : Bool}
    {fs : List (String × Lean.Json)} (hf : fields "payloadAttributes" j = .ok fs)
    (hx : hasExactly fs (attributesFields v) = false) :
    payloadAttributesOfJson v j upper =
      .error (.invalidParams "payloadAttributes: wrong fields") := by
  simp [payloadAttributesOfJson, hf, hx, bind, Except.bind, Json.invalid, throw, throwThe,
    MonadExceptOf.throw]

/-- The attributes of a version of the method fail exactly when no structure that it takes decodes.

The error is then that of invalid payload attributes. -/
theorem payloadAttributesOfVersion_eq_error_iff {version : Nat} {j : Lean.Json}
    {e : EngineError} :
    payloadAttributesOfVersion version j = .error e ↔
      e = .invalidPayloadAttributes ∧
        ∀ v ∈ attributesVersions version, ∃ e', payloadAttributesOfJson v j true = .error e' := by
  unfold payloadAttributesOfVersion
  constructor
  · intro h
    split at h
    · cases h
    · next hn =>
      cases h
      refine ⟨rfl, fun v hv => ?_⟩
      have := List.findSome?_eq_none_iff.mp hn v hv
      cases hj : payloadAttributesOfJson v j true <;> simp_all [Except.toOption]
  · rintro ⟨rfl, h⟩
    split
    · next a ha =>
      obtain ⟨v, hv, hf⟩ := List.exists_of_findSome?_eq_some ha
      obtain ⟨e', he⟩ := h v hv
      simp [he, Except.toOption] at hf
    · rfl

/-- On an applied valid head, attributes whose fields fit no structure of the version fail. -/
theorem forkchoiceUpdatedCall_eq_error_of_attributes {version : Nat}
    -- The JSON value of the state, and the attributes as an object.
    {stateJson : Lean.Json} {kvs : Std.TreeMap.Raw String Lean.Json compare}
    -- The fields of the attributes, the decoded state and the status of the update.
    {fs : List (String × Lean.Json)} {s : ForkchoiceState} {status : PayloadStatus}
    -- The head that the update applies.
    {head : Hash32}
    -- The value of the state decodes as `s`.
    (hs : forkchoiceStateOfJson stateJson = .ok s)
    -- The update succeeds with `status` and applies the head `head`.
    (hf : forkchoiceUpdated transition tree finalized s =
      .ok { payloadStatus := status, head := some head })
    -- The fields of the attributes whose value is not `null` are `fs`.
    (hfs : fields "payloadAttributes" (.obj kvs) = .ok fs)
    -- For no structure that the version takes are `fs` exactly the fields of that structure.
    (hx : ∀ v ∈ attributesVersions version, hasExactly fs (attributesFields v) = false) :
    -- The call fails with invalid payload attributes, `-38003`, not the status of the head.
    forkchoiceUpdatedCall config transition version tree finalized (.arr #[stateJson, .obj kvs]) =
      .error .invalidPayloadAttributes := by
  have hm : payloadAttributesOfVersion version (.obj kvs) = .error .invalidPayloadAttributes :=
    payloadAttributesOfVersion_eq_error_iff.mpr ⟨rfl, fun v hv =>
      ⟨_, payloadAttributesOfJson_wrong_fields hfs (hx v hv)⟩⟩
  simp [forkchoiceUpdatedCall, forkchoiceUpdatedParams, forkchoiceUpdatedParamsWithCustody,
    paramsArray, custodyColumnsOfJson, hs, hf, hm, bind, Except.bind, pure, Except.pure]

/-- When the update applies no head, the payload attributes are not read.

The answer is that of the update, whatever object the attributes are. -/
theorem forkchoiceUpdatedCall_of_no_head {version : Nat}
    -- The JSON value of the state, and the attributes as an object.
    {stateJson : Lean.Json} {kvs : Std.TreeMap.Raw String Lean.Json compare}
    -- The decoded state, and the status of the update.
    {s : ForkchoiceState} {status : PayloadStatus}
    -- The value of the state decodes as `s`.
    (hs : forkchoiceStateOfJson stateJson = .ok s)
    -- The update succeeds with `status` and applies no head.
    (hf : forkchoiceUpdated transition tree finalized s =
      .ok { payloadStatus := status, head := none }) :
    -- The call answers that status, with no head and no build.
    forkchoiceUpdatedCall config transition version tree finalized (.arr #[stateJson, .obj kvs]) =
      .ok { payloadStatus := status, head := none, payloadAttributes := none } := by
  simp [forkchoiceUpdatedCall, forkchoiceUpdatedParams, forkchoiceUpdatedParamsWithCustody,
    paramsArray, custodyColumnsOfJson, hs, hf, bind, Except.bind, pure, Except.pure]

/-- An applied head is the head that the update names, and a valid block that the tree holds. -/
theorem valid_of_forkchoiceUpdated {status : PayloadStatus} {head : Hash32}
    (hf : forkchoiceUpdated transition tree finalized state =
      .ok { payloadStatus := status, head := some head }) :
    head = state.headBlockHash ∧ ∃ known, tree[head]? = some known ∧ known.valid = true := by
  unfold forkchoiceUpdated at hf
  split at hf
  · simp [pure, Except.pure] at hf
  · next p hp =>
    repeat' split at hf
    all_goals first
      | simp [pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at hf; done
      | (simp only [pure, Except.pure, Except.ok.injEq, ForkchoiceUpdate.mk.injEq,
           Option.some.injEq] at hf
         obtain ⟨-, rfl⟩ := hf
         refine ⟨rfl, p, hp, ?_⟩
         simp_all)

/-- An applied head is a head that the tree holds. -/
theorem exists_lookup_of_forkchoiceUpdated {status : PayloadStatus} {head : Hash32}
    (hf : forkchoiceUpdated transition tree finalized state =
      .ok { payloadStatus := status, head := some head }) :
    ∃ known, tree[head]? = some known :=
  let ⟨_, known, hk, _⟩ := valid_of_forkchoiceUpdated hf
  ⟨known, hk⟩

/-- An update applies only the head that it names, with its safe and finalized blocks on its chain.

Each of the two blocks may instead be the zero hash. -/
theorem zeroOrOnChainOf_of_forkchoiceUpdated {status : PayloadStatus} {head : Hash32}
    (hf : forkchoiceUpdated transition tree finalized state =
      .ok { payloadStatus := status, head := some head }) :
    head = state.headBlockHash ∧ zeroOrOnChainOf tree head state.safeBlockHash = true ∧
      zeroOrOnChainOf tree head state.finalizedBlockHash = true := by
  unfold forkchoiceUpdated at hf
  split at hf
  · simp [pure, Except.pure] at hf
  · repeat' split at hf
    all_goals first
      | simp [pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at hf; done
      | (next hc =>
          simp only [pure, Except.pure, Except.ok.injEq, ForkchoiceUpdate.mk.injEq,
            Option.some.injEq] at hf
          rw [← hf.2]
          simpa using hc)

/-- A block that is on the chain of a head and is not the zero hash is a block of that chain. -/
theorem mem_chainOf_of_zeroOrOnChainOf {head hash : Hash32}
    (h : zeroOrOnChainOf tree head hash = true)
    (nonzero : hash ≠ ZERO_HASH) : hash ∈ chainOf tree head := by
  simpa [zeroOrOnChainOf, onChainOf_eq, nonzero] using h

/-- On an applied valid head, decoded attributes give the answer of their checks against it. -/
theorem forkchoiceUpdatedCall_of_attributes {version : Nat}
    -- The JSON value of the state, and the attributes as an object.
    {stateJson : Lean.Json} {kvs : Std.TreeMap.Raw String Lean.Json compare}
    -- The decoded state, the status and head of the update, and the block of the head.
    {s : ForkchoiceState} {status : PayloadStatus} {head : Hash32} {known : KnownPayload}
    -- The decoded attributes, with the fork of their structure.
    {decoded : Σ f, PayloadAttributes f}
    -- The value of the state decodes as `s`.
    (hs : forkchoiceStateOfJson stateJson = .ok s)
    -- The update succeeds with `status` and applies the head `head`.
    (hf : forkchoiceUpdated transition tree finalized s =
      .ok { payloadStatus := status, head := some head })
    -- The tree holds the head as `known`.
    (hk : tree[head]? = some known)
    -- The attributes fit a structure that the version takes, and decode as `decoded`.
    (ha : payloadAttributesOfVersion version (.obj kvs) = .ok decoded) :
    -- The call gives the outcome of the checks of the attributes against the block of the head.
    forkchoiceUpdatedCall config transition version tree finalized (.arr #[stateJson, .obj kvs]) =
      -- A pass gives the status, the head and the attributes at their fork; a failure, its error.
      (checkAttributes config version known decoded).map
        fun attributes =>
          { payloadStatus := status, head := some head, payloadAttributes := some attributes } := by
  cases hc : checkAttributes config version known decoded <;>
    simp [forkchoiceUpdatedCall, forkchoiceUpdatedParams, forkchoiceUpdatedParamsWithCustody,
      paramsArray, custodyColumnsOfJson, hs, hf, hk, ha, hc, bind, Except.bind, pure, Except.pure,
      Except.map]

/-- Attributes move to a fork exactly when their structure is that of the fork. -/
theorem PayloadAttributes.atFork_isSome_iff {a : Σ f, PayloadAttributes f} {fork : Fork} :
    (PayloadAttributes.atFork a fork).isSome ↔ attributesForkAt fork = a.1 := by
  unfold PayloadAttributes.atFork
  split <;> simp_all

/-- A field read at another fork that has it exactly when the first does keeps its value. -/
theorem sinceValue_congr {f a b : Fork} {α : Type} (h : f ≤ a ↔ f ≤ b) (x : Since f a α) :
    sinceValue (x.congr h) = sinceValue x := by
  by_cases hb : f ≤ b
  · simp [sinceValue, Since.congr, hb, h.mpr hb]
  · simp [sinceValue, hb, mt h.mp hb]

/-- Attributes at a fork keep each field of the attributes that they come from. -/
theorem PayloadAttributes.atFork_fields {a : Σ f, PayloadAttributes f} {fork : Fork}
    -- Attributes of the fork `fork`.
    {b : PayloadAttributes fork}
    -- The attributes `a` at the fork `fork` are `b`.
    (h : PayloadAttributes.atFork a fork = some b) :
    -- The timestamp of `b` is that of `a`.
    b.timestamp = a.2.timestamp ∧
      -- The RANDAO mix of `b` is that of `a`.
      b.prevRandao = a.2.prevRandao ∧
      -- The suggested fee recipient of `b` is that of `a`.
      b.suggestedFeeRecipient = a.2.suggestedFeeRecipient ∧
      -- The withdrawals agree, each read as an option that is set from Shapella.
      sinceValue b.withdrawals = sinceValue a.2.withdrawals ∧
      -- The parent beacon block roots agree, each read as an option that is set from Dencun.
      sinceValue b.parentBeaconBlockRoot = sinceValue a.2.parentBeaconBlockRoot ∧
      -- The slot numbers agree, each read as an option that is set from Glamsterdam.
      sinceValue b.slotNumber = sinceValue a.2.slotNumber ∧
      -- The target gas limits agree, each read as an option that is set from Glamsterdam.
      sinceValue b.targetGasLimit = sinceValue a.2.targetGasLimit := by
  obtain ⟨f, a⟩ := a
  unfold PayloadAttributes.atFork at h
  split at h
  · next hf =>
    simp only [Option.some.injEq] at h
    subst h
    dsimp only at hf
    subst hf
    simp only [PayloadAttributes.ofStructure, sinceValue_congr, true_and]
  · cases h

/-- Attributes pass their checks exactly when each check holds.

The active fork at the number after the head and at their timestamp is a fork of the version.

Their structure is that of the fork, and their timestamp is above that of the head.

The result is then the attributes at that fork. -/
theorem checkAttributes_eq_ok_iff {version : Nat} {head : KnownPayload}
    {a : Σ f, PayloadAttributes f} {fork : Fork} {b : PayloadAttributes fork} :
    checkAttributes config version head a = .ok ⟨fork, b⟩ ↔
      config.activeFork (head.number + 1) a.2.timestamp.toNat = some fork ∧
        attributesTakeFork version fork = true ∧ PayloadAttributes.atFork a fork = some b ∧
        head.timestamp < a.2.timestamp.toNat := by
  constructor
  · intro h
    cases hF : config.activeFork (head.number + 1) a.2.timestamp.toNat with
    | none => simp [checkAttributes, hF, throw, throwThe, MonadExceptOf.throw] at h
    | some fork' =>
      cases hT : attributesTakeFork version fork' with
      | false =>
        simp [checkAttributes, hF, hT, bind, Except.bind, throw, throwThe,
          MonadExceptOf.throw] at h
      | true =>
        cases hA : PayloadAttributes.atFork a fork' with
        | none =>
          simp [checkAttributes, hF, hT, hA, throw, throwThe, MonadExceptOf.throw] at h
        | some b' =>
          by_cases hTime : head.timestamp < a.2.timestamp.toNat
          · simp only [checkAttributes, hF, hT, hA, hTime, bind, Except.bind, pure, Except.pure,
              reduceIte, Except.ok.injEq, Sigma.mk.injEq] at h
            obtain ⟨rfl, hb⟩ := h
            cases hb
            exact ⟨rfl, hT, hA, hTime⟩
          · simp [checkAttributes, hF, hT, hA, hTime, bind, Except.bind, throw, throwThe,
              MonadExceptOf.throw] at h
  · rintro ⟨hFork, hTake, hAt, hTime⟩
    simp [checkAttributes, hFork, hTake, hAt, hTime, pure, Except.pure]

/-- Attributes of no fork, or of a fork that the version does not take, give `-38005`. -/
theorem checkAttributes_eq_error_of_unsupportedFork {version : Nat} {head : KnownPayload}
    {a : Σ f, PayloadAttributes f}
    (h : ∀ fork, config.activeFork (head.number + 1) a.2.timestamp.toNat = some fork →
      attributesTakeFork version fork = false) :
    checkAttributes config version head a =
      .error (.unsupportedFork
        (config.activeFork (head.number + 1) a.2.timestamp.toNat)) := by
  cases hF : config.activeFork (head.number + 1) a.2.timestamp.toNat with
  | none => simp [checkAttributes, hF, throw, throwThe, MonadExceptOf.throw]
  | some fork =>
    simp [checkAttributes, hF, h fork hF, bind, Except.bind, throw, throwThe, MonadExceptOf.throw]

/-- A version takes exactly the forks from Paris to Glamsterdam whose attributes it decodes.

The structure is that of the payload attributes at the fork. -/
theorem attributesTakeFork_eq_true_iff (version : Nat) (fork : Fork) :
    attributesTakeFork version fork = true ↔
      .paris ≤ fork ∧
        attributesForkAt fork ∈ (attributesVersions version).map attributesForkOfVersion := by
  match version with
  | 0 | 1 | 2 | 3 => cases fork <;> decide
  | n + 4 => cases fork <;> simp
      [attributesTakeFork, attributesVersions, attributesForkOfVersion] <;> decide

/-- Some version of the method takes a fork exactly when the fork is from Paris to Glamsterdam. -/
theorem exists_attributesTakeFork_iff (fork : Fork) :
    (∃ version, attributesTakeFork version fork = true) ↔ .paris ≤ fork := by
  constructor
  · rintro ⟨version, h⟩
    exact ((attributesTakeFork_eq_true_iff version fork).mp h).1
  · intro hLow
    cases fork <;> first
      | exact absurd hLow (by decide)
      | exact ⟨1, rfl⟩
      | exact ⟨2, rfl⟩
      | exact ⟨3, rfl⟩
      | exact ⟨4, rfl⟩

/-- A version other than 2 takes only forks whose structure is the one structure that it takes.

So only version 2 can give `-38003` for the structure at the fork. -/
theorem attributesForkAt_of_attributesTakeFork {version : Nat} (hv : version ≠ 2) {fork : Fork}
    (h : attributesTakeFork version fork = true) :
    attributesForkAt fork = attributesForkOfVersion version := by
  have hmem := ((attributesTakeFork_eq_true_iff version fork).mp h).2
  match version, hv with
  | 0, _ | 1, _ | 3, _ | _ + 4, _ => simpa [attributesVersions] using hmem

/-- Attributes of a fork of the version, whose structure is not that of the fork, give `-38003`.

Only version 2 takes two structures, so only it can fail this way. -/
theorem checkAttributes_eq_error_of_wrong_structure {version : Nat} {head : KnownPayload}
    {a : Σ f, PayloadAttributes f} {fork : Fork}
    (hFork : config.activeFork (head.number + 1) a.2.timestamp.toNat = some fork)
    (hTake : attributesTakeFork version fork = true) (hAt : attributesForkAt fork ≠ a.1) :
    checkAttributes config version head a = .error .invalidPayloadAttributes := by
  have hNone : PayloadAttributes.atFork a fork = none := by
    simpa using mt PayloadAttributes.atFork_isSome_iff.mp hAt
  simp [checkAttributes, hFork, hTake, hNone, throw, throwThe,
    MonadExceptOf.throw]

/-- Attributes that pass the other checks, with a timestamp not above the head's, give `-38003`. -/
theorem checkAttributes_eq_error_of_not_after_head {version : Nat} {head : KnownPayload}
    {a : Σ f, PayloadAttributes f} {fork : Fork} {b : PayloadAttributes fork}
    (hFork : config.activeFork (head.number + 1) a.2.timestamp.toNat = some fork)
    (hTake : attributesTakeFork version fork = true)
    (hAt : PayloadAttributes.atFork a fork = some b)
    (hTime : a.2.timestamp.toNat ≤ head.timestamp) :
    checkAttributes config version head a = .error .invalidPayloadAttributes := by
  have hNot : ¬ head.timestamp < a.2.timestamp.toNat := Nat.not_lt.mpr hTime
  simp [checkAttributes, hFork, hTake, hAt, hNot, bind, Except.bind, throw, throwThe,
    MonadExceptOf.throw]

/-! ## The writers -/

/-- The decoder of the forkchoice state reads back the JSON of every state. -/
theorem forkchoiceStateOfJson_json (state : ForkchoiceState) :
    forkchoiceStateOfJson (forkchoiceStateJson state) = .ok state := by
  have hd : [("headBlockHash", dataJson state.headBlockHash.toList),
      ("safeBlockHash", dataJson state.safeBlockHash.toList),
      ("finalizedBlockHash", dataJson state.finalizedBlockHash.toList)].Pairwise
      fun a b => a.1 ≠ b.1 := by simp
  obtain ⟨fs, hfs, hp⟩ := fields_mkObj "forkchoiceState" hd
    (by simp [dataJson])
  refine forkchoiceStateOfJson_eq_ok_iff.mpr ⟨fs, hfs, hasExactly_of_perm hp,
    dataJson state.headBlockHash.toList, dataJson state.safeBlockHash.toList,
    dataJson state.finalizedBlockHash.toList,
    lookup_of_mem (hp.pairwise_iff (fun h => Ne.symm h) |>.mpr hd) (hp.mem_iff.mpr (by simp)),
    lookup_of_mem (hp.pairwise_iff (fun h => Ne.symm h) |>.mpr hd) (hp.mem_iff.mpr (by simp)),
    lookup_of_mem (hp.pairwise_iff (fun h => Ne.symm h) |>.mpr hd) (hp.mem_iff.mpr (by simp)),
    fixedBytes_dataJson _ _ _, fixedBytes_dataJson _ _ _, fixedBytes_dataJson _ _ _⟩

/-- The pairs of the JSON of payload attributes: those of the fields that their fork has. -/
private def attributePairs {fork : Fork} (a : PayloadAttributes fork) :
    List (String × Lean.Json) :=
  [("timestamp", quantityJson a.timestamp.toNat), ("prevRandao", dataJson a.prevRandao.toList),
      ("suggestedFeeRecipient", dataJson a.suggestedFeeRecipient.toList)] ++
    (if h : .shapella ≤ fork then [("withdrawals", listJson withdrawalJson (a.withdrawals h))]
      else []) ++
    (if h : .dencun ≤ fork then
      [("parentBeaconBlockRoot", dataJson (a.parentBeaconBlockRoot h).toList)] else []) ++
    (if h : .glamsterdam ≤ fork then
      [("slotNumber", quantityJson (a.slotNumber h).toNat),
        ("targetGasLimit", quantityJson (a.targetGasLimit h).toNat)] else [])

/-- The JSON of payload attributes is the object of their pairs. -/
private theorem payloadAttributesJson_eq {fork : Fork} (a : PayloadAttributes fork) :
    payloadAttributesJson a = Lean.Json.mkObj (attributePairs a) := rfl

/-- The pairs of the JSON of payload attributes have distinct names. -/
private theorem attributePairs_distinct {fork : Fork} (a : PayloadAttributes fork) :
    (attributePairs a).Pairwise fun x y => x.1 ≠ y.1 := by
  unfold attributePairs
  by_cases h1 : Fork.shapella ≤ fork <;> by_cases h2 : Fork.dencun ≤ fork <;>
    by_cases h3 : Fork.glamsterdam ≤ fork <;> simp [h1, h2, h3]

/-- No pair of the JSON of payload attributes is `null`. -/
private theorem attributePairs_present {fork : Fork} (a : PayloadAttributes fork) :
    ∀ x ∈ attributePairs a, x.2.isNull = false := by
  unfold attributePairs
  by_cases h1 : Fork.shapella ≤ fork <;> by_cases h2 : Fork.dencun ≤ fork <;>
    by_cases h3 : Fork.glamsterdam ≤ fork <;>
    simp [h1, h2, h3, dataJson, quantityJson, listJson]

/-- When a version has the fork of the attributes, its fields are the names of the pairs. -/
private theorem attributesFields_eq {fork : Fork} (a : PayloadAttributes fork) {v : Nat}
    (hv : attributesForkOfVersion v = attributesForkAt fork) :
    attributesFields v = (attributePairs a).map Prod.fst := by
  have h1 := shapella_le_attributesForkAt_iff fork
  have h2 := dencun_le_attributesForkAt_iff fork
  have h3 := glamsterdam_le_attributesForkAt_iff fork
  rw [← hv] at h1 h2 h3
  unfold attributePairs
  rcases v with _ | _ | _ | _ | n <;>
    simp (config := {decide := true}) [attributesForkOfVersion] at h1 h2 h3 <;>
    simp [attributesFields, attributesFieldsV1, attributesFieldsV2, attributesFieldsV3,
      attributesFieldsV4, h1, h2, h3]

/-- The withdrawals read from the pairs of attributes are the option the attributes give. -/
private theorem attributePairs_lookup_withdrawals {fork : Fork} (a : PayloadAttributes fork) :
    (attributePairs a).lookup "withdrawals" =
      (sinceValue a.withdrawals).map (listJson withdrawalJson) := by
  unfold attributePairs
  by_cases h : Fork.shapella ≤ fork
  · simp [h, sinceValue, List.lookup]
  · simp only [sinceValue, h, dite_false, Option.map_none]
    simp
    rintro k b (⟨rfl, _⟩ | ⟨_, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩) <;> decide

/-- The parent beacon block root read from the pairs of attributes is the option they give. -/
private theorem attributePairs_lookup_beacon {fork : Fork} (a : PayloadAttributes fork) :
    (attributePairs a).lookup "parentBeaconBlockRoot" =
      (sinceValue a.parentBeaconBlockRoot).map (dataJson ·.toList) := by
  by_cases h : Fork.dencun ≤ fork
  · rw [lookup_of_mem (attributePairs_distinct a) (k := "parentBeaconBlockRoot")
      (v := dataJson (a.parentBeaconBlockRoot h).toList) (by simp [attributePairs, h])]
    simp [sinceValue, h]
  · unfold attributePairs
    simp only [sinceValue, h, dite_false, Option.map_none]
    simp
    rintro k b (⟨rfl, _⟩ | ⟨_, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩) <;> decide

/-- The slot number read from the pairs of attributes is the option they give. -/
private theorem attributePairs_lookup_slot {fork : Fork} (a : PayloadAttributes fork) :
    (attributePairs a).lookup "slotNumber" =
      (sinceValue a.slotNumber).map (quantityJson ·.toNat) := by
  by_cases h : Fork.glamsterdam ≤ fork
  · rw [lookup_of_mem (attributePairs_distinct a) (k := "slotNumber")
      (v := quantityJson (a.slotNumber h).toNat) (by simp [attributePairs, h])]
    simp [sinceValue, h]
  · unfold attributePairs
    simp only [sinceValue, h, dite_false, Option.map_none]
    simp
    rintro k b (⟨rfl, _⟩ | ⟨rfl, _⟩) <;> decide

/-- The target gas limit read from the pairs of attributes is the option they give. -/
private theorem attributePairs_lookup_target {fork : Fork} (a : PayloadAttributes fork) :
    (attributePairs a).lookup "targetGasLimit" =
      (sinceValue a.targetGasLimit).map (quantityJson ·.toNat) := by
  by_cases h : Fork.glamsterdam ≤ fork
  · rw [lookup_of_mem (attributePairs_distinct a) (k := "targetGasLimit")
      (v := quantityJson (a.targetGasLimit h).toNat) (by simp [attributePairs, h])]
    simp [sinceValue, h]
  · unfold attributePairs
    simp only [sinceValue, h, dite_false, Option.map_none]
    simp
    rintro k b (⟨rfl, _⟩ | ⟨rfl, _⟩) <;> decide

/-- A field from a fork is present in the option that it gives exactly when the fork has it. -/
private theorem isSome_sinceValue {f fork : Fork} {α : Type} (x : Since f fork α) :
    (sinceValue x).isSome ↔ f ≤ fork := by
  unfold sinceValue
  by_cases h : f ≤ fork <;> simp [h]

/-- The decoder of a version reads back the JSON of attributes at a fork of that version. -/
private theorem payloadAttributesOfJson_json {fork : Fork} (a : PayloadAttributes fork) {v : Nat}
    {upper : Bool}
    -- Version `v` of the structure is that of the attributes at `fork`.
    (hv : attributesForkOfVersion v = attributesForkAt fork) :
    -- The decoder of version `v` reads the JSON of `a` back as attributes `c`.
    ∃ c, payloadAttributesOfJson v (payloadAttributesJson a) upper = .ok c ∧
      -- The timestamp of `c` is that of `a`.
      c.timestamp = a.timestamp ∧
      -- The RANDAO mix of `c` is that of `a`.
      c.prevRandao = a.prevRandao ∧
      -- The suggested fee recipient of `c` is that of `a`.
      c.suggestedFeeRecipient = a.suggestedFeeRecipient ∧
      -- The withdrawals agree, each read as an option that is set from Shapella.
      sinceValue c.withdrawals = sinceValue a.withdrawals ∧
      -- The parent beacon block roots agree, each read as an option that is set from Dencun.
      sinceValue c.parentBeaconBlockRoot = sinceValue a.parentBeaconBlockRoot ∧
      -- The slot numbers agree, each read as an option that is set from Glamsterdam.
      sinceValue c.slotNumber = sinceValue a.slotNumber ∧
      -- The target gas limits agree, each read as an option that is set from Glamsterdam.
      sinceValue c.targetGasLimit = sinceValue a.targetGasLimit := by
  have hd := attributePairs_distinct a
  obtain ⟨fs, hfs, hp⟩ := fields_mkObj "payloadAttributes" hd (attributePairs_present a)
  have lk := lookup_of_perm hp hd
  have hex : hasExactly fs (attributesFields v) = true := by
    rw [attributesFields_eq a hv]
    exact hasExactly_of_perm hp
  have r1 : field "payloadAttributes" fs "timestamp" = .ok (quantityJson a.timestamp.toNat) :=
    field_of_perm hp hd (by simp [attributePairs])
  have r2 : field "payloadAttributes" fs "prevRandao" = .ok (dataJson a.prevRandao.toList) :=
    field_of_perm hp hd (by simp [attributePairs])
  have r3 : field "payloadAttributes" fs "suggestedFeeRecipient" =
      .ok (dataJson a.suggestedFeeRecipient.toList) :=
    field_of_perm hp hd (by simp [attributePairs])
  have o1 : optionalField fs "withdrawals" (array "withdrawals" (withdrawal (upper := upper))) =
      Except.ok (sinceValue a.withdrawals) := by
    unfold optionalField
    rw [lk, attributePairs_lookup_withdrawals]
    cases hw : sinceValue a.withdrawals with
    | none => rfl
    | some ws =>
      simp only [Option.map_some]
      rw [Execution.Rpc.array_withdrawal_listJson]
      rfl
  have o2 : optionalField fs "parentBeaconBlockRoot"
      (fixedBytes "parentBeaconBlockRoot" 32 (upper := upper)) =
      Except.ok (sinceValue a.parentBeaconBlockRoot) := by
    unfold optionalField
    rw [lk, attributePairs_lookup_beacon]
    cases hw : sinceValue a.parentBeaconBlockRoot with
    | none => rfl
    | some ws =>
      simp only [Option.map_some]
      rw [fixedBytes_dataJson]
      rfl
  have o3 : optionalField fs "slotNumber" (uint64 "slotNumber" (upper := upper)) =
      Except.ok (sinceValue a.slotNumber) := by
    unfold optionalField
    rw [lk, attributePairs_lookup_slot]
    cases hw : sinceValue a.slotNumber with
    | none => rfl
    | some ws =>
      simp only [Option.map_some]
      rw [uint64_toDigits]
      rfl
  have o4 : optionalField fs "targetGasLimit" (uint64 "targetGasLimit" (upper := upper)) =
      Except.ok (sinceValue a.targetGasLimit) := by
    unfold optionalField
    rw [lk, attributePairs_lookup_target]
    cases hw : sinceValue a.targetGasLimit with
    | none => rfl
    | some ws =>
      simp only [Option.map_some]
      rw [uint64_toDigits]
      rfl
  have s1 := shapella_le_attributesForkAt_iff fork
  have s2 := dencun_le_attributesForkAt_iff fork
  have s3 := glamsterdam_le_attributesForkAt_iff fork
  rw [← hv] at s1 s2 s3
  obtain ⟨x1, hx1⟩ := exists_sinceOfOption_iff (what := "withdrawals") |>.mpr
    ((isSome_sinceValue a.withdrawals).trans s1.symm)
  obtain ⟨x2, hx2⟩ := exists_sinceOfOption_iff (what := "parentBeaconBlockRoot") |>.mpr
    ((isSome_sinceValue a.parentBeaconBlockRoot).trans s2.symm)
  obtain ⟨x3, hx3⟩ := exists_sinceOfOption_iff (what := "slotNumber") |>.mpr
    ((isSome_sinceValue a.slotNumber).trans s3.symm)
  obtain ⟨x4, hx4⟩ := exists_sinceOfOption_iff (what := "targetGasLimit") |>.mpr
    ((isSome_sinceValue a.targetGasLimit).trans s3.symm)
  unfold payloadAttributesOfJson
  rw [payloadAttributesJson_eq]
  simp only [hfs, liftM_ok, Base.ok_bind]
  rw [ite_eq_left hex]
  simp only [r1, r2, r3, o1, o2, o3, o4, hx1, hx2, hx3, hx4, liftM_ok, Base.ok_bind,
    uint64_toDigits, fixedBytes_dataJson, address_dataJson]
  exact ⟨_, rfl, rfl, rfl, rfl, sinceValue_of_sinceOfOption hx1, sinceValue_of_sinceOfOption hx2,
    sinceValue_of_sinceOfOption hx3, sinceValue_of_sinceOfOption hx4⟩

/-- Two fields from a fork that give the same option are equal. -/
private theorem since_ext {f fork : Fork} {α : Type} {x y : Since f fork α}
    (h : sinceValue x = sinceValue y) : x = y := by
  by_cases hf : f ≤ fork
  · simp only [sinceValue, hf, dite_true, Option.some.injEq] at h
    rw [Since.eq_const hf x, Since.eq_const hf y, h]
  · exact Since.eq_of_not_le hf x y

/-- Attributes of a structure that agree field by field with those of a fork are those at it. -/
private theorem atFork_eq_some {fork : Fork} (a : PayloadAttributes fork)
    -- Attributes with the fork of their structure.
    (b : Σ f, PayloadAttributes f)
    -- The structure of `b` is that of the attributes at `fork`.
    (hb : b.1 = attributesForkAt fork)
    -- The timestamp of `b` is that of `a`.
    (e1 : b.2.timestamp = a.timestamp)
    -- The RANDAO mix of `b` is that of `a`.
    (e2 : b.2.prevRandao = a.prevRandao)
    -- The suggested fee recipient of `b` is that of `a`.
    (e3 : b.2.suggestedFeeRecipient = a.suggestedFeeRecipient)
    -- The withdrawals agree, each read as an option that is set from Shapella.
    (e4 : sinceValue b.2.withdrawals = sinceValue a.withdrawals)
    -- The parent beacon block roots agree, each read as an option that is set from Dencun.
    (e5 : sinceValue b.2.parentBeaconBlockRoot = sinceValue a.parentBeaconBlockRoot)
    -- The slot numbers agree, each read as an option that is set from Glamsterdam.
    (e6 : sinceValue b.2.slotNumber = sinceValue a.slotNumber)
    -- The target gas limits agree, each read as an option that is set from Glamsterdam.
    (e7 : sinceValue b.2.targetGasLimit = sinceValue a.targetGasLimit) :
    -- The attributes `b` at `fork` are `a`.
    PayloadAttributes.atFork b fork = some a := by
  obtain ⟨b', hb'⟩ := Option.isSome_iff_exists.mp
    (PayloadAttributes.atFork_isSome_iff.mpr hb.symm)
  rw [hb']
  obtain ⟨f1, f2, f3, f4, f5, f6, f7⟩ := PayloadAttributes.atFork_fields hb'
  congr 1
  cases a
  cases b'
  simp only [PayloadAttributes.mk.injEq]
  exact ⟨f1.trans e1, f2.trans e2, f3.trans e3, since_ext (f4.trans e4), since_ext (f5.trans e5),
    since_ext (f6.trans e6), since_ext (f7.trans e7)⟩

/-- A version of the method reads back the JSON of attributes whose structure it takes.

The structure of the fork of the attributes must be one that the version takes.

The attributes read back are those of that structure, and at the fork they are the attributes. -/
theorem payloadAttributesOfVersion_json {fork : Fork} (a : PayloadAttributes fork)
    {version : Nat}
    (takes : ∃ v ∈ attributesVersions version, attributesForkOfVersion v = attributesForkAt fork) :
    ∃ b, payloadAttributesOfVersion version (payloadAttributesJson a) = .ok b ∧
      PayloadAttributes.atFork b fork = some a := by
  obtain ⟨v, hmem, hv⟩ := takes
  obtain ⟨c, hc, e1, e2, e3, e4, e5, e6, e7⟩ := payloadAttributesOfJson_json (upper := true) a hv
  refine ⟨⟨attributesForkOfVersion v, c⟩, ?_,
    atFork_eq_some a ⟨attributesForkOfVersion v, c⟩ hv e1 e2 e3 e4 e5 e6 e7⟩
  unfold payloadAttributesOfVersion
  by_cases h2 : version = 2
  · subst h2
    simp only [attributesVersions, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl
    · simp [attributesVersions, hc, Except.toOption]
    · -- Version 1 of the structure fails on an object with the four fields of version 2.
      obtain ⟨fs, hfs, hp⟩ := fields_mkObj "payloadAttributes" (attributePairs_distinct a)
        (attributePairs_present a)
      have hex : hasExactly fs (attributesFields 2) = true := by
        rw [attributesFields_eq a hv]
        exact hasExactly_of_perm hp
      have hne : hasExactly fs (attributesFields 1) = false := by
        cases h : hasExactly fs (attributesFields 1)
        · rfl
        · simp only [hasExactly, Bool.and_eq_true, beq_iff_eq] at hex h
          simp [attributesFields, attributesFieldsV1, attributesFieldsV2] at hex h
          omega
      have hfail := payloadAttributesOfJson_wrong_fields (v := 1) (upper := true)
        (j := payloadAttributesJson a) (by rw [payloadAttributesJson_eq]; exact hfs) hne
      simp [attributesVersions, List.findSome?, hfail, hc, Except.toOption]
  · have hl : attributesVersions version = [version] := by
      unfold attributesVersions
      split
      · exact absurd rfl h2
      · rfl
    rw [hl] at hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    subst hmem
    simp [hl, hc, Except.toOption]

/-- The decoder of the custody columns reads back the columns that the writer writes, or none. -/
theorem custodyColumnsOfJson_json (custody : Option (Vector UInt8 16)) :
    custodyColumnsOfJson (optionJson (dataJson ·.toList) custody) = .ok custody := by
  cases custody with
  | none => rfl
  | some c =>
    simp only [optionJson, custodyColumnsOfJson, dataJson, fixedBytes_hexString, liftM_ok]
    rfl

/-- The decoder of the parameters reads back the state and the JSON of the attributes.

From version 4 this holds whatever custody columns follow. -/
theorem forkchoiceUpdatedParams_json {fork : Fork} (version : Nat) (state : ForkchoiceState)
    (attributes : Option (PayloadAttributes fork)) (custody : Option (Vector UInt8 16)) :
    forkchoiceUpdatedParams version (forkchoiceUpdatedParamsJson version state attributes custody) =
      .ok (state, attributes.map payloadAttributesJson) := by
  -- The attributes are `null` when there are none, and an object otherwise.
  have hlast : optionJson payloadAttributesJson attributes = .null ∧
        (state, attributes.map payloadAttributesJson) = (state, none) ∨
      ∃ kvs, optionJson payloadAttributesJson attributes = .obj kvs ∧
        (state, attributes.map payloadAttributesJson) = (state, some (.obj kvs)) := by
    cases attributes with
    | none => exact Or.inl ⟨rfl, rfl⟩
    | some a =>
      obtain ⟨kvs, hk⟩ : ∃ kvs, payloadAttributesJson a = .obj kvs :=
        ⟨_, Base.Toolchain.Json.mkObj_eq _⟩
      exact Or.inr ⟨kvs, hk, by simp [hk]⟩
  unfold forkchoiceUpdatedParamsJson
  rw [forkchoiceUpdatedParams_eq_ok_iff]
  by_cases h4 : 4 ≤ version
  · refine ⟨forkchoiceStateJson state, optionJson payloadAttributesJson attributes,
      optionJson (dataJson ·.toList) custody, state, Or.inr ⟨h4, by simp [h4]⟩,
      forkchoiceStateOfJson_json state, ⟨custody, custodyColumnsOfJson_json custody⟩, hlast⟩
  · exact ⟨forkchoiceStateJson state, optionJson payloadAttributesJson attributes, .null, state,
      Or.inl ⟨Or.inl (by simp [h4]), rfl⟩, forkchoiceStateOfJson_json state, ⟨none, rfl⟩, hlast⟩

/-- The status of every answer of an update is valid, invalid or syncing. -/
private theorem forkchoiceUpdated_status {result : ForkchoiceUpdate}
    (h : forkchoiceUpdated transition tree finalized state = .ok result) :
    result.payloadStatus.status = .valid ∨ result.payloadStatus.status = .invalid ∨
      result.payloadStatus.status = .syncing := by
  unfold forkchoiceUpdated at h
  repeat' split at h
  all_goals first
    | (simp only [pure, Except.pure, Except.ok.injEq] at h; subst h; simp)
    | simp [throw, throwThe, MonadExceptOf.throw] at h

/-- An answer of a call comes from its update, and names a build only with attributes that pass. -/
theorem forkchoiceUpdatedCall_ok_cases {version : Nat} {params : Lean.Json}
    -- An answer: a status, a head and the attributes of a build.
    {r : ForkchoiceUpdatedAnswer}
    -- The call succeeds with `r`.
    (h : forkchoiceUpdatedCall config transition version tree finalized params = .ok r) :
    -- There are a state, attributes, a status and a head, as below.
    ∃ state attributes status head,
      -- The parameters decode as the state and the attributes.
      forkchoiceUpdatedParams version params = .ok (state, attributes) ∧
      -- The update of the state succeeds with the status and the head.
      forkchoiceUpdated transition tree finalized state = .ok { payloadStatus := status, head } ∧
      -- The status of `r` is that of the update.
      r.payloadStatus = status ∧
      -- The answer carries the head of the update and no attributes.
      (r.head = head ∧ r.payloadAttributes = none ∨
        -- Or the parameters hold attributes `j`, and the update applies a head `h'`.
        ∃ j h' known decoded a, attributes = some j ∧ head = some h' ∧
          -- The attributes `j` fit a structure that the version takes, and decode as `decoded`.
          payloadAttributesOfVersion version j = .ok decoded ∧
          -- The tree holds the head `h'` as `known`.
          tree[h']? = some known ∧
          -- The attributes pass their checks against `known`, which give `a` at their fork.
          checkAttributes config version known decoded = .ok a ∧
          -- The answer is the status, the head `h'` and the attributes `a`.
          r = { payloadStatus := status, head := some h', payloadAttributes := some a }) := by
  unfold forkchoiceUpdatedCall at h
  cases hp : forkchoiceUpdatedParams version params with
  | error e => simp [hp, bind, Except.bind] at h
  | ok pr =>
    obtain ⟨state, attributes⟩ := pr
    cases hf : forkchoiceUpdated transition tree finalized state with
    | error e => simp [hp, hf, bind, Except.bind] at h
    | ok pr2 =>
      obtain ⟨status, head⟩ := pr2
      simp only [hp, hf, bind, Except.bind] at h
      refine ⟨state, attributes, status, head, rfl, hf, ?_⟩
      rcases attributes with _ | j
      · simp only [pure, Except.pure, Except.ok.injEq] at h
        subst h
        simp
      rcases head with _ | h'
      · simp only [pure, Except.pure, Except.ok.injEq] at h
        subst h
        simp
      cases hd : payloadAttributesOfVersion version j with
      | error e => simp [hd] at h
      | ok v =>
        cases hk : tree[h']? with
        | none =>
          simp only [hd, hk, pure, Except.pure, Except.ok.injEq] at h
          subst h
          simp
        | some known =>
          cases hc : checkAttributes config version known v with
          | error e => simp [hd, hk, hc] at h
          | ok a =>
            simp only [hd, hk, hc, pure, Except.pure, Except.ok.injEq] at h
            subst h
            exact ⟨rfl, Or.inr ⟨j, h', known, v, a, rfl, rfl, hd, hk, hc, rfl⟩⟩

/-- Every answer of a call has a status of the three that step 9 allows. -/
theorem forkchoiceUpdatedCall_status {version : Nat} {params : Lean.Json}
    {r : ForkchoiceUpdatedAnswer}
    (h : forkchoiceUpdatedCall config transition version tree finalized params = .ok r) :
    r.payloadStatus.status = .valid ∨ r.payloadStatus.status = .invalid ∨
      r.payloadStatus.status = .syncing := by
  obtain ⟨_, _, status, head, -, hf, h1, -⟩ := forkchoiceUpdatedCall_ok_cases h
  rw [h1]
  exact forkchoiceUpdated_status hf

/-- The response of a call names a build exactly when the call starts one. -/
theorem forkchoiceUpdatedResponse_payloadId {version : Nat} {params : Lean.Json}
    -- An answer: a status, a head and the attributes of a build.
    {r : ForkchoiceUpdatedAnswer}
    -- The ID of a build.
    {id : PayloadId}
    -- The call succeeds with `r`.
    (h : forkchoiceUpdatedCall config transition version tree finalized params = .ok r) :
    -- The response of `r` names the build `id` exactly when the parts below hold.
    (forkchoiceUpdatedResponse r).payloadId = some id ↔
      -- There are a state, attributes, a status, a head and its block, and decoded attributes.
      ∃ state j status head known decoded a,
        -- The parameters decode as the state and the attributes `j`.
        forkchoiceUpdatedParams version params = .ok (state, some j) ∧
        -- The update of the state succeeds with the status, and applies the head `head`.
        forkchoiceUpdated transition tree finalized state =
          .ok { payloadStatus := status, head := some head } ∧
        -- The tree holds the head as `known`.
        tree[head]? = some known ∧
        -- The attributes `j` fit a structure that the version takes, and decode as `decoded`.
        payloadAttributesOfVersion version j = .ok decoded ∧
        -- The attributes pass their checks against `known`, which give `a` at their fork.
        checkAttributes config version known decoded = .ok a ∧
        -- The ID is that of the head and the attributes at their fork.
        id = payloadId head a.2 := by
  constructor
  · intro hid
    obtain ⟨state, attributes, status, head, hp, hf, h1, h2 | ⟨j, h', known, decoded, a, rfl, rfl,
      hd, hk, hc, rfl⟩⟩ := forkchoiceUpdatedCall_ok_cases h
    · simp [forkchoiceUpdatedResponse, h2.2] at hid
    · simp only [forkchoiceUpdatedResponse, Option.bind_some, Option.map_some, Option.some.injEq]
        at hid
      exact ⟨state, j, status, h', known, decoded, a, hp, hf, hk, hd, hc, hid.symm⟩
  · rintro ⟨state, j, status, head, known, decoded, a, hp, hf, hk, hd, hc, rfl⟩
    simp only [forkchoiceUpdatedCall, hp, hf, hk, hd, hc, bind, Except.bind, pure,
      Except.pure] at h
    cases h
    rfl

/-- The decoder of a forkchoice response reads back the JSON of every response it allows.

The status must be valid, invalid or syncing. -/
theorem forkchoiceUpdatedResponseOfJson_json (s : PayloadStatus) (e : Option String)
    (id : Option PayloadId) (h : s.status.restricted = true) :
    forkchoiceUpdatedResponseOfJson (forkchoiceUpdatedResponseJson s e id) = .ok (s, e, id) := by
  have hd : [("payloadStatus", Json.payloadStatusJson s e),
      ("payloadId", optionJson (dataJson ·.toList) id)].Pairwise fun a b => a.1 ≠ b.1 := by simp
  obtain ⟨fs, hfs, hp⟩ := EthLib.Serialization.JsonRpc.fields_mkObj_filter
    "forkchoiceUpdatedResponse" hd
  have look := EthLib.Serialization.JsonRpc.lookup_of_perm_filter hp hd
  have k1 : ∀ a b : Lean.Json,
      [("payloadStatus", a), ("payloadId", b)].lookup "payloadStatus" = some a :=
    fun _ _ => rfl
  have k2 : ∀ a b : Lean.Json,
      [("payloadStatus", a), ("payloadId", b)].lookup "payloadId" = some b :=
    fun _ _ => rfl
  have l1 : fs.lookup "payloadStatus" = some (Json.payloadStatusJson s e) := by
    rw [look, k1]
    simp [Option.filter_some, Json.payloadStatusJson]
  have l2 : fs.lookup "payloadId" = id.map (dataJson ·.toList) := by
    rw [look, k2]
    cases id <;> simp [optionJson, dataJson, Option.filter_some]
  have hall : (fs.all (["payloadStatus", "payloadId"].contains ·.1)) = true := by
    rw [List.all_eq_true]
    intro p hm
    obtain ⟨hm, -⟩ := List.mem_filter.mp (hp.mem_iff.mp hm)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl <;> simp
  have hf : field "forkchoiceUpdatedResponse" fs "payloadStatus" =
      .ok (Json.payloadStatusJson s e) := by
    simp [field, l1]; rfl
  unfold forkchoiceUpdatedResponseOfJson forkchoiceUpdatedResponseJson
  simp only [hfs, liftM_ok, Base.ok_bind, hall, ite_true, hf, l2, Json.payloadStatusOfJson_json, h]
  cases id <;> simp [Json.lift, fixedBytes_dataJson, Option.mapM] <;> rfl

/-- A JSON value reads as a forkchoice response exactly when it is an object of the form below. -/
theorem forkchoiceUpdatedResponseOfJson_eq_ok_iff {j : Lean.Json} {s : PayloadStatus}
    -- A validation error, and a payload ID or none.
    {e : Option String} {id : Option PayloadId} :
    -- The value reads as `s`, `e` and `id` exactly when the parts below hold.
    forkchoiceUpdatedResponseOfJson j = .ok (s, e, id) ↔
      -- The value is an object, and `fs` are its members whose value is not `null`.
      ∃ fs, fields "forkchoiceUpdatedResponse" j = .ok fs ∧
        -- Each of these members is `payloadStatus` or `payloadId`.
        (∀ f ∈ fs, f.1 = "payloadStatus" ∨ f.1 = "payloadId") ∧
        -- The member `payloadStatus` is present, with a value `status`.
        (∃ status, fs.lookup "payloadStatus" = some status ∧
          -- That value reads as the payload status `s` and the validation error `e`.
          Json.payloadStatusOfJson status = .ok (s, e)) ∧
        -- The status is valid, invalid or syncing.
        (s.status = .valid ∨ s.status = .invalid ∨ s.status = .syncing) ∧
        -- The payload ID is absent for none, else `0x` and 16 digits that lowercase to `id` in hex.
        Option.Rel (fun j i => Serialization.JsonRpc.CaseFoldsTo j (.str (hexString i.toList)))
          (fs.lookup "payloadId") id := by
  unfold forkchoiceUpdatedResponseOfJson
  simp only [bind_ok_iff, Json.liftM_eq_ok_iff]
  refine exists_congr fun fs => and_congr_right fun _ => ?_
  have allIff : fs.all (["payloadStatus", "payloadId"].contains ·.1) = true ↔
      ∀ f ∈ fs, f.1 = "payloadStatus" ∨ f.1 = "payloadId" := by
    simp [List.all_eq_true]
  have restrictedIff : s.status.restricted = true ↔
      s.status = .valid ∨ s.status = .invalid ∨ s.status = .syncing := by
    cases s.status <;> simp [Status.restricted]
  by_cases hall : fs.all (["payloadStatus", "payloadId"].contains ·.1) = true
  · rw [and_iff_right (allIff.mp hall)]
    simp only [hall, ite_true, bind_ok_iff, Json.liftM_eq_ok_iff, field_eq_ok_iff]
    constructor
    · rintro ⟨status, hs, ⟨s', e'⟩, hp, h⟩
      by_cases hr : s'.status.restricted = true
      · simp only [hr, ite_true, bind_ok_iff,
          Json.lift_mapM_eq_ok_iff_rel fun _ _ =>
            Serialization.JsonRpc.fixedBytes_true_eq_ok_iff] at h
        obtain ⟨i, hi, h⟩ := h
        cases h
        exact ⟨⟨status, hs, hp⟩, restrictedIff.mp hr, hi⟩
      -- A status that the method does not answer fails with an invalid parameter.
      · simp only [bind, Except.bind] at h
        split at h
        · contradiction
        · cases h
    · rintro ⟨⟨status, hs, hp⟩, hr, hi⟩
      refine ⟨status, hs, (s, e), hp, ?_⟩
      simp only [restrictedIff.mpr hr, ite_true, bind_ok_iff,
        Json.lift_mapM_eq_ok_iff_rel fun _ _ =>
          Serialization.JsonRpc.fixedBytes_true_eq_ok_iff]
      exact ⟨id, hi, rfl⟩
  -- A member of another name fails with an invalid parameter, never with a response.
  · constructor
    · intro h
      simp only [bind, Except.bind] at h
      split at h
      · contradiction
      · cases h
    · rintro ⟨members, -⟩
      exact absurd (allIff.mpr members) hall

/-- The decoder reads back the response of every call, with any validation error. -/
theorem forkchoiceUpdatedResponseOfJson_call {version : Nat} {params : Lean.Json}
    -- An answer of a call.
    {r : ForkchoiceUpdatedAnswer}
    -- The call succeeds with `r`.
    (h : forkchoiceUpdatedCall config transition version tree finalized params = .ok r)
    -- A validation error, or none.
    (e : Option String) :
    -- The JSON of the response of `r`, with `e`, reads back as its status, `e` and its ID.
    forkchoiceUpdatedResponseOfJson
        (forkchoiceUpdatedResponseJson (forkchoiceUpdatedResponse r).payloadStatus e
          (forkchoiceUpdatedResponse r).payloadId) =
      .ok ((forkchoiceUpdatedResponse r).payloadStatus, e,
        (forkchoiceUpdatedResponse r).payloadId) :=
  forkchoiceUpdatedResponseOfJson_json _ _ _ (by
    rcases forkchoiceUpdatedCall_status h with hs | hs | hs <;>
      simp [forkchoiceUpdatedResponse, hs, Status.restricted])

/-! ## The attributes that the consensus layer sends -/

/-- A fork that a version of the method takes has the structure of a version that it takes. -/
theorem exists_attributesVersions_of_attributesTakeFork {version : Nat} {fork : Fork}
    (h : attributesTakeFork version fork = true) :
    ∃ v ∈ attributesVersions version, attributesForkOfVersion v = attributesForkAt fork :=
  List.mem_map.mp ((attributesTakeFork_eq_true_iff version fork).mp h).2

/-- Attributes sent with a head that the update applies come back at the fork of the next block. -/
theorem forkchoiceUpdatedCall_payloadAttributesJson {version : Nat} {fork e : Fork}
    -- The state, the status of the update and the block of the head.
    {s : ForkchoiceState} {status : PayloadStatus} {known : KnownPayload}
    -- The attributes sent, and the custody columns from version 4, which do not matter.
    (a : PayloadAttributes fork) (custody : Option (Vector UInt8 16))
    -- The update of the state succeeds with `status`, and applies the head of the state.
    (hUpdate : forkchoiceUpdated transition tree finalized s =
      .ok { payloadStatus := status, head := some s.headBlockHash })
    -- The tree holds the head as `known`.
    (hKnown : tree[s.headBlockHash]? = some known)
    -- The timestamp of the attributes is greater than that of the head.
    (hTime : known.timestamp < a.timestamp.toNat)
    -- The active fork at the number after the head and at that timestamp is `e`.
    (hFork : config.activeFork (known.number + 1) a.timestamp.toNat = some e)
    -- The version of the method takes the fork `e`.
    (hTakes : attributesTakeFork version e = true)
    -- The structure of the attributes at `e` is that of the attributes at `fork`.
    (hShape : attributesForkAt e = attributesForkAt fork) :
    -- There are attributes `a'` at the fork `e`, as below.
    ∃ a' : PayloadAttributes e,
      -- The call on the parameters as JSON gives the status, the head and `a'`.
      forkchoiceUpdatedCall config transition version tree finalized
          (forkchoiceUpdatedParamsJson version s (some a) custody) =
        .ok
          { payloadStatus := status
            head := some s.headBlockHash
            payloadAttributes := some ⟨e, a'⟩ } ∧
      -- The timestamp of `a'` is that of `a`.
      a'.timestamp = a.timestamp ∧
      -- The RANDAO mix of `a'` is that of `a`.
      a'.prevRandao = a.prevRandao ∧
      -- The suggested fee recipient of `a'` is that of `a`.
      a'.suggestedFeeRecipient = a.suggestedFeeRecipient ∧
      -- The withdrawals agree, each read as an option that is set from Shapella.
      sinceValue a'.withdrawals = sinceValue a.withdrawals ∧
      -- The parent beacon block roots agree, each read as an option that is set from Dencun.
      sinceValue a'.parentBeaconBlockRoot = sinceValue a.parentBeaconBlockRoot ∧
      -- The slot numbers agree, each read as an option that is set from Glamsterdam.
      sinceValue a'.slotNumber = sinceValue a.slotNumber ∧
      -- The target gas limits agree, each read as an option that is set from Glamsterdam.
      sinceValue a'.targetGasLimit = sinceValue a.targetGasLimit := by
  -- The attributes read back at a structure that the version takes, which is that of their fork.
  have takes := exists_attributesVersions_of_attributesTakeFork hTakes
  rw [hShape] at takes
  obtain ⟨b, hb, hat⟩ := payloadAttributesOfVersion_json a takes
  have hstruct : attributesForkAt fork = b.1 :=
    PayloadAttributes.atFork_isSome_iff.mp (by simp [hat])
  obtain ⟨t1, t2, t3, t4, t5, t6, t7⟩ := PayloadAttributes.atFork_fields hat
  -- At the fork of the payload they have the same structure, so they move there.
  obtain ⟨a', ha'⟩ := Option.isSome_iff_exists.mp
    (PayloadAttributes.atFork_isSome_iff.mpr (hShape.trans hstruct))
  obtain ⟨u1, u2, u3, u4, u5, u6, u7⟩ := PayloadAttributes.atFork_fields ha'
  have hcheck : checkAttributes config version known b = .ok ⟨e, a'⟩ :=
    checkAttributes_eq_ok_iff.mpr ⟨t1 ▸ hFork, hTakes, ha', t1 ▸ hTime⟩
  refine ⟨a', ?_, u1.trans t1.symm, u2.trans t2.symm, u3.trans t3.symm, u4.trans t4.symm,
    u5.trans t5.symm, u6.trans t6.symm, u7.trans t7.symm⟩
  unfold forkchoiceUpdatedCall
  rw [forkchoiceUpdatedParams_json]
  simp [hUpdate, hKnown, hb, hcheck, bind, Except.bind, pure, Except.pure]

/-- From Glamsterdam, attributes sent with an applied head come back at that fork, at version 4. -/
theorem forkchoiceUpdatedCall_payloadAttributesJson_of_gloas {fork : Fork}
    -- The fork of the attributes is Glamsterdam or later.
    (gloas : .glamsterdam ≤ fork)
    -- The state, the status of the update and the block of the head.
    {s : ForkchoiceState} {status : PayloadStatus} {known : KnownPayload}
    -- The attributes sent, and the custody columns.
    (a : PayloadAttributes fork) (custody : Option (Vector UInt8 16))
    -- The update of the state succeeds with `status`, and applies the head of the state.
    (hUpdate : forkchoiceUpdated transition tree finalized s =
      .ok { payloadStatus := status, head := some s.headBlockHash })
    -- The tree holds the head as `known`.
    (hKnown : tree[s.headBlockHash]? = some known)
    -- The timestamp of the attributes is greater than that of the head.
    (hTime : known.timestamp < a.timestamp.toNat)
    -- The active fork at the number after the head and at that timestamp is Glamsterdam.
    (hFork : config.activeFork (known.number + 1) a.timestamp.toNat = some .glamsterdam) :
    -- There are attributes `a'` at Glamsterdam, as below.
    ∃ a' : PayloadAttributes .glamsterdam,
      -- The call of version 4 on the parameters as JSON gives the status, the head and `a'`.
      forkchoiceUpdatedCall config transition 4 tree finalized
          (forkchoiceUpdatedParamsJson 4 s (some a) custody) =
        .ok
          { payloadStatus := status
            head := some s.headBlockHash
            payloadAttributes := some ⟨.glamsterdam, a'⟩ } ∧
      -- The timestamp of `a'` is that of `a`.
      a'.timestamp = a.timestamp ∧
      -- The RANDAO mix of `a'` is that of `a`.
      a'.prevRandao = a.prevRandao ∧
      -- The suggested fee recipient of `a'` is that of `a`.
      a'.suggestedFeeRecipient = a.suggestedFeeRecipient ∧
      -- The withdrawals agree, each read as an option that is set from Shapella.
      sinceValue a'.withdrawals = sinceValue a.withdrawals ∧
      -- The parent beacon block roots agree, each read as an option that is set from Dencun.
      sinceValue a'.parentBeaconBlockRoot = sinceValue a.parentBeaconBlockRoot ∧
      -- The slot numbers agree, each read as an option that is set from Glamsterdam.
      sinceValue a'.slotNumber = sinceValue a.slotNumber ∧
      -- The target gas limits agree, each read as an option that is set from Glamsterdam.
      sinceValue a'.targetGasLimit = sinceValue a.targetGasLimit := by
  have hShape : attributesForkAt .glamsterdam = attributesForkAt fork := by
    cases fork <;> first | rfl | exact absurd gloas (by decide)
  exact forkchoiceUpdatedCall_payloadAttributesJson a custody hUpdate hKnown hTime hFork rfl hShape

/-! ## The ID of a build -/

/-- Two 64-bit numbers with the same 8 big-endian bytes are equal. -/
private theorem toBE_eight_inj {a b : UInt64}
    (h : (ByteOrder.toBE 8 a.toNat).toList = (ByteOrder.toBE 8 b.toNat).toList) : a = b := by
  exact UInt64.toNat_inj.mp
    (ByteOrder.toBE_inj (n := 8) a.toNat_lt b.toNat_lt (Vector.toList_inj.mp h))

/-- The bytes that the ID of a build hashes for a withdrawal determine the withdrawal. -/
private theorem withdrawalBytes_inj (w w' : Execution.Blocks.Withdrawal)
    (h : (ByteOrder.toBE 8 w.index.toNat).toList
      ++ ((ByteOrder.toBE 8 w.validatorIndex.toNat).toList ++
        (w.address.toList ++ (ByteOrder.toBE 8 w.amount.toNat).toList)) =
      (ByteOrder.toBE 8 w'.index.toNat).toList
        ++ ((ByteOrder.toBE 8 w'.validatorIndex.toNat).toList ++
        (w'.address.toList ++ (ByteOrder.toBE 8 w'.amount.toNat).toList))) : w = w' := by
  obtain ⟨h1, h⟩ := List.append_inj h (by simp)
  obtain ⟨h2, h⟩ := List.append_inj h (by simp)
  obtain ⟨h3, h4⟩ := List.append_inj h (by simp)
  cases w
  cases w'
  simp only [Execution.Blocks.Withdrawal.mk.injEq]
  exact ⟨toBE_eight_inj h1, toBE_eight_inj h2, Vector.toList_inj.mp h3,
    toBE_eight_inj h4⟩

/-- The bytes that the ID of a build hashes determine the head and the attributes, at one fork. -/
theorem payloadIdInput_inj {fork : Fork} {head head' : Hash32} {a a' : PayloadAttributes fork}
    (h : payloadIdInput head a = payloadIdInput head' a') : head = head' ∧ a = a' := by
  have e := congrArg (fun b : ByteArray => b.data.toList) h
  simp only [payloadIdInput, List.append_assoc] at e
  obtain ⟨hHead, e⟩ := List.append_inj e (by simp)
  obtain ⟨hTime, e⟩ := List.append_inj e (by simp)
  obtain ⟨hRandao, e⟩ := List.append_inj e (by simp)
  obtain ⟨hFee, e⟩ := List.append_inj e (by simp)
  -- The withdrawals vary in length, so this split counts the fixed bytes after them.
  obtain ⟨hW, e⟩ := List.append_inj' e (by
    by_cases hd : .dencun ≤ fork <;> by_cases hg : .glamsterdam ≤ fork <;>
      simp [hd, hg])
  obtain ⟨hB, hG⟩ := List.append_inj e (by by_cases hd : .dencun ≤ fork <;> simp [hd])
  refine ⟨Vector.toList_inj.mp hHead, ?_⟩
  obtain ⟨t, r, s, w, b, n, g⟩ := a
  obtain ⟨t', r', s', w', b', n', g'⟩ := a'
  simp only [PayloadAttributes.mk.injEq]
  refine ⟨toBE_eight_inj hTime, Vector.toList_inj.mp hRandao, Vector.toList_inj.mp hFee,
    ?_, ?_, ?_⟩
  · by_cases hs : .shapella ≤ fork
    · simp only [hs, dite_true] at hW
      have := flatMap_inj_of_length (n := 44) (by decide) (fun x => by simp)
        withdrawalBytes_inj hW
      exact funext fun _ => this
    · exact Since.eq_of_not_le hs _ _
  · by_cases hd : .dencun ≤ fork
    · simp only [hd, dite_true] at hB
      exact funext fun _ => Vector.toList_inj.mp hB
    · exact Since.eq_of_not_le hd _ _
  · by_cases hg : .glamsterdam ≤ fork
    · simp only [hg, dite_true] at hG
      obtain ⟨hn, hg'⟩ := List.append_inj hG (by simp)
      exact ⟨funext fun _ => toBE_eight_inj hn, funext fun _ => toBE_eight_inj hg'⟩
    · exact ⟨Since.eq_of_not_le hg _ _, Since.eq_of_not_le hg _ _⟩

/-- Bytes to hash that agree give the same head and the same timestamp, at any two forks. -/
private theorem payloadIdInput_head_timestamp {fork fork' : Fork} {head head' : Hash32}
    {a : PayloadAttributes fork} {a' : PayloadAttributes fork'}
    (h : payloadIdInput head a = payloadIdInput head' a') :
    head = head' ∧ a.timestamp = a'.timestamp := by
  have e := congrArg (fun b : ByteArray => b.data.toList) h
  simp only [payloadIdInput, List.append_assoc] at e
  obtain ⟨hHead, e⟩ := List.append_inj e (by simp)
  obtain ⟨hTime, -⟩ := List.append_inj e (by simp)
  exact ⟨Vector.toList_inj.mp hHead, toBE_eight_inj hTime⟩

/-- Two calls that start builds with the same bytes to hash start the same build. -/
theorem forkchoiceUpdatedCall_payloadIdInput_inj {version version' : Nat}
    -- The parameters, which may differ, and the transition configuration of the second call.
    {params params' : Lean.Json} {transition' : TransitionConfiguration}
    -- The known finalized block of the second call, which may differ, and the statuses and heads.
    {finalized' : Option Hash32} {status status' : PayloadStatus} {head head' : Hash32}
    -- The attributes of the two builds, each with its fork.
    {a a' : Σ fork, PayloadAttributes fork}
    -- The first call applies the head `head` and starts a build with `a`.
    (h : forkchoiceUpdatedCall config transition version tree finalized params =
      .ok { payloadStatus := status, head := some head, payloadAttributes := some a })
    -- The second call, with the same configuration and tree, applies `head'` and starts `a'`.
    (h' : forkchoiceUpdatedCall config transition' version' tree finalized' params' =
      .ok { payloadStatus := status', head := some head', payloadAttributes := some a' })
    -- The two builds hash the same bytes.
    (same : payloadIdInput head a.2 = payloadIdInput head' a'.2) :
    -- The two builds have the same head.
    head = head' ∧
      -- They have the same attributes at the same fork.
      a = a' := by
  obtain ⟨_, _, _, _, _, _, _, hr | ⟨_, _, known, _, _, _, _, _, hk, hc, hr⟩⟩ :=
    forkchoiceUpdatedCall_ok_cases h
  · simp at hr
  obtain ⟨_, _, _, _, _, _, _, hr' | ⟨_, _, known', _, _, _, _, _, hk', hc', hr'⟩⟩ :=
    forkchoiceUpdatedCall_ok_cases h'
  · simp at hr'
  simp only [ForkchoiceUpdatedAnswer.mk.injEq, Option.some.injEq] at hr hr'
  obtain ⟨-, rfl, rfl⟩ := hr
  obtain ⟨-, rfl, rfl⟩ := hr'
  -- The head and the timestamp come first in the bytes.
  --
  -- With the configuration and the tree, they fix the fork.
  obtain ⟨rfl, hTime⟩ := payloadIdInput_head_timestamp same
  rw [hk, Option.some.injEq] at hk'
  subst hk'
  obtain ⟨f, b⟩ := a
  obtain ⟨f', b'⟩ := a'
  obtain ⟨hF, -, hA, -⟩ := checkAttributes_eq_ok_iff.mp hc
  obtain ⟨hF', -, hA', -⟩ := checkAttributes_eq_ok_iff.mp hc'
  rw [← (PayloadAttributes.atFork_fields hA).1, hTime, (PayloadAttributes.atFork_fields hA').1,
    hF'] at hF
  cases hF
  obtain ⟨-, rfl⟩ := payloadIdInput_inj same
  exact ⟨rfl, rfl⟩

end EthLib.Engine
