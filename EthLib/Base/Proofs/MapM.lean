module

public import EthLib.Base.Proofs.Except
public import EthLib.Base.Except

/-!
# `Base.Proofs.MapM`

What a successful map, loop or fold over a list in `Except` returns, and when it succeeds.

Lean core proves no such facts for `Except`, and every layer needs them.

It also covers maps in `Option` and continuations in a lawful monad.
-/

@[expose] public section

namespace EthLib.Base

variable {ε α β : Type} {f : α → Except ε β}

/-- A map over a nonempty list succeeds exactly when it succeeds on the head and on the tail. -/
theorem mapM_cons_ok {x : α} {xs : List α} {ys : List β} :
    (x :: xs).mapM f = .ok ys ↔
      ∃ y rest, f x = .ok y ∧ xs.mapM f = .ok rest ∧ ys = y :: rest := by
  rw [List.mapM_cons]
  cases hx : f x <;> cases hxs : xs.mapM f <;>
    simp [bind, Except.bind, pure, Except.pure, eq_comm]

/-- A successful map has one output for each input. -/
theorem mapM_ok_length {xs : List α} {ys : List β} (h : xs.mapM f = .ok ys) :
    ys.length = xs.length := by
  induction xs generalizing ys with
  | nil =>
    simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at h
    simp [← h]
  | cons x xs ih =>
    obtain ⟨_, rest, _, tail, rfl⟩ := mapM_cons_ok.mp h
    simp [ih tail]

/-- Two lists that a function maps to one list are equal, when it is injective on their items. -/
theorem mapM_ok_injective {xs ys : List α} {zs : List β}
    (hinjective : ∀ x ∈ xs, ∀ y ∈ ys, ∀ z, f x = .ok z → f y = .ok z → x = y)
    (hx : xs.mapM f = .ok zs) (hy : ys.mapM f = .ok zs) : xs = ys := by
  induction xs generalizing ys zs with
  | nil =>
    simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at hx
    subst hx
    cases ys with
    | nil => rfl
    | cons y ys =>
      obtain ⟨_, _, _, _, h⟩ := mapM_cons_ok.mp hy
      cases h
  | cons x xs ih =>
    obtain ⟨z, rest, hz, hrest, rfl⟩ := mapM_cons_ok.mp hx
    cases ys with
    | nil => cases hy
    | cons y ys =>
      obtain ⟨z', rest', hz', hrest', h⟩ := mapM_cons_ok.mp hy
      obtain ⟨rfl, rfl⟩ := List.cons.inj h
      -- The heads have one output, and the tails map to one list.
      rw [hinjective x (by simp) y (by simp) z hz hz',
        ih (fun x hx y hy => hinjective x (by simp [hx]) y (by simp [hy])) hrest hrest']

/-- A run of checks over a list passes exactly when each check passes. -/
theorem forM_ok_iff {xs : List α} {check : α → Except ε Unit} :
    xs.forM check = .ok () ↔ ∀ x ∈ xs, check x = .ok () := by
  induction xs with
  | nil => simp [List.forM, pure, Except.pure]
  | cons x xs ih =>
    simp only [List.forM, bind_unit_ok_iff, List.forall_mem_cons]
    exact and_congr_right fun _ => ih

/-- A failed run of checks over a list fails with the error of the check on one of its entries. -/
theorem exists_mem_of_forM_error {xs : List α} {check : α → Except ε Unit} {e : ε}
    (h : xs.forM check = .error e) : ∃ x ∈ xs, check x = .error e := by
  induction xs with
  | nil => cases h
  | cons x xs ih =>
    simp only [List.forM] at h
    rcases bind_eq_error h with h | ⟨_, -, h⟩
    · exact ⟨x, List.mem_cons_self, h⟩
    · obtain ⟨y, hy, h⟩ := ih h
      exact ⟨y, List.mem_cons_of_mem _ hy, h⟩

/-- A loop with no state passes exactly when each step passes.

No step may stop the loop early. -/
theorem forIn_unit_ok_iff {xs : List α} {body : α → PUnit → Except ε (ForInStep PUnit)}
    (hnd : ∀ x, body x PUnit.unit ≠ .ok (.done PUnit.unit)) :
    forIn xs PUnit.unit body = .ok PUnit.unit ↔
      ∀ x ∈ xs, body x PUnit.unit = .ok (.yield PUnit.unit) := by
  induction xs with
  | nil => simp [pure, Except.pure]
  | cons x xs ih =>
    rw [List.forIn_cons, List.forall_mem_cons]
    cases h : body x PUnit.unit with
    | error e => simp [bind, Except.bind]
    | ok s =>
      cases s with
      | done u => exact absurd h (hnd x)
      | yield u => simpa [bind, Except.bind] using ih

/-- A successful loop that may stop early ends in a state with a chosen property `Q`.

The invariant `P` relates the items read so far to the state of the loop.

A step that goes on keeps `P`, with its item added to the items read.

A step that stops from a state with `P` gives `Q`.

So does `P` once the loop has read every item. -/
theorem forIn_ok_invariant {σ : Type} {xs : List α} {body : α → σ → Except ε (ForInStep σ)}
    {init out : σ} (P : List α → σ → Prop) (Q : σ → Prop) (start : P [] init)
    (goesOn : ∀ read x rest s s', xs = read ++ x :: rest → P read s →
      body x s = .ok (.yield s') → P (read ++ [x]) s')
    (stops : ∀ read x rest s s', xs = read ++ x :: rest → P read s →
      body x s = .ok (.done s') → Q s')
    (ends : ∀ s, P xs s → Q s) (looped : forIn xs init body = .ok out) : Q out := by
  suffices fromHere : ∀ rest read s, xs = read ++ rest → P read s →
      forIn rest s body = .ok out → Q out from fromHere xs [] init rfl start looped
  intro rest
  induction rest with
  | nil =>
    intro read s split holds looped
    simp only [List.forIn_nil, pure, Except.pure, Except.ok.injEq] at looped
    rw [List.append_nil] at split
    exact looped ▸ ends s (split ▸ holds)
  | cons x rest ih =>
    intro read s split holds looped
    rw [List.forIn_cons, bind_ok_iff] at looped
    obtain ⟨step, stepped, looped⟩ := looped
    cases step with
    | done s' =>
      simp only [pure, Except.pure, Except.ok.injEq] at looped
      exact looped ▸ stops read x rest s s' split holds stepped
    | yield s' =>
      exact ih (read ++ [x]) s' (by rw [split, List.append_assoc, List.singleton_append])
        (goesOn read x rest s s' split holds stepped) looped

/-- A successful loop that keeps the last item it accepted ends at its start or at such an item.

Each successful step either stops and leaves the state as it was, or goes on with its item.

An item that the loop goes on with has the property `kept`.

So the loop ends at its start, or at an item of the list.

That item and every item before it have the property. -/
theorem forIn_ok_last_kept {xs : List α} {body : α → α → Except ε (ForInStep α)}
    {init out : α} {kept : α → Prop}
    (step : ∀ x s r, body x s = .ok r → r = .done s ∨ r = .yield x ∧ kept x)
    (looped : forIn xs init body = .ok out) :
    out = init ∨ ∃ before after, xs = before ++ out :: after ∧ ∀ x ∈ before ++ [out], kept x := by
  -- The state is the last item read, or the start when no item is read.
  have accepted : ∃ read after, xs = read ++ after ∧ out = read.getLast?.getD init ∧
      ∀ x ∈ read, kept x := by
    refine forIn_ok_invariant (fun read s => s = read.getLast?.getD init ∧ ∀ x ∈ read, kept x)
      (fun out => ∃ read after, xs = read ++ after ∧ out = read.getLast?.getD init ∧
        ∀ x ∈ read, kept x) ⟨rfl, by simp⟩ ?_ ?_ ?_ looped
    · intro read x rest s s' _ ⟨_, allKept⟩ stepped
      obtain ⟨rfl, keptHere⟩ : s' = x ∧ kept x := by
        rcases step x s _ stepped with stopped | ⟨went, keptHere⟩
        · cases stopped
        · exact ⟨ForInStep.yield.inj went, keptHere⟩
      refine ⟨by simp, fun y member => ?_⟩
      rcases List.mem_append.mp member with earlier | here
      · exact allKept y earlier
      · exact List.mem_singleton.mp here ▸ keptHere
    · intro read x rest s s' split ⟨last, allKept⟩ stepped
      have same : s' = s := by
        rcases step x s _ stepped with stopped | ⟨went, -⟩
        · exact ForInStep.done.inj stopped
        · cases went
      exact ⟨read, x :: rest, split, same.trans last, allKept⟩
    · intro s ⟨last, allKept⟩
      exact ⟨xs, [], by simp, last, allKept⟩
  obtain ⟨read, after, split, last, allKept⟩ := accepted
  rcases List.eq_nil_or_concat read with rfl | ⟨before, final, rfl⟩
  · exact Or.inl last
  · simp only [List.concat_eq_append, List.getLast?_append, List.getLast?_singleton,
      Option.some_or, Option.getD_some] at last
    subst last
    exact Or.inr ⟨before, after, by simpa using split, by simpa using allKept⟩

/-- Each input of a successful map has its output among the outputs. -/
theorem exists_mem_of_mapM_ok {xs : List α} {ys : List β}
    (made : xs.mapM f = .ok ys) {x : α} (member : x ∈ xs) : ∃ y ∈ ys, f x = .ok y := by
  induction xs generalizing ys with
  | nil => simp at member
  | cons head tail ih =>
    obtain ⟨y, rest, first, others, rfl⟩ := mapM_cons_ok.mp made
    rcases List.mem_cons.mp member with rfl | member
    · exact ⟨y, List.mem_cons_self, first⟩
    · obtain ⟨y', member', step⟩ := ih others member
      exact ⟨y', List.mem_cons_of_mem _ member', step⟩

/-- A successful map succeeds on every input. -/
theorem mapM_ok_of_mem {xs : List α} {ys : List β} (h : xs.mapM f = .ok ys) :
    ∀ x ∈ xs, ∃ y, f x = .ok y := fun _ member =>
  let ⟨y, _, step⟩ := exists_mem_of_mapM_ok h member
  ⟨y, step⟩

/-- Each output of a successful map is the image of an input. -/
theorem mapM_ok_mem {xs : List α} {ys : List β} (h : xs.mapM f = .ok ys) :
    ∀ y ∈ ys, ∃ x ∈ xs, f x = .ok y := by
  induction xs generalizing ys with
  | nil =>
    simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at h
    simp [← h]
  | cons x xs ih =>
    obtain ⟨y, rest, head, tail, rfl⟩ := mapM_cons_ok.mp h
    intro y' member
    rcases List.mem_cons.mp member with rfl | member
    · exact ⟨x, List.mem_cons_self, head⟩
    · obtain ⟨x', member', image⟩ := ih tail y' member
      exact ⟨x', List.mem_cons_of_mem x member', image⟩

/-- A map succeeds when the function succeeds on every input. -/
theorem mapM_exists_ok {xs : List α} (h : ∀ x ∈ xs, ∃ y, f x = .ok y) :
    ∃ ys, xs.mapM f = .ok ys := by
  induction xs with
  | nil => exact ⟨[], rfl⟩
  | cons x xs ih =>
    obtain ⟨y, head⟩ := h x List.mem_cons_self
    obtain ⟨rest, tail⟩ := ih fun x' member => h x' (List.mem_cons_of_mem x member)
    exact ⟨y :: rest, mapM_cons_ok.mpr ⟨y, rest, head, tail, rfl⟩⟩

/-- A map over a list passes when it passes at each item, and keeps a property of each value. -/
theorem mapM_exists_ok_forall {holds : β → Prop}
    (items : List α) (each : ∀ item ∈ items, ∃ value, f item = .ok value ∧ holds value) :
    ∃ values, items.mapM f = .ok values ∧ ∀ value ∈ values, holds value := by
  obtain ⟨values, made⟩ := mapM_exists_ok fun item member =>
    (each item member).imp fun _ found => found.1
  refine ⟨values, made, fun value member => ?_⟩
  -- Each value is the image of an item, whose value has the property.
  obtain ⟨item, inside, ok⟩ := mapM_ok_mem made value member
  obtain ⟨other, otherOk, held⟩ := each item inside
  rw [ok, Except.ok.injEq] at otherOk
  exact otherOk ▸ held

/-- A function that returns `g x` on every input `x` maps the list to its image under `g`. -/
theorem mapM_eq_ok_map {g : α → β} {xs : List α} (h : ∀ x ∈ xs, f x = .ok (g x)) :
    xs.mapM f = .ok (xs.map g) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    exact mapM_cons_ok.mpr ⟨g x, xs.map g, h x List.mem_cons_self,
      ih fun x' member => h x' (List.mem_cons_of_mem x member), rfl⟩

/-- A successful map keeps, in order, each part of an output that its input fixes. -/
theorem map_of_mapM_ok {γ : Type} {p : β → γ} {q : α → γ} (hpart : ∀ x y, f x = .ok y → p y = q x)
    {xs : List α} {ys : List β} (h : xs.mapM f = .ok ys) : ys.map p = xs.map q := by
  induction xs generalizing ys with
  | nil =>
    simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at h
    simp [← h]
  | cons x xs ih =>
    obtain ⟨y, rest, head, tail, rfl⟩ := mapM_cons_ok.mp h
    simp [hpart x y head, ih tail]

/-- Take a successful map where each output is at most a bound of its input.

Then the outputs sum to at most the bounds. -/
theorem sum_map_le_sum_map_of_mapM_ok {value : β → Nat} {bound : α → Nat}
    (bounded : ∀ x y, f x = .ok y → value y ≤ bound x) {xs : List α} {ys : List β}
    (h : xs.mapM f = .ok ys) : (ys.map value).sum ≤ (xs.map bound).sum := by
  induction xs generalizing ys with
  | nil =>
    simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at h
    simp [← h]
  | cons x xs ih =>
    obtain ⟨y, rest, head, tail, rfl⟩ := mapM_cons_ok.mp h
    have first := bounded x y head
    have others := ih tail
    simp only [List.map_cons, List.sum_cons]
    omega

/-- Output `i` of a successful map is the image of input `i`. -/
theorem mapM_ok_getElem {xs : List α} {ys : List β} (h : xs.mapM f = .ok ys)
    (i : Nat) (hi : i < xs.length) :
    f xs[i] = .ok (ys[i]'(by rw [mapM_ok_length h]; exact hi)) := by
  induction xs generalizing ys i with
  | nil => exact absurd hi (Nat.not_lt_zero i)
  | cons x xs ih =>
    obtain ⟨y, rest, head, tail, rfl⟩ := mapM_cons_ok.mp h
    cases i with
    | zero => exact head
    | succ i => exact ih tail i (Nat.lt_of_succ_lt_succ hi)

/-- A map returns a list exactly when it has one output per input, each the image of its input. -/
theorem mapM_eq_ok_iff {xs : List α} {ys : List β} :
    xs.mapM f = .ok ys ↔
      ∃ h : ys.length = xs.length, ∀ (i : Nat) (hi : i < xs.length), f xs[i] = .ok ys[i] := by
  constructor
  · intro h
    exact ⟨mapM_ok_length h, fun i hi => mapM_ok_getElem h i hi⟩
  · rintro ⟨hlen, hget⟩
    induction xs generalizing ys with
    | nil =>
      cases ys with
      | nil => rfl
      | cons => simp at hlen
    | cons x xs ih =>
      cases ys with
      | nil => simp at hlen
      | cons y ys =>
        -- The head maps to the head, and the tail to the tail, by the same index shifted by one.
        refine mapM_cons_ok.mpr ⟨y, ys, hget 0 (by simp), ih (by simpa using hlen) ?_, rfl⟩
        intro i hi
        exact hget (i + 1) (by simpa using hi)

/-- A traversal that numbers its items succeeds exactly when each step does, at its own index.

The items are numbered from `i`, and there is one output for each item, in order. -/
theorem eq_ok_iff_of_indexed_recursion {step : Nat → α → Except ε β}
    {go : Nat → List α → Except ε (List β)}
    -- On no item, the traversal returns no output.
    (nil : ∀ i, go i [] = .ok [])
    -- On an item and the rest, it takes the step of the item, then goes on from the next index.
    (cons : ∀ i x xs, go i (x :: xs) = do
      let y ← step i x
      let ys ← go (i + 1) xs
      pure (y :: ys))
    {i : Nat} {xs : List α} {ys : List β} :
    -- The traversal from `i` returns `ys` exactly when the facts below hold.
    go i xs = .ok ys ↔
      -- There is one output per item.
      ∃ h : ys.length = xs.length,
        -- Output `k` is what the step returns for item `k`, at the index `i + k`.
        ∀ (k : Nat) (hk : k < xs.length), step (i + k) xs[k] = .ok ys[k] := by
  induction xs generalizing i ys with
  | nil => cases ys <;> simp [nil]
  | cons x xs ih =>
    -- Item `k` of the tail is item `k + 1` of the list.
    have shift (k : Nat) : i + 1 + k = i + (k + 1) := by omega
    simp only [cons, bind_ok_iff, ih, pure, Except.pure, Except.ok.injEq]
    constructor
    · rintro ⟨y, head, ys, ⟨length, tail⟩, rfl⟩
      refine ⟨by simp [length], fun k hk => ?_⟩
      cases k with
      | zero => exact head
      | succ k => exact shift k ▸ tail k (Nat.lt_of_succ_lt_succ hk)
    · rintro ⟨length, each⟩
      cases ys with
      | nil => simp at length
      | cons y ys =>
        exact ⟨y, each 0 (by simp), ys, ⟨by simpa using length, fun k hk =>
          (shift k).symm ▸ each (k + 1) (Nat.succ_lt_succ hk)⟩, rfl⟩

/-- In `Except`, a monadic all over a list returns `true` exactly when every item returns `true`. -/
theorem allM_eq_ok_true_iff {p : α → Except ε Bool} {xs : List α} :
    xs.allM p = .ok true ↔ ∀ x ∈ xs, p x = .ok true := by
  induction xs with
  | nil => simp [pure, Except.pure]
  | cons x xs ih =>
    rw [List.allM_cons, List.forall_mem_cons, ← ih]
    cases hx : p x with
    | error e => simp [bind, Except.bind]
    | ok b => cases b <;> simp [bind, Except.bind, pure, Except.pure]

/-- In `Except`, a monadic all over a list that fails returns the error of one of its items. -/
theorem allM_eq_error {p : α → Except ε Bool} {xs : List α} {e : ε} (h : xs.allM p = .error e) :
    ∃ x ∈ xs, p x = .error e := by
  induction xs with
  | nil => simp [pure, Except.pure] at h
  | cons x xs ih =>
    rw [List.allM_cons] at h
    cases hx : p x with
    | error e' =>
      rw [hx] at h
      cases h
      exact ⟨x, List.mem_cons_self, hx⟩
    | ok b =>
      rw [hx] at h
      cases b
      · simp [bind, Except.bind, pure, Except.pure] at h
      · obtain ⟨y, hy, hpy⟩ := ih (by simpa [bind, Except.bind] using h)
        exact ⟨y, List.mem_cons_of_mem x hy, hpy⟩

/-- A successful map sends each input to the output in the same place. -/
theorem mapM_ok_of_mem_zip {xs : List α} {ys : List β} (h : xs.mapM f = .ok ys) {x : α} {y : β}
    (mem : (x, y) ∈ xs.zip ys) : f x = .ok y := by
  induction xs generalizing ys with
  | nil => simp at mem
  | cons a xs ih =>
    obtain ⟨b, rest, head, tail, rfl⟩ := mapM_cons_ok.mp h
    simp only [List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at mem
    rcases mem with ⟨rfl, rfl⟩ | mem
    · exact head
    · exact ih tail mem

/-- Output `i` of a successful map over a vector is the image of input `i`. -/
theorem vector_mapM_ok_getElem {n : Nat} {xs : Vector α n} {ys : Vector β n}
    (h : xs.mapM f = .ok ys) (i : Nat) (hi : i < n) : f xs[i] = .ok ys[i] := by
  have onArray : xs.toArray.mapM f = .ok ys.toArray := by
    rw [← Vector.toArray_mapM, h]
    rfl
  have onList : xs.toArray.toList.mapM f = .ok ys.toArray.toList := by
    rw [← Array.toList_mapM, onArray]
    rfl
  have := mapM_ok_getElem onList i (by simpa using hi)
  simpa using this

/-- A map over a vector returns a vector exactly when each output is the image of its input. -/
theorem vector_mapM_eq_ok_iff {n : Nat} {xs : Vector α n} {ys : Vector β n} :
    xs.mapM f = .ok ys ↔ ∀ (i : Nat) (hi : i < n), f xs[i] = .ok ys[i] := by
  refine ⟨fun h i hi => vector_mapM_ok_getElem h i hi, fun each => ?_⟩
  -- The map over the entries as a list returns the entries of the outputs.
  have onList : xs.toArray.toList.mapM f = .ok ys.toArray.toList :=
    mapM_eq_ok_iff.mpr ⟨by simp, fun i hi => by simpa using each i (by simpa using hi)⟩
  have onArray : Vector.toArray <$> xs.mapM f = .ok ys.toArray := by
    rw [Vector.toArray_mapM, Array.mapM_eq_mapM_toList, onList]
    rfl
  cases mapped : xs.mapM f with
  | error e => rw [mapped] at onArray; cases onArray
  | ok zs =>
    rw [mapped] at onArray
    exact congrArg Except.ok (Vector.toArray_inj.mp (Except.ok.inj onArray))

/-- Two monadic functions that agree on every element of a list map it to one result.

For `Except`, errors included. -/
theorem mapM_congr {m : Type → Type} [Monad m] [LawfulMonad m] {xs : List α} {φ g : α → m β}
    (agree : ∀ x ∈ xs, φ x = g x) : xs.mapM φ = xs.mapM g := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    simp only [List.mapM_cons, agree y (by simp), ih fun x member => agree x (by simp [member])]

/-- Two functions that agree on every entry of a vector map it to one result. -/
theorem vector_mapM_congr {n : Nat} {xs : Vector α n} {g : α → Except ε β}
    (agree : ∀ (i : Nat) (hi : i < n), f xs[i] = g xs[i]) : xs.mapM f = xs.mapM g := by
  have onArray : Vector.toArray <$> xs.mapM f = Vector.toArray <$> xs.mapM g := by
    rw [Vector.toArray_mapM, Vector.toArray_mapM, Array.mapM_eq_mapM_toList,
      Array.mapM_eq_mapM_toList, mapM_congr]
    intro x member
    rw [Array.mem_toList_iff, Vector.mem_toArray_iff, Vector.mem_iff_getElem] at member
    obtain ⟨i, hi, rfl⟩ := member
    exact agree i hi
  cases first : xs.mapM f <;> cases second : xs.mapM g <;>
    simp_all [Functor.map, Except.map, Vector.toArray_inj]

/-- A successful map over an array keeps its size, and output `i` is the image of input `i`. -/
theorem array_mapM_ok {xs : Array α} {ys : Array β} (h : xs.mapM f = .ok ys) :
    ys.size = xs.size ∧
      ∀ (i : Nat) (hi : i < xs.size) (hj : i < ys.size), f xs[i] = .ok ys[i] := by
  rw [Array.mapM_eq_mapM_toList] at h
  cases hl : xs.toList.mapM f with
  | error e => rw [hl] at h; cases h
  | ok zs =>
    rw [hl] at h
    have hys : zs.toArray = ys := Except.ok.inj h
    subst hys
    have hlen := mapM_ok_length hl
    refine ⟨by simpa using hlen, fun i hi hj => ?_⟩
    have hi' : i < xs.toList.length := by simpa using hi
    simpa using mapM_ok_getElem hl i hi'

/-- A map over an array succeeds when the function succeeds on every entry. -/
theorem array_mapM_exists_ok {xs : Array α} (h : ∀ x ∈ xs, ∃ y, f x = .ok y) :
    ∃ ys, xs.mapM f = .ok ys := by
  obtain ⟨ys, hys⟩ := mapM_exists_ok (f := f) (xs := xs.toList)
    fun x hx => h x (Array.mem_toList_iff.mp hx)
  refine ⟨ys.toArray, ?_⟩
  rw [Array.mapM_eq_mapM_toList, hys]
  rfl

/-- A map over an array that succeeds on every entry returns no error. -/
theorem array_mapM_ne_error {xs : Array α} {e : ε} (h : ∀ x ∈ xs, ∃ y, f x = .ok y) :
    xs.mapM f ≠ .error e := by
  obtain ⟨ys, hys⟩ := array_mapM_exists_ok h
  rw [hys]
  exact fun h => nomatch h

/-- A map over a vector succeeds when the function succeeds on every entry. -/
theorem vector_mapM_exists_ok {n : Nat} {xs : Vector α n} (h : ∀ x ∈ xs, ∃ y, f x = .ok y) :
    ∃ ys, xs.mapM f = .ok ys := by
  obtain ⟨ys, hys⟩ := array_mapM_exists_ok (xs := xs.toArray) (f := f) fun x member =>
    h x (by simpa using member)
  have onArray := Vector.toArray_mapM (xs := xs) (f := f)
  rw [hys] at onArray
  cases mapped : xs.mapM f with
  | error e => rw [mapped] at onArray; cases onArray
  | ok zs => exact ⟨zs, rfl⟩

/-- A map over a vector that succeeds on every entry returns no error. -/
theorem vector_mapM_ne_error {n : Nat} {xs : Vector α n} {e : ε} (h : ∀ x ∈ xs, ∃ y, f x = .ok y) :
    xs.mapM f ≠ .error e := by
  obtain ⟨ys, hys⟩ := vector_mapM_exists_ok h
  rw [hys]
  exact fun h => nomatch h

/-- Every output of a successful map over an array is the image of some input. -/
theorem array_mapM_ok_mem {xs : Array α} {ys : Array β} (h : xs.mapM f = .ok ys) :
    ∀ y ∈ ys, ∃ x ∈ xs, f x = .ok y := by
  rw [Array.mapM_eq_mapM_toList] at h
  cases hl : xs.toList.mapM f with
  | error e => rw [hl] at h; cases h
  | ok zs =>
    rw [hl] at h
    have hys : zs.toArray = ys := Except.ok.inj h
    subst hys
    intro y hy
    obtain ⟨x, hmem, hx⟩ := mapM_ok_mem hl y (List.mem_toArray.mp hy)
    exact ⟨x, Array.mem_toList_iff.mp hmem, hx⟩

/-- A failed map fails with its error on some input, and succeeds on every input before it. -/
theorem mapM_error {xs : List α} {e : ε} (h : xs.mapM f = .error e) :
    ∃ i, ∃ hi : i < xs.length, f xs[i] = .error e ∧
      ∀ k (hk : k < i), ∃ y, f (xs[k]'(Nat.lt_trans hk hi)) = .ok y := by
  induction xs with
  | nil => simp [List.mapM_nil, pure, Except.pure] at h
  | cons x xs ih =>
    rw [List.mapM_cons] at h
    cases hx : f x with
    | error e' =>
      rw [hx] at h
      cases h
      exact ⟨0, by simp, hx, fun k hk => absurd hk (Nat.not_lt_zero k)⟩
    | ok y =>
      cases hxs : xs.mapM f with
      | ok rest =>
        rw [hx, hxs] at h
        cases h
      | error e' =>
        rw [hx, hxs] at h
        cases h
        obtain ⟨i, hi, hfail, hbefore⟩ := ih hxs
        refine ⟨i + 1, by simpa using hi, hfail, fun k hk => ?_⟩
        cases k with
        | zero => exact ⟨y, hx⟩
        | succ k => exact hbefore k (Nat.lt_of_succ_lt_succ hk)

/-- A map fails with the error of its first failing input, when every input before it succeeds. -/
theorem mapM_eq_error_of_getElem {xs : List α} {e : ε} {i : Nat} (hi : i < xs.length)
    (hbefore : ∀ k (hk : k < i), ∃ y, f (xs[k]'(Nat.lt_trans hk hi)) = .ok y)
    (hfail : f xs[i] = .error e) :
    xs.mapM f = .error e := by
  induction xs generalizing i with
  | nil => exact absurd hi (Nat.not_lt_zero i)
  | cons x xs ih =>
    rw [List.mapM_cons]
    cases i with
    | zero => simp only [List.getElem_cons_zero] at hfail; simp [hfail, bind, Except.bind]
    | succ i =>
      obtain ⟨y, hx⟩ := hbefore 0 (Nat.succ_pos i)
      have tail := ih (i := i) (Nat.lt_of_succ_lt_succ hi)
        (fun k hk => hbefore (k + 1) (Nat.succ_lt_succ hk)) hfail
      simp only [List.getElem_cons_zero] at hx
      simp [hx, tail, bind, Except.bind]

/-- A failed map fails with its error on one of its inputs. -/
theorem exists_mem_of_mapM_error {xs : List α} {e : ε} (h : xs.mapM f = .error e) :
    ∃ x ∈ xs, f x = .error e := by
  obtain ⟨i, inside, entry, -⟩ := mapM_error h
  exact ⟨_, List.getElem_mem inside, entry⟩

/-- A computation with its error mapped succeeds with a value exactly when the computation does. -/
theorem mapError_ok_iff {ε' : Type} {g : ε → ε'} {result : Except ε α} {value : α} :
    result.mapError g = .ok value ↔ result = .ok value := by
  cases result <;> simp [Except.mapError]

/-- A computation with its error mapped fails exactly when the computation fails.

The error it gives is the map of the error of the computation. -/
theorem mapError_eq_error_iff {ε' : Type} {g : ε → ε'} {result : Except ε α} {error : ε'} :
    result.mapError g = .error error ↔ ∃ e, result = .error e ∧ g e = error := by
  cases result <;> simp [Except.mapError]

/-- A computation with its error mapped fails only with the map of an error of the computation. -/
theorem mapError_eq_error {ε' : Type} {g : ε → ε'} {result : Except ε α} {error : ε'}
    (h : result.mapError g = .error error) : ∃ e, result = .error e ∧ g e = error :=
  mapError_eq_error_iff.mp h

/-- A property that each successful step keeps holds after a successful fold. -/
theorem foldlM_ok_invariant {g : β → α → Except ε β} (P : β → Prop)
    (step : ∀ b x b', P b → g b x = .ok b' → P b') :
    ∀ {xs : List α} {b b' : β}, P b → xs.foldlM g b = .ok b' → P b'
  | [], _, _, holds, computed => by
    simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at computed
    exact computed ▸ holds
  | x :: _, b, _, holds, computed => by
    rw [List.foldlM_cons, bind_ok_iff] at computed
    obtain ⟨middle, first, rest⟩ := computed
    exact foldlM_ok_invariant P step (step b x middle holds first) rest

/-- A fold that adds a weight for each input to a bound keeps a property of the state and bound.

It needs each successful step to keep the property, with the weight of its input added to the bound.

The end then has the property with the start bound plus the sum of the weights. -/
theorem foldlM_ok_weighted {α β ε : Type} {g : β → α → Except ε β} (P : β → Nat → Prop)
    (weight : α → Nat) (step : ∀ b x b' c, P b c → g b x = .ok b' → P b' (c + weight x)) :
    ∀ {xs : List α} {b b' : β} {c : Nat}, P b c → xs.foldlM g b = .ok b' →
      P b' (c + (xs.map weight).sum)
  | [], _, _, _, holds, computed => by
    simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at computed
    subst computed
    simpa using holds
  | x :: _, b, _, c, holds, computed => by
    rw [List.foldlM_cons, bind_ok_iff] at computed
    obtain ⟨middle, first, rest⟩ := computed
    have := foldlM_ok_weighted P weight step (step b x middle c holds first) rest
    simpa [Nat.add_assoc] using this

/-- A successful fold raises a measure of its state by at most the summed weights of its inputs.

Each successful step must raise the measure by at most the weight of its input. -/
theorem foldlM_ok_le_add_sum {α β ε : Type} {g : β → α → Except ε β} (measure : β → Nat)
    (weight : α → Nat) (step : ∀ b x b', g b x = .ok b' → measure b' ≤ measure b + weight x)
    {xs : List α} {b b' : β} (computed : xs.foldlM g b = .ok b') :
    measure b' ≤ measure b + (xs.map weight).sum := by
  simpa using foldlM_ok_weighted (fun s c => measure s ≤ measure b + c) weight
    (fun s x s' c held ok => by have := step s x s' ok; omega) (c := 0) (by simp) computed

/-- A fold keeps a property when each step of an item of the list keeps it. -/
theorem foldlM_ok_invariant_of_mem {g : β → α → Except ε β} (P : β → Prop) :
    ∀ {xs : List α}, (∀ b x b', x ∈ xs → P b → g b x = .ok b' → P b') →
      ∀ {b b' : β}, P b → xs.foldlM g b = .ok b' → P b'
  | [], _, _, _, holds, computed => by
    simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at computed
    exact computed ▸ holds
  | x :: _, step, b, _, holds, computed => by
    rw [List.foldlM_cons, bind_ok_iff] at computed
    obtain ⟨middle, first, rest⟩ := computed
    exact foldlM_ok_invariant_of_mem P (fun b y b' mem => step b y b' (List.mem_cons_of_mem x mem))
      (step b x middle List.mem_cons_self holds first) rest

/-- A fold of `g` from `init` over `xs` reaches `before` just before the element `x` of `xs`. -/
def FoldVisits (g : β → α → Except ε β) (init : β) (xs : List α) (before : β) (x : α) : Prop :=
  ∃ pre post, xs = pre ++ x :: post ∧ pre.foldlM g init = .ok before

/-- A fold keeps a property when each step from a value that the fold reaches keeps it. -/
theorem foldlM_ok_invariant_of_visits {g : β → α → Except ε β} (P : β → Prop) :
    ∀ {xs : List α} {init b' : β},
      (∀ b x b', FoldVisits g init xs b x → P b → g b x = .ok b' → P b') →
      P init → xs.foldlM g init = .ok b' → P b'
  | [], _, _, _, holds, computed => by
    simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at computed
    exact computed ▸ holds
  | x :: rest, init, _, step, holds, computed => by
    rw [List.foldlM_cons, bind_ok_iff] at computed
    obtain ⟨middle, first, tail⟩ := computed
    refine foldlM_ok_invariant_of_visits P (fun b y b' visits => step b y b' ?_)
      (step init x middle ⟨[], rest, rfl, rfl⟩ holds first) tail
    -- A value that the rest reaches, the whole fold reaches after the first step.
    obtain ⟨pre, post, hxs, hpre⟩ := visits
    refine ⟨x :: pre, post, by rw [hxs]; rfl, ?_⟩
    rw [List.foldlM_cons, first]
    exact hpre

/-- A property kept by each step from a value that the fold reaches holds at every such value. -/
theorem invariant_of_foldVisits {g : β → α → Except ε β} (P : β → Prop) {xs : List α} {init : β}
    -- Each step from a value that the fold reaches keeps the property.
    (step : ∀ b x b', FoldVisits g init xs b x → P b → g b x = .ok b' → P b')
    -- The property holds at the start.
    (holds : P init)
    -- The fold reaches `b` just before the element `x`.
    {b : β} {x : α} (visits : FoldVisits g init xs b x) :
    -- The property holds at `b`.
    P b := by
  obtain ⟨pre, post, rfl, reached⟩ := visits
  refine foldlM_ok_invariant_of_visits P (fun b y b' inner => step b y b' ?_) holds reached
  -- A value that a prefix of the list reaches, the whole fold reaches.
  obtain ⟨pre', post', hpre, hreached⟩ := inner
  exact ⟨pre', post' ++ x :: post, by rw [hpre, List.append_assoc, List.cons_append], hreached⟩

/-- What `c` gives at each element of `xs`, at the value that a fold of `g` reaches there.

The collection stops at the first step of `g` that fails, after that step's own values. -/
def foldlMCollect {γ : Type} (g : β → α → Except ε β) (c : β → α → List γ) :
    β → List α → List γ
  | _, [] => []
  | b, x :: rest => c b x ++
    match g b x with
    | .ok next => foldlMCollect g c next rest
    | .error _ => []

/-- A value that `c` gives where the fold visits an element is one of the collected values. -/
theorem mem_foldlMCollect_of_visits {γ : Type} {g : β → α → Except ε β} {c : β → α → List γ}
    {y : γ} : ∀ {xs : List α} {init before : β} {x : α},
      FoldVisits g init xs before x → y ∈ c before x → y ∈ foldlMCollect g c init xs
  | [], _, _, _, ⟨pre, post, split, _⟩, _ => by simp at split
  | z :: rest, init, before, x, ⟨pre, post, split, reached⟩, member => by
    cases pre with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at split
      obtain ⟨rfl, -⟩ := split
      simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at reached
      subst reached
      exact List.mem_append_left _ member
    | cons w pre =>
      simp only [List.cons_append, List.cons.injEq] at split
      obtain ⟨rfl, tail⟩ := split
      rw [List.foldlM_cons, bind_ok_iff] at reached
      obtain ⟨next, first, rest'⟩ := reached
      refine List.mem_append_right _ ?_
      rw [first]
      exact mem_foldlMCollect_of_visits ⟨pre, post, tail, rest'⟩ member

/-- The collection has at most the sum over `xs` of a bound on what `c` gives at each element. -/
theorem length_foldlMCollect_le {γ : Type} {g : β → α → Except ε β} {c : β → α → List γ}
    (bound : α → Nat) (each : ∀ b x, (c b x).length ≤ bound x) :
    ∀ (init : β) (xs : List α), (foldlMCollect g c init xs).length ≤ (xs.map bound).sum
  | _, [] => by simp [foldlMCollect]
  | b, x :: rest => by
    simp only [foldlMCollect, List.length_append, List.map_cons, List.sum_cons]
    refine Nat.add_le_add (each b x) ?_
    split
    · exact length_foldlMCollect_le bound each _ rest
    · exact Nat.zero_le _

/-- Each collected value is one that `c` gives at some value and some element of `xs`. -/
theorem exists_of_mem_foldlMCollect {γ : Type} {g : β → α → Except ε β} {c : β → α → List γ}
    {y : γ} : ∀ {init : β} {xs : List α}, y ∈ foldlMCollect g c init xs →
      ∃ b, ∃ x ∈ xs, y ∈ c b x
  | _, [], member => by simp [foldlMCollect] at member
  | b, x :: rest, member => by
    simp only [foldlMCollect, List.mem_append] at member
    rcases member with here | later
    · exact ⟨b, x, List.mem_cons_self, here⟩
    · split at later
      · obtain ⟨b', x', inRest, inCall⟩ := exists_of_mem_foldlMCollect later
        exact ⟨b', x', List.mem_cons_of_mem _ inRest, inCall⟩
      · simp at later

/-- A fold reads the same result when its two steps agree on every element of the list. -/
theorem foldlM_congr_mem {α β ε : Type} {f g : β → α → Except ε β} :
    ∀ (items : List α) (init : β), (∀ x ∈ items, ∀ acc, f acc x = g acc x) →
      items.foldlM f init = items.foldlM g init
  | [], _, _ => rfl
  | x :: rest, init, agree => by
    simp only [List.foldlM_cons, agree x List.mem_cons_self init]
    cases g init x with
    | error _ => rfl
    | ok next =>
      exact foldlM_congr_mem rest next fun y member acc =>
        agree y (List.mem_cons_of_mem _ member) acc

/-- A fold whose steps fail only with errors of a property fails only with them.

The steps need only do so from an accumulator that holds an invariant. -/
theorem foldlM_error_of_step {g : β → α → Except ε β} (I : β → Prop) (Q : ε → Prop)
    (keep : ∀ b x b', I b → g b x = .ok b' → I b')
    (step : ∀ b x e, I b → g b x = .error e → Q e) :
    ∀ {xs : List α} {b : β} {e : ε}, I b → xs.foldlM g b = .error e → Q e
  | [], _, _, _, h => by cases h
  | x :: _, b, e, hb, h => by
    rw [List.foldlM_cons] at h
    rcases bind_eq_error h with h | ⟨b', hb', h⟩
    · exact step b x e hb h
    · exact foldlM_error_of_step I Q keep step (keep b x b' hb hb') h

/-- A fold whose steps on its own items fail only with errors of a property fails only with them.

The steps need only do so from an accumulator that holds an invariant. -/
theorem foldlM_error_of_step_of_mem {g : β → α → Except ε β} (I : β → Prop) (Q : ε → Prop) :
    ∀ {xs : List α}, (∀ b x b', x ∈ xs → I b → g b x = .ok b' → I b') →
      (∀ b x e, x ∈ xs → I b → g b x = .error e → Q e) →
      ∀ {b : β} {e : ε}, I b → xs.foldlM g b = .error e → Q e
  | [], _, _, _, _, _, h => by cases h
  | x :: _, keep, step, b, e, hb, h => by
    rw [List.foldlM_cons] at h
    rcases bind_eq_error h with h | ⟨b', hb', h⟩
    · exact step b x e List.mem_cons_self hb h
    · exact foldlM_error_of_step_of_mem I Q
        (fun b y b' mem => keep b y b' (List.mem_cons_of_mem x mem))
        (fun b y e mem => step b y e (List.mem_cons_of_mem x mem))
        (keep b x b' List.mem_cons_self hb hb') h

/-- A fold whose steps never fail with a given error never fails with it. -/
theorem foldlM_ne_error_of_step {g : β → α → Except ε β} {e : ε}
    (step : ∀ b x, g b x ≠ .error e) (xs : List α) (b : β) : xs.foldlM g b ≠ .error e := fun h =>
  foldlM_error_of_step (fun _ => True) (· ≠ e) (fun _ _ _ _ _ => trivial)
    (fun b x _ _ he => by rintro rfl; exact step b x he) trivial h rfl

/-- A fold whose steps each keep the accumulator or fail with one error fails exactly when one does.

A property of each item says which of the two its step does. -/
theorem foldlM_eq_ite_of_step {g : β → α → Except ε β} {p : α → Prop} {b : β} {e : ε} :
    ∀ {xs : List α} [Decidable (∃ x ∈ xs, p x)],
      (∀ x ∈ xs, ¬ p x → g b x = .ok b) → (∀ x ∈ xs, p x → g b x = .error e) →
      xs.foldlM g b = if ∃ x ∈ xs, p x then .error e else .ok b
  | [], _, _, _ => by simp [pure, Except.pure]
  | x :: xs, _, keep, fail => by
    rw [List.foldlM_cons]
    by_cases hx : p x
    · rw [fail x List.mem_cons_self hx, ite_eq_left ⟨x, List.mem_cons_self, hx⟩]
      rfl
    -- The item keeps the accumulator, so the rest of the fold decides.
    · have : Decidable (∃ y ∈ xs, p y) := Classical.propDecidable _
      rw [keep x List.mem_cons_self hx]
      change xs.foldlM g b = _
      rw [foldlM_eq_ite_of_step (fun y mem => keep y (List.mem_cons_of_mem x mem))
        (fun y mem => fail y (List.mem_cons_of_mem x mem))]
      by_cases rest : ∃ y ∈ xs, p y
      · obtain ⟨y, mem, hy⟩ := rest
        rw [ite_eq_left ⟨y, mem, hy⟩, ite_eq_left ⟨y, List.mem_cons_of_mem x mem, hy⟩]
      · rw [ite_eq_right rest, ite_eq_right]
        rintro ⟨y, mem, hy⟩
        rcases List.mem_cons.mp mem with rfl | mem
        · exact hx hy
        · exact rest ⟨y, mem, hy⟩

/-- A fold succeeds when each step succeeds and keeps an invariant that holds at the start. -/
theorem foldlM_exists_ok_of_invariant {σ : Type} {g : σ → α → Except ε σ}
    (P : σ → Prop) {xs : List α} (step : ∀ acc, ∀ x ∈ xs, P acc → ∃ r, g acc x = .ok r ∧ P r) :
    ∀ init, P init → ∃ out, xs.foldlM g init = .ok out := by
  induction xs with
  | nil => exact fun init _ => ⟨init, rfl⟩
  | cons x xs ih =>
    intro init holds
    obtain ⟨middle, first, kept⟩ := step init x List.mem_cons_self holds
    obtain ⟨out, rest⟩ :=
      ih (fun acc y member => step acc y (List.mem_cons_of_mem x member)) middle kept
    exact ⟨out, by simp only [List.foldlM_cons, bind, Except.bind, first, rest]⟩

/-- A fold over inputs with distinct keys succeeds when each step from a ready state succeeds.

Each step must keep ready the inputs with another key. -/
theorem foldlM_exists_ok_of_distinct {α σ ε : Type} {step : σ → α → Except ε σ}
    (key : α → Nat) (Ready : σ → α → Prop)
    (advance : ∀ last x, Ready last x → ∃ next, step last x = .ok next ∧
      ∀ y, key y ≠ key x → Ready last y → Ready next y) :
    ∀ (xs : List α) (start : σ), (xs.map key).Nodup → (∀ x ∈ xs, Ready start x) →
      ∃ out, xs.foldlM step start = .ok out
  | [], start, _, _ => ⟨start, rfl⟩
  | x :: rest, start, distinct, ready => by
    rw [List.map_cons, List.nodup_cons] at distinct
    obtain ⟨next, stepped, keeps⟩ := advance start x (ready x List.mem_cons_self)
    obtain ⟨out, folded⟩ := foldlM_exists_ok_of_distinct key Ready advance rest next distinct.2
      fun y member => keeps y (fun same => distinct.1 (same ▸ List.mem_map_of_mem member))
        (ready y (List.mem_cons_of_mem _ member))
    exact ⟨out, by rw [List.foldlM_cons, stepped]; exact folded⟩

/-- A successful fold reaches each of its steps, and the result of each step relates to the end. -/
theorem foldlM_ok_steps {g : β → α → Except ε β} (R : β → β → Prop)
    -- The relation `R` is reflexive.
    (refl : ∀ b, R b b)
    -- The relation `R` is transitive.
    (trans : ∀ {a b c}, R a b → R b c → R a c)
    -- Each successful step relates its start to its result.
    (step : ∀ b x b', g b x = .ok b' → R b b') :
    -- The fold of `xs` from `b` succeeds with `b'`.
    ∀ {xs : List α} {b b' : β}, xs.foldlM g b = .ok b' →
      -- The start relates to the end.
      R b b' ∧
      -- For the step at index `i`, from 0, the fold of the first `i` inputs succeeds with `mid`.
      ∀ i (hi : i < xs.length), ∃ mid next,
        (xs.take i).foldlM g b = .ok mid ∧
        -- That step succeeds with `next`.
        g mid xs[i] = .ok next ∧
        -- The result `next` relates to the end.
        R next b'
  | [], b, _, computed => by
    simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at computed
    exact ⟨computed ▸ refl b, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | x :: _, b, _, computed => by
    rw [List.foldlM_cons, bind_ok_iff] at computed
    obtain ⟨middle, first, rest⟩ := computed
    obtain ⟨hRest, hSteps⟩ := foldlM_ok_steps R refl trans step rest
    refine ⟨trans (step b x middle first) hRest, fun i hi => ?_⟩
    cases i with
    | zero => exact ⟨b, middle, rfl, first, hRest⟩
    | succ i =>
      obtain ⟨mid, next, hMid, hNext, hEnd⟩ := hSteps i (Nat.lt_of_succ_lt_succ hi)
      refine ⟨mid, next, ?_, hNext, hEnd⟩
      rw [List.take_succ_cons, List.foldlM_cons, first]
      exact hMid

/-- A successful fold carries a reflexive, transitive step relation from start to end. -/
theorem foldlM_ok_rel {g : β → α → Except ε β} (R : β → β → Prop)
    (refl : ∀ b, R b b) (trans : ∀ {a b c}, R a b → R b c → R a c)
    (step : ∀ b x b', g b x = .ok b' → R b b') {xs : List α} {b b' : β}
    (computed : xs.foldlM g b = .ok b') : R b b' :=
  (foldlM_ok_steps R refl trans step computed).1

/-- A fold that succeeds succeeds at the step of each member.

The list splits at the member, and the step runs on the state that the earlier members leave.

The list is split by append, not by an index. -/
theorem foldlM_ok_of_mem {g : β → α → Except ε β} {xs : List α} {x : α} {start done : β}
    (member : x ∈ xs) (computed : xs.foldlM g start = .ok done) :
    ∃ pre post before after, xs = pre ++ x :: post ∧ pre.foldlM g start = .ok before ∧
      g before x = .ok after := by
  obtain ⟨pre, post, split⟩ := List.append_of_mem member
  rw [split, List.foldlM_append] at computed
  obtain ⟨before, earlier, rest⟩ := bind_ok_iff.mp computed
  rw [List.foldlM_cons] at rest
  obtain ⟨after, step, -⟩ := bind_ok_iff.mp rest
  exact ⟨pre, post, before, after, split, earlier, step⟩

/-- A successful fold over inputs with distinct keys changes a view only at the key `k`. -/
theorem foldlM_ok_pointwise {γ κ : Type} {g : β → α → Except ε β} (P : β → Prop)
    (view : β → γ) (key : α → κ) (k : κ) (H : α → γ → γ) :
    -- No two inputs have the same key.
    ∀ {xs : List α}, (xs.map key).Nodup →
    -- Each successful step from a state with the invariant `P` keeps the invariant.
    (∀ x ∈ xs, ∀ b b', P b → g b x = .ok b' → P b') →
    -- A successful step from a state with `P` on an input of a key other than `k` keeps the view.
    (∀ x ∈ xs, ∀ b b', P b → g b x = .ok b' → key x ≠ k → view b' = view b) →
    -- A successful step from a state with `P` on an input `x` of key `k` applies `H x` to the view.
    (∀ x ∈ xs, ∀ b b', P b → g b x = .ok b' → key x = k → view b' = H x (view b)) →
    -- The start holds the invariant.
    ∀ {b b' : β}, P b →
    -- The fold from the start succeeds with the end `b'`.
    xs.foldlM g b = .ok b' →
      -- The end keeps the invariant.
      P b' ∧
      -- With no input of key `k`, the end has the view of the start.
      ((∀ x ∈ xs, key x ≠ k) → view b' = view b) ∧
        -- With one, the end has the view that its step makes from the view of the start.
        (∀ x ∈ xs, key x = k → view b' = H x (view b))
  | [], _, _, _, _, b, b', holds, computed => by
    simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at computed
    subst computed
    exact ⟨holds, fun _ => rfl, fun _ member => absurd member List.not_mem_nil⟩
  | x :: _, distinct, keeps, other, self, b, _, holds, computed => by
    rw [List.foldlM_cons, bind_ok_iff] at computed
    obtain ⟨middle, first, rest⟩ := computed
    obtain ⟨head, tail⟩ := List.nodup_cons.mp distinct
    have hMiddle := keeps x List.mem_cons_self b middle holds first
    obtain ⟨hEnd, hNone, hSome⟩ := foldlM_ok_pointwise P view key k H tail
      (fun y hy => keeps y (List.mem_cons_of_mem _ hy))
      (fun y hy => other y (List.mem_cons_of_mem _ hy))
      (fun y hy => self y (List.mem_cons_of_mem _ hy)) hMiddle rest
    refine ⟨hEnd, fun missing => ?_, fun y member hy => ?_⟩
    · rw [hNone fun y hy => missing y (List.mem_cons_of_mem _ hy)]
      exact other x List.mem_cons_self b middle holds first (missing x List.mem_cons_self)
    · rcases List.mem_cons.mp member with rfl | member
      · rw [hNone fun z hz hkz => head (List.mem_map.mpr ⟨z, hz, hkz.trans hy.symm⟩)]
        exact self y List.mem_cons_self b middle holds first hy
      · rw [hSome y member hy,
          other x List.mem_cons_self b middle holds first fun hkx =>
            head (List.mem_map.mpr ⟨y, member, hy.trans hkx.symm⟩)]

/-- Every input of a successful fold meets a condition that each successful step checks. -/
theorem foldlM_forall_of_ok {σ : Type} {g : σ → α → Except ε σ} {P : α → Prop}
    (step : ∀ acc x r, g acc x = .ok r → P x) :
    ∀ (xs : List α) init out, xs.foldlM g init = .ok out → ∀ x ∈ xs, P x
  | [], _, _, _, _, member => absurd member List.not_mem_nil
  | x :: xs, init, out, computed, y, member => by
    rw [List.foldlM_cons, bind_ok_iff] at computed
    obtain ⟨middle, first, rest⟩ := computed
    rcases List.mem_cons.mp member with rfl | member
    · exact step init y middle first
    · exact foldlM_forall_of_ok step xs middle out rest y member

/-- A fold whose every step succeeds with a pure step returns the pure fold. -/
theorem foldlM_eq_ok_foldl {σ : Type} {g : σ → α → Except ε σ} {step : σ → α → σ}
    {L : List α} (pureStep : ∀ acc x, x ∈ L → g acc x = .ok (step acc x)) :
    ∀ init, L.foldlM g init = .ok (L.foldl step init) := by
  induction L with
  | nil => intro init; rfl
  | cons x xs ih =>
    intro init
    rw [List.foldlM_cons, pureStep init x List.mem_cons_self, List.foldl_cons]
    simp only [bind, Except.bind]
    exact ih (fun acc y member => pureStep acc y (List.mem_cons_of_mem x member)) _

/-- A fold over inputs with distinct keys, whose steps cannot fail, changes a view only at `k`. -/
theorem foldl_pointwise {γ κ : Type} (g : β → α → β) (P : β → Prop) (view : β → γ)
    (key : α → κ) (k : κ) (H : α → γ → γ) {xs : List α}
    -- No two inputs have the same key.
    (distinct : (xs.map key).Nodup)
    -- Each step keeps the invariant `P`.
    (keeps : ∀ x ∈ xs, ∀ b, P b → P (g b x))
    -- A step whose input has another key than `k` keeps the view.
    (other : ∀ x ∈ xs, ∀ b, P b → key x ≠ k → view (g b x) = view b)
    -- A step whose input has the key `k` applies `H` of that input to the view.
    (self : ∀ x ∈ xs, ∀ b, P b → key x = k → view (g b x) = H x (view b)) {b : β}
    -- The start holds the invariant.
    (holds : P b) :
    -- The end keeps the invariant.
    P (xs.foldl g b) ∧
      -- With no input of key `k`, the end has the view of the start.
      ((∀ x ∈ xs, key x ≠ k) → view (xs.foldl g b) = view b) ∧
      -- With one, the end has the view that its step makes from the view of the start.
      (∀ x ∈ xs, key x = k → view (xs.foldl g b) = H x (view b)) :=
  -- The result is that of the fold whose steps can fail, with steps that never do.
  foldlM_ok_pointwise (ε := Empty) (g := fun b x => .ok (g b x)) P view key k H distinct
    (fun x hx b _ hb h => by cases h; exact keeps x hx b hb)
    (fun x hx b _ hb h => by cases h; exact other x hx b hb)
    (fun x hx b _ hb h => by cases h; exact self x hx b hb) holds
    (foldlM_eq_ok_foldl (fun _ _ _ => rfl) b)

/-- A fold whose steps all succeed returns no error. -/
theorem foldlM_ne_error {σ : Type} {g : σ → α → Except ε σ} {e : ε} :
    ∀ (xs : List α) (init : σ), (∀ acc, ∀ x ∈ xs, ∃ r, g acc x = .ok r) →
      xs.foldlM g init ≠ .error e
  | [], _, _ => fun h => nomatch h
  | x :: xs, init, h => by
    obtain ⟨r, first⟩ := h init x List.mem_cons_self
    simp only [List.foldlM_cons, bind, Except.bind, first]
    exact foldlM_ne_error xs r fun acc y member => h acc y (List.mem_cons_of_mem x member)

/-- A fold that appends each output returns its start, then the outputs of the map, flattened.

When the map fails, the fold fails with the same error. -/
theorem foldlM_append_eq_flatten_mapM {γ : Type} {g : α → Except ε (Array γ)} (xs : List α)
    (init : Array γ) :
    xs.foldlM (fun acc x => return acc ++ (← g x)) init =
      (return init ++ (← xs.mapM g).toArray.flatten) := by
  induction xs generalizing init with
  | nil => simp [bind, Except.bind, pure, Except.pure]
  | cons x xs ih =>
    rw [List.foldlM_cons, List.mapM_cons]
    simp only [ih]
    cases g x <;> cases xs.mapM g <;>
      simp [bind, Except.bind, pure, Except.pure, ← Array.toList_inj]

/-- Each element of a list gives a result when the monadic flat map over the list succeeds. -/
theorem flatMapM_ok_of_mem {α β ε : Type} {f : α → Except ε (List β)} :
    ∀ {xs : List α} {ys : List β}, xs.flatMapM f = .ok ys → ∀ x ∈ xs, ∃ zs, f x = .ok zs
  | [], _, _, _, mem => by cases mem
  | x :: xs, ys, h, y, mem => by
    rw [List.flatMapM_cons, bind_ok_iff] at h
    obtain ⟨zs, first, h⟩ := h
    rw [bind_ok_iff] at h
    obtain ⟨rest, restOk, -⟩ := h
    rcases List.mem_cons.mp mem with rfl | mem
    · exact ⟨zs, first⟩
    · exact flatMapM_ok_of_mem restOk y mem

/-- Two functions that agree on every element of a list give one monadic flat map over it. -/
theorem flatMapM_congr {m : Type → Type} [Monad m] [LawfulMonad m] {α β : Type}
    {f g : α → m (List β)} :
    ∀ {xs : List α}, (∀ x ∈ xs, f x = g x) → xs.flatMapM f = xs.flatMapM g
  | [], _ => rfl
  | x :: rest, agree => by
    rw [List.flatMapM_cons, List.flatMapM_cons, agree x List.mem_cons_self,
      flatMapM_congr fun y mem => agree y (List.mem_cons_of_mem _ mem)]

/-- An element of a monadic flat map comes from the list of one element, and each such counts. -/
theorem mem_of_flatMapM_ok {α β ε : Type} {f : α → Except ε (List β)} :
    ∀ {xs : List α} {ys : List β}, xs.flatMapM f = .ok ys →
      ∀ y, y ∈ ys ↔ ∃ x ∈ xs, ∃ zs, f x = .ok zs ∧ y ∈ zs
  | [], ys, h, y => by
    simp only [List.flatMapM_nil, pure, Except.pure, Except.ok.injEq] at h
    simp [← h]
  | x :: xs, ys, h, y => by
    rw [List.flatMapM_cons, bind_ok_iff] at h
    obtain ⟨zs, first, h⟩ := h
    rw [bind_ok_iff] at h
    obtain ⟨rest, restOk, h⟩ := h
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    rw [List.mem_append, mem_of_flatMapM_ok restOk]
    constructor
    · rintro (mem | ⟨x', mem', zs', ok', mem''⟩)
      · exact ⟨x, List.mem_cons_self, zs, first, mem⟩
      · exact ⟨x', List.mem_cons_of_mem _ mem', zs', ok', mem''⟩
    · rintro ⟨x', mem', zs', ok', mem''⟩
      rcases List.mem_cons.mp mem' with rfl | mem'
      · rw [first, Except.ok.injEq] at ok'
        exact .inl (ok' ▸ mem'')
      · exact .inr ⟨x', mem', zs', ok', mem''⟩

/-- A monadic filter map in `Except` succeeds when each call succeeds. -/
theorem filterMapM_ok_of_forall {α β ε : Type} {f : α → Except ε (Option β)} :
    ∀ {l : List α}, (∀ x ∈ l, ∃ y, f x = .ok y) → ∃ out, l.filterMapM f = .ok out
  | [], _ => ⟨[], rfl⟩
  | x :: l, each => by
    obtain ⟨y, first⟩ := each x List.mem_cons_self
    obtain ⟨rest, restOk⟩ :=
      filterMapM_ok_of_forall fun x' mem => each x' (List.mem_cons_of_mem _ mem)
    cases y with
    | none => exact ⟨rest, by simp [List.filterMapM_cons, first, restOk, bind, Except.bind]⟩
    | some z =>
      exact ⟨z :: rest, by simp [List.filterMapM_cons, first, restOk, bind, Except.bind, pure,
        Except.pure]⟩

/-- A monadic filter map in `Except` that succeeds is the filter map of the values of its calls. -/
theorem eq_filterMap_of_filterMapM_ok {α β ε : Type} {f : α → Except ε (Option β)}
    {g : α → Option β} :
    ∀ {l : List α} {out : List β}, (∀ x ∈ l, ∀ y, f x = .ok y → g x = y) →
      l.filterMapM f = .ok out → out = l.filterMap g
  | [], out, _, mapped => by
    simp only [List.filterMapM_nil, pure, Except.pure, Except.ok.injEq] at mapped
    simp [← mapped]
  | x :: l, out, values, mapped => by
    rw [List.filterMapM_cons, bind_ok_iff] at mapped
    obtain ⟨image, first, mapped⟩ := mapped
    have rest : ∀ x' ∈ l, ∀ y, f x' = .ok y → g x' = y :=
      fun x' member => values x' (List.mem_cons_of_mem x member)
    rw [List.filterMap_cons, values x List.mem_cons_self image first]
    cases image with
    | none => exact eq_filterMap_of_filterMapM_ok rest mapped
    | some z =>
      simp only at mapped
      rw [bind_ok_iff] at mapped
      obtain ⟨tail, tailOk, mapped⟩ := mapped
      simp only [pure, Except.pure, Except.ok.injEq] at mapped
      subst mapped
      simp only [eq_filterMap_of_filterMapM_ok rest tailOk]

/-- A monadic filter map in `Except` that succeeds has succeeded on each element. -/
theorem filterMapM_ok_of_mem {α β ε : Type} {f : α → Except ε (Option β)} :
    ∀ {l : List α} {out : List β}, l.filterMapM f = .ok out → ∀ x ∈ l, ∃ y, f x = .ok y
  | [], _, _, _, absent => absurd absent List.not_mem_nil
  | x :: l, out, mapped, x', member => by
    rw [List.filterMapM_cons, bind_ok_iff] at mapped
    obtain ⟨image, first, mapped⟩ := mapped
    rcases List.mem_cons.mp member with rfl | member
    · exact ⟨image, first⟩
    cases image with
    | none => exact filterMapM_ok_of_mem mapped x' member
    | some z =>
      simp only [bind_ok_iff] at mapped
      obtain ⟨_, tailOk, -⟩ := mapped
      exact filterMapM_ok_of_mem tailOk x' member

/-! ## Maps in `Option` -/

/-- A map in `Option` that succeeds has one output for each input. -/
theorem mapM_some_length {α β : Type} {g : α → Option β} :
    ∀ {xs : List α} {ys : List β}, xs.mapM g = some ys → ys.length = xs.length
  | [], ys, h => by simp at h; subst h; simp
  | x :: xs, ys, h => by
    simp only [List.mapM_cons, bind, Option.bind, pure] at h
    cases hx : g x <;> simp only [hx] at h
    · cases h
    · cases hr : xs.mapM g <;> simp only [hr, Option.some.injEq] at h
      · cases h
      · subst h; simp [mapM_some_length hr]

/-- Output `i` of a map in `Option` that succeeds is the image of input `i`. -/
theorem mapM_some_getElem? {α β : Type} {g : α → Option β} :
    ∀ {xs : List α} {ys : List β}, xs.mapM g = some ys → ∀ i : Nat, ys[i]? = xs[i]?.bind g
  | [], ys, h, i => by simp at h; subst h; simp
  | x :: xs, ys, h, i => by
    simp only [List.mapM_cons, bind, Option.bind, pure] at h
    cases hx : g x <;> simp only [hx] at h
    · cases h
    · cases hr : xs.mapM g <;> simp only [hr, Option.some.injEq] at h
      · cases h
      · subst h
        cases i with
        | zero => simp [hx]
        | succ i => simpa using mapM_some_getElem? hr i

/-- A map in `Option` succeeds exactly when the function succeeds on every input. -/
theorem isSome_mapM_iff {α β : Type} {g : α → Option β} :
    ∀ {xs : List α}, (xs.mapM g).isSome ↔ ∀ x ∈ xs, (g x).isSome
  | [] => by simp
  | x :: xs => by
    have ih := isSome_mapM_iff (g := g) (xs := xs)
    simp only [List.mapM_cons, bind, Option.bind, pure, List.mem_cons, forall_eq_or_imp]
    cases hx : g x <;> cases hr : xs.mapM g <;> simp_all

/-! ## Maps in a lawful monad -/

/-- Two continuations of a map agree after it, when they agree on every result of its length. -/
theorem mapM_bind_congr_length {m : Type → Type} [Monad m] [LawfulMonad m] {α β γ : Type}
    (g : α → m β) (xs : List α) {k k' : List β → m γ}
    (same : ∀ ys : List β, ys.length = xs.length → k ys = k' ys) :
    xs.mapM g >>= k = xs.mapM g >>= k' := by
  induction xs generalizing k k' with
  | nil =>
    simp only [List.mapM_nil, pure_bind]
    exact same [] rfl
  | cons x rest ih =>
    simp only [List.mapM_cons, bind_assoc, pure_bind]
    exact bind_congr fun y => ih fun ys count => same (y :: ys) (by simp [count])

/-- A successful indexed map over a list appends one image for each input, at its index. -/
private theorem mapIdxM_go_ok {ε α β : Type} {g : Nat → α → Except ε β} :
    ∀ (inputs : List α) (acc : Array β) (outputs : List β),
      List.mapIdxM.go g inputs acc = .ok outputs →
        outputs.length = acc.size + inputs.length ∧
        (∀ k < acc.size, outputs[k]? = acc[k]?) ∧
        ∀ (k : Nat) (inside : k < inputs.length), ∃ output,
          outputs[acc.size + k]? = some output ∧ g (acc.size + k) inputs[k] = .ok output := by
  intro inputs
  induction inputs with
  | nil =>
    intro acc outputs done
    simp only [List.mapIdxM.go, pure, Except.pure, Except.ok.injEq] at done
    subst done
    simp
  | cons input rest ih =>
    intro acc outputs done
    simp only [List.mapIdxM.go, bind, Except.bind] at done
    cases step : g acc.size input with
    | error e => rw [step] at done; cases done
    | ok output =>
      rw [step] at done
      obtain ⟨length, kept, images⟩ := ih _ _ done
      refine ⟨by simp [length]; omega, fun k hk => ?_, fun k hk => ?_⟩
      · rw [kept k (by simp; omega)]
        simp [Array.getElem?_push, Nat.ne_of_lt hk]
      · cases k with
        | zero =>
          have first := kept acc.size (by simp)
          exact ⟨output, by simpa using first, by simpa using step⟩
        | succ k =>
          obtain ⟨image, found, mapped⟩ := images k (by simpa using hk)
          refine ⟨image, ?_, ?_⟩
          · simpa [Nat.add_assoc, Nat.add_comm 1 k] using found
          · simpa [Nat.add_assoc, Nat.add_comm 1 k] using mapped

/-- A successful indexed map over an array keeps its size, and maps each input at its index. -/
theorem mapIdxM_ok_getElem {ε α β : Type} {g : Nat → α → Except ε β} {inputs : Array α}
    {outputs : Array β} (done : inputs.mapIdxM g = .ok outputs) :
    ∃ same : outputs.size = inputs.size,
      ∀ (k : Nat) (inside : k < inputs.size), g k inputs[k] = .ok outputs[k] := by
  have listed := Array.toList_mapIdxM (xs := inputs) (f := g)
  rw [done] at listed
  obtain ⟨length, -, images⟩ := mapIdxM_go_ok inputs.toList #[] outputs.toList listed.symm
  have same : outputs.size = inputs.size := by simpa using length
  refine ⟨same, fun k inside => ?_⟩
  obtain ⟨image, found, mapped⟩ := images k (by simpa using inside)
  simp only [List.size_toArray, List.length_nil, Nat.zero_add] at found mapped
  rw [Array.getElem_toList] at mapped
  rw [Array.getElem?_toList, Array.getElem?_eq_getElem (same ▸ inside)] at found
  rw [mapped, Option.some.inj found]

/-- An indexed map over a list succeeds when each step succeeds, at its index. -/
private theorem mapIdxM_go_exists_ok {ε α β : Type} {g : Nat → α → Except ε β} :
    ∀ (inputs : List α) (acc : Array β),
      (∀ (k : Nat) (inside : k < inputs.length),
        ∃ output, g (acc.size + k) inputs[k] = .ok output) →
        ∃ outputs, List.mapIdxM.go g inputs acc = .ok outputs := by
  intro inputs
  induction inputs with
  | nil => exact fun acc _ => ⟨_, rfl⟩
  | cons input rest ih =>
    intro acc each
    obtain ⟨output, step⟩ := each 0 (by simp)
    obtain ⟨outputs, done⟩ := ih (acc.push output) fun k inside => by
      obtain ⟨image, mapped⟩ := each (k + 1) (by simpa using inside)
      exact ⟨image, by simpa [Nat.add_assoc, Nat.add_comm 1 k] using mapped⟩
    refine ⟨outputs, ?_⟩
    simp only [Nat.add_zero, List.getElem_cons_zero] at step
    simp only [List.mapIdxM.go, bind, Except.bind, step]
    exact done

/-- An indexed map over an array succeeds when each step succeeds, at its index. -/
theorem mapIdxM_exists_ok {ε α β : Type} {g : Nat → α → Except ε β} {inputs : Array α}
    (each : ∀ (k : Nat) (inside : k < inputs.size), ∃ output, g k inputs[k] = .ok output) :
    ∃ outputs, inputs.mapIdxM g = .ok outputs := by
  obtain ⟨outputs, done⟩ := mapIdxM_go_exists_ok (g := g) inputs.toList #[] fun k inside => by
    simpa using each k (by simpa using inside)
  have listed := Array.toList_mapIdxM (xs := inputs) (f := g)
  have viaList : inputs.toList.mapIdxM g = .ok outputs := done
  rw [viaList] at listed
  cases mapped : inputs.mapIdxM g with
  | error e => rw [mapped] at listed; cases listed
  | ok out => exact ⟨out, rfl⟩

end EthLib.Base
