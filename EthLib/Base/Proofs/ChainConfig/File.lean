module

public import EthLib.Base.ChainConfig.File
public import EthLib.Base.ChainConfig.Networks
import EthLib.Base.Except
public import EthLib.Base.Proofs.ChainConfig.Basic
public import EthLib.Base.Proofs.ChainConfig.BlobSchedule
public import EthLib.Base.Proofs.Json.Object
import EthLib.Base.Proofs.List
import EthLib.Base.Proofs.MapM

/-!
# Proofs: the configuration file of a client

What the writer wrote reads back whole, and mainnet, Hoodi and Sepolia can be written.

What the reader gives is ordered, with the latest entry reached as its blob schedule.

Two errors of the reader with one code come from one constructor.
-/

@[expose] public section

namespace EthLib.Base.ChainConfig.File

open Lean (Json)

/-- A list where no element failing a test precedes one passing it splits by the test. -/
private theorem eq_filter_append {α : Type} {R : α → α → Prop} {p : α → Bool}
    (hR : ∀ x y, p x = false → p y = true → ¬R x y) :
    ∀ {l : List α}, l.Pairwise R → l = l.filter p ++ l.filter (fun x => !p x)
  | [], _ => rfl
  | x :: l, hl => by
    rw [List.pairwise_cons] at hl
    have ih := eq_filter_append hR hl.2
    cases hx : p x
    · have : l.filter p = [] := List.filter_eq_nil_iff.2 fun y hy hpy =>
        hR x y hx (by simpa using hpy) (hl.1 y hy)
      rw [this] at ih
      simp [hx, this]
      exact ih
    · simp [hx]
      exact ih

/-- Appending the elements of a list that pass a test none of them passes appends nothing. -/
private theorem append_filter_of_forall_false {α : Type} {front l : List α} {p : α → Bool}
    (h : ∀ x ∈ l, p x = false) : front ++ l.filter p = front := by
  rw [List.filter_eq_nil_iff.2 fun x hx => by simp [h x hx], List.append_nil]

/-- Looking up each key of a sorted list of keys, in order, lists the elements back. -/
private theorem filterMap_find? {α : Type} {key : α → Fork} :
    ∀ {names : List (Fork × String)} {l : List α}, names.Pairwise (fun a b => a.1 < b.1) →
      l.Pairwise (fun x y => key x < key y) → (∀ x ∈ l, key x ∈ names.map Prod.fst) →
      names.filterMap (fun p => l.find? fun x => key x = p.1) = l
  | [], [], _, _, _ => rfl
  | [], x :: l, _, _, hm => absurd (hm x (by simp)) (by simp)
  | p :: names, l, hn, hl, hm => by
    rw [List.pairwise_cons] at hn
    cases l with
    | nil => simp
    | cons x l =>
      rw [List.pairwise_cons] at hl
      by_cases hx : key x = p.1
      · -- The first key is looked up first, and the later keys skip its element.
        have rest : names.filterMap (fun q => (x :: l).find? fun y => key y = q.1) =
            names.filterMap (fun q => l.find? fun y => key y = q.1) := by
          refine filterMap_congr fun q hq => ?_
          have : key x ≠ q.1 := fun e => Nat.lt_irrefl _ (e ▸ hx ▸ hn.1 q hq)
          simp [this]
        rw [List.filterMap_cons, List.find?_cons, rest]
        simp only [hx, decide_true]
        congr 1
        refine filterMap_find? hn.2 hl.2 fun y hy => ?_
        have hxy := hl.1 y hy
        rcases List.mem_cons.1 (hm y (by simp [hy])) with e | e
        · exact absurd (hx ▸ e ▸ hxy) (Nat.lt_irrefl _)
        · exact e
      · -- The first key has no element, and every element has a later key.
        have hp : ∀ y ∈ x :: l, key y ≠ p.1 := by
          intro y hy e
          rcases List.mem_cons.1 hy with rfl | hy
          · exact hx e
          · rcases List.mem_cons.1 (hm x (by simp)) with e' | e'
            · exact hx e'
            · obtain ⟨q, hq, hq'⟩ := List.mem_map.1 e'
              exact Nat.lt_irrefl _ (e ▸ Nat.lt_trans (hn.1 q hq) (hq' ▸ hl.1 y hy))
        rw [List.filterMap_cons, List.find?_eq_none.2 (by simpa using hp)]
        refine filterMap_find? hn.2 (List.pairwise_cons.2 hl) fun y hy => ?_
        rcases List.mem_cons.1 (hm y hy) with e | e
        · exact absurd e (hp y hy)
        · exact e

/-- Reading a sorted list from its end finds the element of greatest key that passes a test. -/
private theorem find?_reverse_eq_some {α : Type} {key : α → Fork} {p : α → Bool} {x : α} :
    ∀ {l : List α}, l.Pairwise (fun x y => key x < key y) →
      (l.reverse.find? p = some x ↔ x ∈ l ∧ p x ∧ ∀ y ∈ l, p y → key y ≤ key x)
  | [], _ => by simp
  | a :: l, hl => by
    rw [List.pairwise_cons] at hl
    rw [List.reverse_cons, List.find?_append]
    cases hf : l.reverse.find? p with
    | some x' =>
      -- An element of the tail passes, and it has a later key than the head.
      obtain ⟨hx'm, hx'p, hx'max⟩ := (find?_reverse_eq_some (x := x') hl.2).1 hf
      simp only [Option.some_or, Option.some.injEq]
      constructor
      · rintro rfl
        refine ⟨List.mem_cons_of_mem _ hx'm, hx'p, fun y hy hpy => ?_⟩
        rcases List.mem_cons.1 hy with rfl | hy
        · exact Nat.le_of_lt (hl.1 x' hx'm)
        · exact hx'max y hy hpy
      · rintro ⟨hxm, hxp, hxmax⟩
        rcases List.mem_cons.1 hxm with rfl | hxm
        · exact absurd (hxmax x' (by simp [hx'm]) hx'p) (Nat.not_le.2 (hl.1 x' hx'm))
        · have := (find?_reverse_eq_some (x := x) hl.2).2
            ⟨hxm, hxp, fun y hy => hxmax y (List.mem_cons_of_mem _ hy)⟩
          rw [hf] at this
          exact Option.some.inj this
    | none =>
      -- No element of the tail passes, so only the head can.
      have hnone : ∀ y ∈ l, p y = false := by simpa using List.find?_eq_none.1 hf
      simp only [Option.none_or, List.find?_cons, List.find?_nil]
      constructor
      · intro h
        cases hpa : p a <;> simp only [hpa, reduceCtorEq, Option.some.injEq] at h
        subst h
        refine ⟨List.mem_cons_self, hpa, fun y hy hpy => ?_⟩
        rcases List.mem_cons.1 hy with rfl | hy
        · exact Nat.le_refl _
        · simp [hnone y hy] at hpy
      · rintro ⟨hxm, hxp, -⟩
        rcases List.mem_cons.1 hxm with rfl | hxm
        · simp [hxp]
        · simp [hnone x hxm] at hxp

/-- A fork activated by time has that time, when no fork appears twice. -/
private theorem forkTimeOf_eq_some {config : ChainConfig} {f : Fork} {t : Nat}
    (sorted : config.activations.Pairwise fun x y => x.1 < y.1)
    (mem : (f, Activation.time t) ∈ config.activations) : forkTimeOf config f = some t := by
  unfold forkTimeOf
  generalize config.activations = l at sorted mem ⊢
  induction l with
  | nil => simp at mem
  | cons x l ih =>
    rw [List.pairwise_cons] at sorted
    rw [List.findSome?_cons]
    rcases List.mem_cons.1 mem with rfl | mem
    · simp
    · have hne : x.1 ≠ f := fun e => Nat.lt_irrefl _ (e ▸ sorted.1 _ mem)
      obtain ⟨g, a⟩ := x
      cases a <;> simp_all

/-- The time of a fork comes from its activation by time. -/
private theorem mem_of_forkTimeOf_eq_some {config : ChainConfig} {f : Fork} {t : Nat}
    (h : forkTimeOf config f = some t) : (f, Activation.time t) ∈ config.activations := by
  obtain ⟨⟨g, a⟩, hm, ha⟩ := List.exists_of_findSome?_eq_some h
  cases a with
  | block => simp at ha
  | time u =>
    by_cases e : g = f <;> simp [e] at ha
    subst e ha
    exact hm

/-- The time of a fork, as an activation, is the activation by time listed with it. -/
private theorem forkTimeOf_map {config : ChainConfig} {f : Fork} :
    (forkTimeOf config f).map (fun t => (f, Activation.time t)) =
      (config.activations.filter fun x => !(x.2 matches .block _)).find? fun x => x.1 = f := by
  unfold forkTimeOf
  induction config.activations with
  | nil => rfl
  | cons x l ih =>
    obtain ⟨g, a⟩ := x
    cases a with
    | block n => simpa using ih
    | time u =>
      by_cases e : g = f
      · subst e
        simp
      · simpa [e] using ih

/-- The blob schedule of a fork is the one listed with it, when each blob schedule has a fork. -/
private theorem blobScheduleOf_eq {config : ChainConfig} {f : Fork}
    (forks : ∀ x ∈ config.blobSchedules, x.fork.isSome) :
    blobScheduleOf config f =
      (config.blobSchedules.find? fun x => x.fork.getD .frontier = f).map (·.blobSchedule) := by
  unfold blobScheduleOf
  generalize config.blobSchedules = l at forks ⊢
  induction l with
  | nil => rfl
  | cons x l ih =>
    obtain ⟨g, a, s⟩ := x
    obtain ⟨g, rfl⟩ := Option.isSome_iff_exists.1 (forks ⟨g, a, s⟩ List.mem_cons_self)
    by_cases e : g = f
    · subst e
      simp
    · simpa [e] using ih fun y hy => forks y (by simp [hy])

/-- The forks with a name in a file come in the order of the timeline. -/
private theorem forkNames_sorted : forkNames.Pairwise fun a b => a.1 < b.1 := by
  decide

/-- No two forks share a name, nor the key of their time. -/
private theorem forkNames_distinct :
    forkNames.Pairwise fun a b => a.2 ≠ b.2 ∧ a.2 ++ "Time" ≠ b.2 ++ "Time" := by
  decide

/-- No key of a time is the key of the blob schedules. -/
private theorem forkNames_time_ne : ∀ p ∈ forkNames, p.2 ++ "Time" ≠ "blobSchedule" := by
  decide

/-- Decoding a natural number from JSON reads it as one. -/
private theorem fromJson?_nat (j : Json) : (Lean.fromJson? j : Except String Nat) = j.getNat? :=
  rfl

/-- A name written into an object is read back with its default, when no name repeats. -/
private theorem getObjValD_mkObj {pairs : List (String × Json)} {name : String} {value : Json}
    (distinct : pairs.Pairwise fun a b => a.1 ≠ b.1) (member : (name, value) ∈ pairs) :
    (Json.mkObj pairs).getObjValD name = value := by
  rw [Toolchain.Json.getObjValD_eq, EthLib.Base.Json.getObjVal?_mkObj distinct member]
  rfl

/-- A natural number written as JSON is read back. -/
private theorem getNat?_toJson (n : Nat) : (Lean.toJson n).getNat? = .ok n := by
  rw [Toolchain.Json.getNat?_eq]
  rfl

/-- The entry written for a blob schedule is read back as that blob schedule. -/
private theorem readBlobSchedule_blobScheduleJson (fork : Fork) (s : BlobSchedule) :
    readBlobSchedule fork (blobScheduleJson s) = .ok s := by
  have d : [("target", Lean.toJson s.target.toNat), ("max", Lean.toJson s.max.toNat),
      ("baseFeeUpdateFraction", Lean.toJson s.baseFeeUpdateFraction)].Pairwise
        fun a b => a.1 ≠ b.1 := by
    simp
  unfold readBlobSchedule blobScheduleJson
  simp only [Toolchain.Json.getObjValAs?_eq, fromJson?_nat]
  rw [getObjValD_mkObj (value := Lean.toJson s.target.toNat) d (by simp),
    getObjValD_mkObj (value := Lean.toJson s.max.toNat) d (by simp),
    getObjValD_mkObj (value := Lean.toJson s.baseFeeUpdateFraction) d (by simp),
    getNat?_toJson, getNat?_toJson, getNat?_toJson]
  simp only [BlobSchedule.ofNat_toNat]
  rfl

/-- Two forks with one name are one fork. -/
private theorem forkNames_name_inj :
    ∀ p ∈ forkNames, ∀ q ∈ forkNames, p.2 = q.2 → p = q := by
  decide

/-- Two forks with one key of their time are one fork. -/
private theorem forkNames_time_inj :
    ∀ p ∈ forkNames, ∀ q ∈ forkNames, p.2 ++ "Time" = q.2 ++ "Time" → p = q := by
  decide

/-- The entries that the writer gives the blob schedules have distinct names. -/
private theorem blobSchedulePairs_distinct (config : ChainConfig) :
    (forkNames.filterMap fun (fork, name) =>
      (blobScheduleOf config fork).map fun s => (name, blobScheduleJson s)).Pairwise
        fun a b => a.1 ≠ b.1 := by
  refine forkNames_distinct.filterMap _ fun ⟨f, n⟩ ⟨f', n'⟩ h b hb b' hb' => ?_
  simp only [Option.map_eq_some_iff] at hb hb'
  obtain ⟨_, -, rfl⟩ := hb
  obtain ⟨_, -, rfl⟩ := hb'
  exact h.1

/-- The keys that the writer gives the fork times are distinct. -/
private theorem timePairs_distinct (config : ChainConfig) :
    (forkNames.filterMap fun (fork, name) =>
      (forkTimeOf config fork).map fun t => (name ++ "Time", Lean.toJson t)).Pairwise
        fun a b => a.1 ≠ b.1 := by
  refine forkNames_distinct.filterMap _ fun ⟨f, n⟩ ⟨f', n'⟩ h b hb b' hb' => ?_
  simp only [Option.map_eq_some_iff] at hb hb'
  obtain ⟨_, -, rfl⟩ := hb
  obtain ⟨_, -, rfl⟩ := hb'
  exact h.2

/-- The members of the written file have distinct names. -/
private theorem writePairs_distinct (config : ChainConfig) :
    (("blobSchedule", Json.mkObj (forkNames.filterMap fun (fork, name) =>
      (blobScheduleOf config fork).map fun s => (name, blobScheduleJson s))) ::
    forkNames.filterMap fun (fork, name) =>
      (forkTimeOf config fork).map fun t => (name ++ "Time", Lean.toJson t)).Pairwise
        fun a b => a.1 ≠ b.1 := by
  refine List.pairwise_cons.2 ⟨fun x hx => ?_, timePairs_distinct config⟩
  obtain ⟨⟨f, n⟩, hm, hx⟩ := List.mem_filterMap.1 hx
  simp only [Option.map_eq_some_iff] at hx
  obtain ⟨_, -, rfl⟩ := hx
  exact (forkNames_time_ne _ hm).symm

/-- The time that the written file gives a fork is the time of the configuration. -/
private theorem readForkTime_write {config : ChainConfig} (h : Writable config) {fork : Fork}
    {name : String} (hm : (fork, name) ∈ forkNames) :
    readForkTime (write config) fork name = .ok (forkTimeOf config fork) := by
  unfold readForkTime write
  cases ht : forkTimeOf config fork with
  | some t =>
    rw [EthLib.Base.Json.getObjVal?_mkObj (value := Lean.toJson t) (writePairs_distinct config)
      (List.mem_cons_of_mem _ (List.mem_filterMap.2 ⟨_, hm, by simp [ht]⟩))]
    simp only [getNat?_toJson, (h.2.1 _ _ (mem_of_forkTimeOf_eq_some ht)).2, ite_true]
    rfl
  | none =>
    -- No other fork has the key of this one, and this one has no time.
    have absent : name ++ "Time" ∉ (("blobSchedule", Json.mkObj (forkNames.filterMap
        fun (fork, name) =>
          (blobScheduleOf config fork).map fun s => (name, blobScheduleJson s))) ::
        forkNames.filterMap fun (fork, name) =>
          (forkTimeOf config fork).map fun t => (name ++ "Time", Lean.toJson t)).map Prod.fst := by
      simp only [List.map_cons, List.mem_cons, List.mem_map, List.mem_filterMap,
        Option.map_eq_some_iff, not_or]
      refine ⟨forkNames_time_ne _ hm, ?_⟩
      rintro ⟨_, ⟨⟨f, n⟩, hm', _, ht', rfl⟩, he⟩
      cases forkNames_time_inj _ hm' _ hm he
      simp [ht] at ht'
    rw [EthLib.Base.Json.getObjVal?_mkObj_of_not_mem absent]
    rfl

/-- The entry that the written file gives a fork is the blob schedule of the configuration. -/
private theorem getEntry_write {config : ChainConfig} {fork : Fork} {name : String}
    (hm : (fork, name) ∈ forkNames) :
    (Json.mkObj (forkNames.filterMap fun (fork, name) =>
        (blobScheduleOf config fork).map fun s => (name, blobScheduleJson s))).getObjVal? name =
      match blobScheduleOf config fork with
      | some s => .ok (blobScheduleJson s)
      | none => .error s!"property not found: {name}" := by
  cases hs : blobScheduleOf config fork with
  | some s =>
    exact EthLib.Base.Json.getObjVal?_mkObj (blobSchedulePairs_distinct config)
      (List.mem_filterMap.2 ⟨_, hm, by simp [hs]⟩)
  | none =>
    -- No other fork has the name of this one, and this one has no blob schedule.
    have absent : name ∉ (forkNames.filterMap fun (fork, name) =>
        (blobScheduleOf config fork).map fun s => (name, blobScheduleJson s)).map Prod.fst := by
      simp only [List.mem_map, List.mem_filterMap, Option.map_eq_some_iff]
      rintro ⟨_, ⟨⟨f, n⟩, hm', _, hs', rfl⟩, he⟩
      cases forkNames_name_inj _ hm' _ hm he
      simp [hs] at hs'
    exact EthLib.Base.Json.getObjVal?_mkObj_of_not_mem absent

/-- Reading a fork from the written file gives its time and blob schedule in the configuration. -/
private theorem readFork_write {config base : ChainConfig} (h : Writable config)
    (untimed : ∀ f, forkTimeOf base f = none) {fork : Fork} {name : String}
    (hm : (fork, name) ∈ forkNames) :
    readFork base (write config) (Json.mkObj (forkNames.filterMap
      fun (fork, name) => (blobScheduleOf config fork).map fun s => (name, blobScheduleJson s)))
      fork name =
        .ok { time := forkTimeOf config fork, blobSchedule := blobScheduleOf config fork } := by
  -- A blob schedule of the configuration belongs to a fork from Dencun on, with a time.
  have timed : ∀ s, blobScheduleOf config fork = some s →
      Fork.dencun ≤ fork ∧ ∃ t, forkTimeOf config fork = some t := by
    intro s hs
    obtain ⟨⟨g, a, s⟩, hm', he⟩ := List.exists_of_findSome?_eq_some hs
    obtain ⟨f, t, (rfl : g = some f), hd, (rfl : a = .time t), ha⟩ := h.2.2.2 _ hm'
    by_cases e : f = fork
    · subst e
      exact ⟨hd, t, forkTimeOf_eq_some (h.1.1.imp And.left) ha⟩
    · simp [e] at he
  unfold readFork
  rw [readForkTime_write h hm]
  simp only [untimed]
  by_cases hd : Fork.dencun ≤ fork
  · simp only [hd, ↓reduceIte, getEntry_write hm]
    cases hs : blobScheduleOf config fork <;> cases ht : forkTimeOf config fork
    · rfl
    · rfl
    · obtain ⟨-, t, ht'⟩ := timed _ hs
      simp [ht] at ht'
    · simp [readBlobSchedule_blobScheduleJson]
      rfl
  · -- Before Dencun the configuration keeps no blob schedule, and the file gives none.
    have hs : blobScheduleOf config fork = none := by
      cases hs : blobScheduleOf config fork with
      | none => rfl
      | some s => exact absurd (timed s hs).1 hd
    simp only [hd, ↓reduceIte, hs]
    cases forkTimeOf config fork <;> rfl

/-- A choice that succeeds took its first branch, when the second never succeeds. -/
private theorem ok_of_ite {ε α : Type} {b : Prop} [Decidable b] {x y : Except ε α} {c : α}
    (fails : ∀ c, y ≠ .ok c) (h : (if b then x else y) = .ok c) : x = .ok c := by
  by_cases hb : b
  · simpa [hb] using h
  · exact absurd (by simpa [hb] using h) (fails c)

/-- A configuration that passes the order check is the one given, and it is ordered. -/
private theorem ok_of_check {x c : ChainConfig} {y : Except Error ChainConfig}
    (fails : ∀ c, y ≠ .ok c) (h : (if decide x.Ordered = true then pure x else y) = .ok c) :
    x = c ∧ c.Ordered := by
  by_cases hx : x.Ordered
  · have h' : (pure x : Except Error ChainConfig) = .ok c := by simpa [hx] using h
    have e : x = c := Except.ok.inj h'
    exact ⟨e, e ▸ hx⟩
  · exact absurd (by simpa [hx] using h) (fails c)

/-- The order check passes a configuration that equals an ordered one, and gives it. -/
private theorem ite_ordered {x c : ChainConfig} {y : Except Error ChainConfig}
    (e : x = c) (ordered : c.Ordered) :
    (if decide x.Ordered = true then pure x else y) = .ok c := by
  subst e
  simp [ordered]
  rfl

/-- Reading what the writer wrote gives the configuration back.

The configuration must be one that a file holds whole: each blob schedule with its fork, and so on.

The base of the reader keeps only the forks by block number, so each time comes from the file. -/
theorem read_write {config : ChainConfig} (h : Writable config) :
    read
        { config with activations := config.activations.filter (·.2 matches .block _),
                      blobSchedules := [] }
        (write config) = .ok config := by
  have blobScheduleObject : (write config).getObjValD "blobSchedule" =
      Json.mkObj (forkNames.filterMap fun (fork, name) =>
        (blobScheduleOf config fork).map fun s => (name, blobScheduleJson s)) :=
    getObjValD_mkObj (writePairs_distinct config) List.mem_cons_self
  obtain ⟨⟨sorted, -⟩, named, blobScheduleSorted, blobScheduleForks⟩ := id h
  -- The file passes the check of its blob schedules, and each fork reads back.
  unfold read
  rw [blobScheduleObject]
  dsimp only
  rw [ite_eq_left (by unfold write; rw [Toolchain.Json.mkObj_eq]),
    ite_eq_left (by rw [Toolchain.Json.mkObj_eq]; rfl),
    mapM_eq_ok_map (g := fun p =>
        (p.1, { time := forkTimeOf config p.1, blobSchedule := blobScheduleOf config p.1 }))
      fun p hp => ?_]
  rotate_left
  · obtain ⟨f, n⟩ := p
    -- The base keeps only the forks by block number, so it times no fork.
    refine (congrArg (· >>= fun l => (pure (f, l) : Except Error _))
      (readFork_write (base := { config with
        activations := config.activations.filter (·.2 matches .block _), blobSchedules := [] })
        h (fun f => ?_) hp)).trans rfl
    · refine List.findSome?_eq_none_iff.2 fun ⟨g, a⟩ hx => ?_
      obtain ⟨-, ha⟩ := List.mem_filter.1 hx
      cases a <;> simp_all
  -- Each blob schedule has a fork.
  have forks : ∀ x ∈ config.blobSchedules, x.fork.isSome := fun x hx => by
    obtain ⟨f, t, hf, -, -⟩ := blobScheduleForks x hx
    simp [hf]
  -- The activations by time are those that the writer lists, in the order of the names.
  have times : forkNames.filterMap (fun p => (forkTimeOf config p.1).map fun t =>
      (p.1, Activation.time t)) =
        config.activations.filter fun x => !(x.2 matches .block _) := by
    rw [filterMap_congr fun p _ => forkTimeOf_map]
    refine filterMap_find? forkNames_sorted
      ((sorted.sublist List.filter_sublist).imp And.left) fun ⟨f, a⟩ hx => ?_
    obtain ⟨hx, ha⟩ := List.mem_filter.1 hx
    cases a with
    | block n => simp at ha
    | time t => exact (named f t hx).1
  -- The blob schedules are those that the writer lists, in the order of the names.
  have entries : forkNames.filterMap (fun p =>
      match forkTimeOf config p.1, blobScheduleOf config p.1 with
      | some t, some s => some { fork := some p.1, activation := .time t, blobSchedule := s }
      | _, _ => none) = config.blobSchedules := by
    rw [filterMap_congr (g := fun p => config.blobSchedules.find? fun x =>
      x.fork.getD .frontier = p.1) fun p _ => ?_]
    · refine filterMap_find? forkNames_sorted ?_ fun ⟨g, a, s⟩ hx => ?_
      · refine blobScheduleSorted.imp_of_mem fun {x y} hx hy hxy => ?_
        obtain ⟨f, hf⟩ := Option.isSome_iff_exists.1 (forks x hx)
        obtain ⟨g, hg⟩ := Option.isSome_iff_exists.1 (forks y hy)
        simpa [hf, hg] using hxy f g hf hg
      · obtain ⟨f, t, (rfl : g = some f), -, (rfl : a = .time t), ha⟩ := blobScheduleForks _ hx
        exact (named f t ha).1
    · -- The blob schedule found for a fork activates with its time.
      rw [blobScheduleOf_eq forks]
      cases hf : config.blobSchedules.find? fun x => x.fork.getD .frontier = p.1 with
      | none => cases forkTimeOf config p.1 <;> rfl
      | some x =>
        obtain ⟨g, a, s⟩ := x
        have hk := List.find?_some hf
        obtain ⟨f, t, (rfl : g = some f), -, (rfl : a = .time t), ha⟩ :=
          blobScheduleForks _ (List.mem_of_find?_eq_some hf)
        simp only [Option.getD_some, decide_eq_true_eq] at hk
        subst hk
        simp [forkTimeOf_eq_some (sorted.imp And.left) ha]
  -- The activations by block come before those by time.
  have split : config.activations =
      config.activations.filter (fun x => x.2 matches .block _) ++
        config.activations.filter fun x => !(x.2 matches .block _) := by
    refine eq_filter_append (fun ⟨f, a⟩ ⟨g, b⟩ ha hb hab => ?_) sorted
    cases a <;> cases b <;> first | exact hab.2 | simp at ha hb
  simp only [bind, Except.bind, List.filterMap_map, Function.comp_def, List.filter_filter]
  refine ite_ordered ?_ h.1
  rw [times]
  cases config
  simp only [ChainConfig.mk.injEq, true_and]
  refine ⟨?_, entries⟩
  -- The base times no fork, so its activations by time add nothing.
  rw [append_filter_of_forall_false]
  rotate_left
  · intro ⟨f, a⟩ _
    cases a <;> simp
  refine Eq.trans ?_ split.symm
  congr 1
  refine List.filter_congr fun ⟨f, a⟩ _ => ?_
  cases a <;> rfl


/-- A configuration that the reader gives has its forks and blob schedules in timeline order. -/
theorem read_ordered {base config : ChainConfig} {j : Json}
    (h : read base j = .ok config) : config.Ordered := by
  -- The file passed its checks, and the last one is the order check.
  unfold read at h
  obtain ⟨read, -, hc⟩ :=
    bind_ok_iff.mp (ok_of_ite (fun c hc => by cases hc) (ok_of_ite (fun c hc => by cases hc) h))
  exact (ok_of_check (fun c hc => by cases hc) hc).2

/-- A file holds mainnet whole, since mainnet sets no blob schedule of its own. -/
theorem writable_mainnet : Writable ChainConfig.mainnet := by
  refine ⟨by decide, ?_, by simp [ChainConfig.mainnet], by simp [ChainConfig.mainnet]⟩
  intro f t h
  simp [ChainConfig.mainnet] at h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ <;> decide

/-- A file holds Hoodi whole, since Hoodi sets no blob schedule of its own. -/
theorem writable_hoodi : Writable ChainConfig.hoodi := by
  refine ⟨by decide, ?_, by simp [ChainConfig.hoodi], by simp [ChainConfig.hoodi]⟩
  intro f t h
  simp [ChainConfig.hoodi] at h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ <;> decide

/-- A file holds Sepolia whole, since Sepolia sets no blob schedule of its own. -/
theorem writable_sepolia : Writable ChainConfig.sepolia := by
  refine ⟨by decide, ?_, by simp [ChainConfig.sepolia], by simp [ChainConfig.sepolia]⟩
  intro f t h
  simp [ChainConfig.sepolia] at h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ <;> decide

/-- After a file is read, the blob schedule at a block is the latest entry that the block reached.

That entry belongs to a fork of the configuration, and activates with it.

Each entry that the block has reached belongs to that fork or an earlier one.

A fork without an entry so keeps the blob schedule of the latest fork before it that has one. -/
theorem blobScheduleAt_read {base config : ChainConfig} {j : Json} {n t : Nat}
    {s : BlobSchedule}
    -- The configuration is the one that the reader gives for the file `j`.
    (h : read base j = .ok config) :
    -- The blob schedule at block `n` and time `t` is `s` exactly when the following holds.
    config.blobScheduleAt n t = some s ↔
      -- A fork `f` of the configuration activates at `a`.
      ∃ f a, (f, a) ∈ config.activations ∧
        -- The entry of blob schedule `s` belongs to `f` and activates at `a`.
        { fork := some f, activation := a, blobSchedule := s } ∈ config.blobSchedules ∧
        -- The block has reached `a`.
        a.reached n t = true ∧
        -- Each entry that the block has reached belongs to a fork no later than `f`.
        ∀ entry ∈ config.blobSchedules, entry.activation.reached n t = true →
          ∀ g, entry.fork = some g → g ≤ f := by
  -- The file passed the check of its blob schedules, and each fork was read.
  unfold read at h
  obtain ⟨read, hread, hc⟩ :=
    bind_ok_iff.mp (ok_of_ite (fun c hc => by cases hc) (ok_of_ite (fun c hc => by cases hc) h))
  replace hc := (ok_of_check (fun c hc => by cases hc) hc).1
  clear h
  -- The forks read come in the order of the names.
  have hfst : read.map Prod.fst = forkNames.map Prod.fst := by
    refine map_of_mapM_ok (p := Prod.fst) (fun ⟨f, n⟩ r hr => ?_) hread
    obtain ⟨l, -, h⟩ := bind_ok_iff.mp hr
    cases h
    rfl
  have sorted : read.Pairwise fun a b => a.1 < b.1 :=
    List.pairwise_map.1 (hfst ▸ List.pairwise_map.2 forkNames_sorted)
  -- Each blob schedule read has a fork, and activates with it by time.
  have entries : ∀ y ∈ config.blobSchedules,
      ∃ f t s, y = { fork := some f, activation := .time t, blobSchedule := s } ∧
      (f, Activation.time t) ∈ config.activations := by
    rw [← hc]
    intro y hy
    obtain ⟨⟨f, ⟨time, blobSchedule⟩⟩, hr, hy⟩ := List.mem_filterMap.1 hy
    cases time <;> cases blobSchedule <;> simp only [reduceCtorEq, Option.some.injEq] at hy
    subst hy
    exact ⟨_, _, _, rfl, List.mem_append_left _
      (List.mem_append_right _ (List.mem_filterMap.2 ⟨_, hr, rfl⟩))⟩
  -- The blob schedules read come in the order of their forks.
  have ordered : config.blobSchedules.Pairwise fun x y =>
      x.fork.getD .frontier < y.fork.getD .frontier := by
    rw [← hc]
    refine List.Pairwise.filterMap _
      (fun ⟨f, ⟨time, blobSchedule⟩⟩ ⟨g, ⟨time', blobSchedule'⟩⟩ hfg b hb b' hb' => ?_) sorted
    cases time <;> cases blobSchedule <;> simp only [reduceCtorEq, Option.some.injEq] at hb
    cases time' <;> cases blobSchedule' <;> simp only [reduceCtorEq, Option.some.injEq] at hb'
    subst hb hb'
    exact hfg
  clear hc hread hfst sorted
  -- The blob schedule found from the end is the reached one of the greatest fork.
  unfold ChainConfig.blobScheduleAt
  rw [Option.map_eq_some_iff]
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨hm, hp, hmax⟩ := (find?_reverse_eq_some ordered).1 hx
    obtain ⟨f, u, s, rfl, ha⟩ := entries x hm
    exact ⟨f, _, ha, hm, hp, fun y hy hb g hg => by simpa [hg] using hmax y hy hb⟩
  · rintro ⟨f, a, -, hm, hp, hmax⟩
    refine ⟨⟨some f, a, s⟩,
      (find?_reverse_eq_some ordered).2 ⟨hm, hp, fun y hy hpy => ?_⟩, rfl⟩
    obtain ⟨g, u, s', rfl, -⟩ := entries y hy
    exact hmax _ hy hpy g rfl

/-- Two errors with one code come from one constructor. -/
theorem Error.code_injective (e₁ e₂ : Error) (h : e₁.code = e₂.code) :
    e₁.ctorIdx = e₂.ctorIdx := by
  -- Each code is one more than the index of its constructor.
  have back : ∀ e : Error, e.code.toNat - 1 = e.ctorIdx := by
    intro e
    cases e <;> rfl
  rw [← back e₁, ← back e₂, h]

end EthLib.Base.ChainConfig.File
