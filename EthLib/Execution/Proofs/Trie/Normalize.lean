module

public import EthLib.Execution.Proofs.Trie.Proof
public import EthLib.Execution.Proofs.Trie.RangeComplete
public import EthLib.Execution.Trie.Witness



/-!
# Proofs: the normal form of a trie node
-/

@[expose] public section

namespace EthLib.Execution.Trie

open EthLib.Base
open EthLib.Serialization.Rlp

/-- The entries whose path has nibble `i` at `level`. -/
def sub (obj : List (List Nibble × ByteArray)) (level : Nat) (i : Nibble) :
    List (List Nibble × ByteArray) :=
  obj.filter fun (key, _) => key[level]? = some i

/-- The last value whose path ends at this level, or the empty byte string if none ends here. -/
def endValue (obj : List (List Nibble × ByteArray)) (level : Nat) : ByteArray :=
  obj.foldl (fun value (key, keyValue) => if key.length = level then keyValue else value) .empty

/-- The empty map builds no node at any level. -/
theorem patricialize_nil (hash : ByteArray → Hash32) (level : Nat) :
    patricialize hash [] level = .ok none :=
  patricializeAux_nil hash _ _

/-- With nonempty values, the end value is empty exactly when no path ends here. -/
theorem endValue_empty_iff_no_end {obj : List (List Nibble × ByteArray)} (l : Nat)
    (hfull : ∀ e ∈ obj, e.2 ≠ ByteArray.empty) :
    endValue obj l = ByteArray.empty ↔ ∀ e ∈ obj, e.1.length ≠ l := by
  have aux : ∀ (xs : List (List Nibble × ByteArray)) (v : ByteArray),
      (∀ e ∈ xs, e.2 ≠ ByteArray.empty) →
      (xs.foldl (fun acc e => if e.1.length = l then e.2 else acc) v = ByteArray.empty ↔
        v = ByteArray.empty ∧ ∀ e ∈ xs, e.1.length ≠ l) := by
    intro xs
    induction xs with
    | nil => simp
    | cons x xs ih =>
      intro v hxs
      rw [List.foldl_cons, ih _ (fun e he => hxs e (List.mem_cons_of_mem _ he))]
      by_cases hx : x.1.length = l <;> simp [hx, hxs x (by simp)]
  simpa [endValue] using aux obj ByteArray.empty hfull

/-- A common-prefix fold increases when all paths share one nibble. -/
private theorem foldl_commonPrefix_succ
    {obj : List (List Nibble × ByteArray)} {level : Nat} {nibble : Nibble}
    {tail : List Nibble} (hpaths : ∀ entry ∈ obj,
      entry.1.drop level = nibble :: entry.1.drop (level + 1)) (start : Nat) :
    obj.foldl (fun length entry =>
        min length (commonPrefixLength (nibble :: tail) (entry.1.drop level))) (start + 1) =
      obj.foldl (fun length entry =>
        min length (commonPrefixLength tail (entry.1.drop (level + 1)))) start + 1 := by
  induction obj generalizing start with
  | nil => simp
  | cons entry rest ih =>
    have hentry := hpaths entry (by simp)
    have hrest : ∀ other ∈ rest, other.1.drop level = nibble :: other.1.drop (level + 1) := by
      intro other hmem
      exact hpaths other (by simp [hmem])
    simp only [List.foldl_cons]
    rw [hentry]
    rw [show min (start + 1)
        (commonPrefixLength (nibble :: tail) (nibble :: entry.1.drop (level + 1))) =
        min start (commonPrefixLength tail (entry.1.drop (level + 1))) + 1 by
      simp [commonPrefixLength, Nat.add_min_add_right]]
    rw [ih hrest]

/-- A matching segment splits a path into the segment and its remaining path. -/
private theorem drop_eq_cons_append_drop {key segment : List Nibble} {level : Nat}
    (hcommon : (key.drop level).take segment.length = segment) :
    key.drop level = segment ++ key.drop (level + segment.length) := by
  calc
    key.drop level = (key.drop level).take segment.length ++ (key.drop level).drop segment.length :=
      (List.take_append_drop _ _).symm
    _ = segment ++ key.drop (level + segment.length) := by
      rw [hcommon, List.drop_drop]

/-- Paths that share a nonempty segment at this level continue with its first nibble. -/
theorem paths_of_segment {obj : List (List Nibble × ByteArray)} {level : Nat} {nibble : Nibble}
    {rest : List Nibble}
    (hcommon : ∀ entry ∈ obj, (entry.1.drop level).take (nibble :: rest).length = nibble :: rest) :
    ∀ entry ∈ obj, entry.1.drop level = nibble :: entry.1.drop (level + 1) := by
  intro entry hmem
  have hfull := drop_eq_cons_append_drop (hcommon entry hmem)
  have hdrop := congrArg (List.drop 1) hfull
  simp at hdrop
  calc
    entry.1.drop level = nibble ::
        (rest ++ entry.1.drop (level + (nibble :: rest).length)) := by
      simp [hfull]
    _ = nibble :: entry.1.drop (level + 1) := by
      simpa [List.length_cons, Nat.add_assoc] using
        congrArg (fun xs => nibble :: xs) hdrop.symm

/-- Paths that all continue with one nibble fill only its child map and end no value here. -/
theorem shared_nibble_subs {obj : List (List Nibble × ByteArray)} {level : Nat} {nibble : Nibble}
    (hpaths : ∀ entry ∈ obj, entry.1.drop level = nibble :: entry.1.drop (level + 1)) :
    sub obj level nibble = obj ∧ (∀ i : Nibble, i ≠ nibble → sub obj level i = []) ∧
      endValue obj level = .empty := by
  refine ⟨?_, ?_, ?_⟩
  · apply List.filter_eq_self.mpr
    intro entry hmem
    simpa using (drop_eq_cons_iff entry.1 level nibble _).mp (hpaths entry hmem) |>.1
  · intro i hi
    apply List.filter_eq_nil_iff.mpr
    intro entry hmem
    have hget := (drop_eq_cons_iff entry.1 level nibble _).mp (hpaths entry hmem)
    simp [hget.1, Ne.symm hi]
  · have hnoend : ∀ entry ∈ obj, entry.1.length ≠ level := by
      intro entry hmem hkey
      have hlen := congrArg List.length (hpaths entry hmem)
      simp [hkey] at hlen
    unfold endValue
    generalize (ByteArray.empty : ByteArray) = start
    induction obj generalizing start with
    | nil => rfl
    | cons entry rest ih =>
      simp only [List.foldl_cons]
      rw [ite_eq_right (hnoend entry (by simp))]
      exact ih (fun e he => hpaths e (by simp [he])) (fun e he => hnoend e (by simp [he])) start

/-- Filtering a finite range by one index leaves that index. -/
private theorem filter_finRange_eq_singleton {n : Nat} (i : Fin n) :
    (List.finRange n).filter (fun j => decide (j = i)) = [i] := by
  rw [List.filter_eq, (List.nodup_finRange n).count_of_mem (List.mem_finRange i)]
  rfl

/-- A vector map fails at a known entry when every earlier entry succeeds. -/
theorem mapMVector_error_of_mem {α β ε : Type} (f : α → Except ε β)
    {xs : List α} {i : α} {err : ε} (hi : i ∈ xs) (herror : f i = .error err)
    (hok : ∀ j ∈ xs, j ≠ i → ∃ value, f j = .ok value) :
    mapMVector f xs = .error err := by
  induction xs with
  | nil => cases hi
  | cons x rest ih =>
    simp only [List.mem_cons] at hi hok ⊢
    by_cases hxi : x = i
    · subst x
      simp only [mapMVector, herror, Bind.bind, Except.bind]
    · have hvalue := hok x (Or.inl rfl) hxi
      obtain ⟨value, hvalue⟩ := hvalue
      simp only [mapMVector, hvalue, Bind.bind, Except.bind]
      have hrest := ih (hi.resolve_left (by simpa [eq_comm] using hxi)) (by
        intro j hj hji
        exact hok j (Or.inr hj) hji)
      rw [hrest]

/-- A matching prefix has length at most the common prefix length. -/
private theorem le_commonPrefixLength_of_take_eq :
    (n : Nat) → (a b : List Nibble) → n ≤ a.length → a.take n = b.take n →
      n ≤ commonPrefixLength a b
  | 0, _, _, _, _ => Nat.zero_le _
  | n + 1, [], _, hlen, h => by simp at hlen
  | n + 1, _ :: _, [], hlen, h => by
    simp only [List.take] at h
    cases h
  | n + 1, a :: as, b :: bs, hlen, h => by
    simp only [List.take_succ_cons] at h
    injection h with hab htail
    subst b
    simp only [commonPrefixLength]
    simp only [↓reduceIte]
    exact Nat.succ_le_succ
      (le_commonPrefixLength_of_take_eq n as bs (by simp_all) htail)

/-- The longest path supplies enough fuel for each recursive call of one trie step. -/
private theorem patricialize_eq_step (hash : ByteArray → Hash32)
    (obj : List (List Nibble × ByteArray)) (level : Nat) :
    patricialize hash obj level = patricializeStep hash (patricialize hash) obj level := by
  rw [patricialize_eq, patricializeAux_add_one]
  apply patricializeStep_congr hash
  · intro deeper hdeeper hle
    apply patricializeAux_eq_patricialize
    omega
  · intro nibble
    apply patricializeAux_eq_patricialize
    have hlong := longestPath_filter_le obj (fun (key, _) => key[level]? = some nibble)
    exact Nat.lt_of_le_of_lt hlong (by omega)

/-- An extension length is the shared prefix fold length. -/
private theorem patricialize_extension_length
    (hash : ByteArray → Hash32) {first second : List Nibble × ByteArray}
    {tail : List (List Nibble × ByteArray)} {level : Nat}
    {segment : List Nibble} {subnode : Item}
    (h : patricialize hash (first :: second :: tail) level =
      .ok (some (.extension segment subnode))) :
    ∃ p, (first :: second :: tail).foldl (fun length (key, _) =>
        min length (commonPrefixLength (first.1.drop level) (key.drop level)))
        (first.1.drop level).length = p ∧ p = segment.length := by
  rw [patricialize_eq_step] at h
  simp only [patricializeStep_cons_cons] at h
  generalize hp : (first :: second :: tail).foldl (fun length (key, _) =>
      min length (commonPrefixLength (first.1.drop level) (key.drop level)))
      (first.1.drop level).length = p at h
  split at h
  · simp only [Bind.bind, Except.bind] at h
    cases haux : patricialize hash (first :: second :: tail) (level + p) with
    | error =>
      rw [haux] at h
      cases h
    | ok child =>
      cases hencode : encodeInternalNode hash child with
      | error =>
        simp only [haux, pure, Except.pure] at h
        rw [hencode] at h
        cases h
      | ok encoded =>
        simp only [haux, hencode, pure, Except.pure] at h
        injection h with hsome
        have hfields := Option.some.inj hsome
        injection hfields with hprefix hsubnode
        have hrun : p ≤ (first.1.drop level).length := by
          rw [← hp]
          exact foldl_min_le _ _ _
        have hlength := congrArg List.length hprefix
        simp only [List.length_take] at hlength
        rw [Nat.min_eq_left hrun] at hlength
        refine ⟨p, rfl, ?_⟩
        exact hlength
  · simp only [Bind.bind, Except.bind, pure, Except.pure] at h
    split at h <;> cases h

/-- A branch has no shared prefix run. -/
theorem patricialize_branch_run_zero
    (hash : ByteArray → Hash32) {first second : List Nibble × ByteArray}
    {tail : List (List Nibble × ByteArray)} {level : Nat}
    {subnodes : Vector Item 16} {value : ByteArray}
    (h : patricialize hash (first :: second :: tail) level =
      .ok (some (.branch subnodes value))) :
    (first :: second :: tail).foldl (fun length (key, _) =>
        min length (commonPrefixLength (first.1.drop level) (key.drop level)))
        (first.1.drop level).length = 0 := by
  rw [patricialize_eq_step] at h
  simp only [patricializeStep_cons_cons] at h
  generalize hp : (first :: second :: tail).foldl (fun length (key, _) =>
      min length (commonPrefixLength (first.1.drop level) (key.drop level)))
      (first.1.drop level).length = p at h
  split at h
  · simp only [Bind.bind, Except.bind] at h
    cases haux : patricialize hash (first :: second :: tail) (level + p) with
    | error =>
      rw [haux] at h
      cases h
    | ok child =>
      cases hencode : encodeInternalNode hash child with
      | error =>
        simp only [haux, pure, Except.pure] at h
        rw [hencode] at h
        cases h
      | ok encoded =>
        simp only [haux, hencode, pure, Except.pure] at h
        cases h
  · omega

/-- One occupied slot gives the branch view property when the other child maps are empty. -/
private theorem single_slot_view (hash : ByteArray → Hash32)
    {obj : List (List Nibble × ByteArray)} {level : Nat} {nibble : Nibble} {c : Child}
    (hsub : sub obj level nibble ≠ [])
    (hchild : ∃ n, patricialize hash (sub obj level nibble) (level + 1) = .ok (some n) ∧
      encodeChild hash c = (encodeInternalNode hash (some n)).mapError WitnessError.rlp ∧
      ∀ decoded, c = .node decoded → decoded = n)
    (hother : ∀ i : Nibble, i ≠ nibble → sub obj level i = []) :
    ∀ i : Nibble,
      (((Vector.replicate 16 none : Vector (Option Child) 16).set nibble (some c))[i] = none ↔
        sub obj level i = []) ∧
      ∀ child, ((Vector.replicate 16 none : Vector (Option Child) 16).set nibble (some c))[i] =
          some child →
        ∃ n, patricialize hash (sub obj level i) (level + 1) = .ok (some n) ∧
          encodeChild hash child = (encodeInternalNode hash (some n)).mapError WitnessError.rlp ∧
          (∀ decoded, child = .node decoded → decoded = n) := by
  intro i
  by_cases hi : i = nibble
  · subst i
    simp only [Fin.getElem_fin, Vector.getElem_set_self, reduceCtorEq, false_iff, Option.some.injEq]
    exact ⟨hsub, fun _ h => h ▸ hchild⟩
  · have hget : ((Vector.replicate 16 none : Vector (Option Child) 16).set nibble (some c))[i] =
        none := by
      simp [Fin.getElem_fin, Fin.val_ne_of_ne (Ne.symm hi)]
    rw [hget]
    exact ⟨by simp [hother i hi], fun _ h => by cases h⟩

/-- The view of a built node gives its end value and represents each of its sixteen submaps. -/
theorem branchView_of_patricialize (hash : ByteArray → Hash32)
    {obj : List (List Nibble × ByteArray)} {level : Nat} (honest : Honest obj level)
    {node : InternalNode} (built : patricialize hash obj level = .ok (some node)) :
    ∃ cs, branchView node = .ok (cs, endValue obj level) ∧ ∀ i : Nibble,
      (cs[i] = none ↔ sub obj level i = []) ∧
      ∀ child, cs[i] = some child →
        ∃ n, patricialize hash (sub obj level i) (level + 1) = .ok (some n) ∧
          encodeChild hash child = (encodeInternalNode hash (some n)).mapError WitnessError.rlp ∧
        (∀ decoded, child = .node decoded → decoded = n) := by
  have hbuilt := built_of_patricialize hash built
  cases hbuilt with
  | leaf key value hobj =>
    subst obj
    cases hrest : key.drop level with
    | nil =>
      have hlevel : key.length = level := by
        have hlong : level ≤ key.length := by simpa using honest.long (key, value) (by simp)
        rw [List.drop_eq_nil_iff] at hrest
        omega
      refine ⟨Vector.replicate 16 none, ?_, ?_⟩
      · simp [branchView, endValue, hlevel]
      · intro i
        simp [sub, hlevel]
    | cons nibble rest =>
      have hdrop := (drop_eq_cons_iff key level nibble rest).mp hrest
      have hne : key.length ≠ level := by
        intro heq
        have hlen := congrArg List.length hrest
        simp [heq] at hlen
      have hpat : patricialize hash (sub [(key, value)] level nibble) (level + 1)
          = .ok (some (.leaf rest value)) := by
        have hsub : sub [(key, value)] level nibble = [(key, value)] := by
          simp [sub, hdrop.1]
        rw [hsub]
        change (Except.ok (some (.leaf (key.drop (level + 1)) value))
          : Except RlpError (Option InternalNode)) = .ok (some (.leaf rest value))
        rw [hdrop.2]
      refine ⟨(Vector.replicate 16 none).set nibble (some (.node (.leaf rest value))), ?_, ?_⟩
      · simp [branchView, endValue, hne]
      · exact single_slot_view hash (by simp [sub, hdrop.1])
            ⟨.leaf rest value, hpat, rfl, fun _ h => by cases h; rfl⟩
            (fun i hi => by simp [sub, hdrop.1, Ne.symm hi])
  | extension keySegment subnode child hsegment hcommon hchild hsubnode =>
    cases keySegment with
    | nil => cases hsegment rfl
    | cons nibble rest =>
      cases obj with
      | nil =>
        change (Except.ok none : Except RlpError (Option InternalNode)) = .ok _ at built
        cases built
      | cons first tail =>
        cases tail with
        | nil =>
          change (Except.ok (some (.leaf (first.1.drop level) first.2))
            : Except RlpError (Option InternalNode)) = .ok _ at built
          cases built
        | cons second tail =>
          obtain ⟨p, hp, hpseg⟩ := patricialize_extension_length hash built
          have hprefix : (first.1.drop level).take p = nibble :: rest := by
            rw [hpseg]
            exact hcommon first (by simp)
          have hpaths := paths_of_segment hcommon
          obtain ⟨hsuball, hsubempty, hend⟩ := shared_nibble_subs hpaths
          cases rest with
          | nil =>
            have hchildsome : ∃ n, child = some n := by
              cases child with
              | none =>
                have hbuiltChild := built_of_patricialize hash hchild
                cases hbuiltChild with
                | none hobj => simp at hobj
              | some child => exact ⟨child, rfl⟩
            obtain ⟨n, hchildsome⟩ := hchildsome
            have hchildencode := hsubnode
            rw [hchildsome] at hchildencode
            refine ⟨(Vector.replicate 16 none).set nibble
              (some (.held subnode)), ?_, ?_⟩
            · simp [branchView, extensionTail, hend]
            · exact single_slot_view hash (by simp [hsuball])
                  ⟨n, by rw [hchildsome] at hchild; simpa [hsuball] using hchild,
                    by simp only [encodeChild]; rw [hchildencode]; rfl, fun _ h => by cases h⟩
                  hsubempty
          | cons restTail tailTail =>
            have hfold := foldl_commonPrefix_succ
              (obj := first :: second :: tail) (level := level) (nibble := nibble)
              (tail := first.1.drop (level + 1)) hpaths
              (first.1.drop (level + 1)).length
            have hfirst := hpaths first (by simp)
            have hnext :
                (first :: second :: tail).foldl (fun length entry =>
                  min length (commonPrefixLength (first.1.drop (level + 1))
                    (entry.1.drop (level + 1))))
                  (first.1.drop (level + 1)).length = (restTail :: tailTail).length := by
              have hfold'' : p =
                  (first :: second :: tail).foldl (fun length entry =>
                    min length (commonPrefixLength (first.1.drop (level + 1))
                      (entry.1.drop (level + 1))))
                    (first.1.drop (level + 1)).length + 1 := by
                rw [← hp, hfirst]
                exact hfold
              simp only [List.length_cons] at hpseg ⊢
              omega
            have htail :
                patricialize hash (first :: second :: tail) (level + 1) =
                  .ok (some (.extension (restTail :: tailTail) subnode)) := by
              rw [patricialize_eq, patricializeAux_add_one,
                patricializeStep_cons_cons]
              dsimp only
              have hlevel : level + 1 + (restTail :: tailTail).length =
                  level + (nibble :: restTail :: tailTail).length := by
                simp only [List.length_cons]
                omega
              have hchildAux :
                  patricializeAux hash (longestPath (first :: second :: tail))
                      (first :: second :: tail)
                      (level + (nibble :: restTail :: tailTail).length) = .ok child := by
                rw [patricializeAux_eq_patricialize hash (by
                  have := hsegment
                  simp only [List.length_cons] at this ⊢
                  omega)]
                exact hchild
              have hprefixTail :
                  List.take (restTail :: tailTail).length (first.1.drop (level + 1)) =
                    restTail :: tailTail := by
                have h := hprefix
                rw [hfirst, hpseg] at h
                simp only [List.length_cons] at h
                injection h with htail
              simp only [hnext, hlevel, hchildAux]
              rw [ite_eq_left (by simp)]
              simp only [Bind.bind, Except.bind, pure, Except.pure]
              rw [hprefixTail, hsubnode]
            refine ⟨(Vector.replicate 16 none).set nibble
              (some (.node (.extension (restTail :: tailTail) subnode))), ?_, ?_⟩
            · simp [branchView, extensionTail, hend]
            · exact single_slot_view hash (by simp [hsuball])
                  ⟨.extension (restTail :: tailTail) subnode, by simpa [hsuball] using htail, rfl,
                    fun _ h => by cases h; rfl⟩ hsubempty
  | branch subnodes hchildren value hvalue =>
    let children : Vector (Option Child) 16 := Vector.ofFn fun i =>
      if subnodes[i] = .bytes .empty then none else some (.held subnodes[i])
    refine ⟨children, ?_, ?_⟩
    · simp [children, branchView, hvalue, endValue]
    · intro i
      obtain ⟨child, hchild, hencode⟩ := hchildren i
      change patricialize hash (sub obj level i) (level + 1) = .ok child at hchild
      have hsubempty : sub obj level i = [] ↔ subnodes[i] = .bytes .empty := by
        constructor
        · intro hsub
          have hchild' := hchild
          rw [hsub, patricialize_nil] at hchild'
          have hchildnone : child = none := Except.ok.inj hchild'.symm
          rw [hchildnone] at hencode
          change (.ok (.bytes .empty) : Except RlpError Item) = .ok subnodes[i] at hencode
          exact (Except.ok.inj hencode).symm
        · intro hitem
          cases child with
          | none =>
            have hbuiltChild := built_of_patricialize hash hchild
            cases hbuiltChild with
            | none hobj => exact hobj
          | some node =>
            have hne := encodeInternalNode_some_ne_empty (hash := hash) (node := node)
              (by rw [hitem] at hencode; exact hencode)
            exact (hne rfl).elim
      constructor
      · simp [children, hsubempty]
      · intro childHeld hchildHeld
        have hitem : subnodes[i] ≠ .bytes .empty := by
          intro hzero
          have hzero' : subnodes[i.val] = .bytes .empty := by simpa using hzero
          have hheld' := hchildHeld
          simp [children, hzero'] at hheld'
        have hheld : childHeld = .held subnodes[i] := by
          have hitem' : subnodes[i.val] ≠ .bytes .empty := by
            intro hzero
            apply hitem
            simpa using hzero
          have hheld' := hchildHeld
          simp [children, hitem'] at hheld'
          exact hheld'.symm
        subst childHeld
        cases child with
        | none =>
          have hbuiltChild := built_of_patricialize hash hchild
          cases hbuiltChild with
          | none hobj =>
            have hsub : sub obj level i = [] := by simpa using hobj
            exact (hitem (hsubempty.mp hsub)).elim
        | some node =>
          refine ⟨node, ?_, ?_, ?_⟩
          · exact hchild
          · simp only [encodeChild]
            rw [hencode]
            rfl
          · intro decoded hdecoded
            cases hdecoded

/-- A shared leading nibble shifts an extension one level down. -/
private theorem patricialize_shift_extension
    (hash : ByteArray → Hash32) {first second : List Nibble × ByteArray}
    {tail : List (List Nibble × ByteArray)} {level : Nat} {nibble : Nibble}
    {rest : List Nibble} {subnode : Item}
    (honest : Honest (first :: second :: tail) level)
    (hparent : patricialize hash (first :: second :: tail) level =
      .ok (some (.extension (nibble :: rest) subnode))) :
    (rest ≠ [] → patricialize hash (first :: second :: tail) (level + 1) =
      .ok (some (.extension rest subnode))) ∧
    (rest = [] → ∃ subnodes value,
      patricialize hash (first :: second :: tail) (level + 1) =
        .ok (some (.branch subnodes value)) ∧
      encodeInternalNode hash (some (.branch subnodes value)) = .ok subnode) := by
  have hbuilt := built_of_patricialize hash hparent
  cases hbuilt with
  | extension _ _ child hsegment hcommon hchild hsubnode =>
    have hpaths := paths_of_segment hcommon
    have hsuball := (shared_nibble_subs hpaths).1
    constructor
    · intro hrest
      cases rest with
      | nil => cases hrest rfl
      | cons restTail tailTail =>
        obtain ⟨cs, hview, hcs⟩ := branchView_of_patricialize hash honest hparent
        have hcs' : cs[nibble] = some (.node (.extension (restTail :: tailTail) subnode)) := by
          simp [branchView, extensionTail] at hview
          rw [← hview.1]
          simp
        obtain ⟨n, hbuild, _, hdecoded⟩ :=
          (hcs nibble).2 (.node (.extension (restTail :: tailTail) subnode)) hcs'
        have hn := hdecoded (.extension (restTail :: tailTail) subnode) rfl
        rw [hsuball] at hbuild
        rw [← hn] at hbuild
        exact hbuild
    · intro hrest
      subst rest
      have hpone :
          (first :: second :: tail).foldl (fun length (key, _) => min length
            (commonPrefixLength (first.1.drop level) (key.drop level)))
            (first.1.drop level).length = 1 := by
        obtain ⟨p, hp, hlen⟩ := patricialize_extension_length hash hparent
        simpa [hlen] using hp
      have hchild' : patricialize hash (first :: second :: tail) (level + 1) = .ok child := by
        simpa using hchild
      cases child with
      | none =>
        have hbuiltChild := built_of_patricialize hash hchild'
        cases hbuiltChild with
        | none hobj => simp at hobj
      | some childNode =>
        have hbuiltChild := built_of_patricialize hash hchild'
        cases hbuiltChild with
        | leaf key value hobj => simp at hobj
        | extension keySegment childSubnode child' hsegment' hcommon' hchild' hsubnode' =>
          have htakeTwo : ∀ entry ∈ first :: second :: tail,
              (first.1.drop level).take 2 = (entry.1.drop level).take 2 := by
            intro entry hmem
            have hfirst := hcommon' first (by simp)
            have hentry := hcommon' entry hmem
            have hfirstLong :
                (first.1.drop level).take (nibble :: keySegment).length =
                  nibble :: keySegment := by
              rw [hpaths first (by simp)]
              simp [hfirst]
            have hentryLong :
                (entry.1.drop level).take (nibble :: keySegment).length =
                  nibble :: keySegment := by
              rw [hpaths entry hmem]
              simp [hentry]
            have hlen : 2 ≤ (nibble :: keySegment).length := by
              have hseglen : 0 < keySegment.length := List.length_pos_iff.mpr hsegment'
              simp only [List.length_cons]
              omega
            have hfirstTake := congrArg (List.take 2) hfirstLong
            have hentryTake := congrArg (List.take 2) hentryLong
            rw [List.take_take, Nat.min_eq_left hlen] at hfirstTake
            rw [List.take_take, Nat.min_eq_left hlen] at hentryTake
            exact hfirstTake.trans hentryTake.symm
          have hfirstLong :
              (first.1.drop level).take (nibble :: keySegment).length =
                nibble :: keySegment := by
            rw [hpaths first (by simp)]
            simp [hcommon' first (by simp)]
          have hfirstLength : 2 ≤ (first.1.drop level).length := by
            have h := congrArg List.length hfirstLong
            simp only [List.length_take, List.length_cons] at h
            have hlen : 2 ≤ (nibble :: keySegment).length := by
              have hseglen : 0 < keySegment.length := List.length_pos_iff.mpr hsegment'
              simp only [List.length_cons]
              omega
            have hdrop : (nibble :: keySegment).length ≤ (first.1.drop level).length := by
              by_cases hge : (nibble :: keySegment).length ≤ (first.1.drop level).length
              · exact hge
              · exfalso
                have hlt := Nat.lt_of_not_ge hge
                have hmin := Nat.min_eq_right (Nat.le_of_lt hlt)
                have hmin' : min (keySegment.length + 1) (first.1.drop level).length =
                    (first.1.drop level).length := by
                  simpa only [List.length_cons] using hmin
                rw [hmin'] at h
                simp only [List.length_cons] at hlt
                omega
            omega
          have htwo : ∀ entry ∈ first :: second :: tail,
              2 ≤ commonPrefixLength (first.1.drop level) (entry.1.drop level) := by
            intro entry hmem
            exact le_commonPrefixLength_of_take_eq 2 _ _ hfirstLength (htakeTwo entry hmem)
          have hfoldTwo : 2 ≤
              (first :: second :: tail).foldl (fun length (key, _) => min length
                (commonPrefixLength (first.1.drop level) (key.drop level)))
                (first.1.drop level).length := by
            apply (le_foldl_min_iff _ _ _ _).mpr
            exact ⟨hfirstLength, htwo⟩
          omega
        | branch subnodes hchildren value hvalue =>
          refine ⟨subnodes, value, ?_, ?_⟩
          · simpa using hchild
          · exact hsubnode

/-- Setting one vector slot makes exactly that slot occupied. -/
theorem occupied_set_node (nibble : Nibble) (node : InternalNode) :
    (List.finRange 16).filter (fun i =>
      ((Vector.replicate 16 none : Vector (Option Child) 16).set nibble
        (some (.node node)))[i].isSome) = [nibble] := by
  rw [← filter_finRange_eq_singleton nibble]
  apply List.filter_congr
  intro i _
  by_cases h : i = nibble
  · subst i
    simp
  · have hne : nibble.val ≠ i.val := fun he => h (Fin.ext he.symm)
    simp only [Fin.getElem_fin, Vector.getElem_set_ne nibble.isLt i.isLt hne]
    simp [h]

/-- Normalizing one child absorbs its nibble into an extension. -/
private theorem normalize_single_extension (hash : ByteArray → Hash32)
    (nodes : List (Hash32 × ByteArray)) (nibble : Nibble)
    (rest : List Nibble) (subnode : Item) :
    normalize hash nodes
        ((Vector.replicate 16 none : Vector (Option Child) 16).set nibble
          (some (.node (.extension rest subnode)))) .empty =
      .ok (some (.node (.extension (nibble :: rest) subnode))) := by
  unfold normalize normalizeWith
  rw [occupied_set_node]
  simp [readChildWith]
  rfl

/-- Normalizing one branch child puts its encoding below a one-nibble extension. -/
private theorem normalize_single_branch (hash : ByteArray → Hash32)
    (nodes : List (Hash32 × ByteArray)) (nibble : Nibble)
    (subnodes : Vector Item 16) (value : ByteArray) (r : Except RlpError Item)
    (hencode : encodeInternalNode hash (some (.branch subnodes value)) = r) :
    normalize hash nodes
        ((Vector.replicate 16 none : Vector (Option Child) 16).set nibble
          (some (.node (.branch subnodes value)))) .empty =
      (r.mapError .rlp).map fun subnode => some (.node (.extension [nibble] subnode)) := by
  unfold normalize normalizeWith
  rw [occupied_set_node]
  subst r
  cases h : encodeInternalNode hash (some (.branch subnodes value)) <;>
    simp [readChildWith, prependPath, encodeChild, h] <;> rfl

/-- A long path has a nonempty child map at its next nibble. -/
private theorem sub_nonempty_of_long {obj : List (List Nibble × ByteArray)} {level : Nat}
    {entry : List Nibble × ByteArray} (hmem : entry ∈ obj) (hlong : level < entry.1.length) :
    ∃ i, sub obj level i ≠ [] := by
  have hdrop : (entry.1.drop level).length ≠ 0 := by
    simp only [List.length_drop]
    omega
  cases hpath : entry.1.drop level with
  | nil =>
    rw [hpath] at hdrop
    simp at hdrop
  | cons nibble rest =>
    refine ⟨nibble, ?_⟩
    intro hsub
    have hfiltered := List.filter_eq_nil_iff.mp hsub entry hmem
    have hget := (drop_eq_cons_iff entry.1 level nibble rest).mp hpath
    exact hfiltered (by simp [hget.1])

/-- Two entries with distinct paths give at least one nonempty child map. -/
private theorem sub_nonempty_of_two
    {first second : List Nibble × ByteArray}
    {tail : List (List Nibble × ByteArray)} {level : Nat}
    (honest : Honest (first :: second :: tail) level) :
    ∃ i, sub (first :: second :: tail) level i ≠ [] := by
  by_cases hfirst : level < first.1.length
  · exact sub_nonempty_of_long (by simp) hfirst
  · have hfirstEnd : first.1.length = level := by
      have hlong := honest.long first (by simp)
      omega
    by_cases hsecond : level < second.1.length
    · exact sub_nonempty_of_long (by simp) hsecond
    · have hsecondEnd : second.1.length = level := by
        have hlong := honest.long second (by simp)
        omega
      have hnodup :
          ((first :: second :: tail).map fun entry => entry.1.drop level).Nodup :=
        honest.distinct
      have hnotmem : first.1.drop level ∉
          (second :: tail).map fun entry => entry.1.drop level := by
        simpa [hfirstEnd] using (List.nodup_cons.mp hnodup).1
      have hdrop : first.1.drop level = second.1.drop level := by
        rw [List.drop_eq_nil_iff.mpr (by omega), List.drop_eq_nil_iff.mpr (by omega)]
      exact (hnotmem (by rw [hdrop]; simp)).elim

/-- A branch child exists when its filtered map is nonempty. -/
private theorem branch_child_exists (hash : ByteArray → Hash32)
    {obj : List (List Nibble × ByteArray)} {level : Nat}
    {subnodes : Vector Item 16} {value : ByteArray}
    (honest : Honest obj level)
    (hparent : patricialize hash obj level = .ok (some (.branch subnodes value))) :
    ∃ i, sub obj level i ≠ [] := by
  cases obj with
  | nil =>
    change (Except.ok none : Except RlpError (Option InternalNode)) = _ at hparent
    cases hparent
  | cons first tail =>
    cases tail with
    | nil =>
      change (Except.ok (some (.leaf (first.1.drop level) first.2)) :
        Except RlpError (Option InternalNode)) = _ at hparent
      cases hparent
    | cons second tail =>
      exact sub_nonempty_of_two honest

/-- A nonempty map builds a node. -/
private theorem patricialize_nonempty_some (hash : ByteArray → Hash32)
    {obj : List (List Nibble × ByteArray)} {level : Nat}
    {child : Option InternalNode} (hobj : obj ≠ [])
    (hbuild : patricialize hash obj level = .ok child) :
    ∃ node, child = some node := by
  cases child with
  | none =>
    have hbuilt := built_of_patricialize hash hbuild
    cases hbuilt with
    | none hnil => exact (hobj hnil).elim
  | some node => exact ⟨node, rfl⟩

/-- A zero shared run with no end value has two distinct child maps. -/
private theorem two_subs_of_zero_run
    {first second : List Nibble × ByteArray}
    {tail : List (List Nibble × ByteArray)} {level : Nat}
    (honest : Honest (first :: second :: tail) level)
    (hzeroRun : (first :: second :: tail).foldl (fun length (key, _) =>
        min length (commonPrefixLength (first.1.drop level) (key.drop level)))
        (first.1.drop level).length = 0)
    (hempty : endValue (first :: second :: tail) level = .empty) :
    ∃ i j, i ≠ j ∧ sub (first :: second :: tail) level i ≠ [] ∧
      sub (first :: second :: tail) level j ≠ [] := by
  have hnoend := (endValue_empty_iff_no_end level
    (fun e he h => honest.full e he (ByteArray.size_eq_zero_iff.mpr h))).mp hempty
  have hfirstLong : 1 ≤ (first.1.drop level).length := by
    have hlong := honest.long first (by simp)
    have hlt : level < first.1.length := Nat.lt_of_le_of_ne hlong (Ne.symm (hnoend first (by simp)))
    have hdrop : (first.1.drop level).length = first.1.length - level := by simp
    omega
  have hnotall : ¬ ∀ entry ∈ first :: second :: tail,
      1 ≤ commonPrefixLength (first.1.drop level) (entry.1.drop level) := by
    intro hall
    have hle := (le_foldl_min_iff (fun entry : List Nibble × ByteArray =>
        commonPrefixLength (first.1.drop level) (entry.1.drop level)) _
        (first :: second :: tail) (first.1.drop level).length).mpr
      ⟨hfirstLong, hall⟩
    rw [hzeroRun] at hle
    omega
  obtain ⟨entry, hmem, hprefix⟩ : ∃ entry ∈ first :: second :: tail,
      commonPrefixLength (first.1.drop level) (entry.1.drop level) < 1 := by
    simpa only [Classical.not_forall, Classical.not_imp, Nat.not_le, exists_prop] using hnotall
  have hprefixZero : commonPrefixLength (first.1.drop level) (entry.1.drop level) = 0 := by omega
  have hentryLong : 1 ≤ (entry.1.drop level).length := by
    have hlong := honest.long entry hmem
    have hlt : level < entry.1.length := Nat.lt_of_le_of_ne hlong (Ne.symm (hnoend entry hmem))
    have hdrop : (entry.1.drop level).length = entry.1.length - level := by simp
    omega
  cases hfirstDrop : first.1.drop level with
  | nil =>
    rw [hfirstDrop] at hfirstLong
    simp at hfirstLong
  | cons i firstRest =>
    cases hentryDrop : entry.1.drop level with
    | nil =>
      rw [hentryDrop] at hentryLong
      simp at hentryLong
    | cons j entryRest =>
      have hij : i ≠ j := by
        intro hij
        subst j
        have hpositive : 1 ≤ commonPrefixLength
            (i :: firstRest) (i :: entryRest) := by simp [commonPrefixLength]
        rw [hfirstDrop, hentryDrop] at hprefixZero
        omega
      have hfirstGet := (drop_eq_cons_iff first.1 level i firstRest).mp hfirstDrop
      have hentryGet := (drop_eq_cons_iff entry.1 level j entryRest).mp hentryDrop
      refine ⟨i, j, hij, ?_, ?_⟩
      · intro hsub
        have hfiltered := List.filter_eq_nil_iff.mp hsub first (by simp)
        exact hfiltered (by simp [hfirstGet.1])
      · intro hsub
        have hfiltered := List.filter_eq_nil_iff.mp hsub entry hmem
        exact hfiltered (by simp [hentryGet.1])

/-- A branch without a value has two occupied child slots. -/
private theorem branch_two_subs (hash : ByteArray → Hash32)
    {obj : List (List Nibble × ByteArray)} {level : Nat}
    {subnodes : Vector Item 16} {value : ByteArray}
    (honest : Honest obj level)
    (hparent : patricialize hash obj level = .ok (some (.branch subnodes value)))
    (hvalue : value = endValue obj level) (hempty : value.size = 0) :
    ∃ i j, i ≠ j ∧ sub obj level i ≠ [] ∧ sub obj level j ≠ [] := by
  cases obj with
  | nil => cases hparent
  | cons first tail =>
    cases tail with
    | nil => cases hparent
    | cons second tail =>
      exact two_subs_of_zero_run honest (patricialize_branch_run_zero hash hparent)
        (hvalue.symm.trans (ByteArray.size_eq_zero_iff.mp hempty))

/-- A vector map succeeds when every entry succeeds. -/
private theorem mapMVector_exists_ok {α β ε : Type} (f : α → Except ε β) :
    (xs : List α) → (∀ x ∈ xs, ∃ y, f x = .ok y) →
      ∃ ys, mapMVector f xs = .ok ys
  | [], _ => ⟨⟨#[], rfl⟩, rfl⟩
  | x :: rest, h => by
    obtain ⟨y, hy⟩ := h x (by simp)
    obtain ⟨ys, hys⟩ := mapMVector_exists_ok f rest (by
      intro z hz
      exact h z (by simp [hz]))
    refine ⟨⟨⟨y :: ys.toList⟩, by simp⟩, ?_⟩
    simp only [mapMVector, hy, hys, Bind.bind, Except.bind, pure, Except.pure]

/-- A successful map on all sixteen nibbles gives its vector. -/
theorem mapMVector_finRange16_of_ok {β ε : Type} (f : Nibble → Except ε β)
    (values : Vector β 16) (hvalues : ∀ i : Nibble, f i = .ok values[i]) :
    mapMVector f (List.finRange 16) = .ok values := by
  obtain ⟨result, hresult⟩ := mapMVector_exists_ok f (List.finRange 16) (by
    intro i hi
    exact ⟨values[i], hvalues i⟩)
  let hlength : (List.finRange 16).length = 16 := by simp
  have hcast : result.cast hlength = values := by
    apply Vector.ext
    intro i hi
    have hentry := mapMVector_ok (List.finRange 16) hresult i (by simpa using hi)
    simp only [List.getElem_finRange, Fin.cast_mk] at hentry
    rw [hvalues] at hentry
    simpa using (Except.ok.inj hentry).symm
  calc
    mapMVector f (List.finRange 16) = .ok (result.cast hlength) := by
      simpa [hlength] using hresult
    _ = .ok values := congrArg (fun v : Vector β 16 =>
      (.ok v : Except ε (Vector β 16))) hcast

/-- Mapping errors commutes with the vector map. -/
private theorem mapMVector_mapError {α β ε ε' : Type} (f : α → Except ε β)
    (g : ε → ε') (xs : List α) :
    mapMVector (fun x => (f x).mapError g) xs = (mapMVector f xs).mapError g := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    cases hx : f x with
    | error e =>
      simp only [mapMVector, hx, Bind.bind, Except.bind]
      rw [ih]
      rfl
    | ok value =>
      simp only [mapMVector, hx, Bind.bind, Except.bind, pure, Except.pure]
      rw [ih]
      cases hrest : mapMVector f rest <;> rfl

/-- Encoded child nodes form the branch child vector. -/
private theorem encodeChildren_of_patricialize_children (hash : ByteArray → Hash32)
    (children : Nibble → Option InternalNode) (subnodes : Vector Item 16)
    (hchildren : ∀ i, encodeInternalNode hash (children i) = .ok subnodes[i]) :
    encodeChildren hash (Vector.ofFn fun i => (children i).map Child.node) = .ok subnodes := by
  unfold encodeChildren
  apply mapMVector_finRange16_of_ok
  intro i
  cases hchild : children i with
  | none =>
    have hencode := hchildren i
    rw [hchild] at hencode
    change (.ok (.bytes .empty) : Except RlpError Item) = .ok subnodes[i] at hencode
    have hitem : Item.bytes .empty = subnodes[i] := Except.ok.inj hencode
    simp only [Fin.getElem_fin, Vector.getElem_ofFn, hchild, Option.map_none]
    change (.ok (Item.bytes .empty) : Except WitnessError Item) = .ok subnodes[i]
    exact congrArg (fun item : Item =>
      (.ok item : Except WitnessError Item)) hitem
  | some node =>
    have hencode := hchildren i
    rw [hchild] at hencode
    have hm := congrArg (fun result : Except RlpError Item =>
      result.mapError WitnessError.rlp) hencode
    simp only [Fin.getElem_fin, Vector.getElem_ofFn, hchild, Option.map_some]
    simpa [hchild, encodeChild, Except.mapError] using hm

/-- A child encoding error is the branch encoding error. -/
private theorem encodeChildren_error_of_patricialize_children (hash : ByteArray → Hash32)
    {obj : List (List Nibble × ByteArray)} {level : Nat}
    (children : Nibble → Option InternalNode) (err : RlpError)
    (hchildren : ∀ i, patricialize hash (sub obj level i) (level + 1) = .ok (children i))
    (hmap : mapMVector (fun i =>
      (patricialize hash (sub obj level i) (level + 1)).bind (encodeInternalNode hash))
      (List.finRange 16) = .error err) :
    encodeChildren hash (Vector.ofFn fun i => (children i).map Child.node) =
      .error (.rlp err) := by
  unfold encodeChildren
  have hmap' :
      (mapMVector (fun i =>
        ((patricialize hash (sub obj level i) (level + 1)).bind
          (encodeInternalNode hash)).mapError WitnessError.rlp) (List.finRange 16) :
        Except WitnessError (Vector Item 16)) = .error (.rlp err) := by
    rw [mapMVector_mapError, hmap]
    rfl
  have hsame :
      (mapMVector (fun i =>
        match (Vector.ofFn fun i => (children i).map Child.node)[i] with
        | none => pure (.bytes .empty)
        | some child => encodeChild hash child) (List.finRange 16) :
        Except WitnessError (Vector Item 16)) =
      (mapMVector (fun i =>
        ((patricialize hash (sub obj level i) (level + 1)).bind
          (encodeInternalNode hash)).mapError WitnessError.rlp) (List.finRange 16) :
        Except WitnessError (Vector Item 16)) := by
    apply mapMVector_congr
    intro i hi
    cases hchild : children i with
    | none =>
      have hbuild := hchildren i
      rw [hchild] at hbuild
      simp only [Fin.getElem_fin, Vector.getElem_ofFn, hchild, Option.map_none]
      rw [hbuild]
      rfl
    | some node =>
      have hbuild := hchildren i
      rw [hchild] at hbuild
      simp [Fin.getElem_fin, Vector.getElem_ofFn, hchild, hbuild, encodeChild,
        Except.mapError, Except.bind]
  exact hsame.trans hmap'

/-- A positive shared run puts every path below one nibble and is one longer than the run below. -/
private theorem positive_run_paths {first second : List Nibble × ByteArray}
    {tail : List (List Nibble × ByteArray)} {level p : Nat}
    (hp : (first :: second :: tail).foldl (fun length (key, _) =>
        min length (commonPrefixLength (first.1.drop level) (key.drop level)))
        (first.1.drop level).length = p)
    (hpositive : 0 < p) :
    ∃ nibble,
      (∀ entry ∈ first :: second :: tail,
        entry.1.drop level = nibble :: entry.1.drop (level + 1)) ∧
      sub (first :: second :: tail) level nibble = first :: second :: tail ∧
      p = (first :: second :: tail).foldl (fun length entry =>
          min length (commonPrefixLength (first.1.drop (level + 1)) (entry.1.drop (level + 1))))
          (first.1.drop (level + 1)).length + 1 := by
  have hrun : p ≤ (first.1.drop level).length := by
    rw [← hp]
    exact foldl_min_le _ _ _
  have hle := (le_foldl_min_iff (fun entry : List Nibble × ByteArray =>
      commonPrefixLength (first.1.drop level) (entry.1.drop level)) _
      (first :: second :: tail) (first.1.drop level).length).mp (Nat.le_refl _)
  cases hfirstDrop : first.1.drop level with
  | nil =>
    rw [hfirstDrop] at hrun
    simp at hrun
    omega
  | cons nibble firstRest =>
    have hpaths : ∀ entry ∈ first :: second :: tail,
        entry.1.drop level = nibble :: entry.1.drop (level + 1) := by
      intro entry hmem
      have hcommon := hle.2 entry hmem
      have hcommon' :
          p ≤ commonPrefixLength (first.1.drop level) (entry.1.drop level) := by
        calc
          p = (first :: second :: tail).foldl (fun length (key, _) =>
              min length (commonPrefixLength (first.1.drop level) (key.drop level)))
              (first.1.drop level).length := hp.symm
          _ ≤ commonPrefixLength (first.1.drop level) (entry.1.drop level) := hcommon
      have hone : 1 ≤ commonPrefixLength (first.1.drop level) (entry.1.drop level) := by
        omega
      have htake := take_eq_of_le_commonPrefixLength 1
        (first.1.drop level) (entry.1.drop level) hone
      have hfirstTake : (first.1.drop level).take 1 = [nibble] := by
        rw [hfirstDrop]
        rfl
      rw [hfirstTake] at htake
      cases hentryDrop : entry.1.drop level with
      | nil =>
        rw [hentryDrop] at htake
        simp at htake
      | cons next rest =>
        have hnext : next = nibble := by
          rw [hentryDrop] at htake
          simpa using htake.symm
        have hget := (drop_eq_cons_iff entry.1 level next rest).mp hentryDrop
        simpa [hnext] using congrArg (List.cons nibble) hget.2.symm
    refine ⟨nibble, hpaths, ?_, ?_⟩
    · apply List.filter_eq_self.mpr
      intro entry hmem
      have hget := (drop_eq_cons_iff entry.1 level nibble _).mp (hpaths entry hmem)
      simpa using hget.1
    · have hfold := foldl_commonPrefix_succ
        (obj := first :: second :: tail) (level := level) (nibble := nibble)
        (tail := first.1.drop (level + 1)) hpaths
        (first.1.drop (level + 1)).length
      rw [← hp, hpaths first (by simp)]
      exact hfold

/-- Children built from one nonempty child map fill one slot of the vector. -/
private theorem children_single (hash : ByteArray → Hash32)
    {obj : List (List Nibble × ByteArray)} {level : Nat}
    {children : Nibble → Option InternalNode} {nibble : Nibble} {node : InternalNode}
    (hchildren : ∀ i, patricialize hash (sub obj level i) (level + 1) = .ok (children i))
    (hnibble : children nibble = some node)
    (hother : ∀ i : Nibble, i ≠ nibble → sub obj level i = []) :
    Vector.ofFn (fun i => (children i).map Child.node) =
      (Vector.replicate 16 none).set nibble (some (.node node)) := by
  apply Vector.ext
  intro j hj
  by_cases hjn : j = nibble.val
  · subst j
    simp [hnibble]
  · have hc := hchildren ⟨j, hj⟩
    rw [hother ⟨j, hj⟩ (fun heq => hjn (congrArg Fin.val heq)), patricialize_nil] at hc
    have hnone := (Except.ok.inj hc).symm
    simp [hnone, Ne.symm hjn]

/-- Children built from empty child maps leave the value alone in normalization. -/
private theorem normalize_no_children (hash : ByteArray → Hash32)
    (nodes : List (Hash32 × ByteArray)) {obj : List (List Nibble × ByteArray)} {level : Nat}
    {children : Nibble → Option InternalNode} {value : ByteArray}
    (hchildren : ∀ i, patricialize hash (sub obj level i) (level + 1) = .ok (children i))
    (hnone : ∀ i : Nibble, sub obj level i = []) :
    normalize hash nodes (Vector.ofFn fun i => (children i).map Child.node) value =
      if value.size = 0 then .ok none else .ok (some (.node (.leaf [] value))) := by
  have hvector :
      Vector.ofFn (fun i => (children i).map Child.node) = Vector.replicate 16 none := by
    ext i hi
    have hc := hchildren ⟨i, hi⟩
    rw [hnone, patricialize_nil] at hc
    have hc' := (Except.ok.inj hc).symm
    simp [hc']
  rw [hvector]
  unfold normalize normalizeWith
  have hoccupied : (List.finRange 16).filter (fun nibble =>
      (Vector.replicate 16 none : Vector (Option Child) 16)[nibble].isSome) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro _ _
    simp
  rw [hoccupied]
  rfl

/-- Occupied slots follow the nonempty child maps. -/
private theorem occupied_of_sub (hash : ByteArray → Hash32)
    {obj : List (List Nibble × ByteArray)} {level : Nat}
    {children : Nibble → Option InternalNode}
    (hchildren : ∀ i, patricialize hash (sub obj level i) (level + 1) = .ok (children i)) :
    ((∃ i, sub obj level i ≠ []) → (List.finRange 16).filter (fun i =>
        (Vector.ofFn fun i => (children i).map Child.node)[i].isSome) ≠ []) ∧
    (∀ j k, j ≠ k → sub obj level j ≠ [] → sub obj level k ≠ [] → ∀ i,
      (List.finRange 16).filter (fun i =>
        (Vector.ofFn fun i => (children i).map Child.node)[i].isSome) ≠ [i]) := by
  have hmem : ∀ i, sub obj level i ≠ [] → i ∈ (List.finRange 16).filter (fun i =>
      (Vector.ofFn fun i => (children i).map Child.node)[i].isSome) := by
    intro i hsub
    obtain ⟨node, hnode⟩ := patricialize_nonempty_some hash hsub (hchildren i)
    simp [hnode]
  refine ⟨fun ⟨i, hsub⟩ hnil => ?_, ?_⟩
  · have h := hmem i hsub
    rw [hnil] at h
    cases h
  intro j k hjk hsubj hsubk i hsingle
  have hj := hmem j hsubj
  have hk := hmem k hsubk
  rw [hsingle, List.mem_singleton] at hj hk
  exact hjk (hj.trans hk.symm)

/-- Normalizing the children of an honest map gives its built node or its first RLP error. -/
theorem normalize_patricialize (hash : ByteArray → Hash32) (nodes : List (Hash32 × ByteArray))
    {obj : List (List Nibble × ByteArray)} {level : Nat} (honest : Honest obj level) :
    let build := fun i => patricialize hash (sub obj level i) (level + 1)
    let parent := (patricialize hash obj level).map (·.map Child.node) |>.mapError WitnessError.rlp
    (∀ children : Nibble → Option InternalNode, (∀ i, build i = .ok (children i)) →
      normalize hash nodes (Vector.ofFn fun i => (children i).map Child.node) (endValue obj level)
        = parent) ∧
    ((∃ i err, build i = .error err) →
      ∃ err, mapMVector (fun i => (build i).bind (encodeInternalNode hash)) (List.finRange 16)
          = .error err ∧ parent = .error (.rlp err)) := by
  dsimp
  constructor
  · intro children hchildren
    cases hparent : patricialize hash obj level with
    | error parentError =>
      have hparentStep := hparent
      rw [patricialize_eq_step] at hparentStep
      cases obj with
      | nil =>
        simp only [patricializeStep_nil] at hparentStep
        cases hparentStep
      | cons first tailObj =>
        cases tailObj with
        | nil =>
          change (Except.ok (some (.leaf (first.1.drop level) first.2)) :
            Except RlpError (Option InternalNode)) = .error parentError at hparentStep
          cases hparentStep
        | cons second tail =>
          simp only [patricializeStep_cons_cons] at hparentStep
          generalize hp : (first :: second :: tail).foldl (fun length (key, _) =>
              min length (commonPrefixLength (first.1.drop level) (key.drop level)))
              (first.1.drop level).length = p at hparentStep
          split at hparentStep
          · rename_i hpositive
            obtain ⟨nibble, hpaths, hsuball, hfold''⟩ := positive_run_paths hp hpositive
            have hfirst := hpaths first (by simp)
            have hchildAt := hchildren nibble
            rw [hsuball] at hchildAt
            obtain ⟨child, hchildSome⟩ := patricialize_nonempty_some hash (by simp) hchildAt
            rw [hchildSome] at hchildAt
            have hbuiltChild := built_of_patricialize hash hchildAt
            cases hbuiltChild with
            | leaf key value hobj => simp at hobj
            | extension keySegment childSubnode child hsegment hcommon hchild hsubnode =>
              obtain ⟨q, hq, hqseg⟩ := patricialize_extension_length hash hchildAt
              have hpq : p = keySegment.length + 1 := by
                calc
                  p = q + 1 := by rw [hfold'', ← hq]
                  _ = keySegment.length + 1 := by rw [hqseg]
              have hprefix : (first.1.drop level).take p = nibble :: keySegment := by
                rw [hfirst, hpq]
                simp [hcommon first (by simp)]
              have hdeep :
                  patricialize hash (first :: second :: tail) (level + p) = .ok child := by
                rw [hpq]
                have hlevel : level + (keySegment.length + 1) =
                    level + 1 + keySegment.length := by omega
                rw [hlevel]
                exact hchild
              rw [hprefix, hdeep] at hparentStep
              simp only [Bind.bind, Except.bind, pure, Except.pure] at hparentStep
              rw [hsubnode] at hparentStep
              cases hparentStep
            | branch subnodes hchildren' value hvalue =>
              have hrun := patricialize_branch_run_zero hash hchildAt
              have hpone : p = 1 := by
                rw [hfold'', hrun]
              have hdeep : patricialize hash (first :: second :: tail) (level + p) =
                  .ok (some (.branch subnodes value)) := by
                rw [hpone]
                simpa using hchildAt
              rw [hdeep] at hparentStep
              simp only [Bind.bind, Except.bind, pure, Except.pure] at hparentStep
              cases hencode : encodeInternalNode hash (some (.branch subnodes value)) with
              | ok encoded =>
                rw [hencode] at hparentStep
                cases hparentStep
              | error err =>
                rw [hencode] at hparentStep
                have herr : parentError = err := (Except.error.inj hparentStep).symm
                obtain ⟨-, hsubempty, hend⟩ := shared_nibble_subs hpaths
                have hchildrenNibble : children nibble =
                    some (.branch subnodes value) := by
                  have hc := hchildren nibble
                  rw [hsuball] at hc
                  change patricialize hash (first :: second :: tail) (level + 1) =
                    .ok (children nibble) at hc
                  exact Except.ok.inj (hc.symm.trans hchildAt)
                have hvector := children_single hash hchildren hchildrenNibble
                  hsubempty
                rw [herr, hvector, hend]
                exact normalize_single_branch hash nodes nibble subnodes value _ hencode
          · have hpzero : p = 0 := by omega
            simp only [Bind.bind, Except.bind] at hparentStep
            let value : ByteArray := (first :: second :: tail).foldl
              (fun value x => if x.fst.length = level then x.snd else value)
              .empty
            have hparentStep' := hparentStep
            simp only [pure, Except.pure] at hparentStep'
            obtain ⟨mapError, hmap, hparentMap⟩ : ∃ err, mapMVector (fun (i : Fin 16) =>
                (patricialize hash ((first :: second :: tail).filter fun x =>
                  decide (x.1[level]? = some i)) (level + 1)).bind (encodeInternalNode hash))
                (List.finRange 16) = .error err ∧ parentError = err := by
              split at hparentStep' <;> cases hparentStep'
              exact ⟨_, by assumption, rfl⟩
            rw [hparentMap]
            have hvalue : value = endValue (first :: second :: tail) level := rfl
            have hzeroRun : (first :: second :: tail).foldl (fun length (key, _) =>
                min length (commonPrefixLength (first.1.drop level) (key.drop level)))
                (first.1.drop level).length = 0 := by rw [hp]; exact hpzero
            have hoccupied_ne_nil := (occupied_of_sub hash hchildren).1 (sub_nonempty_of_two honest)
            have hoccupied_not_single : value.size = 0 → ∀ i,
                (List.finRange 16).filter (fun j =>
                  (Vector.ofFn fun j => (children j).map Child.node)[j].isSome) ≠ [i] := by
              intro hempty
              have hend : endValue (first :: second :: tail) level = .empty := by
                have hvalueEmpty : value = .empty :=
                  ByteArray.ext (Array.eq_empty_of_size_eq_zero hempty)
                rw [← hvalue, hvalueEmpty]
              obtain ⟨j, k, hjk, hsubj, hsubk⟩ := two_subs_of_zero_run honest hzeroRun hend
              exact (occupied_of_sub hash hchildren).2 j k hjk hsubj hsubk
            have hencodeChildren :=
              encodeChildren_error_of_patricialize_children hash children mapError hchildren (by
                calc
                  mapMVector (fun i =>
                      (patricialize hash (sub (first :: second :: tail) level i) (level + 1)).bind
                        (encodeInternalNode hash)) (List.finRange 16) =
                      mapMVector (fun i =>
                        (patricialize hash
                          ((first :: second :: tail).filter fun x =>
                            decide (x.1[level]? = some i)) (level + 1)).bind
                          (encodeInternalNode hash))
                        (List.finRange 16) := by
                        apply mapMVector_congr
                        intro i hi
                        simp [sub]
                  _ = .error mapError := hmap)
            rw [← hvalue]
            unfold normalize normalizeWith
            cases hoccupied : (List.finRange 16).filter (fun i =>
                (Vector.ofFn fun i => (children i).map Child.node)[i].isSome) with
            | nil => exact (hoccupied_ne_nil hoccupied).elim
            | cons i rest =>
              cases rest with
              | nil =>
                by_cases hempty : value.size = 0
                · exact (hoccupied_not_single hempty i hoccupied).elim
                ·
                  dsimp only
                  rw [ite_eq_left hempty]
                  rw [hencodeChildren]
                  rfl
              | cons j restTail =>
                dsimp only
                simp
                rw [hencodeChildren]
                rfl
    | ok parentNode =>
      have hbuilt := built_of_patricialize hash hparent
      cases hbuilt with
      | none hobj =>
        subst obj
        rw [normalize_no_children hash nodes hchildren (fun i => by simp [sub])]
        rfl
      | leaf key value hobj =>
        subst obj
        have hfull : value.size ≠ 0 := honest.full (key, value) (by simp)
        cases hrest : key.drop level with
        | nil =>
          have hlevel : key.length = level := by
            have hlong : level ≤ key.length := by simpa using honest.long (key, value) (by simp)
            rw [List.drop_eq_nil_iff] at hrest
            omega
          rw [normalize_no_children hash nodes hchildren (fun i => by simp [sub, hlevel])]
          have hendValue : endValue [(key, value)] level = value := by
            unfold endValue
            simp [hlevel]
          rw [hendValue, ite_eq_right hfull]
          simp only [Except.map, Except.mapError]
          rfl
        | cons nibble rest =>
          have hdrop := (drop_eq_cons_iff key level nibble rest).mp hrest
          have hchildrenNibble : children nibble = some (.leaf rest value) := by
            have hchild := hchildren nibble
            have hsub : sub [(key, value)] level nibble = [(key, value)] := by
              simp [sub, hdrop.1]
            rw [hsub] at hchild
            change (Except.ok (some (.leaf (key.drop (level + 1)) value)) :
              Except RlpError (Option InternalNode)) = .ok (children nibble) at hchild
            have hchild' := Except.ok.inj hchild
            rw [hdrop.2] at hchild'
            exact hchild'.symm
          have hvector := children_single hash hchildren hchildrenNibble
            (fun i hi => by simp [sub, hdrop.1, Ne.symm hi])
          rw [hvector]
          unfold normalize normalizeWith
          rw [occupied_set_node]
          have hnotlevel : key.length ≠ level := by
            intro heq
            have hlen := congrArg List.length hrest
            simp [heq] at hlen
          have hend : endValue [(key, value)] level = .empty := by
            unfold endValue
            simp [hnotlevel]
          rw [hend]
          have hempty : ByteArray.empty.size = 0 := rfl
          rw [hempty]
          simp [readChildWith]
          simp only [Except.map, Except.mapError]
          rfl
      | extension keySegment subnode child hsegment hcommon hchild hsubnode =>
        cases keySegment with
        | nil => cases hsegment rfl
        | cons nibble rest =>
          cases obj with
          | nil =>
            change (Except.ok none : Except RlpError (Option InternalNode)) = .ok _ at hparent
            cases hparent
          | cons first tail =>
            cases tail with
            | nil =>
              change (Except.ok (some (.leaf (first.1.drop level) first.2)) :
                Except RlpError (Option InternalNode)) = .ok _ at hparent
              cases hparent
            | cons second tail =>
              have hparentExt : patricialize hash (first :: second :: tail) level =
                  .ok (some (.extension (nibble :: rest) subnode)) := hparent
              have hshift := patricialize_shift_extension hash honest hparentExt
              have hpaths := paths_of_segment hcommon
              obtain ⟨hsuball, hsubempty, hend⟩ := shared_nibble_subs hpaths
              cases rest with
              | nil =>
                obtain ⟨subnodes, value, hbuild, hencode⟩ := hshift.2 rfl
                have hchildrenNibble : children nibble =
                    some (.branch subnodes value) := by
                  have hc := hchildren nibble
                  rw [hsuball] at hc
                  rw [hbuild] at hc
                  exact (Except.ok.inj hc).symm
                have hvector := children_single hash hchildren hchildrenNibble
                  hsubempty
                rw [hvector, hend]
                rw [normalize_single_branch hash nodes nibble subnodes value _ hencode]
                simp only [Except.map, Except.mapError]
                simp
              | cons restTail tailTail =>
                have hbuild := hshift.1 (by simp)
                have hchildrenNibble : children nibble =
                    some (.extension (restTail :: tailTail) subnode) := by
                  have hc := hchildren nibble
                  rw [hsuball] at hc
                  rw [hbuild] at hc
                  exact (Except.ok.inj hc).symm
                have hvector := children_single hash hchildren hchildrenNibble
                  hsubempty
                rw [hvector, hend]
                rw [normalize_single_extension hash nodes nibble (restTail :: tailTail) subnode]
                simp only [Except.map, Except.mapError]
                simp
      | branch subnodes hchildren' value hvalue =>
        have hparent' : patricialize hash obj level =
            .ok (some (.branch subnodes value)) := hparent
        have hencode : ∀ i, encodeInternalNode hash (children i) =
            .ok subnodes[i] := by
          intro i
          obtain ⟨child, hbuild, hitem⟩ := hchildren' i
          have hbuild' : patricialize hash (sub obj level i) (level + 1) =
              .ok child := by
            simpa [sub] using hbuild
          have hgiven := hchildren i
          rw [hbuild'] at hgiven
          have hsame : child = children i := Except.ok.inj hgiven
          simpa [hsame] using hitem
        have hencodeChildren :=
          encodeChildren_of_patricialize_children hash children subnodes hencode
        have hoccupied_ne_nil :=
          (occupied_of_sub hash hchildren).1 (branch_child_exists hash honest hparent')
        have hoccupied_not_single : value.size = 0 → ∀ i,
            (List.finRange 16).filter (fun j =>
              (Vector.ofFn fun j => (children j).map Child.node)[j].isSome) ≠ [i] := by
          intro hempty
          obtain ⟨j, k, hjk, hsubj, hsubk⟩ := branch_two_subs hash honest hparent' hvalue hempty
          exact (occupied_of_sub hash hchildren).2 j k hjk hsubj hsubk
        simp only [Except.map, Except.mapError]
        unfold normalize normalizeWith
        cases hoccupied : (List.finRange 16).filter (fun i =>
          (Vector.ofFn fun i => (children i).map Child.node)[i].isSome) with
        | nil =>
          exact (hoccupied_ne_nil hoccupied).elim
        | cons i rest =>
          cases rest with
          | nil =>
            by_cases hvalueSize : value.size = 0
            · exact (hoccupied_not_single hvalueSize i (by
                exact hoccupied)).elim
            · unfold endValue
              rw [← hvalue]
              dsimp only
              rw [hencodeChildren]
              rw [ite_eq_left hvalueSize]
              rfl
          | cons j restTail =>
            unfold endValue
            rw [← hvalue]
            simp
            rw [hencodeChildren]
            simp [Functor.map, Except.map]
  · rintro ⟨i, err, herr⟩
    have hmap : ∃ mapError,
        mapMVector (fun i => (patricialize hash (sub obj level i) (level + 1)).bind
          (encodeInternalNode hash)) (List.finRange 16) = .error mapError := by
      cases hresult : mapMVector (fun i =>
          (patricialize hash (sub obj level i) (level + 1)).bind (encodeInternalNode hash))
          (List.finRange 16) with
      | error mapError => exact ⟨mapError, rfl⟩
      | ok values =>
        have hvalue := mapMVector_ok _ hresult i.val (by simp)
        simp only [List.getElem_finRange, Fin.cast_mk, Fin.eta] at hvalue
        rw [herr] at hvalue
        cases hvalue
    obtain ⟨mapError, hmap⟩ := hmap
    cases hparent : patricialize hash obj level with
    | error parentError =>
      refine ⟨mapError, hmap, ?_⟩
      have hparentStep := hparent
      rw [patricialize_eq_step] at hparentStep
      have heq : parentError = mapError := by
        cases obj with
        | nil =>
          have hbuild := herr
          change patricialize hash [] (level + 1) = .error err at hbuild
          have hnil : patricialize hash [] (level + 1) = .ok none := by
            exact patricialize_nil hash _
          rw [hnil] at hbuild
          cases hbuild
        | cons first tail =>
          cases tail with
          | nil =>
            have hbuild := herr
            have hsingle : patricialize hash [first] (level + 1) =
                .ok (some (.leaf (first.1.drop (level + 1)) first.2)) := by
              rw [patricialize_eq, patricializeAux_add_one, patricializeStep_singleton]
            by_cases hget : first.1[level]? = some i
            · simp [sub, hget] at hbuild
              rw [hsingle] at hbuild
              cases hbuild
            · simp [sub, hget] at hbuild
              change patricialize hash [] (level + 1) = .error err at hbuild
              have hnil : patricialize hash [] (level + 1) = .ok none := by
                exact patricialize_nil hash _
              rw [hnil] at hbuild
              cases hbuild
          | cons second tail =>
            simp only [patricializeStep_cons_cons] at hparentStep
            generalize hp : (first :: second :: tail).foldl (fun length (key, _) =>
                min length (commonPrefixLength (first.1.drop level) (key.drop level)))
                (first.1.drop level).length = p at hparentStep
            split at hparentStep
            · rename_i hpositive
              obtain ⟨nibble, hpaths, hsuball, hfold''⟩ := positive_run_paths hp hpositive
              have hfirst := hpaths first (by simp)
              have hsubempty := (shared_nibble_subs hpaths).2.1
              have hi : i = nibble := by
                by_cases hne : i = nibble
                · exact hne
                · exfalso
                  have hsub := hsubempty i hne
                  have herr' := herr
                  rw [hsub] at herr'
                  have hnil : patricialize hash [] (level + 1) = .ok none := by
                    exact patricialize_nil hash _
                  rw [hnil] at herr'
                  cases herr'
              subst i
              rw [hsuball] at herr
              have hchildBind := herr
              have herrBind :
                  (patricialize hash (sub (first :: second :: tail) level nibble)
                    (level + 1)).bind (encodeInternalNode hash) = .error err := by
                rw [hsuball, herr]
                rfl
              have hmapError :
                  mapMVector (fun j =>
                    (patricialize hash (sub (first :: second :: tail) level j) (level + 1)).bind
                      (encodeInternalNode hash)) (List.finRange 16) = .error err := by
                apply mapMVector_error_of_mem (i := nibble)
                · simp
                · exact herrBind
                · intro j hj hji
                  refine ⟨.bytes .empty, ?_⟩
                  have hnil : patricialize hash [] (level + 1) = .ok none := by
                    exact patricialize_nil hash _
                  rw [hsubempty j hji, hnil]
                  rfl
              have hmapEq : mapError = err := by
                exact (Except.error.inj (hmapError.symm.trans hmap)).symm
              cases p with
              | zero => omega
              | succ q =>
                have hqrun :
                    (first :: second :: tail).foldl (fun length entry =>
                      min length (commonPrefixLength (first.1.drop (level + 1))
                        (entry.1.drop (level + 1))))
                      (first.1.drop (level + 1)).length = q := by
                  omega
                have hchildErr := herr
                rw [patricialize_eq_step] at hchildErr
                simp only [patricializeStep_cons_cons] at hchildErr
                rw [hqrun] at hchildErr
                split at hchildErr
                · cases hdeep : patricialize hash (first :: second :: tail) (level + 1 + q) with
                  | error deepError =>
                    have hlevel : level + (q + 1) = level + 1 + q := by omega
                    rw [hlevel] at hparentStep
                    rw [hdeep] at hchildErr hparentStep
                    simp only [Bind.bind, Except.bind] at hchildErr hparentStep
                    have hchildEq : deepError = err := Except.error.inj hchildErr
                    have hparentEq : deepError = parentError := Except.error.inj hparentStep
                    exact hparentEq.symm.trans (hchildEq.trans hmapEq.symm)
                  | ok childNode =>
                    cases hencode : encodeInternalNode hash childNode with
                    | error encodeError =>
                      have hlevel : level + (q + 1) = level + 1 + q := by omega
                      rw [hlevel] at hparentStep
                      rw [hdeep] at hchildErr hparentStep
                      simp only [Bind.bind, Except.bind] at hchildErr hparentStep
                      rw [hencode] at hchildErr hparentStep
                      have hchildEq : encodeError = err := Except.error.inj hchildErr
                      have hparentEq : encodeError = parentError := Except.error.inj hparentStep
                      exact hparentEq.symm.trans (hchildEq.trans hmapEq.symm)
                    | ok encoded =>
                      rw [hdeep] at hchildErr
                      simp only [Bind.bind, Except.bind, pure, Except.pure] at hchildErr
                      rw [hencode] at hchildErr
                      cases hchildErr
                · have hqzero : q = 0 := by omega
                  have hparentBind := hparentStep
                  rw [show level + Nat.succ q = level + 1 by omega, hchildBind] at hparentBind
                  simp only [Bind.bind, Except.bind] at hparentBind
                  have hparentEq : err = parentError := Except.error.inj hparentBind
                  exact hparentEq.symm.trans hmapEq.symm
            · let f : Nibble → Except RlpError Item := fun i =>
                (patricialize hash (sub (first :: second :: tail) level i) (level + 1)).bind
                  (encodeInternalNode hash)
              cases hresult : mapMVector (fun nibble => do
                  let child' ← patricialize hash
                    ((first :: second :: tail).filter fun (key, _) => key[level]? = some nibble)
                    (level + 1)
                  encodeInternalNode hash child') (List.finRange 16) with
              | error e =>
                rw [hresult] at hparentStep
                simp only [Bind.bind, Except.bind] at hparentStep
                have hparentMap : e = parentError := Except.error.inj hparentStep
                have hmap' : mapMVector f (List.finRange 16) = .error mapError := by
                  simpa [f, sub, Bind.bind, Except.bind] using hmap
                have hresult' : mapMVector f (List.finRange 16) = .error e := by
                  simpa [f, sub, Bind.bind, Except.bind] using hresult
                have herrors : e = mapError := Except.error.inj (hresult'.symm.trans hmap')
                exact hparentMap.symm.trans herrors
              | ok values =>
                rw [hresult] at hparentStep
                simp only [Bind.bind, Except.bind] at hparentStep
                cases hparentStep
      rw [heq]
      rfl
    | ok parentNode =>
      have hfalse : False := by
        cases parentNode with
        | none =>
          have hbuilt := built_of_patricialize hash hparent
          cases hbuilt with
          | none hobj =>
            have hbuild : patricialize hash (sub obj level i) (level + 1) = .ok none := by
              rw [hobj]
              have hsub : sub [] level i = [] := by simp [sub]
              rw [hsub]
              exact patricialize_nil hash _
            rw [hbuild] at herr
            cases herr
        | some parentNode =>
          obtain ⟨cs, hview, hcs⟩ := branchView_of_patricialize hash honest hparent
          have hsub := hcs i
          by_cases hsubnil : sub obj level i = []
          · have hbuild : patricialize hash (sub obj level i) (level + 1) = .ok none := by
              rw [hsubnil]
              exact patricialize_nil hash _
            rw [hbuild] at herr
            cases herr
          · have hcsSome : ∃ child, cs[i] = some child := by
              cases hchild : cs[i] with
              | none => exact (hsubnil (hsub.1.mp hchild)).elim
              | some child => exact ⟨child, rfl⟩
            obtain ⟨child, hchild⟩ := hcsSome
            obtain ⟨n, hbuild, _, _⟩ := (hcs i).2 child hchild
            rw [hbuild] at herr
            cases herr
      exact hfalse.elim

/-- The empty map and the normalization of sixteen absent children both give no node. -/
theorem patricialize_nil_and_normalize_empty (hash : ByteArray → Hash32) (level : Nat)
    (nodes : List (Hash32 × ByteArray)) :
    patricialize hash [] level = .ok none ∧
      normalize hash nodes (Vector.replicate 16 none) .empty = .ok none := by
  constructor
  · change (Except.ok none : Except RlpError (Option InternalNode)) = .ok none
    rfl
  · unfold normalize normalizeWith
    have hoccupied :
        (List.finRange 16).filter
        (fun nibble =>
          (Vector.replicate 16 none : Vector (Option Child) 16)[nibble].isSome) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro nibble hmem
      simp
    rw [hoccupied]
    rfl

end EthLib.Execution.Trie
