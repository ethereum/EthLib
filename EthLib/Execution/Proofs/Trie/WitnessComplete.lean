module

public import EthLib.Execution.Proofs.Trie.WitnessBinding
public import Mathlib.Data.List.Infix

/-!
# Completeness of updates from a trie witness
-/

@[expose] public section

namespace EthLib.Execution.Trie

open EthLib.Base
open EthLib.Serialization.Rlp

/-- The entries below a prefix, including a key that ends at the prefix. -/
def witnessSubmap (obj : List (List Nibble × ByteArray)) (pre : List Nibble) :
    List (List Nibble × ByteArray) :=
  obj.filter fun entry => pre.isPrefixOf entry.1

/-- Two paths branch at a prefix if their next nibbles differ or only one ends there. -/
def witnessBranchAt (obj : List (List Nibble × ByteArray)) (pre : List Nibble) : Bool :=
  match witnessSubmap obj pre with
  | [] => false
  | first :: rest => rest.any fun entry => entry.1[pre.length]? != first.1[pre.length]?

/-- The proof nodes of written keys and the hashed children of branches lost after the writes. -/
def updateWitness (hash : ByteArray → Hash32) (trie : Trie)
    (writes : List (ByteArray × ByteArray)) : List ByteArray :=
  match prepareProof hash trie with
  | .error _ => []
  | .ok prepared =>
    let obj := witnessPathEntries hash trie.secured trie.data
    let after := witnessPathEntries hash trie.secured (setPairs (trie.data ++ writes))
    let paths := writes.flatMap fun (key, _) => (prepared.proof hash key).toOption.toList.flatten
    let prefixes := (obj.flatMap fun entry => entry.1.inits).eraseDups
    let collapsed := prefixes.filter fun pre =>
      witnessBranchAt obj pre && !witnessBranchAt after pre
    let siblings := collapsed.flatMap fun pre =>
      (List.finRange 16).filterMap fun i => do
        let child ← (patricialize hash (sub (witnessSubmap obj pre) pre.length i)
          (pre.length + 1)).toOption
        let node ← child
        let encoded ← (encode (unencoded (some node))).toOption
        guard (32 ≤ encoded.size)
        return encoded
    ((paths ++ siblings).filter (· != ⟨#[0x80]⟩)).eraseDups

/-- Paths that branch at their common prefix give a branch node. -/
private theorem branch_node_of_witnessBranchAt
    (hash : ByteArray → Hash32) {obj : List (List Nibble × ByteArray)}
    {level : Nat} {node : Option InternalNode} {pre : List Nibble}
    (hlevel : pre.length = level)
    (hnode : patricialize hash obj level = .ok node)
    (hprefix : ∀ entry ∈ obj, pre <+: entry.1)
    (hbranch : witnessBranchAt obj pre = true) :
    ∃ refs value, node = some (.branch refs value) := by
  have hbuilt := built_of_patricialize hash hnode
  cases hbuilt with
  | none hobj =>
    subst obj
    unfold witnessBranchAt at hbranch
    simp [witnessSubmap] at hbranch
  | leaf key value hobj =>
    subst obj
    by_cases hp : pre.isPrefixOf key <;>
      simp [witnessBranchAt, witnessSubmap, hp] at hbranch
  | extension segment subnode child hsegment hcommon hchild hsubnode =>
    cases segment with
    | nil => exact (hsegment rfl).elim
    | cons firstSegment restSegment =>
      have hsubmap : witnessSubmap obj pre = obj := by
        unfold witnessSubmap
        rw [List.filter_eq_self.mpr]
        intro entry hmem
        exact List.isPrefixOf_iff_prefix.mpr (hprefix entry hmem)
      unfold witnessBranchAt at hbranch
      rw [hsubmap] at hbranch
      cases hobj : obj with
      | nil => simp [hobj] at hbranch
      | cons first rest =>
        rw [hobj] at hbranch
        obtain ⟨other, hother, hdiff⟩ := List.any_eq_true.mp hbranch
        have hnext : ∀ entry ∈ first :: rest,
            entry.1[pre.length]? = some firstSegment := by
          intro entry hmem
          have htake := hcommon entry (by simpa [hobj] using hmem)
          have hget := congrArg (fun path : List Nibble => path[0]?) htake
          simpa [hlevel] using hget
        have hsame := hnext first (by simp)
        have hotherSame := hnext other (by simp [hother])
        rw [hsame, hotherSame] at hdiff
        simp at hdiff
  | branch refs hchildren value hvalue => exact ⟨refs, value, rfl⟩

/-- Paths below a prefix do not branch exactly when their next optional nibbles agree. -/
private theorem not_witnessBranchAt_iff (obj : List (List Nibble × ByteArray))
    (pre : List Nibble) :
    (witnessBranchAt obj pre = false) ↔
      ∀ a ∈ witnessSubmap obj pre, ∀ b ∈ witnessSubmap obj pre,
        a.1[pre.length]? = b.1[pre.length]? := by
  cases h : witnessSubmap obj pre with
  | nil => simp [witnessBranchAt, h]
  | cons first rest =>
    constructor
    · intro hnot a ha b hb
      have hnot' : witnessBranchAt obj pre = false := hnot
      rw [witnessBranchAt, h] at hnot'
      have hfirst' : ∀ x ∈ rest,
          x.1[pre.length]? = first.1[pre.length]? := by
        intro x hx
        have hfalse := (List.any_eq_false.mp hnot') x hx
        have hfalse' : (x.1[pre.length]? != first.1[pre.length]?) = false :=
          Bool.eq_false_iff.mpr hfalse
        simpa using hfalse'
      have ha' := List.mem_cons.mp (by simpa [h] using ha)
      have hb' := List.mem_cons.mp (by simpa [h] using hb)
      cases ha' with
      | inl ha =>
        cases hb' with
        | inl hb => simp [ha, hb]
        | inr hb =>
          simpa [ha] using (hfirst' b hb).symm
      | inr ha =>
        cases hb' with
        | inl hb =>
          simpa [hb] using hfirst' a ha
        | inr hb =>
          exact (hfirst' a ha).trans (hfirst' b hb).symm
    · intro hnot
      have hfirst' : ∀ x ∈ rest,
          x.1[pre.length]? = first.1[pre.length]? := by
        intro x hx
        exact (hnot first (by simp) x (by simp [hx])).symm
      have hfalse : rest.any (fun entry =>
          entry.1[pre.length]? != first.1[pre.length]?) = false := by
        apply List.any_eq_false.mpr
        intro x hx
        simp [hfirst' x hx]
      rw [witnessBranchAt, h]
      exact hfalse

/-- A prefix where paths diverge gives a branch in the trie built from its submap. -/
private theorem branch_at_of_patricialize (hash : ByteArray → Hash32) :
    (fuel : Nat) → ∀ {obj : List (List Nibble × ByteArray)} {level : Nat}
      {pre : List Nibble} {node : Option InternalNode},
      level ≤ pre.length →
      (∀ x ∈ obj, pre.take level <+: x.1) →
      (∃ entry ∈ obj, pre <+: entry.1) →
      witnessBranchAt obj pre = true →
      patricialize hash obj level = .ok node →
      pre.length - level < fuel →
      ∃ refs value,
        patricialize hash (witnessSubmap obj pre) pre.length =
          .ok (some (.branch refs value)) := by
  intro fuel
  induction fuel with
  | zero =>
    intro obj level pre node hlevel hprefix hsome hbranch hnode hfuel
    omega
  | succ fuel ih =>
    intro obj level pre node hlevel hprefix hsome hbranch hnode hfuel
    have hbuilt := built_of_patricialize hash hnode
    cases hbuilt with
    | none hobj =>
      subst obj
      simp at hsome
    | leaf key value hobj =>
      subst obj
      by_cases hp : pre.isPrefixOf key <;>
        simp [witnessBranchAt, witnessSubmap, hp] at hbranch
    | extension segment subnode child hsegment hcommon hchild hsubnode =>
      cases segment with
      | nil => exact (hsegment rfl).elim
      | cons first rest =>
        by_cases hlong : level + (first :: rest).length ≤ pre.length
        · have hsome' := hsome
          obtain ⟨entry, hentry, hentryPrefix⟩ := hsome
          have hpreDrop : pre.drop level <+: entry.1.drop level := by
            obtain ⟨tail, htail⟩ := hentryPrefix
            rw [← htail, List.drop_append]
            exact ⟨_, rfl⟩
          have hsegLe : (first :: rest).length ≤ (pre.drop level).length := by
            simp only [List.length_drop]
            omega
          have htakeSeg : (entry.1.drop level).take (first :: rest).length =
              (pre.drop level).take (first :: rest).length := by
            obtain ⟨tail, htail⟩ := hpreDrop
            rw [← htail, List.take_append]
            rw [Nat.sub_eq_zero_of_le hsegLe]
            simp
          have hsegPrefix : first :: rest <+: pre.drop level := by
            apply List.prefix_iff_eq_take.mpr
            calc
              first :: rest = (entry.1.drop level).take (first :: rest).length :=
                (hcommon entry hentry).symm
              _ = (pre.drop level).take (first :: rest).length := htakeSeg
          have hpreTake : pre.take (level + (first :: rest).length) =
              pre.take level ++ (first :: rest) := by
            rw [List.take_add, ← List.prefix_iff_eq_take.mp hsegPrefix]
          have hprefix' : ∀ x ∈ obj,
              pre.take (level + (first :: rest).length) <+: x.1 := by
            intro x hx
            have hsegX : first :: rest <+: x.1.drop level := by
              rw [← hcommon x hx]
              exact List.take_prefix _ _
            obtain ⟨tail, htail⟩ := hsegX
            have htakeLen : (pre.take level).length = level := by
              simp only [List.length_take, Nat.min_eq_left hlevel]
            have hdropEq : x.1 = pre.take level ++ x.1.drop level := by
              have h := List.prefix_iff_eq_append.mp (hprefix x hx)
              rw [htakeLen] at h
              exact h.symm
            refine ⟨tail, ?_⟩
            calc
              pre.take (level + (first :: rest).length) ++ tail =
                  (pre.take level ++ (first :: rest)) ++ tail := by rw [hpreTake]
              _ = pre.take level ++ (first :: rest ++ tail) := by
                simp [List.append_assoc]
              _ = pre.take level ++ x.1.drop level := by rw [htail]
              _ = x.1 := hdropEq.symm
          have hdiff : pre.length - (level + (first :: rest).length) =
              (pre.length - level) - (first :: rest).length := by
            simp [Nat.sub_sub]
          have hnewFuel : pre.length - (level + (first :: rest).length) < fuel := by
            rw [hdiff]
            have hdropLen : (pre.drop level).length = pre.length - level := by
              simp [List.length_drop]
            have hsegLeDiff : (first :: rest).length ≤ pre.length - level := by
              rw [← hdropLen]
              exact hsegLe
            have hold : pre.length - level ≤ fuel := by omega
            have hsegPos : 0 < (first :: rest).length := by simp
            have hdiffPos : 0 < pre.length - level := by omega
            have hstrict : (pre.length - level) - (first :: rest).length <
                pre.length - level := Nat.sub_lt hdiffPos hsegPos
            omega
          exact ih (obj := obj) (level := level + (first :: rest).length)
            (pre := pre) (node := child) (by omega) hprefix' hsome' hbranch hchild hnewFuel
        · have hk : pre.length - level < (first :: rest).length := by omega
          have hsegDrop : ∃ next tail,
              (first :: rest).drop (pre.length - level) = next :: tail := by
            cases hdrop : (first :: rest).drop (pre.length - level) with
            | nil =>
              have hle : (first :: rest).length ≤ pre.length - level :=
                List.drop_eq_nil_iff.mp hdrop
              omega
            | cons next tail => exact ⟨next, tail, rfl⟩
          obtain ⟨next, segmentTail, hsegDrop⟩ := hsegDrop
          have hnext : ∀ x ∈ obj, x.1[pre.length]? = some next := by
            intro x hx
            have hfullX : x.1.drop level =
                (first :: rest) ++ x.1.drop (level + (first :: rest).length) := by
              rw [← List.take_append_drop (first :: rest).length (x.1.drop level)]
              rw [hcommon x hx, List.drop_drop]
            have hpreLevel : pre.length = level + (pre.length - level) := by omega
            have htailDrop : segmentTail =
                (first :: rest).drop ((pre.length - level) + 1) := by
              rw [← List.drop_drop, hsegDrop]
              rfl
            have hk1 : pre.length - level + 1 ≤ (first :: rest).length := by omega
            have hpost : x.1.drop (pre.length + 1) =
                (first :: rest).drop ((pre.length - level) + 1) ++
                  x.1.drop (level + (first :: rest).length) := by
              calc
                x.1.drop (pre.length + 1) =
                    x.1.drop (level + ((pre.length - level) + 1)) := by
                  have heq : pre.length + 1 = level + ((pre.length - level) + 1) := by omega
                  rw [heq]
                _ = (x.1.drop level).drop ((pre.length - level) + 1) := by
                  simp [List.drop_drop, Nat.add_comm]
                _ = ((first :: rest) ++
                    x.1.drop (level + (first :: rest).length)).drop
                      ((pre.length - level) + 1) := by rw [hfullX]
                _ = (first :: rest).drop ((pre.length - level) + 1) ++
                    x.1.drop (level + (first :: rest).length) := by
                  rw [List.drop_append, Nat.sub_eq_zero_of_le hk1]
                  simp
            have hdropX : x.1.drop pre.length =
                next :: x.1.drop (pre.length + 1) := by
              calc
                x.1.drop pre.length =
                    (x.1.drop level).drop (pre.length - level) := by
                  rw [hpreLevel]
                  simp [List.drop_drop]
                _ = ((first :: rest) ++
                    x.1.drop (level + (first :: rest).length)).drop
                      (pre.length - level) := by rw [hfullX]
                _ = (first :: rest).drop (pre.length - level) ++
                    x.1.drop (level + (first :: rest).length) := by
                  rw [List.drop_append, Nat.sub_eq_zero_of_le (Nat.le_of_lt hk)]
                  simp
                _ = next :: (segmentTail ++
                    x.1.drop (level + (first :: rest).length)) := by
                  rw [hsegDrop]
                  rfl
                _ = next :: x.1.drop (pre.length + 1) := by
                  rw [hpost, htailDrop]
            have hltX : pre.length < x.1.length := by
              by_contra hnot
              have hnil : x.1.drop pre.length = [] := by
                apply List.drop_eq_nil_iff.mpr
                omega
              rw [hnil] at hdropX
              simp at hdropX
            apply List.getElem?_eq_some_iff.mpr
            refine ⟨hltX, ?_⟩
            have hdropGet := (List.drop_eq_getElem_cons hltX).symm
            rw [hdropX] at hdropGet
            exact (List.cons.inj hdropGet).1
          unfold witnessBranchAt at hbranch
          cases hobj : witnessSubmap obj pre with
          | nil =>
            rw [hobj] at hbranch
            simp at hbranch
          | cons firstObj restObj =>
            rw [hobj] at hbranch
            obtain ⟨other, hother, hdiff⟩ := List.any_eq_true.mp hbranch
            have hfirstSub : firstObj ∈ witnessSubmap obj pre := by
              rw [hobj]
              simp
            have hotherSub : other ∈ witnessSubmap obj pre := by
              rw [hobj]
              simp [hother]
            have hfirstMem : firstObj ∈ obj := by
              exact (List.mem_filter.mp hfirstSub).1
            have hotherMem : other ∈ obj := by
              exact (List.mem_filter.mp hotherSub).1
            have hfirst := hnext firstObj hfirstMem
            have hother' := hnext other hotherMem
            have heq : firstObj.1[pre.length]? = other.1[pre.length]? :=
              hfirst.trans hother'.symm
            simp [heq] at hdiff
    | branch refs hchildren value hvalue =>
      by_cases hEq : pre.length = level
      · have hprefixAt : ∀ x ∈ obj, pre <+: x.1 := by
          intro x hx
          have hp := hprefix x hx
          have htake : pre.take level = pre := by
            rw [← hEq]
            simp
          rw [htake] at hp
          exact hp
        have hsub : witnessSubmap obj pre = obj := by
          unfold witnessSubmap
          rw [List.filter_eq_self.mpr]
          intro x hx
          exact List.isPrefixOf_iff_prefix.mpr (hprefixAt x hx)
        obtain ⟨refs, value, hbranchNode⟩ :=
          branch_node_of_witnessBranchAt hash hEq hnode hprefixAt hbranch
        have hpat : patricialize hash obj level =
            .ok (some (.branch refs value)) := by
          exact hnode.trans (congrArg (fun n =>
            (.ok n : Except RlpError (Option InternalNode))) hbranchNode)
        refine ⟨refs, value, ?_⟩
        simpa [hsub, hEq] using hpat
      · have hlevelLt : level < pre.length := by omega
        have hpreDropNe : pre.drop level ≠ [] := by
          intro hdrop
          have hle := List.drop_eq_nil_iff.mp hdrop
          omega
        obtain ⟨nibble, rest, hpreDrop⟩ :
            ∃ nibble rest, pre.drop level = nibble :: rest := by
          cases hdrop : pre.drop level with
          | nil => exact (hpreDropNe hdrop).elim
          | cons nibble rest => exact ⟨nibble, rest, rfl⟩
        have hpreGet : pre[level]? = some nibble := by
          apply List.getElem?_eq_some_iff.mpr
          refine ⟨hlevelLt, ?_⟩
          have hdropGet := List.drop_eq_getElem_cons hlevelLt
          rw [hpreDrop] at hdropGet
          exact (List.cons.inj hdropGet).1.symm
        obtain ⟨entry, hentry, hentryPrefix⟩ := hsome
        have hentryGet : entry.1[level]? = some nibble := by
          obtain ⟨tail, htail⟩ := hentryPrefix
          have hgetEq := congrArg (fun path : List Nibble => path[level]?) htail
          have hgetPre : (pre ++ tail)[level]? = pre[level]? :=
            List.getElem?_append_left hlevelLt
          rw [hgetPre] at hgetEq
          exact hgetEq.symm.trans hpreGet
        have hprefix' : ∀ x ∈ obj.filter
            (fun entry => decide (entry.1[level]? = some nibble)),
            pre.take (level + 1) <+: x.1 := by
          intro x hx
          have hx' := List.mem_filter.mp hx
          have hget := hx'.2
          have hdropX : x.1.drop level = nibble :: x.1.drop (level + 1) := by
            obtain ⟨hlt, hval⟩ := List.getElem?_eq_some_iff.mp (by simpa using hget)
            rw [List.drop_eq_getElem_cons hlt, hval]
          have htakeLen : (pre.take level).length = level := by
            simp only [List.length_take, Nat.min_eq_left hlevelLt.le]
          have hdropEq : x.1 = pre.take level ++ x.1.drop level := by
            have h := List.prefix_iff_eq_append.mp (hprefix x hx'.1)
            rw [htakeLen] at h
            exact h.symm
          refine ⟨x.1.drop (level + 1), ?_⟩
          have hpreTake : pre.take (level + 1) = pre.take level ++ [nibble] := by
            rw [List.take_add, hpreDrop]
            rfl
          rw [hpreTake]
          calc
            (pre.take level ++ [nibble]) ++ x.1.drop (level + 1) =
                pre.take level ++ (nibble :: x.1.drop (level + 1)) := by
              simp [List.append_assoc]
            _ = pre.take level ++ x.1.drop level := by rw [hdropX]
            _ = x.1 := hdropEq.symm
        have hsub : witnessSubmap
            (obj.filter fun entry => decide (entry.1[level]? = some nibble)) pre =
            witnessSubmap obj pre := by
          unfold witnessSubmap
          rw [List.filter_filter]
          apply List.filter_congr
          intro x hx
          by_cases hp : pre.isPrefixOf x.1 = true
          · have hpx := List.isPrefixOf_iff_prefix.mp hp
            obtain ⟨tail, htail⟩ := hpx
            have hgetEq := congrArg (fun path : List Nibble => path[level]?) htail
            have hgetPre : (pre ++ tail)[level]? = pre[level]? :=
              List.getElem?_append_left hlevelLt
            have hxGet : x.1[level]? = some nibble := by
              rw [hgetPre] at hgetEq
              exact hgetEq.symm.trans hpreGet
            simp [hp, hxGet]
          · simp [hp]
        have hbranch' : witnessBranchAt
            (obj.filter fun entry => decide (entry.1[level]? = some nibble)) pre = true := by
          unfold witnessBranchAt
          rw [hsub]
          exact hbranch
        have hsome' : ∃ entry ∈ obj.filter
            (fun entry => decide (entry.1[level]? = some nibble)), pre <+: entry.1 := by
          exact ⟨entry, List.mem_filter.mpr ⟨hentry, by simp [hentryGet]⟩, hentryPrefix⟩
        obtain ⟨child, hchild, _⟩ := hchildren nibble
        have hdiff : pre.length - (level + 1) = (pre.length - level) - 1 := by
          simp [Nat.sub_sub]
        have hnewFuel : pre.length - (level + 1) < fuel := by
          rw [hdiff]
          have hold : pre.length - level ≤ fuel := by omega
          omega
        have hrec := ih (obj := obj.filter
          (fun entry => decide (entry.1[level]? = some nibble)))
          (level := level + 1) (pre := pre) (node := child)
          (by omega) hprefix' hsome' hbranch' hchild hnewFuel
        simpa [hsub] using hrec

/-- A successful root computation gives the prepared entries and their root node. -/
private theorem prepareProof_root_node (hash : ByteArray → Hash32)
    {trie : Trie} {r : Hash32} (hroot : root hash trie = .ok r) :
    ∃ prepared rootNode, prepareProof hash trie = .ok prepared ∧
      patricialize hash (witnessPathEntries hash trie.secured trie.data) 0 = .ok rootNode := by
  obtain ⟨rootNode, _, _, hnode, _, _, prepared, hprepare, -⟩ := prepareProof_of_root hash hroot
  exact ⟨prepared, rootNode, hprepare, hnode⟩

/-- Appending a nibble to a prefix selects the corresponding child submap. -/
private theorem witnessSubmap_succ_eq_sub
    {obj : List (List Nibble × ByteArray)} {pre : List Nibble} (i : Nibble) :
    witnessSubmap obj (pre ++ [i]) = sub (witnessSubmap obj pre) pre.length i := by
  exact (filter_branch obj pre i).symm

/-- Each prefix of an honest map selects an honest submap. -/
private theorem honest_witnessSubmap
    {obj : List (List Nibble × ByteArray)} (honest : Honest obj 0) :
    ∀ pre, Honest (witnessSubmap obj pre) pre.length := by
  intro pre
  induction pre using List.reverseRecOn with
  | nil => simpa [witnessSubmap] using honest
  | append_singleton pre i ih =>
    rw [witnessSubmap_succ_eq_sub]
    simpa only [sub, List.length_append, List.length_singleton] using ih.filter i

/-- If an honest map builds a trie, each prefix submap also builds a trie. -/
private theorem built_submap_of_built (hash : ByteArray → Hash32)
    {obj : List (List Nibble × ByteArray)} (honest : Honest obj 0)
    {rootNode : Option InternalNode} (hb : patricialize hash obj 0 = .ok rootNode)
    (pre : List Nibble) :
    ∃ n, patricialize hash (witnessSubmap obj pre) pre.length = .ok n := by
  induction pre using List.reverseRecOn with
  | nil => exact ⟨rootNode, by simpa [witnessSubmap] using hb⟩
  | append_singleton pre i ih =>
    obtain ⟨n, hn⟩ := ih
    rw [witnessSubmap_succ_eq_sub, List.length_append, List.length_singleton]
    have emp : ∀ l, patricialize hash [] l = .ok none := fun l => by
      rw [patricialize_nil]
    cases n with
    | none =>
      cases built_of_patricialize hash hn with
      | none hnil => simpa [hnil, sub] using Exists.intro none (emp (pre.length + 1))
    | some n =>
      obtain ⟨cs, _, hcs⟩ := branchView_of_patricialize hash (honest_witnessSubmap honest pre) hn
      cases hs : cs[i] with
      | none => exact ⟨none, by rw [(hcs i).1.mp hs]; exact emp _⟩
      | some c =>
        obtain ⟨n', hn', _, _⟩ := (hcs i).2 c hs
        exact ⟨some n', hn'⟩

/-- Coverage of all proofs below the root extends to proofs below any prefix. -/
private theorem proofBelow_witnessSubmap_mem_trieNodes
    (hash : ByteArray → Hash32) (trie : Trie)
    {obj : List (List Nibble × ByteArray)}
    (honest : Honest obj 0)
    {rootNode : Option InternalNode}
    (hrootNode : patricialize hash obj 0 = .ok rootNode)
    (hwhole : ∀ budget path below, proofBelow hash budget obj 0 path = .ok below →
      ∀ encoded ∈ below, encoded ∈ trieNodes hash trie)
    (pre : List Nibble) {budget : Nat} {path : List Nibble} {below : List ByteArray}
    (hsub : proofBelow hash budget (witnessSubmap obj pre) pre.length path = .ok below) :
    ∀ encoded ∈ below, encoded ∈ trieNodes hash trie := by
  induction pre using List.reverseRecOn generalizing budget path below with
  | nil =>
    apply hwhole budget path below
    simpa [witnessSubmap] using hsub
  | append_singleton pre i ih =>
    rw [witnessSubmap_succ_eq_sub] at hsub
    cases budget with
    | zero =>
      rw [proofBelow_zero] at hsub
      cases hsub
      simp
    | succ budget =>
      obtain ⟨parent, hpat⟩ := built_submap_of_built hash honest hrootNode pre
      apply proofBelow_sub_mem_trieNodes hash trie
        (honest_witnessSubmap honest pre) hpat (by
          intro budget' path' below' hbelow'
          exact ih hbelow') i (by simpa [List.length_append] using hsub)

/-- A branch node with a nonempty child has paths that branch at its prefix. -/
private theorem witnessBranchAt_of_branch_patricialize
    (hash : ByteArray → Hash32) {obj : List (List Nibble × ByteArray)}
    {pre : List Nibble} {refs : Vector Item 16} {value : ByteArray}
    (hnode : patricialize hash obj pre.length = .ok (some (.branch refs value)))
    (hprefix : ∀ entry ∈ obj, pre <+: entry.1)
    {i : Nibble} {child : InternalNode}
    (hchild : patricialize hash (sub (witnessSubmap obj pre) pre.length i)
        (pre.length + 1) = .ok (some child)) :
    witnessBranchAt obj pre = true := by
  have hchildMem : ∃ entry ∈ witnessSubmap obj pre,
      entry.1[pre.length]? = some i := by
    obtain ⟨entry, hentry⟩ := exists_mem_of_patricialize_some hchild
    refine ⟨entry, ?_, ?_⟩
    · exact (List.mem_filter.mp hentry).1
    · simpa using (List.mem_filter.mp hentry).2
  by_contra hnot
  have hfalse : witnessBranchAt obj pre = false := Bool.eq_false_iff.mpr hnot
  have hall := (not_witnessBranchAt_iff obj pre).mp hfalse
  obtain ⟨source, hsource, hsourceNext⟩ := hchildMem
  have hnext : ∀ entry ∈ obj, entry.1[pre.length]? = some i := by
    intro entry hentry
    have hentrySub : entry ∈ witnessSubmap obj pre := by
      exact List.mem_filter.mpr ⟨hentry,
        List.isPrefixOf_iff_prefix.mpr (hprefix entry hentry)⟩
    exact (hall entry hentrySub source hsource).trans hsourceNext
  have hobj : ∃ first second tail,
      obj = first :: second :: tail := by
    cases h : obj with
    | nil =>
      rw [h, patricialize_nil] at hnode
      cases hnode
    | cons first rest =>
      cases hrest : rest with
      | nil =>
        rw [h, hrest, patricialize_eq, patricializeAux_add_one,
          patricializeStep_singleton] at hnode
        cases hnode
      | cons second tail => exact ⟨first, second, tail, by simp⟩
  obtain ⟨first, second, tail, hobj⟩ := hobj
  have hpositive : ∀ entry ∈ first :: second :: tail,
      1 ≤ commonPrefixLength (first.1.drop pre.length) (entry.1.drop pre.length) := by
    intro entry hentry
    have hfirst := hnext first (by simp [hobj])
    have hentry' := hnext entry (by simpa [hobj] using hentry)
    obtain ⟨hfuel, hfirstGet⟩ := List.getElem?_eq_some_iff.mp hfirst
    obtain ⟨hentryFuel, hentryGet⟩ := List.getElem?_eq_some_iff.mp hentry'
    rw [List.drop_eq_getElem_cons hfuel, hfirstGet,
      List.drop_eq_getElem_cons hentryFuel, hentryGet]
    simp [commonPrefixLength]
  have hfirstLong : 1 ≤ (first.1.drop pre.length).length := by
    obtain ⟨hfuel, _⟩ := List.getElem?_eq_some_iff.mp
      (hnext first (by simp [hobj]))
    simp only [List.length_drop]
    omega
  have hle := (le_foldl_min_iff (fun entry : List Nibble × ByteArray =>
      commonPrefixLength (first.1.drop pre.length) (entry.1.drop pre.length)) _
      (first :: second :: tail) (first.1.drop pre.length).length).mpr
    ⟨hfirstLong, hpositive⟩
  rw [hobj] at hnode
  rw [patricialize_branch_run_zero hash hnode] at hle
  omega

set_option linter.unusedVariables false in
/-- Membership is exactly a written proof node or a hashed child of a lost pre-state branch. -/
theorem mem_updateWitness_iff (hash : ByteArray → Hash32) {trie : Trie} {r : Hash32}
    (writes : List (ByteArray × ByteArray)) (encoded : ByteArray)
    (hroot : root hash trie = .ok r) (hkeys : (trie.data.map Prod.fst).Nodup) :
      let before := witnessPathEntries hash trie.secured trie.data
      let after := witnessPathEntries hash trie.secured (setPairs (trie.data ++ writes))
      encoded ∈ updateWitness hash trie writes ↔ encoded ≠ ⟨#[0x80]⟩ ∧
        ((∃ entry ∈ writes, ∃ proof, getProof hash trie entry.1 = .ok proof ∧ encoded ∈ proof) ∨
         ∃ pre i refs value child,
           patricialize hash (witnessSubmap before pre) pre.length
             = .ok (some (.branch refs value)) ∧
           (∀ a ∈ witnessSubmap after pre, ∀ b ∈ witnessSubmap after pre,
             a.1[pre.length]? = b.1[pre.length]?) ∧
           patricialize hash (witnessSubmap before (pre ++ [i])) (pre.length + 1)
             = .ok (some child) ∧
           encode (unencoded (some child)) = .ok encoded ∧ 32 ≤ encoded.size) := by
    obtain ⟨prepared, rootNode, hprepare, hrootNode⟩ :=
      prepareProof_root_node hash hroot
    dsimp only
    simp only [updateWitness, hprepare, List.mem_eraseDups, List.mem_filter]
    have hpaths : encoded ∈ List.flatMap
        (fun x => (prepared.proof hash x.1).toOption.toList.flatten) writes ↔
        ∃ entry ∈ writes, ∃ proof, getProof hash trie entry.1 = .ok proof ∧
          encoded ∈ proof := by
      constructor
      · intro hmem
        obtain ⟨entry, hentry, hmem⟩ := List.mem_flatMap.mp hmem
        cases hproof : prepared.proof hash entry.1 with
        | error error => simp [hproof, Except.toOption, Option.toList] at hmem
        | ok proof =>
          refine ⟨entry, hentry, proof, ?_, ?_⟩
          · rw [getProof_of_prepareProof hprepare entry.1, hproof]
          · simpa [hproof, Except.toOption, Option.toList] using hmem
      · rintro ⟨entry, hentry, proof, hproof, hmem⟩
        apply List.mem_flatMap.mpr
        refine ⟨entry, hentry, ?_⟩
        have hproof' : prepared.proof hash entry.1 = .ok proof := by
          rw [← getProof_of_prepareProof hprepare entry.1]
          exact hproof
        simpa [hproof', Except.toOption, Option.toList] using hmem
    have hsiblings : encoded ∈ List.flatMap
        (fun pre => List.filterMap (fun i => do
          let child ← (patricialize hash (sub (witnessSubmap
              (witnessPathEntries hash trie.secured trie.data) pre) pre.length i)
            (pre.length + 1)).toOption
          let node ← child
          let encoded ← (encode (unencoded (some node))).toOption
          guard (32 ≤ encoded.size)
          return encoded) (List.finRange 16))
        (List.filter (fun pre => witnessBranchAt
            (witnessPathEntries hash trie.secured trie.data) pre &&
          !witnessBranchAt
            (witnessPathEntries hash trie.secured (setPairs (trie.data ++ writes))) pre)
          (List.flatMap (fun entry => entry.1.inits)
              (witnessPathEntries hash trie.secured trie.data)).eraseDups) ↔
        ∃ pre i refs value child,
          patricialize hash (witnessSubmap
              (witnessPathEntries hash trie.secured trie.data) pre) pre.length =
            .ok (some (.branch refs value)) ∧
          (∀ a ∈ witnessSubmap
              (witnessPathEntries hash trie.secured (setPairs (trie.data ++ writes))) pre,
            ∀ b ∈ witnessSubmap
              (witnessPathEntries hash trie.secured (setPairs (trie.data ++ writes))) pre,
            a.1[pre.length]? = b.1[pre.length]?) ∧
          patricialize hash (witnessSubmap
              (witnessPathEntries hash trie.secured trie.data) (pre ++ [i]))
              (pre.length + 1) = .ok (some child) ∧
          encode (unencoded (some child)) = .ok encoded ∧ 32 ≤ encoded.size := by
      constructor
      · intro hmem
        obtain ⟨pre, hpre, hmem⟩ := List.mem_flatMap.mp hmem
        have hpre' := List.mem_filter.mp hpre
        have hpreBool := hpre'.2
        simp only [Bool.and_eq_true] at hpreBool
        have hbefore : witnessBranchAt
            (witnessPathEntries hash trie.secured trie.data) pre = true := hpreBool.1
        have hafter : witnessBranchAt
            (witnessPathEntries hash trie.secured (setPairs (trie.data ++ writes)))
              pre = false := by
          simpa using hpreBool.2
        have hprefixMem := List.mem_eraseDups.mp hpre'.1
        obtain ⟨entry, hentry, hpreInits⟩ := List.mem_flatMap.mp hprefixMem
        have hprePrefix : pre <+: entry.1 := (List.mem_inits _ _).mp hpreInits
        have hparent := branch_at_of_patricialize hash (fuel := pre.length + 1)
          (obj :=
              (witnessPathEntries hash trie.secured trie.data)) (level := 0) (pre := pre) (node :=
                  rootNode)
          (by simp) (by simp) ⟨entry, hentry, hprePrefix⟩ hbefore hrootNode (by omega)
        obtain ⟨refs, value, hparent⟩ := hparent
        obtain ⟨i, hi, hfilter⟩ := List.mem_filterMap.mp hmem
        cases hchild : patricialize hash (sub (witnessSubmap
            (witnessPathEntries hash trie.secured trie.data) pre)
            pre.length i) (pre.length + 1) with
        | error error =>
          rw [hchild] at hfilter
          simp [Except.toOption] at hfilter
        | ok childOption =>
          cases childOption with
          | none =>
            rw [hchild] at hfilter
            simp [Except.toOption] at hfilter
          | some childNode =>
            rw [hchild] at hfilter
            simp [Except.toOption] at hfilter
            cases hencode : encode (unencoded (some childNode)) with
            | error error =>
              rw [hencode] at hfilter
              simp at hfilter
            | ok childEncoded =>
              rw [hencode] at hfilter
              have hsize : 32 ≤ childEncoded.size := by
                by_contra hnot
                simp [hnot] at hfilter
                cases hfilter
              have hencodedEq : childEncoded = encoded := by
                simpa [hsize] using hfilter
              have hsize' : 32 ≤ encoded.size := by simpa [hencodedEq] using hsize
              refine ⟨pre, i, refs, value, childNode, hparent, ?_, ?_, ?_, hsize'⟩
              · exact (not_witnessBranchAt_iff _ _).mp hafter
              · simpa [witnessSubmap_succ_eq_sub] using hchild
              · simpa [hencodedEq] using hencode
      · rintro ⟨pre, i, refs, value, child, hparent, hafter, hchild, hencode, hsize⟩
        have hsubpre : witnessSubmap (witnessSubmap
            (witnessPathEntries hash trie.secured trie.data) pre) pre =
            witnessSubmap (witnessPathEntries hash trie.secured trie.data) pre := by
          simp [witnessSubmap, List.filter_filter]
        have hsubsub : witnessSubmap (witnessSubmap
            (witnessPathEntries hash trie.secured trie.data) pre) (pre ++ [i]) =
            witnessSubmap (witnessPathEntries hash trie.secured trie.data) (pre ++ [i]) := by
          unfold witnessSubmap
          rw [List.filter_filter]
          apply List.filter_congr
          intro entry _
          by_cases hlong : (pre ++ [i]).isPrefixOf entry.1 = true
          · have hshort : pre.isPrefixOf entry.1 = true :=
              List.isPrefixOf_iff_prefix.mpr
                ((List.prefix_append pre [i]).trans
                  (List.isPrefixOf_iff_prefix.mp hlong))
            simp [hlong, hshort]
          · simp [hlong]
        have hbranch : witnessBranchAt
            (witnessPathEntries hash trie.secured trie.data) pre = true := by
          have hbranch' := witnessBranchAt_of_branch_patricialize hash
            (obj := witnessSubmap
                (witnessPathEntries hash trie.secured trie.data) pre) (pre := pre) hparent
            (by
              intro entry hentry
              exact List.isPrefixOf_iff_prefix.mp (List.mem_filter.mp hentry).2)
            (i := i) (child := child) (by
              rw [← witnessSubmap_succ_eq_sub, hsubsub]
              exact hchild)
          simpa [witnessBranchAt, hsubpre] using hbranch'
        have hafterBool : witnessBranchAt
            (witnessPathEntries hash trie.secured (setPairs (trie.data ++ writes))) pre = false :=
          (not_witnessBranchAt_iff _ _).mpr hafter
        obtain ⟨entry, hentry⟩ := exists_mem_of_patricialize_some hchild
        have hprePlus : pre ++ [i] <+: entry.1 :=
          List.isPrefixOf_iff_prefix.mp (List.mem_filter.mp hentry).2
        have hentryObj : entry ∈
            (witnessPathEntries hash trie.secured trie.data) := (List.mem_filter.mp hentry).1
        have hprePrefix : pre <+: entry.1 := by
          obtain ⟨tail, htail⟩ := hprePlus
          exact ⟨[i] ++ tail, by simp [← htail, List.append_assoc]⟩
        have hprefixMem : pre ∈
            (
                (witnessPathEntries hash trie.secured trie.data).flatMap (fun entry =>
                    entry.1.inits)).eraseDups :=
          List.mem_eraseDups.mpr (List.mem_flatMap.mpr
            ⟨entry, hentryObj, (List.mem_inits _ _).mpr hprePrefix⟩)
        have hcollapsed : pre ∈ List.filter (fun pre => witnessBranchAt
            (witnessPathEntries hash trie.secured trie.data) pre &&
            !witnessBranchAt
              (witnessPathEntries hash trie.secured (setPairs (trie.data ++ writes))) pre)
            (
                (witnessPathEntries hash trie.secured trie.data).flatMap (fun entry =>
                    entry.1.inits)).eraseDups := by
          apply List.mem_filter.mpr
          refine ⟨hprefixMem, ?_⟩
          simp [hbranch, hafterBool]
        have hfilter : encoded ∈ List.filterMap (fun i => do
            let child ← (patricialize hash (sub (witnessSubmap
                (witnessPathEntries hash trie.secured trie.data) pre)
              pre.length i) (pre.length + 1)).toOption
            let node ← child
            let encoded ← (encode (unencoded (some node))).toOption
            guard (32 ≤ encoded.size)
            return encoded) (List.finRange 16) := by
          apply List.mem_filterMap.mpr
          refine ⟨i, List.mem_finRange i, ?_⟩
          have hchild' : patricialize hash
              (sub (witnessSubmap
                  (witnessPathEntries hash trie.secured trie.data) pre) pre.length i) (pre.length +
                      1) =
              .ok (some child) := by
            rw [← witnessSubmap_succ_eq_sub]
            exact hchild
          simp [hchild', hencode, hsize, Except.toOption]
        apply List.mem_flatMap.mpr
        exact ⟨pre, hcollapsed, hfilter⟩
    simp only [List.mem_append]
    constructor
    · intro hmem
      have hne : encoded ≠ ⟨#[0x80]⟩ := by simpa using hmem.2
      refine ⟨hne, ?_⟩
      rcases hmem.1 with hpath | hsibling
      · exact Or.inl (hpaths.mp hpath)
      · exact Or.inr (hsiblings.mp hsibling)
    · intro hmem
      refine ⟨?_, ?_⟩
      · rcases hmem.2 with hpath | hsibling
        · exact Or.inl (hpaths.mpr hpath)
        · exact Or.inr (hsiblings.mpr hsibling)
      · rcases hmem.1 with hne
        simpa using hne
  
  /-- Every required encoding belongs to the pre-state trie. -/
  theorem updateWitness_subset_trieNodes (hash : ByteArray → Hash32) (trie : Trie)
      (writes : List (ByteArray × ByteArray)) :
      updateWitness hash trie writes ⊆ trieNodes hash trie := by
    intro encoded hencoded
    unfold updateWitness at hencoded
    cases hprepare : prepareProof hash trie with
    | error error => simp [hprepare] at hencoded
    | ok prepared =>
      simp only [hprepare] at hencoded
      simp only [List.mem_eraseDups, List.mem_filter] at hencoded
      have hroot := root_of_prepareProof hash hprepare
      obtain ⟨rootNode, encodedRoot, hdataPlain, hnodePlain, hencodePlain, -, hcanonical⟩ :=
        prepareProof_of_root hash hroot
      obtain ⟨obj, hobjData⟩ : ∃ obj, obj = trie.data.map fun entry =>
          (keyPath hash trie.secured entry.1, entry.2) := ⟨_, rfl⟩
      obtain ⟨prepared', hcanonical, hencodedRoot⟩ := hcanonical
      obtain rfl := Except.ok.inj (hprepare.symm.trans hcanonical)
      rw [← hobjData] at hdataPlain hnodePlain
      have hproofFromBelow : ∀ key path below,
          keyPath hash trie.secured key = path →
          proofBelow hash (path.length + 1) obj 0 path = .ok below →
          prepared.proof hash key = .ok (prepared.encodedRoot :: below) := by
        intro key path below hpath hbelow
        rw [← getProof_of_prepareProof hprepare key]
        rw [getProof_eq]
        simp only [hdataPlain, hnodePlain, hencodePlain, hpath, hbelow,
          Bind.bind, Except.bind, Except.mapError, pure, Except.pure]
        simp [hencodedRoot]
      have hproofContains : ∀ fuel, ∀ {obj : List (List Nibble × ByteArray)}
          {level : Nat} {pre path : List Nibble} {node : Option InternalNode}
          {entry : List Nibble × ByteArray} {below : List ByteArray}
          {child : InternalNode} {encoded : ByteArray} (i : Nibble),
          level ≤ pre.length →
          pre.drop level <+: path →
          entry ∈ obj →
          entry.1.drop level = path →
          (∀ x ∈ obj, pre.take level <+: x.1) →
          witnessBranchAt obj pre = true →
          entry ∈ sub (witnessSubmap obj pre) pre.length i →
          patricialize hash obj level = .ok node →
          patricialize hash (sub (witnessSubmap obj pre) pre.length i)
              (pre.length + 1) = .ok (some child) →
          encode (unencoded (some child)) = .ok encoded →
          32 ≤ encoded.size →
          path.length < fuel →
          proofBelow hash fuel obj level path = .ok below →
          encoded ∈ below := by
        intro fuel
        induction fuel with
        | zero =>
          intro obj level pre path node entry below child encoded i hlevelBound hpathPrefix hentry
            hentryPath hprefix hbranch hentryChild hnode hchild hencode hsize hfuel hbelow
          omega
        | succ fuel ih =>
          intro obj level pre path node entry below child encoded i hlevelBound hpathPrefix hentry
            hentryPath hprefix hbranch hentryChild hnode hchild hencode hsize hfuel hbelow
          have hbuilt := built_of_patricialize hash hnode
          cases hbuilt with
          | none hobj =>
            subst obj
            simp at hentry
          | leaf key value hobj =>
            subst obj
            by_cases hp : pre.isPrefixOf key <;>
              simp [witnessBranchAt, witnessSubmap, hp] at hbranch
          | extension segment subnode extensionChild hsegment hcommon hchildParent hsubnode =>
            cases segment with
            | nil => exact (hsegment rfl).elim
            | cons first rest =>
              have hfollow : first :: rest = path.take (first :: rest).length := by
                simpa [hentryPath] using (hcommon entry hentry).symm
              obtain ⟨parentEncoded, hparentEncode, _⟩ :=
                encode_of_encodeInternalNode hsubnode
              obtain ⟨below', hbelow', hconcat⟩ :=
                proofBelow_extension hnode hchildParent hparentEncode hfollow hbelow
              by_cases hlong : level + (first :: rest).length ≤ pre.length
              · have hsegPrefixTake :
                    (pre.drop level).take (first :: rest).length = first :: rest := by
                  have hlen : ((pre.drop level).take (first :: rest).length).length =
                      (first :: rest).length := by
                    simp only [List.length_take, List.length_drop]
                    omega
                  rw [List.prefix_iff_eq_take.mp ((List.take_prefix (first :: rest).length
                    (pre.drop level)).trans hpathPrefix), hlen]
                  exact hfollow.symm
                have hsegPrefix : first :: rest <+: pre.drop level := by
                  rw [← hsegPrefixTake]
                  exact List.take_prefix _ _
                have hpreTake :
                    pre.take (level + (first :: rest).length) =
                      pre.take level ++ (first :: rest) := by
                  rw [List.take_add, hsegPrefixTake]
                have hprefix' : ∀ x ∈ obj,
                    pre.take (level + (first :: rest).length) <+: x.1 := by
                  intro x hx
                  have hsegX : first :: rest <+: x.1.drop level := by
                    rw [← hcommon x hx]
                    exact List.take_prefix _ _
                  obtain ⟨tail, htail⟩ := hsegX
                  have htakeLen : (pre.take level).length = level := by
                    simp only [List.length_take, Nat.min_eq_left hlevelBound]
                  have hdropEq : x.1 = pre.take level ++ x.1.drop level := by
                    have h := List.prefix_iff_eq_append.mp (hprefix x hx)
                    rw [htakeLen] at h
                    exact h.symm
                  refine ⟨tail, ?_⟩
                  calc
                    pre.take (level + (first :: rest).length) ++ tail =
                        (pre.take level ++ (first :: rest)) ++ tail := by
                      rw [hpreTake]
                    _ = pre.take level ++ (first :: rest ++ tail) := by
                      simp [List.append_assoc]
                    _ = pre.take level ++ x.1.drop level := by rw [htail]
                    _ = x.1 := hdropEq.symm
                have hpreDropAppend : pre.drop level =
                    (first :: rest) ++ pre.drop (level + (first :: rest).length) := by
                  rw [← List.take_append_drop (first :: rest).length (pre.drop level)]
                  rw [List.prefix_iff_eq_take.mp hsegPrefix]
                  simp [List.drop_drop]
                have hpathAppend : path =
                    (first :: rest) ++ path.drop (first :: rest).length := by
                  calc
                    path = path.take (first :: rest).length ++
                        path.drop (first :: rest).length :=
                      (List.take_append_drop _ _).symm
                    _ = (first :: rest) ++ path.drop (first :: rest).length := by
                      exact congrArg (fun x : List Nibble =>
                        x ++ path.drop (first :: rest).length) hfollow.symm
                have hpathPrefix' :
                    pre.drop (level + (first :: rest).length) <+:
                      path.drop (first :: rest).length := by
                  obtain ⟨tail, htail⟩ := hpathPrefix
                  rw [hpreDropAppend, hpathAppend] at htail
                  rw [List.append_assoc] at htail
                  exact ⟨tail, List.append_cancel_left htail⟩
                have hentryPath' : entry.1.drop
                    (level + (first :: rest).length) =
                    path.drop (first :: rest).length := by
                  rw [← List.drop_drop]
                  exact congrArg (fun xs : List Nibble =>
                    xs.drop (first :: rest).length) hentryPath
                have hsegPos : 0 < (first :: rest).length := by simp
                have hpathLen : (first :: rest).length ≤ path.length := by
                  have := congrArg List.length hfollow
                  simpa using this
                have hdropFuel : (path.drop (first :: rest).length).length < fuel := by
                  simp only [List.length_drop]
                  omega
                have hrec := @ih obj (level + (first :: rest).length) pre
                  (path.drop (first :: rest).length) extensionChild entry below' child encoded i
                  (by omega)
                  hpathPrefix' hentry hentryPath' hprefix' hbranch hentryChild hchildParent
                  hchild hencode hsize hdropFuel hbelow'
                rw [hconcat]
                by_cases hshort : parentEncoded.size < 32
                · simp [hshort, hrec]
                · by_cases heq : encoded = parentEncoded
                  · simp [hshort, heq]
                  · simp [hshort, heq, hrec]
              · have hk : pre.length - level < (first :: rest).length := by omega
                have hnext : ∀ x ∈ obj,
                    x.1[pre.length]? = (first :: rest)[pre.length - level]? := by
                  intro x hx
                  rw [← hcommon x hx, List.getElem?_take_of_lt hk, List.getElem?_drop]
                  congr 1
                  omega
                have hfalse := (not_witnessBranchAt_iff obj pre).mpr fun a ha b hb =>
                  (hnext a (List.mem_filter.mp ha).1).trans (hnext b (List.mem_filter.mp hb).1).symm
                rw [hbranch] at hfalse
                cases hfalse
          | branch refs hchildren value hvalue =>
            cases path with
            | nil =>
              have hnil : pre.drop level = [] := List.prefix_nil.mp hpathPrefix
              have hle : pre.length ≤ level := List.drop_eq_nil_iff.mp hnil
              have hnext : entry.1[pre.length]? = some i := by
                simpa [sub] using (List.mem_filter.mp hentryChild).2
              obtain ⟨hlt, _⟩ := List.getElem?_eq_some_iff.mp hnext
              have hentryLe : entry.1.length ≤ level := List.drop_eq_nil_iff.mp hentryPath
              omega
            | cons nibble rest =>
              obtain ⟨currentChild, hcurrentChild, hcurrentSubnode⟩ := hchildren nibble
              obtain ⟨currentEncoded, hcurrentEncode, _⟩ :=
                encode_of_encodeInternalNode hcurrentSubnode
              obtain ⟨below', hbelow', hconcat⟩ :=
                proofBelow_branch hnode hcurrentChild hcurrentEncode hbelow
              have hentryPath' : entry.1.drop (level + 1) = rest := by
                simpa [List.drop_drop] using congrArg (List.drop 1) hentryPath
              have hentryGet : entry.1[level]? = some nibble := by
                have hget := congrArg (fun path : List Nibble => path[0]?) hentryPath
                simpa using hget
              have hentryFiltered : entry ∈
                  obj.filter fun entry => decide (entry.1[level]? = some nibble) := by
                exact List.mem_filter.mpr ⟨hentry, by simp [hentryGet]⟩
              by_cases hpreEmpty : pre.drop level = []
              · have hpreEq : level = pre.length := by
                  have hle := List.drop_eq_nil_iff.mp hpreEmpty
                  omega
                have hsubmap : witnessSubmap obj pre = obj := by
                  unfold witnessSubmap
                  rw [List.filter_eq_self.mpr]
                  intro x hx
                  apply List.isPrefixOf_iff_prefix.mpr
                  simpa [hpreEq] using hprefix x hx
                have hchildGet : entry.1[pre.length]? = some i := by
                  simpa [sub] using (List.mem_filter.mp hentryChild).2
                have hentryGetPre : entry.1[pre.length]? = some nibble := by
                  simpa [hpreEq] using hentryGet
                have hi : i = nibble :=
                  Option.some.inj (hchildGet.symm.trans hentryGetPre)
                have hchild' : patricialize hash
                    (obj.filter fun entry => decide (entry.1[pre.length]? = some i))
                    (pre.length + 1) = .ok (some child) := by
                  simpa [sub, hsubmap, hpreEq, hi] using hchild
                have hcurrent' : patricialize hash
                    (obj.filter fun entry => decide (entry.1[pre.length]? = some i))
                    (pre.length + 1) = .ok currentChild := by
                  simpa [hpreEq, hi] using hcurrentChild
                have hcurrentSome : currentChild = some child := by
                  exact Except.ok.inj (hcurrent'.symm.trans hchild')
                cases hcurrentSome
                have hencodedEq : currentEncoded = encoded :=
                  Except.ok.inj (hcurrentEncode.symm.trans hencode)
                rw [hconcat]
                by_cases hshort : currentEncoded.size < 32
                · rw [← hencodedEq] at hsize
                  omega
                · simp [hencodedEq]
                  exact Or.inl hsize
              · have hpreDrop : ∃ tail, pre.drop level = nibble :: tail := by
                  obtain ⟨tail, htail⟩ := hpathPrefix
                  cases hdrop : pre.drop level with
                  | nil => exact (hpreEmpty hdrop).elim
                  | cons firstPre restPre =>
                    have hfirst : firstPre = nibble := by
                      rw [hdrop] at htail
                      exact (List.cons.inj htail).1
                    exact ⟨restPre, by simp [hfirst]⟩
                obtain ⟨preTail, hpreDrop⟩ := hpreDrop
                have hpathPrefix' : pre.drop (level + 1) <+: rest := by
                  obtain ⟨tail, htail⟩ := hpathPrefix
                  rw [hpreDrop] at htail
                  have hdropNext : pre.drop (level + 1) = preTail := by
                    rw [← List.drop_drop, hpreDrop]
                    rfl
                  exact ⟨tail, hdropNext ▸ (List.cons.inj htail).2⟩
                have hpreTake : pre.take (level + 1) = pre.take level ++ [nibble] := by
                  rw [List.take_add, hpreDrop]
                  rfl
                have hprefix' : ∀ x ∈ obj.filter
                    (fun entry => decide (entry.1[level]? = some nibble)),
                    pre.take (level + 1) <+: x.1 := by
                  intro x hx
                  have hx' := List.mem_filter.mp hx
                  have hget := hx'.2
                  have hdropX : x.1.drop level = nibble :: x.1.drop (level + 1) := by
                    obtain ⟨hlt, hval⟩ := List.getElem?_eq_some_iff.mp (by simpa using hget)
                    rw [List.drop_eq_getElem_cons hlt, hval]
                  have htakeLen : (pre.take level).length = level := by
                    simp only [List.length_take, Nat.min_eq_left hlevelBound]
                  have hdropEq : x.1 = pre.take level ++ x.1.drop level := by
                    have h := List.prefix_iff_eq_append.mp (hprefix x hx'.1)
                    rw [htakeLen] at h
                    exact h.symm
                  refine ⟨x.1.drop (level + 1), ?_⟩
                  rw [hpreTake]
                  calc
                    (pre.take level ++ [nibble]) ++ x.1.drop (level + 1) =
                        pre.take level ++ (nibble :: x.1.drop (level + 1)) := by
                      simp [List.append_assoc]
                    _ = pre.take level ++ x.1.drop level := by rw [hdropX]
                    _ = x.1 := hdropEq.symm
                have hlevelLt : level < pre.length := by
                  by_contra hnot
                  apply hpreEmpty
                  exact List.drop_eq_nil_iff.mpr (by omega)
                have hpreGet : pre[level]? = some nibble := by
                  apply List.getElem?_eq_some_iff.mpr
                  refine ⟨hlevelLt, ?_⟩
                  have hdropGet := List.drop_eq_getElem_cons hlevelLt
                  rw [hpreDrop] at hdropGet
                  exact (List.cons.inj hdropGet).1.symm
                have hsubFiltered : witnessSubmap
                    (obj.filter fun entry => decide (entry.1[level]? = some nibble)) pre =
                    witnessSubmap obj pre := by
                  unfold witnessSubmap
                  rw [List.filter_filter]
                  apply List.filter_congr
                  intro x hx
                  by_cases hp : pre.isPrefixOf x.1 = true
                  · have hpx := List.isPrefixOf_iff_prefix.mp hp
                    obtain ⟨tail, htail⟩ := hpx
                    have hgetEq := congrArg (fun path : List Nibble => path[level]?) htail
                    have hgetPre : (pre ++ tail)[level]? = pre[level]? :=
                      List.getElem?_append_left hlevelLt
                    have hxGet : x.1[level]? = some nibble := by
                      rw [hgetPre] at hgetEq
                      exact hgetEq.symm.trans hpreGet
                    simp [hp, hxGet]
                  · simp [hp]
                have hbranch' : witnessBranchAt
                    (obj.filter fun entry => decide (entry.1[level]? = some nibble))
                      pre = true := by
                  unfold witnessBranchAt
                  rw [hsubFiltered]
                  exact hbranch
                have hentryChild' : entry ∈ sub (witnessSubmap
                    (obj.filter fun entry => decide (entry.1[level]? = some nibble)) pre)
                    pre.length i := by
                  rw [hsubFiltered]
                  exact hentryChild
                have hchild' : patricialize hash
                    (sub (witnessSubmap
                      (obj.filter fun entry => decide (entry.1[level]? = some nibble)) pre)
                      pre.length i) (pre.length + 1) = .ok (some child) := by
                  rw [hsubFiltered]
                  exact hchild
                have hrestFuel : rest.length < fuel := by
                  have hpathFuel : (nibble :: rest).length < Nat.succ fuel := by
                    simpa using hfuel
                  simp only [List.length_cons] at hpathFuel
                  omega
                have hrec := @ih (obj.filter
                    (fun entry => decide (entry.1[level]? = some nibble))) (level + 1) pre rest
                  currentChild entry below' child encoded i (by omega)
                  hpathPrefix' hentryFiltered hentryPath' hprefix' hbranch' hentryChild'
                  hcurrentChild hchild' hencode hsize hrestFuel hbelow'
                rw [hconcat]
                by_cases hshort : currentEncoded.size < 32
                · simp [hshort, hrec]
                · by_cases heq : encoded = currentEncoded
                  · simp [hshort, heq]
                  · simp [hshort, heq, hrec]
      rcases List.mem_append.mp hencoded.1 with hpaths | hsiblings
      rcases List.mem_flatMap.mp hpaths with ⟨entry, hentry, hmem⟩
      cases hproof : prepared.proof hash entry.1 with
      | error error =>
        have hnil : (ProofTrie.proof hash prepared entry.1).toOption.toList.flatten = [] := by
          simp [hproof, Except.toOption, Option.toList]
        rw [hnil] at hmem
        simp at hmem
      | ok proof =>
        have hproofList :
          (ProofTrie.proof hash prepared entry.1).toOption.toList.flatten = proof := by
          simp [hproof, Except.toOption, Option.toList]
        rw [hproofList] at hmem
        have hmem' : encoded ∈ proof := hmem
        have hne : encoded ≠ ⟨#[0x80]⟩ := by
          intro heq
          subst encoded
          simp at hencoded
        exact (mem_trieNodes_iff_of_root hash hroot encoded).mpr
          ⟨hne, entry.1, proof, (getProof_of_prepareProof hprepare entry.1).trans hproof, hmem'⟩
      unfold trieNodes
      simp only [hprepare, List.mem_eraseDups]
      rcases List.mem_flatMap.mp hsiblings with ⟨pre, hpre, hmem⟩
      obtain ⟨i, hi, hfilter⟩ := List.mem_filterMap.mp hmem
      simp only [List.mem_filter] at hpre
      have hbranch' := hpre.2
      simp only [Bool.and_eq_true] at hbranch'
      have hbranch'' := hbranch'.1
      simp [witnessBranchAt] at hbranch''
      cases hchild : patricialize hash (sub (witnessSubmap
          (witnessPathEntries hash trie.secured trie.data) pre) pre.length i)
          (pre.length + 1) with
      | error error =>
        rw [hchild] at hfilter
        simp [Except.toOption] at hfilter
      | ok child =>
        rw [hchild] at hfilter
        cases child with
        | none => simp [Except.toOption] at hfilter
        | some childNode =>
          simp [Except.toOption] at hfilter
          cases hencode : encode (unencoded (some childNode)) with
          | error error =>
            rw [hencode] at hfilter
            simp at hfilter
          | ok childEncoded =>
            rw [hencode] at hfilter
            have hsize : 32 ≤ childEncoded.size := by
              by_contra hnot
              simp [hnot] at hfilter
              cases hfilter
            have hencodedEq : childEncoded = encoded := by
              simpa [hsize] using hfilter
            obtain ⟨source, hsource⟩ := exists_mem_of_patricialize_some hchild
            have hsourceSub := List.mem_filter.mp hsource
            have hsourceObj := List.mem_filter.mp hsourceSub.1
            have hsourcePath : pre <+: source.1 :=
              List.isPrefixOf_iff_prefix.mp hsourceObj.2
            have hobjPrepared :
                (witnessPathEntries hash trie.secured trie.data) = obj := hobjData.symm
            have hrootNodePrepared : patricialize hash
                (witnessPathEntries hash trie.secured trie.data) 0 = .ok rootNode := by
              simpa [hobjPrepared] using hnodePlain
            have hrootBelow := proofBelow_ok hash (source.1.length + 1)
              hrootNodePrepared source.1
            obtain ⟨rootBelow, hrootBelowEq⟩ := hrootBelow
            have hcontains := @hproofContains (source.1.length + 1)
                (witnessPathEntries hash trie.secured trie.data) 0 pre
              source.1 rootNode source rootBelow childNode childEncoded i (by simp)
              (by simpa using hsourcePath) hsourceObj.1 (by simp) (by simp)
              hbranch'' hsource hrootNodePrepared hchild hencode hsize (by omega) hrootBelowEq
            have hsourceObj' : source ∈ obj := by simpa [hobjPrepared] using hsourceObj.1
            have hrootBelowEq' :
                proofBelow hash (source.1.length + 1) obj 0 source.1 = .ok rootBelow := by
              simpa [hobjPrepared] using hrootBelowEq
            rw [hobjData] at hsourceObj'
            obtain ⟨raw, hraw, hsourceEq⟩ := List.mem_map.mp hsourceObj'
            have hpathEq := congrArg Prod.fst hsourceEq
            have hsourceProof := hproofFromBelow raw.1 source.1 rootBelow hpathEq hrootBelowEq'
            refine List.mem_flatMap.mpr ⟨raw, hraw, ?_⟩
            rw [hsourceProof]
            rw [← hencodedEq]
            exact List.mem_cons_of_mem _ hcontains
  
  /-- The witness contains the proof below this node for the given path. -/
  private def PathCover (hash : ByteArray → Hash32) (nodes : List ByteArray)
      (obj : List (List Nibble × ByteArray)) (level : Nat) (path : List Nibble) : Prop :=
    ∃ fuel below, path.length < fuel ∧ proofBelow hash fuel obj level path = .ok below ∧
      below ⊆ nodes
  
  /-- The witness contains the child encoding if the slot holds its hash. -/
  private def DigestCovered (hash : ByteArray → Hash32) (nodes : List ByteArray)
      (obj : List (List Nibble × ByteArray)) (level : Nat) (slot : Option Child) : Prop :=
    ∀ n e, patricialize hash obj level = .ok (some n) → encode (unencoded (some n)) = .ok e →
      32 ≤ e.size → slot = some (.held (.bytes ⟨(hash e).toArray⟩)) → e ∈ nodes
  
  /-- A proof in the empty map needs no nodes. -/
  private theorem pathCover_empty (hash : ByteArray → Hash32) (nodes : List ByteArray)
      (level : Nat) (path : List Nibble) : PathCover hash nodes [] level path := by
    refine ⟨path.length + 1, [], by omega, ?_, List.nil_subset _⟩
    have hn : patricialize hash [] level = .ok none := by rw [patricialize_nil]
    rw [proofBelow_succ, hn]
    rfl
  
  /-- Coverage of a path covers the next child and the rest of the path below it. -/
  private theorem project_pathCover (hash : ByteArray → Hash32) (nodes : List ByteArray)
      {obj : List (List Nibble × ByteArray)} {level : Nat} {n : Option InternalNode}
      (honest : Honest obj level) (hp : patricialize hash obj level = .ok n)
      {cs : Vector (Option Child) 16} {v : ByteArray}
      (hv : (match n with | none => Except.ok emptyBranchView | some p => branchView p) =
        .ok (cs, v))
      (i : Nibble) (tail : List Nibble)
      (hc : PathCover hash nodes obj level (i :: tail)) :
      PathCover hash nodes (sub obj level i) (level + 1) tail ∧
        DigestCovered hash nodes (sub obj level i) (level + 1) cs[i] := by
    obtain ⟨fuel, below, hf, hb, hsent⟩ := hc
    cases fuel with
    | zero => omega
    | succ fuel =>
      have hf' : tail.length < fuel := by simpa using hf
      have useChild : ∀ {child : Option InternalNode} {e : ByteArray} {next : List ByteArray},
          patricialize hash (sub obj level i) (level + 1) = .ok child →
          encode (unencoded child) = .ok e →
          proofBelow hash fuel (sub obj level i) (level + 1) tail = .ok next →
          below = (if e.size < 32 then [] else [e]) ++ next →
          PathCover hash nodes (sub obj level i) (level + 1) tail ∧
            DigestCovered hash nodes (sub obj level i) (level + 1) cs[i] := by
        intro child e next hp' he hn heq
        rw [heq] at hsent
        refine ⟨⟨fuel, next, hf', hn, fun _ hm => hsent (List.mem_append_right _ hm)⟩, ?_⟩
        intro node encoded hpat henc hsize _
        cases Except.ok.inj (hp'.symm.trans hpat)
        cases Except.ok.inj (he.symm.trans henc)
        apply hsent
        simp [show ¬ e.size < 32 by omega]
      have hnone : ∀ {x : List (List Nibble × ByteArray)}, x = [] →
          ∀ s, PathCover hash nodes x (level + 1) tail ∧
            DigestCovered hash nodes x (level + 1) s := by
        rintro x rfl s
        refine ⟨pathCover_empty hash nodes _ _, ?_⟩
        intro node e hpat
        rw [patricialize_nil] at hpat
        cases hpat
      cases built_of_patricialize hash hp with
      | none hempty => exact hnone (by simp [hempty, sub]) _
      | leaf key val hobj =>
        subst obj
        by_cases hi : key[level]? = some i
        · have hs : sub [(key, val)] level i = [(key, val)] := by simp [sub, hi]
          rw [hs]
          have hn : patricialize hash [(key, val)] (level + 1) =
              .ok (some (.leaf (key.drop (level + 1)) val)) := by
            rw [patricialize_eq, patricializeAux_add_one, patricializeStep_singleton]
          refine ⟨⟨tail.length + 1, [], by omega, ?_, List.nil_subset _⟩, ?_⟩
          · rw [proofBelow_succ, hn]
            rfl
          · intro node e _ _ _ hslot
            obtain ⟨hlt, hget⟩ := List.getElem?_eq_some_iff.mp hi
            have hd : key.drop level = i :: key.drop (level + 1) := by
              rw [List.drop_eq_getElem_cons hlt, hget]
            simp [hd, branchView] at hv
            simp [← hv.1] at hslot
        · exact hnone (by simp [sub, hi]) _
      | branch refs hcs val _ =>
        obtain ⟨cn, hp', href⟩ := hcs i
        obtain ⟨e, he, _⟩ := encode_of_encodeInternalNode href
        obtain ⟨next, hn, heq⟩ := proofBelow_branch hp hp' he hb
        exact useChild hp' he hn heq
      | extension seg ref cn hseg hcommon hdeep href =>
        cases seg with
        | nil => exact (hseg rfl).elim
        | cons j rest =>
          have hget : ∀ x ∈ obj, x.1[level]? = some j := by
            intro x hx
            have h := congrArg (fun p : List Nibble => p[0]?) (hcommon x hx)
            simpa using h
          by_cases hij : i = j
          · subst j
            have hs : sub obj level i = obj :=
              List.filter_eq_self.mpr fun x hx => by simpa using hget x hx
            obtain ⟨e, he, _⟩ := encode_of_encodeInternalNode href
            cases rest with
            | nil =>
              obtain ⟨next, hn, heq⟩ := proofBelow_extension hp hdeep he (by simp) hb
              apply useChild (child := cn) (e := e) (next := next)
              · simpa [hs] using hdeep
              · exact he
              · simpa [hs] using hn
              · exact heq
            | cons a rest =>
              have hslt : cs[i] = some (.node (.extension (a :: rest) ref)) := by
                simp [branchView, extensionTail] at hv
                simp [← hv.1]
              obtain ⟨cs', hv', hcs'⟩ := branchView_of_patricialize hash honest hp
              have hcsEq : cs' = cs := congrArg Prod.fst (Except.ok.inj (hv'.symm.trans hv))
              subst cs'
              obtain ⟨cn', hpat, _, hnode⟩ := (hcs' i).2 _ hslt
              rw [← hnode _ rfl, hs] at hpat
              refine ⟨?_, fun _ _ _ _ _ h => by rw [hslt] at h; cases h⟩
              rw [hs]
              refine ⟨fuel + 1, below, by omega, ?_, hsent⟩
              rw [proofBelow_succ, hp] at hb
              rw [proofBelow_succ, hpat]
              simpa [Bind.bind, Except.bind, List.length_cons, Nat.add_assoc,
                Nat.add_comm 1, Nat.add_left_comm] using hb
          · exact hnone (List.filter_eq_nil_iff.mpr fun x hx => by
              simp [hget x hx, Ne.symm hij]) _
  
  /-- Coverage of a path extends to its suffix in the corresponding submap. -/
  private theorem pathCover_at_prefix (hash : ByteArray → Hash32) (nodes : List ByteArray)
      {obj : List (List Nibble × ByteArray)} (honest : Honest obj 0)
      {n : Option InternalNode} (hp : patricialize hash obj 0 = .ok n)
      (pre tail : List Nibble) (hc : PathCover hash nodes obj 0 (pre ++ tail)) :
      PathCover hash nodes (witnessSubmap obj pre) pre.length tail := by
    induction pre using List.reverseRecOn generalizing tail with
    | nil => simpa [witnessSubmap] using hc
    | append_singleton pre i ih =>
      obtain ⟨n', hn'⟩ := built_submap_of_built hash honest hp pre
      have hh := honest_witnessSubmap honest pre
      have hv : ∃ cs v, (match n' with
          | none => Except.ok emptyBranchView | some p => branchView p) = .ok (cs, v) := by
        cases n' with
        | none => exact ⟨_, _, rfl⟩
        | some p =>
          obtain ⟨cs, hv, _⟩ := branchView_of_patricialize hash hh hn'
          exact ⟨_, _, hv⟩
      obtain ⟨cs, v, hv⟩ := hv
      have hcp := ih (i :: tail) (by simpa using hc)
      simpa [witnessSubmap_succ_eq_sub] using
        (project_pathCover hash nodes (honest_witnessSubmap honest pre) hn' hv i tail hcp).1
  
  /-- The update witness covers the path of each written key. -/
  private theorem written_root_cover (hash : ByteArray → Hash32)
      {trie : Trie} {r : Hash32} {nodes : List ByteArray} {writes : List (ByteArray × ByteArray)}
      (hroot : root hash trie = .ok r)
      (hd : (trie.data.map fun x => keyPath hash trie.secured x.1).Nodup)
      (hcover : updateWitness hash trie writes ⊆ nodes) {w : ByteArray × ByteArray}
      (hw : w ∈ writes) :
      PathCover hash nodes (witnessPathEntries hash trie.secured trie.data) 0
        (keyPath hash trie.secured w.1) := by
    obtain ⟨proof, hproof⟩ := getProof_ok hash hroot w.1
    obtain ⟨_, _, below, _, _, _, heq, hb, _, _⟩ := honest_root hroot hproof hd
    refine ⟨_, below, Nat.lt_succ_self _, hb, ?_⟩
    obtain ⟨p, _, hp, _⟩ := prepareProof_root_node hash hroot
    have hp' := (getProof_of_prepareProof hp w.1).symm.trans hproof
    intro encoded hm
    apply hcover
    simp only [updateWitness, hp, List.mem_eraseDups, List.mem_filter, List.mem_append]
    refine ⟨Or.inl (List.mem_flatMap.mpr ⟨w, hw, ?_⟩), ?_⟩
    · simpa [hp', heq, Except.toOption] using List.mem_cons_of_mem _ hm
    · simpa using proofBelow_mem_ne_empty hash _ hb encoded hm
  
  /-- Each nonempty set of edits below a prefix comes from a write with that prefix. -/
  private theorem edits_have_source {hash : ByteArray → Hash32} {secured : Bool}
      {writes : List (ByteArray × ByteArray)} {pre : List Nibble}
      (he : witnessSubmap (witnessPathEntries hash secured (lastWrites writes)) pre ≠ []) :
      ∃ w ∈ writes, pre <+: keyPath hash secured w.1 := by
    obtain ⟨e, hm⟩ := List.exists_mem_of_ne_nil _ he
    obtain ⟨hw, hp⟩ := List.mem_filter.mp hm
    have hmap : e ∈ (lastWrites writes).map (fun x => (keyPath hash secured x.1, x.2)) := hw
    obtain ⟨w, hm', heq⟩ := List.mem_map.mp hmap
    refine ⟨w, lastWrites_subset writes hm', ?_⟩
    rw [← heq] at hp
    exact List.isPrefixOf_iff_prefix.mp hp
  
  /-- The update witness covers the child at each slot with edits. -/
  private theorem written_slot_covered (hash : ByteArray → Hash32) {trie : Trie} {r : Hash32}
      {nodes : List ByteArray} {writes : List (ByteArray × ByteArray)}
      (hroot : root hash trie = .ok r)
      (hd : (trie.data.map fun x => keyPath hash trie.secured x.1).Nodup)
      (hcover : updateWitness hash trie writes ⊆ nodes) (parent : List Nibble) (i : Nibble)
      {pn : Option InternalNode} {cs : Vector (Option Child) 16} {v : ByteArray}
      (hp : patricialize hash (witnessSubmap (witnessPathEntries hash trie.secured trie.data)
        parent) parent.length = .ok pn)
      (hv : (match pn with | none => Except.ok emptyBranchView | some p => branchView p) =
        .ok (cs, v))
      (he : witnessSubmap (witnessPathEntries hash trie.secured (lastWrites writes))
        (parent ++ [i]) ≠ []) :
      DigestCovered hash nodes (witnessSubmap (witnessPathEntries hash trie.secured trie.data)
        (parent ++ [i])) (parent.length + 1) cs[i] := by
    obtain ⟨w, hw, tail, hpath⟩ := edits_have_source he
    obtain ⟨_, hproof⟩ := getProof_ok hash hroot w.1
    obtain ⟨_, _, _, hb, _, _, _, _, honest, _⟩ := honest_root hroot hproof hd
    have hcov := written_root_cover hash hroot hd hcover hw
    rw [← hpath, List.append_assoc, List.singleton_append] at hcov
    have hcp := pathCover_at_prefix hash nodes honest hb parent (i :: tail) hcov
    simpa [witnessSubmap_succ_eq_sub, witnessPathEntries, Function.uncurry] using
      (project_pathCover hash nodes (honest_witnessSubmap honest parent) hp hv i tail hcp).2
  
  /-- The update witness covers each hashed child of a branch lost after the writes. -/
  private theorem collapsed_slot_covered (hash : ByteArray → Hash32) {trie : Trie} {r : Hash32}
      {nodes : List ByteArray} {writes : List (ByteArray × ByteArray)}
      (hroot : root hash trie = .ok r) (hcover : updateWitness hash trie writes ⊆ nodes)
      (pre : List Nibble) (i : Nibble)
      (hold : witnessBranchAt (witnessPathEntries hash trie.secured trie.data) pre = true)
      (hnew : witnessBranchAt
        (witnessPathEntries hash trie.secured (setPairs (trie.data ++ writes))) pre = false)
      (slot : Option Child) :
      DigestCovered hash nodes (witnessSubmap (witnessPathEntries hash trie.secured trie.data)
        (pre ++ [i])) (pre.length + 1) slot := by
    intro n e hn he hsize _
    obtain ⟨p, _, hp, _⟩ := prepareProof_root_node hash hroot
    rw [witnessSubmap_succ_eq_sub] at hn
    obtain ⟨x, hx⟩ := exists_mem_of_patricialize_some hn
    have hx' : x ∈ witnessSubmap
        (witnessPathEntries hash trie.secured trie.data) pre := (List.mem_filter.mp hx).1
    obtain ⟨hxobj, hxpre⟩ := List.mem_filter.mp hx'
    have hprefix : pre ∈ (
        (witnessPathEntries hash trie.secured trie.data).flatMap fun entry =>
            entry.1.inits).eraseDups :=
      List.mem_eraseDups.mpr (List.mem_flatMap.mpr
        ⟨x, hxobj, (List.mem_inits _ _).mpr (List.isPrefixOf_iff_prefix.mp hxpre)⟩)
    apply hcover
    simp only [updateWitness, hp, List.mem_eraseDups, List.mem_filter, List.mem_append]
    constructor
    · apply Or.inr
      apply List.mem_flatMap.mpr
      refine ⟨pre, List.mem_filter.mpr ⟨hprefix, by simp [hold, hnew]⟩, ?_⟩
      exact List.mem_filterMap.mpr ⟨i, List.mem_finRange i,
        by simp [hn, he, hsize, Except.toOption]⟩
    · have hne : e ≠ ⟨#[0x80]⟩ := by
        rintro rfl
        change 32 ≤ 1 at hsize
        omega
      simpa using hne
  
  /-- Reading a covered child gives its trie node or a cross collision. -/
  private theorem readChild_of_covered (hash : ByteArray → Hash32) (trie : Trie) (r : Hash32)
      (nodes : List ByteArray) {obj : List (List Nibble × ByteArray)} {level : Nat}
      {slot : Option Child} (hrep : Represents hash obj level slot)
      (hh : HeldHashInTrie hash trie obj level slot)
      (hc : DigestCovered hash nodes obj level slot) :
      (∃ n, patricialize hash obj level = .ok n ∧
        readChild (readSet hash r nodes) (slot.getD (.held (.bytes .empty))) = .ok n) ∨
        WitnessCrossCollision hash trie r nodes := by
    cases hf : findCrossCollision hash (trieNodes hash trie)
        ((readSet hash r nodes).map Prod.snd) with
    | some pair => exact .inr ⟨pair, hf, findCrossCollision_valid hash hf⟩
    | none =>
      left
      cases slot with
      | none =>
        change obj = [] at hrep
        subst obj
        exact ⟨none, by rw [patricialize_nil], rfl⟩
      | some c =>
        cases c with
        | node n => exact ⟨some n, hrep, rfl⟩
        | held ref =>
          obtain ⟨n, hn, hr⟩ := hrep
          obtain ⟨e, he, hitem⟩ := encode_of_encodeInternalNode hr
          have hdec := decodeNode_unencoded_of_patricialize hash hn
          rcases unencoded_shape (some n) with ⟨items, hu⟩ | hempty
          · have hlu : lookupNode (readSet hash r nodes) ref = .ok (.list items) := by
              by_cases hs : e.size < 32
              · simpa [hs, hu, lookupNode] using
                  congrArg (lookupNode (readSet hash r nodes)) hitem
              · have heq : ref = .bytes ⟨(hash e).toArray⟩ := by simpa [hs] using hitem
                have hslot := congrArg (fun t => some (Child.held t)) heq
                have hm := hc n e hn he (by omega) hslot
                have honest := hh n e hn he hslot
                have hpair : (hash e, e) ∈ readSet hash r nodes := by
                  unfold readSet
                  apply List.mem_map.mpr
                  exact ⟨e, by split <;> simp [hm], rfl⟩
                rw [heq, ← hu]
                exact lookupNode_readSet_of_mem hash r nodes _ honest hpair
                  ((findCrossCollision_eq_none_iff hash).mp hf) (decode_encode _ _ he)
            rw [hu] at hdec
            refine ⟨some n, hn, ?_⟩
            simp [readChild, readChildWith, hlu, hdec, Except.mapError, Bind.bind, Except.bind,
              pure, Except.pure]
          · exact (unencoded_some_ne_empty n hempty).elim
  
  /-- A changed node with no value and one retained child loses a branch at its prefix. -/
  private theorem changed_solo_guards
      (old new : List (List Nibble × ByteArray)) (pre : List Nibble) (i : Nibble)
      (oc nc : Vector (Option Child) 16)
      (ho : ∀ j : Nibble, oc[j] = none ↔ sub (witnessSubmap old pre) pre.length j = [])
      (hn : ∀ j : Nibble, nc[j] = none ↔ sub (witnessSubmap new pre) pre.length j = [])
      (hofull : ∀ e ∈ witnessSubmap old pre, e.2 ≠ ByteArray.empty)
      (hfull : ∀ e ∈ witnessSubmap new pre, e.2 ≠ ByteArray.empty)
      (hnew : endValue (witnessSubmap new pre) pre.length = ByteArray.empty)
      (hocc : oc[i] ≠ none) (hret : oc[i] = nc[i]) (hsole : ∀ j : Nibble, j ≠ i → nc[j] = none)
      (hchanged : ¬(endValue (witnessSubmap old pre) pre.length = ByteArray.empty ∧
        oc.toArray = nc.toArray)) :
      witnessBranchAt old pre = true ∧ witnessBranchAt new pre = false := by
    constructor
    · cases hb : witnessBranchAt old pre with
      | true => rfl
      | false =>
        exfalso
        obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ (fun he => hocc ((ho i).2 he))
        have hxget : x.1[pre.length]? = some i := by simpa using (List.mem_filter.mp hx).2
        have hall : ∀ y ∈ witnessSubmap old pre, y.1[pre.length]? = some i := by
          intro y hy
          exact ((not_witnessBranchAt_iff _ _).mp hb y hy x (List.mem_filter.mp hx).1).trans hxget
        apply hchanged
        constructor
        · apply (endValue_empty_iff_no_end _ hofull).mpr
          intro y hy
          obtain ⟨hlt, _⟩ := List.getElem?_eq_some_iff.mp (hall y hy)
          exact Nat.ne_of_gt hlt
        · apply congrArg Vector.toArray
          apply Vector.ext
          intro j hj
          let k : Nibble := ⟨j, hj⟩
          change oc[k] = nc[k]
          by_cases hk : k = i
          · simpa [hk] using hret
          · rw [hsole k hk]
            exact (ho k).mpr (List.filter_eq_nil_iff.mpr (by
              intro y hy
              simp [hall y hy, Ne.symm hk]))
    · apply (not_witnessBranchAt_iff _ _).mpr
      have hall : ∀ y ∈ witnessSubmap new pre, y.1[pre.length]? = some i := by
        intro y hy
        have hpre := List.isPrefixOf_iff_prefix.mp (List.mem_filter.mp hy).2
        have hle : pre.length ≤ y.1.length := hpre.length_le
        have hne := (endValue_empty_iff_no_end _ hfull).mp hnew y hy
        have hlt : pre.length < y.1.length := by omega
        let j := y.1[pre.length]
        have hj : y.1[pre.length]? = some j := List.getElem?_eq_getElem hlt
        have hij : j = i := by
          by_contra hdiff
          have hmem : y ∈ sub (witnessSubmap new pre) pre.length j :=
            List.mem_filter.mpr ⟨hy, by simpa using hj⟩
          rw [(hn j).mp (hsole j hdiff)] at hmem
          cases hmem
        simpa [hij] using hj
      exact fun a ha b hb => (hall a ha).trans (hall b hb).symm
  
  /-- Normalization agrees with trie construction if it can read the sole surviving child. -/
  private theorem normalize_of_survivor_read (hash : ByteArray → Hash32)
      (nodes : List (Hash32 × ByteArray)) {obj : List (List Nibble × ByteArray)} {level : Nat}
      (honest : Honest obj level) (cs : Vector (Option Child) 16)
      (hcs : ∀ i : Nibble, Represents hash (sub obj level i) (level + 1) cs[i])
      (hread : endValue obj level = ByteArray.empty → ∀ i : Nibble,
        (∀ j : Nibble, j ≠ i → cs[j] = none) → ∀ item, cs[i] = some (.held item) →
          ∃ n, patricialize hash (sub obj level i) (level + 1) = .ok n ∧
            readChild nodes (.held item) = .ok n) :
      normalize hash nodes cs (endValue obj level) =
        ((patricialize hash obj level).map (·.map Child.node)).mapError WitnessError.rlp := by
    let enc : Option Child → Except WitnessError Item := fun s =>
      match s with | none => .ok (.bytes .empty) | some c => encodeChild hash c
    have hex : ∀ i : Nibble, ∃ n : Option InternalNode,
        patricialize hash (sub obj level i) (level + 1) = .ok n ∧
        cs[i].isSome = n.isSome ∧ enc cs[i] = enc (n.map Child.node) := by
      intro i
      have hr := hcs i
      cases hs : cs[i] with
      | none =>
        rw [hs] at hr
        change sub obj level i = [] at hr
        exact ⟨none, by rw [hr, patricialize_nil], rfl, rfl⟩
      | some c =>
        rw [hs] at hr
        cases c with
        | node n => exact ⟨some n, hr, rfl, rfl⟩
        | held ref =>
          obtain ⟨n, hn, he⟩ := hr
          exact ⟨some n, hn, rfl, by simp [enc, encodeChild, he, Except.mapError]⟩
    choose n hp hocc henc using hex
    let ns : Vector (Option Child) 16 := Vector.ofFn fun i => (n i).map Child.node
    have hn (i : Nibble) : ns[i] = (n i).map Child.node := by simp [ns]
    have hoccupied : (List.finRange 16).filter (fun i => cs[i].isSome) =
        (List.finRange 16).filter (fun i => ns[i].isSome) := by
      apply List.filter_congr
      intro i _
      simpa [hn] using hocc i
    have hencode : encodeChildren hash cs = encodeChildren hash ns := by
      unfold encodeChildren
      apply mapMVector_congr
      intro i _
      have he := (henc i).trans (congrArg enc (hn i).symm)
      cases hc : cs[i] <;> cases hm : ns[i] <;>
        simp only [hc, hm, enc, pure, Except.pure] at he ⊢ <;> exact he
    refine Eq.trans ?_ ((normalize_patricialize hash nodes honest).1 n hp)
    change normalize hash nodes cs _ = normalize hash nodes ns _
    unfold normalize normalizeWith
    rw [← hoccupied]
    cases hg : (List.finRange 16).filter (fun i => cs[i].isSome) with
    | nil => rfl
    | cons i rest =>
      cases rest with
      | cons => rw [hencode]
      | nil =>
        by_cases hv : (endValue obj level).size = 0
        · have hv' := ByteArray.size_eq_zero_iff.mp hv
          have hmem (j : Nibble) : cs[j].isSome = true ↔ j = i := by
            have h := congrArg (j ∈ ·) hg
            simpa using (Iff.of_eq h)
          have hsole : ∀ j : Nibble, j ≠ i → cs[j] = none := by
            intro j hj
            cases h : cs[j] with
            | none => rfl
            | some c => exact (hj ((hmem j).mp (by simp [h]))).elim
          obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp ((hmem i).mpr rfl)
          have hnode : ∃ p, n i = some p ∧ readChild nodes c = .ok (some p) := by
            cases c with
            | node p =>
              have hr := hcs i
              rw [hc] at hr
              exact ⟨p, Except.ok.inj ((hp i).symm.trans hr), rfl⟩
            | held item =>
              obtain ⟨a, ha, hrd⟩ := hread hv' i hsole item hc
              have heq := Except.ok.inj ((hp i).symm.trans ha)
              cases a with
              | none =>
                have h := hocc i
                simp [hc, heq] at h
              | some p => exact ⟨p, heq, hrd⟩
          obtain ⟨p, hni, hrd⟩ := hnode
          have hnread : readChild nodes (.node p) = .ok (some p) := rfl
          simp [hv', hc, hn, hni, hrd, hnread]
        · simp [hv, hencode]
  
  /-- With coverage, normalization gives the updated trie result or a cross collision. -/
  private theorem normalize_updated_of_cover (hash : ByteArray → Hash32) {trie : Trie}
      {r : Hash32} {nodes : List ByteArray} {writes : List (ByteArray × ByteArray)}
      (hroot : root hash trie = .ok r) (hcover : updateWitness hash trie writes ⊆ nodes)
      (pre : List Nibble) (oc nc : Vector (Option Child) 16) :
      let before := witnessPathEntries hash trie.secured trie.data
      let after := witnessPathEntries hash trie.secured (setPairs (trie.data ++ writes))
      let old := witnessSubmap before pre
      let new := witnessSubmap after pre
      Honest old pre.length → Honest new pre.length →
      (∀ i : Nibble, Represents hash (sub old pre.length i) (pre.length + 1) oc[i]) →
      (∀ i : Nibble, Represents hash (sub new pre.length i) (pre.length + 1) nc[i]) →
      (∀ i : Nibble, HeldHashInTrie hash trie (sub old pre.length i) (pre.length + 1) oc[i]) →
      (∀ (i : Nibble) (d : Hash32), nc[i] = some (.held (.bytes ⟨d.toArray⟩)) →
        oc[i] = nc[i] ∧ patricialize hash (sub new pre.length i) (pre.length + 1) =
          patricialize hash (sub old pre.length i) (pre.length + 1)) →
      ¬(endValue old pre.length = endValue new pre.length ∧ oc.toArray = nc.toArray) →
      normalize hash (readSet hash r nodes) nc (endValue new pre.length) =
        ((patricialize hash new pre.length).map (·.map Child.node)).mapError WitnessError.rlp ∨
        WitnessCrossCollision hash trie r nodes := by
    intro before after old new ho hn hocs hncs hheld hret changed
    by_cases hcross : WitnessCrossCollision hash trie r nodes
    · exact .inr hcross
    left
    apply normalize_of_survivor_read hash _ hn nc hncs
    intro hv i hsole item hi
    have htransfer : ∀ (d : Hash32), nc[i] = some (.held (.bytes ⟨d.toArray⟩)) →
        DigestCovered hash nodes (sub old pre.length i) (pre.length + 1) oc[i] := by
      intro d hd
      obtain ⟨heq, _⟩ := hret i d hd
      obtain ⟨hbefore, hafter⟩ := changed_solo_guards before after pre i oc nc
        (fun j => ((represents_iff ..).mp (hocs j)).1)
        (fun j => ((represents_iff ..).mp (hncs j)).1)
        (fun e he eq => ho.full e he (ByteArray.size_eq_zero_iff.mpr eq))
        (fun e he eq => hn.full e he (ByteArray.size_eq_zero_iff.mpr eq)) hv
        (by rw [heq, hd]; simp) heq hsole (by simpa [hv] using changed)
      simpa only [old, witnessSubmap_succ_eq_sub] using
        collapsed_slot_covered hash hroot hcover pre i hbefore hafter oc[i]
    have hheld' : HeldHashInTrie hash trie (sub new pre.length i) (pre.length + 1) nc[i] := by
      intro n e hp he hd
      obtain ⟨heq, hpat⟩ := hret i (hash e) hd
      exact hheld i n e (hpat ▸ hp) he (heq.trans hd)
    have hc : DigestCovered hash nodes (sub new pre.length i) (pre.length + 1) nc[i] := by
      intro n e hp he hsize hd
      obtain ⟨heq, hpat⟩ := hret i (hash e) hd
      exact htransfer _ hd n e (hpat ▸ hp) he hsize (heq.trans hd)
    have hrd := (readChild_of_covered hash trie r nodes (hncs i) hheld' hc).resolve_right hcross
    simpa only [hi, Option.getD_some] using hrd
  
  /-- Reading a written slot gives its branch view or a cross collision. -/
  private theorem branchView_of_written_slot (hash : ByteArray → Hash32)
      {trie : Trie} {r : Hash32} {nodes : List ByteArray} {writes : List (ByteArray × ByteArray)}
      (hroot : root hash trie = .ok r)
      (hd : (trie.data.map fun x => keyPath hash trie.secured x.1).Nodup)
      (hcover : updateWitness hash trie writes ⊆ nodes) (parent : List Nibble) (i : Nibble)
      {pn : Option InternalNode} {cs : Vector (Option Child) 16} {v : ByteArray} :
      let before := witnessPathEntries hash trie.secured trie.data
      let pre := parent ++ [i]
      let obj := witnessSubmap before pre
      patricialize hash (witnessSubmap before parent) parent.length = .ok pn →
      (match pn with | none => Except.ok emptyBranchView | some p => branchView p) = .ok (cs, v) →
      witnessSubmap (witnessPathEntries hash trie.secured (lastWrites writes)) pre ≠ [] →
      Honest obj pre.length → Represents hash obj pre.length cs[i] →
      HeldHashInTrie hash trie obj pre.length cs[i] →
      (∃ n view, patricialize hash obj pre.length = .ok n ∧
        (match n with | none => Except.ok emptyBranchView | some p => branchView p) = .ok view ∧
        childBranchView (readSet hash r nodes) (cs[i].getD (.held (.bytes .empty))) = .ok view) ∨
        WitnessCrossCollision hash trie r nodes := by
    intro before pre obj hp hv he honest hr hh
    have hc : DigestCovered hash nodes obj pre.length cs[i] := by
      simpa only [obj, before, pre, List.length_append, List.length_singleton] using
        written_slot_covered hash hroot hd hcover parent i hp hv he
    rcases readChild_of_covered hash trie r nodes hr hh hc with ⟨n, hpn, hrd⟩ | hcross
    · left
      cases n with
      | none =>
        refine ⟨none, emptyBranchView, hpn, rfl, ?_⟩
        rw [childBranchView, childBranchViewWith, ← readChild.eq_def, hrd]
        rfl
      | some p =>
        obtain ⟨cs', hv', _⟩ := branchView_of_patricialize hash honest hpn
        refine ⟨some p, _, hpn, hv', ?_⟩
        rw [childBranchView, childBranchViewWith, ← readChild.eq_def, hrd]
        exact hv'
    · exact .inr hcross

/-- An error from mapping a vector comes from an element of the input list. -/
private theorem error_mem_of_mapMVector_error {α β ε : Type} (f : α → Except ε β)
    {xs : List α} {err : ε} (hf : mapMVector f xs = .error err) :
    ∃ x ∈ xs, f x = .error err := by
  induction xs with
  | nil => cases hf
  | cons x xs ih =>
    cases hfx : f x with
    | error e =>
      simp [mapMVector, hfx, Bind.bind, Except.bind] at hf
      exact ⟨x, List.mem_cons_self, hf ▸ hfx⟩
    | ok y =>
      cases ht : mapMVector f xs with
      | ok ys => simp [mapMVector, hfx, ht, Bind.bind, Except.bind,
          pure, Except.pure] at hf
      | error e =>
        simp [mapMVector, hfx, ht, Bind.bind, Except.bind] at hf
        obtain ⟨z, hz, he⟩ := ih (hf ▸ ht)
        exact ⟨z, List.mem_cons_of_mem _ hz, he⟩

/-- If a child fails to encode, its parent also fails to encode. -/
private theorem parent_error_of_sub_error (hash : ByteArray → Hash32)
    {obj : List (List Nibble × ByteArray)} {level : Nat}
    (honest : Honest obj level) {i : Nibble} {e : RlpError}
    (he : patricialize hash (sub obj level i) (level + 1) = .error e) :
    ∃ e', patricialize hash obj level = .error e' := by
  obtain ⟨e', _, hm⟩ := (normalize_patricialize hash [] honest).2 ⟨i, e, he⟩
  cases hp : patricialize hash obj level with
  | ok v => simp [hp, Except.map, Except.mapError] at hm
  | error err => exact ⟨err, rfl⟩

/-- The branch view holds the end value and children that represent the child maps. -/
private theorem branch_view_children_represents (hash : ByteArray → Hash32)
    {obj : List (List Nibble × ByteArray)} {level : Nat} {node : Option InternalNode}
    {children : Vector (Option Child) 16} {value : ByteArray}
    (honest : Honest obj level) (hpat : patricialize hash obj level = .ok node)
    (hview : (match node with
      | none => Except.ok emptyBranchView
      | some n => branchView n) = .ok (children, value)) :
    value = endValue obj level ∧
      ∀ i : Nibble, Represents hash (sub obj level i) (level + 1) children[i] := by
  cases node with
  | none =>
    have hnil : obj = [] := by
      cases built_of_patricialize hash hpat with
      | none hnil => exact hnil
    subst obj
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hview).symm
    exact ⟨rfl, fun i => by simp [sub]; rfl⟩
  | some node => exact branchView_represents hash honest hpat hview

/-- Applying writes commutes with restriction to a prefix up to permutation. -/
private theorem applyPathWrites_witnessSubmap_perm
    {obj writes : List (List Nibble × ByteArray)} (pre : List Nibble) :
    List.Perm (witnessSubmap (applyPathWrites obj writes) pre)
      (applyPathWrites (witnessSubmap obj pre) (witnessSubmap writes pre)) := by
  induction pre using List.reverseRecOn with
  | nil => simp [witnessSubmap]
  | append_singleton pre i ih =>
    have hperm := ih
    have hfiltered := hperm.filter (fun entry => decide (entry.1[pre.length]? = some i))
    have hsub := applyPathWrites_sub_perm (obj := witnessSubmap obj pre)
      (writes := witnessSubmap writes pre) pre.length i
    have hbelow :
        (witnessSubmap writes pre).filter (fun entry =>
          match entry.1.drop pre.length with
          | next :: _ => next = i
          | [] => false) = sub (witnessSubmap writes pre) pre.length i :=
      (path_filter_eq_drop_filter (entries := witnessSubmap writes pre) pre.length i).symm
    have hsub' : List.Perm
        (sub (applyPathWrites (witnessSubmap obj pre) (witnessSubmap writes pre))
          pre.length i)
        (applyPathWrites (sub (witnessSubmap obj pre) pre.length i)
          (sub (witnessSubmap writes pre) pre.length i)) := by
      exact hsub.trans (List.Perm.of_eq (congrArg
        (applyPathWrites (sub (witnessSubmap obj pre) pre.length i)) hbelow))
    have hfiltered' : List.Perm
        (sub (witnessSubmap (applyPathWrites obj writes) pre) pre.length i)
        (sub (applyPathWrites (witnessSubmap obj pre) (witnessSubmap writes pre))
          pre.length i) := by
      simpa [sub] using hfiltered
    simpa [witnessSubmap_succ_eq_sub] using hfiltered'.trans hsub'

/-- Permuting entries preserves honesty. -/
private theorem honest_perm_complete
    {obj obj' : List (List Nibble × ByteArray)} {level : Nat}
    (hperm : obj.Perm obj') (honest : Honest obj level) : Honest obj' level :=
  ⟨(hperm.map (fun entry : List Nibble × ByteArray => entry.1.drop level)).nodup_iff.mp
      honest.distinct,
    fun entry hentry => honest.long entry (hperm.mem_iff.mpr hentry),
    fun entry hentry => honest.full entry (hperm.mem_iff.mpr hentry)⟩

/-- With injective paths, the new submap is a permutation of the local update. -/
private theorem post_witnessSubmap_perm (hash : ByteArray → Hash32)
    {trie : Trie} {writes : List (ByteArray × ByteArray)}
    (hinjective : ∀ a, a ∈ trie.data.map Prod.fst ++ writes.map Prod.fst → ∀ b,
      b ∈ trie.data.map Prod.fst ++ writes.map Prod.fst →
      keyPath hash trie.secured a = keyPath hash trie.secured b → a = b)
    (pre : List Nibble) :
    List.Perm
      (witnessSubmap (witnessPathEntries hash trie.secured
        (setPairs (trie.data ++ writes))) pre)
      (applyPathWrites
        (witnessSubmap (witnessPathEntries hash trie.secured trie.data) pre)
        (witnessSubmap (witnessPathEntries hash trie.secured (lastWrites writes)) pre)) := by
  have hglobal := path_setPairs_perm (base := trie.data) (writes := writes)
    (fun key => keyPath hash trie.secured key) hinjective
  have hfiltered := hglobal.filter (fun entry => pre.isPrefixOf entry.1)
  have hlocal := applyPathWrites_witnessSubmap_perm
    (obj := witnessPathEntries hash trie.secured trie.data)
    (writes := witnessPathEntries hash trie.secured (lastWrites writes)) pre
  simpa [witnessPathEntries, witnessSubmap] using
    hfiltered.trans hlocal

/-- A rebuilt slot represents its updated submap and retains a hash only for the same trie. -/
private theorem represents_of_rebuilt_slot (hash : ByteArray → Hash32)
    (trie : Trie) (r : Hash32) (nodes : List ByteArray)
    {obj edits : List (List Nibble × ByteArray)} {pre : List Nibble}
    (honest : Honest obj pre.length) (hpre : ∀ e ∈ obj, pre <+: e.1)
    (hwrites : ∀ e ∈ edits, pre <+: e.1) (hd : (edits.map Prod.fst).Nodup)
    {node : Option InternalNode} (hpat : patricialize hash obj pre.length = .ok node)
    (hproof : ∀ budget path below, proofBelow hash budget obj pre.length path = .ok below →
      ∀ e ∈ below, e ∈ trieNodes hash trie)
    (hcross : ¬ WitnessCrossCollision hash trie r nodes)
    (j : Nibble) {slot result : Option Child} {fuel : Nat}
    (hrep : Represents hash (sub obj pre.length j) (pre.length + 1) slot)
    (hheld : HeldHashInTrie hash trie (sub obj pre.length j) (pre.length + 1) slot) :
    let below := edits.filter fun e =>
      match e.1.drop pre.length with
      | next :: _ => next = j
      | [] => false
    (below ≠ [] → longestPath below - (pre ++ [j]).length < fuel) →
    (if below.isEmpty then Except.ok slot else
      rebuildAt hash (readSet hash r nodes) fuel
        (slot.getD (.held (.bytes .empty))) (pre ++ [j]) below) = .ok result →
    let updated := sub (applyPathWrites obj edits) pre.length j
    Represents hash updated (pre.length + 1) result ∧
      ∀ d : Hash32, result = some (.held (.bytes ⟨d.toArray⟩)) →
        slot = result ∧ patricialize hash updated (pre.length + 1) =
          patricialize hash (sub obj pre.length j) (pre.length + 1) := by
  intro below hfuel hstep updated
  by_cases hempty : below = []
  · have heq : slot = result := by simpa [hempty] using hstep
    subst result
    have hp := sub_perm_of_no_writes j honest hpre hempty
    have hdsub := (honest_sub honest j).distinct
    exact ⟨represents_perm hash hp.symm hdsub hrep,
      fun _ _ => ⟨rfl, (patricialize_perm hash hp.symm hdsub).symm⟩⟩
  simp only [List.isEmpty_iff, hempty, ↓reduceIte] at hstep
  have hpref : ∀ e ∈ below, pre ++ [j] <+: e.1 := prefix_below hwrites
  have hsub := honest_sub honest j
  have hlocal := (rebuild_represents_aux hash trie r nodes fuel
    (obj := sub obj pre.length j) (writes := below) (pre := pre ++ [j])
    (slot := slot) (result := result)
    (by simpa using hsub) (prefix_sub hpre) hpref
    ((List.filter_sublist.map Prod.fst).nodup hd) (hfuel hempty)
    (by simpa using hrep) (.inr hempty) (by simpa using hheld)
    (fun _ _ _ hp => proofBelow_sub_mem_trieNodes hash trie honest hpat hproof j
      (by simpa using hp))
    hstep).resolve_right hcross
  have hp := applyPathWrites_sub_perm (obj := obj) (writes := edits) pre.length j
  have hdist := (honest_applyPathWrites (prefix_sub (nibble := j) hpre) hpref).distinct
  simp only [List.length_append, List.length_singleton] at hdist hlocal
  refine ⟨represents_perm hash hp.symm hdist hlocal.1, ?_⟩
  intro d hdigest
  have heq : slot = result := by
    refine Eq.trans ?_ hdigest.symm
    apply rebuild_held_hash_eq_input hash (readSet hash r nodes)
      (fuel := fuel) (pre := pre ++ [j]) (writes := below)
    rw [← hdigest]
    exact hstep
  refine ⟨heq, ?_⟩
  have hdsub := (honest_sub (honest_applyPathWrites hpre hwrites) j).distinct
  exact (patricialize_perm hash hp hdsub).trans (hlocal.2 heq.symm)

/-- Normalization agrees with building any permutation of the updated submap. -/
private theorem normalize_eq_of_post_perm (hash : ByteArray → Hash32)
    {trie : Trie} {r : Hash32} {nodes : List ByteArray} {writes : List (ByteArray × ByteArray)}
    (hroot : root hash trie = .ok r) (hcover : updateWitness hash trie writes ⊆ nodes)
    (hcross : ¬ WitnessCrossCollision hash trie r nodes) (pre : List Nibble)
    (oc nc : Vector (Option Child) 16) {updated : List (List Nibble × ByteArray)} :
    let old := witnessSubmap (witnessPathEntries hash trie.secured trie.data) pre
    let post := witnessSubmap (witnessPathEntries hash trie.secured
      (setPairs (trie.data ++ writes))) pre
    post.Perm updated → Honest old pre.length → Honest updated pre.length →
    (∀ i : Nibble, Represents hash (sub old pre.length i) (pre.length + 1) oc[i]) →
    (∀ i : Nibble, HeldHashInTrie hash trie (sub old pre.length i) (pre.length + 1) oc[i]) →
    (∀ i : Nibble, Represents hash (sub updated pre.length i) (pre.length + 1) nc[i] ∧
      ∀ d : Hash32, nc[i] = some (.held (.bytes ⟨d.toArray⟩)) →
        oc[i] = nc[i] ∧ patricialize hash (sub updated pre.length i) (pre.length + 1) =
          patricialize hash (sub old pre.length i) (pre.length + 1)) →
    ¬(endValue old pre.length = endValue updated pre.length ∧ oc.toArray = nc.toArray) →
    normalize hash (readSet hash r nodes) nc (endValue updated pre.length) =
      ((patricialize hash updated pre.length).map (·.map Child.node)).mapError
        WitnessError.rlp := by
  intro old post hp ho hu hrep hheld hnew hchanged
  have honest := honest_perm_complete hp.symm hu
  have hsub : ∀ i, (sub post pre.length i).Perm (sub updated pre.length i) :=
    fun i => hp.filter (fun e : List Nibble × ByteArray => decide (e.1[pre.length]? = some i))
  have hend : endValue post pre.length = endValue updated pre.length :=
    branchValue_perm hp honest.distinct
  rw [← hend, ← patricialize_perm hash hp honest.distinct]
  refine (normalize_updated_of_cover hash hroot hcover pre oc nc ho honest hrep
    (fun i => represents_perm hash (hsub i).symm (honest_sub hu i).distinct (hnew i).1)
    hheld ?_ ?_).resolve_right hcross
  · intro i d heq
    obtain ⟨hsame, hpat⟩ := (hnew i).2 d heq
    exact ⟨hsame, (patricialize_perm hash (hsub i) (honest_sub honest i).distinct).trans hpat⟩
  · exact fun h => hchanged ⟨h.1.trans hend, h.2⟩

/-- Returning an unchanged child succeeds even when it stands for the empty trie. -/
private theorem unchanged_child_ne_error (child : Child) (err : WitnessError) :
    (match child with
     | .held (.bytes data) =>
       if data.size = 0 then Except.ok none else .ok (some child)
     | _ => .ok (some child)) ≠ .error err := by
  cases child with
  | node => simp
  | held item =>
    cases item <;> simp
    split <;> simp

  /-- A covered rebuild gives the updated child, a collision or RLP errors in both walks. -/
  theorem rebuild_complete (hash : ByteArray → Hash32) {trie : Trie} {r : Hash32}
      {nodes : List ByteArray} {writes : List (ByteArray × ByteArray)}
      (hroot : root hash trie = .ok r) (hkeys : (trie.data.map Prod.fst).Nodup)
      (hpaths : trie.secured = true →
        findKeyCollision hash (trie.data.map Prod.fst ++ writes.map Prod.fst) = none)
      (hcover : updateWitness hash trie writes ⊆ nodes)
      (parent : List Nibble) (i : Nibble) (fuel : Nat) :
      let before := witnessPathEntries hash trie.secured trie.data
      let pre := parent ++ [i]
      let obj := witnessSubmap before pre
      let edits := witnessSubmap (witnessPathEntries hash trie.secured (lastWrites writes)) pre
      let updated := applyPathWrites obj edits
      ∀ (parentNode : Option InternalNode) (children : Vector (Option Child) 16)
        (value : ByteArray),
        patricialize hash (witnessSubmap before parent) parent.length = .ok parentNode →
        (match parentNode with
         | none => Except.ok emptyBranchView
         | some n => branchView n) = .ok (children, value) →
        edits ≠ [] → longestPath edits - pre.length < fuel →
        let result := rebuildAt hash (readSet hash r nodes) fuel
          (children[i].getD (.held (.bytes .empty))) pre edits
        (∃ child, result = .ok child ∧ Represents hash updated pre.length child) ∨
          WitnessCrossCollision hash trie r nodes ∨
      (∃ err, result = .error (.rlp err)) ∧
            ∃ err, patricialize hash updated pre.length = .error err := by
    classical
    induction fuel generalizing parent i with
    | zero =>
      dsimp only
      intro parentNode children value hparent hview hedits hfuel
      omega
    | succ fuel ih =>
      let fuel := fuel + 1
      dsimp only
      let before := witnessPathEntries hash trie.secured trie.data
      let pre := parent ++ [i]
      let obj := witnessSubmap before pre
      let edits := witnessSubmap
        (witnessPathEntries hash trie.secured (lastWrites writes)) pre
      let updated := applyPathWrites obj edits
      obtain ⟨prepared, rootNode, hprepare, hrootNode⟩ :=
        prepareProof_root_node hash hroot
      have hrootBefore : patricialize hash
          (witnessPathEntries hash trie.secured trie.data) 0 = .ok rootNode := hrootNode
      change ∀ (parentNode : Option InternalNode) (children : Vector (Option Child) 16)
          (value : ByteArray),
          patricialize hash (witnessSubmap before parent) parent.length = .ok parentNode →
          (match parentNode with
           | none => Except.ok emptyBranchView
           | some n => branchView n) = .ok (children, value) →
          edits ≠ [] → longestPath edits - pre.length < fuel →
          (∃ child, rebuildAt hash (readSet hash r nodes) fuel
            (children[i].getD (.held (.bytes .empty))) pre edits = .ok child ∧
              Represents hash updated pre.length child) ∨
            WitnessCrossCollision hash trie r nodes ∨
            (∃ err, rebuildAt hash (readSet hash r nodes) fuel
              (children[i].getD (.held (.bytes .empty))) pre edits = .error (.rlp err)) ∧
              ∃ err, patricialize hash updated pre.length = .error err
      obtain ⟨hinjective, hpathKeys, hlast⟩ :=
        keyPath_injOn_and_nodup_of_no_collision hash hkeys hpaths
      obtain ⟨proof, hproof⟩ := getProof_ok hash hroot ⟨#[]⟩
      obtain ⟨_, _, _, _, _, _, _, _, honestBefore, _⟩ := honest_root hroot hproof hpathKeys
      have hbeforeHonest : Honest before 0 := honestBefore
      intro parentNode children value hparent hview hedits hfuel
      let parentObj := witnessSubmap before parent
      have hparentHonest : Honest parentObj parent.length := by
        exact honest_witnessSubmap hbeforeHonest parent
      have hparentRep : Represents hash parentObj parent.length (parentNode.map Child.node) := by
        cases parentNode with
        | none =>
          have hnil : parentObj = [] := by
            cases built_of_patricialize hash hparent with
            | none hnil => exact hnil
          change parentObj = []
          exact hnil
        | some node =>
          change patricialize hash parentObj parent.length = .ok (some node)
          exact hparent
      have hparentHeld : HeldHashInTrie hash trie parentObj parent.length
          (parentNode.map Child.node) := by
        cases parentNode <;> intro node encoded hpat hencode hchild <;> cases hchild
      have hparentChildren := (branch_view_children_represents hash hparentHonest hparent hview).2
      have hsubEq : obj = sub parentObj parent.length i := by
        exact witnessSubmap_succ_eq_sub (obj := before) (pre := parent) i
      have hrep : Represents hash obj pre.length children[i] := by
        rw [hsubEq]
        simpa [pre] using hparentChildren i
      have hpre : ∀ entry ∈ obj, pre <+: entry.1 := by
        intro entry hentry
        exact List.isPrefixOf_iff_prefix.mp (List.mem_filter.mp hentry).2
      have hwrites : ∀ entry ∈ edits, pre <+: entry.1 := by
        intro entry hentry
        exact List.isPrefixOf_iff_prefix.mp (List.mem_filter.mp hentry).2
      have heditsDistinct : (edits.map Prod.fst).Nodup :=
        (List.filter_sublist.map Prod.fst).nodup hlast
      rcases rebuildAt_eq_step_or_patricialize hash (readSet hash r nodes) fuel
          (honest_witnessSubmap hbeforeHonest pre) hpre hwrites heditsDistinct hrep with
        hbranch | hsmall
      case inr =>
        rw [hsmall]
        cases hp : patricialize hash (applyPathWrites obj edits) pre.length with
        | error e => exact .inr (.inr ⟨⟨e, rfl⟩, e, rfl⟩)
        | ok n =>
          refine .inl ⟨n.map Child.node, rfl, ?_⟩
          cases n with
          | none =>
            cases built_of_patricialize hash hp with
            | none hnil => exact hnil
          | some node => exact hp
      have hbelow : ∀ budget path below,
          proofBelow hash budget obj pre.length path = .ok below →
            ∀ encoded ∈ below, encoded ∈ trieNodes hash trie := by
        intro budget path below hbelow'
        exact proofBelow_witnessSubmap_mem_trieNodes hash trie hbeforeHonest hrootBefore
          (witnessPathEntries_proofBelow_mem_trieNodes hash hroot hkeys) pre hbelow'
      have hheldOr : HeldHashInTrie hash trie obj pre.length children[i] ∨
          WitnessCrossCollision hash trie r nodes := by
        cases parentNode with
        | none =>
          have hviewEq : (children, value) = emptyBranchView := Except.ok.inj hview.symm
          have hchildren : children = Vector.replicate 16 none := by
            simpa [emptyBranchView] using congrArg Prod.fst hviewEq
          have hchild : children[i] = none := by simp [hchildren]
          rw [hchild]
          exact .inl (by intro node encoded hpat hencode hheld; cases hheld)
        | some node =>
          have hparentView : childBranchView (readSet hash r nodes)
              (.node node) =
              .ok (children, value) := by
            simpa [childBranchView, childBranchViewWith, readChildWith, Except.bind,
              Bind.bind, pure, Except.pure]
              using hview
          have hbelowParent : ∀ budget path below,
              proofBelow hash budget parentObj parent.length path = .ok below →
                ∀ encoded ∈ below, encoded ∈ trieNodes hash trie := by
            intro budget path below hbelow'
            exact proofBelow_witnessSubmap_mem_trieNodes hash trie hbeforeHonest hrootBefore
              (witnessPathEntries_proofBelow_mem_trieNodes hash hroot hkeys) parent hbelow'
          have hchildHeld := heldHashInTrie_of_childBranchView hash trie r nodes
            hparentHonest hparentRep hparentHeld hbelowParent hparentView i
          cases hchildHeld with
          | inl hchildHeld =>
            exact .inl (by simpa [hsubEq, pre, List.length_append] using hchildHeld)
          | inr hcollision =>
            exact .inr hcollision
      cases hheldOr with
      | inr hcollision => exact .inr (Or.inl hcollision)
      | inl hheld =>
        cases hwrite : edits with
        | nil => exact (hedits (by simp [hwrite])).elim
        | cons write writesTail =>
          have hchildView := branchView_of_written_slot hash hroot hpathKeys hcover parent i
            hparent hview hedits
            (honest_witnessSubmap hbeforeHonest pre) hrep hheld
          cases hchildView with
          | inr hcollision => exact .inr (Or.inl hcollision)
          | inl hchildView =>
            rcases hchildView with ⟨childNode, view, hchildPat, hchildBranch, hchildRead⟩
            rcases view with ⟨oldChildren, oldValue⟩
            let below : Nibble → List (List Nibble × ByteArray) := fun nibble =>
              (write :: writesTail).filter fun entry =>
                match entry.1.drop pre.length with
                | next :: _ => next = nibble
                | [] => false
            have hchildFuel : ∀ j : Nibble, below j ≠ [] →
                longestPath (below j) - (pre ++ [j]).length < fuel - 1 := by
              intro j hj
              have hw : ∀ entry ∈ write :: writesTail, pre <+: entry.1 := hwrite ▸ hwrites
              simp only [List.length_append, List.length_singleton]
              exact longestPath_filter_sub_lt_fuel (nibble := j) hw hj
                (by rw [← hwrite]; simpa [fuel] using hfuel)
            let newValue : ByteArray :=
              match (write :: writesTail).find? (fun entry => entry.1 == pre) with
              | some (_, value) => value
              | none => oldValue
            let f : Nibble → Except WitnessError (Option Child) := fun nibble =>
              if (below nibble).isEmpty = true then
                .ok oldChildren[nibble]
              else
                rebuildAt hash (readSet hash r nodes) (fuel - 1)
                  (oldChildren[nibble].getD (.held (.bytes .empty)))
                  (pre ++ [nibble]) (below nibble)
            let step : Vector (Option Child) 16 → Except WitnessError (Option Child) := by
              classical
              exact fun newChildren =>
                if decide (oldValue = newValue) &&
                    decide (oldChildren.toArray = newChildren.toArray) then
                  match children[i].getD (.held (.bytes .empty)) with
                  | .held (.bytes data) =>
                    if data.size = 0 then .ok none
                    else .ok (some (children[i].getD (.held (.bytes .empty))))
                  | _ => .ok (some (children[i].getD (.held (.bytes .empty))))
                else normalize hash (readSet hash r nodes) newChildren newValue
            have hrebuiltStep : rebuildAt hash (readSet hash r nodes) fuel
                (children[i].getD (.held (.bytes .empty))) pre (write :: writesTail) =
                (do
                  let newChildren ← (mapMVector f (List.finRange 16) :
                    Except WitnessError (Vector (Option Child) 16))
                  step newChildren) := by
              rw [hwrite] at hbranch
              rw [hbranch]
              simp only [fuel, rebuildStep, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
              rw [hchildRead]
              dsimp [f, below, step, newValue]
              rfl
            generalize hreb : rebuildAt hash (readSet hash r nodes) fuel
                (children[i].getD (.held (.bytes .empty))) pre edits = result
            rw [hwrite, hrebuiltStep] at hreb
            cases hmap : (mapMVector f (List.finRange 16) :
                Except WitnessError (Vector (Option Child) 16)) with
            | error err =>
              have hresult : result = .error err := by
                rw [hmap] at hreb
                simp only [Except.bind, Bind.bind] at hreb
                exact hreb.symm
              have hmapTyped : mapMVector f (List.finRange 16) = .error err := by
                exact hmap
              obtain ⟨nibble, hmem, hchildError⟩ :=
                error_mem_of_mapMVector_error f hmapTyped
              have hbelowEdits :
                  witnessSubmap (witnessPathEntries hash trie.secured (lastWrites writes))
                    (pre ++ [nibble]) = below nibble := by
                rw [witnessSubmap_succ_eq_sub]
                change sub edits pre.length nibble = below nibble
                rw [hwrite]
                exact path_filter_eq_drop_filter pre.length nibble
              have hnonempty : below nibble ≠ [] := by
                intro hempty
                have hbad : f nibble = .ok oldChildren[nibble] := by simp [f, hempty]
                rw [hchildError] at hbad
                cases hbad
              have hchildResult := ih pre nibble childNode oldChildren oldValue
                hchildPat hchildBranch (by rw [hbelowEdits]; exact hnonempty)
                (by rw [hbelowEdits]; simpa [fuel] using hchildFuel nibble hnonempty)
              have hchildRebuildError' :
                  rebuildAt hash (readSet hash r nodes) (fuel - 1)
                    (oldChildren[nibble].getD (.held (.bytes .empty)))
                    (pre ++ [nibble])
                    (witnessSubmap (witnessPathEntries hash trie.secured (lastWrites writes))
                      (pre ++ [nibble])) = .error err := by
                rw [hbelowEdits]
                simpa only [f, below, hnonempty, List.isEmpty_iff, ↓reduceIte] using hchildError
              cases hchildResult with
              | inl hsuccess =>
                rcases hsuccess with ⟨_, hbad, _⟩
                cases hchildRebuildError'.symm.trans hbad
              | inr hchildResult =>
                cases hchildResult with
                | inl hcollision => exact .inr (Or.inl hcollision)
                | inr hrlp =>
                  rcases hrlp with ⟨⟨childError, hchildRlp⟩, hpost⟩
                  have herr := Except.error.inj (hchildRebuildError'.symm.trans hchildRlp)
                  have hsubObj :
                      witnessSubmap before (pre ++ [nibble]) = sub obj pre.length nibble := by
                    simpa [obj] using witnessSubmap_succ_eq_sub (obj := before) (pre := pre) nibble
                  rcases hpost with ⟨postError, hpost⟩
                  have hpost' : patricialize hash
                      (applyPathWrites (sub obj pre.length nibble) (below nibble))
                      (pre.length + 1) = .error postError := by
                    rw [hsubObj, hbelowEdits] at hpost
                    simpa [List.length_append] using hpost
                  have hparentChild :
                      patricialize hash
                        (sub (applyPathWrites obj edits) pre.length nibble)
                        (pre.length + 1) = .error postError := by
                    have hperm := applyPathWrites_sub_perm (obj := obj) (writes := edits)
                      pre.length nibble
                    have hpatPerm := patricialize_perm hash hperm
                      (honest_sub (honest_applyPathWrites hpre hwrites) nibble).distinct
                    have hfilter :
                        edits.filter (fun entry =>
                          match entry.1.drop pre.length with
                          | next :: _ => next = nibble
                          | [] => false) = below nibble := by
                      simp [below, hwrite]
                    have hpostFilter : patricialize hash
                        (applyPathWrites (sub obj pre.length nibble)
                          (edits.filter fun entry =>
                            match entry.1.drop pre.length with
                            | next :: _ => next = nibble
                            | [] => false))
                        (pre.length + 1) = .error postError := by
                      simpa [hfilter] using hpost'
                    exact hpatPerm.trans hpostFilter
                  have hparentError := parent_error_of_sub_error hash
                    (honest_applyPathWrites hpre hwrites) hparentChild
                  obtain ⟨childError, herr⟩ : ∃ childError, err = .rlp childError := ⟨_, herr⟩
                  refine .inr (Or.inr ⟨⟨childError, ?_⟩, ?_⟩)
                  · rw [hrebuiltStep, hmap]
                    simp only [Except.bind, Bind.bind]
                    simp [herr]
                  · simpa [updated, hwrite] using hparentError
            | ok newChildren =>
              let hlength : (List.finRange 16).length = 16 := by simp
              let typedChildren : Vector (Option Child) 16 := newChildren.cast hlength
              have hmapTyped : mapMVector f (List.finRange 16) = .ok typedChildren := by
                convert hmap using 1
                congr 1
              rw [hmapTyped] at hreb
              cases hstepResult : step typedChildren with
              | ok child =>
                have hrebuiltOk : rebuildAt hash (readSet hash r nodes) fuel
                    (children[i].getD (.held (.bytes .empty))) pre (write :: writesTail) =
                    .ok child := by
                  rw [hrebuiltStep, hmap]
                  simp only [Except.bind, Bind.bind]
                  exact hstepResult
                have hrebuiltOk' : rebuildAt hash (readSet hash r nodes) fuel
                    (children[i].getD (.held (.bytes .empty))) pre edits =
                    .ok child := by
                  simpa [hwrite] using hrebuiltOk
                have hstrong := rebuild_represents_aux hash trie r nodes fuel
                  (honest_witnessSubmap hbeforeHonest pre) hpre hwrites heditsDistinct
                  (by simpa [fuel] using hfuel) hrep (Or.inr hedits) hheld hbelow hrebuiltOk'
                cases hstrong with
                | inl hsuccess => exact .inl ⟨child, hrebuiltOk, hsuccess.1⟩
                | inr hcross => exact .inr (Or.inl hcross)
              | error err =>
                by_cases hcross : WitnessCrossCollision hash trie r nodes
                · exact .inr (Or.inl hcross)
                have hvalues : ∀ j : Nibble, f j = .ok typedChildren[j] := by
                  intro j
                  have hj := mapMVector_ok (List.finRange 16) hmap j.val (by simp)
                  simpa [f, below, typedChildren, hlength] using hj
                have honest := honest_witnessSubmap hbeforeHonest pre
                have hhold := (branch_view_children_represents hash honest hchildPat hchildBranch).2
                have hheldChild := fun j =>
                  (heldHashInTrie_of_childBranchView hash trie r nodes honest hrep hheld
                    hbelow hchildRead j).resolve_right hcross
                have hnew := fun j => represents_of_rebuilt_slot hash trie r nodes
                  honest hpre hwrites heditsDistinct hchildPat hbelow hcross j
                  (slot := oldChildren[j]) (result := typedChildren[j]) (fuel := fuel - 1)
                  (hhold j) (hheldChild j) (by rw [hwrite]; exact hchildFuel j)
                  (by rw [hwrite]; exact hvalues j)
                have holdValue := (branch_view_children_represents hash honest
                  hchildPat hchildBranch).1
                have hend : endValue (applyPathWrites obj edits) pre.length = newValue := by
                  have hvalue := endValue_applyPathWrites honest hpre hwrites heditsDistinct
                  rw [hwrite] at hvalue
                  dsimp [newValue]
                  cases hfind : (write :: writesTail).find? (fun entry => entry.1 == pre) <;>
                    simpa only [hfind, hwrite, holdValue] using hvalue
                have hchanged : ¬(oldValue = newValue ∧
                    oldChildren.toArray = typedChildren.toArray) := by
                  rintro ⟨hv, hc⟩
                  apply unchanged_child_ne_error (children[i].getD (.held (.bytes .empty))) err
                  simpa only [step, hv, hc, decide_true, Bool.and_self, ↓reduceIte]
                    using hstepResult
                have hnorm := normalize_eq_of_post_perm hash hroot hcover hcross pre
                  oldChildren typedChildren (updated := applyPathWrites obj edits)
                  (post_witnessSubmap_perm hash hinjective pre)
                  honest (honest_applyPathWrites hpre hwrites) hhold hheldChild hnew
                  (fun h => hchanged ⟨holdValue.trans (h.1.trans hend), h.2⟩)
                rw [hend] at hnorm
                have hnormalizeError := hnorm.symm.trans (show
                    normalize hash (readSet hash r nodes) typedChildren newValue = .error err by
                  dsimp [step] at hstepResult
                  split at hstepResult
                  · next heq => exact (hchanged (by simpa using heq)).elim
                  · exact hstepResult)
                cases hpat : patricialize hash (applyPathWrites obj edits) pre.length with
                | ok node =>
                  simp [hpat, Except.map, Except.mapError] at hnormalizeError
                | error postError =>
                  have herr : err = .rlp postError := by
                    have heq : WitnessError.rlp postError = err := by
                      simpa [hpat, Except.map, Except.mapError] using hnormalizeError
                    exact heq.symm
                  refine .inr (Or.inr ⟨⟨postError, ?_⟩, ⟨postError, rfl⟩⟩)
                  rw [hrebuiltStep, hmapTyped, ← herr]
                  exact hstepResult

/-- A root retains its hash, agrees with the new trie, or fails with an RLP error in both walks. -/
private theorem root_rebuild_complete (hash : ByteArray → Hash32) {trie : Trie} {r : Hash32}
    {nodes : List ByteArray} {writes : List (ByteArray × ByteArray)}
    (hroot : root hash trie = .ok r) (hkeys : (trie.data.map Prod.fst).Nodup)
    (hpaths : trie.secured = true →
      findKeyCollision hash (trie.data.map Prod.fst ++ writes.map Prod.fst) = none)
    (hcover : updateWitness hash trie writes ⊆ nodes)
    (hcross : ¬ WitnessCrossCollision hash trie r nodes)
    (honest : Honest (witnessPathEntries hash trie.secured trie.data) 0)
    {rootNode : Option InternalNode} {old : Vector (Option Child) 16} {value : ByteArray}
    (hpat : patricialize hash (witnessPathEntries hash trie.secured trie.data) 0 = .ok rootNode)
    (hview : (match rootNode with
      | none => Except.ok emptyBranchView
      | some node => branchView node) = .ok (old, value))
    (hread : childBranchView (readSet hash r nodes)
      (.held (.bytes ⟨r.toArray⟩)) = .ok (old, value))
    (hedits : witnessPathEntries hash trie.secured (lastWrites writes) ≠ []) :
    let edits := witnessPathEntries hash trie.secured (lastWrites writes)
    let post := witnessPathEntries hash trie.secured (setPairs (trie.data ++ writes))
    let result := rebuild hash (readSet hash r nodes) (longestPath edits + 1)
      (.held (.bytes ⟨r.toArray⟩)) edits
    result = .ok (some (.held (.bytes ⟨r.toArray⟩))) ∨
      result = ((patricialize hash post 0).map (·.map Child.node)).mapError WitnessError.rlp ∨
      (∃ err, result = .error (.rlp err)) ∧ ∃ err, patricialize hash post 0 = .error err := by
  intro edits post result
  let before := witnessPathEntries hash trie.secured trie.data
  let updated := applyPathWrites before edits
  obtain ⟨hinj, _, hd⟩ := keyPath_injOn_and_nodup_of_no_collision hash hkeys hpaths
  have hnil : ∀ obj, witnessSubmap obj [] = obj := by
    intro obj
    simp [witnessSubmap]
  have hperm : post.Perm updated := by
    simpa only [hnil] using post_witnessSubmap_perm hash hinj []
  have hp : ∀ e ∈ before, [] <+: e.1 := fun _ _ => List.nil_prefix
  have hw : ∀ e ∈ edits, [] <+: e.1 := fun _ _ => List.nil_prefix
  have hu : Honest updated 0 := honest_applyPathWrites hp hw
  have hn := honest_perm_complete hperm.symm hu
  have ho := (branch_view_children_represents hash honest hpat hview).2
  have hwhole := witnessPathEntries_proofBelow_mem_trieNodes hash hroot hkeys
  have hheld : ∀ i : Nibble, HeldHashInTrie hash trie (sub before 0 i) 1 old[i] := by
    cases rootNode with
    | none =>
      have he : old = Vector.replicate 16 none := congrArg Prod.fst (Except.ok.inj hview.symm)
      intro i n encoded _ _ h
      simp [he] at h
    | some node =>
      intro i
      exact (heldHashInTrie_of_childBranchView hash trie r nodes honest
        (slot := some (.node node)) hpat (by intro _ _ _ _ h; cases h) hwhole
        (by simpa [childBranchView, childBranchViewWith, readChildWith, Except.bind,
          Bind.bind, pure, Except.pure]
          using hview) i).resolve_right hcross
  let below := fun i : Nibble => edits.filter fun entry =>
    match entry.1.drop 0 with
    | next :: _ => next = i
    | [] => false
  let f := fun i : Nibble =>
    if (below i).isEmpty then Except.ok old[i]
    else rebuildAt hash (readSet hash r nodes) (longestPath edits)
      (old[i].getD (.held (.bytes .empty))) [i] (below i)
  -- A child that keeps its hash must still represent the same subtree.
  have hchild : ∀ i : Nibble,
      (∃ c, f i = .ok c ∧ Represents hash (sub post 0 i) 1 c ∧
        ∀ d : Hash32, c = some (.held (.bytes ⟨d.toArray⟩)) →
          old[i] = c ∧ patricialize hash (sub post 0 i) 1 =
            patricialize hash (sub before 0 i) 1) ∨
      (∃ e, f i = .error (.rlp e)) ∧ ∃ e, patricialize hash (sub post 0 i) 1 = .error e := by
    intro i
    have hs : (sub post 0 i).Perm (sub updated 0 i) := by
      unfold sub
      exact List.Perm.filter _ hperm
    have hdist := (honest_sub hn i).distinct
    by_cases he : below i = []
    · have perm := hs.trans (sub_perm_of_no_writes (writes := edits) i honest hp he)
      exact .inl ⟨old[i], by simp [f, he], represents_perm hash perm.symm
        (honest_sub honest i).distinct (ho i), fun _ _ =>
          ⟨rfl, patricialize_perm hash perm hdist⟩⟩
    have hf := longestPath_filter_sub_lt_fuel (fuel := longestPath edits) (nibble := i) hw he
      (Nat.lt_succ_self _)
    have hsub : witnessSubmap before [i] = sub before 0 i := by
      simpa only [hnil, List.nil_append, List.length_nil] using
        witnessSubmap_succ_eq_sub (obj := before) (pre := []) i
    have hbelow : witnessSubmap edits [i] = below i := by
      rw [show below i = sub edits 0 i from (path_filter_eq_drop_filter 0 i).symm]
      simpa only [hnil, List.nil_append, List.length_nil] using
        witnessSubmap_succ_eq_sub (obj := edits) (pre := []) i
    have perm := hs.trans (applyPathWrites_sub_perm (obj := before) (writes := edits) 0 i)
    have hcall := rebuild_complete hash hroot hkeys hpaths hcover [] i (longestPath edits)
      rootNode old value (by rw [hnil]; exact hpat) hview
      (by rw [List.nil_append, hbelow]; exact he) (by rw [List.nil_append, hbelow]; exact hf)
    dsimp only [List.nil_append] at hcall
    rw [hsub, hbelow] at hcall
    simp only [f, List.isEmpty_iff, he, ↓reduceIte]
    rcases hcall with ⟨c, hc, hr⟩ | hcollision | ⟨herr, e, hpost⟩
    · have hstrong := (rebuild_represents_aux hash trie r nodes (longestPath edits)
        (obj := sub before 0 i) (writes := below i) (pre := [i]) (slot := old[i])
        (honest_sub honest i) (prefix_sub hp) (prefix_below hw)
        ((List.filter_sublist.map Prod.fst).nodup hd) hf (ho i) (.inr he) (hheld i)
        (fun _ _ _ => proofBelow_sub_mem_trieNodes hash trie honest hpat hwhole i)
        hc).resolve_right hcross
      refine .inl ⟨c, hc, represents_perm hash perm.symm
        (honest_perm_complete perm (honest_sub hn i)).distinct hr, ?_⟩
      intro d h
      have same := rebuild_held_hash_eq_input hash (readSet hash r nodes)
        (slot := old[i]) (hc.trans (congrArg Except.ok h))
      exact ⟨same.trans h.symm, (patricialize_perm hash perm hdist).trans
        (hstrong.2 (h.trans same.symm))⟩
    · exact (hcross hcollision).elim
    · exact .inr ⟨herr, e, (patricialize_perm hash perm hdist).trans hpost⟩
  have hv : endValue post 0 = (match edits.find? (fun e => e.1 == []) with
      | some (_, v) => v | none => value) := by
    rw [(branch_view_children_represents hash honest hpat hview).1]
    exact (branchValue_perm hperm hn.distinct).trans
      (endValue_applyPathWrites honest hp hw hd)
  have hform : result = (do
      let children ← mapMVector f (List.finRange 16)
      if value = endValue post 0 ∧ old.toArray = children.toArray then
        return some (.held (.bytes ⟨r.toArray⟩))
      normalize hash (readSet hash r nodes) children (endValue post 0)) := by
    have he : edits.isEmpty ≠ true := fun h => hedits (List.isEmpty_iff.mp h)
    simp only [result, rebuild_root_step, rebuildStep, he, ↓reduceIte, hread,
      Bind.bind, Except.bind, pure, Except.pure, hv, Bool.and_eq_true, decide_eq_true_eq,
      size_hashBytes, Nat.succ_ne_zero]
    rfl
  rw [hform]
  cases hm : mapMVector f (List.finRange 16) with
  | error err =>
    obtain ⟨i, _, hi⟩ := error_mem_of_mapMVector_error f hm
    rcases hchild i with ⟨_, h, _⟩ | ⟨⟨e, h⟩, e', hp'⟩
    · cases hi.symm.trans h
    · exact .inr (.inr ⟨⟨e,
      by simp [Bind.bind, Except.bind, Except.error.inj (hi.symm.trans h)]⟩,
        parent_error_of_sub_error hash (i := i) hn hp'⟩)
  | ok children =>
    simp only [Bind.bind, Except.bind, pure, Except.pure]
    split
    · exact .inl rfl
    next changed =>
      have hc : ∀ i : Nibble, Represents hash (sub post 0 i) 1 children[i] ∧
          ∀ d : Hash32, children[i] = some (.held (.bytes ⟨d.toArray⟩)) →
            old[i] = children[i] ∧
              patricialize hash (sub post 0 i) 1 = patricialize hash (sub before 0 i) 1 := by
        intro i
        have hi : f i = .ok children[i] := by
          simpa using mapMVector_ok (List.finRange 16) hm i.val (by simp)
        rcases hchild i with ⟨c, h, hrep⟩ | ⟨⟨_, h⟩, _⟩
        · rw [Except.ok.inj (hi.symm.trans h)]
          exact hrep
        · cases hi.symm.trans h
      have norm := normalize_updated_of_cover hash hroot hcover [] old children
      simp only [hnil, List.length_nil] at norm
      rw [(branch_view_children_represents hash honest hpat hview).1] at changed
      exact .inr (.inl ((norm honest hn ho (fun i => (hc i).1) hheld
        (fun i => (hc i).2) changed).resolve_right hcross))

/-- A covering witness gives the post-state root, a collision or RLP errors in both walks. -/
theorem witnessUpdate_complete (hash : ByteArray → Hash32) {trie : Trie} {r : Hash32}
    {nodes : List ByteArray} {writes : List (ByteArray × ByteArray)}
    (hroot : root hash trie = .ok r) (hkeys : (trie.data.map Prod.fst).Nodup)
    (hcover : updateWitness hash trie writes ⊆ nodes) :
    let result := witnessUpdate hash r trie.secured nodes writes
    let post := root hash ⟨trie.secured, setPairs (trie.data ++ writes)⟩
    (∃ r', result = .ok r' ∧ post = .ok r') ∨ WitnessCrossCollision hash trie r nodes ∨
      (trie.secured = true ∧ ∃ pair,
        findKeyCollision hash (trie.data.map Prod.fst ++ writes.map Prod.fst) = some pair ∧
        IsCollision hash pair) ∨
      (∃ err, result = .error (.rlp err)) ∧ ∃ err, post = .error (.rlp err) := by
  intro result post
  -- Soundness settles every successful update, including one that retains the root hash.
  cases hu : witnessUpdate hash r trie.secured nodes writes with
  | ok r' =>
    rcases witnessUpdate_sound hash hroot hkeys hu with h | h | h
    · exact .inl ⟨r', hu, h⟩
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h))
  | error err =>
    have hresult : result = .error err := hu
    by_cases hpaths : trie.secured = true →
        findKeyCollision hash (trie.data.map Prod.fst ++ writes.map Prod.fst) = none
    case neg =>
      obtain ⟨hs, hn⟩ := Classical.not_imp.mp hpaths
      obtain ⟨pair, hpair⟩ := Option.ne_none_iff_exists'.mp hn
      exact .inr (.inr (.inl ⟨hs, pair, hpair, findKeyCollision_valid hash _ hpair⟩))
    by_cases hcross : WitnessCrossCollision hash trie r nodes
    · exact .inr (.inl hcross)
    have hfind : findCrossCollision hash (trieNodes hash trie)
        ((readSet hash r nodes).map Prod.snd) = none := by
      cases h : findCrossCollision hash (trieNodes hash trie)
          ((readSet hash r nodes).map Prod.snd) with
      | none => rfl
      | some pair => exact (hcross ⟨pair, h, findCrossCollision_valid hash h⟩).elim
    let edits := witnessPathEntries hash trie.secured (lastWrites writes)
    let after := witnessPathEntries hash trie.secured (setPairs (trie.data ++ writes))
    simp only [witnessUpdate, lookupIndexed_witnessIndex] at hu
    change (do
      match ← rebuild hash (readSet hash r nodes) (longestPath edits + 1)
          (.held (.bytes ⟨r.toArray⟩)) edits with
      | none => return emptyTrieRoot hash
      | some (.held _) => return r
      | some (.node n) => (encode (unencoded (some n))).map hash |>.mapError .rlp) =
        .error err at hu
    have he : edits ≠ [] := by
      intro he
      simp [he, rebuild_root_step, rebuildStep, Bind.bind, Except.bind, pure, Except.pure] at hu
    -- Any written key supplies the root unless the empty root supplies its own encoding.
    obtain ⟨w, hw, _⟩ := edits_have_source (hash := hash) (secured := trie.secured)
      (writes := writes) (pre := []) (by simpa [witnessSubmap] using he)
    obtain ⟨proof, hproof⟩ := getProof_ok hash hroot w.1
    obtain ⟨node, encoded, below, hp, henc, hr, hlist, _, honest, _⟩ :=
      honest_root hroot hproof (keyPath_injOn_and_nodup_of_no_collision hash hkeys hpaths).2.1
    have hlookup : lookupNode (readSet hash r nodes) (.bytes ⟨r.toArray⟩) =
        .ok (unencoded node) := by
      have hd := (decode_eq_ok_iff _ _).mpr henc
      by_cases hempty : encoded = ⟨#[0x80]⟩
      · rw [hr, hempty]
        rw [hempty] at hd
        simp only [readSet, emptyTrieRoot, ↓reduceIte, List.map_cons, lookupNode,
          size_hashBytes, Nat.succ_ne_zero, List.find?_cons, Vector.toList, beq_self_eq_true,
          hd, Except.mapError]
      have hm : encoded ∈ updateWitness hash trie writes :=
        (mem_updateWitness_iff hash writes encoded hroot hkeys).mpr
          ⟨hempty, .inl ⟨w, hw, proof, hproof, by simp [hlist]⟩⟩
      have hpair : (hash encoded, encoded) ∈ readSet hash r nodes := by
        unfold readSet
        apply List.mem_map.mpr
        exact ⟨encoded, by split <;> simp [hcover hm], rfl⟩
      have h := lookupNode_readSet_of_mem hash r nodes (trieNodes hash trie)
        (updateWitness_subset_trieNodes hash trie writes hm) hpair
        ((findCrossCollision_eq_none_iff hash).mp hfind) hd
      rwa [← hr] at h
    have hread : readChild (readSet hash r nodes) (.held (.bytes ⟨r.toArray⟩)) = .ok node := by
      cases node with
      | none =>
        simp [readChild, readChildWith, hlookup, unencoded, Except.mapError, Bind.bind, Except.bind,
          pure, Except.pure]
      | some n =>
        have hd := decodeNode_unencoded_of_patricialize hash hp
        obtain ⟨items, hi⟩ : ∃ items, unencoded (some n) = .list items := by
          cases n <;> simp [unencoded]
        rw [hi] at hd
        simp [readChild, readChildWith, hlookup, hi, hd, Except.mapError, Bind.bind,
          Except.bind, pure,
          Except.pure]
    obtain ⟨old, value, hview⟩ : ∃ old value, (match node with
        | none => Except.ok emptyBranchView
        | some n => branchView n) = .ok (old, value) := by
      cases node with
      | none => exact ⟨_, _, rfl⟩
      | some n =>
        obtain ⟨children, hv, _⟩ := branchView_of_patricialize hash honest hp
        exact ⟨_, _, hv⟩
    have hv : childBranchView (readSet hash r nodes) (.held (.bytes ⟨r.toArray⟩)) =
        .ok (old, value) := by
      cases node <;> simpa only [childBranchView, childBranchViewWith,
        ← readChild.eq_def, hread, Bind.bind, Except.bind, pure,
        Except.pure] using hview
    have hpost : post = (do
        let n ← (patricialize hash after 0).mapError TrieError.rlp
        let bytes ← (encode (unencoded n)).mapError TrieError.rlp
        return hash bytes) := by
      dsimp only [post]
      rw [root_eq, prepareData_eq_keyPath hash trie.secured
        (fun _ h => size_ne_zero_of_mem_setPairs h)]
      rfl
    refine .inr (.inr (.inr ?_))
    rw [hpost]
    rcases root_rebuild_complete hash hroot hkeys hpaths hcover hcross honest hp hview hv he
      with same | changed | ⟨⟨e, h⟩, e', h'⟩
    · rw [same] at hu
      simp [Bind.bind, Except.bind, pure, Except.pure] at hu
    · rw [changed] at hu
      cases hpat : patricialize hash after 0 with
      | error e =>
        rw [hpat] at hu
        exact ⟨⟨e, hresult.trans hu.symm⟩, e, rfl⟩
      | ok n =>
        rw [hpat] at hu
        cases n with
        | none => cases hu
        | some n =>
          change ((encode (unencoded (some n))).map hash).mapError WitnessError.rlp =
            .error err at hu
          cases henc' : encode (unencoded (some n)) with
          | ok bytes => rw [henc'] at hu; cases hu
          | error e =>
            rw [henc'] at hu
            exact ⟨⟨e, hresult.trans hu.symm⟩, e, by
              simp [Bind.bind, Except.bind, Except.mapError, henc']⟩
    · rw [h] at hu
      rw [h']
      exact ⟨⟨e, hresult.trans hu.symm⟩, e', rfl⟩

/-- The full witness gives the post-state root, a collision or RLP errors in both walks. -/
theorem witnessUpdate_whole (hash : ByteArray → Hash32) {trie : Trie} {r : Hash32}
    {nodes : List ByteArray} {writes : List (ByteArray × ByteArray)}
    (hroot : root hash trie = .ok r) (hkeys : (trie.data.map Prod.fst).Nodup)
    (hwhole : nodes = trieNodes hash trie) :
    let result := witnessUpdate hash r trie.secured nodes writes
    let post := root hash ⟨trie.secured, setPairs (trie.data ++ writes)⟩
    (∃ r', result = .ok r' ∧ post = .ok r') ∨ WitnessCrossCollision hash trie r nodes ∨
      (trie.secured = true ∧ ∃ pair,
        findKeyCollision hash (trie.data.map Prod.fst ++ writes.map Prod.fst) = some pair ∧
        IsCollision hash pair) ∨
      (∃ err, result = .error (.rlp err)) ∧ ∃ err, post = .error (.rlp err) := by
  subst nodes
  exact witnessUpdate_complete hash hroot hkeys (updateWitness_subset_trieNodes hash trie writes)

end EthLib.Execution.Trie
