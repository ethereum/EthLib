module

public import EthLib.Consensus.Transition.Operations
import EthLib.Base.Proofs.Uint64
import EthLib.Consensus.Proofs.Participation

/-!
# Proofs: merging overlapping attester participation runs

Two checked attester flag runs over overlapping validator lists determine any combined run.

The merged reward numerator satisfies inclusion-exclusion with the overlap run.

Each participation entry is read from the left run on its indices and from the right run elsewhere.
-/

@[expose] public section

namespace EthLib.Consensus

open EthLib.Base
open EthLib.Base.Uint64
open EthLib.Serialization.Ssz


variable {preset : Preset} {fork : Fork} {state : BeaconState preset fork}
  {total : Gwei} {earned : List UInt64} {i j : ValidatorIndex}

private abbrev Flag := Fin PARTICIPATION_FLAG_WEIGHTS.length

private theorem shiftOne {x y : ParticipationFlags} {a b : Gwei} {f : Flag}
    (ok : addFlagReward state total earned i (x,a) f = .ok (y,b)) :
    a.toNat ≤ b.toNat ∧ ∀ c d : Gwei, a.toNat + d.toNat = b.toNat + c.toNat →
      addFlagReward state total earned i (x,c) f = .ok (y,d) := by
  unfold addFlagReward at *
  dsimp only at *
  split at ok
  · rename_i h
    cases r : liftAccessor (getBaseReward state total i) with
    | error e => simp [r,bind,Except.bind] at ok
    | ok reward =>
      simp only [r,bind,Except.bind] at ok
      cases m : liftAccessor (liftArith (mulChecked reward PARTICIPATION_FLAG_WEIGHTS[f])) with
      | error e => rw [m] at ok; contradiction
      | ok w =>
        rw [m] at ok
        simp only [liftAccessor,liftArith,Except.mapError,pure,Except.pure] at ok
        cases e : addChecked a w with
        | error er => simp [e] at ok
        | ok sum =>
          simp [e] at ok
          obtain ⟨rfl,rfl⟩ := ok
          have eq := (addChecked_ok_iff.mp e).2
          refine ⟨by omega,fun c d same => ?_⟩
          have e' : addChecked c w = .ok d :=
            addChecked_ok_iff.mpr ⟨by have := d.toNat_lt; omega, by omega⟩
          rw [ite_eq_left h]
          simp only [bind, Except.bind, m]
          simp only [liftAccessor,liftArith,Except.mapError,e',pure,Except.pure]
  · rename_i h
    change Except.ok (ε := TransitionError) (x,a) = .ok (y,b) at ok
    cases ok
    refine ⟨Nat.le_refl _,fun c d same => ?_⟩
    rw [ite_eq_right h, show c = d from UInt64.toNat_inj.mp (by omega)]
    rfl

private theorem shift {fs : List Flag} {x y : ParticipationFlags} {a b : Gwei}
    (ok : fs.foldlM (addFlagReward state total earned i) (x,a) = .ok (y,b)) :
    a.toNat ≤ b.toNat ∧ ∀ c d : Gwei, a.toNat + d.toNat = b.toNat + c.toNat →
      fs.foldlM (addFlagReward state total earned i) (x,c) = .ok (y,d) := by
  induction fs generalizing x a with
  | nil =>
    cases ok
    refine ⟨Nat.le_refl _,fun c d h => ?_⟩
    rw [show c = d from UInt64.toNat_inj.mp (by omega)]
    rfl
  | cons f fs ih =>
    rw [List.foldlM_cons] at ok
    cases step : addFlagReward state total earned i (x,a) f with
    | error e => simp [step,bind,Except.bind] at ok
    | ok out =>
      obtain ⟨z,n⟩ := out
      rw [step] at ok
      obtain ⟨grow,one⟩ := shiftOne step
      obtain ⟨more,rest⟩ := ih (x := z) (a := n) ok
      refine ⟨by omega,fun c d same => ?_⟩
      let mid := (n.toNat - a.toNat + c.toNat).toUInt64
      have val : mid.toNat = n.toNat - a.toNat + c.toNat := by
        simp only [mid,Nat.toUInt64]
        exact Nat.mod_eq_of_lt (by have := d.toNat_lt; omega)
      rw [List.foldlM_cons,one c mid (by omega)]
      exact rest mid d (by omega)

private abbrev Pair (p : Preset) (k : Fork) := EpochParticipation p k × Gwei

private theorem commute {u v w : Pair preset fork}
    (left : addAttesterFlags state total earned u i = .ok v)
    (right : addAttesterFlags state total earned v j = .ok w) :
    ∃ z, addAttesterFlags state total earned u j = .ok z ∧
      addAttesterFlags state total earned z i = .ok w := by
  by_cases e : i = j
  · exact ⟨v,e ▸ left,e.symm ▸ right⟩
  have ne : i.toNat ≠ j.toNat := fun h => e (UInt64.toNat_inj.mp h)
  obtain ⟨p,a⟩ := u
  unfold addAttesterFlags at *
  dsimp only at *
  split at left
  case isFalse => contradiction
  rename_i hi
  let fs := List.finRange PARTICIPATION_FLAG_WEIGHTS.length
  cases l : fs.foldlM (addFlagReward state total earned i) (p.data[i.toNat],a) with
  | error e => simp [fs] at l; simp [l,bind,Except.bind] at left
  | ok out =>
    obtain ⟨fi,b⟩ := out
    rw [l] at left
    cases left
    simp only [Array.size_set,bind,Except.bind,pure,Except.pure] at right
    split at right
    case isFalse => contradiction
    rename_i hj
    have hp : j.toNat < p.data.size := by simpa using hj
    rw [Array.getElem_set_ne hi hp ne] at right
    cases r : fs.foldlM (addFlagReward state total earned j) (p.data[j.toNat],b) with
    | error e => rw [r] at right; contradiction
    | ok out =>
      obtain ⟨fj,d⟩ := out
      rw [r] at right
      cases right
      obtain ⟨ab,ls⟩ := shift l
      obtain ⟨bd,rs⟩ := shift r
      let c := (d.toNat - b.toNat + a.toNat).toUInt64
      have val : c.toNat = d.toNat - b.toNat + a.toNat := by
        simp only [c,Nat.toUInt64]
        exact Nat.mod_eq_of_lt (by have := d.toNat_lt; omega)
      refine ⟨(⟨p.data.set j.toNat fj hp, by simpa using p.bound⟩,c),?_,?_⟩
      · rw [dite_eq_left hp,rs a c (by omega)]
        rfl
      · simp only [Array.size_set,hi,↓reduceDIte]
        rw [Array.getElem_set_ne hp hi (Ne.symm ne),ls c d (by omega)]
        simp only [bind,Except.bind,pure,Except.pure,Array.set_comm fj fi (Ne.symm ne)]

private theorem reorder {xs ys : List ValidatorIndex}
    (perm : xs.Perm ys) {u v : Pair preset fork}
    (ok : xs.foldlM (addAttesterFlags state total earned) u = .ok v) :
    ys.foldlM (addAttesterFlags state total earned) u = .ok v := by
  induction perm generalizing u with
  | nil => exact ok
  | trans _ _ a b => exact b (a ok)
  | cons x _ ih =>
    rw [List.foldlM_cons] at ok ⊢
    cases e : addAttesterFlags state total earned u x with
    | error er => rw [e] at ok; contradiction
    | ok mid => rw [e] at ok; exact ih ok
  | swap x y tail =>
    simp only [List.foldlM_cons] at ok ⊢
    cases a : addAttesterFlags state total earned u y with
    | error er => rw [a] at ok; contradiction
    | ok mid =>
      rw [a] at ok
      simp only [bind, Except.bind] at ok
      cases b : addAttesterFlags state total earned mid x with
      | error er => rw [b] at ok; contradiction
      | ok later =>
        obtain ⟨z,h,g⟩ := commute a b
        rw [b] at ok
        simp only [h,g,bind,Except.bind]
        exact ok


/-- Adding a flag keeps every flag that was already set. -/
private theorem hasFlag_addFlag_of_hasFlag {flags : ParticipationFlags} {a b : UInt64}
    (h : hasFlag flags a = true) : hasFlag (addFlag flags b) a = true := by
  simp only [hasFlag, addFlag, beq_iff_eq] at h ⊢
  have hbv := congrArg UInt8.toBitVec h
  apply UInt8.toBitVec_inj.mp
  simp only [UInt8.toBitVec_and, UInt8.toBitVec_or] at hbv ⊢
  ext k
  have hk := congrArg (fun v => v[k]) hbv
  simp only [BitVec.getElem_and, BitVec.getElem_or] at hk ⊢
  cases hf : (flagBit a).toBitVec[k] <;> simp_all

/-- One reward step keeps every already-set flag and sets the earned flag. -/
private theorem addFlagReward_hasFlag {x y : ParticipationFlags} {a b : Gwei} {f : Flag}
    (ok : addFlagReward state total earned i (x, a) f = .ok (y, b)) :
    (∀ k, hasFlag x k = true → hasFlag y k = true) ∧
      (f.val.toUInt64 ∈ earned → hasFlag y f.val.toUInt64 = true) := by
  unfold addFlagReward at ok
  dsimp only at ok
  split at ok
  · rename_i h
    cases r : liftAccessor (getBaseReward state total i) with
    | error e => simp [r, bind, Except.bind] at ok
    | ok reward =>
      simp only [r, bind, Except.bind] at ok
      cases m : liftAccessor (liftArith (mulChecked reward PARTICIPATION_FLAG_WEIGHTS[f])) with
      | error e => rw [m] at ok; contradiction
      | ok w =>
        rw [m] at ok
        simp only [liftAccessor, liftArith, Except.mapError, pure, Except.pure] at ok
        cases e : addChecked a w with
        | error er => simp [e] at ok
        | ok sum =>
          simp [e] at ok
          obtain ⟨rfl, rfl⟩ := ok
          exact ⟨fun _ hk => hasFlag_addFlag_of_hasFlag hk, fun _ => hasFlag_addFlag x _⟩
  · rename_i h
    change Except.ok (ε := TransitionError) (x, a) = .ok (y, b) at ok
    cases ok
    refine ⟨fun _ hk => hk, fun mem => ?_⟩
    cases hf : hasFlag x f.val.toUInt64
    · exact absurd ⟨mem, hf⟩ h
    · rfl

/-- Folding reward steps keeps already-set flags and sets every earned flag in the list. -/
private theorem foldlM_addFlagReward_hasFlag {fs : List Flag} {x y : ParticipationFlags}
    {a b : Gwei} (ok : fs.foldlM (addFlagReward state total earned i) (x, a) = .ok (y, b)) :
    (∀ k, hasFlag x k = true → hasFlag y k = true) ∧
      (∀ f ∈ fs, f.val.toUInt64 ∈ earned → hasFlag y f.val.toUInt64 = true) := by
  induction fs generalizing x a with
  | nil =>
    cases ok
    exact ⟨fun _ hk => hk, by simp⟩
  | cons f fs ih =>
    rw [List.foldlM_cons] at ok
    cases step : addFlagReward state total earned i (x, a) f with
    | error e => simp [step, bind, Except.bind] at ok
    | ok out =>
      obtain ⟨z, n⟩ := out
      rw [step] at ok
      obtain ⟨k1, s1⟩ := addFlagReward_hasFlag step
      obtain ⟨k2, s2⟩ := ih ok
      refine ⟨fun k hk => k2 k (k1 k hk), fun g hg mem => ?_⟩
      rcases List.mem_cons.mp hg with rfl | hg
      · exact k2 _ (s1 mem)
      · exact s2 g hg mem

/-- Re-running reward steps when every earned flag is already set changes nothing. -/
private theorem foldlM_addFlagReward_noop {fs : List Flag} {x : ParticipationFlags} {a : Gwei}
    (set : ∀ f ∈ fs, f.val.toUInt64 ∈ earned → hasFlag x f.val.toUInt64 = true) :
    fs.foldlM (addFlagReward state total earned i) (x, a) = .ok (x, a) := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    rw [List.foldlM_cons]
    have one : addFlagReward state total earned i (x, a) f = .ok (x, a) := by
      unfold addFlagReward
      dsimp only
      split
      · rename_i h
        have := set f List.mem_cons_self h.1
        rw [this] at h
        cases h.2
      · rfl
    rw [one]
    exact ih (fun g hg => set g (List.mem_cons_of_mem f hg))

/-- Repeating an attester flag update on the same validator is idempotent. -/
private theorem addAttesterFlags_idem {u v : Pair preset fork}
    (ok : addAttesterFlags state total earned u i = .ok v) :
    addAttesterFlags state total earned v i = .ok v := by
  obtain ⟨p, a⟩ := u
  obtain ⟨q, b⟩ := v
  unfold addAttesterFlags at ok ⊢
  dsimp only at ok ⊢
  split at ok
  · rename_i hi
    let fs := List.finRange PARTICIPATION_FLAG_WEIGHTS.length
    cases h : fs.foldlM (addFlagReward state total earned i) (p.data[i.toNat], a) with
    | error e => simp [fs] at h; simp [h, bind, Except.bind] at ok
    | ok out =>
      obtain ⟨fi, m⟩ := out
      rw [h] at ok
      simp only [bind, Except.bind, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at ok
      obtain ⟨rfl, rfl⟩ := ok
      have hi' : i.toNat < (p.data.set i.toNat fi hi).size := by simpa using hi
      rw [dite_eq_left hi']
      have getSet : (p.data.set i.toNat fi hi)[i.toNat]'hi' = fi := by simp
      rw [getSet, foldlM_addFlagReward_noop (foldlM_addFlagReward_hasFlag h).2]
      simp only [bind, Except.bind, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq, and_true]
      congr 1
      ext j hj1 hj2
      · simp
      · by_cases eq : j = i.toNat
        · subst eq; simp
        · simp
  · contradiction

private theorem duplicate {xs : List ValidatorIndex} {u v : Pair preset fork}
    (mem : i ∈ xs) :
    ((i::xs).foldlM (addAttesterFlags state total earned) u = .ok v) ↔
    (xs.foldlM (addAttesterFlags state total earned) u = .ok v) := by
  obtain ⟨l,r,rfl⟩ := List.append_of_mem mem
  have perm : (l ++ i::r).Perm (i::(l++r)) := List.perm_middle
  suffices step :
      ((i::i::(l++r)).foldlM (addAttesterFlags state total earned) u = .ok v) ↔
      ((i::(l++r)).foldlM (addAttesterFlags state total earned) u = .ok v) from
    ⟨fun h => reorder perm.symm (step.mp (reorder (perm.cons i) h)),
      fun h => reorder (perm.cons i).symm (step.mpr (reorder perm h))⟩
  rw [List.foldlM_cons,List.foldlM_cons]
  cases a : addAttesterFlags state total earned u i with
  | error er => simp [bind,Except.bind]
  | ok mid =>
    obtain ⟨p,n⟩ := u
    obtain ⟨p',n'⟩ := mid
    have b := addAttesterFlags_idem a
    simp [List.foldlM_cons, b, bind, Except.bind]

private theorem absorb {xs ys : List ValidatorIndex} {u v : Pair preset fork}
    (sub : ∀ i ∈ ys, i ∈ xs) :
    ((ys++xs).foldlM (addAttesterFlags state total earned) u = .ok v) ↔
    (xs.foldlM (addAttesterFlags state total earned) u = .ok v) := by
  induction ys with
  | nil => simp
  | cons i ys ih =>
    rw [List.cons_append,duplicate (List.mem_append_right ys (sub i (by simp)))]
    exact ih (fun j h => sub j (List.mem_cons_of_mem _ h))

/-- Successful flag accumulation depends on membership alone, including the checked numerator. -/
private theorem same {xs ys : List ValidatorIndex}
    {p q : EpochParticipation preset fork} {a b : Gwei}
    (members : ∀ i, i ∈ xs ↔ i ∈ ys) :
    xs.foldlM (addAttesterFlags state total earned) (p,a) = .ok (q,b) ↔
      ys.foldlM (addAttesterFlags state total earned) (p,a) = .ok (q,b) := by
  rw [← absorb (ys := ys) (fun i => (members i).mpr),
    ← absorb (xs := ys) (ys := xs) (fun i => (members i).mp)]
  exact ⟨reorder List.perm_append_comm,reorder List.perm_append_comm⟩

variable {xs ys : List ValidatorIndex} {p q : EpochParticipation preset fork} {a b : Gwei}

private theorem outside
    (ok : xs.foldlM (addAttesterFlags state total earned) (p,a) = .ok (q,b)) :
    a.toNat ≤ b.toNat ∧
      ∀ j, j ∉ xs.map UInt64.toNat → p.data[j]? = q.data[j]? := by
  induction xs generalizing p a with
  | nil => cases ok; exact ⟨Nat.le_refl _,fun _ _ => rfl⟩
  | cons i xs ih =>
    rw [List.foldlM_cons] at ok
    unfold addAttesterFlags at ok
    dsimp only at ok
    split at ok
    case isFalse => contradiction
    rename_i hi
    cases h : (List.finRange PARTICIPATION_FLAG_WEIGHTS.length).foldlM
        (addFlagReward state total earned i) (p.data[i.toNat],a) with
    | error e => rw [h] at ok; contradiction
    | ok out =>
      obtain ⟨fi,m⟩ := out
      rw [h] at ok
      simp only [bind,Except.bind,pure,Except.pure] at ok
      obtain ⟨le,fixed⟩ := ih ok
      refine ⟨Nat.le_trans (shift h).1 le,fun j miss => ?_⟩
      simp only [List.map_cons,List.mem_cons,not_or] at miss
      rw [← fixed j miss.2,Array.getElem?_set_ne hi (Ne.symm miss.1)]

/-- Run a shard on a second input agreeing outside the protected rows. -/
private theorem overlay {protectedRows : List Nat}
    -- The shard touches no protected row.
    (apart : ∀ i ∈ xs, i.toNat ∉ protectedRows)
    -- The shard succeeds from `(p, a)`.
    (ok : xs.foldlM (addAttesterFlags state total earned) (p, a) = .ok (q, b))
    {u : EpochParticipation preset fork}
    -- The two starting participations agree outside the protected rows.
    (agree : ∀ j, j ∉ protectedRows → p.data[j]? = u.data[j]?)
    -- The shifted numerator matches the reward delta.
    {c d : Gwei} (offset : a.toNat + d.toNat = b.toNat + c.toNat) :
    -- Then the shard succeeds from `(u, c)`, keeping `u` on protected rows and `q` elsewhere.
    ∃ v, xs.foldlM (addAttesterFlags state total earned) (u, c) = .ok (v, d) ∧
      ∀ j, v.data[j]? = if j ∈ protectedRows then u.data[j]? else q.data[j]? := by
  induction xs generalizing p a u c with
  | nil =>
    cases ok
    have eq : c = d := UInt64.toNat_inj.mp (by omega)
    subst c
    refine ⟨u,rfl,fun j => ?_⟩
    split
    · rfl
    · exact (agree j (by assumption)).symm
  | cons i xs ih =>
    rw [List.foldlM_cons] at ok
    simp only [addAttesterFlags] at ok
    split at ok
    case isFalse => contradiction
    rename_i hi
    have miss := apart i (by simp)
    have read := (agree i.toNat miss).symm.trans (Array.getElem?_eq_getElem hi)
    obtain ⟨hu,eq⟩ := Array.getElem?_eq_some_iff.mp read
    cases h : (List.finRange PARTICIPATION_FLAG_WEIGHTS.length).foldlM
        (addFlagReward state total earned i) (p.data[i.toNat],a) with
    | error e => rw [h] at ok; contradiction
    | ok out =>
      obtain ⟨fi,m⟩ := out
      rw [h] at ok
      simp only [bind,Except.bind,pure,Except.pure] at ok
      obtain ⟨le,move⟩ := shift h
      have mb := (outside ok).1
      let w := (m.toNat - a.toNat + c.toNat).toUInt64
      have val : w.toNat = m.toNat - a.toNat + c.toNat :=
        Nat.mod_eq_of_lt (by have := d.toNat_lt; omega)
      let next : EpochParticipation preset fork :=
        ⟨u.data.set i.toNat fi hu,by simpa using u.bound⟩
      have step : addAttesterFlags state total earned (u,c) i = .ok (next,w) := by
        simp only [addAttesterFlags,hu,↓reduceDIte]
        rw [eq,move c w (by omega)]
        rfl
      obtain ⟨v,done,rows⟩ := ih (fun i mem => apart i (by simp [mem])) ok (u := next)
        (fun j free => by simp only [next,Array.getElem?_set,agree j free])
        (c := w) (by omega)
      refine ⟨v,?_,fun j => ?_⟩
      · rw [List.foldlM_cons,step]
        exact done
      · rw [rows]
        split
        · rename_i mem
          have ne : i.toNat ≠ j := by intro e; exact miss (e.symm ▸ mem)
          exact Array.getElem?_set_ne hu ne
        · rfl

/-- Merge two checked attester runs by subtracting the overlap numerator.

The merged participation takes updated entries from the left run and the rest from the right. -/
theorem foldlM_addAttesterFlags_merge {shared all : List ValidatorIndex}
    {left right common result : EpochParticipation preset fork} {l r c n : Gwei}
    -- The combined list covers the union of the two attester lists.
    (union : ∀ i, i ∈ all ↔ i ∈ xs ∨ i ∈ ys)
    -- The shared list covers their intersection.
    (inter : ∀ i, i ∈ shared ↔ i ∈ xs ∧ i ∈ ys)
    -- The left run succeeds from the initial participation and zero numerator.
    (one : xs.foldlM (addAttesterFlags state total earned) (p, 0) = .ok (left, l))
    -- The right run succeeds from the same starting point.
    (two : ys.foldlM (addAttesterFlags state total earned) (p, 0) = .ok (right, r))
    -- The overlap run succeeds from the same starting point.
    (both : shared.foldlM (addAttesterFlags state total earned) (p, 0) = .ok (common, c)) :
    -- The combined run succeeds with `(result, n)` exactly under the inclusion-exclusion law.
    all.foldlM (addAttesterFlags state total earned) (p, 0) = .ok (result, n) ↔
      -- The merged numerator plus the overlap equals the sum of the two run numerators.
      c.toNat + n.toNat = l.toNat + r.toNat ∧
      -- Each participation entry matches the left run when indexed there, else the right run.
      ∀ j, result.data[j]? =
        if j ∈ xs.map UInt64.toNat then left.data[j]? else right.data[j]? := by
  let tail := ys.filter (fun i => decide (i ∉ xs))
  have apart : ∀ i ∈ tail, i.toNat ∉ xs.map UInt64.toNat := by
    intro i mem h
    obtain ⟨k,inside,eq⟩ := List.mem_map.mp h
    have := UInt64.toNat_inj.mp eq
    exact of_decide_eq_true (List.mem_filter.mp mem).2 (this ▸ inside)
  have part : ∀ i, i ∈ ys ↔ i ∈ shared ++ tail := by
    intro i
    simp only [List.mem_append,inter,tail,List.mem_filter,decide_eq_true_eq]
    by_cases h : i ∈ xs <;> simp [h]
  have whole : ∀ i, i ∈ all ↔ i ∈ xs ++ tail := by
    intro i
    simp only [union,List.mem_append,tail,List.mem_filter,decide_eq_true_eq]
    by_cases h : i ∈ xs <;> simp [h]
  have prior : ∀ i, i ∈ xs ↔ i ∈ shared ++ xs := by
    intro i
    rw [List.mem_append,inter]
    exact ⟨Or.inr,fun h => h.elim And.left id⟩
  have first := (same prior).mp one
  rw [List.foldlM_append,both] at first
  simp only [bind,Except.bind] at first
  obtain ⟨cl,agree⟩ := outside first
  rw [same part,List.foldlM_append,both] at two
  simp only [bind,Except.bind] at two
  rw [same whole,List.foldlM_append,one]
  simp only [bind,Except.bind]
  have align (eq : c.toNat + n.toNat = l.toNat + r.toNat) :=
    overlay apart two agree (c := l) (d := n) (by omega)
  constructor
  · intro ok
    have ln := (outside ok).1
    let d := (n.toNat - l.toNat + c.toNat).toUInt64
    have val : d.toNat = n.toNat - l.toNat + c.toNat :=
      Nat.mod_eq_of_lt (by have := n.toNat_lt; omega)
    obtain ⟨v,back,_⟩ := overlay apart ok (fun j h => (agree j h).symm)
      (c := c) (d := d) (by omega)
    rw [two] at back
    have dr : r = d := congrArg Prod.snd (Except.ok.inj back)
    have eq : c.toNat + n.toNat = l.toNat + r.toNat := by rw [dr]; omega
    obtain ⟨z,done,rows⟩ := align eq
    rw [ok] at done
    cases done
    exact ⟨eq,rows⟩
  · rintro ⟨eq,rows⟩
    obtain ⟨v,done,written⟩ := align eq
    have data : v.data = result.data :=
      Array.ext_getElem? (fun j => (written j).trans (rows j).symm)
    have equal : v = result := by cases v; cases result; congr
    exact equal ▸ done

end EthLib.Consensus
