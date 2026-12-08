module

public import EthLib.Base.Proofs.Uint64
public import EthLib.Cryptography.Xmss.Checks
public import EthLib.Cryptography.Xmss.Leaves
public import Mathlib.Data.List.Forall2
public import Mathlib.Data.List.Nodup

/-!
# Proofs: the leaves of an honest leanXMSS signer

A signer signs each message at a leaf of its leanXMSS key, which it chooses.

A leaf that signs two messages exposes the key at that leaf, so an honest signer uses it once.

A counter of leaves is one way: each draw takes the leaf of the counter, and moves the counter past.

Between draws the signer may move the counter on, as when it restores a later record, never back.

A signer that releases only leaves its persisted counter covers never repeats one across crashes.

There its persisted counter never moves back, as a restored old backup would, and steps are atomic.

Two instances of one key that draw from one counter repeat a leaf.

[EIP-8530][eip-8530] states the risk of a leaf used twice.

[eip-8530]: https://github.com/ethereum/EIPs/blob/94433ac718cc93de3a0cc1ce674c019ccd4d1d5f/EIPS/eip-8530.md#leaf-reuse
-/

@[expose] public section

namespace EthLib.Cryptography.Xmss

open Base Uint64

/-! ## The counter -/

/-- A draw gives the leaf of the counter, a leaf of the key, and moves the counter one leaf on. -/
theorem getNextXmssLeafIndex_ok_iff {counter next : XMSSLeafCounter} {leaf : UInt64} :
    getNextXmssLeafIndex counter = .ok (leaf, next) ↔
      counter.nextLeafIndex < XMSS_KEY_LEAVES ∧ leaf = counter.nextLeafIndex ∧
        next.nextLeafIndex.toNat = counter.nextLeafIndex.toNat + 1 := by
  unfold getNextXmssLeafIndex
  by_cases inKey : counter.nextLeafIndex < XMSS_KEY_LEAVES
  · -- The key has `2^32` leaves, so the counter moves on without wrapping.
    have small : counter.nextLeafIndex.toNat < 2 ^ 32 := UInt64.lt_iff_toNat_lt.mp inKey
    simp only [inKey, ite_true, Except.ok.injEq, Prod.mk.injEq, true_and]
    constructor
    · rintro ⟨rfl, rfl⟩
      exact ⟨rfl, by simp only [UInt64.toNat_add, UInt64.toNat_one]; omega⟩
    · rintro ⟨rfl, moved⟩
      refine ⟨rfl, ?_⟩
      cases next
      congr
      apply UInt64.toNat_inj.mp
      simp only [UInt64.toNat_add, UInt64.toNat_one] at moved ⊢
      omega
  · simp [inKey]

/-- A draw has a value whenever the counter is a leaf of the key. -/
theorem getNextXmssLeafIndex_ok_of_lt {counter : XMSSLeafCounter}
    (inKey : counter.nextLeafIndex < XMSS_KEY_LEAVES) :
    getNextXmssLeafIndex counter =
      .ok (counter.nextLeafIndex, { nextLeafIndex := counter.nextLeafIndex + 1 }) := by
  simp [getNextXmssLeafIndex, inKey]

/-- A draw fails once the counter is past the last leaf of the key. -/
theorem getNextXmssLeafIndex_error_of_le {counter : XMSSLeafCounter}
    (exhausted : XMSS_KEY_LEAVES ≤ counter.nextLeafIndex) :
    getNextXmssLeafIndex counter = .error (.keyExhausted counter.nextLeafIndex) := by
  simp [getNextXmssLeafIndex, UInt64.not_lt.mpr exhausted]

/-! ## The leaves that a counter draws -/

/-- The leaves that an honest signer draws from a counter, from a first counter to a last one.

Each draw takes the leaf of the counter and moves the counter past it.

Between draws the counter may move on, never back. -/
inductive XmssLeafHistory : XMSSLeafCounter → List UInt64 → XMSSLeafCounter → Prop where
  /-- No draw: the counter stays where it is. -/
  | done (counter : XMSSLeafCounter) : XmssLeafHistory counter [] counter
  /-- A draw of the leaf of the counter, then the draws from the counter that it leaves. -/
  | draw {counter next last : XMSSLeafCounter} {leaf : UInt64} {leaves : List UInt64}
      (drawn : getNextXmssLeafIndex counter = .ok (leaf, next))
      (rest : XmssLeafHistory next leaves last) : XmssLeafHistory counter (leaf :: leaves) last
  /-- A move of the counter to the same leaf or a later one, then the draws from there. -/
  | skip {counter later last : XMSSLeafCounter} {leaves : List UInt64}
      (forward : counter.nextLeafIndex ≤ later.nextLeafIndex)
      (rest : XmssLeafHistory later leaves last) : XmssLeafHistory counter leaves last

namespace XmssLeafHistory

/-- Every leaf drawn lies between the first counter and the last one, which only moves on. -/
theorem bounds {counter last : XMSSLeafCounter} {leaves : List UInt64}
    (history : XmssLeafHistory counter leaves last) :
    counter.nextLeafIndex ≤ last.nextLeafIndex ∧
      ∀ leaf ∈ leaves, counter.nextLeafIndex ≤ leaf ∧ leaf < last.nextLeafIndex := by
  induction history with
  | done counter => exact ⟨UInt64.le_refl _, by simp⟩
  | draw drawn rest ih =>
    obtain ⟨-, rfl, moved⟩ := getNextXmssLeafIndex_ok_iff.mp drawn
    obtain ⟨le, inside⟩ := ih
    rw [UInt64.le_iff_toNat_le] at le
    refine ⟨UInt64.le_iff_toNat_le.mpr (by omega), ?_⟩
    intro leaf member
    rcases List.mem_cons.mp member with rfl | member
    · exact ⟨UInt64.le_refl _, UInt64.lt_iff_toNat_lt.mpr (by omega)⟩
    · obtain ⟨low, high⟩ := inside leaf member
      rw [UInt64.le_iff_toNat_le] at low
      exact ⟨UInt64.le_iff_toNat_le.mpr (by omega), high⟩
  | skip forward rest ih =>
    obtain ⟨le, inside⟩ := ih
    exact ⟨UInt64.le_trans forward le, fun leaf member =>
      ⟨UInt64.le_trans forward (inside leaf member).1, (inside leaf member).2⟩⟩

/-- The leaves drawn strictly increase, in the order of the draws. -/
theorem increasing {counter last : XMSSLeafCounter} {leaves : List UInt64}
    (history : XmssLeafHistory counter leaves last) : leaves.Pairwise (· < ·) := by
  induction history with
  | done counter => exact List.Pairwise.nil
  | draw drawn rest ih =>
    obtain ⟨-, rfl, moved⟩ := getNextXmssLeafIndex_ok_iff.mp drawn
    refine List.Pairwise.cons (fun later member => ?_) ih
    -- Each later leaf is at least the moved counter, one past this leaf.
    have low := ((bounds rest).2 later member).1
    rw [UInt64.le_iff_toNat_le] at low
    exact UInt64.lt_iff_toNat_lt.mpr (by omega)
  | skip _ _ ih => exact ih

/-- No leaf is drawn twice. -/
theorem nodup {counter last : XMSSLeafCounter} {leaves : List UInt64}
    (history : XmssLeafHistory counter leaves last) : leaves.Nodup :=
  history.increasing.imp fun lt => UInt64.ne_of_lt lt

/-- Two draws at different places of a history give different leaves. -/
theorem getElem_ne {counter last : XMSSLeafCounter} {leaves : List UInt64}
    (history : XmssLeafHistory counter leaves last) {i j : Nat} (hi : i < leaves.length)
    (hj : j < leaves.length) (apart : i ≠ j) : leaves[i] ≠ leaves[j] := fun same =>
  apart ((List.Nodup.getElem_inj_iff history.nodup).mp same)

/-- A history continued by another history from its last counter is a history. -/
theorem append {counter middle last : XMSSLeafCounter} {first second : List UInt64}
    (history : XmssLeafHistory counter first middle)
    (more : XmssLeafHistory middle second last) :
    XmssLeafHistory counter (first ++ second) last := by
  induction history with
  | done counter => exact more
  | draw drawn _ ih => exact .draw drawn (ih more)
  | skip forward _ ih => exact .skip forward (ih more)

/-- Two signatures made at two different draws of a history sign at two different leaves.

Each signature is a signature of some root by the key, at the leaf of its draw. -/
theorem signs_ne {counter last : XMSSLeafCounter} {leaves : List UInt64}
    (history : XmssLeafHistory counter leaves last) {prover : XMSSProver} {key : Bytes32}
    {signatures : List XMSSSignature}
    (signed : List.Forall₂ (fun leaf signature => ∃ root, signature = prover.sign key leaf root)
      leaves signatures)
    {i j : Nat} (hi : i < signatures.length) (hj : j < signatures.length) (apart : i ≠ j) :
    ∃ leaf other rootLeaf rootOther, leaf ≠ other ∧
      signatures[i] = prover.sign key leaf rootLeaf ∧
        signatures[j] = prover.sign key other rootOther := by
  have length := signed.length_eq
  obtain ⟨rootLeaf, atLeaf⟩ := List.forall₂_iff_get.mp signed |>.2 i (by omega) hi
  obtain ⟨rootOther, atOther⟩ := List.forall₂_iff_get.mp signed |>.2 j (by omega) hj
  exact ⟨_, _, rootLeaf, rootOther, history.getElem_ne (by omega) (by omega) apart, atLeaf,
    atOther⟩

/-- Two histories of one key share no leaf if the second starts where the first ends, or later.

A restart, a migration or a key import that resumes from such a counter is a second history. -/
theorem nodup_append_of_le {counter middle start last : XMSSLeafCounter}
    {first second : List UInt64} (history : XmssLeafHistory counter first middle)
    (more : XmssLeafHistory start second last)
    (above : middle.nextLeafIndex ≤ start.nextLeafIndex) : (first ++ second).Nodup :=
  -- The second history is a move of the counter on, then draws, so the two make one history.
  (history.append (.skip above more)).nodup

end XmssLeafHistory

/-! ## A signer that persists its counter -/

/-- A signer of one leanXMSS key: a persisted counter, and a counter in memory while it runs. -/
structure XmssSigner where
  /-- The persisted counter, which survives a crash and moves with the key. -/
  record : XMSSLeafCounter
  /-- The counter in memory while the signer runs, lost on a crash. -/
  memory : Option XMSSLeafCounter

/-- A leaf lies below the persisted counter, and below the counter in memory if there is one. -/
def XmssSigner.Below (signer : XmssSigner) (leaf : UInt64) : Prop :=
  leaf < signer.record.nextLeafIndex ∧ ∀ counter ∈ signer.memory, leaf < counter.nextLeafIndex

/-- One step of a signer, with the leaves whose signatures it releases. -/
inductive XmssSignerStep : XmssSigner → List UInt64 → XmssSigner → Prop where
  /-- The signer persists a counter at the same leaf or a later one. -/
  | persist {signer : XmssSigner} {record : XMSSLeafCounter}
      (forward : signer.record.nextLeafIndex ≤ record.nextLeafIndex) :
      XmssSignerStep signer [] { signer with record }
  /-- The running signer draws a leaf below its persisted counter, and releases its signature. -/
  | sign {signer : XmssSigner} {counter next : XMSSLeafCounter} {leaf : UInt64}
      (running : signer.memory = some counter)
      (drawn : getNextXmssLeafIndex counter = .ok (leaf, next))
      (covered : leaf < signer.record.nextLeafIndex) :
      XmssSignerStep signer [leaf] { signer with memory := some next }
  /-- The signer crashes, and loses its counter in memory. -/
  | crash (signer : XmssSigner) : XmssSignerStep signer [] { signer with memory := none }
  /-- The signer restarts from its persisted counter, at any time. -/
  | restart (signer : XmssSigner) :
      XmssSignerStep signer [] { signer with memory := some signer.record }

/-- The steps of a signer, from a first state to a last one, with the leaves released in order. -/
inductive XmssSignerRun : XmssSigner → List UInt64 → XmssSigner → Prop where
  /-- No step: the signer stays where it is. -/
  | done (signer : XmssSigner) : XmssSignerRun signer [] signer
  /-- One step, then the steps from the state that it leaves. -/
  | step {first middle last : XmssSigner} {released more : List UInt64}
      (step : XmssSignerStep first released middle) (rest : XmssSignerRun middle more last) :
      XmssSignerRun first (released ++ more) last

namespace XmssSignerStep

/-- The running signer can sign whenever its persisted counter is ahead of the one in memory.

The counter in memory must also be a leaf of the key. -/
theorem sign_of_lt {signer : XmssSigner} {counter : XMSSLeafCounter}
    (running : signer.memory = some counter)
    (ahead : counter.nextLeafIndex < signer.record.nextLeafIndex)
    (inKey : counter.nextLeafIndex < XMSS_KEY_LEAVES) :
    XmssSignerStep signer [counter.nextLeafIndex]
      { signer with memory := some { nextLeafIndex := counter.nextLeafIndex + 1 } } :=
  .sign running (getNextXmssLeafIndex_ok_of_lt inKey) ahead

/-- A step releases only leaves of the key. -/
theorem lt_keyLeaves {signer next : XmssSigner} {released : List UInt64}
    (step : XmssSignerStep signer released next) : ∀ leaf ∈ released, leaf < XMSS_KEY_LEAVES := by
  cases step with
  | sign _ drawn _ =>
    obtain ⟨inKey, rfl, -⟩ := getNextXmssLeafIndex_ok_iff.mp drawn
    simpa using inKey
  | persist | crash | restart => simp

/-- A step keeps every used leaf below the signer, and releases only leaves not used before. -/
theorem nodup_append {signer next : XmssSigner} {released used : List UInt64}
    (step : XmssSignerStep signer released next) (nodup : used.Nodup)
    (below : ∀ leaf ∈ used, signer.Below leaf) :
    (used ++ released).Nodup ∧ ∀ leaf ∈ used ++ released, next.Below leaf := by
  cases step with
  | persist forward =>
    refine ⟨by simpa using nodup, fun leaf member => ?_⟩
    obtain ⟨low, inMemory⟩ := below leaf (by simpa using member)
    exact ⟨UInt64.lt_of_lt_of_le low forward, inMemory⟩
  | @sign counter next leaf running drawn covered =>
    obtain ⟨-, rfl, moved⟩ := getNextXmssLeafIndex_ok_iff.mp drawn
    -- Every used leaf is below the counter in memory, which is the leaf drawn.
    have lt : ∀ used' ∈ used, used' < counter.nextLeafIndex := fun used' member =>
      (below used' member).2 counter running
    refine ⟨List.nodup_append.mpr ⟨nodup, List.nodup_singleton _, ?_⟩, fun leaf' member => ?_⟩
    · intro a member b same
      rw [List.mem_singleton] at same
      subst same
      exact UInt64.ne_of_lt (lt a member)
    · -- The counter moves one past the leaf drawn, and the record already covers it.
      refine ⟨?_, fun counter' inMemory => ?_⟩
      · rcases List.mem_append.mp member with member | member
        · exact (below leaf' member).1
        · rw [List.mem_singleton] at member
          subst member
          exact covered
      · simp only [Option.mem_def, Option.some.injEq] at inMemory
        subst inMemory
        rw [UInt64.lt_iff_toNat_lt, moved]
        rcases List.mem_append.mp member with member | member
        · have := UInt64.lt_iff_toNat_lt.mp (lt leaf' member)
          omega
        · rw [List.mem_singleton] at member
          subst member
          omega
  | crash =>
    refine ⟨by simpa using nodup, fun leaf member => ?_⟩
    exact ⟨(below leaf (by simpa using member)).1, by simp⟩
  | restart =>
    refine ⟨by simpa using nodup, fun leaf member => ?_⟩
    -- A restarted signer counts from the persisted counter, which is above every used leaf.
    have low := (below leaf (by simpa using member)).1
    exact ⟨low, fun counter inMemory => by
      simp only [Option.mem_def, Option.some.injEq] at inMemory
      exact inMemory ▸ low⟩

/-- A step that releases one leaf releases the leaf of its counter in memory. -/
theorem eq_of_memory {signer next : XmssSigner} {counter : XMSSLeafCounter} {leaf : UInt64}
    (start : signer.memory = some counter) (step : XmssSignerStep signer [leaf] next) :
    leaf = counter.nextLeafIndex := by
  -- Only a draw releases a leaf, and a draw gives the leaf of its counter.
  cases step with
  | sign running drawn _ =>
    rw [start, Option.some.injEq] at running
    subst running
    exact (getNextXmssLeafIndex_ok_iff.mp drawn).2.1

/-- Two signers that draw first from one counter in memory sign at one leaf.

Two instances restarted from one record draw from one counter.

So do two signing requests that read one counter before either moves it. -/
theorem eq_of_shared_counter {first second firstNext secondNext : XmssSigner}
    {counter : XMSSLeafCounter} {leaf other : UInt64}
    (firstStart : first.memory = some counter) (secondStart : second.memory = some counter)
    (firstSigns : XmssSignerStep first [leaf] firstNext)
    (secondSigns : XmssSignerStep second [other] secondNext) : leaf = other :=
  (eq_of_memory firstStart firstSigns).trans (eq_of_memory secondStart secondSigns).symm

/-- Two instances of one key that draw first from one counter repeat a leaf, whatever comes next.

So instances of one key need a lock, or disjoint ranges of leaves. -/
theorem not_nodup_of_shared_start {first second firstNext secondNext : XmssSigner}
    {counter : XMSSLeafCounter} {leaf other : UInt64} {more rest : List UInt64}
    (firstStart : first.memory = some counter) (secondStart : second.memory = some counter)
    (firstSigns : XmssSignerStep first [leaf] firstNext)
    (secondSigns : XmssSignerStep second [other] secondNext) :
    ¬((leaf :: more) ++ (other :: rest)).Nodup := fun nodup =>
  List.nodup_append.mp nodup |>.2.2 leaf (by simp) other (by simp)
    (eq_of_shared_counter firstStart secondStart firstSigns secondSigns)

end XmssSignerStep

namespace XmssSignerRun

/-- A run releases no leaf twice, nor any leaf used before that lies below the signer.

A key imported with a record above every leaf it used is such a signer. -/
theorem nodup_append {signer last : XmssSigner} {released used : List UInt64}
    (run : XmssSignerRun signer released last) (nodup : used.Nodup)
    (below : ∀ leaf ∈ used, signer.Below leaf) :
    (used ++ released).Nodup ∧ ∀ leaf ∈ used ++ released, last.Below leaf := by
  induction run generalizing used with
  | done => exact ⟨by simpa using nodup, by simpa using below⟩
  | step step _ ih =>
    obtain ⟨nodup, below⟩ := step.nodup_append nodup below
    rw [← List.append_assoc]
    exact ih nodup below

/-- Across any steps of sign, crash, restart and persist, a signer releases no leaf twice. -/
theorem nodup {signer last : XmssSigner} {released : List UInt64}
    (run : XmssSignerRun signer released last) : released.Nodup := by
  simpa using (run.nodup_append List.nodup_nil (by simp)).1

/-- A run releases only leaves of the key. -/
theorem lt_keyLeaves {signer last : XmssSigner} {released : List UInt64}
    (run : XmssSignerRun signer released last) : ∀ leaf ∈ released, leaf < XMSS_KEY_LEAVES := by
  induction run with
  | done => simp
  | step step _ ih =>
    intro leaf member
    rcases List.mem_append.mp member with member | member
    · exact step.lt_keyLeaves leaf member
    · exact ih leaf member

/-- Two signatures at two different places of a run sign at two different leaves.

Each signature is that of some duty, by the key at the leaf released for it. -/
theorem signs_ne {signer last : XmssSigner} {released : List UInt64}
    (run : XmssSignerRun signer released last) {prover : XMSSProver} {key : Bytes32}
    {signatures : List XMSSSignature}
    (signed : List.Forall₂ (fun leaf signature => ∃ root, signature = prover.sign key leaf root)
      released signatures)
    {i j : Nat} (hi : i < signatures.length) (hj : j < signatures.length) (apart : i ≠ j) :
    ∃ (hi' : i < released.length) (hj' : j < released.length), released[i] ≠ released[j] ∧
      (∃ root, signatures[i] = prover.sign key released[i] root) ∧
        ∃ root, signatures[j] = prover.sign key released[j] root := by
  have length := signed.length_eq
  obtain ⟨rootLeaf, atLeaf⟩ := List.forall₂_iff_get.mp signed |>.2 i (by omega) hi
  obtain ⟨rootOther, atOther⟩ := List.forall₂_iff_get.mp signed |>.2 j (by omega) hj
  exact ⟨by omega, by omega, fun same =>
    apart ((List.Nodup.getElem_inj_iff run.nodup).mp same), ⟨rootLeaf, atLeaf⟩,
    rootOther, atOther⟩

/-- Two different items whose leaves a run releases, in order, get two different leaves.

The items may be duties of any kind, so long as each draws its leaf from the one run. -/
theorem leaf_ne {signer last : XmssSigner} {released : List UInt64}
    (run : XmssSignerRun signer released last) {α : Type} {leafOf : α → UInt64} {items : List α}
    (drawn : (items.map leafOf).Sublist released) {item other : α} (listed : item ∈ items)
    (otherListed : other ∈ items) (apart : item ≠ other) : leafOf item ≠ leafOf other :=
  fun same => apart (List.inj_on_of_nodup_map (run.nodup.sublist drawn) listed otherListed same)

/-- A running signer draws the next leaves in turn, if its record covers them and the key has them.
-/
private theorem exists_of_covered : ∀ {count : Nat} {signer : XmssSigner}
    {counter : XMSSLeafCounter}, signer.memory = some counter →
    counter.nextLeafIndex.toNat + count ≤ signer.record.nextLeafIndex.toNat →
    counter.nextLeafIndex.toNat + count ≤ XMSS_KEY_LEAVES.toNat →
    ∃ last, XmssSignerRun signer
      ((List.range count).map fun i => counter.nextLeafIndex + i.toUInt64) last
  | 0, signer, _, _, _, _ => ⟨signer, by simpa using XmssSignerRun.done signer⟩
  | count + 1, signer, counter, running, covered, room => by
    have keyLeaves : XMSS_KEY_LEAVES.toNat = 2 ^ 32 := rfl
    -- The signer draws the leaf of its counter, which its record covers.
    have first := XmssSignerStep.sign_of_lt running
      (UInt64.lt_iff_toNat_lt.mpr (by omega)) (UInt64.lt_iff_toNat_lt.mpr (by omega))
    have moved : (counter.nextLeafIndex + 1).toNat = counter.nextLeafIndex.toNat + 1 := by
      rw [UInt64.toNat_add, UInt64.toNat_one]
      exact Nat.mod_eq_of_lt (by omega)
    -- Then it draws the rest from the counter one past.
    obtain ⟨last, rest⟩ := exists_of_covered (count := count)
      (signer := { signer with memory := some { nextLeafIndex := counter.nextLeafIndex + 1 } })
      (counter := { nextLeafIndex := counter.nextLeafIndex + 1 }) rfl
      (by simp only; omega) (by simp only; omega)
    refine ⟨last, ?_⟩
    have shape : (List.range (count + 1)).map (fun i => counter.nextLeafIndex + i.toUInt64) =
        [counter.nextLeafIndex] ++
          (List.range count).map fun i => counter.nextLeafIndex + 1 + i.toUInt64 := by
      rw [List.range_succ_eq_map, List.map_cons, List.map_map, List.singleton_append]
      congr 1
      · simp
      · refine List.map_congr_left fun i _ => ?_
        simp only [Function.comp_apply, Nat.succ_eq_add_one, Nat.toUInt64_eq, UInt64.ofNat_add]
        rw [UInt64.add_assoc, UInt64.add_comm (UInt64.ofNat i)]
        rfl
    rw [shape]
    exact .step first rest

/-- A running signer whose counter has room draws the next leaves of the key in turn.

It draws `count` leaves from the counter in memory, if the key has `count` leaves left there.

It persists a counter past them first, so its record covers each leaf that it draws. -/
theorem exists_of_room {signer : XmssSigner} {counter : XMSSLeafCounter}
    (running : signer.memory = some counter) {count : Nat}
    (room : counter.nextLeafIndex.toNat + count ≤ XMSS_KEY_LEAVES.toNat) :
    ∃ last, XmssSignerRun signer
      ((List.range count).map fun i => counter.nextLeafIndex + i.toUInt64) last := by
  have keyLeaves : XMSS_KEY_LEAVES.toNat = 2 ^ 32 := rfl
  have size : UInt64.size = 2 ^ 64 := rfl
  by_cases covered : counter.nextLeafIndex.toNat + count ≤ signer.record.nextLeafIndex.toNat
  · exact exists_of_covered running covered room
  · -- The signer first persists the counter past the leaves, ahead of its record.
    have ahead : signer.record.nextLeafIndex ≤ (counter.nextLeafIndex.toNat + count).toUInt64 :=
      UInt64.le_iff_toNat_le.mpr (by
        rw [Nat.toUInt64_eq, UInt64.toNat_ofNat_of_lt' (by omega)]
        omega)
    obtain ⟨last, rest⟩ := exists_of_covered (count := count)
      (signer := { signer with record := { nextLeafIndex :=
        (counter.nextLeafIndex.toNat + count).toUInt64 } }) running
      (by simp only [Nat.toUInt64_eq]; rw [UInt64.toNat_ofNat_of_lt' (by omega)]; omega) room
    exact ⟨last, by simpa using XmssSignerRun.step (.persist ahead) rest⟩

end XmssSignerRun

end EthLib.Cryptography.Xmss
