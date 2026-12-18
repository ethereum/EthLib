module

public import EthLib.Consensus.Transition.EpochUpdates
public import EthLib.Consensus.Transition.Upgrade
import EthLib.Base.Proofs.Uint64
import EthLib.Consensus.Proofs.Transition.Totality.PendingDeposits

/-!
# Proofs: the helpers of the upgrades and of the effective balance

An upgrade carries a list with a fixed limit as the same elements.

A queue holds a validator for a key when one of its deposits has the key and a valid signature.

The first difference of two arrays is the first index at which they disagree.

A balance leaves the band around its effective balance when it falls below or rises above it.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64 Cryptography.Bls Serialization.Ssz

/-- A list carried to another fork holds the same elements. -/
theorem carryLimited_data {fork post : Fork} {α : Type} {limit : Nat}
    (list : ForkList .glamsterdam fork α limit (some limit)) :
    (carryLimited (post := post) list).data = list.data := by
  rfl

/-- A short-circuit test over a list whose tests never fail finds exactly a passing element. -/
private theorem anyM_eq_ok_iff {α ε : Type} {test : α → Except ε Bool}
    (total : ∀ x, ∃ b, test x = .ok b) :
    ∀ (xs : List α) (b : Bool), xs.anyM test = .ok b ↔ (b = true ↔ ∃ x ∈ xs, test x = .ok true)
  | [], b => by cases b <;> simp [List.anyM_nil, pure, Except.pure]
  | x :: rest, b => by
    obtain ⟨c, tested⟩ := total x
    cases c
    · simp [List.anyM_cons, tested, bind, Except.bind, anyM_eq_ok_iff total rest]
    · cases b <;> simp [List.anyM_cons, tested, bind, Except.bind, pure, Except.pure]

/-- The search of a queue for a key never fails.

It finds a validator exactly when a deposit of the queue has the key and a valid signature. -/
theorem isPendingValidator_eq_ok_iff {config : Config} {checks : SignatureChecks}
    {pending : List PendingDeposit} {pubkey : BLSPubkey} {found : Bool} :
    isPendingValidator config checks pending pubkey = .ok found ↔
      (found = true ↔ ∃ deposit ∈ pending, deposit.pubkey = pubkey ∧
        isValidDepositSignature config checks deposit.pubkey deposit.withdrawalCredentials
          deposit.amount deposit.signature = .ok true) := by
  have total : ∀ deposit : PendingDeposit, ∃ b, (if deposit.pubkey = pubkey then
      isValidDepositSignature config checks deposit.pubkey deposit.withdrawalCredentials
        deposit.amount deposit.signature else pure false) = .ok b := fun deposit => by
    split
    · exact isValidDepositSignature_exists_ok config checks _ _ _ _
    · exact ⟨false, rfl⟩
  unfold isPendingValidator
  rw [anyM_eq_ok_iff total]
  refine iff_congr Iff.rfl (exists_congr fun deposit => and_congr_right fun _ => ?_)
  split <;> simp [*, pure, Except.pure]

/-- The first difference is at most each size, after agreement and at a disagreement. -/
private theorem firstDifference_spec {α : Type} [BEq α] (a b : Array α) :
    firstDifference a b ≤ min a.size b.size ∧
      (∀ i (inA : i < a.size) (inB : i < b.size), i < firstDifference a b →
        (a[i] != b[i]) = false) ∧
      (∀ (inA : firstDifference a b < a.size) (inB : firstDifference a b < b.size),
        (a[firstDifference a b] != b[firstDifference a b]) = true) := by
  unfold firstDifference
  cases found : (a.zip b).findIdx? (fun (x, y) => x != y) with
  | none =>
    rw [Array.findIdx?_eq_none_iff] at found
    simp only [Option.getD_none]
    refine ⟨Nat.le_refl _, fun i inA inB _ => ?_, fun inA inB => by omega⟩
    have := found ((a.zip b)[i]'(by simp; omega)) (Array.getElem_mem _)
    simpa [Array.getElem_zip] using this
  | some k =>
    obtain ⟨inZip, diff, before⟩ := Array.findIdx?_eq_some_iff_getElem.mp found
    have inMin : k < min a.size b.size := by simpa using inZip
    simp only [Option.getD_some]
    refine ⟨Nat.le_of_lt inMin, fun i inA inB lt => ?_, fun inA inB => ?_⟩
    · have := before i lt
      simpa [Array.getElem_zip] using this
    · simpa [Array.getElem_zip] using diff

/-- The first difference of two arrays is the index `n` exactly when:

- `n` is at most the size of each array;
- the two arrays agree at each index below `n`;
- and they disagree at `n`, when both arrays reach it. -/
theorem firstDifference_eq_iff {α : Type} [BEq α] {a b : Array α} {n : Nat} :
    firstDifference a b = n ↔ n ≤ min a.size b.size ∧
      (∀ i (inA : i < a.size) (inB : i < b.size), i < n → (a[i] != b[i]) = false) ∧
      (∀ (inA : n < a.size) (inB : n < b.size), (a[n] != b[n]) = true) := by
  have spec := firstDifference_spec a b
  refine ⟨fun same => same ▸ spec, fun ⟨le, agree, differ⟩ => ?_⟩
  obtain ⟨le', agree', differ'⟩ := spec
  rcases Nat.lt_trichotomy (firstDifference a b) n with lt | eq | lt
  · have inA : firstDifference a b < a.size := by omega
    have inB : firstDifference a b < b.size := by omega
    have := agree _ inA inB lt
    rw [differ' inA inB] at this
    contradiction
  · exact eq
  · have inA : n < a.size := by omega
    have inB : n < b.size := by omega
    have := agree' _ inA inB lt
    rw [differ inA inB] at this
    contradiction

/-- Under a lawful equality, two different arrays differ at their first difference.

One of the two entries there may be missing. -/
theorem getElem?_firstDifference_ne {α : Type} [BEq α] [LawfulBEq α] {a b : Array α}
    (ne : a ≠ b) : a[firstDifference a b]? ≠ b[firstDifference a b]? := by
  obtain ⟨le, agree, differ⟩ := (firstDifference_eq_iff (a := a) (b := b)).mp rfl
  by_cases inA : firstDifference a b < a.size <;> by_cases inB : firstDifference a b < b.size
  · simpa [inA, inB] using differ inA inB
  · simp [inA, inB]
  · simp [inA, inB]
  · -- Past both ends, the arrays have one size and agree below it, so they are equal.
    refine absurd (Array.ext (by omega) fun i inA' inB' => ?_) ne
    simpa using agree i inA' inB' (by omega)

/-- The test of the band, for a balance `B`, an effective balance `E` and thresholds `D` and `U`.

It needs `B + D` to fit in 64 bits.

The balance then leaves the band when `B + D < E`.

Otherwise `E + U` must fit in 64 bits, and the balance leaves the band when `E + U < B`. -/
theorem leavesBand_eq_ok_iff {balance effectiveBalance downward upward : Gwei} {leaves : Bool} :
    leavesBand balance effectiveBalance downward upward = .ok leaves ↔
      balance.toNat + downward.toNat < 2 ^ 64 ∧
        if balance.toNat + downward.toNat < effectiveBalance.toNat then leaves = true
        else effectiveBalance.toNat + upward.toNat < 2 ^ 64 ∧
          leaves = decide (effectiveBalance.toNat + upward.toNat < balance.toNat) := by
  unfold leavesBand
  simp only [liftAccessor, liftArith, Except.mapError, bind, Except.bind, pure, Except.pure,
    addChecked]
  by_cases fits : balance.toNat + downward.toNat < 2 ^ 64
  · rw [ite_eq_left_of_eq_true _ _ (eq_true fits)]
    simp only [UInt64.lt_iff_toNat_lt, toNat_add_of_lt fits, fits, true_and]
    by_cases below : balance.toNat + downward.toNat < effectiveBalance.toNat
    · simp [below, eq_comm]
    · by_cases fits' : effectiveBalance.toNat + upward.toNat < 2 ^ 64
      · rw [ite_eq_left_of_eq_true _ _ (eq_true fits')]
        simp only [below, toNat_add_of_lt fits', fits', true_and, ite_false]
        simp [eq_comm]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false fits')]
        simp only [below, fits', false_and, ite_false]
        simp
  · rw [ite_eq_right_of_eq_false _ _ (eq_false fits)]
    simp only [fits, false_and]
    simp

/-- The test of the band fails, with overflow, exactly when a sum it computes reaches `2^64`. -/
theorem leavesBand_eq_error_iff {balance effectiveBalance downward upward : Gwei}
    {error : TransitionError} :
    -- The test of the band fails with `error` exactly when the following holds.
    leavesBand balance effectiveBalance downward upward = .error error ↔
      -- The error is an arithmetic overflow.
      error = .accessor (.arith .overflow) ∧
        -- The first sum, the balance plus the threshold below, reaches `2^64`.
        (2 ^ 64 ≤ balance.toNat + downward.toNat ∨
          -- Or the first sum stays below `2^64`.
          (balance.toNat + downward.toNat < 2 ^ 64 ∧
            -- The effective balance is at most the first sum.
            effectiveBalance.toNat ≤ balance.toNat + downward.toNat ∧
            -- The second sum, the effective balance plus the threshold above, reaches `2^64`.
            2 ^ 64 ≤ effectiveBalance.toNat + upward.toNat)) := by
  unfold leavesBand
  simp only [liftAccessor, liftArith, Except.mapError, bind, Except.bind, pure, Except.pure,
    addChecked]
  by_cases fits : balance.toNat + downward.toNat < 2 ^ 64
  · rw [ite_eq_left_of_eq_true _ _ (eq_true fits)]
    simp only [UInt64.lt_iff_toNat_lt, toNat_add_of_lt fits]
    by_cases below : balance.toNat + downward.toNat < effectiveBalance.toNat
    · simp only [below, ↓reduceIte, reduceCtorEq, false_iff, not_and]
      intro _
      omega
    · simp only [below, ↓reduceIte]
      by_cases fits' : effectiveBalance.toNat + upward.toNat < 2 ^ 64
      · rw [ite_eq_left_of_eq_true _ _ (eq_true fits')]
        simp only [reduceCtorEq, false_iff, not_and]
        intro _
        omega
      · rw [ite_eq_right_of_eq_false _ _ (eq_false fits')]
        simp only [Except.error.injEq]
        constructor
        · rintro rfl
          exact ⟨rfl, .inr ⟨fits, Nat.le_of_not_lt below, Nat.le_of_not_lt fits'⟩⟩
        · rintro ⟨rfl, _⟩
          rfl
  · rw [ite_eq_right_of_eq_false _ _ (eq_false fits)]
    simp only [Except.error.injEq]
    constructor
    · rintro rfl
      exact ⟨rfl, .inl (Nat.le_of_not_lt fits)⟩
    · rintro ⟨rfl, _⟩
      rfl

end EthLib.Consensus
