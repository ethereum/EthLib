module

public import EthLib.Consensus.Proofs.DirectSafety.Conflict
public import EthLib.Consensus.Proofs.PaymentWeight
public import EthLib.Consensus.Proofs.Transition.EffectiveKept
public import Mathlib.Order.Lattice.Nat
import EthLib.Consensus.Proofs.Transition.ActiveKept
import EthLib.Consensus.Proofs.Transition.RootLinks
import EthLib.Consensus.Proofs.Transition.RunKept

/-!
# Proofs: slashable stake from EIP-7732 payment weight gains at conflicting roots

Payment weight gains at conflicting initial-epoch roots bound slashable stake from below.
-/

@[expose] public section

namespace EthLib.Consensus.DirectSafety

open EthLib.Base EthLib.Consensus EthLib.Consensus.Models

variable {p : Preset} {f : Fork} {c : Config} {k : SignatureChecks}
  {x y : BeaconState p f} {s : Slot} {r : Root} {i : ValidatorIndex}

/-- A validator index cast two slashable votes across the two runs in the given target epoch. -/
def SlashableAtEpoch {g a b : ForkedBeaconState p} (left : Run c k g a) (right : Run c k g b)
    (epoch : Epoch) (j : ValidatorIndex) : Prop :=
  ∃ d₁ d₂, ((j, d₁) ∈ left.votes ∨ (j, d₁) ∈ right.votes) ∧
    ((j, d₂) ∈ left.votes ∨ (j, d₂) ∈ right.votes) ∧
    isSlashableAttestationData d₁ d₂ = true ∧
    d₁.target.epoch = epoch ∧ d₂.target.epoch = epoch

/-- Minimum initial-balance overlap forced by two payment weight gains on a committee. -/
noncomputable def paymentWeightConflictPrice (x a b : BeaconState p f)
    (C : Finset ValidatorIndex) (s : Slot) : Nat :=
  let w := fun j : ValidatorIndex => effectiveAt ⟨f, x⟩ j.toNat
  let L := fun j => max (w j) (effectiveAt ⟨f, a⟩ j.toNat)
  let R := fun j => max (w j) (effectiveAt ⟨f, b⟩ j.toNat)
  let old := (ForkedBeaconState.mk f x).slotPaymentWeight s
  let dl := (ForkedBeaconState.mk f a).slotPaymentWeight s - old
  let dr := (ForkedBeaconState.mk f b).slotPaymentWeight s - old
  sInf {n : Nat | ∃ U V : Finset ValidatorIndex,
    U ⊆ C ∧ V ⊆ C ∧ stake L U + dl ≤ stake L C ∧
    stake R V + dr ≤ stake R C ∧ n = stake w (C \ (U ∪ V))}

/-- A chain of steps preserves every block root strictly before the starting slot. -/
private theorem blockRoot_of_chainSteps {u v : ForkedBeaconState p}
    -- A chain of steps leads from `u` to `v`.
    (steps : Relation.ReflTransGen (ChainStep c k) u v)
    -- The queried slot lies strictly before the starting slot.
    (before : s < u.state.slot)
    -- The ending state records root `r` at slot `s`.
    (read : getBlockRootAtSlot v.state s = .ok r) :
    -- The starting state already records root `r` at slot `s`.
    getBlockRootAtSlot u.state s = .ok r := by
  induction steps with
  | refl => exact read
  | tail init step ih =>
    have midLt : s < _ := UInt64.lt_of_lt_of_le before (slot_le_of_chainSteps init)
    apply ih
    cases step with
    | slot ok =>
      obtain ⟨mid, adv, upg⟩ := bind_ok_iff.mp ok
      have readMid : getBlockRootAtSlot mid s = .ok r := by
        unfold getBlockRootAtSlot at read ⊢
        rwa [processUpgrades_slot upg, processUpgrades_blockRoots upg] at read
      rcases getBlockRootAtSlot_advanceSlot_cases adv readMid with ⟨-, old⟩ | ⟨same, -⟩
      · exact old
      · exact (UInt64.ne_of_lt midLt same).elim
    | block _ _ _ ok =>
      obtain ⟨br, rfl⟩ := applySignedBlock_steps ok
      unfold getBlockRootAtSlot at read ⊢
      rwa [processBlock_slot br.processedOk, processBlock_blockRoots br.processedOk] at read

/-- Same-fork chain steps preserve the `RunKept` relation. -/
private theorem runKept_of_sameFork_aux {u v : ForkedBeaconState p}
    -- A chain of steps leads from `u` to `v`.
    (steps : Relation.ReflTransGen (ChainStep c k) u v)
    -- Both endpoints are on fork `f`.
    (hu : u.fork = f) (hv : v.fork = f) :
    -- `RunKept` holds between the cast states.
    RunKept (hu ▸ u.state) (hv ▸ v.state) := by
  induction steps with
  | refl =>
    subst hu
    exact RunKept.refl _
  | @tail b d init step ih =>
    have hb : b.fork = f := Fork.ctorIdx_injective (Nat.le_antisymm
      (hv ▸ fork_le_of_chainSteps (.single step)) (hu ▸ fork_le_of_chainSteps init))
    have leftKept := ih hb
    cases step with
    | slot ok =>
      obtain ⟨mid, adv, upg⟩ := bind_ok_iff.mp ok
      obtain ⟨bf, bs⟩ := b
      obtain ⟨df, ds⟩ := d
      dsimp only at hb hv
      subst hb hv
      have eq := processUpgrades_eq_of_fork_le upg (Nat.le_refl _)
      cases eq
      exact leftKept.trans (runKept_advanceSlot adv)
    | block _ _ _ ok =>
      dsimp only at hb hv
      subst hb
      obtain ⟨br, rfl⟩ := applySignedBlock_steps ok
      exact leftKept.trans (runKept_processBlock br.processedOk)

/-- Same-fork chain steps between two states on fork `f` satisfy `RunKept`. -/
private theorem runKept_of_sameFork {a b : BeaconState p f}
    -- A chain of steps leads from `a` to `b` on fork `f`.
    (steps : Relation.ReflTransGen (ChainStep c k) ⟨f, a⟩ ⟨f, b⟩) :
    -- `RunKept` holds between `a` and `b`.
    RunKept a b :=
  runKept_of_sameFork_aux steps rfl rfl

/-- A block cannot be processed at slot zero, so runs advance to the same state first. -/
private theorem firstSlot {z : ForkedBeaconState p}
    -- The initial state is at slot zero.
    (start : ¬ 0 < x.slot)
    -- A chain of steps reaches `z` from `x`.
    (steps : Relation.ReflTransGen (ChainStep c k) ⟨f, x⟩ z)
    -- The final state records root `r` at slot zero.
    (read : getBlockRootAtSlot z.state 0 = .ok r) :
    -- The first slot advance succeeds and already records root `r` at slot zero.
    ∃ t, advanceSlotAcross c k ⟨f, x⟩ = .ok t ∧ getBlockRootAtSlot t.state 0 = .ok r := by
  rcases steps.cases_head with rfl | ⟨t, step, tail⟩
  · exact (start (getBlockRootAtSlot_read read).1).elim
  cases step with
  | slot ok =>
    exact ⟨_, ok, blockRoot_of_chainSteps tail (UInt64.lt_iff_toNat_lt.mpr
      ((advanceSlotAcross_cases ok).1.symm ▸ Nat.succ_pos _)) read⟩
  | block _ _ _ ok =>
    obtain ⟨br, -⟩ := applySignedBlock_steps ok
    obtain ⟨atSlot, newer, -⟩ := processBlock_parentRoot br.processedOk
    rw [atSlot] at newer
    exact (start (UInt64.lt_of_le_of_lt UInt64.zero_le newer)).elim

/-- A member's unique shuffled position fixes the committee index that contains it. -/
private theorem cutIndex {active : Array ValidatorIndex} {seed : Bytes32} {a b n : UInt64}
    {A B : Array ValidatorIndex}
    -- The active list has no duplicate indices.
    (unique : active.toList.Nodup)
    -- The active list length fits in 64 bits.
    (size : active.size < 2 ^ 64)
    -- The cut at index `a` produces `A`.
    (left : computeCommittee p active seed a n = .ok A)
    -- The cut at index `b` produces `B`.
    (right : computeCommittee p active seed b n = .ok B)
    -- Validator `i` belongs to `A`.
    (ma : i ∈ A)
    -- Validator `i` also belongs to `B`.
    (mb : i ∈ B) :
    -- Both committee indices are equal.
    a.toNat = b.toNat := by
  let bound := fun j => active.size * j / n.toNat
  let order := Shuffle.shuffledIndices p active seed
  have nd := (Shuffle.shuffledIndices_perm p seed size).nodup_iff.mpr unique
  have locate {j : UInt64} {C : Array ValidatorIndex}
      (cut : computeCommittee p active seed j n = .ok C) (mem : i ∈ C) :
      bound j.toNat ≤ order.idxOf i ∧ order.idxOf i < bound (j.toNat + 1) := by
    have pos := Array.size_pos_of_mem mem
    rw [computeCommittee_of_le (le_of_computeCommittee cut pos)
      (shuffleRoundCount_le_of_computeCommittee cut pos)] at cut
    obtain ⟨-, -, -, -, len, each⟩ := shuffledCommittee_eq_ok_iff.mp cut
    obtain ⟨u, hu, rfl⟩ := Array.getElem_of_mem mem
    obtain ⟨_, hit, found⟩ := each u hu
    have lt := (Array.getElem?_eq_some_iff.mp hit).choose
    rw [Shuffle.shuffledPositions_size] at lt
    have atU : order[bound j.toNat + u]? = some C[u] := by
      simp [order, bound, Shuffle.shuffledIndices, lt,
        Array.getD_eq_getD_getElem?, hit, found]
    obtain ⟨inside, eq⟩ := List.getElem?_eq_some_iff.mp atU
    rw [← eq, nd.idxOf_getElem]
    rw [len, Shuffle.committeeSize] at hu
    unfold bound
    omega
  have mono : Monotone bound := fun _ _ h => Nat.div_le_div_right (Nat.mul_le_mul_left _ h)
  obtain ⟨la, ha⟩ := locate left ma
  obtain ⟨lb, hb⟩ := locate right mb
  exact Nat.le_antisymm (Nat.le_of_not_gt fun h => (hb.trans_le (mono h)).not_ge la)
    (Nat.le_of_not_gt fun h => (ha.trans_le (mono h)).not_ge lb)

/-- Distinct slots of the current epoch have disjoint committee member sets. -/
private theorem disjointSeats (S : Finset Slot) (m : Slot → Array ValidatorIndex)
    -- Every slot in `S` lies in the current epoch of `x`.
    (epochs : ∀ s ∈ S, computeEpochAtSlot p s = getCurrentEpoch x)
    -- Each slot in `S` has committee members `m s` on `x`.
    (reads : ∀ s ∈ S, slotCommitteeMembers x s = .ok (m s)) :
    -- The member sets across `S` are pairwise disjoint.
    (S : Set Slot).PairwiseDisjoint (fun s => (m s).toList.toFinset) := by
  intro s hs t ht ne
  apply Finset.disjoint_left.mpr
  intro j left right
  obtain ⟨a, ha, _, ra, ma⟩ := (mem_slotCommitteeMembers (reads s hs)).mp
    (Array.mem_toList_iff.mp (List.mem_toFinset.mp left))
  obtain ⟨b, hb, _, rb, mb⟩ := (mem_slotCommitteeMembers (reads t ht)).mp
    (Array.mem_toList_iff.mp (List.mem_toFinset.mp right))
  have sorted := sorted_of_getActiveValidatorIndicesChecked_ok
    (getActiveValidatorIndicesChecked_of_getBeaconCommittee ra)
  obtain ⟨_, _, _, sa, pa, ca, cutA⟩ := getBeaconCommittee_ok ra
  obtain ⟨_, _, _, sb, pb, cb, cutB⟩ := getBeaconCommittee_ok rb
  have epoch := (epochs s hs).trans (epochs t ht).symm
  rw [← epoch] at sb pb cb cutB hb
  rw [sa, Except.ok.injEq] at sb
  subst sb
  rw [UInt64.toNat_inj.mp (cb.trans ca.symm)] at cutB
  have eq := cutIndex (by simpa [List.Nodup] using sorted.imp UInt64.ne_of_lt)
    (by simpa using length_getActiveValidatorIndices_lt_of_getBeaconCommittee ra) cutA cutB ma mb
  have la := UInt64.lt_iff_toNat_lt.mp (Uint64.toUInt64_lt_of_lt ha)
  have lb := UInt64.lt_iff_toNat_lt.mp (Uint64.toUInt64_lt_of_lt hb)
  -- Dividing the committee number by the count per slot recovers the slot within the epoch.
  have rem := congrArg (· / (getCommitteeCountPerSlot x (computeEpochAtSlot p s)).toNat) eq
  simp only [pa, pb, Nat.mul_comm _ (getCommitteeCountPerSlot _ _).toNat,
    Nat.mul_add_div (Nat.zero_lt_of_lt la), Nat.div_eq_of_lt la, Nat.div_eq_of_lt lb,
    Nat.add_zero, UInt64.toNat_mod] at rem
  have div := congrArg UInt64.toNat epoch
  simp only [computeEpochAtSlot, UInt64.toNat_div] at div
  refine ne (UInt64.toNat_inj.mp ?_)
  rw [← Nat.div_add_mod s.toNat p.SLOTS_PER_EPOCH.toNat,
    ← Nat.div_add_mod t.toNat p.SLOTS_PER_EPOCH.toNat, div, rem]

/-- Committee voters for the recorded root cover the payment weight gain along a run. -/
private theorem support {m : Array ValidatorIndex}
    -- The mix history exceeds the seed lookahead by more than two epochs.
    (gap : p.MIN_SEED_LOOKAHEAD.toNat + 2 < p.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    -- Follow one branch from the common state.
    (run : Run c k ⟨f, x⟩ ⟨f, y⟩)
    -- Exclude the special same-slot rule at slot zero.
    (nz : s ≠ 0)
    -- The slot lies in the initial epoch of `x`.
    (epoch : computeEpochAtSlot p s = getCurrentEpoch x)
    -- Read the committee members at `x`.
    (lookup : slotCommitteeMembers x s = .ok m)
    -- Read the block root at `y`.
    (read : getBlockRootAtSlot y s = .ok r) :
    -- Distinct committee members voting for `r` cover the payment weight gain.
    ∃ V : Finset ValidatorIndex, V ⊆ m.toList.toFinset ∧
      (ForkedBeaconState.mk f y).slotPaymentWeight s -
          (ForkedBeaconState.mk f x).slotPaymentWeight s ≤
        stake (fun j => max (effectiveAt ⟨f, x⟩ j.toNat) (effectiveAt ⟨f, y⟩ j.toNat)) V ∧
      ∀ j ∈ V, ∃ d, (j, d) ∈ run.votes ∧
        d.target.epoch = getCurrentEpoch x ∧ d.beaconBlockRoot = r := by
  -- Before Gloas or after expiry, the empty set covers the gain on this branch.
  by_cases zero : (ForkedBeaconState.mk f y).slotPaymentWeight s = 0
  · exact ⟨∅, Finset.empty_subset _, by simp [zero], by simp⟩
  obtain ⟨g, next⟩ : .glamsterdam ≤ f ∧
      (getCurrentEpoch y).toNat ≤ (getCurrentEpoch x).toNat + 1 := by
    simp only [ForkedBeaconState.slotPaymentWeight, slotPaymentPosition, epoch] at zero
    split_ifs at zero with g cur prev
    · exact ⟨g, cur ▸ Nat.le_succ _⟩
    · rw [prev, getPreviousEpoch_toNat]
      exact ⟨g, by omega⟩
    · contradiction
    · contradiction
  obtain ⟨V, w, src, enough⟩ := run.slotPaymentWeight_le s gap
  have facts (j) (hj : j ∈ V) : j ∈ m ∧
      w j ≤ max (effectiveAt ⟨f, x⟩ j.toNat) (effectiveAt ⟨f, y⟩ j.toNat) ∧
      ∃ d, (j, d) ∈ run.votes ∧
        d.target.epoch = getCurrentEpoch x ∧ d.beaconBlockRoot = r := by
    obtain ⟨⟨fork, before⟩, v, step, mem, d, z, cast, atS, yes, found, bal⟩ := src j hj
    obtain ⟨pre, post, -⟩ := run.contains_split step mem
    have tail := (Run.nil.snoc step).append post
    have same : fork = f := Fork.ctorIdx_injective
      (Nat.le_antisymm (fork_le_of_chainSteps tail.chainSteps) (run.fork_le_of_contains mem))
    subst fork
    simp only [isAttestationSameSlot, atS, nz, ↓reduceIte, bind_ok_iff] at yes
    obtain ⟨_, head, _, _, h⟩ := yes
    simp only [pure, Except.pure, Except.ok.injEq, Bool.and_eq_true, beq_iff_eq] at h
    have root := blockRoot_of_chainSteps tail.chainSteps (getBlockRootAtSlot_read head).1 read
    have voted : (j, d) ∈ run.votes := ⟨_, v, step, mem, cast⟩
    rw [← atS] at epoch lookup
    have value : w j = effectiveAt ⟨f, before⟩ j.toNat := by simp [bal, effectiveAt, found]
    rw [value]
    have low := currentEpoch_le_of_chainSteps pre.chainSteps
    have lo := UInt64.le_iff_toNat_le.mp low
    have hi := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps tail.chainSteps)
    dsimp only at lo hi
    obtain ⟨kept, count⟩ := (runKept_of_sameFork pre.chainSteps).committees_count
      (by omega) (getCurrentEpoch_le_activityFixedEpoch x) (by omega)
    cases step with
    | slot _ => exact False.elim cast
    | block _ _ _ ok =>
      -- Recover the checked committee index from the block's attestation loop.
      obtain ⟨a, included, data, indices, okI, who⟩ := cast
      change d = a.data at data
      subst d
      obtain ⟨br, rfl⟩ := applySignedBlock_steps ok
      obtain ⟨_, _, _, _, start, prop, slash, fold, _⟩ := processBlock_folds br.processedOk
      obtain ⟨_, _, _, _, _, early, done⟩ :=
        foldlM_ok_of_mem (Array.mem_toList_iff.mpr included) fold
      have active := (kept_attestationsPrefix start prop slash early).2.1
      rw [processAttestation_of_altair (Nat.le_trans (by simp [Fork.ctorIdx]) g)] at done
      obtain ⟨ar, -⟩ := processAttestationAltair_steps done
      obtain ⟨index, group, named, read, sits⟩ :=
        exists_mem_getBeaconCommittee_of_getAttestingIndices okI who
      have lt := lt_getCommitteeCountPerSlot_of_checkAttestationCommittees ar.committeesOk named
      have fixed := UInt64.le_trans low (getCurrentEpoch_le_activityFixedEpoch before)
      rw [ar.slotEpochOk, epoch, active.getCommitteeCountPerSlot_eq fixed, count] at lt
      rw [kept _ _ epoch] at read
      refine ⟨(mem_slotCommitteeMembers lookup).mpr ?_, ?_, a.data, voted,
        ar.slotEpochOk.trans epoch, h.1.trans (Except.ok.inj (head.symm.trans root))⟩
      · exact ⟨index.toNat, by simpa [epoch] using UInt64.lt_iff_toNat_lt.mp lt,
          group, by simpa, sits⟩
      · have inside := lt_size_of_mem_getActiveValidatorIndices
          (mem_getActiveValidatorIndices_of_getBeaconCommittee read sits)
        -- Either the prefix or the suffix stays in one epoch and preserves the balance.
        by_cases h : getCurrentEpoch before = getCurrentEpoch x
        · exact (pre.effectiveAt_le_of_same_epoch h _ inside).trans (le_max_left _ _)
        · have diff := mt UInt64.toNat_inj.mp h
          have h' : getCurrentEpoch y = getCurrentEpoch before := UInt64.toNat_inj.mp (by omega)
          have eq := tail.effectiveKept_of_same_epoch h' j.toNat
            (Nat.lt_of_lt_of_le inside (registryGrows_of_chainSteps pre.chainSteps))
          exact le_trans (le_of_eq eq.symm) (le_max_right _ _)
  refine ⟨V, fun j hj => List.mem_toFinset.mpr (Array.mem_toList_iff.mpr (facts j hj).1),
    ?_, fun j hj => (facts j hj).2.2⟩
  exact le_trans (Nat.sub_le_iff_le_add'.mpr enough)
    (Finset.sum_le_sum fun j hj => (facts j hj).2.1)

/-- Each conflicting slot has feasible committee supports whose overlap is slashable. -/
private theorem slotSupports {a b : BeaconState p f}
    -- The mix history keeps the initial epoch's seed while its payments are in the window.
    (gap : p.MIN_SEED_LOOKAHEAD.toNat + 2 < p.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    -- The left run starts at `x` and ends at `a`.
    (left : Run c k ⟨f, x⟩ ⟨f, a⟩)
    -- The right run starts at `x` and ends at `b`.
    (right : Run c k ⟨f, x⟩ ⟨f, b⟩)
    -- The slot lies in the initial epoch of `x`.
    (epoch : computeEpochAtSlot p s = getCurrentEpoch x)
    -- The committee members at `x` for slot `s`.
    {m : Array ValidatorIndex} (read : slotCommitteeMembers x s = .ok m)
    -- The two endpoints record conflicting roots at slot `s`.
    (conflict : ∃ u v, getBlockRootAtSlot a s = .ok u ∧ getBlockRootAtSlot b s = .ok v ∧ u ≠ v) :
    -- Both gains are covered by committee subsets whose overlap is slashable.
    let C := m.toList.toFinset
    let w := fun j : ValidatorIndex => effectiveAt ⟨f, x⟩ j.toNat
    let L := fun j => max (w j) (effectiveAt ⟨f, a⟩ j.toNat)
    let R := fun j => max (w j) (effectiveAt ⟨f, b⟩ j.toNat)
    let old := (ForkedBeaconState.mk f x).slotPaymentWeight s
    ∃ A B : Finset ValidatorIndex,
      A ⊆ C ∧ B ⊆ C ∧
      (ForkedBeaconState.mk f a).slotPaymentWeight s - old ≤ stake L A ∧
      (ForkedBeaconState.mk f b).slotPaymentWeight s - old ≤ stake R B ∧
      ∀ j ∈ A ∩ B, SlashableAtEpoch left right (getCurrentEpoch x) j := by
  intro C w L R old
  obtain ⟨u, v, ru, rv, diff⟩ := conflict
  have nz : s ≠ 0 := by
    rintro rfl
    apply diff
    by_cases h : 0 < x.slot
    · exact Except.ok.inj ((blockRoot_of_chainSteps left.chainSteps h ru).symm.trans
        (blockRoot_of_chainSteps right.chainSteps h rv))
    obtain ⟨t, first, hu⟩ := firstSlot h left.chainSteps ru
    obtain ⟨z, second, hv⟩ := firstSlot h right.chainSteps rv
    rw [first, Except.ok.injEq] at second
    subst z
    exact Except.ok.inj (hu.symm.trans hv)
  obtain ⟨A, subA, wa, castA⟩ := support gap left nz epoch read ru
  obtain ⟨B, subB, wb, castB⟩ := support gap right nz epoch read rv
  refine ⟨A, B, subA, subB, wa, wb, fun j hj => ?_⟩
  obtain ⟨ma, mb⟩ := Finset.mem_inter.mp hj
  obtain ⟨d, one, od, rd⟩ := castA j ma
  obtain ⟨e, two, oe, re⟩ := castB j mb
  have ne : d ≠ e := fun eq => diff (rd.symm.trans ((congrArg (·.beaconBlockRoot) eq).trans re))
  exact ⟨d, e, .inl one, .inr two, isSlashableAttestationData_of_double ne (od.trans oe.symm),
    od, oe⟩

/-- Any pair of feasible supports bounds the slot conflict price from above. -/
private theorem price_le_of_supports {a b : BeaconState p f} {C A B : Finset ValidatorIndex}
    -- Both supports lie in `C`.
    (ha : A ⊆ C) (hb : B ⊆ C)
    -- `A` covers the left payment weight gain.
    (la : (ForkedBeaconState.mk f a).slotPaymentWeight s -
        (ForkedBeaconState.mk f x).slotPaymentWeight s ≤
      stake (fun j => max (effectiveAt ⟨f, x⟩ j.toNat) (effectiveAt ⟨f, a⟩ j.toNat)) A)
    -- `B` covers the right payment weight gain.
    (lb : (ForkedBeaconState.mk f b).slotPaymentWeight s -
        (ForkedBeaconState.mk f x).slotPaymentWeight s ≤
      stake (fun j => max (effectiveAt ⟨f, x⟩ j.toNat) (effectiveAt ⟨f, b⟩ j.toNat)) B) :
    -- The minimum overlap price is at most the initial stake of `A ∩ B`.
    paymentWeightConflictPrice x a b C s ≤
      stake (fun j : ValidatorIndex => effectiveAt ⟨f, x⟩ j.toNat) (A ∩ B) := by
  apply Nat.sInf_le
  refine ⟨C \ A, C \ B, Finset.sdiff_subset, Finset.sdiff_subset,
    (Nat.add_le_add_left la _).trans_eq (Finset.sum_sdiff ha),
    (Nat.add_le_add_left lb _).trans_eq (Finset.sum_sdiff hb), ?_⟩
  rw [sdiff_sup, Finset.sdiff_sdiff_eq_self ha, Finset.sdiff_sdiff_eq_self hb]

/-- EIP-7732 payment weight gains at conflicting roots bound slashable stake from below. -/
theorem paymentWeightConflict_slashable_stake {a b : BeaconState p f}
    -- The mix history keeps the initial epoch's seed while its payments are in the window.
    (gap : p.MIN_SEED_LOOKAHEAD.toNat + 2 < p.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    -- The left run starts at `x` and stays on fork `f`.
    (left : Run c k ⟨f, x⟩ ⟨f, a⟩)
    -- The right run starts at `x` and stays on fork `f`.
    (right : Run c k ⟨f, x⟩ ⟨f, b⟩)
    -- Select slots in the initial epoch and their committee members on `x`.
    (S : Finset Slot) (m : Slot → Array ValidatorIndex)
    -- Each slot lies in the initial epoch with known committees and conflicting endpoint roots.
    (details : ∀ s ∈ S, computeEpochAtSlot p s = getCurrentEpoch x ∧
      slotCommitteeMembers x s = .ok (m s) ∧
      ∃ u v, getBlockRootAtSlot a s = .ok u ∧ getBlockRootAtSlot b s = .ok v ∧ u ≠ v) :
    -- The runs expose at least the sum of slot conflict prices in slashable committee stake.
    let C := fun s => (m s).toList.toFinset
    let w := fun j : ValidatorIndex => effectiveAt ⟨f, x⟩ j.toNat
    ∃ D, (∀ j ∈ D, SlashableAtEpoch left right (getCurrentEpoch x) j) ∧
      ∑ s ∈ S, paymentWeightConflictPrice x a b (C s) s ≤ stake w (D ∩ S.biUnion C) := by
  intro C w
  have apart := disjointSeats S m (fun s hs => (details s hs).1) (fun s hs => (details s hs).2.1)
  have data (s) (hs : s ∈ S) :=
    slotSupports gap left right (details s hs).1 (details s hs).2.1 (details s hs).2.2
  choose! A B h using data
  let F := fun s => A s ∩ B s
  have sub : ∀ s ∈ S, F s ⊆ C s := fun s hs => Finset.inter_subset_left.trans (h s hs).1
  refine ⟨S.biUnion F, ?_, ?_⟩
  · intro j hj
    obtain ⟨s, hs, mem⟩ := Finset.mem_biUnion.mp hj
    exact (h s hs).2.2.2.2 j mem
  rw [Finset.inter_eq_left.mpr (Finset.biUnion_mono sub)]
  change ∑ s ∈ S, paymentWeightConflictPrice x a b (C s) s ≤ ∑ j ∈ S.biUnion F, w j
  rw [Finset.sum_biUnion (fun s hs t ht ne => (apart hs ht ne).mono (sub s hs) (sub t ht))]
  exact Finset.sum_le_sum fun s hs =>
    price_le_of_supports (h s hs).1 (h s hs).2.1 (h s hs).2.2.1 (h s hs).2.2.2.1

/-- A budget covers the sum of conflict prices iff it covers some feasible support overlap. -/
theorem sum_paymentWeightConflictPrice_le_iff {a b : BeaconState p f}
    -- The mix history keeps the initial epoch's seed while its payments are in the window.
    (gap : p.MIN_SEED_LOOKAHEAD.toNat + 2 < p.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    -- The left run starts at `x` and stays on fork `f`.
    (left : Run c k ⟨f, x⟩ ⟨f, a⟩)
    -- The right run starts at `x` and stays on fork `f`.
    (right : Run c k ⟨f, x⟩ ⟨f, b⟩)
    -- Select slots in the initial epoch and their committee members on `x`.
    (S : Finset Slot) (m : Slot → Array ValidatorIndex)
    -- Each slot lies in the initial epoch with known committees and conflicting endpoint roots.
    (details : ∀ s ∈ S, computeEpochAtSlot p s = getCurrentEpoch x ∧
      slotCommitteeMembers x s = .ok (m s) ∧
      ∃ u v, getBlockRootAtSlot a s = .ok u ∧ getBlockRootAtSlot b s = .ok v ∧ u ≠ v)
    -- The candidate slashable-stake budget.
    (budget : Nat) :
    -- The budget covers the sum of prices iff it covers the overlap of some feasible supports.
    let C := fun s => (m s).toList.toFinset
    let w := fun j : ValidatorIndex => effectiveAt ⟨f, x⟩ j.toNat
    let L := fun j => max (effectiveAt ⟨f, x⟩ j.toNat) (effectiveAt ⟨f, a⟩ j.toNat)
    let R := fun j => max (effectiveAt ⟨f, x⟩ j.toNat) (effectiveAt ⟨f, b⟩ j.toNat)
    let old := (ForkedBeaconState.mk f x).slotPaymentWeight
    (∑ s ∈ S, paymentWeightConflictPrice x a b (C s) s) ≤ budget ↔
      ∃ A B : Slot → Finset ValidatorIndex,
        (∀ s ∈ S, A s ⊆ C s ∧ B s ⊆ C s ∧
          (ForkedBeaconState.mk f a).slotPaymentWeight s - old s ≤ stake L (A s) ∧
          (ForkedBeaconState.mk f b).slotPaymentWeight s - old s ≤ stake R (B s)) ∧
        stake w (S.biUnion fun s => A s ∩ B s) ≤ budget := by
  intro C w L R old
  have apart := disjointSeats S m (fun s hs => (details s hs).1) (fun s hs => (details s hs).2.1)
  have total (F : Slot → Finset ValidatorIndex) (sub : ∀ s ∈ S, F s ⊆ C s) :
      stake w (S.biUnion F) = ∑ s ∈ S, stake w (F s) := by
    apply Finset.sum_biUnion
    exact fun s hs t ht ne => (apart hs ht ne).mono (sub s hs) (sub t ht)
  constructor
  · intro le
    have opt (s) (hs : s ∈ S) :
        ∃ A B : Finset ValidatorIndex,
          A ⊆ C s ∧ B ⊆ C s ∧
          (ForkedBeaconState.mk f a).slotPaymentWeight s - old s ≤ stake L A ∧
          (ForkedBeaconState.mk f b).slotPaymentWeight s - old s ≤ stake R B ∧
          paymentWeightConflictPrice x a b (C s) s = stake w (A ∩ B) := by
      -- The two runs witness feasibility, so the infimum is attained.
      obtain ⟨A0, B0, ha0, hb0, la0, lb0, -⟩ :=
        slotSupports gap left right (details s hs).1 (details s hs).2.1 (details s hs).2.2
      have nonemp : ∃ n, n ∈ {n : Nat | ∃ U V : Finset ValidatorIndex,
          U ⊆ C s ∧ V ⊆ C s ∧
          stake L U + ((ForkedBeaconState.mk f a).slotPaymentWeight s - old s) ≤ stake L (C s) ∧
          stake R V + ((ForkedBeaconState.mk f b).slotPaymentWeight s - old s) ≤ stake R (C s) ∧
          n = stake w (C s \ (U ∪ V))} := by
        refine ⟨stake w (A0 ∩ B0), C s \ A0, C s \ B0, Finset.sdiff_subset, Finset.sdiff_subset,
          (Nat.add_le_add_left la0 _).trans_eq (Finset.sum_sdiff ha0),
          (Nat.add_le_add_left lb0 _).trans_eq (Finset.sum_sdiff hb0), ?_⟩
        rw [sdiff_sup, Finset.sdiff_sdiff_eq_self ha0, Finset.sdiff_sdiff_eq_self hb0]
      obtain ⟨U, V, hu, hv, lu, lv, eq⟩ := Nat.sInf_mem nonemp
      refine ⟨C s \ U, C s \ V, Finset.sdiff_subset, Finset.sdiff_subset, ?_, ?_, ?_⟩
      · have e : stake L (C s \ U) + stake L U = stake L (C s) := Finset.sum_sdiff hu
        omega
      · have e : stake R (C s \ V) + stake R V = stake R (C s) := Finset.sum_sdiff hv
        omega
      · simpa only [paymentWeightConflictPrice, sdiff_sup] using eq
    choose! A B h using opt
    refine ⟨A, B, fun s hs => ⟨(h s hs).1, (h s hs).2.1, (h s hs).2.2.1, (h s hs).2.2.2.1⟩, ?_⟩
    rw [total _ (fun s hs => Finset.inter_subset_left.trans (h s hs).1)]
    exact le_trans (Finset.sum_le_sum fun s hs => (h s hs).2.2.2.2.symm.le) le
  · rintro ⟨A, B, h, le⟩
    rw [total _ (fun s hs => Finset.inter_subset_left.trans (h s hs).1)] at le
    exact le_trans
      (Finset.sum_le_sum fun s hs =>
        price_le_of_supports (h s hs).1 (h s hs).2.1 (h s hs).2.2.1 (h s hs).2.2.2) le

end EthLib.Consensus.DirectSafety
