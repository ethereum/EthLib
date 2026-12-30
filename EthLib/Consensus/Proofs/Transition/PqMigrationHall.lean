module

public import EthLib.Consensus.Proofs.Transition.PqRegistrations
public import EthLib.Consensus.Proofs.Transition.UpgradePq
import EthLib.Consensus.Proofs.Transition.PqRegistrationContracts
import Mathlib.Combinatorics.Hall.Finite

/-!
# Proofs: Hall's criterion for covering a validator cohort at PQ migration

Hall's criterion characterizes when one request order covers a validator cohort at PQ migration.
-/

@[expose] public section

namespace EthLib.Consensus

set_option autoImplicit false

/-!
# Covering validators by ordering a payload's PQ registrations

A validator can replace its registration, but cannot take a key that another validator holds.

Hall's condition on the initial and authorized keys decides whether one order covers the cohort.
-/

open EthLib EthLib.Base EthLib.Consensus
variable {p : Preset}
private abbrev StateH (p : Preset) := BeaconState p .hegota
private abbrev Req := ValidatorPQRegistrationRequest
private abbrev rows (s : StateH p) := (s.validatorPqRegistrations (by decide)).data

-- The parent contract uses this fold once the registry bounds rule out index errors.
private abbrev step (s : StateH p) (q : Req) :=
  (processValidatorPqRegistrationRequest s (by decide) q).toOption.getD s

private def auth (s : StateH p) (i : ValidatorIndex) (q : Req) : Bool :=
  (findValidatorByPubkey s q.validatorPubkey).map Fin.val == some i.toNat &&
    s.validators.data[i.toNat]?.any (fun v => v.exitEpoch == FAR_FUTURE_EPOCH &&
      hasExecutionWithdrawalCredential v &&
      credentialAddress v.withdrawalCredentials == q.sourceAddress)

private def covered (s : StateH p) (c : Finset ValidatorIndex) : Prop :=
  ∀ i : c, ∃ e ∈ rows s, e.validatorIndex = i.val

-- The suffix may overwrite an entry but cannot remove its owner.
private theorem persists (s : StateH p) (xs : List Req) (c : Finset ValidatorIndex)
    (done : covered s c) : covered (xs.foldl step s) c := by
  induction xs generalizing s with
  | nil => exact done
  | cons q xs ih =>
    apply ih
    unfold step
    cases h : processValidatorPqRegistrationRequest s (by decide) q with
    | error => exact done
    | ok t =>
      change covered t c
      rcases processValidatorPqRegistrationRequest_cases h with rfl |
        ⟨pos, j, r, found, idx, -, -, -, write, slot⟩
      · exact done
      have own : r.validatorIndex = j := by
        rcases validatorPqRegistration?_cases write with ⟨-, -, rfl⟩ |
          ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩ <;> rfl
      intro i
      obtain ⟨e, he, ei⟩ := done i
      rcases (processValidatorPqRegistrationRequest_provenance h).2 e he with stays | hit
      · exact ⟨e, stays, ei⟩
      rw [found, Option.map_some, Option.some.injEq] at hit
      have eq : j = e.validatorIndex := UInt64.toNat_inj.mp
        ((Uint64.ofNatChecked_ok_iff.mp idx).2.trans hit)
      refine ⟨r, ?_, own.trans (eq.trans ei)⟩
      rcases slot with ⟨-, rfl⟩ | ⟨f, -, rfl⟩
      · exact Array.mem_push.mpr (.inr rfl)
      · exact Array.mem_set f.isLt

private theorem take_free {s : StateH p} {q : Req} {i : ValidatorIndex}
    (a : auth s i q = true) (self : consolidationTarget q.pqData = none)
    (free : ∀ e ∈ rows s, pqKey e.pqData ≠ pqKey q.pqData) :
    ∃ t, processValidatorPqRegistrationRequest s (by decide) q = .ok t ∧
      ∃ e ∈ rows t, e.validatorIndex = i ∧ pqKey e.pqData = pqKey q.pqData := by
  simp only [auth, Bool.and_eq_true, beq_iff_eq, Option.map_eq_some_iff,
    Option.any_eq_true] at a
  obtain ⟨⟨pos, found, val⟩, v, hv, ⟨live, exec⟩, addr⟩ := a
  have idx : Uint64.ofNatChecked pos.val = .ok i :=
    Uint64.ofNatChecked_ok_iff.mpr ⟨by rw [val]; exact i.toNat_lt, val.symm⟩
  rw [← val, Array.getElem?_eq_getElem pos.isLt, Option.some.injEq] at hv
  subst v
  have fresh : ((s.validatorPqRegistrations (by decide)).data.any fun r =>
      r.validatorIndex != i && pqKey r.pqData == pqKey q.pqData) = false := by
    rw [Array.any_eq_false']
    exact fun e he h => free e he (beq_iff_eq.mp (Bool.and_eq_true_iff.mp h).2)
  unfold processValidatorPqRegistrationRequest validatorPqRegistration?
  simp only [found, idx, liftAccessor, liftArith, Except.mapError, pure, Except.pure,
    bind, Except.bind, Fin.getElem_fin, live, beq_self_eq_true, exec, addr, self, fresh,
    Bool.false_eq_true, ↓reduceIte]
  cases (s.validatorPqRegistrations (by decide)).data.findFinIdx? (·.validatorIndex == i) with
  | some f => exact ⟨_, rfl, _, Array.mem_set f.isLt, rfl, rfl⟩
  | none => exact ⟨_, rfl, _, Array.mem_push.mpr (.inr rfl), rfl, rfl⟩

-- Before the cohort is covered there are fewer rows than assigned keys.
private theorem gap {s : StateH p} {c : Finset ValidatorIndex}
    (onlyC : ∀ e ∈ rows s, e.validatorIndex ∈ c)
    (unique : ((rows s).toList.map (·.validatorIndex)).Nodup)
    (f : c → Bytes40) (inj : Function.Injective f) (miss : ¬covered s c) :
    ∃ i, ∀ e ∈ rows s, pqKey e.pqData ≠ f i := by
  let owners := (rows s).toList.map (·.validatorIndex)
  have sub : owners.toFinset ⊆ c := by
    intro i hi
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hi)
    exact onlyC e (Array.mem_toList_iff.mp he)
  have small := Finset.card_lt_card (show owners.toFinset ⊂ c from ⟨sub, fun back =>
    miss fun i => by simpa [owners] using back i.property⟩)
  rw [List.toFinset_card_of_nodup unique, List.length_map] at small
  let keys := (rows s).toList.map (fun e => pqKey e.pqData)
  by_contra no
  have subK : Finset.univ.image f ⊆ keys.toFinset := by
    intro k hk
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hk
    by_contra away
    exact no ⟨i, fun e he eq => away (List.mem_toFinset.mpr
      (List.mem_map.mpr ⟨e, Array.mem_toList_iff.mpr he, eq⟩))⟩
  have big := (Finset.card_le_card subK).trans (List.toFinset_card_le keys)
  rw [Finset.card_image_of_injective _ inj, Finset.card_univ, Fintype.card_coe,
    show keys.length = (rows s).toList.length from List.length_map _] at big
  exact Nat.not_le_of_lt small big

-- There is no need to rotate a cycle of keys among owners who already have entries.
private theorem schedule {c : Finset ValidatorIndex} (f : c → Bytes40)
    -- The matching assigns different keys to different owners.
    (inj : Function.Injective f) (s : StateH p) (xs : List Req)
    -- Only cohort members hold rows while some member lacks one.
    (onlyC : ∀ e ∈ rows s, e.validatorIndex ∈ c)
    -- Each owner occupies at most one row.
    (unique : ((rows s).toList.map (·.validatorIndex)).Nodup)
    -- No request redirects a registration to another validator.
    (self : ∀ q ∈ xs, consolidationTarget q.pqData = none)
    -- Each assigned key is installed on its owner or has a pending authorized request.
    (edge : ∀ i : c, (∃ e ∈ rows s, e.validatorIndex = i.val ∧ pqKey e.pqData = f i) ∨
      ∃ q ∈ xs, auth s i.val q = true ∧ pqKey q.pqData = f i) :
    -- Use every request, including retries and requests from outside the cohort.
    ∃ ys, xs.Perm ys ∧ covered (ys.foldl step s) c := by
  by_cases done : covered s c
  · exact ⟨xs, .refl _, persists s xs c done⟩
  obtain ⟨i, free⟩ := gap onlyC unique f inj done
  rcases edge i with ⟨e, he, -, key⟩ | ⟨q, hq, a, key⟩
  · exact (free e he key).elim
  obtain ⟨t, h, r, hr, ri, rk⟩ := take_free a (self q hq) (by rw [key]; exact free)
  have reads := processValidatorPqRegistrationRequest_provenance h
  have owner := beq_iff_eq.mp (Bool.and_eq_true_iff.mp a).1
  have inside : ∀ e ∈ rows t, e.validatorIndex ∈ c := by
    intro e he
    rcases reads.1 e he with old | new
    · exact onlyC e old
    have eq := UInt64.toNat_inj.mp (Option.some.inj (new.2.1.symm.trans owner))
    exact eq.symm ▸ i.property
  have stable (j : c) (w : Req) : auth t j.val w = auth s j.val w := by
    obtain ⟨_, rfl⟩ := processValidatorPqRegistrationRequest_eq h
    rfl
  -- Erase one occurrence even if the write only replaced a key and added no new owner.
  obtain ⟨ys, perm, cov⟩ := schedule f inj t (xs.erase q) inside
    (processValidatorPqRegistrationRequest_indices_nodup h unique)
    (fun w hw => self w (List.mem_of_mem_erase hw)) (by
      intro j
      by_cases same : j = i
      · subst j; exact .inl ⟨r, hr, ri, rk.trans key⟩
      rcases edge j with ⟨e, he, ej, ek⟩ | ⟨w, hw, aw, wk⟩
      · refine .inl ⟨e, (reads.2 e he).resolve_right (fun hit => ?_), ej, ek⟩
        rw [ej] at hit
        exact same (Subtype.ext (UInt64.toNat_inj.mp (Option.some.inj (hit.symm.trans owner))))
      · have ne : w ≠ q := by rintro rfl; exact same (inj (wk.symm.trans key))
        exact .inr ⟨w, (List.mem_erase_of_ne ne).mpr hw, (stable j w).trans aw, wk⟩)
  refine ⟨q :: ys, (List.perm_cons_erase hq).trans (perm.cons q), ?_⟩
  rw [List.foldl_cons, show step s q = t by unfold step; rw [h]; rfl]
  exact cov
termination_by xs.length
decreasing_by
  rw [List.length_erase_of_mem hq]
  have := List.length_pos_of_mem hq
  omega

private theorem with_builders (s : StateH p) (ys : List BuilderPQRegistrationRequest)
    (c : Finset ValidatorIndex) (done : covered s c) :
    covered (ys.foldl (fun u q =>
      (processBuilderPqRegistrationRequest u (by decide) q).toOption.getD u) s) c := by
  induction ys generalizing s with
  | nil => exact done
  | cons q ys ih =>
    rw [List.foldl_cons]
    apply ih
    cases h : processBuilderPqRegistrationRequest s (by decide) q with
    | error => exact done
    | ok t =>
      obtain ⟨_, rfl⟩ := processBuilderPqRegistrationRequest_eq h
      exact done

/-- One ordering covers the cohort at migration iff every subset has enough distinct keys.

Each initial owner may offer its old key as well as new ones. -/
theorem exists_perm_processParentPqRegistrations_covered_iff (s : BeaconState p .hegota)
    (payload : ExecutionRequests p .hegota)
    -- Fix the cohort in the fork where validator registrations are processed.
    (c : Finset ValidatorIndex) (heze : Fork.hegota ≤ Fork.hegota ∧ Fork.hegota < Fork.pq)
    -- Both registration tables start with distinct owners and distinct keys.
    (hg : Fork.glamsterdam ≤ Fork.hegota) (distinct : PqRegistrationsDistinct s heze)
    -- Every builder position fits in a 64-bit index.
    (builders : (s.builders hg).data.size ≤ UInt64.size) :
    -- The same bound holds for validator positions.
    let vals := s.validators.data
    vals.size ≤ UInt64.size →
    -- Only the first 40 bytes count for key conflicts.
    let key := fun d : Vector UInt8 80 => pqKey d (Nat.le_add_right 40 40)
    let legacy := vals.map (computeLegacyXmssPubkey ·.pubkey.bytes)
    let initial := (s.validatorPqRegistrations heze).data
    let xs := (payload.validatorPqRegistrations heze.1).data.toList
    let inC := fun i : ValidatorIndex => i ∈ c
    -- Initial entries are self-registrations in the cohort and use no validator legacy key.
    (∀ e ∈ initial, inC e.validatorIndex ∧ e.targetIndex = e.validatorIndex ∧
      legacy.contains ⟨key e.pqData⟩ = false) →
    -- Validator requests neither consolidate nor propose a validator legacy key.
    (∀ q ∈ xs, consolidationTarget q.pqData = none ∧ legacy.contains ⟨key q.pqData⟩ = false) →
    -- Count each initial or authorized key once, even if another owner holds it.
    let I := Subtype inC
    let idx : I → ValidatorIndex := Subtype.val
    let keys := fun i : I =>
      let n := (idx i).toNat
      let requests := xs.filter fun q =>
        (vals.findFinIdx? (·.pubkey == q.validatorPubkey)).map Fin.val == some n &&
          vals[n]?.any (fun v => v.exitEpoch == FAR_FUTURE_EPOCH &&
            hasExecutionWithdrawalCredential v &&
            credentialAddress v.withdrawalCredentials == q.sourceAddress)
      ((initial.toList.filter (·.validatorIndex == idx i)).map (fun e => key e.pqData) ++
        requests.map (fun q => key q.pqData)).toFinset
    -- One permutation of the entire list puts every cohort member in the migration filter.
    (∃ (ys : ValidatorPQRegistrationRequests p) (t : BeaconState p .hegota),
      xs.Perm ys.data.toList ∧
      processParentPqRegistrations s { payload with validatorPqRegistrations := fun _ => ys } =
        .ok t ∧ ∀ i : I, ∃ e ∈ getValidatorPqRegistrations t, e.validatorIndex = idx i) ↔
    -- Equivalently, each subset of the cohort has at least as many keys as members.
    ∀ u : Finset I, u.card ≤ (u.biUnion keys).card := by
  intro vals fits key legacy initial xs inC start fresh I idx keys
  have mem (i : c) (k : Bytes40) : k ∈ keys i ↔
      (∃ e ∈ rows s, e.validatorIndex = i.val ∧ pqKey e.pqData = k) ∨
      ∃ q ∈ xs, auth s i.val q = true ∧ pqKey q.pqData = k := by
    simp only [keys, List.mem_toFinset, List.mem_append, List.mem_map, List.mem_filter,
      Array.mem_toList_iff, beq_iff_eq, and_assoc]
    rfl
  rw [Finset.all_card_le_biUnion_card_iff_existsInjective']
  constructor
  · -- The migration filter supplies self-registrations, so distinct rows give distinct keys.
    rintro ⟨ys, t, perm, h, done⟩
    have unique := (processParentPqRegistrations_distinct h distinct).1
    have fromRow := (processParentPqRegistrations_provenance (heze := by decide) h).1
    choose e he own using done
    change ∀ i : c, (e i).validatorIndex = i.val at own
    have data (i : c) : e i ∈ rows t ∧ (e i).targetIndex = (e i).validatorIndex := by
      obtain ⟨a, b⟩ := Array.mem_filter.mp (he i)
      exact ⟨a, beq_iff_eq.mp (Bool.and_eq_true_iff.mp b).1⟩
    refine ⟨fun i => pqKey (e i).pqData, ?_, fun i => (mem _ _).mpr ?_⟩
    · intro i j eq
      have same := List.inj_on_of_nodup_map unique (Array.mem_toList_iff.mpr (data i).1)
        (Array.mem_toList_iff.mpr (data j).1) (by
          simp [ValidatorPQRegistration.distinctKey, (data i).2, (data j).2, eq])
      exact Subtype.ext ((own i).symm.trans (same ▸ own j))
    rcases fromRow (e i) (data i).1 with old | ⟨q, hq, claim⟩
    · exact .inl ⟨e i, old, own i, rfl⟩
    have inside := perm.mem_iff.mpr (Array.mem_toList_iff.mpr hq)
    have no := (fresh q inside).1
    obtain ⟨⟨-, shape⟩, hit, v, hv, exit, cred, addr⟩ := claim
    rcases shape with ⟨_, eq, _⟩ | ⟨_, bad, _⟩
    · exact .inr ⟨q, inside, by simp [auth, ← own i, hit, hv, exit, cred, addr], by simp [eq]⟩
    · simp [no] at bad
  · -- Use the matching to choose an order, not to prescribe the final keys.
    rintro ⟨f, inj, edges⟩
    obtain ⟨ys, perm, cov⟩ := schedule f inj s xs (fun e he => (start e he).1)
      distinct.2.1 (fun q hq => (fresh q hq).1)
      (fun i => (mem i _).mp (edges i))
    let batch : ValidatorPQRegistrationRequests p := ⟨ys.toArray, by
      rw [List.size_toArray, ← perm.length_eq]
      simpa [xs] using (payload.validatorPqRegistrations (by decide)).bound⟩
    let req := { payload with validatorPqRegistrations := fun _ => batch }
    have pm : xs.Perm batch.data.toList := by simpa [batch] using perm
    have ex : ∃ t, processParentPqRegistrations s req = .ok t ∧ covered t c := by
      simp only [processParentPqRegistrations_eq_ok_iff (fork := .hegota) (by decide),
        ← Array.foldl_toList]
      refine ⟨_, ⟨fun q _ pos _ => ⟨pos.isLt.trans_le fits, fun _ _ _ _ j _ _ =>
        j.isLt.trans_le fits⟩, fun q _ pos _ => pos.isLt.trans_le builders, rfl⟩, ?_⟩
      apply with_builders
      simpa [req, batch, step] using cov
    obtain ⟨t, h, done⟩ := ex
    refine ⟨batch, t, pm, h, fun i => ?_⟩
    obtain ⟨e, he, ei⟩ := done i
    refine ⟨e, Array.mem_filter.mpr ⟨he, ?_⟩, ei⟩
    obtain ⟨_, _, frame⟩ := processParentPqRegistrations_eq h
    have same : t.validators = s.validators := by rw [frame]
    rw [same]
    dsimp only [legacy, key, vals] at start fresh
    rcases (processParentPqRegistrations_provenance (heze := by decide) h).1 e he with old |
      ⟨q, hq, claim⟩
    · rw [(start e old).2.1, (start e old).2.2, beq_self_eq_true]; rfl
    have inside := pm.mem_iff.mpr (Array.mem_toList_iff.mpr hq)
    obtain ⟨no, ok⟩ := fresh q inside
    rcases claim.1.2 with ⟨_, eq, self, _⟩ | ⟨_, bad, _⟩
    · rw [self, eq, ok, beq_self_eq_true]; rfl
    · simp [no] at bad

end EthLib.Consensus
