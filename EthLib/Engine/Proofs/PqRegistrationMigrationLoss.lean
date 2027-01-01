module

public import EthLib.Consensus.Proofs.Transition.PqRegistrationContracts
public import EthLib.Consensus.Proofs.Transition.UpgradePq
public import EthLib.Engine.Proofs.PqRegistrationRequests

/-!
# Proofs: each PQ migration loss costs a distinct extra EIP-8483 queue record

Consider a cohort of authorized validator PQ registration offers with distinct keys.

Every validator that loses activity at the PQ fork despite keeping its rows costs one extra record.

Each charged record is either an earlier key-stealing request or a later harmful overwrite.
-/

@[expose] public section

namespace EthLib.Engine

open EthLib.Consensus EthLib.Execution.Evm EthLib.Execution.State EthLib.Execution.Blocks
open EthLib.Base

private abbrev HegotaState (p : Preset) := BeaconState p .hegota
private abbrev ValRegReq := ValidatorPQRegistrationRequest

private abbrev validatorRegs {p : Preset} (s : HegotaState p) :=
  (s.validatorPqRegistrations (of_decide_eq_true rfl)).data

private abbrev reqOwner {p : Preset} (s : HegotaState p) (q : ValRegReq) :=
  (findValidatorByPubkey s q.validatorPubkey).map Fin.val

private abbrev reqKey (q : ValRegReq) := pqKey q.pqData (Nat.le_add_right 40 40)

/-- An offer is authorized for validator `i` in state `s`. -/
private def AuthorizedOffer {p : Preset} (s : HegotaState p) (i : ValidatorIndex)
    (r : ValRegReq) : Prop :=
  reqOwner s r = some i.toNat ∧ ∃ v, s.validators.data[i.toNat]? = some v ∧
    v.exitEpoch = FAR_FUTURE_EPOCH ∧ hasExecutionWithdrawalCredential v = true ∧
    credentialAddress v.withdrawalCredentials = r.sourceAddress

/-- No other validator holds the offer's PQ key in state `s`. -/
private def KeyFree {p : Preset} (s : HegotaState p) (i : ValidatorIndex) (r : ValRegReq) : Prop :=
  ∀ e ∈ validatorRegs s, pqKey e.pqData = reqKey r → e.validatorIndex = i

/-- A PQ key collides with some validator's legacy XMSS key at the fork state. -/
private def LegacyKey {p : Preset} (pre : HegotaState p) (k : Bytes40) : Prop :=
  ∃ v ∈ pre.validators.data, (computeLegacyXmssPubkey v.pubkey.bytes).bytes = k

/-- A request either consolidates or collides with a legacy key at the fork state. -/
private def HarmfulReq {p : Preset} (pre : HegotaState p) (q : ValRegReq) : Prop :=
  consolidationTarget q.pqData ≠ none ∨ LegacyKey pre (reqKey q)

/-- A request by another validator competes for the same PQ key as offer `r`. -/
private def StealsKey {p : Preset} (s : HegotaState p) (i : ValidatorIndex)
    (r q : ValRegReq) : Prop :=
  reqKey q = reqKey r ∧ ∃ j, reqOwner s q = some j ∧ j ≠ i.toNat

/-- A request owned by validator `i` carries a harmful payload. -/
private def HarmfulOverwrite {p : Preset} (s pre : HegotaState p) (i : ValidatorIndex)
    (q : ValRegReq) : Prop :=
  reqOwner s q = some i.toNat ∧ HarmfulReq pre q

/-- Validator `i` holds a self-targeting registration row with a non-legacy PQ key. -/
private def CoveredAtFork {p : Preset} (pre : HegotaState p) (i : ValidatorIndex)
    (s : HegotaState p) : Prop :=
  ∃ e ∈ validatorRegs s, e.validatorIndex = i ∧ e.targetIndex = e.validatorIndex ∧
    ¬LegacyKey pre (pqKey e.pqData)

variable {preset : Preset} {s t pre : BeaconState preset .hegota}
  {i : ValidatorIndex} {p q : ValidatorPQRegistrationRequest}

/-- Matching PQ keys have matching consolidation markers. -/
private theorem consolidationTarget_none_of_pqKey_eq {d : Vector UInt8 80}
    (eq : pqKey d = reqKey p) (self : consolidationTarget p.pqData = none) :
    consolidationTarget d = none := by
  have first : (Vector.ofFn fun j : Fin 32 => d[j.val]) =
      Vector.ofFn fun j : Fin 32 => p.pqData[j.val] := by
    apply Vector.ext; intro j hj
    have h := congrArg (fun k : Bytes40 => k[j]'(by omega)) eq
    simpa only [reqKey, pqKey, Vector.getElem_ofFn] using h
  unfold consolidationTarget at self ⊢; rw [first]
  split
  · rename_i zero; simp [zero] at self
  · rfl

/-- Processing an authorized non-legacy offer with a free key establishes coverage. -/
private theorem covered_of_install (auth : AuthorizedOffer s i p)
    (self : consolidationTarget p.pqData = none) (fresh : ¬LegacyKey pre (reqKey p))
    (clear : KeyFree s i p)
    (step : processValidatorPqRegistrationRequest s (of_decide_eq_true rfl) p = .ok t) :
    CoveredAtFork pre i t := by
  obtain ⟨hit, v, hv, exit, cred, addr⟩ := auth
  obtain ⟨pos, found, val⟩ := Option.map_eq_some_iff.mp hit
  rw [← val, Array.getElem?_eq_getElem pos.isLt, Option.some.injEq] at hv; subst v
  obtain ⟨written, hw, out⟩ := ((processValidatorPqRegistrationRequest_eq_ok_iff.mp step).2
    pos found).2.1 ⟨exit, cred, addr⟩
  have idx : pos.val.toUInt64 = i := by simp [val]
  rw [idx] at hw out
  have shape := ((validatorPqRegistration?_eq_ok_iff.mp hw).1 self).1 fun e he =>
    or_iff_not_imp_left.mpr fun other eq => other (clear e he eq)
  rw [shape] at out
  cases slot : (validatorRegs s).findFinIdx? (·.validatorIndex == i) <;> rw [slot] at out <;>
    subst t
  · exact ⟨_, Array.mem_push.mpr (.inr rfl), rfl, rfl, fresh⟩
  · rename_i f; exact ⟨_, Array.mem_set f.isLt, rfl, rfl, fresh⟩

/-- A single non-harmful request preserves coverage for validator `i`. -/
private theorem covered_of_step (done : CoveredAtFork pre i s)
    (safe : reqOwner s q = some i.toNat → ¬HarmfulReq pre q)
    (step : processValidatorPqRegistrationRequest s (of_decide_eq_true rfl) q = .ok t) :
    CoveredAtFork pre i t := by
  by_cases hit : reqOwner s q = some i.toNat
  · rcases processValidatorPqRegistrationRequest_cases step with rfl |
      ⟨pos, j, r, found, idx, -, -, -, write, slot⟩
    · exact done
    have good := safe hit
    have same : j = i := UInt64.toNat_inj.mp ((Uint64.ofNatChecked_ok_iff.mp idx).2.trans
      (Option.some.inj ((congrArg (Option.map Fin.val) found).symm.trans hit)))
    rcases validatorPqRegistration?_cases write with ⟨-, -, rfl⟩ | ⟨_, _, _, target, -⟩
    · rcases slot with ⟨-, rfl⟩ | ⟨f, -, rfl⟩
      · exact ⟨_, Array.mem_push.mpr (.inr rfl), same, rfl, fun h => good (.inr h)⟩
      · exact ⟨_, Array.mem_set f.isLt, same, rfl, fun h => good (.inr h)⟩
    · exact (good (.inl (by simp [target]))).elim
  obtain ⟨e, he, ei, rest⟩ := done
  exact ⟨e, ((processValidatorPqRegistrationRequest_provenance step).2 e he).resolve_right
    (by rw [ei]; exact hit), ei, rest⟩

/-- A sequence of requests without harmful overwrites preserves coverage. -/
private theorem covered_of_foldlM {xs : List ValRegReq} (done : CoveredAtFork pre i s)
    (safe : ∀ q ∈ xs, ¬HarmfulOverwrite s pre i q)
    (run : xs.foldlM (processValidatorPqRegistrationRequest · (of_decide_eq_true rfl) ·) s =
      .ok t) : CoveredAtFork pre i t := by
  induction xs generalizing s with
  | nil => cases run; exact done
  | cons q xs ih =>
    rw [List.foldlM_cons, bind_ok_iff] at run
    obtain ⟨u, step, tail⟩ := run
    have done' := covered_of_step done (fun h b => safe q List.mem_cons_self ⟨h, b⟩) step
    obtain ⟨_, rfl⟩ := processValidatorPqRegistrationRequest_eq step
    exact ih done' (fun r hr => safe r (List.mem_cons_of_mem q hr)) tail

/-- Without an earlier key steal or later harmful overwrite, the batch establishes coverage. -/
private theorem covered_of_fifo_split {xs : List ValRegReq} {o : Nat}
    -- The offer appears at position `o` in the batch.
    (atO : xs[o]? = some p)
    -- The offer is authorized for validator `i`.
    (auth : AuthorizedOffer s i p)
    -- The offer does not target a consolidation.
    (self : consolidationTarget p.pqData = none)
    -- The offer's PQ key is not a legacy key at the fork.
    (fresh : ¬LegacyKey pre (reqKey p))
    -- No other validator holds the offer's PQ key at entry.
    (clear : KeyFree s i p)
    -- No earlier record in the batch steals the offer's PQ key.
    (noPre : ∀ k < o, ∀ q, xs[k]? = some q → ¬StealsKey s i p q)
    -- No later record in the batch overwrites validator `i` with a harmful payload.
    (noSuf : ∀ k, o < k → ∀ q, xs[k]? = some q → ¬HarmfulOverwrite s pre i q)
    -- Processing the batch succeeds.
    (run : xs.foldlM (processValidatorPqRegistrationRequest · (of_decide_eq_true rfl) ·) s =
      .ok t) :
    -- Validator `i` is covered after the batch finishes.
    CoveredAtFork pre i t := by
  induction xs generalizing s o with
  | nil => simp at atO
  | cons q xs ih =>
    rw [List.foldlM_cons, bind_ok_iff] at run
    obtain ⟨u, step, tail⟩ := run
    cases o with
    | zero =>
      simp at atO; subst q
      have cov := covered_of_install auth self fresh clear step
      obtain ⟨_, rfl⟩ := processValidatorPqRegistrationRequest_eq step
      refine covered_of_foldlM cov (fun r hr => ?_) tail
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hr
      exact noSuf (k + 1) (Nat.succ_pos k) _ (by simp [List.getElem?_eq_getElem hk])
    | succ o =>
      simp at atO
      have next : KeyFree u i p := by
        intro e he eq
        rcases (processValidatorPqRegistrationRequest_provenance step).1 e he with old | new
        · exact clear e old eq
        rcases new.1.2 with ⟨-, data, -⟩ | ⟨_, -, -, -, -, zero, -⟩
        · rw [data] at eq; by_contra other
          exact noPre 0 (Nat.succ_pos o) q rfl
            ⟨eq, e.validatorIndex.toNat, new.2.1, fun h => other (UInt64.toNat_inj.mp h)⟩
        · rw [zero] at eq
          exact absurd (consolidationTarget_none_of_pqKey_eq eq self) (of_decide_eq_true rfl)
      obtain ⟨_, rfl⟩ := processValidatorPqRegistrationRequest_eq step
      refine ih atO ?_ next (fun k hk => noPre (k + 1) (Nat.succ_lt_succ hk))
        (fun k hk => noSuf (k + 1) (Nat.succ_lt_succ hk)) tail
      exact auth

/-- A covered active validator whose rows survive to the fork stays active after the PQ fork. -/
private theorem active_after_pq_of_covered {config : EthLib.Consensus.Config}
    {post : BeaconState preset .pq}
    -- The PQ fork upgrade succeeds from `pre` to `post`.
    (upgrade : upgradeToPq config pre = .ok post)
    -- Validator `i` is active at the fork epoch before the upgrade.
    (live : isActiveAt pre (getCurrentEpoch pre) i.toNat = true)
    -- All rows for validator `i` present in `t` are still present at the fork state `pre`.
    (kept : (validatorRegs t).all
      (fun e => e.validatorIndex != i || (validatorRegs pre).contains e) = true)
    -- Validator `i` holds a valid self-targeting non-legacy row in `t`.
    (done : CoveredAtFork pre i t) :
    -- Validator `i` remains active after the PQ fork upgrade.
    isActiveAt post (getCurrentEpoch pre) i.toNat = true := by
  obtain ⟨e, he, ei, self, fresh⟩ := done
  have atFork : e ∈ validatorRegs pre := by simpa [ei] using Array.all_eq_true'.mp kept e he
  have accepted : e ∈ getValidatorPqRegistrations pre := by
    refine Array.mem_filter.mpr ⟨atFork, Bool.and_eq_true_iff.mpr ⟨beq_iff_eq.mpr self, ?_⟩⟩
    rw [Bool.not_eq_true', Bool.eq_false_iff]; intro hit
    obtain ⟨v, hv, eq⟩ := Array.mem_map.mp (Array.contains_iff_mem.mp hit)
    exact fresh ⟨v, hv, congrArg (·.bytes) eq⟩
  rw [upgradeToPq_isActiveAt upgrade, live, Bool.true_and, Bool.or_eq_true]
  exact .inr (Array.any_eq_true'.mpr ⟨e, accepted, by simp [ei]⟩)

/-- Distinct key steals and harmful overwrites are disjoint from the offers and from each other. -/
private theorem separate_rivals {rows : Array ValRegReq} {c l : Finset ValidatorIndex}
    {plan rival : ValidatorIndex → ValRegReq}
    -- The lost set is a subset of the cohort.
    (sub : l ⊆ c)
    -- Planned PQ keys are distinct across the cohort.
    (inj : Set.InjOn (reqKey ∘ plan) ↑c)
    -- Each cohort offer is in the batch, owned by its validator, and has no harmful key-match.
    (ok : ∀ i ∈ c, plan i ∈ rows ∧ reqOwner s (plan i) = some i.toNat ∧
      ∀ q, reqKey q = reqKey (plan i) → ¬HarmfulReq pre q)
    -- Each lost validator has a batch record that either steals its key or harms it.
    (rOk : ∀ i ∈ l, rival i ∈ rows ∧
      (StealsKey s i (plan i) (rival i) ∨ HarmfulOverwrite s pre i (rival i))) :
    -- Rival records are injective, disjoint from all cohort offers, and bounded by the batch size.
    Set.InjOn rival ↑l ∧ (∀ i ∈ l, ∀ j ∈ c, rival i ≠ plan j) ∧ l.card + c.card ≤ rows.size := by
  have distinct : Set.InjOn rival ↑l := by
    intro i hi j hj same; have left := (rOk i hi).2; rw [same] at left
    rcases left with cI | wI <;> rcases (rOk j hj).2 with cJ | wJ
    · exact inj (sub hi) (sub hj) (cI.1.symm.trans cJ.1)
    · exact ((ok i (sub hi)).2.2 _ cI.1 wJ.2).elim
    · exact ((ok j (sub hj)).2.2 _ cJ.1 wI.2).elim
    · exact UInt64.toNat_inj.mp (Option.some.inj (wI.1.symm.trans wJ.1))
  have extra : ∀ i ∈ l, ∀ j ∈ c, rival i ≠ plan j := by
    intro i hi j hj eq; have bad := (rOk i hi).2; rw [eq] at bad
    rcases bad with claim | write
    · obtain rfl := inj hj (sub hi) claim.1; obtain ⟨m, hm, hne⟩ := claim.2
      exact hne (Option.some.inj (hm.symm.trans (ok j hj).2.1))
    · exact (ok j hj).2.2 _ rfl write.2
  have disj : Disjoint (l.image rival) (c.image plan) := by
    apply Finset.disjoint_left.mpr; intro q hq hq'
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨j, hj, eq⟩ := Finset.mem_image.mp hq'
    exact extra i hi j hj eq.symm
  have bound : l.image rival ∪ c.image plan ⊆ rows.toList.toFinset := by
    simp only [Finset.union_subset_iff, Finset.image_subset_iff, List.mem_toFinset,
      Array.mem_toList_iff]
    exact ⟨fun i hi => (rOk i hi).1, fun i hi => (ok i hi).1⟩
  have h := (Finset.card_le_card bound).trans (List.toFinset_card_le _)
  rw [Finset.card_union_of_disjoint disj, Finset.card_image_of_injOn distinct,
    Finset.card_image_of_injOn (fun _ hi _ hj eq => inj hi hj (congrArg reqKey eq)),
    Array.length_toList] at h
  exact ⟨distinct, extra, h⟩

/-- Each lost validator costs a distinct extra EIP-8483 queue record outside the cohort offers. -/
theorem validatorPqRegistration_migration_loss_injection (preset : Preset)
    (env : BlockEnvironment .hegota) (block : BlockState) (lists : ExecutionRequests preset .hegota)
    -- The preset allows at least the 1,024 records dequeued per block.
    (cap : 1024 ≤ preset.MAX_VALIDATOR_PQ_REGISTRATION_REQUESTS_PER_PAYLOAD.toNat)
    -- The validator registration predeploy holds the installed bytecode.
    (code : (TransactionState.ofBlock block).getAccountCode
      VALIDATOR_PQ_REGISTRATION_REQUEST_PREDEPLOY_ADDRESS =
        .ok PqRegistrationPredeploys.VALIDATOR_CODE) :
    -- The predeploy address, storage reader, queue bounds, and key extractor.
    let addr := VALIDATOR_PQ_REGISTRATION_REQUEST_PREDEPLOY_ADDRESS
    let read := SystemContract.storageOf (TransactionState.ofBlock block) addr
    let ofU := BitVec.ofNat 256
    let addU := fun a b : U256 => a + b
    let head := read (ofU 2)
    let n := min ((read (ofU 3)).toNat - head.toNat) 1024
    let key := fun d : Vector UInt8 80 => pqKey d (Nat.le_add_right 40 40)
    -- The queue head is not past the tail.
    head.toNat ≤ (read (ofU 3)).toNat →
    -- The system call decodes a type-5 list where each lost validator charges an extra record.
    ∃ (out : SystemCallOutput) (requests : ExecutionRequests preset .hegota),
      systemCall env block addr .empty = .ok out ∧ out.error = none ∧
      setRequestList lists 5 out.returnData = .ok requests ∧
      let rows := (requests.validatorPqRegistrations (Nat.le_refl _)).data
      let atRow := fun k : Nat => rows[k]?
      ∀ (state closed pre : BeaconState preset .hegota)
        (post : BeaconState preset .pq) (config : EthLib.Consensus.Config),
        processParentPqRegistrations state requests = .ok closed →
        upgradeToPq config pre = .ok post →
        ∀ (cohort : Finset ValidatorIndex) (plan : ValidatorIndex → ValidatorPQRegistrationRequest),
          Set.InjOn (fun i => key (plan i).pqData) (↑cohort : Set ValidatorIndex) →
          let first := fun q : ValidatorPQRegistrationRequest =>
            (findValidatorByPubkey state q.validatorPubkey).map Fin.val
          let registrations := fun s : BeaconState preset .hegota =>
            (s.validatorPqRegistrations ⟨Nat.le_refl _, Nat.le_refl _⟩).data
          let vals := state.validators.data
          let forkValidators := pre.validators.data
          (∀ i ∈ cohort,
            let r := plan i
            r ∈ rows ∧ consolidationTarget r.pqData = none ∧
            first r = some i.toNat ∧
            (∃ v, vals[i.toNat]? = some v ∧ v.exitEpoch = FAR_FUTURE_EPOCH ∧
              hasExecutionWithdrawalCredential v = true ∧
              credentialAddress v.withdrawalCredentials = r.sourceAddress) ∧
            (∀ e ∈ registrations state, key e.pqData = key r.pqData → e.validatorIndex = i) ∧
            ∀ v ∈ forkValidators, (computeLegacyXmssPubkey v.pubkey.bytes).bytes ≠ key r.pqData) →
          let initialRows := registrations closed
          let forkRows := registrations pre
          let epoch := getCurrentEpoch pre
          let retained := fun i : ValidatorIndex =>
            initialRows.all (fun e => e.validatorIndex != i || forkRows.contains e)
          let lost := cohort.filter fun i =>
            (isActiveAt pre epoch i.toNat && !isActiveAt post epoch i.toNat && retained i) = true
          lost.card + cohort.card ≤ n ∧
          ∃ charge : ValidatorIndex → Nat, Set.InjOn charge (↑lost : Set ValidatorIndex) ∧
            ∀ i ∈ lost, charge i < n ∧ ∃ q, atRow (charge i) = some q ∧
              (∀ j ∈ cohort, q ≠ plan j) ∧
              (let s := addU (ofU 4) (ofU 5 * addU head (ofU (charge i)))
               EthLib.Serialization.Ssz.SszType.serialize q.pqData =
                 .ok ((wordBytes (read (addU s (ofU 2)))).extract 16 32 ++
                   wordBytes (read (addU s (ofU 3))) ++ wordBytes (read (addU s (ofU 4))))) ∧
              ∃ o, atRow o = some (plan i) ∧
                ((charge i < o ∧ key q.pqData = key (plan i).pqData ∧
                    ∃ j, first q = some j ∧ j ≠ i.toNat) ∨
                 (o < charge i ∧ first q = some i.toNat ∧ (consolidationTarget q.pqData ≠ none ∨
                   ∃ v ∈ forkValidators,
                     (computeLegacyXmssPubkey v.pubkey.bytes).bytes = key q.pqData))) := by
  intro addr read ofU addU head n key order
  obtain ⟨out, batch, call, ok, size, fields, -, decode, -⟩ :=
    EthLib.Engine.validatorPqRegistration_systemCall (env := env) (preset := preset)
      (data := .empty) (Nat.le_refl _) code (read := read) rfl order
      (of_decide_eq_true rfl) cap
  refine ⟨out, { lists with validatorPqRegistrations := fun _ => batch }, call, ok,
    decode lists, ?_⟩
  intro rows atRow state closed pre post config run upgrade cohort plan inj first registrations
    vals forkValidators offers initialRows forkRows epoch retained lost
  have count : rows.size = n := size
  have sub : lost ⊆ cohort := Finset.filter_subset _ _
  have witness (i : ValidatorIndex) (hi : i ∈ lost) :
      ∃ k : Nat, ∃ q, rows[k]? = some q ∧ ∃ o : Nat, rows[o]? = some (plan i) ∧
        ((k < o ∧ StealsKey state i (plan i) q) ∨
         (o < k ∧ HarmfulOverwrite state pre i q)) := by
    obtain ⟨inside, hflag⟩ := Finset.mem_filter.mp hi
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hflag
    obtain ⟨⟨live, gone⟩, kept⟩ := hflag
    obtain ⟨member, self, found, auth, clear, fresh⟩ := offers i inside
    obtain ⟨o, atOffer⟩ := Array.mem_iff_getElem?.mp member
    by_contra no
    unfold processParentPqRegistrations at run
    rw [dite_eq_left (of_decide_eq_true rfl), bind_ok_iff] at run
    obtain ⟨mid, vRun, bRun⟩ := run
    rw [← Array.foldlM_toList] at vRun bRun
    have done := covered_of_fifo_split (pre := pre) (i := i) (by simpa using atOffer) ⟨found, auth⟩
      self (fun ⟨v, hv, eq⟩ => fresh v hv eq) clear
      (fun k hlt q hq hs => no ⟨k, q, by simpa using hq, o, atOffer, .inl ⟨hlt, hs⟩⟩)
      (fun k hgt q hq ho => no ⟨k, q, by simpa using hq, o, atOffer, .inr ⟨hgt, ho⟩⟩) vRun
    have done' := foldlM_ok_invariant (CoveredAtFork pre i) (fun a q b ha st => by
      obtain ⟨_, rfl⟩ := processBuilderPqRegistrationRequest_eq st; exact ha) done bRun
    exact Bool.false_ne_true (gone.symm.trans (active_after_pq_of_covered upgrade live kept done'))
  let : Nonempty ValRegReq := ⟨plan 0⟩
  choose! charge rival atPos offerPos atOffer blame using witness
  have clean : ∀ i ∈ cohort, ∀ q, reqKey q = reqKey (plan i) → ¬HarmfulReq pre q := by
    intro i hi q eq
    obtain ⟨-, self, -, -, -, fresh⟩ := offers i hi
    rintro (bad | ⟨v, hv, hvq⟩)
    · exact bad (consolidationTarget_none_of_pqKey_eq eq self)
    · exact fresh v hv (hvq.trans eq)
  obtain ⟨distinct, extra, bound⟩ := separate_rivals (s := state) (pre := pre) sub inj
    (fun i hi => ⟨(offers i hi).1, (offers i hi).2.2.1, clean i hi⟩)
    (fun i hi => ⟨Array.mem_iff_getElem?.mpr ⟨charge i, atPos i hi⟩,
      (blame i hi).imp And.right And.right⟩)
  refine ⟨bound.trans_eq count, charge, ?_, fun i hi => ?_⟩
  · intro i hi j hj eq
    apply distinct hi hj
    rw [← Option.some.injEq, ← atPos i hi, ← atPos j hj, eq]
  · have hit := atPos i hi
    have lt := (Array.getElem?_eq_some_iff.mp hit).choose
    exact ⟨lt.trans_eq count, rival i, hit, extra i hi, (fields _ _ _ hit rfl).2.2.1,
      offerPos i, atOffer i hi, blame i hi⟩

end EthLib.Engine
