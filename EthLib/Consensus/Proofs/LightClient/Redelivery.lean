module

public import EthLib.Consensus.LightClient.Sync
import EthLib.Consensus.Proofs.LightClient.Sync
import EthLib.Consensus.Proofs.Time

/-!
# Proofs: light client update redelivery after rotations and timeouts

A light client store may process updates and timeout force-updates across committee rotations.

Redelivering accepted updates at the tip keeps the finalized header and both sync committees.

Redelivery succeeds exactly when every retried update passes three checks against the tip.
-/

@[expose] public section

namespace EthLib.Consensus

open EthLib.Base

/-- Finalized header and sync committees exposed by a light client store. -/
structure LightClientView (preset : Preset) (fork : Fork) where
  /-- The finalized header held by the store. -/
  finalizedHeader : LightClientHeader preset fork
  /-- The current sync committee of the store. -/
  currentSyncCommittee : SyncCommittee preset
  /-- The next sync committee of the store. -/
  nextSyncCommittee : SyncCommittee preset

/-- Read the finalized header and both sync committees from a light client store. -/
def LightClientStore.view {preset : Preset} {fork : Fork}
    (store : LightClientStore preset fork) : LightClientView preset fork :=
  { finalizedHeader := store.finalizedHeader
    currentSyncCommittee := store.currentSyncCommittee
    nextSyncCommittee := store.nextSyncCommittee }

/-- A light client update paired with the slot at which the store receives it. -/
structure LightClientReceipt (preset : Preset) (fork : Fork) where
  /-- The local slot when the update arrives. -/
  currentSlot : Slot
  /-- The update handed to the light client handler. -/
  update : LightClientUpdate preset fork

/-- One step of a light client history: either a timeout force-update or an incoming update. -/
inductive LightClientHistoryStep (preset : Preset) (fork : Fork) where
  /-- Check whether the best stored update should be forced at the given slot. -/
  | forceUpdate (currentSlot : Slot)
  /-- Process an incoming light client update at the given slot. -/
  | receiveUpdate (receipt : LightClientReceipt preset fork)

/-- Apply one light client history step to a store. -/
def applyLightClientHistoryStep {preset : Preset} {fork : Fork}
    (config : Config) (checks : SignatureChecks) (genesisValidatorsRoot : Root)
    (store : LightClientStore preset fork)
    (step : LightClientHistoryStep preset fork) :
    Except LightClientError (LightClientStore preset fork) :=
  match step with
  | .forceUpdate currentSlot =>
    processLightClientStoreForceUpdate store currentSlot
  | .receiveUpdate receipt =>
    processLightClientUpdate config checks store receipt.update receipt.currentSlot
      genesisValidatorsRoot

variable {p : Preset} {f : Fork} {c : Config} {h : SignatureChecks} {g : Root}
variable {a b s t : LightClientStore p f} {u : LightClientUpdate p f} {i j : Slot}

private abbrev periodAt (p : Preset) (i : Slot) := (computeSyncCommitteePeriodAtSlot p i).toNat

private abbrev era (s : LightClientStore p f) := periodAt p s.finalizedHeader.beacon.slot

private theorem period_mono (hij : i <= j) : periodAt p i <= periodAt p j :=
  UInt64.le_iff_toNat_le.mp (computeSyncCommitteePeriodAtSlot_le_of_le hij)

-- A committee known at the start keeps its value while its period stays in view.
private abbrev Progress (a b : LightClientStore p f) :=
  a.finalizedHeader.beacon.slot <= b.finalizedHeader.beacon.slot /\
  (era a = era b -> a.currentSyncCommittee = b.currentSyncCommittee) /\
  (a.isNextSyncCommitteeKnown = true -> era a = era b ->
    a.nextSyncCommittee = b.nextSyncCommittee) /\
  (a.isNextSyncCommitteeKnown = true -> era b = era a + 1 ->
    a.nextSyncCommittee = b.currentSyncCommittee)

private theorem Progress.refl (a : LightClientStore p f) : Progress a a :=
  And.intro (UInt64.le_refl _)
    (.intro (fun _ => rfl) (.intro (fun _ _ => rfl) (fun _ _ => by omega)))

private theorem Progress.known (ab : Progress a b) (k : a.isNextSyncCommitteeKnown = true)
    (eq : era a = era b) : b.isNextSyncCommitteeKnown = true := by
  simpa only [LightClientStore.isNextSyncCommitteeKnown, ab.2.2.1 k eq] using k

private theorem Progress.trans (ab : Progress a b) (bs : Progress b s) : Progress a s := by
  have x : era a <= era b := period_mono ab.1
  have y : era b <= era s := period_mono bs.1
  refine And.intro (UInt64.le_trans ab.1 bs.1)
    (.intro (fun eq => ?_) (.intro (fun k eq => ?_) (fun k eq => ?_)))
  . exact (ab.2.1 (by omega)).trans (bs.2.1 (by omega))
  . have e : era a = era b := by omega
    exact (ab.2.2.1 k e).trans (bs.2.2.1 (ab.known k e) (by omega))
  . by_cases e : era a = era b
    . exact (ab.2.2.1 k e).trans (bs.2.2.2 (ab.known k e) (by omega))
    . exact (ab.2.2.2 k (by omega)).trans (bs.2.1 (by omega))

private theorem advance (d : Prop) [Decidable d] (z : LightClientHeader p f)
    -- Only a newer applied header replaces the finalized one.
    (fin : b.finalizedHeader = if d /\ a.finalizedHeader.beacon.slot < z.beacon.slot then
      z else a.finalizedHeader)
    -- The next committee takes over when the client rotates.
    (cur : b.currentSyncCommittee = if d /\ a.isNextSyncCommitteeKnown = true /\
      periodAt p z.beacon.slot = era a + 1 then a.nextSyncCommittee else a.currentSyncCommittee)
    -- A known next committee stays until rotation.
    (nxt : a.isNextSyncCommitteeKnown = true ->
      Not (d /\ a.isNextSyncCommitteeKnown = true /\ periodAt p z.beacon.slot = era a + 1) ->
      b.nextSyncCommittee = a.nextSyncCommittee) :
    -- The two stores agree on the committees of every period they share.
    Progress a b := by
  have rot : d /\ a.isNextSyncCommitteeKnown = true /\ periodAt p z.beacon.slot = era a + 1 <->
      a.isNextSyncCommitteeKnown = true /\ era b = era a + 1 := by
    unfold era at *
    rw [fin]
    split
    next ok => simp [ok.1]
    next no =>
      constructor
      . intro jump
        have le := period_mono (p := p) (UInt64.not_lt.mp (fun gt => no (.intro jump.1 gt)))
        omega
      . exact fun h => by omega
  simp only [rot] at cur nxt
  refine And.intro ?_ (.intro (fun eq => ?_) (.intro (fun k eq => ?_) (fun k eq => ?_)))
  . rw [fin]
    split
    next ok => exact UInt64.le_of_lt ok.2
    next => exact UInt64.le_refl _
  . rw [cur, ite_eq_right (fun h => by omega)]
  . exact (nxt k (fun h => by omega)).symm
  . rw [cur, ite_eq_left (.intro k eq)]

private abbrev provesNext (u : LightClientUpdate p f) :=
  u.isSyncCommitteeUpdate = true /\ u.isFinalityUpdate = true /\
  computeSyncCommitteePeriodAtSlot p u.finalizedHeader.beacon.slot =
    computeSyncCommitteePeriodAtSlot p u.attestedHeader.beacon.slot

private abbrev quorum (u : LightClientUpdate p f) :=
  p.SYNC_COMMITTEE_SIZE.toNat * 2 <= u.syncAggregate.participants * 3

private abbrev applied (a : LightClientStore p f) (u : LightClientUpdate p f) :=
  quorum u /\ (a.finalizedHeader.beacon.slot < u.finalizedHeader.beacon.slot \/
    a.isNextSyncCommitteeKnown = false /\ provesNext u)

private theorem received (ok : processLightClientUpdate c h a u i g = .ok b) : Progress a b := by
  rw [(processLightClientUpdate_eq_ok_iff.mp ok).2.2]
  refine advance (applied a u) u.finalizedHeader rfl rfl ?_
  intro k no
  exact ite_eq_right (fun h => h.elim (fun v => by simp [k] at v) no)

private theorem forced (ok : processLightClientStoreForceUpdate a i = .ok b) : Progress a b := by
  have .intro due idle := (processLightClientStoreForceUpdate_eq_ok_iff.mp ok).2.2
  by_cases rest : a.bestValidUpdate = none \/
      i.toNat <= a.finalizedHeader.beacon.slot.toNat + p.UPDATE_TIMEOUT.toNat
  . rw [idle rest]
    exact Progress.refl a
  have .intro best held := Option.ne_none_iff_exists'.mp (fun e => rest (.inl e))
  have .intro m (.intro run out) := due best held (Nat.lt_of_not_ge (fun e => rest (.inr e)))
  rw [out, (applyLightClientUpdate_eq_ok_iff.mp run).2.2.2]
  let z := if a.finalizedHeader.beacon.slot < best.finalizedHeader.beacon.slot then
      best.finalizedHeader else best.attestedHeader
  apply advance True z
  . simp only [true_and]
    rfl
  . simp only [true_and]
    rfl
  . simp only [true_and]
    intro k no
    exact ite_eq_right (fun h => h.elim (fun v => by simp [k] at v) no)

private abbrev allowed (s : LightClientStore p f) (j : Slot) (u : LightClientUpdate p f) :=
  let same := computeSyncCommitteePeriodAtSlot p u.attestedHeader.beacon.slot =
    computeSyncCommitteePeriodAtSlot p s.finalizedHeader.beacon.slot
  u.signatureSlot <= j /\
  (s.finalizedHeader.beacon.slot < u.attestedHeader.beacon.slot \/
    s.isNextSyncCommitteeKnown = false /\ u.isSyncCommitteeUpdate = true /\ same) /\
  (u.isSyncCommitteeUpdate = true -> s.isNextSyncCommitteeKnown = true -> same ->
    u.nextSyncCommittee = s.nextSyncCommittee)

private theorem recheck (old : validateLightClientUpdate c h a u i g = .ok ())
    (hs : Progress a s) : validateLightClientUpdate c h s u j g = .ok () <-> allowed s j u := by
  rw [validateLightClientUpdate_eq_ok_iff]
  constructor
  . intro valid
    have slots := valid.2.2.2
    have checks := slots.2.2.2.2.2
    exact And.intro slots.1 (.intro checks.1 (fun yes => (checks.2.2.2.1 yes).1))
  intro pass
  have .intro clk (.intro fresh agrees) := pass
  have .intro fork (.intro bits (.intro header slots)) := validateLightClientUpdate_eq_ok_iff.mp old
  have .intro signed (.intro fin (.intro _ (.intro period checks))) := slots.2
  have .intro chk (.intro zero (.intro branch sig)) := checks.2
  have lo : era s <= periodAt p u.attestedHeader.beacon.slot := by
    rcases fresh with lt | same
    . exact period_mono (UInt64.le_of_lt lt)
    . exact Nat.le_of_eq (congrArg UInt64.toNat same.2.2.symm)
  have hi := period_mono (p := p) (UInt64.le_of_lt signed)
  have up : era a <= era s := period_mono hs.1
  -- The attested slot bounds the new period and leaves room for the signature slot.
  have fits : era s + 1 < 2 ^ 64 := by
    have bound : periodAt p u.attestedHeader.beacon.slot <= u.attestedHeader.beacon.slot.toNat := by
      rw [periodAt, toNat_computeSyncCommitteePeriodAtSlot]
      exact Nat.div_le_self _ _
    have strict := UInt64.lt_iff_toNat_lt.mp signed
    have cap := u.signatureSlot.toNat_lt
    omega
  -- Rotation can make the original next committee the current signing committee.
  have keys : (periodAt p u.signatureSlot = era s \/ s.isNextSyncCommitteeKnown = true /\
      periodAt p u.signatureSlot = era s + 1) /\
      a.signatureCommittee u = s.signatureCommittee u := by
    simp only [LightClientStore.signatureCommittee, <- UInt64.toNat_inj]
    rcases period with eq | nextPeriod
    . have oldEq : periodAt p u.signatureSlot = era a := congrArg UInt64.toNat eq
      have newEq : periodAt p u.signatureSlot = era s := by omega
      refine .intro (.inl newEq) ?_
      rw [ite_eq_left oldEq, ite_eq_left newEq]
      exact hs.2.1 (by omega)
    . have .intro k eq := nextPeriod
      change periodAt p u.signatureSlot = era a + 1 at eq
      have oldNe : Not (periodAt p u.signatureSlot = era a) := by omega
      rw [ite_eq_right oldNe]
      by_cases same : era a = era s
      . have newNe : Not (periodAt p u.signatureSlot = era s) := by omega
        rw [ite_eq_right newNe]
        exact .intro (.inr (.intro (hs.known k same) (by omega))) (hs.2.2.1 k same)
      . have newEq : periodAt p u.signatureSlot = era s := by omega
        rw [ite_eq_left newEq]
        exact .intro (.inl newEq) (hs.2.2.2 k (by omega))
  rw [keys.2] at sig
  refine .intro fork (.intro bits (.intro header (.intro clk ?_)))
  refine .intro signed (.intro fin (.intro (fun _ => fits) ?_))
  refine .intro (keys.1.imp_left UInt64.toNat_inj.mp) (.intro fresh ?_)
  exact .intro chk (.intro zero (.intro (fun yes => .intro (agrees yes) (branch yes).2) sig))

private abbrev view (s : LightClientStore p f) :=
  (s.finalizedHeader, s.currentSyncCommittee, s.nextSyncCommittee)

private theorem finalizedSlot_le (ok : processLightClientUpdate c h a u i g = .ok b)
    (later : Progress b s) (q : quorum u) :
    u.finalizedHeader.beacon.slot <= s.finalizedHeader.beacon.slot := by
  apply UInt64.le_trans _ later.1
  rw [processLightClientUpdate_finalizedHeader ok]
  split
  next => exact UInt64.le_refl _
  next no => exact UInt64.not_lt.mp (fun gt => no (.intro q gt))

private theorem no_new_committee (ok : processLightClientUpdate c h a u i g = .ok b)
    (later : Progress b s) (app : applied s u)
    (same : periodAt p u.finalizedHeader.beacon.slot = era s) :
    u.nextSyncCommittee = s.nextSyncCommittee := by
  have no := UInt64.not_lt.mpr (finalizedSlot_le ok later app.1)
  have .intro miss learns := app.2.resolve_left no
  have ab := received ok
  have eq : era b = era s := by
    have x : periodAt p u.finalizedHeader.beacon.slot <= era b :=
      period_mono (finalizedSlot_le ok (Progress.refl _) app.1)
    have y : era b <= era s := period_mono later.1
    omega
  have missing : b.isNextSyncCommitteeKnown = false :=
    Bool.eq_false_iff.mpr fun hk => absurd (later.known hk eq) (by simp [miss])
  -- The original receipt wrote the next committee into an empty field or on rotation.
  have put : applied a u /\ (a.isNextSyncCommitteeKnown = false \/
      a.isNextSyncCommitteeKnown = true /\
      periodAt p u.finalizedHeader.beacon.slot = era a + 1) := by
    cases k : a.isNextSyncCommitteeKnown with
    | false => exact .intro (And.intro app.1 (.inr (.intro k learns))) (.inl rfl)
    | true =>
      have lt : era a < era b := Nat.lt_of_le_of_ne (period_mono ab.1) (fun e => by
        have := ab.known k e
        simp [missing] at this)
      have valid := validateLightClientUpdate_eq_ok_iff.mp
        (processLightClientUpdate_eq_ok_iff.mp ok).1
      have .intro signed (.intro fin (.intro _ (.intro period _))) := valid.2.2.2.2
      have hi := period_mono (p := p) (UInt64.le_trans fin (UInt64.le_of_lt signed))
      have top : periodAt p u.signatureSlot <= era a + 1 := by
        rcases period with h | h
        . exact Nat.le_succ_of_le (Nat.le_of_eq (congrArg UInt64.toNat h))
        . exact Nat.le_of_eq h.2
      refine .intro (And.intro app.1 (.inl ?_)) (.inr (.intro rfl (by omega)))
      apply UInt64.not_le.mp
      intro le
      have bad : periodAt p u.finalizedHeader.beacon.slot <= era a := period_mono le
      omega
  have set : b.nextSyncCommittee = u.nextSyncCommittee := by
    rw [(processLightClientUpdate_eq_ok_iff.mp ok).2.2]
    exact ite_eq_left (put.2.imp (fun h => .intro put.1 h) (fun h => .intro put.1 h))
  -- Since the field remained unknown, the value written then was the empty committee.
  simp [LightClientStore.isNextSyncCommitteeKnown] at miss missing
  rw [<- set, missing, miss]

private theorem view_eq_of_redelivery (ok : processLightClientUpdate c h a u i g = .ok b)
    (later : Progress b s) (again : processLightClientUpdate c h s u j g = .ok t) :
    view t = view s := by
  have .intro fit out := (processLightClientUpdate_eq_ok_iff.mp again).2
  rw [out]
  by_cases app : applied s u
  . have no := UInt64.not_lt.mpr (finalizedSlot_le ok later app.1)
    have miss := (app.2.resolve_left no).1
    have set := no_new_committee ok later app (congrArg UInt64.toNat (fit app miss))
    simp only [view, applied, quorum, provesNext] at app |-
    simp only [app, no, miss, set, and_false, false_and, true_and, ite_self, reduceIte,
      Bool.false_eq_true]
  . simp only [view, applied, quorum, provesNext] at app |-
    simp only [app, false_and, or_self, reduceIte]

private theorem replay_iff (xs : List (Prod Slot (LightClientUpdate p f)))
    (v : Prod (LightClientHeader p f) (Prod (SyncCommittee p) (SyncCommittee p)))
    (seen : forall r, Membership.mem xs r ->
      exists a b i, processLightClientUpdate c h a r.2 i g = .ok b /\ Progress b s) :
    view <$> xs.foldlM (fun st r => processLightClientUpdate c h st r.2 r.1 g) s = .ok v <->
      v = view s /\ forall r, Membership.mem xs r -> allowed s r.1 r.2 := by
  induction xs generalizing s with
  | nil => simp [pure, Except.pure, Base.map_ok, eq_comm]
  | cons r rs ih =>
    have .intro a (.intro b (.intro i (.intro ok later))) := seen r List.mem_cons_self
    have test := recheck (j := r.1) (processLightClientUpdate_eq_ok_iff.mp ok).1
      ((received ok).trans later)
    rw [<- map_processLightClientUpdate_eq_validateLightClientUpdate] at test
    rw [List.foldlM_cons]
    cases step : processLightClientUpdate c h s r.2 r.1 g with
    | error e =>
      rw [step] at test
      have bad : Not (allowed s r.1 r.2) := fun yes => by cases test.mpr yes
      simp [bad, bind, Except.bind, Functor.map, Except.map]
    | ok t =>
      rw [step] at test
      have pass := test.mp rfl
      have same := view_eq_of_redelivery ok later step
      -- The remaining tests read only the part of the store that this step preserved.
      have agrees : forall j u, allowed t j u <-> allowed s j u := by
        simp only [view, Prod.mk.injEq] at same
        simp only [allowed, LightClientStore.isNextSyncCommitteeKnown, same.1, same.2.2,
          implies_true]
      have rest : forall x, Membership.mem rs x ->
          exists a b i, processLightClientUpdate c h a x.2 i g = .ok b /\ Progress b t := by
        intro x mem
        have .intro a (.intro b (.intro i (.intro ok bs))) := seen x (List.mem_cons_of_mem r mem)
        exact .intro a (.intro b (.intro i (.intro ok (bs.trans (received step)))))
      change view <$> rs.foldlM (fun st x => processLightClientUpdate c h st x.2 x.1 g) t =
        .ok v <-> _
      rw [ih rest, same]
      simp [agrees]
      exact fun _ _ => pass

/-- Raw tuple form of the light client update redelivery characterization. -/
private theorem result_raw {p : Preset} {f : Fork} (c : Config) (h : SignatureChecks) (g : Root)
    (start tip : LightClientStore p f) (history : List (Prod Slot (Option (LightClientUpdate p f))))
    (replay : List (Prod Slot (LightClientUpdate p f)))
    (v : Prod (LightClientHeader p f) (Prod (SyncCommittee p) (SyncCommittee p)))
    -- Each clock reading comes with an update or calls the timeout check.
    (run : history.foldlM (fun s r => r.2.elim (processLightClientStoreForceUpdate s r.1)
      (fun u => processLightClientUpdate c h s u r.1 g)) start = .ok tip)
    -- The same updates occurred in the history, possibly at different clock readings.
    (seen : forall r, Membership.mem replay r -> exists i, Membership.mem history (i, some r.2)) :
    -- The sync committee period groups slots that use the same signing committee.
    let period := computeSyncCommitteePeriodAtSlot p
    -- Read the finalized header and the two committees.
    let viewOf := fun s : LightClientStore p f =>
      (s.finalizedHeader, s.currentSyncCommittee, s.nextSyncCommittee)
    -- Redelivery succeeds with this view exactly under the following conditions.
    viewOf <$> replay.foldlM (fun s r => processLightClientUpdate c h s r.2 r.1 g) tip = .ok v <->
      -- The view is unchanged and each receipt passes three checks against the tip.
      v = viewOf tip /\ forall r, Membership.mem replay r ->
        -- The update may occur more than once.
        let u := r.2
        -- Compare the attested period with the finalized period of the tip.
        let same := period u.attestedHeader.beacon.slot = period tip.finalizedHeader.beacon.slot
        -- The signature slot has arrived.
        u.signatureSlot <= r.1 /\
        -- The update is newer or offers a missing committee in the same period.
        (tip.finalizedHeader.beacon.slot < u.attestedHeader.beacon.slot \/
          -- Only a committee branch qualifies for this exception.
          tip.isNextSyncCommitteeKnown = false /\ u.isSyncCommitteeUpdate = true /\ same) /\
        -- A committee in that period agrees with the one already known.
        (u.isSyncCommitteeUpdate = true -> tip.isNextSyncCommitteeKnown = true -> same ->
          u.nextSyncCommittee = tip.nextSyncCommittee) := by
  let step := fun (s : LightClientStore p f) (r : Prod Slot (Option (LightClientUpdate p f))) =>
    r.2.elim (processLightClientStoreForceUpdate s r.1)
      (fun u => processLightClientUpdate c h s u r.1 g)
  have ext : forall a r b, step a r = .ok b -> Progress a b := by
    intro a r b ok
    cases r with
    | mk i update =>
      cases update with
      | none => exact forced (i := i) ok
      | some u => exact received (c := c) (h := h) (u := u) (i := i) (g := g) ok
  apply replay_iff replay v
  intro r mem
  have .intro i hit := seen r mem
  have .intro j (.intro hj eq) := List.mem_iff_getElem.mp hit
  have .intro a (.intro b (.intro _ (.intro ok later))) :=
    (foldlM_ok_steps Progress Progress.refl Progress.trans ext run).2 j hj
  rw [eq] at ok
  exact .intro a (.intro b (.intro i (.intro ok later)))

/-- Three checks at the end of a history decide whether redelivering accepted updates succeeds.

Success preserves the finalized header and both sync committees of the tip. -/
theorem lightClientUpdate_redelivery_iff {preset : Preset} {fork : Fork}
    (config : Config) (checks : SignatureChecks) (genesisValidatorsRoot : Root)
    (start tip : LightClientStore preset fork)
    (history : List (LightClientHistoryStep preset fork))
    (replay : List (LightClientReceipt preset fork))
    (view : LightClientView preset fork)
    -- The initial history of updates and timeout force-updates reaches `tip`.
    (run : history.foldlM (applyLightClientHistoryStep config checks genesisValidatorsRoot) start =
      .ok tip)
    -- Every replayed update already occurred in the history, possibly at another slot.
    (seen : ∀ r ∈ replay, ∃ slot, .receiveUpdate { currentSlot := slot, update := r.update } ∈
      history) :
    -- Redelivering the updates yields `view` exactly under the three tip checks.
    LightClientStore.view <$>
      replay.foldlM (fun s r =>
        processLightClientUpdate config checks s r.update r.currentSlot genesisValidatorsRoot)
        tip = .ok view ↔
      -- The finalized header and both sync committees stay unchanged.
      view = tip.view ∧ ∀ r ∈ replay,
        -- Compare the attested period with the finalized period of the tip.
        let same := computeSyncCommitteePeriodAtSlot preset r.update.attestedHeader.beacon.slot =
          computeSyncCommitteePeriodAtSlot preset tip.finalizedHeader.beacon.slot
        -- The signature slot has arrived.
        r.update.signatureSlot ≤ r.currentSlot ∧
        -- The update is newer or supplies a missing committee in the same period.
        (tip.finalizedHeader.beacon.slot < r.update.attestedHeader.beacon.slot ∨
          tip.isNextSyncCommitteeKnown = false ∧ r.update.isSyncCommitteeUpdate = true ∧ same) ∧
        -- Any committee in that period matches the one the tip already knows.
        (r.update.isSyncCommitteeUpdate = true → tip.isNextSyncCommitteeKnown = true → same →
          r.update.nextSyncCommittee = tip.nextSyncCommittee) := by
  let toRawStep : LightClientHistoryStep preset fork →
      Slot × Option (LightClientUpdate preset fork)
    | .forceUpdate slot => (slot, none)
    | .receiveUpdate r => (r.currentSlot, some r.update)
  let rawHistory := history.map toRawStep
  let rawReplay := replay.map fun r => (r.currentSlot, r.update)
  let rawView : LightClientHeader preset fork × (SyncCommittee preset × SyncCommittee preset) :=
    (view.finalizedHeader, view.currentSyncCommittee, view.nextSyncCommittee)
  have rawRun : rawHistory.foldlM (fun s r => r.2.elim (processLightClientStoreForceUpdate s r.1)
      (fun u => processLightClientUpdate config checks s u r.1 genesisValidatorsRoot)) start =
      .ok tip := by
    rw [List.foldlM_map]
    refine Eq.trans ?_ run
    congr 1
    funext s step
    cases step <;> rfl
  have rawSeen : ∀ r, r ∈ rawReplay → ∃ i, (i, some r.2) ∈ rawHistory := by
    intro r mem
    obtain ⟨rec, hrec, rfl⟩ := List.mem_map.mp mem
    obtain ⟨slot, hslot⟩ := seen rec hrec
    exact ⟨slot, List.mem_map.mpr ⟨.receiveUpdate { currentSlot := slot, update := rec.update },
      hslot, rfl⟩⟩
  have hraw := result_raw config checks genesisValidatorsRoot start tip rawHistory rawReplay rawView
    rawRun rawSeen
  have foldEq : rawReplay.foldlM (fun s r =>
      processLightClientUpdate config checks s r.2 r.1 genesisValidatorsRoot) tip =
      replay.foldlM (fun s r =>
        processLightClientUpdate config checks s r.update r.currentSlot genesisValidatorsRoot)
        tip := by
    rw [List.foldlM_map]
  rw [foldEq] at hraw
  constructor
  · intro ok
    have rawOk : (fun s : LightClientStore preset fork =>
        (s.finalizedHeader, s.currentSyncCommittee, s.nextSyncCommittee)) <$>
        replay.foldlM (fun s r =>
          processLightClientUpdate config checks s r.update r.currentSlot genesisValidatorsRoot)
          tip = .ok rawView := by
      cases h : replay.foldlM (fun s r =>
          processLightClientUpdate config checks s r.update r.currentSlot genesisValidatorsRoot)
          tip with
      | error e => simp [h, Functor.map, Except.map] at ok
      | ok final =>
        simp only [h, Functor.map, Except.map, Except.ok.injEq] at ok ⊢
        cases ok
        rfl
    obtain ⟨hv, hchk⟩ := hraw.mp rawOk
    refine ⟨?_, fun r hr => ?_⟩
    · cases view
      simp only [rawView, LightClientStore.view, Prod.mk.injEq] at hv ⊢
      obtain ⟨h1, h2, h3⟩ := hv
      rw [h1, h2, h3]
    · exact hchk (r.currentSlot, r.update) (List.mem_map.mpr ⟨r, hr, rfl⟩)
  · rintro ⟨rfl, hchk⟩
    have rawOk : (fun s : LightClientStore preset fork =>
        (s.finalizedHeader, s.currentSyncCommittee, s.nextSyncCommittee)) <$>
        replay.foldlM (fun s r =>
          processLightClientUpdate config checks s r.update r.currentSlot genesisValidatorsRoot)
          tip = .ok rawView := by
      apply hraw.mpr
      refine ⟨rfl, fun r hr => ?_⟩
      obtain ⟨rec, hrec, rfl⟩ := List.mem_map.mp hr
      exact hchk rec hrec
    cases h : replay.foldlM (fun s r =>
        processLightClientUpdate config checks s r.update r.currentSlot genesisValidatorsRoot)
        tip with
    | error e => simp [h, Functor.map, Except.map] at rawOk
    | ok final =>
      simp only [h, Functor.map, Except.map, Except.ok.injEq, rawView, Prod.mk.injEq] at rawOk ⊢
      obtain ⟨h1, h2, h3⟩ := rawOk
      simp only [LightClientStore.view, h1, h2, h3]

end EthLib.Consensus
