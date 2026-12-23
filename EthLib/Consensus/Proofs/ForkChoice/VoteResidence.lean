module

public import EthLib.Consensus.Proofs.ForkChoice.VoteDelivery
import EthLib.Consensus.Proofs.ForkChoice.HonestVotes
import EthLib.Consensus.Proofs.HonestAggregation

/-!
# Residence and replacement of an honest voter's latest message

Honest stores hold two votes of an honest validator that agree exactly when their epochs do.

From a held vote of the duty slot on, the duty vote stays while the previous slot is in its epoch.
-/

@[expose] public section

namespace EthLib.Consensus.Models.Network

open Base

variable {preset : Preset} {fork : Fork}
variable {config : Config} {checks : SignatureChecks} {sources : BlockSources preset fork}
  {anchorState : BeaconState preset fork} {anchorBlock : BeaconBlock preset fork}
  {assignment : Assignment preset} {genesisTimeMs : UInt64} {J : Set ValidatorIndex}
  {e : Execution (honestForkChoice config checks sources anchorState anchorBlock assignment
    genesisTimeMs) J}

/-- Two attestations with the same data give the same vote. -/
private theorem ofAttestation_eq_of_data_eq {a b : Attestation preset fork}
    (eq : a.data = b.data) :
    LatestMessage.ofAttestation a = LatestMessage.ofAttestation b := by
  unfold LatestMessage.ofAttestation
  rw [eq]

/-- Two votes held at one fork are equal when their forked values are. -/
private theorem value_eq_of_forked_eq {a b : LatestMessage fork}
    (eq : (⟨fork, a⟩ : ForkedLatestMessage) = ⟨fork, b⟩) : a = b :=
  eq_of_heq (Forked.mk.inj eq).2

/-- The epoch of the vote of an accepted attestation is its target epoch. -/
private theorem epoch_of_origin {store : Store preset} {v : ValidatorIndex}
    {a : Attestation preset fork} (origin : store.VoteOrigin config v a) :
    getLatestMessageEpoch preset (LatestMessage.ofAttestation a) = a.data.target.epoch := by
  unfold getLatestMessageEpoch
  split
  · exact origin.targetEpoch.symm
  · rfl

/-- A vote of a higher rank has the same epoch or a later one. -/
private theorem epoch_le_of_rank_le {a b : LatestMessage fork} (le : a.rank ≤ b.rank) :
    getLatestMessageEpoch preset a ≤ getLatestMessageEpoch preset b := by
  by_cases gloas : .glamsterdam ≤ fork
  · rw [LatestMessage.rank, LatestMessage.rank, dite_eq_left gloas, dite_eq_left gloas] at le
    rw [getLatestMessageEpoch_of_gloas gloas, getLatestMessageEpoch_of_gloas gloas]
    exact UInt64.le_iff_toNat_le.mpr (epoch_le_of_slot_le _ _ (UInt64.le_iff_toNat_le.mp le))
  · rw [LatestMessage.rank, LatestMessage.rank, dite_eq_right gloas, dite_eq_right gloas] at le
    rw [getLatestMessageEpoch, getLatestMessageEpoch, dite_eq_right gloas, dite_eq_right gloas]
    exact le

/-- A store holds a vote of a validator with the same epoch or a later one at a later event. -/
private theorem epoch_le_of_le {u v : ValidatorIndex} {i j : ℕ} (le : i ≤ j)
    {first second : LatestMessage fork}
    (left : ((e.world i).state u).latestMessages[v]? = some ⟨fork, first⟩)
    (right : ((e.world j).state u).latestMessages[v]? = some ⟨fork, second⟩) :
    getLatestMessageEpoch preset first ≤ getLatestMessageEpoch preset second := by
  obtain ⟨m, held, rank⟩ := e.latestMessages_rank le left
  rw [right, Option.some.injEq] at held
  obtain rfl := value_eq_of_forked_eq held
  exact epoch_le_of_rank_le rank

/-- An honest store holds votes whose epoch is at most the epoch of its previous slot. -/
private theorem epoch_le_clock {anchor : Store preset}
    -- The anchor's store is built from the anchor state and block.
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    -- Each honest store starts from the anchor, and the receiver `u` is honest.
    (start : ∀ w ∈ J, e.start w = anchor) {u v : ValidatorIndex} (receiver : u ∈ J) {n : ℕ}
    {message : LatestMessage fork}
    -- At event `n`, the store of `u` holds `message` as the latest message of `v`.
    (held : ((e.world n).state u).latestMessages[v]? = some ⟨fork, message⟩) {curr : Slot}
    -- At event `n`, the current slot of that store is `curr`.
    (currOk : ((e.world n).state u).getCurrentSlot config = .ok curr) :
    -- The epoch of `message` is at most the epoch of the slot before `curr`.
    (getLatestMessageEpoch preset message).toNat ≤
      (curr.toNat - 1) / preset.SLOTS_PER_EPOCH.toNat := by
  obtain ⟨a, -, -, same, -, origin⟩ :=
    e.exists_signed_origin_of_latestMessages anchored start receiver held
  obtain rfl := value_eq_of_forked_eq same
  obtain ⟨s, current, past⟩ := origin.past
  rw [currOk, Except.ok.injEq] at current
  subst current
  have earlier := UInt64.lt_iff_toNat_lt.mp past
  rw [epoch_of_origin origin, origin.targetEpoch, computeEpochAtSlot, UInt64.toNat_div]
  exact Nat.div_le_div_right (by omega)

/-- Two signed votes of an honest validator with the same vote record are from the same slot. -/
private theorem slot_eq_of_ofAttestation_eq
    -- A slot has a positive duration.
    (duration : 0 < config.SLOT_DURATION_MS)
    -- The voter `v` is honest.
    {v : ValidatorIndex} (honest : v ∈ J) {i j : ℕ} {a b : Attestation preset fork}
    {first second : Message preset fork}
    -- The message `first` is sent before event `i`.
    (sentFirst : first ∈ (e.world i).sent)
    -- The message `second` is sent before event `j`.
    (sentSecond : second ∈ (e.world j).sent)
    -- In `first`, the voter signs the data of `a`.
    (signedFirst : (v, a.data) ∈ statements config checks anchorState anchorBlock first)
    -- In `second`, the voter signs the data of `b`.
    (signedSecond : (v, b.data) ∈ statements config checks anchorState anchorBlock second)
    -- The votes of `a` and `b` are equal.
    (eq : LatestMessage.ofAttestation a = LatestMessage.ofAttestation b) :
    -- The two attestations are from the same slot.
    a.data.slot = b.data.slot := by
  have ranks := congrArg LatestMessage.rank eq
  by_cases gloas : .glamsterdam ≤ fork
  · rwa [LatestMessage.ofAttestation_rank_of_gloas gloas,
      LatestMessage.ofAttestation_rank_of_gloas gloas] at ranks
  · have pre : fork < .glamsterdam := Nat.lt_of_not_le gloas
    rw [LatestMessage.ofAttestation_rank_of_lt pre,
      LatestMessage.ofAttestation_rank_of_lt pre] at ranks
    exact congrArg AttestationData.slot (Execution.data_eq_of_signed_of_target_epoch duration
      sentFirst sentSecond signedFirst signedSecond honest ranks)

/-- A value that grows by at least one at each counted step grows by at least the count. -/
private theorem add_countP_range_le (f : ℕ → ℕ) (P : ℕ → Bool)
    (step : ∀ k, f k + (if P k then 1 else 0) ≤ f (k + 1)) (d : ℕ) :
    f 0 + (List.range d).countP P ≤ f d := by
  induction d with
  | zero => simp
  | succ d ih =>
    have grow := step d
    rw [List.range_succ, List.countP_append, List.countP_singleton]
    split_ifs at grow ⊢ <;> omega

/-- Two votes that honest stores hold for an honest validator agree exactly when their epochs do.

Before Gloas the epoch of a vote is its target epoch, and from Gloas the epoch of its slot. -/
theorem Execution.latestMessages_eq_iff_epoch_eq
    -- A slot has a positive duration.
    (duration : 0 < config.SLOT_DURATION_MS) {anchor : Store preset}
    -- The anchor's store is built from the anchor state and block.
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    -- Each honest store starts from the anchor.
    (start : ∀ w ∈ J, e.start w = anchor)
    -- The receivers `u` and `w` are honest.
    {u w v : ValidatorIndex} (receiver : u ∈ J) (other : w ∈ J)
    -- The voter `v` is honest.
    (honest : v ∈ J) {i j : ℕ} {first second : LatestMessage fork}
    -- At event `i`, the store of `u` holds `first` as the latest message of `v`.
    (firstOk : ((e.world i).state u).latestMessages[v]? = some ⟨fork, first⟩)
    -- At event `j`, the store of `w` holds `second` as the latest message of `v`.
    (secondOk : ((e.world j).state w).latestMessages[v]? = some ⟨fork, second⟩) :
    -- The two votes agree exactly when their epochs agree.
    first = second ↔
      getLatestMessageEpoch preset first = getLatestMessageEpoch preset second := by
  refine ⟨congrArg _, fun epoch => ?_⟩
  obtain ⟨a, signedInA, seenA, sameA, signedA, originA⟩ :=
    e.exists_signed_origin_of_latestMessages anchored start receiver firstOk
  obtain ⟨b, signedInB, seenB, sameB, signedB, originB⟩ :=
    e.exists_signed_origin_of_latestMessages anchored start other secondOk
  obtain rfl := value_eq_of_forked_eq sameA
  obtain rfl := value_eq_of_forked_eq sameB
  rw [epoch_of_origin originA, epoch_of_origin originB] at epoch
  exact ofAttestation_eq_of_data_eq (Execution.data_eq_of_signed_of_target_epoch duration
    (e.view_subset_sent i u seenA) (e.view_subset_sent j w seenB) signedA signedB honest epoch)

open Classical in
/-- An honest store replaces the vote of an honest validator at most once per epoch.

The held epoch plus the changes over the next `d` events is at most the previous slot's epoch. -/
theorem Execution.add_countP_latestMessages_changes_le
    -- A slot has a positive duration.
    (duration : 0 < config.SLOT_DURATION_MS) {anchor : Store preset}
    -- The anchor's store is built from the anchor state and block.
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    -- Each honest store starts from the anchor.
    (start : ∀ w ∈ J, e.start w = anchor)
    -- The receiver `u` is honest.
    {u v : ValidatorIndex} (receiver : u ∈ J)
    -- The voter `v` is honest.
    (honest : v ∈ J) {p : ℕ} {first : LatestMessage fork}
    -- At event `p`, the store of `u` holds `first` as the latest message of `v`.
    (held : ((e.world p).state u).latestMessages[v]? = some ⟨fork, first⟩) {d : ℕ}
    {curr : Slot}
    -- At event `p + d`, the current slot of that store is `curr`.
    (currOk : ((e.world (p + d)).state u).getCurrentSlot config = .ok curr) :
    -- The epoch of `first` plus the number of changes up to event `p + d`,
    (getLatestMessageEpoch preset first).toNat +
        (List.range d).countP (fun k => ((e.world (p + k)).state u).latestMessages[v]? ≠
          ((e.world (p + k + 1)).state u).latestMessages[v]?) ≤
      -- is at most the epoch of the slot before `curr`.
      (curr.toNat - 1) / preset.SLOTS_PER_EPOCH.toNat := by
  choose m stored _ using fun k => e.latestMessages_rank (Nat.le_add_right p k) held
  have step : ∀ k, (getLatestMessageEpoch preset (m k)).toNat +
      (if decide (((e.world (p + k)).state u).latestMessages[v]? ≠
        ((e.world (p + k + 1)).state u).latestMessages[v]?) then 1 else 0) ≤
      (getLatestMessageEpoch preset (m (k + 1))).toNat := by
    intro k
    have next : ((e.world (p + k + 1)).state u).latestMessages[v]? = some ⟨fork, m (k + 1)⟩ :=
      stored (k + 1)
    have le := epoch_le_of_le (Nat.le_succ (p + k)) (stored k) next
    split_ifs with changed
    · have ne : getLatestMessageEpoch preset (m k) ≠ getLatestMessageEpoch preset (m (k + 1)) :=
        fun same => of_decide_eq_true changed (by
          rw [stored k, next, (Execution.latestMessages_eq_iff_epoch_eq duration anchored start
            receiver receiver honest (stored k) next).mpr same])
      have lt := UInt64.lt_iff_toNat_lt.mp (UInt64.lt_of_le_of_ne le ne)
      omega
    · have := UInt64.le_iff_toNat_le.mp le
      omega
  have count := add_countP_range_le (fun k => (getLatestMessageEpoch preset (m k)).toNat)
    _ step d
  have initial : ((e.world p).state u).latestMessages[v]? = some ⟨fork, m 0⟩ := stored 0
  rw [held, Option.some.injEq] at initial
  have cap := epoch_le_clock anchored start receiver (stored d) currOk
  obtain rfl := value_eq_of_forked_eq initial
  exact count.trans cap

variable {anchor : Store preset} {u v : ValidatorIndex} {k : ℕ} {s : Slot}
  {c : CommitteeIndex} {t : ℕ} {duty : Attestation preset fork}
  {index : IndexedAttestation preset fork} {i : ℕ} {b : Attestation preset fork}
  {msg : Message preset fork}

/-- A held vote from the duty slot or later floors the epochs of the votes held after it. -/
private theorem duty_epoch_le
    -- A slot has a positive duration.
    (duration : 0 < config.SLOT_DURATION_MS)
    -- The anchor's store is built from the anchor state and block.
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    -- Each honest store starts from the anchor, and `u` and `v` are honest.
    (start : ∀ w ∈ J, e.start w = anchor) (receiver : u ∈ J) (honest : v ∈ J)
    -- The target epoch of the duty vote is the epoch of slot `s`.
    (dataEpoch : duty.data.target.epoch = computeEpochAtSlot preset s)
    -- Message `msg` is in the view of `u` at event `i`.
    (seen : msg ∈ (e.world i).view u)
    -- Message `msg` signs `b.data` for `v`.
    (signed : (v, b.data) ∈ statements config checks anchorState anchorBlock msg)
    -- At event `i`, `u` holds the vote of `b` as the latest message of `v`.
    (read : ((e.world i).state u).latestMessages[v]? =
      some ⟨fork, LatestMessage.ofAttestation b⟩)
    -- Attestation `b` is from slot `s` or later, and event `j` is at or after event `i`.
    (floor : s ≤ b.data.slot) {j : ℕ} (after : i ≤ j) {m : LatestMessage fork}
    -- At event `j`, `u` holds `m` as the latest message of `v`.
    (heldJ : ((e.world j).state u).latestMessages[v]? = some ⟨fork, m⟩) :
    -- The target epoch of the duty vote is at most the epoch of `m`.
    duty.data.target.epoch ≤ getLatestMessageEpoch preset m := by
  obtain ⟨a, signedIn, seenA, forkedEq, signedA, origin⟩ :=
    e.exists_signed_origin_of_latestMessages anchored start receiver read
  have eq := value_eq_of_forked_eq forkedEq
  have slotEq := slot_eq_of_ofAttestation_eq duration honest (e.view_subset_sent i u seen)
    (e.view_subset_sent i u seenA) signed signedA eq
  calc duty.data.target.epoch = computeEpochAtSlot preset s := dataEpoch
    _ ≤ a.data.target.epoch := by
      rw [origin.targetEpoch]
      exact UInt64.le_iff_toNat_le.mpr
        (epoch_le_of_slot_le _ _ (UInt64.le_iff_toNat_le.mp (slotEq ▸ floor)))
    _ = getLatestMessageEpoch preset (LatestMessage.ofAttestation a) :=
      (epoch_of_origin origin).symm
    _ ≤ getLatestMessageEpoch preset m :=
      epoch_le_of_le after (read.trans (by rw [eq])) heldJ

/-- After a held vote from the duty slot or later, a held vote other than the duty vote is later.

Its epoch is past the target epoch of the duty vote. -/
theorem Execution.duty_epoch_lt_of_ne
    -- A slot has a positive duration.
    (duration : 0 < config.SLOT_DURATION_MS)
    -- The anchor's store is built from the anchor state and block.
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    -- Each honest store starts from the anchor.
    (start : ∀ w ∈ J, e.start w = anchor)
    -- The receiver `u` is honest.
    (receiver : u ∈ J)
    -- The voter `v` is honest.
    (honest : v ∈ J)
    -- At event `k` and time `t`, the voter sends `duty` as its vote for slot `s`.
    (vote : VoteAt e v s c t k duty index)
    -- The target epoch of the duty vote is the epoch of slot `s`.
    (dataEpoch : duty.data.target.epoch = computeEpochAtSlot preset s)
    -- Message `msg` is in the view of `u` at event `i`.
    (seen : msg ∈ (e.world i).view u)
    -- Message `msg` signs `b.data` for `v`.
    (signed : (v, b.data) ∈ statements config checks anchorState anchorBlock msg)
    -- At event `i`, `u` holds the vote of `b` as the latest message of `v`.
    (read : ((e.world i).state u).latestMessages[v]? =
      some ⟨fork, LatestMessage.ofAttestation b⟩)
    -- Attestation `b` is from slot `s` or later.
    (floor : s ≤ b.data.slot)
    -- Event `j` is at or after event `i`.
    {j : ℕ} (after : i ≤ j) {m : LatestMessage fork}
    -- At event `j`, `u` holds `m` as the latest message of `v`.
    (heldJ : ((e.world j).state u).latestMessages[v]? = some ⟨fork, m⟩)
    -- The vote `m` is not the duty vote.
    (other : m ≠ LatestMessage.ofAttestation duty) :
    -- The epoch of `m` is past the target epoch of the duty vote.
    duty.data.target.epoch < getLatestMessageEpoch preset m := by
  refine UInt64.lt_of_le_of_ne (duty_epoch_le duration anchored start receiver honest dataEpoch
    seen signed read floor after heldJ) fun same => other ?_
  obtain ⟨a, signedIn, seenA, same', signedA, origin⟩ :=
    e.exists_signed_origin_of_latestMessages anchored start receiver heldJ
  obtain rfl := value_eq_of_forked_eq same'
  rw [epoch_of_origin origin] at same
  obtain ⟨sent, sign⟩ := vote.signed_sent anchored start honest
  exact ofAttestation_eq_of_data_eq (Execution.data_eq_of_signed_of_target_epoch duration
    (e.view_subset_sent j u seenA) sent signedA sign honest same.symm)

/-- After a held vote from the duty slot or later, the duty vote never returns once it is gone. -/
theorem Execution.latestMessages_ne_duty_of_le
    -- A slot has a positive duration.
    (duration : 0 < config.SLOT_DURATION_MS)
    -- The anchor's store is built from the anchor state and block.
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    -- Each honest store starts from the anchor.
    (start : ∀ w ∈ J, e.start w = anchor)
    -- The receiver `u` is honest.
    (receiver : u ∈ J)
    -- The voter `v` is honest.
    (honest : v ∈ J)
    -- At event `k` and time `t`, the voter sends `duty` as its vote for slot `s`.
    (vote : VoteAt e v s c t k duty index)
    -- The target epoch of the duty vote is the epoch of slot `s`.
    (dataEpoch : duty.data.target.epoch = computeEpochAtSlot preset s)
    -- Message `msg` is in the view of `u` at event `i`.
    (seen : msg ∈ (e.world i).view u)
    -- Message `msg` signs `b.data` for `v`.
    (signed : (v, b.data) ∈ statements config checks anchorState anchorBlock msg)
    -- At event `i`, `u` holds the vote of `b` as the latest message of `v`.
    (read : ((e.world i).state u).latestMessages[v]? =
      some ⟨fork, LatestMessage.ofAttestation b⟩)
    -- Attestation `b` is from slot `s` or later.
    (floor : s ≤ b.data.slot)
    -- Event `j` is at or after event `i`, and event `l` at or after event `j`.
    {j l : ℕ} (after : i ≤ j) (later : j ≤ l)
    -- At event `j`, `u` does not hold the duty vote as the latest message of `v`.
    (replaced : ((e.world j).state u).latestMessages[v]? ≠
      some ⟨fork, LatestMessage.ofAttestation duty⟩) :
    -- At event `l`, `u` does not hold it either.
    ((e.world l).state u).latestMessages[v]? ≠ some ⟨fork, LatestMessage.ofAttestation duty⟩ := by
  intro back
  obtain ⟨m, heldJ, -⟩ := e.latestMessages_rank after read
  have strict := Execution.duty_epoch_lt_of_ne duration anchored start receiver honest vote
    dataEpoch seen signed read floor after heldJ
    (fun same => replaced (by rw [heldJ, same]))
  have mono := epoch_le_of_le later heldJ back
  have dutyEpoch : getLatestMessageEpoch preset (LatestMessage.ofAttestation duty) =
      duty.data.target.epoch := by
    by_cases gloas : .glamsterdam ≤ fork
    · obtain ⟨_, _, _, _, _, _, _, _, made⟩ := vote.honestData
      rw [getLatestMessageEpoch_of_gloas gloas]
      exact (target_epoch_eq_of_getAttestationData made).symm
    · exact getLatestMessageEpoch_of_lt (Nat.lt_of_not_le gloas)
  rw [dutyEpoch] at mono
  exact UInt64.lt_irrefl _ (UInt64.lt_of_lt_of_le strict mono)

/-- After a held vote from the duty slot or later, the duty vote stays through the duty epoch.

It stays while the store's previous slot is in the epoch of the duty slot or before it. -/
theorem Execution.latestMessages_eq_duty_of_epoch_le
    -- A slot has a positive duration.
    (duration : 0 < config.SLOT_DURATION_MS)
    -- The anchor's store is built from the anchor state and block.
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    -- Each honest store starts from the anchor.
    (start : ∀ w ∈ J, e.start w = anchor)
    -- The receiver `u` is honest.
    (receiver : u ∈ J)
    -- The voter `v` is honest.
    (honest : v ∈ J)
    -- At event `k` and time `t`, the voter sends `duty` as its vote for slot `s`.
    (vote : VoteAt e v s c t k duty index)
    -- The target epoch of the duty vote is the epoch of slot `s`.
    (dataEpoch : duty.data.target.epoch = computeEpochAtSlot preset s)
    -- Message `msg` is in the view of `u` at event `i`.
    (seen : msg ∈ (e.world i).view u)
    -- Message `msg` signs `b.data` for `v`.
    (signed : (v, b.data) ∈ statements config checks anchorState anchorBlock msg)
    -- At event `i`, `u` holds the vote of `b` as the latest message of `v`.
    (read : ((e.world i).state u).latestMessages[v]? =
      some ⟨fork, LatestMessage.ofAttestation b⟩)
    -- Attestation `b` is from slot `s` or later.
    (floor : s ≤ b.data.slot)
    -- Event `j` is at or after event `i`, and event `last` at or after event `j`.
    {j last : ℕ} (after : i ≤ j) (before : j ≤ last) {curr : Slot}
    -- At event `last`, the current slot of the store of `u` is `curr`.
    (currOk : ((e.world last).state u).getCurrentSlot config = .ok curr)
    -- The slot before `curr` is in the epoch of `s` or before it.
    (epochBound : (curr.toNat - 1) / preset.SLOTS_PER_EPOCH.toNat ≤
      (computeEpochAtSlot preset s).toNat) :
    -- At event `j`, `u` holds the duty vote as the latest message of `v`.
    ((e.world j).state u).latestMessages[v]? = some ⟨fork, LatestMessage.ofAttestation duty⟩ := by
  obtain ⟨m, heldJ, -⟩ := e.latestMessages_rank after read
  obtain ⟨l, heldL, -⟩ := e.latestMessages_rank (after.trans before) read
  rw [heldJ]
  by_contra other
  have strict := UInt64.lt_iff_toNat_lt.mp (Execution.duty_epoch_lt_of_ne duration anchored
    start receiver honest vote dataEpoch seen signed read floor after heldJ
    (fun same => other (by rw [same])))
  have mono := UInt64.le_iff_toNat_le.mp (epoch_le_of_le before heldJ heldL)
  have cap := epoch_le_clock anchored start receiver heldL currOk
  rw [← dataEpoch] at epochBound
  omega

end EthLib.Consensus.Models.Network
