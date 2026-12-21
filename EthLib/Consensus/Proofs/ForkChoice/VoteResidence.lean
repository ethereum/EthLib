module

public import EthLib.Consensus.Proofs.ForkChoice.VoteDelivery
import EthLib.Consensus.Proofs.ForkChoice.HonestVotes

/-!
# Residence and replacement of an honest voter's latest message

Stored votes of an honest voter agree exactly when their origins share a target epoch.

Changes along an interval are bounded by the target-epoch growth and the receiver's clock.

Once a duty vote's slot floor is reached, that duty vote stays through its epoch.

After its first replacement, the duty vote never returns and every later origin has a higher epoch.
-/

public section

namespace EthLib.Consensus.Models.Network

open EthLib EthLib.Base EthLib.Consensus

variable {preset : Preset} {fork : Fork}
variable {config : Config} {checks : SignatureChecks} {sources : BlockSources preset fork}
  {anchorState : BeaconState preset fork} {anchorBlock : BeaconBlock preset fork}
  {assignment : Assignment preset} {genesisTimeMs : UInt64} {J : Set ValidatorIndex}
  {e : Execution (honestForkChoice config checks sources anchorState anchorBlock assignment
    genesisTimeMs) J}

/-- Two attestations with the same data produce the same latest message. -/
private theorem ofAttestation_eq_of_data_eq {a b : Attestation preset fork}
    (eq : a.data = b.data) :
    LatestMessage.ofAttestation a = LatestMessage.ofAttestation b := by
  unfold LatestMessage.ofAttestation
  rw [eq]

/-- The latest-message epoch of an accepted attestation is its target epoch. -/
private theorem epoch_of_origin {store : Store preset fork} {v : ValidatorIndex}
    {a : Attestation preset fork} (origin : store.VoteOrigin config v a) :
    getLatestMessageEpoch preset (LatestMessage.ofAttestation a) = a.data.target.epoch := by
  unfold getLatestMessageEpoch
  split
  · exact origin.targetEpoch.symm
  · rfl

/-- Latest-message rank monotonicity implies latest-message epoch monotonicity. -/
private theorem epoch_le_of_rank_le {a b : LatestMessage fork} (le : a.rank ≤ b.rank) :
    getLatestMessageEpoch preset a ≤ getLatestMessageEpoch preset b := by
  by_cases gloas : .glamsterdam ≤ fork
  · rw [LatestMessage.rank, LatestMessage.rank, dite_eq_left gloas, dite_eq_left gloas] at le
    rw [getLatestMessageEpoch, getLatestMessageEpoch, dite_eq_left gloas, dite_eq_left gloas,
      UInt64.le_iff_toNat_le, computeEpochAtSlot, computeEpochAtSlot,
      UInt64.toNat_div, UInt64.toNat_div]
    exact Nat.div_le_div_right (UInt64.le_iff_toNat_le.mp le)
  · rw [LatestMessage.rank, LatestMessage.rank, dite_eq_right gloas, dite_eq_right gloas] at le
    rw [getLatestMessageEpoch, getLatestMessageEpoch, dite_eq_right gloas, dite_eq_right gloas]
    exact le

/-- An accepted vote's target epoch is bounded by the receiver's previous slot's epoch. -/
private theorem targetEpoch_le_clock {store : Store preset fork} {v : ValidatorIndex}
    {a : Attestation preset fork} (origin : store.VoteOrigin config v a) :
    ∃ s, store.getCurrentSlot config = .ok s ∧ 0 < s.toNat ∧
      a.data.target.epoch.toNat ≤ (s.toNat - 1) / preset.SLOTS_PER_EPOCH.toNat := by
  obtain ⟨s, current, past⟩ := origin.past
  have earlier := UInt64.lt_iff_toNat_lt.mp past
  refine ⟨s, current, by omega, ?_⟩
  rw [origin.targetEpoch, computeEpochAtSlot, UInt64.toNat_div]
  exact Nat.div_le_div_right (by omega)

/-- Stored latest-message rank is monotone in the event index. -/
private theorem rank_le_of_le {u v : ValidatorIndex} {i j : ℕ} {a b : LatestMessage fork}
    (le : i ≤ j)
    (left : ((e.world i).state u).latestMessages[v]? = some a)
    (right : ((e.world j).state u).latestMessages[v]? = some b) :
    a.rank ≤ b.rank := by
  obtain ⟨m, new, h⟩ := e.latestMessages_rank le left
  have eq : m = b := Option.some.inj (new.symm.trans right)
  exact eq ▸ h

/-- Count strictly increasing steps of a monotone epoch sequence on an interval. -/
private theorem changes_le_epoch_diff (epoch : ℕ → UInt64)
    (mono : ∀ i j, i ≤ j → epoch i ≤ epoch j) (i d : ℕ) :
    (epoch i).toNat + ((List.range d).filter fun k =>
      epoch (i + k) != epoch (i + k + 1)).length ≤ (epoch (i + d)).toNat := by
  induction d with
  | zero => simp
  | succ d ih =>
    have h := UInt64.le_iff_toNat_le.mp (mono (i + d) (i + d + 1) (Nat.le_succ _))
    rw [List.range_succ, List.filter_append, List.length_append,
      show i + d.succ = i + d + 1 by omega]
    by_cases eq : epoch (i + d) = epoch (i + d + 1)
    · simp only [List.filter_cons, List.filter_nil, eq, bne_self_eq_false,
        Bool.false_eq_true, ↓reduceIte, List.length_nil, Nat.add_zero]
      omega
    · have lt := UInt64.lt_iff_toNat_lt.mp
        (UInt64.lt_of_le_of_ne (UInt64.le_iff_toNat_le.mpr h) eq)
      have keep : (epoch (i + d) != epoch (i + d + 1)) = true := by simp [eq]
      simp only [List.filter_cons, List.filter_nil, keep, ↓reduceIte,
        List.length_cons, List.length_nil]
      omega

/-- Recover the slot of a stored vote from any signed witness of the same stored record. -/
private theorem slot_eq_of_same_latestMessage
    -- A slot has a positive duration.
    (duration : 0 < config.SLOT_DURATION_MS)
    -- The voter `v` is honest.
    {u v : ValidatorIndex} (honest : v ∈ J) {n : ℕ}
    {a b : Attestation preset fork} {m₁ m₂ : Message preset fork}
    -- The store of `u` at `n` holds the latest message of `a`.
    (readA : ((e.world n).state u).latestMessages[v]? = some (LatestMessage.ofAttestation a))
    -- Message `m₁` is in `u`'s view at `n`.
    (seenA : m₁ ∈ (e.world n).view u)
    -- Message `m₁` signs `a.data` for `v`.
    (signedA : (v, a.data) ∈ statements config checks anchorState anchorBlock m₁)
    -- Message `m₂` is in `u`'s view at `n`.
    (seenB : m₂ ∈ (e.world n).view u)
    -- Message `m₂` signs `b.data` for `v`.
    (signedB : (v, b.data) ∈ statements config checks anchorState anchorBlock m₂)
    -- The same store entry also equals the latest message of `b`.
    (readB : ((e.world n).state u).latestMessages[v]? = some (LatestMessage.ofAttestation b)) :
    -- Both attestations come from the same slot.
    a.data.slot = b.data.slot := by
  have eq : LatestMessage.ofAttestation a = LatestMessage.ofAttestation b :=
    Option.some.inj (readA.symm.trans readB)
  have ranks := congrArg LatestMessage.rank eq
  by_cases gloas : .glamsterdam ≤ fork
  · rwa [LatestMessage.ofAttestation_rank_of_gloas gloas,
      LatestMessage.ofAttestation_rank_of_gloas gloas] at ranks
  · have pre : fork < .glamsterdam := Nat.lt_of_not_le gloas
    rw [LatestMessage.ofAttestation_rank_of_lt pre,
      LatestMessage.ofAttestation_rank_of_lt pre] at ranks
    exact congrArg AttestationData.slot
      (Execution.data_eq_of_signed_of_target_epoch duration
        (e.view_subset_sent n u seenA) (e.view_subset_sent n u seenB) signedA signedB honest ranks)

/-- Stored latest messages of an honest voter agree exactly when their origins share an epoch. -/
theorem Execution.latestMessages_eq_iff_target_epoch
    -- A slot has a positive duration.
    (duration : 0 < config.SLOT_DURATION_MS)
    -- The voter `v` is honest.
    {u v : ValidatorIndex} (honest : v ∈ J)
    {i j : ℕ} {a b : Attestation preset fork} {m₁ m₂ : Message preset fork}
    -- At event `i`, `u` stores the latest message of `a`.
    (readA : ((e.world i).state u).latestMessages[v]? = some (LatestMessage.ofAttestation a))
    -- Attestation `a` has an accepted origin in `u`'s store at `i`.
    (originA : ((e.world i).state u).VoteOrigin config v a)
    -- Message `m₁` is in `u`'s view at `i`.
    (seenA : m₁ ∈ (e.world i).view u)
    -- Message `m₁` signs `a.data` for `v`.
    (signedA : (v, a.data) ∈ statements config checks anchorState anchorBlock m₁)
    -- At event `j`, `u` stores the latest message of `b`.
    (readB : ((e.world j).state u).latestMessages[v]? = some (LatestMessage.ofAttestation b))
    -- Attestation `b` has an accepted origin in `u`'s store at `j`.
    (originB : ((e.world j).state u).VoteOrigin config v b)
    -- Message `m₂` is in `u`'s view at `j`.
    (seenB : m₂ ∈ (e.world j).view u)
    -- Message `m₂` signs `b.data` for `v`.
    (signedB : (v, b.data) ∈ statements config checks anchorState anchorBlock m₂) :
    -- The two stored messages agree exactly when the target epochs of `a` and `b` agree.
    ((e.world i).state u).latestMessages[v]? = ((e.world j).state u).latestMessages[v]? ↔
      a.data.target.epoch = b.data.target.epoch := by
  rw [readA, readB]
  constructor
  · intro eq
    have same := Option.some.inj eq
    rw [← epoch_of_origin originA, ← epoch_of_origin originB, same]
  · intro epochEq
    have dataEq := Execution.data_eq_of_signed_of_target_epoch duration
      (e.view_subset_sent i u seenA) (e.view_subset_sent j u seenB)
      signedA signedB honest epochEq
    rw [ofAttestation_eq_of_data_eq dataEq]

/-- Changes of an honest voter's stored message are bounded by target-epoch growth and clock. -/
theorem Execution.latestMessages_changes_le_epoch_diff {anchor : Store preset fork}
    -- The anchor's store is built from the anchor state and block.
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    -- Each honest store starts from the anchor.
    (start : ∀ w ∈ J, e.start w = anchor)
    -- The receiver `u` is honest.
    {u v : ValidatorIndex} (receiver : u ∈ J)
    -- The voter `v` is honest.
    (honest : v ∈ J)
    -- A slot has a positive duration.
    (duration : 0 < config.SLOT_DURATION_MS)
    -- At event `n`, `u` holds a latest message for `v`.
    {n : ℕ} {old : LatestMessage fork}
    -- At event `n`, `u` holds `old` as the latest message of `v`.
    (held : ((e.world n).state u).latestMessages[v]? = some old) :
    -- There is a sequence of signed origins from `n` on whose epoch growth bounds every change.
    ∃ a : ℕ → Attestation preset fork,
      (∀ i, ((e.world (n + i)).state u).latestMessages[v]? =
        some (LatestMessage.ofAttestation (a i)) ∧
        ((e.world (n + i)).state u).VoteOrigin config v (a i)) ∧
      (∀ i j, ((e.world (n + i)).state u).latestMessages[v]? =
        ((e.world (n + j)).state u).latestMessages[v]? ↔
        (a i).data.target.epoch = (a j).data.target.epoch) ∧
      ∀ i d, ∃ curr, ((e.world (n + (i + d))).state u).getCurrentSlot config = .ok curr ∧
        0 < curr.toNat ∧
        (a i).data.target.epoch.toNat + ((List.range d).filter fun k =>
          (a (i + k)).data.target.epoch != (a (i + k + 1)).data.target.epoch).length ≤
          (a (i + d)).data.target.epoch.toNat ∧
        (a (i + d)).data.target.epoch.toNat ≤ (curr.toNat - 1) / preset.SLOTS_PER_EPOCH.toNat := by
  have existsOrigin : ∀ i, ∃ att : Attestation preset fork,
      ((e.world (n + i)).state u).latestMessages[v]? = some (LatestMessage.ofAttestation att) ∧
      ((e.world (n + i)).state u).VoteOrigin config v att ∧
      ∃ m ∈ (e.world (n + i)).view u,
        (v, att.data) ∈ statements config checks anchorState anchorBlock m := by
    intro i
    obtain ⟨m, read, -⟩ := e.latestMessages_rank (Nat.le_add_right n i) held
    obtain ⟨att, msg, seen, eq, signed, origin⟩ :=
      Execution.exists_signed_origin_of_latestMessages anchored start receiver read
    exact ⟨att, read.trans (congrArg some eq), origin, msg, seen, signed⟩
  obtain ⟨a, record⟩ := Classical.axiomOfChoice existsOrigin
  have mono : ∀ i j, i ≤ j → (a i).data.target.epoch ≤ (a j).data.target.epoch := by
    intro i j le
    rw [← epoch_of_origin (record i).2.1, ← epoch_of_origin (record j).2.1]
    exact epoch_le_of_rank_le (rank_le_of_le (Nat.add_le_add_left le n) (record i).1 (record j).1)
  refine ⟨a, fun i => ⟨(record i).1, (record i).2.1⟩, fun i j => ?_, fun i d => ?_⟩
  · obtain ⟨m₁, seen₁, signed₁⟩ := (record i).2.2
    obtain ⟨m₂, seen₂, signed₂⟩ := (record j).2.2
    exact Execution.latestMessages_eq_iff_target_epoch duration honest
      (record i).1 (record i).2.1 seen₁ signed₁ (record j).1 (record j).2.1 seen₂ signed₂
  · obtain ⟨curr, current, positive, cap⟩ := targetEpoch_le_clock (record (i + d)).2.1
    exact ⟨curr, current, positive,
      changes_le_epoch_diff (fun j => (a j).data.target.epoch) mono i d, cap⟩

/-- After an honest duty vote's slot floor is reached, the duty vote stays through its epoch. -/
theorem Execution.latestMessages_eq_duty_of_epoch_le {anchor : Store preset fork}
    -- The anchor's store is built from the anchor state and block.
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    -- The anchor block is not ahead of the anchor state.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    -- Each honest store starts from the anchor.
    (start : ∀ w ∈ J, e.start w = anchor)
    -- The receiver `u` is honest.
    {u v : ValidatorIndex} (receiver : u ∈ J)
    -- The voter `v` is honest.
    (honest : v ∈ J)
    -- A slot has a positive duration.
    (duration : 0 < config.SLOT_DURATION_MS)
    {k : ℕ} {s : Slot} {c : CommitteeIndex} {t : ℕ} {due : UInt64}
    {duty : Attestation preset fork} {index : IndexedAttestation preset fork}
    -- Voter `v` casts `duty` for slot `s` at event `k` and time `t`.
    (vote : VoteAt e v s c t k duty index)
    -- Time `t` is the attestation deadline of slot `s`.
    (deadline : IsAttestationDeadline fork config genesisTimeMs s t)
    -- The attestation due offset of the fork is `due`.
    (dueOk : getAttestationDueMs config fork = .ok due)
    -- The due offset falls within a slot duration.
    (inSlot : due < config.SLOT_DURATION_MS)
    {i : ℕ} {b : Attestation preset fork} {msg : Message preset fork}
    -- Message `msg` is in `u`'s view at event `i`.
    (seenB : msg ∈ (e.world i).view u)
    -- Message `msg` signs `b.data` for `v`.
    (signedB : (v, b.data) ∈ statements config checks anchorState anchorBlock msg)
    -- At event `i`, `u` holds the latest message of `b` for `v`.
    (readB : ((e.world i).state u).latestMessages[v]? = some (LatestMessage.ofAttestation b))
    -- Attestation `b` comes from slot `s` or later.
    (floor : s ≤ b.data.slot)
    {last : ℕ} {curr : Slot}
    -- At event `last`, `u`'s current slot is `curr`.
    (currOk : ((e.world last).state u).getCurrentSlot config = .ok curr)
    -- The previous slot of `curr` is still in or before the epoch of `s`.
    (epochBound : (curr.toNat - 1) / preset.SLOTS_PER_EPOCH.toNat ≤
      (computeEpochAtSlot preset s).toNat)
    -- Event `j` is at or after `i`.
    {j : ℕ} (after : i ≤ j)
    -- Event `j` is at or before `last`.
    (before : j ≤ last) :
    -- The receiver's stored latest message for `v` at `j` is the duty vote.
    ((e.world j).state u).latestMessages[v]? = some (LatestMessage.ofAttestation duty) := by
  obtain ⟨a₀, m₀, seen₀, eq₀, signed₀, origin₀⟩ :=
    Execution.exists_signed_origin_of_latestMessages anchored start receiver readB
  have readA₀ : ((e.world i).state u).latestMessages[v]? = some (LatestMessage.ofAttestation a₀) :=
    readB.trans (congrArg some eq₀)
  have slotEq₀ := slot_eq_of_same_latestMessage duration honest readA₀ seen₀ signed₀ seenB signedB
    readB
  obtain ⟨_, target, _⟩ := vote.data_head anchored anchorSlot start honest deadline dueOk inSlot
  obtain ⟨sent, sign⟩ := vote.signed_sent anchored start honest
  have floorEpoch : duty.data.target.epoch ≤ a₀.data.target.epoch := by
    rw [target, origin₀.targetEpoch, UInt64.le_iff_toNat_le, computeEpochAtSlot,
      computeEpochAtSlot, UInt64.toNat_div, UInt64.toNat_div]
    exact Nat.div_le_div_right (UInt64.le_iff_toNat_le.mp (slotEq₀ ▸ floor))
  obtain ⟨mJ, readJ, rankJ⟩ := e.latestMessages_rank after readA₀
  obtain ⟨aJ, msgJ, seenJ, eqJ, signedJ, originJ⟩ :=
    Execution.exists_signed_origin_of_latestMessages anchored start receiver readJ
  have readAJ : ((e.world j).state u).latestMessages[v]? = some (LatestMessage.ofAttestation aJ) :=
    readJ.trans (congrArg some eqJ)
  obtain ⟨mL, readL, rankL⟩ := e.latestMessages_rank before readAJ
  obtain ⟨aL, msgL, seenL, eqL, signedL, originL⟩ :=
    Execution.exists_signed_origin_of_latestMessages anchored start receiver readL
  have epochLo : duty.data.target.epoch ≤ aJ.data.target.epoch := by
    have leIJ : a₀.data.target.epoch ≤ aJ.data.target.epoch := by
      rw [← epoch_of_origin origin₀, ← epoch_of_origin originJ, ← eqJ]
      exact epoch_le_of_rank_le rankJ
    exact UInt64.le_trans floorEpoch leIJ
  have epochHi : aJ.data.target.epoch ≤ duty.data.target.epoch := by
    have leJL : aJ.data.target.epoch ≤ aL.data.target.epoch := by
      rw [← epoch_of_origin originJ, ← epoch_of_origin originL, ← eqL]
      exact epoch_le_of_rank_le rankL
    obtain ⟨now, timeOk, _, cap⟩ := targetEpoch_le_clock originL
    have same := Except.ok.inj (timeOk.symm.trans currOk)
    subst same
    rw [target]
    exact UInt64.le_iff_toNat_le.mpr
      ((UInt64.le_iff_toNat_le.mp leJL).trans (cap.trans epochBound))
  have dataEq := Execution.data_eq_of_signed_of_target_epoch duration
    (e.view_subset_sent j u seenJ) sent signedJ sign honest
    (UInt64.le_antisymm epochHi epochLo)
  rw [readAJ, ofAttestation_eq_of_data_eq dataEq]

/-- After an honest duty vote's slot floor is reached, it stays forever or ends at one replacement.

Every origin from that first replacement on has a strictly higher target epoch. -/
theorem Execution.latestMessages_duty_permanent_or_replaced {anchor : Store preset fork}
    -- The anchor's store is built from the anchor state and block.
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    -- The anchor block is not ahead of the anchor state.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    -- Each honest store starts from the anchor.
    (start : ∀ w ∈ J, e.start w = anchor)
    -- The receiver `u` is honest.
    {u v : ValidatorIndex} (receiver : u ∈ J)
    -- The voter `v` is honest.
    (honest : v ∈ J)
    -- A slot has a positive duration.
    (duration : 0 < config.SLOT_DURATION_MS)
    {k : ℕ} {s : Slot} {c : CommitteeIndex} {t : ℕ} {due : UInt64}
    {duty : Attestation preset fork} {index : IndexedAttestation preset fork}
    -- Voter `v` casts `duty` for slot `s` at event `k` and time `t`.
    (vote : VoteAt e v s c t k duty index)
    -- Time `t` is the attestation deadline of slot `s`.
    (deadline : IsAttestationDeadline fork config genesisTimeMs s t)
    -- The attestation due offset of the fork is `due`.
    (dueOk : getAttestationDueMs config fork = .ok due)
    -- The due offset falls within a slot duration.
    (inSlot : due < config.SLOT_DURATION_MS)
    {i : ℕ} {b : Attestation preset fork} {msg : Message preset fork}
    -- Message `msg` is in `u`'s view at event `i`.
    (seenB : msg ∈ (e.world i).view u)
    -- Message `msg` signs `b.data` for `v`.
    (signedB : (v, b.data) ∈ statements config checks anchorState anchorBlock msg)
    -- At event `i`, `u` holds the latest message of `b` for `v`.
    (readB : ((e.world i).state u).latestMessages[v]? = some (LatestMessage.ofAttestation b))
    -- Attestation `b` comes from slot `s` or later.
    (floor : s ≤ b.data.slot) :
    -- Either `u` holds the duty vote at every event from `i` on,
    (∀ j, i ≤ j →
      ((e.world j).state u).latestMessages[v]? = some (LatestMessage.ofAttestation duty)) ∨
    -- or a first replacement `q ≥ i` ends it and every later origin has a higher target epoch.
    ∃ q, i ≤ q ∧
      (∀ j, i ≤ j →
        (((e.world j).state u).latestMessages[v]? = some (LatestMessage.ofAttestation duty) ↔
          j < q)) ∧
      ∀ j, q ≤ j → ∀ a : Attestation preset fork,
        ((e.world j).state u).latestMessages[v]? = some (LatestMessage.ofAttestation a) →
        ((e.world j).state u).VoteOrigin config v a →
        duty.data.target.epoch < a.data.target.epoch := by
  classical
  obtain ⟨a₀, m₀, seen₀, eq₀, signed₀, origin₀⟩ :=
    Execution.exists_signed_origin_of_latestMessages anchored start receiver readB
  have readA₀ : ((e.world i).state u).latestMessages[v]? = some (LatestMessage.ofAttestation a₀) :=
    readB.trans (congrArg some eq₀)
  have slotEq₀ := slot_eq_of_same_latestMessage duration honest readA₀ seen₀ signed₀ seenB signedB
    readB
  obtain ⟨slotEq, target, _⟩ :=
    vote.data_head anchored anchorSlot start honest deadline dueOk inSlot
  obtain ⟨sent, sign⟩ := vote.signed_sent anchored start honest
  have floorEpoch : duty.data.target.epoch ≤ a₀.data.target.epoch := by
    rw [target, origin₀.targetEpoch, UInt64.le_iff_toNat_le, computeEpochAtSlot,
      computeEpochAtSlot, UInt64.toNat_div, UInt64.toNat_div]
    exact Nat.div_le_div_right (UInt64.le_iff_toNat_le.mp (slotEq₀ ▸ floor))
  have dutyEpoch : getLatestMessageEpoch preset (LatestMessage.ofAttestation duty) =
      duty.data.target.epoch := by
    unfold getLatestMessageEpoch
    split
    · change computeEpochAtSlot preset duty.data.slot = duty.data.target.epoch
      rw [slotEq, target]
    · rfl
  by_cases replaced : ∃ j, i ≤ j ∧
      ((e.world j).state u).latestMessages[v]? ≠ some (LatestMessage.ofAttestation duty)
  · obtain ⟨left, diff⟩ := Nat.find_spec replaced
    set q := Nat.find replaced
    obtain ⟨mQ, readQ, rankQ⟩ := e.latestMessages_rank left readA₀
    obtain ⟨aQ, msgQ, seenQ, eqQ, signedQ, originQ⟩ :=
      Execution.exists_signed_origin_of_latestMessages anchored start receiver readQ
    have readAQ : ((e.world q).state u).latestMessages[v]? =
        some (LatestMessage.ofAttestation aQ) :=
      readQ.trans (congrArg some eqQ)
    have qGt : duty.data.target.epoch < aQ.data.target.epoch := by
      have qGe : duty.data.target.epoch ≤ aQ.data.target.epoch := by
        have leIQ : a₀.data.target.epoch ≤ aQ.data.target.epoch := by
          rw [← epoch_of_origin origin₀, ← epoch_of_origin originQ, ← eqQ]
          exact epoch_le_of_rank_le rankQ
        exact UInt64.le_trans floorEpoch leIQ
      refine UInt64.lt_of_le_of_ne qGe ?_
      intro eqEpoch
      have dataEq := Execution.data_eq_of_signed_of_target_epoch duration
        (e.view_subset_sent q u seenQ) sent signedQ sign honest eqEpoch.symm
      exact diff (readAQ.trans (congrArg some (ofAttestation_eq_of_data_eq dataEq)))
    have laterGt : ∀ j, q ≤ j → ∀ a : Attestation preset fork,
        ((e.world j).state u).latestMessages[v]? = some (LatestMessage.ofAttestation a) →
        ((e.world j).state u).VoteOrigin config v a →
        duty.data.target.epoch < a.data.target.epoch := by
      intro j geQ a readA originA
      have rankQA := rank_le_of_le geQ readAQ readA
      have epochQA : aQ.data.target.epoch ≤ a.data.target.epoch := by
        rw [← epoch_of_origin originQ, ← epoch_of_origin originA]
        exact epoch_le_of_rank_le rankQA
      exact UInt64.lt_of_lt_of_le qGt epochQA
    refine Or.inr ⟨q, left, ?_, laterGt⟩
    intro j geI
    constructor
    · intro eqDuty
      by_contra notLt
      have geQ : q ≤ j := Nat.le_of_not_lt notLt
      obtain ⟨aJ, -, -, eqJ, -, originJ⟩ :=
        Execution.exists_signed_origin_of_latestMessages anchored start receiver eqDuty
      have strict := laterGt j geQ aJ (eqDuty.trans (congrArg some eqJ)) originJ
      have sameEpoch : aJ.data.target.epoch = duty.data.target.epoch := by
        rw [← epoch_of_origin originJ, ← eqJ, dutyEpoch]
      exact UInt64.ne_of_lt strict sameEpoch.symm
    · intro ltQ
      by_contra neDuty
      exact Nat.find_min replaced ltQ ⟨geI, neDuty⟩
  · refine Or.inl ?_
    intro j geI
    by_contra neDuty
    exact replaced ⟨j, geI, neDuty⟩

end EthLib.Consensus.Models.Network
