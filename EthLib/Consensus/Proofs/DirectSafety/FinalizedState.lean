module

public import EthLib.Consensus.Proofs.DirectSafety.Safety
public import EthLib.Serialization.Proofs.Ssz.Typed.Root
import EthLib.Consensus.Proofs.Containers.Block
import EthLib.Consensus.Proofs.Containers.State
import EthLib.Consensus.Proofs.Transition.ChainRoots
import EthLib.Consensus.Proofs.Transition.ForkBoundary
import EthLib.Consensus.Proofs.Transition.Slot

/-!
# Proofs: two chains that finalize share one finalized beacon state

Extends accountable safety from header-list conflict to equality of the finalized beacon state.
-/

@[expose] public section

namespace EthLib.Consensus.DirectSafety

open EthLib EthLib.Base EthLib.Consensus EthLib.Serialization.Ssz

section

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-- The fork after the upgrades of a slot depends only on the fork before them and the slot. -/
private theorem fork_processUpgrades {x y s t : ForkedBeaconState preset}
    (sameFork : x.fork = y.fork) (sameSlot : x.state.slot = y.state.slot)
    (one : processUpgrades config checks x = .ok s)
    (two : processUpgrades config checks y = .ok t) : s.fork = t.fork := by
  have sameDue : ∀ {x y : ForkedBeaconState preset}, x.fork = y.fork →
      x.state.slot = y.state.slot → upgradeDue config x = upgradeDue config y := by
    rintro ⟨f, x⟩ ⟨g, y⟩ same l
    cases same
    dsimp only at l
    simp only [upgradeDue, l]
  fun_induction processUpgrades config checks x generalizing s y with
  | case1 x due more =>
    obtain ⟨next, nextOk, rest⟩ := bind_ok_iff.mp one
    have dueY := (sameDue sameFork sameSlot).symm.trans due
    rw [processUpgrades] at two
    simp only [dueY, ↓reduceIte] at two
    obtain ⟨other, otherOk, last⟩ := bind_ok_iff.mp two
    have moved : next.val.fork = other.val.fork := by
      have middle := congrArg (fun f => (config.nextConsensusFork f).map Prod.fst) sameFork
      exact Option.some.inj ((upgradeNext_fork nextOk).symm.trans
        (middle.trans (upgradeNext_fork otherOk)))
    exact more next moved (((upgradeFrame_upgradeNext nextOk).slot.trans sameSlot).trans
      (upgradeFrame_upgradeNext otherOk).slot.symm) rest last
  | case2 x notDue =>
    have dueY := (sameDue sameFork sameSlot).symm.trans (by simpa using notDue)
    cases (processUpgrades_of_not_due (checks := checks) dueY).symm.trans two
    cases one
    exact sameFork

/-- The last slot of a run, if any. -/
private theorem last_slot {g y : ForkedBeaconState preset} (run : Run config checks g y) :
    (y.state.slot = g.state.slot ∧ y.fork = g.fork) ∨
      ∃ p q : ForkedBeaconState preset, Nonempty (Run config checks g p) ∧
        advanceSlotAcross config checks p = .ok q ∧ q.state.slot = y.state.slot ∧
        q.fork = y.fork := by
  induction run with
  | nil => exact .inl ⟨rfl, rfl⟩
  | snoc pre step ih =>
    cases step with
    | slot ok => exact .inr ⟨_, _, ⟨pre⟩, ok, rfl, rfl⟩
    | block engine signed due ok =>
      obtain ⟨blockRun, rfl⟩ := applySignedBlock_steps ok
      have slot := processBlock_slot blockRun.processedOk
      rcases ih with ⟨s, f⟩ | ⟨p, q, r, o, s, f⟩
      · exact .inl ⟨slot.trans s, f⟩
      · exact .inr ⟨p, q, r, o, s.trans slot.symm, f⟩

/-- One slot later. -/
private theorem slot_succ {p q : ForkedBeaconState preset}
    (ok : advanceSlotAcross config checks p = .ok q) :
    q.state.slot.toNat = p.state.slot.toNat + 1 := by
  obtain ⟨moved, movedOk, upgraded⟩ := bind_ok_iff.mp ok
  rw [processUpgrades_slot upgraded]
  exact advanceSlot_slot movedOk

/-- Two runs from one state that end at one slot end at one fork. -/
private theorem same_fork {g : ForkedBeaconState preset} (n : Nat) :
    ∀ {x y : ForkedBeaconState preset}, Run config checks g x → Run config checks g y →
      x.state.slot.toNat = n → y.state.slot.toNat = n → x.fork = y.fork := by
  induction n with
  | zero =>
    intro x y one two xs ys
    have early : ∀ {x : ForkedBeaconState preset}, Run config checks g x →
        x.state.slot.toNat = 0 → x.fork = g.fork := by
      intro x run zero
      rcases last_slot run with ⟨-, f⟩ | ⟨p, q, -, ok, s, -⟩
      · exact f
      · have := slot_succ ok
        rw [s] at this
        omega
    exact (early one xs).trans (early two ys).symm
  | succ n ih =>
    intro x y one two xs ys
    rcases last_slot one with ⟨s, f⟩ | ⟨p, q, ⟨toP⟩, ok, s, f⟩ <;>
      rcases last_slot two with ⟨s', f'⟩ | ⟨p', q', ⟨toP'⟩, ok', s', f'⟩
    · exact f.trans f'.symm
    · have := toP'.slot_le
      have := slot_succ ok'
      rw [s'] at this
      rw [s] at xs
      omega
    · have := toP.slot_le
      have := slot_succ ok
      rw [s] at this
      rw [s'] at ys
      omega
    · have a := slot_succ ok
      have b := slot_succ ok'
      rw [s, xs] at a
      rw [s', ys] at b
      have pre := ih toP toP' (by omega) (by omega)
      obtain ⟨m, mOk, mUp⟩ := bind_ok_iff.mp ok
      obtain ⟨m', mOk', mUp'⟩ := bind_ok_iff.mp ok'
      have c : m.slot.toNat = _ := advanceSlot_slot mOk
      have d : m'.slot.toNat = _ := advanceSlot_slot mOk'
      rw [← f, ← f']
      exact fork_processUpgrades (x := ⟨p.fork, m⟩) (y := ⟨p'.fork, m'⟩) pre
        (UInt64.toNat_inj.mp (by dsimp only; omega)) mUp mUp'

/-! ## The state at a slot, after its block -/

/-- One more slot after some slots is a run of one slot more. -/
private theorem advanceSlotsAcross_snoc :
    ∀ {n : Nat} {u s t : ForkedBeaconState preset},
      advanceSlotsAcross config checks n u = .ok s → advanceSlotAcross config checks s = .ok t →
        advanceSlotsAcross config checks (n + 1) u = .ok t
  | 0, u, s, t, begun, one => by
    simp only [advanceSlotsAcross, pure, Except.pure, Except.ok.injEq] at begun
    subst begun
    simp only [advanceSlotsAcross]
    exact bind_ok_iff.mpr ⟨t, one, rfl⟩
  | n + 1, u, s, t, begun, one => by
    rw [advanceSlotsAcross] at begun
    obtain ⟨m, first, rest⟩ := bind_ok_iff.mp begun
    rw [advanceSlotsAcross]
    exact bind_ok_iff.mpr ⟨m, first, advanceSlotsAcross_snoc rest one⟩

/-- A run splits at each slot it covers: the later part has no block up to that slot. -/
private theorem split_at {g a : ForkedBeaconState preset} (run : Run config checks g a) (k : Nat)
    (low : g.state.slot.toNat ≤ k) (high : k ≤ a.state.slot.toNat) :
    ∃ (z : ForkedBeaconState preset) (pre : Run config checks g z)
      (post : Run config checks z a), pre.append post = run ∧ z.state.slot.toNat = k ∧
        ∀ h ∈ post.headers, k < h.slot.toNat := by
  induction run with
  | nil => exact ⟨g, .nil, .nil, rfl, by omega, by simp [Run.headers]⟩
  | @snoc middle last pre step ih =>
    by_cases here : k = last.state.slot.toNat
    · exact ⟨last, .snoc pre step, .nil, rfl, here.symm, by simp [Run.headers]⟩
    cases step with
    | slot ok =>
      have := slot_succ ok
      obtain ⟨z, one, two, whole, slot, later⟩ := ih (by omega)
      refine ⟨z, one, .snoc two (.slot ok), by rw [Run.append, whole], slot, ?_⟩
      simpa [Run.headers, Step.headers] using later
    | @block fork before after engine signed due ok =>
      obtain ⟨blockRun, same⟩ := applySignedBlock_steps ok
      have kept : after.slot = before.slot := by
        rw [same]
        exact processBlock_slot blockRun.processedOk
      have atSlot := (processBlock_parentRoot blockRun.processedOk).1
      dsimp only at here high ih
      rw [kept] at here high
      obtain ⟨z, one, two, whole, slot, later⟩ := ih high
      refine ⟨z, one, .snoc two (.block engine signed due ok), by rw [Run.append, whole],
        slot, ?_⟩
      intro h member
      rcases List.mem_append.mp member with old | new
      · exact later h old
      · simp only [Step.headers, Option.mem_toList, blockHeader,
          Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at new
        obtain ⟨root, -, rfl⟩ := new
        dsimp only
        rw [atSlot]
        omega

/-- The last header of a run names the state after its block, and only empty slots follow. -/
private theorem last_block {g z : ForkedBeaconState preset}
    -- The run starts at `g` and ends at `z`.
    (run : Run config checks g z) :
    -- Either no block ran and only empty slots advance `g` to `z`,
    (run.headers = [] ∧ ∃ n, advanceSlotsAcross config checks n g = .ok z ∧
        g.state.slot.toNat + n = z.state.slot.toNat) ∨
      ∃ (front : List BeaconBlockHeader) (h : BeaconBlockHeader) (u : ForkedBeaconState preset)
        (n : Nat), run.headers = front ++ [h] ∧ Nonempty (Run config checks g u) ∧
        Nonempty (Run config checks u z) ∧ u.state.slot = h.slot ∧
        SszType.hashTreeRoot u.state = .ok h.stateRoot ∧
        advanceSlotsAcross config checks n u = .ok z ∧
        u.state.slot.toNat + n = z.state.slot.toNat := by
  induction run with
  | nil => exact .inl ⟨rfl, 0, rfl, rfl⟩
  | snoc pre step ih =>
    cases step with
    | slot ok =>
      have next := slot_succ ok
      rcases ih with ⟨none, n, slots, count⟩ | ⟨front, h, u, n, split, one, ⟨two⟩, at', root,
        slots, count⟩
      · exact .inl ⟨by simp [Run.headers, Step.headers, none], n + 1,
          advanceSlotsAcross_snoc slots ok, by omega⟩
      · exact .inr ⟨front, h, u, n + 1, by simp [Run.headers, Step.headers, split], one,
          ⟨.snoc two (.slot ok)⟩, at', root, advanceSlotsAcross_snoc slots ok, by omega⟩
    | block engine signed due ok =>
      obtain ⟨blockRun, same⟩ := applySignedBlock_steps ok
      obtain ⟨body, bodyOk, -⟩ := latestBlockHeader_processBlock blockRun.processedOk
      have atSlot := (processBlock_parentRoot blockRun.processedOk).1
      have slotEq := processBlock_slot blockRun.processedOk
      refine .inr ⟨pre.headers, (⟨signed.message.slot,
        signed.message.proposerIndex, signed.message.parentRoot, signed.message.stateRoot,
        body⟩ : BeaconBlockHeader), _, 0, ?_, ⟨.snoc pre (.block engine signed due ok)⟩, ⟨.nil⟩,
        ?_, ?_, rfl, rfl⟩
      · simp only [Run.headers, Step.headers, blockHeader, bodyOk, Except.toOption]
        rfl
      · dsimp only
        rw [same]
        exact slotEq.trans atSlot.symm
      · dsimp only
        rw [same]
        exact blockRun.rootOk rfl

/-- The blocks of a run up to a checkpoint are those of its part up to that slot. -/
private theorem path_of_split {g z a : ForkedBeaconState preset} (pre : Run config checks g z)
    (post : Run config checks z a) (epoch : Epoch)
    (slot : z.state.slot.toNat = epoch.toNat * preset.SLOTS_PER_EPOCH.toNat)
    (later : ∀ h ∈ post.headers, epoch.toNat * preset.SLOTS_PER_EPOCH.toNat < h.slot.toNat) :
    (pre.append post).checkpointPath epoch = pre.headers := by
  have whole : ∀ {b : ForkedBeaconState preset} (tail : Run config checks z b),
      (pre.append tail).headers = pre.headers ++ tail.headers := by
    intro b tail
    induction tail with
    | nil => simp [Run.append, Run.headers]
    | snoc tail step ih => simp only [Run.append, Run.headers, ih, List.append_assoc]
  have low : ∀ {y : ForkedBeaconState preset} (run : Run config checks g y),
      ∀ h ∈ run.headers, h.slot.toNat ≤ y.state.slot.toNat := by
    intro y run
    induction run with
    | nil => simp [Run.headers]
    | snoc run step ih =>
      intro h member
      rcases List.mem_append.mp member with old | new
      · exact Nat.le_trans (ih h old) (Run.slot_le (.snoc .nil step))
      · cases step with
        | slot ok => simp [Step.headers] at new
        | block engine signed due ok =>
          obtain ⟨blockRun, same⟩ := applySignedBlock_steps ok
          have atSlot := (processBlock_parentRoot blockRun.processedOk).1
          have slotEq := processBlock_slot blockRun.processedOk
          simp only [Step.headers, Option.mem_toList, blockHeader,
            Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq]
            at new
          obtain ⟨root, -, rfl⟩ := new
          dsimp only
          rw [atSlot, same]
          exact Nat.le_of_eq (congrArg UInt64.toNat slotEq).symm
  unfold Run.checkpointPath
  rw [whole, List.filter_append, List.filter_eq_self.mpr, List.filter_eq_nil_iff.mpr,
    List.append_nil]
  · intro h member
    have := later h member
    simp only [decide_eq_true_eq]
    omega
  · intro h member
    have := low pre h member
    simp only [decide_eq_true_eq]
    omega

variable [NeZero preset.BYTES_PER_LOGS_BLOOM.toNat] [NeZero preset.SYNC_COMMITTEE_SIZE.toNat]
  [NeZero preset.SLOTS_PER_HISTORICAL_ROOT.toNat] [NeZero preset.PTC_SIZE.toNat]
  [NeZero preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat]
  [NeZero preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat]
  [NeZero ((preset.MIN_SEED_LOOKAHEAD.toNat + 1) * preset.SLOTS_PER_EPOCH.toNat)]
  [NeZero (2 * preset.SLOTS_PER_EPOCH.toNat)]
  [NeZero ((preset.MIN_SEED_LOOKAHEAD.toNat + 2) * preset.SLOTS_PER_EPOCH.toNat)]

/-- Two states of one fork with one root are equal, or their hash inputs hold a collision. -/
private theorem state_binding {fork : Fork} {left right : BeaconState preset fork}
    {root : Root} (leftRoot : SszType.hashTreeRoot left = .ok root)
    (rightRoot : SszType.hashTreeRoot right = .ok root) :
    left = right ∨ ∃ x y,
      x ∈ valueMessages (SszType.desc (BeaconState preset fork)) (SszType.toValue left) ∧
      y ∈ valueMessages (SszType.desc (BeaconState preset fork)) (SszType.toValue right) ∧
      MessageCollision x y := by
  rcases hashTreeRoot_binding LawfulSszType.wellFormed (LawfulSszType.fits left)
      (LawfulSszType.fits right) (SszType.sized_of_hashTreeRoot leftRoot)
      (SszType.sized_of_hashTreeRoot rightRoot) (SszType.hashTreeRoot_ok_iff.mp leftRoot)
      (SszType.hashTreeRoot_ok_iff.mp rightRoot) with same | collision
  · have back := congrArg (SszType.ofValue (α := BeaconState preset fork)) same
    rw [LawfulSszType.ofValue_toValue, LawfulSszType.ofValue_toValue] at back
    exact .inl (Except.ok.inj back)
  · obtain ⟨leftTree, rightTree, leftOk, rightOk, x, y, -, xIn, yIn, collided⟩ := collision
    exact .inr ⟨x, y, by rwa [valueMessages_of_valueTree leftOk],
      by rwa [valueMessages_of_valueTree rightOk], collided⟩

/-- Two runs with the same blocks up to one slot are in one state there, or a hash collides. -/
private theorem same_state {g y z : ForkedBeaconState preset}
    -- The first run ends at `y`.
    (one : Run config checks g y)
    -- The second run ends at `z`.
    (two : Run config checks g z)
    -- Both runs end at the same slot.
    (slot : y.state.slot.toNat = z.state.slot.toNat)
    -- Both runs carry the same block headers.
    (same : one.headers = two.headers) :
    -- Either the end states are equal or two states yield a SHA-256 collision.
    y = z ∨ ∃ (fork : Fork) (left right : BeaconState preset fork) (x w : Bytes),
      Nonempty (Run config checks g ⟨fork, left⟩) ∧ Nonempty (Run config checks ⟨fork, left⟩ y) ∧
      Nonempty (Run config checks g ⟨fork, right⟩) ∧ Nonempty (Run config checks ⟨fork, right⟩ z) ∧
      x ∈ valueMessages (SszType.desc (BeaconState preset fork)) (SszType.toValue left) ∧
      w ∈ valueMessages (SszType.desc (BeaconState preset fork)) (SszType.toValue right) ∧
      MessageCollision x w := by
  rcases last_block one with ⟨none, n, slots, count⟩ | ⟨front, h, u, n, split, ⟨toU⟩, ⟨fromU⟩,
    atU, rootU, slots, count⟩ <;>
  rcases last_block two with ⟨none', m, slots', count'⟩ | ⟨front', h', v, m, split', ⟨toV⟩,
    ⟨fromV⟩, atV, rootV, slots', count'⟩
  · obtain rfl : m = n := by omega
    exact .inl (Except.ok.inj (slots.symm.trans slots'))
  · rw [none, split'] at same
    simp at same
  · rw [none', split] at same
    simp at same
  · rw [split, split'] at same
    obtain ⟨-, last⟩ := List.append_inj' same rfl
    obtain rfl : h = h' := by simpa using last
    have sameSlot : u.state.slot = v.state.slot := atU.trans atV.symm
    have forks := same_fork _ toU toV rfl (congrArg UInt64.toNat sameSlot).symm
    obtain ⟨uFork, u⟩ := u
    obtain ⟨vFork, v⟩ := v
    cases forks
    rcases state_binding rootU rootV with equal | ⟨x, w, xIn, wIn, collided⟩
    · subst equal
      obtain rfl : m = n := by
        dsimp only at count count'
        omega
      exact .inl (Except.ok.inj (slots.symm.trans slots'))
    · exact .inr ⟨uFork, u, v, x, w, ⟨toU⟩, ⟨fromU⟩, ⟨toV⟩, ⟨fromV⟩, xIn, wIn, collided⟩


/-- Two chains that finalize share one finalized beacon state, or exhibit safety or hash evidence.

Both chains pass through one beacon state at the first slot of the earlier finalized epoch. -/
theorem accountable_safety_finalized_state {g x a b : ForkedBeaconState preset}
    -- A shared run from genesis `g` to `x`, and two tails from `x` to `a` and to `b`.
    (shared : Run config checks g x) (left : Run config checks x a) (right : Run config checks x b)
    -- The preset meets the conditions of the direct safety proof.
    (parameters : Parameters preset)
    -- The runs start at a genesis built from deposits.
    (genesis : Genesis config checks g)
    -- The left run keeps active stake above 1.5 increments through the later finalized epoch.
    (enoughA : EnoughStake (shared.append left) b.state.finalizedCheckpoint.epoch.toNat)
    -- The right run keeps active stake above 1.5 increments through the later finalized epoch.
    (enoughB : EnoughStake (shared.append right) b.state.finalizedCheckpoint.epoch.toNat)
    -- The finalized epoch of `a` is at most that of `b`.
    (ordered : a.state.finalizedCheckpoint.epoch ≤ b.state.finalizedCheckpoint.epoch) :
    -- Either both chains pass through one beacon state at the first slot of the finalized epoch,
    (∃ (z : ForkedBeaconState preset) (toA : Run config checks g z) (restA : Run config checks z a)
        (toB : Run config checks g z) (restB : Run config checks z b),
      toA.append restA = shared.append left ∧ toB.append restB = shared.append right ∧
      z.state.slot.toNat =
        a.state.finalizedCheckpoint.epoch.toNat * preset.SLOTS_PER_EPOCH.toNat ∧
      (∀ header ∈ restA.headers, z.state.slot < header.slot) ∧
      (∀ header ∈ restB.headers, z.state.slot < header.slot)) ∨
    -- or the direct-safety bound or header hash evidence holds,
    AccountableOrHashEvidence shared left right b.state.finalizedCheckpoint.epoch.toNat ∨
    -- or two states on the two chains produce a SHA-256 collision witness.
    ∃ (fork : Fork) (one two : BeaconState preset fork) (first second : Bytes),
      Nonempty (Run config checks g ⟨fork, one⟩) ∧ Nonempty (Run config checks ⟨fork, one⟩ a) ∧
      Nonempty (Run config checks g ⟨fork, two⟩) ∧ Nonempty (Run config checks ⟨fork, two⟩ b) ∧
      first ∈ valueMessages (SszType.desc (BeaconState preset fork)) (SszType.toValue one) ∧
      second ∈ valueMessages (SszType.desc (BeaconState preset fork)) (SszType.toValue two) ∧
      MessageCollision first second := by
  by_cases conflict : Conflict (shared.append left) (shared.append right)
      a.state.finalizedCheckpoint b.state.finalizedCheckpoint
  · exact .inr (.inl (accountable_safety shared left right parameters genesis enoughA enoughB
      ordered conflict))
  have earliest : min a.state.finalizedCheckpoint.epoch b.state.finalizedCheckpoint.epoch =
      a.state.finalizedCheckpoint.epoch := by
    change (if _ then _ else _) = _
    rw [ite_eq_left ordered]
  have paths := not_not.mp conflict
  rw [earliest] at paths
  have holds := genesis.invariant
  have start : g.state.slot.toNat = 0 := by
    obtain ⟨_, _, _, _, initialized⟩ := genesis
    rw [(initializeBeaconStateFromEth1_checkpoints initialized).1]
    rfl
  have reached : ∀ {y : ForkedBeaconState preset}, Run config checks g y →
      y.state.finalizedCheckpoint.epoch.toNat * preset.SLOTS_PER_EPOCH.toNat ≤
        y.state.slot.toNat := by
    intro y run
    have inv := run.invariant holds
    have one := UInt64.le_iff_toNat_le.mp inv.ordered.1
    have two := UInt64.le_iff_toNat_le.mp inv.ordered.2
    have three := UInt64.le_iff_toNat_le.mp inv.settled
    have four := UInt64.le_iff_toNat_le.mp (getPreviousEpoch_le y.state)
    rw [getCurrentEpoch_toNat] at four
    exact Nat.le_trans (Nat.mul_le_mul_right _ (by omega)) (Nat.div_mul_le_self _ _)
  have highA := reached (shared.append left)
  have highB := Nat.le_trans (Nat.mul_le_mul_right preset.SLOTS_PER_EPOCH.toNat
    (UInt64.le_iff_toNat_le.mp ordered)) (reached (shared.append right))
  obtain ⟨y, toA, restA, wholeA, slotA, laterA⟩ :=
    split_at (shared.append left) _ (by omega) highA
  obtain ⟨z, toB, restB, wholeB, slotB, laterB⟩ :=
    split_at (shared.append right) _ (by omega) highB
  rw [← wholeA, ← wholeB, path_of_split toA restA _ slotA laterA,
    path_of_split toB restB _ slotB laterB] at paths
  rcases same_state toA toB (slotA.trans slotB.symm) paths with equal | broken
  · subst equal
    refine .inl ⟨y, toA, restA, toB, restB, wholeA, wholeB, slotA, ?_, ?_⟩
    · intro header member
      rw [UInt64.lt_iff_toNat_lt, slotA]
      exact laterA header member
    · intro header member
      rw [UInt64.lt_iff_toNat_lt, slotA]
      exact laterB header member
  · obtain ⟨fork, one, two, first, second, ⟨p⟩, ⟨q⟩, ⟨r⟩, ⟨s⟩, rest⟩ := broken
    exact .inr (.inr ⟨fork, one, two, first, second, ⟨p⟩, ⟨q.append restA⟩, ⟨r⟩,
      ⟨s.append restB⟩, rest⟩)

end

end EthLib.Consensus.DirectSafety
