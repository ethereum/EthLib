module

public import EthLib.Consensus.Proofs.DirectSafety.Safety
public import EthLib.Consensus.Proofs.Transition.ChainRoots
import EthLib.Consensus.Proofs.Containers.State

/-!
# Proofs: two runs share the state at the first slot of the earlier finalized epoch

Two runs from one state with the same block headers up to a slot are in one state there.

Otherwise SHA-256 collides in the roots of two of their states.

Without a conflict of finalized checkpoints, the two runs have the same blocks up to that slot.
-/

@[expose] public section

namespace EthLib.Consensus.DirectSafety

open EthLib EthLib.Base EthLib.Consensus EthLib.Serialization.Ssz

section

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-- The fork after the upgrades of a slot depends only on the fork before them and the slot. -/
private theorem processUpgrades_fork_eq {x y s t : ForkedBeaconState preset}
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

/-- A run ends at the slot and fork of its start, or of a slot step from a state it reaches. -/
private theorem last_slot_cases {g y : ForkedBeaconState preset} (run : Run config checks g y) :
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

/-- Two runs from one state that end at one slot end at one fork. -/
private theorem fork_eq_of_slot_eq {g : ForkedBeaconState preset} (n : Nat) :
    ∀ {x y : ForkedBeaconState preset}, Run config checks g x → Run config checks g y →
      x.state.slot.toNat = n → y.state.slot.toNat = n → x.fork = y.fork := by
  induction n with
  | zero =>
    intro x y one two xs ys
    have early : ∀ {x : ForkedBeaconState preset}, Run config checks g x →
        x.state.slot.toNat = 0 → x.fork = g.fork := by
      intro x run zero
      rcases last_slot_cases run with ⟨-, f⟩ | ⟨p, q, -, ok, s, -⟩
      · exact f
      · have := (headerSlot_of_advanceSlotAcross ok).2
        rw [s] at this
        omega
    exact (early one xs).trans (early two ys).symm
  | succ n ih =>
    intro x y one two xs ys
    rcases last_slot_cases one with ⟨s, f⟩ | ⟨p, q, ⟨toP⟩, ok, s, f⟩ <;>
      rcases last_slot_cases two with ⟨s', f'⟩ | ⟨p', q', ⟨toP'⟩, ok', s', f'⟩
    · exact f.trans f'.symm
    · have := toP'.slot_le
      have := (headerSlot_of_advanceSlotAcross ok').2
      rw [s'] at this
      rw [s] at xs
      omega
    · have := toP.slot_le
      have := (headerSlot_of_advanceSlotAcross ok).2
      rw [s] at this
      rw [s'] at ys
      omega
    · have a := (headerSlot_of_advanceSlotAcross ok).2
      have b := (headerSlot_of_advanceSlotAcross ok').2
      rw [s, xs] at a
      rw [s', ys] at b
      have pre := ih toP toP' (by omega) (by omega)
      obtain ⟨m, mOk, mUp⟩ := bind_ok_iff.mp ok
      obtain ⟨m', mOk', mUp'⟩ := bind_ok_iff.mp ok'
      have c : m.slot.toNat = _ := advanceSlot_slot mOk
      have d : m'.slot.toNat = _ := advanceSlot_slot mOk'
      rw [← f, ← f']
      exact processUpgrades_fork_eq (x := ⟨p.fork, m⟩) (y := ⟨p'.fork, m'⟩) pre
        (UInt64.toNat_inj.mp (by dsimp only; omega)) mUp mUp'

/-! ## The state at a slot, after its block -/

/-- A run splits at each slot it covers: the later part has no block up to that slot. -/
private theorem exists_split_at_slot {g a : ForkedBeaconState preset}
    (run : Run config checks g a) (k : Nat)
    (low : g.state.slot.toNat ≤ k) (high : k ≤ a.state.slot.toNat) :
    ∃ (z : ForkedBeaconState preset) (pre : Run config checks g z)
      (post : Run config checks z a), pre.append post = run ∧ z.state.slot.toNat = k ∧
        ∀ h ∈ post.headers, k < h.slot.toNat := by
  induction run with
  | nil => exact ⟨g, .nil, .nil, rfl, by omega, by simp [Run.headers]⟩
  | @snoc middle last pre step ih =>
    by_cases here : k = last.state.slot.toNat
    · exact ⟨last, .snoc pre step, .nil, rfl, here.symm, by simp [Run.headers]⟩
    have atMiddle := (Step.slot_le_and_header_slot_eq step).2
    cases step with
    | slot ok =>
      have := (headerSlot_of_advanceSlotAcross ok).2
      obtain ⟨z, one, two, whole, slot, later⟩ := ih (by omega)
      refine ⟨z, one, .snoc two (.slot ok), by rw [Run.append, whole], slot, ?_⟩
      simpa [Run.headers, Step.headers] using later
    | @block fork before after engine signed due ok =>
      obtain ⟨blockRun, same⟩ := applySignedBlock_steps ok
      have kept : after.slot = before.slot := by
        rw [same]
        exact processBlock_slot blockRun.processedOk
      dsimp only at here high ih atMiddle
      rw [kept] at here high
      obtain ⟨z, one, two, whole, slot, later⟩ := ih high
      refine ⟨z, one, .snoc two (.block engine signed due ok), by rw [Run.append, whole],
        slot, ?_⟩
      intro h member
      rcases List.mem_append.mp member with old | new
      · exact later h old
      · rw [atMiddle h new]
        omega

/-- A run has no block, or its last header names a state of the run followed only by empty slots. -/
private theorem lastHeader_cases {g z : ForkedBeaconState preset}
    -- The run starts at `g` and ends at `z`.
    (run : Run config checks g z) :
    -- Either no block ran and only empty slots advance `g` to `z`,
    (run.headers = [] ∧ ∃ n, advanceSlotsAcross config checks n g = .ok z) ∨
      -- or the last header `h` comes from the block that reached a state `u` of the run,
      ∃ (front : List BeaconBlockHeader) (h : BeaconBlockHeader) (u : ForkedBeaconState preset)
        (n : Nat), run.headers = front ++ [h] ∧ Nonempty (Run config checks g u) ∧
        u ∈ run.states ∧ u.state.slot = h.slot ∧
        -- whose root is the state root of `h`, and only empty slots advance `u` to `z`.
        SszType.hashTreeRoot u.state = .ok h.stateRoot ∧
        advanceSlotsAcross config checks n u = .ok z := by
  induction run with
  | nil => exact .inl ⟨rfl, 0, rfl⟩
  | snoc pre step ih =>
    cases step with
    | slot ok =>
      rcases ih with ⟨none, n, slots⟩ | ⟨front, h, u, n, split, one, member, at', root, slots⟩
      · exact .inl ⟨by simp [Run.headers, Step.headers, none], n + 1,
          advanceSlotsAcross_snoc slots ok⟩
      · exact .inr ⟨front, h, u, n + 1, by simp [Run.headers, Step.headers, split], one,
          by simp only [Run.states]; exact List.mem_append_left _ member, at', root,
          advanceSlotsAcross_snoc slots ok⟩
    | block engine signed due ok =>
      obtain ⟨blockRun, same⟩ := applySignedBlock_steps ok
      obtain ⟨body, bodyOk, -⟩ := latestBlockHeader_processBlock blockRun.processedOk
      have atSlot := (processBlock_parentRoot blockRun.processedOk).1
      have slotEq := processBlock_slot blockRun.processedOk
      refine .inr ⟨pre.headers, (⟨signed.message.slot,
        signed.message.proposerIndex, signed.message.parentRoot, signed.message.stateRoot,
        body⟩ : BeaconBlockHeader), _, 0, ?_, ⟨.snoc pre (.block engine signed due ok)⟩,
        Run.last_mem _, ?_, ?_, rfl⟩
      · simp only [Run.headers, Step.headers, blockHeader, bodyOk, Except.toOption]
        rfl
      · dsimp only
        rw [same]
        exact slotEq.trans atSlot.symm
      · dsimp only
        rw [same]
        exact blockRun.rootOk rfl

/-- The headers of a run up to a checkpoint slot are those of its part up to that slot. -/
private theorem checkpointPath_of_split {g z a : ForkedBeaconState preset}
    (pre : Run config checks g z) (post : Run config checks z a) (epoch : Epoch)
    (slot : z.state.slot.toNat = epoch.toNat * preset.SLOTS_PER_EPOCH.toNat)
    (later : ∀ h ∈ post.headers, epoch.toNat * preset.SLOTS_PER_EPOCH.toNat < h.slot.toNat) :
    (pre.append post).checkpointPath epoch = pre.headers := by
  unfold Run.checkpointPath
  rw [Run.headers_append, List.filter_append, List.filter_eq_self.mpr,
    List.filter_eq_nil_iff.mpr, List.append_nil]
  · intro h member
    have := later h member
    simp only [decide_eq_true_eq]
    omega
  · intro h member
    have := pre.header_slot_le h member
    simp only [decide_eq_true_eq]
    omega

/-- A state of a run is a state of the run extended by a tail. -/
private theorem mem_states_append {g z a s : ForkedBeaconState preset}
    (pre : Run config checks g z) (tail : Run config checks z a) (member : s ∈ pre.states) :
    s ∈ (pre.append tail).states := by
  induction tail with
  | nil => exact member
  | snoc tail step ih =>
    simp only [Run.append, Run.states]
    exact List.mem_append_left _ ih

variable [NeZero preset.BYTES_PER_LOGS_BLOOM.toNat] [NeZero preset.SYNC_COMMITTEE_SIZE.toNat]
  [NeZero preset.SLOTS_PER_HISTORICAL_ROOT.toNat] [NeZero preset.PTC_SIZE.toNat]
  [NeZero preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat]
  [NeZero preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat]
  [NeZero ((preset.MIN_SEED_LOOKAHEAD.toNat + 1) * preset.SLOTS_PER_EPOCH.toNat)]
  [NeZero (2 * preset.SLOTS_PER_EPOCH.toNat)]
  [NeZero ((preset.MIN_SEED_LOOKAHEAD.toNat + 2) * preset.SLOTS_PER_EPOCH.toNat)]

/-- Two runs from one state with the same block headers that end at one slot end in one state.

Otherwise SHA-256 collides in the roots of two states of one fork, one on each run. -/
theorem _root_.EthLib.Consensus.Run.last_eq_or_stateCollision_of_headers_eq
    {g y z : ForkedBeaconState preset}
    -- The first run ends at `y`.
    (one : Run config checks g y)
    -- The second run ends at `z`.
    (two : Run config checks g z)
    -- Both runs end at one slot.
    (slot : y.state.slot = z.state.slot)
    -- Both runs carry the same block headers.
    (same : one.headers = two.headers) :
    -- Either the last states are equal,
    y = z ∨
      -- or a state of each run, of one fork, with one root,
      ∃ (fork : Fork) (left right : BeaconState preset fork) (x w : Bytes),
        ⟨fork, left⟩ ∈ one.states ∧ ⟨fork, right⟩ ∈ two.states ∧
        SszType.hashTreeRoot left = SszType.hashTreeRoot right ∧
        -- where a search over the inputs of the binary hashes of the roots finds a collision.
        findMessageCollision
          (valueMessages (SszType.desc (BeaconState preset fork)) (SszType.toValue left))
          (valueMessages (SszType.desc (BeaconState preset fork)) (SszType.toValue right)) =
            some (x, w) := by
  have count : ∀ {n m : Nat} {u v : ForkedBeaconState preset},
      advanceSlotsAcross config checks n u = .ok y →
        advanceSlotsAcross config checks m v = .ok z → u.state.slot = v.state.slot → m = n := by
    intro n m u v slots slots' start
    have a := advanceSlotsAcross_slot n slots
    have b := advanceSlotsAcross_slot m slots'
    rw [slot, start] at a
    omega
  rcases lastHeader_cases one with ⟨none, n, slots⟩ | ⟨front, h, u, n, split, ⟨toU⟩, memberU,
    atU, rootU, slots⟩ <;>
  rcases lastHeader_cases two with ⟨none', m, slots'⟩ | ⟨front', h', v, m, split', ⟨toV⟩,
    memberV, atV, rootV, slots'⟩
  · obtain rfl := count slots slots' rfl
    exact .inl (Except.ok.inj (slots.symm.trans slots'))
  · rw [none, split'] at same
    simp at same
  · rw [none', split] at same
    simp at same
  · rw [split, split'] at same
    obtain ⟨-, last⟩ := List.append_inj' same rfl
    obtain rfl : h = h' := by simpa using last
    have sameSlot : u.state.slot = v.state.slot := atU.trans atV.symm
    have forks := fork_eq_of_slot_eq _ toU toV rfl (congrArg UInt64.toNat sameSlot).symm
    obtain ⟨uFork, u⟩ := u
    obtain ⟨vFork, v⟩ := v
    cases forks
    rcases SszType.hashTreeRoot_binding (SszType.sized_of_hashTreeRoot rootU)
        (SszType.sized_of_hashTreeRoot rootV) rootU rootV with
      equal | ⟨leftTree, rightTree, leftOk, rightOk, x, w, found, -⟩
    · subst equal
      obtain rfl := count slots slots' rfl
      exact .inl (Except.ok.inj (slots.symm.trans slots'))
    · refine .inr ⟨uFork, u, v, x, w, memberU, memberV, rootU.trans rootV.symm, ?_⟩
      rw [valueMessages_of_valueTree leftOk, valueMessages_of_valueTree rightOk]
      exact found

/-- Two runs pass through one state at the first slot of the earlier finalized epoch.

Otherwise the direct-safety bound or hash evidence holds, or SHA-256 collides in two state roots. -/
theorem accountable_safety_finalized_state {g x a b : ForkedBeaconState preset}
    -- A shared run from genesis `g` to `x`, and two tails from `x` to `a` and to `b`.
    (shared : Run config checks g x) (left : Run config checks x a) (right : Run config checks x b)
    -- The preset meets the conditions of the direct safety proof.
    (parameters : Parameters preset)
    -- The runs start at a genesis built from deposits.
    (genesis : Genesis config checks g)
    -- The left run keeps enough active stake to one epoch past the later finalized epoch.
    (enoughA : EnoughStake (shared.append left) b.state.finalizedCheckpoint.epoch.toNat)
    -- The right run keeps enough active stake to one epoch past the later finalized epoch.
    (enoughB : EnoughStake (shared.append right) b.state.finalizedCheckpoint.epoch.toNat)
    -- The finalized epoch of `a` is at most that of `b`.
    (ordered : a.state.finalizedCheckpoint.epoch ≤ b.state.finalizedCheckpoint.epoch) :
    -- Either both runs split at one state `z`, after the same block headers,
    (∃ (z : ForkedBeaconState preset) (toA : Run config checks g z) (restA : Run config checks z a)
        (toB : Run config checks g z) (restB : Run config checks z b),
      toA.append restA = shared.append left ∧ toB.append restB = shared.append right ∧
      toA.headers = toB.headers ∧
      -- at the first slot of the finalized epoch of `a`,
      z.state.slot.toNat =
        a.state.finalizedCheckpoint.epoch.toNat * preset.SLOTS_PER_EPOCH.toNat ∧
      -- with every later block of both runs after that slot,
      (∀ header ∈ restA.headers, z.state.slot.toNat < header.slot.toNat) ∧
      (∀ header ∈ restB.headers, z.state.slot.toNat < header.slot.toNat)) ∨
    -- or the direct-safety bound or hash evidence holds,
    AccountableOrHashEvidence shared left right b.state.finalizedCheckpoint.epoch.toNat ∨
    -- or a state of each run, of one fork, with one root,
    ∃ (fork : Fork) (one two : BeaconState preset fork) (first second : Bytes),
      ⟨fork, one⟩ ∈ (shared.append left).states ∧ ⟨fork, two⟩ ∈ (shared.append right).states ∧
      SszType.hashTreeRoot one = SszType.hashTreeRoot two ∧
      -- where a search over the inputs of the binary hashes of the roots finds a collision.
      findMessageCollision
        (valueMessages (SszType.desc (BeaconState preset fork)) (SszType.toValue one))
        (valueMessages (SszType.desc (BeaconState preset fork)) (SszType.toValue two)) =
          some (first, second) := by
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
    exists_split_at_slot (shared.append left) _ (by omega) highA
  obtain ⟨z, toB, restB, wholeB, slotB, laterB⟩ :=
    exists_split_at_slot (shared.append right) _ (by omega) highB
  rw [← wholeA, ← wholeB, checkpointPath_of_split toA restA _ slotA laterA,
    checkpointPath_of_split toB restB _ slotB laterB] at paths
  rcases Run.last_eq_or_stateCollision_of_headers_eq toA toB
      (UInt64.toNat_inj.mp (slotA.trans slotB.symm)) paths with
    equal | ⟨fork, one, two, first, second, memberA, memberB, sameRoot, found⟩
  · subst equal
    exact .inl ⟨y, toA, restA, toB, restB, wholeA, wholeB, paths, slotA, slotA ▸ laterA,
      slotA ▸ laterB⟩
  · refine .inr (.inr ⟨fork, one, two, first, second, ?_, ?_, sameRoot, found⟩)
    · rw [← wholeA]
      exact mem_states_append toA restA memberA
    · rw [← wholeB]
      exact mem_states_append toB restB memberB

end

end EthLib.Consensus.DirectSafety
