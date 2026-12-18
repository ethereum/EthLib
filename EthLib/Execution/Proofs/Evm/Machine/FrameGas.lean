module

public import EthLib.Execution.Evm.Machine.FrameGas

/-!
# Proofs: `FrameGasMeter` pool isolation and conservation

Characterizes gas conservation, state-gas pool isolation, and baseline tracking.
-/

@[expose] public section

namespace EthLib.Execution.Evm

private theorem list_foldlM_charge_exact :
    ∀ (qs : List Nat) (m0 m1 : FrameGasMeter),
      qs.foldlM (fun (m : FrameGasMeter) q => GasMeter.charge m q) m0 = .ok m1 →
      m1.gasLeft + qs.sum = m0.gasLeft ∧ m1.pool = m0.pool ∧
        m1.baseline = m0.baseline ∧ qs.sum ≤ m0.gasLeft := by
  intro qs
  induction qs with
  | nil =>
      intro m0 m1 h
      simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at h
      subst h
      exact ⟨by simp, rfl, rfl, Nat.zero_le _⟩
  | cons q qs ih =>
      intro m0 m1 h
      simp only [List.foldlM_cons, bind, Except.bind] at h
      cases hq : (GasMeter.charge m0 q : Except EvmError FrameGasMeter) with
      | error e => rw [hq] at h; cases h
      | ok mid =>
          rw [hq] at h
          dsimp only at h
          obtain ⟨hg, hp, hb, hle⟩ := ih mid m1 h
          simp only [GasMeter.charge] at hq
          split at hq
          · cases hq
          · simp only [Except.ok.injEq] at hq
            subst hq
            dsimp only at hg hp hb hle
            simp only [List.sum_cons]
            omega

private theorem list_foldlM_charge_error_iff :
    ∀ (qs : List Nat) (m0 : FrameGasMeter),
      (∃ e, qs.foldlM (fun (m : FrameGasMeter) q => GasMeter.charge m q) m0 = .error e) ↔
        m0.gasLeft < qs.sum := by
  intro qs
  induction qs with
  | nil =>
      intro m0
      simp only [List.foldlM_nil, pure, Except.pure, List.sum_nil]
      constructor
      · rintro ⟨e, h⟩; cases h
      · intro h; omega
  | cons q qs ih =>
      intro m0
      simp only [List.foldlM_cons, bind, Except.bind, List.sum_cons]
      by_cases hlt : m0.gasLeft < q
      · have hq : (GasMeter.charge m0 q : Except EvmError FrameGasMeter) = .error .outOfGas := by
          simp only [GasMeter.charge, hlt, ↓reduceIte]
        rw [hq]
        constructor
        · intro _; omega
        · intro _; exact ⟨.outOfGas, rfl⟩
      · have hq : (GasMeter.charge m0 q : Except EvmError FrameGasMeter) =
            .ok { m0 with gasLeft := m0.gasLeft - q } := by
          simp only [GasMeter.charge, hlt, ↓reduceIte]
        rw [hq]
        dsimp only
        have ih' := ih { m0 with gasLeft := m0.gasLeft - q }
        dsimp only at ih'
        rw [ih']
        constructor <;> intro <;> omega

private theorem list_foldlM_chargeState_exact :
    ∀ (ss : List Nat) (m0 m1 : FrameGasMeter),
      ss.foldlM (fun (m : FrameGasMeter) s => GasMeter.chargeState m s) m0 = .ok m1 →
      m1.pool + ss.sum = m0.pool ∧ m1.gasLeft = m0.gasLeft ∧
        m1.baseline = m0.baseline ∧ ss.sum ≤ m0.pool ∧
        GasMeter.stateGasUsed m1 = GasMeter.stateGasUsed m0 + (ss.sum : Int) := by
  intro ss
  induction ss with
  | nil =>
      intro m0 m1 h
      simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at h
      subst h
      exact ⟨by simp, rfl, rfl, Nat.zero_le _, by simp⟩
  | cons s ss ih =>
      intro m0 m1 h
      simp only [List.foldlM_cons, bind, Except.bind] at h
      cases hs : (GasMeter.chargeState m0 s : Except EvmError FrameGasMeter) with
      | error e => rw [hs] at h; cases h
      | ok mid =>
          rw [hs] at h
          dsimp only at h
          obtain ⟨hp, hg, hb, hle, hsu⟩ := ih mid m1 h
          simp only [GasMeter.chargeState, FrameGasMeter.chargeState] at hs
          split at hs
          · cases hs
          · simp only [Except.ok.injEq] at hs
            subst hs
            simp only [GasMeter.stateGasUsed] at hsu ⊢
            dsimp only at hp hg hb hle hsu
            simp only [List.sum_cons]
            have hmod : ((m0.pool - s : Nat) : Int) = (m0.pool : Int) - (s : Int) := by omega
            omega

private theorem list_foldlM_chargeState_error_iff :
    ∀ (ss : List Nat) (m0 : FrameGasMeter),
      (∃ e, ss.foldlM (fun (m : FrameGasMeter) s => GasMeter.chargeState m s) m0 = .error e) ↔
        m0.pool < ss.sum := by
  intro ss
  induction ss with
  | nil =>
      intro m0
      simp only [List.foldlM_nil, pure, Except.pure, List.sum_nil]
      constructor
      · rintro ⟨e, h⟩; cases h
      · intro h; omega
  | cons s ss ih =>
      intro m0
      simp only [List.foldlM_cons, bind, Except.bind, List.sum_cons]
      by_cases hlt : m0.pool < s
      · have hs : (GasMeter.chargeState m0 s : Except EvmError FrameGasMeter) =
            .error .outOfGas := by
          simp only [GasMeter.chargeState, FrameGasMeter.chargeState, hlt, ↓reduceIte]
        rw [hs]
        constructor
        · intro _; omega
        · intro _; exact ⟨.outOfGas, rfl⟩
      · have hs : (GasMeter.chargeState m0 s : Except EvmError FrameGasMeter) =
            .ok { m0 with pool := m0.pool - s } := by
          simp only [GasMeter.chargeState, FrameGasMeter.chargeState, hlt, ↓reduceIte]
        rw [hs]
        dsimp only
        have ih' := ih { m0 with pool := m0.pool - s }
        dsimp only at ih'
        rw [ih']
        constructor <;> intro <;> omega

private theorem list_foldl_refill_exact :
    -- Refilling adds to the state-gas pool without changing execution gas or baseline.
    ∀ (rs : List Nat) (m0 : FrameGasMeter),
      (rs.foldl (fun (m : FrameGasMeter) r => GasMeter.refill m r) m0).pool = m0.pool + rs.sum ∧
      (rs.foldl (fun (m : FrameGasMeter) r => GasMeter.refill m r) m0).gasLeft = m0.gasLeft ∧
      (rs.foldl (fun (m : FrameGasMeter) r => GasMeter.refill m r) m0).baseline = m0.baseline ∧
      GasMeter.stateGasUsed
          (rs.foldl (fun (m : FrameGasMeter) r => GasMeter.refill m r) m0) + (rs.sum : Int) =
        GasMeter.stateGasUsed m0 := by
  intro rs
  induction rs with
  | nil =>
      intro m0
      simp
  | cons r rs ih =>
      intro m0
      simp only [List.foldl_cons, List.sum_cons]
      have ih' := ih (GasMeter.refill m0 r)
      simp only [GasMeter.refill, GasMeter.stateGasUsed] at ih' ⊢
      omega

/-- Conservation, rollback/commit, child isolation, and pool separation of `FrameGasMeter`. -/
theorem frameGasMeter_conservation_and_isolation :
    -- Sequential execution charges, state charges, and refills conserve gas and pool.
    (∀ (qs ss rs : List Nat) (m0 m1 m2 : FrameGasMeter),
      (qs.foldlM (fun (m : FrameGasMeter) q => GasMeter.charge m q) m0 = .ok m1 →
        m1.gasLeft + qs.sum = m0.gasLeft ∧ m1.pool = m0.pool ∧ m1.baseline = m0.baseline) ∧
      ((∃ e, qs.foldlM (fun (m : FrameGasMeter) q => GasMeter.charge m q) m0 = .error e) ↔
        m0.gasLeft < qs.sum) ∧
      (ss.foldlM (fun (m : FrameGasMeter) s => GasMeter.chargeState m s) m0 = .ok m2 →
        m2.pool + ss.sum = m0.pool ∧ m2.gasLeft = m0.gasLeft ∧ m2.baseline = m0.baseline ∧
        GasMeter.stateGasUsed m2 = GasMeter.stateGasUsed m0 + (ss.sum : Int)) ∧
      ((∃ e, ss.foldlM (fun (m : FrameGasMeter) s => GasMeter.chargeState m s) m0 = .error e) ↔
        m0.pool < ss.sum) ∧
      (rs.foldl (fun (m : FrameGasMeter) r => GasMeter.refill m r) m0).pool = m0.pool + rs.sum ∧
      GasMeter.stateGasUsed
          (rs.foldl (fun (m : FrameGasMeter) r => GasMeter.refill m r) m0) + (rs.sum : Int) =
        GasMeter.stateGasUsed m0) ∧
    (∀ (ss : List Nat) (m0 m1 : FrameGasMeter),
      ss.foldlM (fun (m : FrameGasMeter) s => GasMeter.chargeState m s) m0 = .ok m1 →
      (GasMeter.rollback m1).pool = m0.baseline ∧
      (GasMeter.rollback m1).gasLeft = m1.gasLeft ∧
      GasMeter.stateGasUsed (GasMeter.rollback m1) = 0 ∧
      (GasMeter.exhaust m1).pool = m0.baseline ∧
      (GasMeter.exhaust m1).gasLeft = 0 ∧
      GasMeter.stateGasUsed (GasMeter.exhaust m1) = 0 ∧
      (GasMeter.commit m1).pool = m1.pool ∧
      (GasMeter.commit m1).baseline = m1.pool ∧
      GasMeter.stateGasUsed (GasMeter.commit m1) = 0) ∧
    -- Child frames preserve parent execution gas and fold state gas according to revert status.
    (∀ (parent child1 child2 : FrameGasMeter) (cg : Nat)
        (childReverted : Bool) (cqs css crs : List Nat),
      cqs.foldlM (fun (m : FrameGasMeter) q => GasMeter.charge m q)
        (GasMeter.start cg parent.pool : FrameGasMeter) = .ok child1 →
      css.foldlM (fun (m : FrameGasMeter) s => GasMeter.chargeState m s) child1 = .ok child2 →
      let child3 := crs.foldl (fun (m : FrameGasMeter) r => GasMeter.refill m r) child2
      let handed := GasMeter.absorb (GasMeter.drain parent) child3 childReverted
      handed.gasLeft + cqs.sum = parent.gasLeft + cg ∧
      handed.pool + css.sum = parent.pool + crs.sum ∧
      GasMeter.stateGasUsed handed = GasMeter.stateGasUsed parent + GasMeter.stateGasUsed child3) ∧
    (∀ (m : FrameGasMeter) (amount : Nat),
      (m.pool < amount →
        GasMeter.chargeState m amount = .error .outOfGas ∧
        ∃ m' : FrameGasMeter,
          GasMeter.charge (GasMeter.start (amount + 1) m.pool : FrameGasMeter) amount = .ok m' ∧
          m'.gasLeft = 1 ∧ m'.pool = m.pool) ∧
      (m.gasLeft < amount →
        GasMeter.charge m amount = .error .outOfGas ∧
        ∃ m' : FrameGasMeter,
          GasMeter.chargeState
            (GasMeter.start m.gasLeft (amount + 1) : FrameGasMeter) amount = .ok m' ∧
          m'.pool = 1 ∧ m'.gasLeft = m.gasLeft)) := by
  refine ⟨fun qs ss rs m0 m1 m2 => ?_, fun ss m0 m1 h => ?_,
    fun parent child1 child2 cg childReverted cqs css crs hq hs => ?_, fun m amount => ?_⟩
  · refine ⟨fun hq => ?_, list_foldlM_charge_error_iff qs m0, fun hs => ?_,
      list_foldlM_chargeState_error_iff ss m0, (list_foldl_refill_exact rs m0).1,
      (list_foldl_refill_exact rs m0).2.2.2⟩
    · obtain ⟨hg, hp, hb, _⟩ := list_foldlM_charge_exact qs m0 m1 hq
      exact ⟨hg, hp, hb⟩
    · obtain ⟨hp, hg, hb, _, hsu⟩ := list_foldlM_chargeState_exact ss m0 m2 hs
      exact ⟨hp, hg, hb, hsu⟩
  · obtain ⟨_, _, hb, _, _⟩ := list_foldlM_chargeState_exact ss m0 m1 h
    simp only [GasMeter.rollback, GasMeter.exhaust, GasMeter.commit, GasMeter.stateGasUsed, hb,
      Int.sub_self, and_self]
  · dsimp only
    obtain ⟨hg1, hp1, hb1, _⟩ := list_foldlM_charge_exact cqs _ child1 hq
    obtain ⟨hp2, hg2, hb2, _, _⟩ := list_foldlM_chargeState_exact css child1 child2 hs
    have href := list_foldl_refill_exact crs child2
    simp only [GasMeter.start, GasMeter.drain, GasMeter.absorb, GasMeter.stateGasUsed] at *
    omega
  · refine ⟨fun hp => ⟨?_, ?_⟩, fun hg => ⟨?_, ?_⟩⟩
    · simp only [GasMeter.chargeState, FrameGasMeter.chargeState, hp, ↓reduceIte]
    · have hlt : ¬ (amount + 1 < amount) := by omega
      have hsub : amount + 1 - amount = 1 := by omega
      refine ⟨{ gasLeft := 1, pool := m.pool, baseline := m.pool }, ?_, rfl, rfl⟩
      simp only [GasMeter.charge, GasMeter.start, hlt, ↓reduceIte, hsub]
    · simp only [GasMeter.charge, hg, ↓reduceIte]
    · have hlt : ¬ (amount + 1 < amount) := by omega
      have hsub : amount + 1 - amount = 1 := by omega
      refine ⟨{ gasLeft := m.gasLeft, pool := 1, baseline := amount + 1 }, ?_, rfl, rfl⟩
      simp only [GasMeter.chargeState, FrameGasMeter.chargeState, GasMeter.start, hlt, ↓reduceIte,
        hsub]

end EthLib.Execution.Evm
