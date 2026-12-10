module

public import Batteries.Data.List.Basic
public import EthLib.Execution.Proofs.Blocks.Transition
public import EthLib.Execution.Proofs.Transactions.FrameInclusion

/-!
# Proofs: replaying a suffix of frame transactions

A successful frame suffix replays exactly when every reservation fits at its shifted prefix.

[EIP-8141][eip-8141] specifies the block gas capacity check.

[eip-8141]: https://github.com/ethereum/EIPs/blob/8f98797088b5383c6ed99727c44322bf453a813d/EIPS/eip-8141.md#block-level-gas-accounting
-/

@[expose] public section

namespace EthLib.Execution.Blocks

open EthLib.Base
open EthLib.Execution.Evm
open EthLib.Execution.Fees.BlobBaseFee
open EthLib.Execution.FrameTransactions
open EthLib.Execution.State
open EthLib.Execution.Transactions

private theorem checkFrameInclusion_replay
    {fork : Fork} {chainId : UInt64} {env : BlockEnvironment fork}
    {used replacement : BlockGas} {state : TransactionState} {tx : FrameTransaction}
    {included : FrameIncluded fork}
    (h : checkFrameInclusion chainId env used state tx = .ok included)
    (hcapacity : checkGasCapacity env replacement (frameReservations included.validation tx).1
      (frameReservations included.validation tx).2 (calculateTotalBlobGas (.frame tx)) = .ok ()) :
    checkFrameInclusion chainId env replacement state tx = .ok included := by
  unfold checkFrameInclusion at h ⊢
  by_cases hf : Fork.hegota ≤ fork
  · simp only [hf, ↓reduceDIte] at h ⊢
    obtain ⟨validation, hv, h⟩ := bind_ok_iff.mp h
    obtain ⟨unitResult, _, h⟩ := bind_ok_iff.mp h
    cases unitResult
    obtain ⟨fees, hfee, h⟩ := bind_ok_iff.mp h
    obtain ⟨checked, hchecked, h⟩ := bind_ok_iff.mp h
    cases h
    exact bind_ok_iff.mpr ⟨validation, hv,
      bind_ok_iff.mpr ⟨(), hcapacity,
        bind_ok_iff.mpr ⟨fees, hfee, bind_ok_iff.mpr ⟨checked, hchecked, rfl⟩⟩⟩⟩
  · simp only [hf, ↓reduceDIte] at h
    cases h

private theorem blockGas_add_middle (a b c : BlockGas) :
    (a.add b).add c = (a.add c).add b := by
  cases a
  cases b
  cases c
  simp [BlockGas.add, Nat.add_right_comm]

private theorem applyFrameTransaction_shiftGas
    {fork : Fork} {env : BlockEnvironment fork} {index : Nat}
    {before after : BodyOutput fork} {tx : FrameTransaction} {overrides : BodyOverrides}
    (h : applyFrameTransaction (N := Except BlockError) env index before tx overrides = .ok after)
    {included : FrameIncluded fork}
    (hi : checkFrameInclusion env.chainId env before.gas (.ofBlock before.block) tx = .ok included)
    {delta : BlockGas}
    (hc : checkGasCapacity env (before.gas.add delta) (frameReservations included.validation tx).1
      (frameReservations included.validation tx).2 (calculateTotalBlobGas (.frame tx)) = .ok ()) :
    applyFrameTransaction (N := Except BlockError) env index
        { before with gas := before.gas.add delta } tx overrides =
      .ok { after with gas := after.gas.add delta } := by
  obtain ⟨inc, out, hi', hout, hjoin, _⟩ := applyFrameTransaction_eq_ok h
  have heq := Except.ok.inj (hi'.symm.trans hi)
  subst inc
  have hnew := checkFrameInclusion_replay hi hc
  change checkFrameInclusion env.chainId env ({ before with gas := before.gas.add delta } :
    BodyOutput fork).gas (.ofBlock ({ before with gas := before.gas.add delta } :
      BodyOutput fork).block) tx = .ok included at hnew
  rw [applyFrameTransaction_unfold] at h ⊢
  simp only [hi, hout, hjoin, Except.mapError, bind, Except.bind, pure, Except.pure] at h
  simp only [hnew, hout, hjoin, Except.mapError, bind, Except.bind, pure, Except.pure]
  rw [← Except.ok.inj h]
  simp only [blockGas_add_middle]

/-- A frame transaction can run with shifted counters exactly when its reservation fits. -/
theorem applyFrameTransaction_shiftGas_iff
    {fork : Fork} {env : BlockEnvironment fork} {index : Nat}
    {before after : BodyOutput fork} {tx : FrameTransaction} {overrides : BodyOverrides}
    (h : applyFrameTransaction (N := Except BlockError) env index before tx overrides = .ok after)
    {included : FrameIncluded fork}
    (hi : checkFrameInclusion env.chainId env before.gas (.ofBlock before.block) tx = .ok included)
    (delta : BlockGas) :
    (∃ shifted, applyFrameTransaction (N := Except BlockError) env index
        { before with gas := before.gas.add delta } tx overrides = .ok shifted) ↔
      (frameReservations included.validation tx).1 ≤
        env.gasLimit - (before.gas.add delta).execution ∧
      (frameReservations included.validation tx).2 ≤
        env.gasLimit - (before.gas.add delta).state ∧
      calculateTotalBlobGas (.frame tx) ≤ maxBlobGasPerBlock env - (before.gas.add delta).blob := by
  constructor
  · rintro ⟨shifted, hs⟩
    obtain ⟨newIncluded, _, hnew, _, _, _, _, _, _, _⟩ := applyFrameTransaction_eq_ok hs
    have oldValid := (checkFrameInclusion_ok hi).1
    obtain ⟨newValid, fits⟩ := checkFrameInclusion_ok hnew
    have same := Except.ok.inj (oldValid.symm.trans newValid)
    simpa only [same] using fits
  · intro hc
    exact ⟨_, applyFrameTransaction_shiftGas h hi (checkGasCapacity_ok_iff.mpr hc)⟩

/-- A successful suffix can run with shifted counters exactly when its reservations fit.

Every intermediate output then has the same counter offset. -/
theorem scanlM_frameTransactions_shiftGas_iff
    {fork : Fork} {env : BlockEnvironment fork} {overrides : BodyOverrides}
    (txs : List (Nat × FrameTransaction)) {before : BodyOutput fork}
    {trace : List (BodyOutput fork)}
    (h : txs.scanlM (fun prior indexed => applyFrameTransaction (N := Except BlockError)
      env indexed.1 prior indexed.2 overrides) before = .ok trace)
    (delta : BlockGas) :
    ∀ shiftedTrace : List (BodyOutput fork),
    txs.scanlM (fun prior indexed => applyFrameTransaction (N := Except BlockError)
      env indexed.1 prior indexed.2 overrides) { before with gas := before.gas.add delta } =
        .ok shiftedTrace ↔
      shiftedTrace = (trace.map fun out => { out with gas := out.gas.add delta }) ∧
      ∀ pair ∈ trace.zip txs, ∃ validation,
        checkFrameTransaction fork env.chainId pair.2.2 = .ok validation ∧
        (frameReservations validation pair.2.2).1 ≤
          env.gasLimit - (pair.1.gas.add delta).execution ∧
        (frameReservations validation pair.2.2).2 ≤
          env.gasLimit - (pair.1.gas.add delta).state ∧
        calculateTotalBlobGas (.frame pair.2.2) ≤
          maxBlobGasPerBlock env - (pair.1.gas.add delta).blob := by
  induction txs generalizing before trace with
  | nil =>
    intro shiftedTrace
    simp only [List.scanlM_nil, pure, Except.pure] at h
    cases h
    simp only [List.scanlM_nil, pure, Except.pure, Except.ok.injEq, List.map_cons,
      List.map_nil, List.zip_nil_right, List.not_mem_nil, false_implies, implies_true, and_true]
    exact eq_comm
  | cons indexed tail ih =>
    intro shiftedTrace
    rw [List.scanlM_cons] at h
    obtain ⟨mid, hstep, h⟩ := bind_ok_iff.mp h
    obtain ⟨suffix, hsuffix, h⟩ := bind_ok_iff.mp h
    cases h
    obtain ⟨included, _, hi, _⟩ := applyFrameTransaction_eq_ok hstep
    have hvalid := (checkFrameInclusion_ok hi).1
    have hinexact := applyFrameTransaction_shiftGas_iff hstep hi delta
    have hrest := ih hsuffix
    constructor
    · intro hshift
      rw [List.scanlM_cons] at hshift
      obtain ⟨midShift, hshiftStep, hshift⟩ := bind_ok_iff.mp hshift
      have hcap := hinexact.mp ⟨midShift, hshiftStep⟩
      have hstepEq := applyFrameTransaction_shiftGas hstep hi
        (checkGasCapacity_ok_iff.mpr hcap)
      have hm := Except.ok.inj (hshiftStep.symm.trans hstepEq)
      subst midShift
      obtain ⟨shiftedSuffix, hs, hshift⟩ := bind_ok_iff.mp hshift
      obtain ⟨eqTail, htail⟩ := (hrest shiftedSuffix).mp hs
      refine ⟨(Except.ok.inj hshift).symm.trans ?_, ?_⟩
      · simp only [eqTail, List.map_cons]
      · intro pair hmem
        simp only [List.zip_cons_cons, List.mem_cons] at hmem
        rcases hmem with rfl | hmem
        · exact ⟨included.validation, hvalid, hcap⟩
        · exact htail pair hmem
    · rintro ⟨rfl, hshift⟩
      obtain ⟨validation, hv, hcap⟩ := hshift (before, indexed) (by simp)
      have eqv := Except.ok.inj (hv.symm.trans hvalid)
      subst validation
      have hstepEq := applyFrameTransaction_shiftGas hstep hi
        (checkGasCapacity_ok_iff.mpr hcap)
      have htail := (hrest _).mpr ⟨rfl, fun pair hp => hshift pair (List.mem_cons_of_mem _ hp)⟩
      rw [List.scanlM_cons]
      exact bind_ok_iff.mpr ⟨_, hstepEq, bind_ok_iff.mpr ⟨_, htail, rfl⟩⟩

end EthLib.Execution.Blocks
