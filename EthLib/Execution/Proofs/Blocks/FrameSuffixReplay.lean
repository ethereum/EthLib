module

public import EthLib.Execution.Proofs.Blocks.Transition
public import EthLib.Execution.Proofs.Transactions.Settlement

/-!
# Proofs: frame transactions on raised block gas counters

Raise each gas counter before a successful run of frame transactions by a fixed amount.

The run still succeeds exactly when each reservation fits the raised counters before it.

Each output is then the old one with its counters raised by the same amount.

[EIP-8141][eip-8141] specifies the reservations, and the blob limits of the fork bound the blob gas.

[eip-8141]: https://github.com/ethereum/EIPs/blob/4ac9c0fd0002975c199cfdecc49f9c025d036bd6/EIPS/eip-8141.md#block-level-gas-accounting
-/

@[expose] public section

namespace EthLib.Execution.Blocks

open EthLib.Base
open EthLib.Execution.Evm
open EthLib.Execution.Fees.BlobBaseFee
open EthLib.Execution.FrameTransactions
open EthLib.Execution.State
open EthLib.Execution.Transactions

/-- A successful frame transaction runs on counters raised by `delta` when its reservations fit.

Its output is then the old one, with its counters raised by `delta`. -/
theorem applyFrameTransaction_gas_add
    {fork : Fork} {env : BlockEnvironment fork} {index : Nat}
    {before after : BodyOutput fork} {tx : FrameTransaction} {overrides : BodyOverrides}
    (h : applyFrameTransaction (N := Except BlockError) env index before tx overrides = .ok after)
    {included : FrameIncluded fork}
    (hincluded :
      checkFrameInclusion env.chainId env before.gas (.ofBlock before.block) tx = .ok included)
    {delta : BlockGas}
    (hcapacity : checkGasCapacity env (before.gas.add delta)
      (frameReservations included.validation tx).1 (frameReservations included.validation tx).2
      (calculateTotalBlobGas (.frame tx)) = .ok ()) :
    applyFrameTransaction (N := Except BlockError) env index
        { before with gas := before.gas.add delta } tx overrides =
      .ok { after with gas := after.gas.add delta } := by
  obtain ⟨found, out, hfound, hout, hjoin, _⟩ := applyFrameTransaction_eq_ok h
  -- The inclusion of the run is the given one.
  have heq := Except.ok.inj (hfound.symm.trans hincluded)
  subst found
  have hnew := checkFrameInclusion_of_checkGasCapacity hincluded hcapacity
  -- Raising the counters leaves the block as it is, so only the counters differ.
  change checkFrameInclusion env.chainId env ({ before with gas := before.gas.add delta } :
    BodyOutput fork).gas (.ofBlock ({ before with gas := before.gas.add delta } :
      BodyOutput fork).block) tx = .ok included at hnew
  rw [applyFrameTransaction_unfold] at h ⊢
  simp only [hincluded, hout, hjoin, Except.mapError, bind, Except.bind, pure, Except.pure] at h
  simp only [hnew, hout, hjoin, Except.mapError, bind, Except.bind, pure, Except.pure]
  rw [← Except.ok.inj h]
  -- The transaction adds the same gas, so the raise carries over to its output.
  simp only [BlockGas.add_right_comm]

/-- A successful frame transaction runs on raised counters exactly when its reservations fit them.

The subtraction stops at 0, so a counter above its limit still admits a reservation of 0. -/
theorem applyFrameTransaction_gas_add_iff
    {fork : Fork} {env : BlockEnvironment fork} {index : Nat}
    {before after : BodyOutput fork} {tx : FrameTransaction} {overrides : BodyOverrides}
    (h : applyFrameTransaction (N := Except BlockError) env index before tx overrides = .ok after)
    {included : FrameIncluded fork}
    (hincluded :
      checkFrameInclusion env.chainId env before.gas (.ofBlock before.block) tx = .ok included)
    (delta : BlockGas) :
    (∃ raised, applyFrameTransaction (N := Except BlockError) env index
        { before with gas := before.gas.add delta } tx overrides = .ok raised) ↔
      (frameReservations included.validation tx).1 ≤
        env.gasLimit - (before.gas.add delta).execution ∧
      (frameReservations included.validation tx).2 ≤
        env.gasLimit - (before.gas.add delta).state ∧
      calculateTotalBlobGas (.frame tx) ≤ maxBlobGasPerBlock env - (before.gas.add delta).blob := by
  constructor
  · rintro ⟨raised, hraised⟩
    obtain ⟨newIncluded, _, hnew, _, _, _, _, _, _, _⟩ := applyFrameTransaction_eq_ok hraised
    have oldValid := (checkFrameInclusion_ok hincluded).1
    obtain ⟨newValid, fits⟩ := checkFrameInclusion_ok hnew
    -- The validation does not read the counters, so both runs reserve the same gas.
    have same := Except.ok.inj (oldValid.symm.trans newValid)
    simpa only [same] using fits
  · intro hfits
    exact ⟨_, applyFrameTransaction_gas_add h hincluded (checkGasCapacity_ok_iff.mpr hfits)⟩

/-- A successful run of frame transactions runs on raised counters just when its reservations fit.

Each output is then the old one, with its counters raised by `delta`. -/
theorem scanlM_frameTransactions_gas_add_iff
    {fork : Fork} {env : BlockEnvironment fork} {overrides : BodyOverrides}
    (txs : List (Nat × FrameTransaction)) {before : BodyOutput fork}
    {trace : List (BodyOutput fork)}
    (h : txs.scanlM (fun prior indexed => applyFrameTransaction (N := Except BlockError)
      env indexed.1 prior indexed.2 overrides) before = .ok trace)
    (delta : BlockGas) :
    ∀ raisedTrace : List (BodyOutput fork),
    txs.scanlM (fun prior indexed => applyFrameTransaction (N := Except BlockError)
      env indexed.1 prior indexed.2 overrides) { before with gas := before.gas.add delta } =
        .ok raisedTrace ↔
      raisedTrace = (trace.map fun out => { out with gas := out.gas.add delta }) ∧
      -- Each transaction pairs with the output before it, since the trace starts with the first.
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
    intro raisedTrace
    simp only [List.scanlM_nil, pure, Except.pure] at h
    cases h
    simp only [List.scanlM_nil, pure, Except.pure, Except.ok.injEq, List.map_cons,
      List.map_nil, List.zip_nil_right, List.not_mem_nil, false_implies, implies_true, and_true]
    exact eq_comm
  | cons indexed tail ih =>
    intro raisedTrace
    rw [List.scanlM_cons] at h
    obtain ⟨mid, hstep, h⟩ := bind_ok_iff.mp h
    obtain ⟨suffix, hsuffix, h⟩ := bind_ok_iff.mp h
    cases h
    obtain ⟨included, _, hincluded, _⟩ := applyFrameTransaction_eq_ok hstep
    have hvalid := (checkFrameInclusion_ok hincluded).1
    have hfirst := applyFrameTransaction_gas_add_iff hstep hincluded delta
    have hrest := ih hsuffix
    constructor
    · intro hraised
      rw [List.scanlM_cons] at hraised
      obtain ⟨midRaised, hraisedStep, hraised⟩ := bind_ok_iff.mp hraised
      -- The first transaction runs on the raised counters, so its reservations fit them.
      have hfits := hfirst.mp ⟨midRaised, hraisedStep⟩
      have hstepEq := applyFrameTransaction_gas_add hstep hincluded
        (checkGasCapacity_ok_iff.mpr hfits)
      -- Its output is the old one raised by `delta`, so the rest follows by induction.
      have hm := Except.ok.inj (hraisedStep.symm.trans hstepEq)
      subst midRaised
      obtain ⟨raisedSuffix, hs, hraised⟩ := bind_ok_iff.mp hraised
      obtain ⟨eqTail, htail⟩ := (hrest raisedSuffix).mp hs
      refine ⟨(Except.ok.inj hraised).symm.trans ?_, ?_⟩
      · simp only [eqTail, List.map_cons]
      · intro pair hmem
        simp only [List.zip_cons_cons, List.mem_cons] at hmem
        rcases hmem with rfl | hmem
        · exact ⟨included.validation, hvalid, hfits⟩
        · exact htail pair hmem
    · rintro ⟨rfl, hfits⟩
      obtain ⟨validation, hv, hcapacity⟩ := hfits (before, indexed) (by simp)
      -- The validation is unique, so the given reservations are those of the run.
      have eqv := Except.ok.inj (hv.symm.trans hvalid)
      subst validation
      have hstepEq := applyFrameTransaction_gas_add hstep hincluded
        (checkGasCapacity_ok_iff.mpr hcapacity)
      have htail := (hrest _).mpr ⟨rfl, fun pair hp => hfits pair (List.mem_cons_of_mem _ hp)⟩
      rw [List.scanlM_cons]
      exact bind_ok_iff.mpr ⟨_, hstepEq, bind_ok_iff.mpr ⟨_, htail, rfl⟩⟩

/-- A run in the monad of errors starts its trace with its first value. -/
private theorem scanlM_ok_head {α β ε : Type} {f : α → β → Except ε α} {init : α}
    {xs : List β} {trace : List α} (h : xs.scanlM f init = .ok trace) :
    ∃ rest, trace = init :: rest := by
  cases xs with
  | nil =>
    simp only [List.scanlM_nil, pure, Except.pure, Except.ok.injEq] at h
    exact ⟨[], h.symm⟩
  | cons x xs =>
    rw [List.scanlM_cons] at h
    obtain ⟨_, -, h⟩ := bind_ok_iff.mp h
    obtain ⟨_, -, h⟩ := bind_ok_iff.mp h
    cases h
    exact ⟨_, rfl⟩

/-- A block body runs frame transactions one by one, ending at the last output of their trace. -/
theorem foldlM_frameTransactions_eq_scanlM {fork : Fork} {env : BlockEnvironment fork}
    {overrides : BodyOverrides} (txs : List (Nat × FrameTransaction)) (before : BodyOutput fork) :
    (txs.map fun indexed => (Transaction.frame indexed.2, indexed.1)).foldlM
        (fun before (tx, index) => applyBodyTransaction env index before tx overrides) before =
      (txs.scanlM (fun prior indexed => applyFrameTransaction (N := Except BlockError)
        env indexed.1 prior indexed.2 overrides) before).map
        fun trace => trace.getLast?.getD before := by
  induction txs generalizing before with
  | nil => simp [List.scanlM_nil, pure, Except.pure, Except.map]
  | cons indexed tail ih =>
    rw [List.map_cons, List.foldlM_cons, List.scanlM_cons]
    -- A body runs a frame transaction by the rules of frame transactions.
    change applyFrameTransaction (N := Except BlockError) env indexed.1 before indexed.2
      overrides >>= _ = _
    cases hstep : applyFrameTransaction (N := Except BlockError) env indexed.1 before indexed.2
      overrides with
    | error e => rfl
    | ok mid =>
      simp only [bind, Except.bind]
      rw [ih mid]
      cases hsuffix : tail.scanlM (fun prior indexed => applyFrameTransaction
        (N := Except BlockError) env indexed.1 prior indexed.2 overrides) mid with
      | error e => rfl
      | ok suffix =>
        -- The trace of the rest starts with the output of the first transaction.
        obtain ⟨rest, rfl⟩ := scanlM_ok_head hsuffix
        simp [Except.map, pure, Except.pure, List.getLast?_cons]

end EthLib.Execution.Blocks
