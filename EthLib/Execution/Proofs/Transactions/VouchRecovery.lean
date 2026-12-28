-- SPDX-License-Identifier: CC0-1.0 OR MIT OR Apache-2.0
module

public import EthLib.Execution.Proofs.Transactions.EcdsaDisabled
public import EthLib.Execution.Proofs.Transactions.VouchPrefix

/-!
# The surviving vouch at a reached ECRECOVER

When the [code check][check] rejects the signer, the [latest surviving write][vouch] decides.

[check]: https://github.com/ethereum/EIPs/blob/70b153fe0fa9a472de8debaaa8e1b0cf83fc1c12/EIPS/eip-8151.md#account-code-check
[vouch]: https://github.com/ethereum/EIPs/blob/70b153fe0fa9a472de8debaaa8e1b0cf83fc1c12/EIPS/eip-8565.md#ecrecover
-/

@[expose] public section

namespace EthLib.Execution.Transactions

open EthLib.Base Evm Evm.GasCosts FrameTransactions State
open Evm.Precompiles.Ecrecover

variable {fork : Fork} {block : BlockEnvironment fork} {env : FrameTxEnv}
  {price : Nat} {pc : Address → Option Address} {initial : TransactionState}
  {f result : Evm fork FrameGasMeter} {ws : List VouchWrite} {a : Address} {k : Bytes32}

/-- The selected message starts with the vouches at frame entry, even if it later fails. -/
theorem executeFrame_of_vouchSource_call
    {i : Nat} {frame : Frame} {run : FrameRun} {first : FirstFrame fork FrameGasMeter}
    -- The frame selects a message after its entry checks.
    (source : vouchSource block env price pc i frame run = .call first) :
    -- Preparation preserves all vouches.
    first.state.vouchStorage = run.state.vouchStorage ∧
    -- Execution runs that message before handling the returned frame.
    ∃ finish, executeFrame fork block env price pc i frame run =
      (processMessage fork first.message first.state first.substate first.meter first.held
        >>= finish) := by
  unfold vouchSource at source
  unfold executeFrame
  dsimp only at source ⊢
  generalize env.tx.resolveTarget frame = target at source ⊢
  generalize frameOrigin env frame = origin at source ⊢
  generalize hs : (if frame.value ≠ 0 then (run.state.recordAccountRead target).recordAccountRead
    origin else run.state.recordAccountRead target) = state at source ⊢
  -- Discard the routes that do not enter a message.
  rcases frameResult_cases source with ⟨-, bad⟩ | ⟨plain, source⟩
  · cases bad
  rw [ite_eq_right plain]
  rcases frameResult_cases source with ⟨-, bad⟩ | ⟨paid, source⟩
  · cases bad
  rw [ite_eq_right paid]
  rcases frameResult_cases source with ⟨-, bad⟩ | ⟨other, source⟩
  · cases bad
  rw [ite_eq_right other]
  rcases frameResult_cases source with ⟨-, bad⟩ | ⟨balance, source⟩
  · cases bad
  rw [ite_eq_right balance]
  rcases frameResult_cases source with ⟨-, bad⟩ | ⟨native, source⟩
  · split at bad <;> cases bad
  rw [ite_eq_right native]
  rcases frameResult_cases source with ⟨-, bad⟩ | ⟨keyed, source⟩
  · cases bad
  rw [ite_eq_right keyed]
  rcases frameResult_cases source with ⟨-, bad⟩ | ⟨set, source⟩
  · cases bad
  rw [ite_eq_right set]
  split at source
  · cases source
  rename_i start prepared
  cases source
  constructor
  · have same := framePrepare_rel (R := fun s t => t.vouchStorage = s.vouchStorage)
      (fun _ => rfl) (fun ab bc => bc.trans ab) (fun _ _ => rfl) prepared
    rw [same, ← hs]
    split <;> rfl
  · have prep : framePrepare fork block env price pc i frame { run with state } state =
        .ok first := prepared
    unfold framePrepare at prep
    rw [prep]
    exact ⟨_, rfl⟩

/-- The frame loop reaches a recovery call after these surviving writes, newest first.

The prefix ends at the call, even when a later return or batch failure will undo a write. -/
inductive ReachesRecovery (block : BlockEnvironment fork) (env : FrameTxEnv) (price : Nat)
    (pc : Address → Option Address) (initial : TransactionState)
    (f result : Evm fork FrameGasMeter) : List VouchWrite → Prop where
  | atFrame {fs rest : List Frame} {frame : Frame} {loop : FrameLoop}
      {live saved localWrites : List VouchWrite} {first : FirstFrame fork FrameGasMeter}
      (frames : env.tx.frames = fs ++ frame :: rest)
      (prior : VouchPrefix block env price pc initial fs loop live saved)
      (active : loop.skip = false)
      (allowed : ¬(frame.mode = .sender ∧ !loop.run.st.senderApproved))
      (source : vouchSource block env price pc fs.length frame loop.run.clearTransient =
        .call first)
      (path : VouchTrace (.call first.message first.state first.substate first.meter)
        (some f) result localWrites) :
      ReachesRecovery block env price pc initial f result (localWrites ++ live)

/-- Every slot at the call holds its latest surviving write, or its initial value. -/
theorem ReachesRecovery.getVouchStorage
    (reached : ReachesRecovery block env price pc initial f result ws) (a : Address) (k : Bytes32) :
    f.state.getVouchStorage a k = latestVouch a k (initial.getVouchStorage a k) ws := by
  cases reached with
  | atFrame _ prior _ _ source path =>
    rw [latestVouch_append, ← prior.getVouchStorage a k]
    have entry := (executeFrame_of_vouchSource_call source).1
    simpa only [Option.getD_some, BurnStart.state, TransactionState.getVouchStorage,
      entry, FrameRun.clearTransient] using path.getVouchStorage a k

/-- A new transaction inherits no vouches from the previous transaction. -/
theorem ReachesRecovery.getVouchStorage_next {previous : TransactionState}
    (reached : ReachesRecovery block env price pc previous.incorporateTxIntoBlock f result ws)
    (a : Address) (k : Bytes32) :
    f.state.getVouchStorage a k = latestVouch a k 0 ws := by
  rw [reached.getVouchStorage, TransactionState.getVouchStorage_incorporateTxIntoBlock]

/-- At a paid recovery whose code check rejects the signer, the last surviving write decides. -/
theorem ReachesRecovery.output {code : ByteArray}
    -- The frame loop reaches this call.
    (reached : ReachesRecovery block env price pc initial f result ws)
    -- The fork requires the account code check.
    (active : .hegota ≤ fork)
    -- The precompile recovers the signer from this input.
    (recovered : outputSigner (compute f.message.calldata) = some a)
    -- There is gas for recovery and the access to the signer and its code.
    (paid : ecrecoverGas fork + externalBaseCost fork (accessAddress f a).1 ≤ f.gas.gasLeft)
    -- The raw code is available.
    (raw : f.state.getCode (f.state.getAccount a).codeHash = .ok code)
    -- The signer has code.
    (nonempty : code.isEmpty = false)
    -- An EIP-7702 indicator would pass the check directly.
    (rejected : isValidDelegation code = false) :
    -- A clear or an unset slot gives empty output, otherwise the recovered address remains.
    let slot := vouchSlot f.message.calldata
    result.output = if latestVouch a slot (initial.getVouchStorage a slot) ws = 0
      then .empty else compute f.message.calldata := by
  have ran : runPrecompile fork 1 f = .ok (some result) := by
    cases reached with
    | atFrame _ _ _ _ _ path => exact path.runPrecompile
  dsimp only
  rw [← reached.getVouchStorage]
  split
  · rename_i clear
    exact output_runPrecompile_ecrecover_of_not_isEmpty_of_not_isValidDelegation_of_unvouched
      active recovered raw nonempty rejected clear ran
  · rename_i vouched
    -- Charge the base price before the account access.
    have base : ¬ f.gas.gasLeft < ecrecoverGas fork := by omega
    have pre : Precompiles.isPrecompile fork 1 = true := by cases fork <;> rfl
    let gas := { f.gas with gasLeft := f.gas.gasLeft - ecrecoverGas fork }
    have charge : GasMeter.charge f.gas (ecrecoverGas fork) = .ok gas := ite_eq_right base
    have success : Precompiles.run fork 1 f.message.calldata (GasMeter.gasLeft f.gas) =
        some (.ok (compute f.message.calldata)) := by
      change Precompiles.run fork 1 f.message.calldata f.gas.gasLeft = _
      simp [Precompiles.run, pre, ecrecover, base, Except.mapError]
    generalize compute f.message.calldata = bytes at recovered success ⊢
    unfold runPrecompile at ran
    rw [success] at ran
    have price : Precompiles.price fork 1 f.message.calldata = some (ecrecoverGas fork) := by
      simp [Precompiles.price, pre]
    simp only [price, Option.getD_some, charge, ge_iff_le, active, true_and, ↓reduceIte,
      recovered] at ran
    obtain ⟨checked, check, eq⟩ := map_ok_iff.mp ran
    have resultEq : checked = result := Option.some.inj eq
    rw [← resultEq]
    let before := { f with gas, output := bytes, running := false }
    change checkSignerCode a before = .ok checked at check
    change checked.output = before.output
    refine output_checkSignerCode_of_vouched (evm := before) (signer := a) vouched ?_ check
    -- The warm or cold access depends only on the substate, unchanged by recovery.
    have enough : ¬gas.gasLeft < externalBaseCost fork (accessAddress f a).1 := by
      dsimp only [gas]
      omega
    have access : (accessAddress
        { f with gas, output := bytes, running := false } a).1 =
        (accessAddress f a).1 := by unfold accessAddress; split <;> rfl
    unfold before
    rw [access]
    exact ⟨_, ite_eq_right enough⟩

end EthLib.Execution.Transactions
