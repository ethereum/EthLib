module

public import EthLib.Consensus.Proofs.Transition.ExitStep
public import EthLib.Consensus.Proofs.Transition.ValidatorStep

/-!
# Retired validators stay retired

A validator is retired when it is unslashed and its exit and withdrawable epochs have passed.

Each step keeps it unslashed and keeps both epochs.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Internal

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-- A run keeps the exit and withdrawal epochs of an unslashed retired validator. -/
theorem Run.retired_validator {x y : ForkedBeaconState preset}
    (run : Run config checks x y)
    (caps : CapOrder preset)
    (i : Nat) (v w : Validator) (before : x.state.validators.data[i]? = some v)
    (after : y.state.validators.data[i]? = some w) (exited : v.exitEpoch ≤ getCurrentEpoch x.state)
    (clean : v.slashed = false) (withdrawn : v.withdrawableEpoch ≤ getCurrentEpoch x.state) :
    w.slashed = false ∧ w.exitEpoch = v.exitEpoch ∧ w.withdrawableEpoch = v.withdrawableEpoch :=
  (run.exitStep caps).retired i v w before after exited clean withdrawn

/-- A block keeps the exit and withdrawal epochs of an unslashed retired validator. -/
theorem processBlock_retired_validator {f : Fork} {s t : BeaconState preset f}
    -- An engine and a block.
    {engine : ExecutionEngine preset f} {block : BeaconBlock preset f}
    -- The least activation balance is at most the largest effective balance of Electra.
    (order : preset.MIN_ACTIVATION_BALANCE ≤ preset.MAX_EFFECTIVE_BALANCE_ELECTRA)
    -- The block takes `s` to `t`.
    (ok : processBlock config checks engine s block = .ok t)
    -- The position `i` holds `v` before the block.
    (i : Nat) (v w : Validator) (before : s.validators.data[i]? = some v)
    -- The position `i` holds `w` after the block.
    (after : t.validators.data[i]? = some w)
    -- The exit epoch of `v` is at or before the current epoch.
    (exited : v.exitEpoch ≤ getCurrentEpoch s)
    -- The validator `v` is not slashed.
    (clean : v.slashed = false)
    -- The withdrawable epoch of `v` is at or before the current epoch.
    (withdrawn : v.withdrawableEpoch ≤ getCurrentEpoch s) :
    -- The validator `w` is not slashed.
    w.slashed = false ∧
      -- It keeps the exit epoch.
      w.exitEpoch = v.exitEpoch ∧
      -- It keeps the withdrawable epoch.
      w.withdrawableEpoch = v.withdrawableEpoch :=
  (CapStep.block order ok).1.retired i v w before after exited clean withdrawn

end EthLib.Consensus
