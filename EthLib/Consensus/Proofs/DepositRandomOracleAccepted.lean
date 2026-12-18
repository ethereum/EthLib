module

public import EthLib.Consensus.Proofs.DepositRandomOracle
public import EthLib.Consensus.Transition.Operations
import EthLib.Consensus.Proofs.Transition.Operations

/-!
# Proofs: two deposits that one state accepts win the deposit experiment

Two deposits with different data that one state accepts give a win, with SHA-256 as the node hash.

The win reads the deposit index and the deposit root of that state.

It holds at every preset and every fork before Heze.
-/

@[expose] public section

namespace EthLib.Consensus

open Base

/-- Two deposits with different data that one state accepts give a win, with SHA-256. -/
theorem depositWins_of_processDeposit
    -- It holds for every preset, fork, configuration and choice of signature checks.
    {preset : Preset} {fork : Fork} {config : Config}
    {checks : SignatureChecks}
    -- The fork is before Heze.
    {before : fork < .hegota}
    -- A state, the two states after the deposits, and the two deposits.
    {state firstAfter secondAfter : BeaconState preset fork} {first second : Deposit}
    -- The state accepts the first deposit.
    (firstAccepted : processDeposit config checks before state first = .ok firstAfter)
    -- The same state, not the one after the first deposit, accepts the second deposit.
    (secondAccepted : processDeposit config checks before state second = .ok secondAfter)
    -- The two deposits have different data.
    (differ : first.data ≠ second.data) :
    -- The deposit experiment, run with SHA-256 as the node hash, counts a win.
    DepositWins (extractDeposits (m := Id) Cryptography.Hash.Sha256.hash
      -- The claim reads the deposit index and the deposit root of the state.
      { index := (state.eth1DepositIndex before).toNat
        root := (state.eth1Data before).depositRoot
        first
        second }).run :=
  depositWins_sha256_iff.mpr ⟨differ, (processDeposit_ok firstAccepted).1,
    (processDeposit_ok secondAccepted).1⟩

end EthLib.Consensus
