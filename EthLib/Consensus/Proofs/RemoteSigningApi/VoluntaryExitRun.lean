module

public import EthLib.Consensus.Proofs.RemoteSigningApi.SigningRoot
public import EthLib.Consensus.Proofs.Transition.OnForkSchedule
import EthLib.Consensus.Proofs.Transition.ForkVersions

/-!
# Proofs: the signing root of a voluntary exit agrees between states of runs

To choose the version of an exit, the signer reads the fork info of the request.

The chain reads the state that checks the exit, and both apply [EIP-7044] from Deneb on.

Take runs from one launched genesis of deposits, with the forks in order.

For compatible forks, the signer computes the root that the checker uses.

[EIP-7044]: https://eips.ethereum.org/EIPS/eip-7044#specification
-/

@[expose] public section

namespace EthLib.Consensus.RemoteSigningApi

open Base Serialization.Ssz

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-- For compatible forks, a signer computes the exit root that another state of a run checks.

Both runs start from one genesis of deposits, after its upgrades, and the forks start in order.

This covers the signing root alone, and none of the other checks of an exit. -/
theorem voluntaryExitDomain_of_requestSigningRoot_of_runs
    -- The consensus forks of the config start in the order of the timeline.
    (ordered : config.ForkEpochsOrdered)
    {g launched signer checker : ForkedBeaconState preset}
    -- The state `g` is a genesis state built from deposits.
    (genesis : Genesis config checks g)
    -- The upgrades due at the slot of genesis take it to `launched`.
    (upgraded : processUpgrades config checks g = .ok launched)
    -- A run leads from `launched` to `signer`.
    (toSigner : Run config checks launched signer)
    -- A run leads from `launched` to `checker`, perhaps on another branch.
    (toChecker : Run config checks launched checker)
    {signing : Signing} {body : VoluntaryExit} {root : Root}
    -- The request carries the fork info of `signer`.
    (forked : signing.forkInfo = .ofState signer.state)
    -- The two states are at one fork.
    (compatible : signer.fork = checker.fork ∨
      -- Or both are from Deneb on.
      (.dencun ≤ signer.fork ∧ .dencun ≤ checker.fork) ∨
      -- Or both are from Capella on, and the exit is for an epoch from Capella on.
      (.shapella ≤ signer.fork ∧ .shapella ≤ checker.fork ∧
        config.CAPELLA_FORK_EPOCH ≤ body.epoch))
    -- The request for the exit has the signing root `root`.
    (rooted : requestSigningRoot (preset := preset) config (.voluntaryExit signing body) =
      .ok root) :
    -- The exit domain of `checker` at the epoch of the exit is some `domain`.
    ∃ domain, voluntaryExitDomain config checker.state body.epoch = .ok domain ∧
      -- The signing root of the exit under that domain is `root`.
      computeSigningRoot body domain = .ok root := by
  -- Both runs keep the genesis validators root of their common start.
  have chain : signing.forkInfo.genesisValidatorsRoot = checker.state.genesisValidatorsRoot := by
    rw [forked]
    exact (genesisValidatorsRoot_chainSteps toSigner.chainSteps).trans
      (genesisValidatorsRoot_chainSteps toChecker.chainSteps).symm
  refine voluntaryExitDomain_of_requestSigningRoot chain ?_ rooted
  -- The signer applies the Deneb rule exactly when its state is from Deneb on.
  rw [forked, exitForkVersion_ofState
    (toSigner.activationEpoch_le_forkEpoch_iff ordered genesis upgraded (fork := .dencun) rfl)]
  obtain ⟨_, _, _, _, initialized⟩ := genesis
  -- From Capella on, a state gives an exit for an epoch from Capella on the Capella version.
  have fromCapella : ∀ {x : ForkedBeaconState preset}, Run config checks launched x →
      .shapella ≤ x.fork → config.CAPELLA_FORK_EPOCH ≤ body.epoch →
      (if .dencun ≤ x.fork then config.CAPELLA_FORK_VERSION
        else x.state.forkVersions.versionAt body.epoch) = config.CAPELLA_FORK_VERSION := by
    intro x run capella started
    split
    · rfl
    rename_i early
    -- Before Deneb, the fork is Capella, and its version holds from its first epoch on.
    have atCapella : x.fork = .shapella :=
      Fork.ctorIdx_injective (Nat.le_antisymm (Nat.le_of_lt_succ (Nat.lt_of_not_le early)) capella)
    have version := currentVersion_of_launched_chainSteps initialized upgraded run.chainSteps
    have recorded := activationEpoch_of_launched_chainSteps initialized upgraded run.chainSteps
    have epoch : x.state.forkVersions.epoch = config.CAPELLA_FORK_EPOCH :=
      Option.some.inj (recorded.symm.trans (congrArg config.activationEpoch atCapella))
    rw [ForkVersions.versionAt, epoch, ite_eq_right (UInt64.not_lt.mpr started), version,
      atCapella]
    rfl
  rcases compatible with same | ⟨signerDeneb, checkerDeneb⟩ | ⟨signerLate, checkerLate, started⟩
  · -- At one fork, the two states hold the same versions.
    rw [forkVersions_eq_of_fork_of_launched initialized upgraded toSigner.chainSteps
      toChecker.chainSteps same, same]
  · rw [ite_eq_left signerDeneb, ite_eq_left checkerDeneb]
  · rw [fromCapella toSigner signerLate started, fromCapella toChecker checkerLate started]

end EthLib.Consensus.RemoteSigningApi
