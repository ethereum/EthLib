module

public import EthLib.Consensus.Proofs.KeymanagerApi.VoluntaryExit
public import EthLib.Consensus.Proofs.Transition.Trace
import EthLib.Consensus.Proofs.Transition.ChainRoots
import EthLib.Consensus.Proofs.Transition.ForkVersions
import EthLib.Consensus.Proofs.Transition.PqDepositDivergences
import EthLib.Consensus.Proofs.Transition.ValidatorKeys

/-!
# Proofs: signed voluntary exits along a run and across the PQ upgrade

From Deneb an exit that a client with matching keys signs verifies along a run before PQ.

Its domain is fixed by [EIP-7044].

From PQ no BLS signature verifies under a validator key, so a client signs no exit.

[EIP-7044]: https://eips.ethereum.org/EIPS/eip-7044#specification
-/

public section

namespace EthLib.Consensus.KeymanagerApi

open Base Cryptography.Bls

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-- Along chain steps that do not cross into PQ, the validator at an index keeps its public key. -/
private theorem getValidator_pubkey_of_chainSteps {x y : ForkedBeaconState preset}
    (steps : Relation.ReflTransGen (ChainStep config checks) x y)
    (within : PqUncrossed x.fork y.fork) (index : ValidatorIndex) :
    ∀ validator, getValidator x.state index = .ok validator →
      ∃ validator', getValidator y.state index = .ok validator' ∧
        validator'.pubkey = validator.pubkey := by
  intro validator found
  obtain ⟨current, read, key⟩ := validators_getElem?_of_validatorKeys_prefix
    (validatorKeys_prefix_and_distinct_of_chainSteps steps within).1
    (getValidator_eq_ok_iff.mp found)
  exact ⟨current, getValidator_eq_ok_iff.mpr read, key⟩

/-- From PQ on, no BLS signature verifies under a validator key of a state reached from genesis.

EthLib keeps the 48-byte key field from PQ as the request form of the leanXMSS key.

That encoding fails BLS key validation. -/
theorem verify_pubkey_eq_false_of_pq {g z : ForkedBeaconState preset}
    -- The state `g` is a genesis state.
    (genesis : Genesis config checks g)
    -- The state `z` is reached from `g` along a run.
    (run : Run config checks g z)
    -- The fork of `z` is PQ or later.
    (pq : .pq ≤ z.fork)
    {validator : Validator}
    -- The registry of `z` holds `validator`.
    (member : validator ∈ z.state.validators.data)
    (msg : ByteArray) (sig : BLSSignature) :
    -- No BLS signature verifies under that validator's key.
    Signatures.verify validator.pubkey msg sig = false := by
  have fits := reachable_keysOfFork run genesis validator member
  have form : validator.pubkey = requestPubkey validator.xmssPubkey := by
    simpa only [Validator.KeysAt, pq, ↓reduceIte] using fits
  rw [form]
  exact verify_requestPubkey _ msg sig

/-- From PQ on, a client with matching keys signs no voluntary exit in a state reached from genesis.

A signed exit would verify under the key of its validator, and from PQ no BLS signature does. -/
theorem signVoluntaryExit_ne_ok_of_pq {g z : ForkedBeaconState preset}
    -- The state `g` is a genesis state.
    (genesis : Genesis config checks g)
    -- The state `z` is reached from `g` along a run.
    (run : Run config checks g z)
    -- The fork of `z` is PQ or later.
    (pq : .pq ≤ z.fork)
    {keys : KeyState}
    -- Each local key of the client has the public key of its secret key.
    (keyed : keys.Keyed)
    (pubkey : BLSPubkey) (epoch : Option Epoch) (signed : SignedVoluntaryExit) :
    -- The voluntary exit signing call does not succeed.
    signVoluntaryExit config z.state keys pubkey epoch ≠ .ok signed := by
  intro call
  obtain ⟨validator, _, _, found, _, _, verifies⟩ := verify_of_signVoluntaryExit keyed call
  rw [verify_pubkey_eq_false_of_pq genesis run pq (mem_of_getValidator found)] at verifies
  exact Bool.false_ne_true verifies

/-- From Deneb, an exit that a client with matching keys signs verifies along a run before PQ. -/
theorem verify_of_signVoluntaryExit_of_run_lt_pq {x y : ForkedBeaconState preset}
    -- A run leads from `x` to the later state `y`.
    (run : Run config checks x y)
    -- The fork of `x` is Deneb or later.
    (deneb : .dencun ≤ x.fork)
    -- The fork of `y` is before PQ.
    (beforePq : y.fork < .pq)
    {keys : KeyState}
    -- Each local key of the client has the public key of its secret key.
    (keyed : keys.Keyed)
    {pubkey : BLSPubkey} {epoch : Option Epoch} {signed : SignedVoluntaryExit}
    -- The client signs the exit `signed` for `pubkey` in `x`.
    (call : signVoluntaryExit config x.state keys pubkey epoch = .ok signed) :
    -- The state `y` holds a validator at the index of the exit.
    ∃ validator domain root, getValidator y.state signed.message.validatorIndex = .ok validator ∧
      -- The state `y` gives the domain of a voluntary exit at the epoch of the exit.
      voluntaryExitDomain config y.state signed.message.epoch = .ok domain ∧
      -- The exit and that domain have a signing root.
      computeSigningRoot signed.message domain = .ok root ∧
      -- The signature verifies against that root under the key of the validator.
      Signatures.verify validator.pubkey (bytesOfVector root) signed.signature = true :=
  verify_of_signVoluntaryExit_of_dencun_le keyed call deneb y.state
    (Nat.le_trans deneb (fork_le_of_chainSteps run.chainSteps))
    (genesisValidatorsRoot_chainSteps run.chainSteps)
    (getValidator_pubkey_of_chainSteps run.chainSteps (.of_lt_pq beforePq)
      signed.message.validatorIndex)

end EthLib.Consensus.KeymanagerApi
