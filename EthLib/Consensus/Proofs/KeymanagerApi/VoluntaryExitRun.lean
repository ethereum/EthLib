module

public import EthLib.Consensus.Proofs.KeymanagerApi.VoluntaryExit
public import EthLib.Consensus.Proofs.Transition.Trace
import EthLib.Consensus.Proofs.Transition.ChainRoots
import EthLib.Consensus.Proofs.Transition.ForkVersions
import EthLib.Consensus.Proofs.Transition.PqDepositDivergences
import EthLib.Consensus.Proofs.Transition.ValidatorKeys

/-!
# Proofs: signed voluntary exits along a run and across the PQ upgrade

Along pre-PQ chain steps, each validator keeps its public key and genesis root.

So an exit signed from Deneb on verifies in every later pre-PQ state with no registry premise.

From PQ on, each key of a registry reached from genesis is in request form.

So no BLS signature verifies under it, and a keyed client signs no exit.
-/

public section

namespace EthLib.Consensus.KeymanagerApi

open Base Cryptography.Bls

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-- Along chain steps that do not cross into PQ, the validator at an index keeps its public key. -/
private theorem registry_of_chainSteps {x y : ForkedBeaconState preset}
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

/-- From PQ on, no BLS signature verifies under the key of any validator reached from genesis. -/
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

/-- From PQ on, a keyed client signs no voluntary exit in any state reached from genesis. -/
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

/-- From Deneb, an exit signed in a state verifies in every later pre-PQ state along the run. -/
theorem verify_of_signVoluntaryExit_of_run_lt_pq {x y : ForkedBeaconState preset}
    -- A run leads from `x` to the later state `y`.
    (run : Run config checks x y)
    -- The fork of `x` is Deneb or later.
    (deneb : .dencun ≤ x.fork)
    -- The fork of `y` is still before PQ.
    (beforePq : y.fork < .pq)
    {keys : KeyState}
    -- Each local key of the client has the public key of its secret key.
    (keyed : keys.Keyed)
    {pubkey : BLSPubkey} {epoch : Option Epoch} {signed : SignedVoluntaryExit}
    -- The client signs the exit `signed` for `pubkey` in `x`.
    (call : signVoluntaryExit config x.state keys pubkey epoch = .ok signed) :
    -- The later state `y` holds the validator at the exit index,
    ∃ validator domain root, getValidator y.state signed.message.validatorIndex = .ok validator ∧
      -- gives the voluntary-exit domain at the exit epoch,
      voluntaryExitDomain config y.state signed.message.epoch = .ok domain ∧
      -- the exit and that domain have a signing root,
      computeSigningRoot signed.message domain = .ok root ∧
      -- and verifies the signature under the validator's key.
      Signatures.verify validator.pubkey (bytesOfVector root) signed.signature = true :=
  verify_of_signVoluntaryExit_of_dencun_le keyed call deneb y.state
    (Nat.le_trans deneb (fork_le_of_chainSteps run.chainSteps))
    (genesisValidatorsRoot_chainSteps run.chainSteps)
    (registry_of_chainSteps run.chainSteps (.of_lt_pq beforePq) signed.message.validatorIndex)

end EthLib.Consensus.KeymanagerApi
