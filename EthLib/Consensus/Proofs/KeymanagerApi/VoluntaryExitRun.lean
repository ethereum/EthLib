module

public import EthLib.Consensus.Proofs.KeymanagerApi.VoluntaryExit
public import EthLib.Consensus.Proofs.Transition.ChainRoots
import EthLib.Consensus.Proofs.Transition.ForkVersions
import EthLib.Consensus.Proofs.Transition.PqDepositDivergences
import EthLib.Consensus.Proofs.Transition.RequestKeys
import EthLib.Consensus.Proofs.Transition.ValidatorKeys

/-!
# Proofs: signed voluntary exits along a run and across the PQ upgrade

Along pre-PQ chain steps, each validator keeps its public key and genesis root.

So an exit signed from Deneb on verifies in every later pre-PQ state with no registry premise.

From PQ on, every registry key is in request form, so no BLS signature verifies and no exit signs.
-/

public section

namespace EthLib.Consensus.KeymanagerApi

open EthLib EthLib.Base EthLib.Consensus EthLib.Cryptography.Bls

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
theorem verify_eq_false_of_pq {g z : ForkedBeaconState preset}
    -- The state `g` is a genesis state.
    (genesis : Genesis config checks g)
    -- The state `z` is reached from `g` along a run.
    (run : Run config checks g z)
    -- The fork of `z` is PQ or later.
    (pq : .pq ≤ z.fork)
    {index : ValidatorIndex} {validator : Validator}
    -- The registry of `z` holds `validator` at `index`.
    (found : getValidator z.state index = .ok validator)
    (msg : ByteArray) (sig : BLSSignature) :
    -- No BLS signature verifies under that validator's key.
    Signatures.verify validator.pubkey msg sig = false := by
  obtain ⟨inside, read⟩ := Array.getElem?_eq_some_iff.mp (getValidator_eq_ok_iff.mp found)
  have member : validator ∈ z.state.validators.data := read ▸ Array.getElem_mem inside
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
  unfold signVoluntaryExit at call
  cases hk : keys.localKey? pubkey with
  | none => rw [hk] at call; cases call
  | some key =>
    rw [hk] at call
    dsimp only at call
    cases hi : validatorIndexOfPubkey z.state pubkey with
    | error _ => rw [hi] at call; cases call
    | ok index =>
      obtain ⟨member, same⟩ := pubkey_of_localKey? hk
      obtain ⟨validator, read, holds⟩ := getValidator_of_validatorIndexOfPubkey hi
      obtain ⟨inside, at_⟩ := Array.getElem?_eq_some_iff.mp (getValidator_eq_ok_iff.mp read)
      have fits := reachable_keysOfFork run genesis validator (at_ ▸ Array.getElem_mem inside)
      have form : validator.pubkey = requestPubkey validator.xmssPubkey := by
        simpa only [Validator.KeysAt, pq, ↓reduceIte] using fits
      -- The validator key is a request key, whereas the local key is a compressed G1 point.
      have compressed : (requestPubkey validator.xmssPubkey).bytes =
          G1.compress (G1.mul G1.generator key.secretKey.val) := by
        rw [← form, holds, ← same, keyed key member]
        rfl
      have legacy := isLegacyPubkey_compress (G1.mul G1.generator key.secretKey.val)
      rw [← compressed, isLegacyPubkey_requestPubkey] at legacy
      exact Bool.false_ne_true legacy

/-- From Deneb, an exit signed in a state verifies in every later pre-PQ state along the run. -/
theorem verify_of_signVoluntaryExit_of_run_lt_pq {x y : ForkedBeaconState preset}
    -- A run leads from `x` to the later state `y`.
    (tail : Run config checks x y)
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
      -- produces the signing root of the exit under that domain,
      computeSigningRoot signed.message domain = .ok root ∧
      -- and verifies the signature under the validator's key.
      Signatures.verify validator.pubkey (bytesOfVector root) signed.signature = true :=
  verify_of_signVoluntaryExit_of_dencun_le keyed call deneb y.state
    (Nat.le_trans deneb (fork_le_of_chainSteps tail.chainSteps))
    (genesisValidatorsRoot_chainSteps tail.chainSteps)
    (registry_of_chainSteps tail.chainSteps (.inl beforePq) signed.message.validatorIndex)

end EthLib.Consensus.KeymanagerApi
