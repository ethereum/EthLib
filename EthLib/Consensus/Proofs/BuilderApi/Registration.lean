module

public import EthLib.Consensus.BuilderApi.Registration

/-!
# Proofs: a builder keeps a registration exactly when the five rules hold

A kept registration carries a valid signature.

The time kept for a key never goes back.

A validator that has activated and exited is refused.
-/

@[expose] public section

namespace EthLib.Consensus.BuilderApi

open Base Cryptography.Bls Serialization.Ssz

variable {preset : Preset} {fork : Fork}

/-- A registry finds the signed registration it has just kept for its key. -/
theorem Registry.find?_insert_self (registry : Registry) (signed : SignedValidatorRegistrationV1) :
    (registry.insert signed).find? signed.message.pubkey = some signed := by
  simp [Registry.insert, Registry.find?]

/-- A registration passes exactly when the five rules hold. -/
theorem processRegistration_ok_iff {config : Config} {checks : SignatureChecks}
    {state : BeaconState preset fork} {registry : Registry}
    {signed : SignedValidatorRegistrationV1} {now : UInt64} :
    -- The registration passes exactly when the rules below hold.
    processRegistration config checks state registry signed now = .ok () ↔
      -- The key of the registration names a validator of the state that is eligible.
      (∃ validator, validatorOfPubkey? state signed.message.pubkey = some validator ∧
        isEligibleForRegistration state validator = true) ∧
      -- The clock plus ten seconds fits in 64 bits, as in the source.
      now.toNat + MAX_REGISTRATION_LOOKAHEAD.toNat < 2 ^ 64 ∧
      -- Its time is at most ten seconds ahead.
      signed.message.timestamp.toNat ≤ now.toNat + MAX_REGISTRATION_LOOKAHEAD.toNat ∧
      -- Its time is no older than the kept one.
      (∀ previous, registry.find? signed.message.pubkey = some previous →
        previous.message.timestamp ≤ signed.message.timestamp) ∧
      -- The registration is signed.
      verifyRegistrationSignature config checks signed = .ok true := by
  unfold processRegistration checkRegistrationState
  -- Peel off each check in order so failed branches close immediately instead of multiplying.
  cases hv : validatorOfPubkey? state signed.message.pubkey with
  | none =>
    simp [hv, bind, Except.bind, throw, throwThe, MonadExceptOf.throw]
  | some validator =>
    cases he : isEligibleForRegistration state validator with
    | false =>
      simp [hv, he, bind, Except.bind, throw, throwThe, MonadExceptOf.throw]
    | true =>
      by_cases hc : now.toNat + MAX_REGISTRATION_LOOKAHEAD.toNat < 2 ^ 64
      · by_cases ht : signed.message.timestamp.toNat ≤ now.toNat + MAX_REGISTRATION_LOOKAHEAD.toNat
        · cases hp : registry.find? signed.message.pubkey with
          | none =>
            cases hs : verifyRegistrationSignature config checks signed with
            | error fault =>
              simp [hv, he, hc, ht, hp, bind, Except.bind, throw, throwThe, MonadExceptOf.throw,
                  pure, Except.pure]
            | ok b =>
              cases b <;>
                simp [hv, he, hc, ht, hp, bind, Except.bind, throw, throwThe,
                  MonadExceptOf.throw, pure, Except.pure]
          | some previous =>
            by_cases ho : previous.message.timestamp ≤ signed.message.timestamp
            · cases hs : verifyRegistrationSignature config checks signed with
              | error fault =>
                simp [hv, he, hc, ht, hp, ho, bind, Except.bind, throw, throwThe,
                  MonadExceptOf.throw, pure, Except.pure]
              | ok b =>
                cases b <;>
                  simp [hv, he, hc, ht, hp, ho, bind, Except.bind, throw, throwThe,
                    MonadExceptOf.throw, pure, Except.pure]
            · simp [hv, he, hc, ht, hp, ho, bind, Except.bind, throw, throwThe,
                MonadExceptOf.throw, pure, Except.pure]
        · simp [hv, he, hc, ht, bind, Except.bind, throw, throwThe, MonadExceptOf.throw, pure,
            Except.pure]
      · simp [hv, he, hc, bind, Except.bind, throw, throwThe, MonadExceptOf.throw, pure,
          Except.pure]

/-- A registration that passes carries the signature of its key. -/
theorem processRegistration_signature {config : Config} {checks : SignatureChecks}
    {state : BeaconState preset fork} {registry : Registry}
    {signed : SignedValidatorRegistrationV1} {now : UInt64}
    (kept : processRegistration config checks state registry signed now = .ok ()) :
    verifyRegistrationSignature config checks signed = .ok true :=
  (processRegistration_ok_iff.1 kept).2.2.2.2

/-- Once a registration passes and is kept, the time kept for its key has not gone back. -/
theorem processRegistration_monotone {config : Config} {checks : SignatureChecks}
    -- The builder's state and registry, the signed registration and the clock in seconds.
    {state : BeaconState preset fork} {registry : Registry}
    {signed : SignedValidatorRegistrationV1} {now : UInt64}
    -- The registration passes.
    (kept : processRegistration config checks state registry signed now = .ok ())
    {previous : SignedValidatorRegistrationV1}
    -- The registry kept the registration `previous` for the key before.
    (before : registry.find? signed.message.pubkey = some previous) :
    -- Once kept, the registration is the one that the registry finds for its key.
    (registry.insert signed).find? signed.message.pubkey = some signed ∧
      -- Its timestamp is not less than that of the previous registration.
      previous.message.timestamp ≤ signed.message.timestamp :=
  ⟨Registry.find?_insert_self _ _, (processRegistration_ok_iff.1 kept).2.2.2.1 previous before⟩

/-- A validator that has activated and exited by the current epoch is refused as not eligible. -/
theorem processRegistration_exited {config : Config} {checks : SignatureChecks}
    -- The builder's state and registry, the signed registration and the clock in seconds.
    {state : BeaconState preset fork} {registry : Registry}
    {signed : SignedValidatorRegistrationV1} {now : UInt64} {validator : Validator}
    -- The first validator of the state with the key of the registration is `validator`.
    (found : validatorOfPubkey? state signed.message.pubkey = some validator)
    -- It has activated by the current epoch.
    (activated : validator.activationEpoch ≤ getCurrentEpoch state)
    -- It has exited by the current epoch.
    (exited : validator.exitEpoch ≤ getCurrentEpoch state) :
    -- The builder refuses the registration as not eligible, with the key and the current epoch.
    processRegistration config checks state registry signed now =
      .error (.notEligible signed.message.pubkey (getCurrentEpoch state)) := by
  have refused : isEligibleForRegistration state validator = false := by
    simp only [isEligibleForRegistration, isActiveValidator, isPendingForRegistration,
      Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not]
    exact ⟨Or.inr (UInt64.not_lt.2 exited), UInt64.not_lt.2 activated⟩
  simp [processRegistration, checkRegistrationState, found, refused, bind, Except.bind, throw,
    throwThe, MonadExceptOf.throw]

/-- When the checks on the state refuse a key, a builder refuses its registration with that error.

Its time and its signature do not change that error. -/
theorem processRegistration_of_checkRegistrationState {config : Config} {checks : SignatureChecks}
    {state : BeaconState preset fork} {registry : Registry}
    {signed : SignedValidatorRegistrationV1} {now : UInt64} {error : RegistrationError}
    (refused : checkRegistrationState state signed.message.pubkey = .error error) :
    processRegistration config checks state registry signed now = .error error := by
  simp only [processRegistration, bind, Except.bind, refused]

end EthLib.Consensus.BuilderApi
