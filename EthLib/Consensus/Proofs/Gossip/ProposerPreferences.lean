module

public import EthLib.Consensus.Gossip.ProposerPreferences
public import EthLib.Consensus.Proofs.HonestValidator
public import EthLib.Networking.Proofs.Gossip.Validation

/-!
# Proofs: the topic of the preferences of proposers

The topic checks preferences in a fixed order, so its outcome is a chain of checks.

The chain reads the clock, the dependent block, its advanced state and the signature.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64 Networking.Gossip Networking.Gossip.ValidationResult

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}
  {seen : Seen} {store : Store preset fork} {fulu : .fusaka ≤ fork}
  {signed : SignedProposerPreferences} {currentTimeMs : UInt64}

/-- Preferences whose proposal slot and dependent root have valid preferences already are ignored.
-/
theorem validateProposerPreferences_of_seen {earlier : ProposerPreferences}
    (known : seen.proposerPreferencesFor
      (signed.message.proposalSlot, signed.message.dependentRoot) = some earlier) :
    validateProposerPreferences config checks seen store fulu signed currentTimeMs =
      .ok (.ignore "already seen preferences for this dependent root and proposal slot") := by
  simp [validateProposerPreferences, known, ignoreUnless, andThenM, pure, Except.pure]

/-- Valid preferences record their key, so preferences with the same key are then ignored. -/
theorem validateProposerPreferences_recordProposerPreferences
    {other : SignedProposerPreferences}
    (sameSlot : other.message.proposalSlot = signed.message.proposalSlot)
    (sameRoot : other.message.dependentRoot = signed.message.dependentRoot) :
    validateProposerPreferences config checks (seen.recordProposerPreferences signed) store fulu
        other currentTimeMs =
      .ok (.ignore "already seen preferences for this dependent root and proposal slot") :=
  validateProposerPreferences_of_seen (earlier := signed.message) (by
    simp [Seen.proposerPreferencesFor, Seen.recordProposerPreferences, sameSlot, sameRoot])

section Accept

variable {past future possible valid : Bool} {start dependentSlot : Slot}
  {block : BeaconBlock preset fork} {dependentState state : BeaconState preset fork}
  {proposer : ValidatorIndex}

/-- Once its inputs are computed, preferences are valid exactly when every check passes. -/
theorem validateProposerPreferences_eq_accept
    -- The clock gives `past`: whether the proposal slot started more than the disparity ago.
    (clockPast : store.isPastSlot config signed.message.proposalSlot currentTimeMs = .ok past)
    -- The first slot of the lookahead of the epoch of the proposal slot is `start`.
    (started : computeShufflingLookaheadStartSlot preset
      (computeEpochAtSlot preset signed.message.proposalSlot) = .ok start)
    -- The clock gives `future`: whether `start` begins more than the disparity after the clock.
    (clockFuture : store.isFutureSlot config start currentTimeMs = .ok future)
    -- The store holds `block` for the dependent root.
    (known : store.blocks[signed.message.dependentRoot]? = some block)
    -- The store holds `dependentState` as the state after that block.
    (held : store.blockStates[signed.message.dependentRoot]? = some dependentState)
    -- The dependent slot of the epoch of the proposal slot is `dependentSlot`.
    (dependent : computeShufflingDependentSlot preset
      (computeEpochAtSlot preset signed.message.proposalSlot) = .ok dependentSlot)
    -- The check that the dependent root is a possible dependent block gives `possible`.
    (checked : store.isValidDependentRoot config signed.message.dependentRoot dependentSlot =
      .ok possible)
    -- The state `dependentState`, advanced to `start` when it is earlier, is `state`.
    (advanced : lookaheadState config checks dependentState start = .ok state)
    -- The lookahead of `state` from `start` names `proposer` for the proposal slot.
    (named : lookaheadProposer state fulu start
      signed.message.proposalSlot = .ok proposer)
    -- The check of the preferences signature in `state` gives `valid`.
    (signature : isValidProposerPreferencesSignature config checks state signed = .ok valid) :
    -- The preferences are accepted exactly when all the facts below hold.
    validateProposerPreferences config checks seen store fulu signed currentTimeMs = .ok accept ↔
      -- No valid preferences for their proposal slot and dependent root were seen yet.
      seen.proposerPreferencesFor
          (signed.message.proposalSlot, signed.message.dependentRoot) = none ∧
        -- The epoch of the proposal slot is at least the Gloas fork epoch.
        config.GLOAS_FORK_EPOCH ≤ computeEpochAtSlot preset signed.message.proposalSlot ∧
        -- The store is Gloas or later, or that epoch is in the lookahead of the last Fulu epoch.
        (.glamsterdam ≤ fork ∨ (computeEpochAtSlot preset signed.message.proposalSlot).toNat ≤
          config.GLOAS_FORK_EPOCH.toNat + preset.MIN_SEED_LOOKAHEAD.toNat) ∧
        -- The proposal slot did not start more than the disparity ago.
        past = false ∧
        -- The slot `start` begins at most the disparity after the clock.
        future = false ∧
        -- The dependent block is at a slot at most `dependentSlot`.
        block.slot ≤ dependentSlot ∧
        -- The dependent block is a possible dependent block.
        possible = true ∧
        -- The validator of the preferences is `proposer`.
        proposer = signed.message.validatorIndex ∧
        -- The signature is valid.
        valid = true := by
  unfold validateProposerPreferences
  simp only [clockPast, started, clockFuture, known, held, dependent, checked, advanced, named,
    signature, bind, Except.bind, pure, Except.pure, Except.mapError]
  simp only [ignoreUnless, rejectUnless, andThenM]
  repeat' split
  all_goals simp_all [Option.isNone_iff_eq_none, pure, Except.pure, or_iff_not_imp_left]

end Accept

/-! ## The proposer check and the upcoming proposal slots

A state names a validator as the proposer of each of its upcoming proposal slots.

So the validator passes the proposer check for that slot, with the lookahead of that state.
-/

/-- A slot that a validator proposes, among the upcoming slots of a state, names it as proposer.

The lookahead is that of the state, from the first slot of its current epoch. -/
theorem lookaheadProposer_of_mem_getUpcomingProposalSlots {gloas : .glamsterdam ≤ fork}
    {state : BeaconState preset fork}
    {validatorIndex : ValidatorIndex} {slots : List Slot} {start slot : Slot}
    (upcoming : getUpcomingProposalSlots state gloas validatorIndex = .ok slots)
    (started : computeStartSlotAtEpoch preset (getCurrentEpoch state) = .ok start)
    (proposes : slot ∈ slots) :
    lookaheadProposer state (Nat.le_trans (by decide) gloas) start slot = .ok validatorIndex := by
  obtain ⟨offset, atOffset, -, named⟩ :=
    ((getUpcomingProposalSlots_spec upcoming started).1 slot).mp proposes
  have noBorrow : start ≤ slot := by
    rw [UInt64.le_iff_toNat_le]
    omega
  have difference : (slot - start).toNat = offset.val := by
    rw [UInt64.toNat_sub_of_le _ _ noBorrow]
    omega
  unfold lookaheadProposer
  simp only [subChecked, noBorrow, ite_true, Except.mapError, bind, Except.bind, difference,
    pure, Except.pure]
  rw [Vector.getElem?_eq_getElem offset.isLt]
  simp only [Fin.getElem_fin] at named
  rw [named]

end EthLib.Consensus
