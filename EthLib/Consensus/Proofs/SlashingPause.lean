module

public import EthLib.Consensus.Proofs.BeaconApi.SlashingPause
public import EthLib.Consensus.Proofs.ForkChoice.SlashingPause
public import EthLib.Consensus.Proofs.Gossip.SlashingPause

/-!
# EIP-8560 at the node boundary

The default configuration applies the same exclusion to every source of a block or slashing.
-/

@[expose] public section

namespace EthLib.Consensus.SlashingPause

open Base BeaconApi

variable {preset : Preset} {fork : Fork} {izar : Epoch} {context : SubmitContext preset fork}
  {sources : BlockSources preset fork} {seen : Seen}

/-- The default pause bars production, import, dispatch and gossip at the block's own epoch. -/
theorem block_in_window {signed : SignedBeaconBlock preset fork}
    -- The block is from Gloas or later.
    (started : context.config.GLOAS_FORK_EPOCH ≤ computeEpochAtSlot preset signed.message.slot)
    -- Its epoch precedes Izar.
    (before : computeEpochAtSlot preset signed.message.slot < izar)
    -- The body carries at least one attester slashing.
    (carries : signed.message.body.attesterSlashings.data ≠ #[]) :
    -- A producer may not build this block.
    (configure izar).allowsBlock context.config signed.message = false ∧
    -- Import fails even on a known root.
    (configure izar).onBlock context.config context.checks sources context.store signed =
      .error .attesterSlashingsDisabled ∧
    -- The node dispatches no carried operation.
    (configure izar).importBlock context.config context.checks sources context.store signed =
      (.error .attesterSlashingsDisabled, #[]) ∧
    -- Gossip rejects the block even if the proposer and slot are already seen.
    (configure izar).validateGossipMessage context.config context.checks context.setup
      context.blockHashOf seen context.store context.statuses context.currentTimeMs
      (.beaconBlock signed) = .ok (.reject "block contains attester slashings", seen) := by
  have barred := allowsBlock_eq_false_iff.mpr ⟨rfl, started, before, carries⟩
  exact ⟨barred, (importBlock_rejected barred).1, (importBlock_rejected barred).2,
    validateGossipMessage_reject_of_block barred⟩

/-- The store epoch suffices to suppress any standalone slashing, even malformed evidence. -/
theorem standalone_in_window {slashing : AttesterSlashing preset fork} {epoch : Epoch}
    -- Read the store clock.
    (clock : context.store.getCurrentStoreEpoch context.config = .ok epoch)
    -- The current epoch has reached Gloas.
    (started : context.config.GLOAS_FORK_EPOCH ≤ epoch)
    -- It precedes Izar.
    (before : epoch < izar) :
    -- The slashing is ineligible for handling or broadcast.
    (configure izar).allowsStandalone context.config context.store = .ok false ∧
    -- Gossip ignores it without recording its indices.
    (configure izar).validateGossipMessage context.config context.checks context.setup
      context.blockHashOf seen context.store context.statuses context.currentTimeMs
      (.attesterSlashing slashing) = .ok (.ignore "attester slashings are disabled", seen) ∧
    -- The store keeps all its fields, including the equivocators.
    (configure izar).onStandalone context.config context.checks context.store slashing =
      .ok context.store ∧
    -- A local submission fails without publishing or emitting an event.
    (configure izar).submitPool context seen (.attesterSlashing slashing) =
      .ok (.failed [(0, "attester slashings are disabled")], seen, []) := by
  have paused := allowsStandalone_eq_ok_false_iff.mpr ⟨rfl, epoch, clock, started, before⟩
  exact ⟨paused, validateGossipMessage_ignore_of_standalone paused, onStandalone_paused paused,
    submitPool_failed paused⟩

end EthLib.Consensus.SlashingPause
