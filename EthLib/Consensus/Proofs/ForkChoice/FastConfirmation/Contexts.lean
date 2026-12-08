module

public import EthLib.Consensus.Proofs.ForkChoice.BlockAgreement

/-!
# Contexts of the fast confirmation proofs

The safety proofs of the fast confirmation rule start every honest store at one anchor store.

They also read the network and duty timing of the execution up to a time.

Two structures bundle each group of facts, so a theorem takes one hypothesis per group.
-/

@[expose] public section

namespace EthLib.Consensus.Models.Network

open Base

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}
  {sources : BlockSources preset fork} {anchorState : BeaconState preset fork}
  {anchorBlock : BeaconBlock preset fork} {assignment : Assignment preset}
  {genesisTimeMs : UInt64} {J : Set ValidatorIndex}
  {e : Execution (honestForkChoice config checks sources anchorState anchorBlock assignment
    genesisTimeMs) J}

/-- Every honest store starts at the store of the anchor, whose block starts an epoch. -/
structure AnchorCtx (anchor : Store preset fork) : Prop where
  /-- The anchor state and block initialize the anchor store. -/
  anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor
  /-- The anchor block is at the slot of the anchor state. -/
  anchorSlot : anchorBlock.slot = anchorState.slot
  /-- That slot is the first slot of an epoch. -/
  anchorBoundary : isStartSlotAtEpoch preset anchorBlock.slot = .ok true
  /-- Every honest store starts at the anchor store. -/
  start : ∀ w ∈ J, e.start w = anchor

/-- Synchrony with the delay bound `Δ`, the slot timing, and two assumptions up to `last`.

The two assumptions are on block handling and on prompt processing. -/
structure DutyCtx (Δ last : ℕ) : Prop where
  /-- A message in an honest view reaches every honest view within `Δ`. -/
  sync : e.Synchronous Δ
  /-- A slot lasts a positive time. -/
  slots : 0 < config.SLOT_DURATION_MS
  /-- Assumed: a block held `Δ` before, which passes validation, passes the rest of the handler. -/
  admitted : BlocksAdmitted e 0 Δ last
  /-- A vote sent at its deadline and delayed by `Δ` arrives before the next slot. -/
  fits : DelayFits fork config genesisTimeMs Δ
  /-- Assumed: honest stores are up to date at and just before each slot start up to `last`. -/
  prompt : Prompt e last

end EthLib.Consensus.Models.Network
