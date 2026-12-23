module

public import EthLib.Consensus.ForkChoice.Handlers
public import EthLib.Consensus.SlashingPause

/-!
# Block import and slashing dispatch during the pause

[EIP-8560, Blocks and Attester Slashings Outside Blocks][pause]

[pause]: https://github.com/ethereum/EIPs/blob/255a0b123e449404e1fa8c732cd14a5afda3ca2b/EIPS/eip-8560.md#blocks
-/

@[expose] public section

namespace EthLib.Consensus.SlashingPause

open Base Serialization.Ssz

variable {preset : Preset} {fork : Fork}

/-- Import a block under EIP-8560, even when the store already holds its root. -/
def onBlock (policy : SlashingPause) (config : Config) (checks : SignatureChecks)
    (sources : BlockSources preset fork) (store : Store preset)
    (signed : SignedBeaconBlock preset fork) : Except ForkChoiceError (Store preset) :=
  -- The pause precedes the shortcut for known roots, including a trusted checkpoint.
  if policy.allowsBlock config signed.message then store.onBlock config checks sources signed
  else .error .attesterSlashingsDisabled

/-- The store and one outcome per operation, in dispatch order. -/
abbrev Dispatch (preset : Preset) := Store preset × Array (Except ForkChoiceError Unit)

/-- A failed operation leaves the block and earlier operations in the store. -/
def record (run : Dispatch preset) (result : Except ForkChoiceError (Store preset)) :
    Dispatch preset :=
  match result with
  | .ok next => (next, run.2.push (.ok ()))
  | .error e => (run.1, run.2.push (.error e))

/-- Dispatch the votes and slashings of an admitted block, regardless of the store epoch. -/
def dispatchCarried (config : Config) (checks : SignatureChecks) (store : Store preset)
    (block : BeaconBlock preset fork) (root : Root) : Dispatch preset :=
  -- From PQ a vote carried by a block needs the root of that block.
  let voted := block.body.attestations.data.foldl (init := (store, #[])) fun run vote =>
    record run (run.1.onAttestation config checks vote (.block fun _ => root))
  -- The block has passed import, so its slashings go straight to the ordinary handler.
  block.body.attesterSlashings.data.foldl (init := voted) fun run slashing =>
    record run (run.1.onAttesterSlashing config checks slashing)

/-- Import and then dispatch, with no carried outcomes on a failed import. -/
def importBlock (policy : SlashingPause) (config : Config) (checks : SignatureChecks)
    (sources : BlockSources preset fork) (store : Store preset)
    (signed : SignedBeaconBlock preset fork) :
    Except ForkChoiceError (Store preset) × Array (Except ForkChoiceError Unit) :=
  match policy.onBlock config checks sources store signed with
  | .error e => (.error e, #[])
  | .ok admitted =>
    -- Admission computed the block root, which the votes need again here.
    match SszType.hashTreeRoot signed.message with
    | .error e => (.error (.ssz e), #[])
    | .ok root =>
      let (after, outcomes) := dispatchCarried config checks admitted signed.message root
      (.ok after, outcomes)

/-- Deliver standalone evidence to a handler only when the store epoch permits it. -/
def dispatchStandalone (policy : SlashingPause) (config : Config) (store : Store preset)
    (slashing : AttesterSlashing preset fork)
    (handle : AttesterSlashing preset fork → Except ForkChoiceError (Store preset)) :
    Except ForkChoiceError (Store preset) := do
  if ← policy.allowsStandalone config store then handle slashing else return store

/-- A slashing received or assembled outside a block goes through the standalone check. -/
def onStandalone (policy : SlashingPause) (config : Config) (checks : SignatureChecks)
    (store : Store preset) (slashing : AttesterSlashing preset fork) :
    Except ForkChoiceError (Store preset) :=
  policy.dispatchStandalone config store slashing (store.onAttesterSlashing config checks)

end EthLib.Consensus.SlashingPause
