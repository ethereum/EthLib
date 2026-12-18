module

public import EthLib.Consensus.Exports.Transition

/-!
# `Exports.Rewards`

C-ABI export of the reward and penalty deltas of an epoch, for the consensus test vectors.

It takes a state as SSZ bytes, and returns the deltas of one kind of vote as SSZ bytes.

A second export returns the deltas of several kinds from one decode of the state.

The deltas hold two lists of amounts, one entry for each validator: the rewards, then the penalties.

An input that does not decode, or an unknown name, has code 0.
-/

public section

namespace EthLib.Consensus.Exports

open Base Serialization.Ssz
open EthLib.Exports (Result PyValue UnreadArgument pyExport rejectArgument toResult)

/-- The rewards and the penalties of each validator for one kind of vote, as the vectors hold them.

Each list holds at most a fixed number of amounts. -/
structure Deltas (limit : Nat) where
  /-- The reward of each validator. -/
  rewards : SszList Gwei limit
  /-- The penalty of each validator. -/
  penalties : SszList Gwei limit

instance {limit : Nat} : SszType (Deltas limit) :=
  .container ["rewards", "penalties"] (fun d => (d.rewards, d.penalties))
    (fun (rewards, penalties) => { rewards, penalties })

/-- The deltas of the kind of vote that a component of the vectors names.

Before Altair the kinds are the source, target and head votes, their inclusion and inactivity.

From Altair the source, target and head are participation flags, and the inclusion is gone. -/
def runDeltas {preset : Preset} {fork : Fork} (config : Config) (component : String)
    (state : BeaconState preset fork) : Result (Array Gwei × Array Gwei) :=
  if altair : .altair ≤ fork then
    match component with
    | "source_deltas" =>
      toResult none (getFlagIndexDeltas state altair ⟨TIMELY_SOURCE_FLAG_INDEX.toNat, by decide⟩)
    | "target_deltas" =>
      toResult none (getFlagIndexDeltas state altair ⟨TIMELY_TARGET_FLAG_INDEX.toNat, by decide⟩)
    | "head_deltas" =>
      toResult none (getFlagIndexDeltas state altair ⟨TIMELY_HEAD_FLAG_INDEX.toNat, by decide⟩)
    | "inactivity_penalty_deltas" => toResult none (getInactivityPenaltyDeltas config state)
    | component => rejectArgument none s!"no deltas {component} at {fork.name}"
  else
    have before := Nat.lt_of_not_le altair
    match component with
    | "source_deltas" => toResult none (getSourceDeltas config state before)
    | "target_deltas" => toResult none (getTargetDeltas config state before)
    | "head_deltas" => toResult none (getHeadDeltas config state before)
    | "inclusion_delay_deltas" => toResult none (getInclusionDelayDeltas config state before)
    | "inactivity_penalty_deltas" => toResult none (getInactivityPenaltyDeltas config state)
    | component => rejectArgument none s!"no deltas {component} at {fork.name}"

/-- The SSZ bytes of the rewards and the penalties of each validator.

A list longer than the registry limit has code 0. -/
def encodeDeltas (preset : Preset) (deltas : Array Gwei × Array Gwei) : Result ByteArray :=
  let (rewards, penalties) := deltas
  let limit := preset.VALIDATOR_REGISTRY_LIMIT.toNat
  if within : rewards.size ≤ limit ∧ penalties.size ≤ limit then
    let deltas : Deltas limit :=
      { rewards := ⟨rewards, within.1⟩, penalties := ⟨penalties, within.2⟩ }
    toResult none ((SszType.serialize deltas).mapError fun e =>
      UnreadArgument.mk s!"deltas rejected: {reprStr e}")
  else rejectArgument none "deltas longer than the registry limit"

/-- The rewards and the penalties of each validator for one kind of vote, as SSZ bytes. -/
def rewardsDeltasOf
    (args : String × String × String × ByteArray × Option PyValue) :
    Result ByteArray := do
  let (name, fork, component, pre, replacements) := args
  let (preset, fork) ← transitionPresetAndFork name.toUTF8 fork.toUTF8 .pq
  let config ← configWithValue name replacements
  let state ← decodeInput (BeaconState preset fork) pre
  encodeDeltas preset (← runDeltas config component state)

/-- The rewards and the penalties of each validator for one kind of vote, as SSZ bytes.

The preset, the configuration, the fork and the kind of vote are named by `str`.

The kinds are the file names of the vectors without their extension, such as source deltas.

A list longer than the registry limit has code 0. -/
@[export eth_consensus_rewards_deltas]
def rewardsDeltasExport (args : PyValue) : Result PyValue := pyExport rewardsDeltasOf args

/-- The deltas of several kinds of vote for one state, as SSZ bytes, in the order of the kinds. -/
def rewardsDeltasBatchOf (args : String × String × Array String × ByteArray × Option PyValue) :
    Result (Array ByteArray) := do
  let (name, fork, components, pre, replacements) := args
  let (preset, fork) ← transitionPresetAndFork name.toUTF8 fork.toUTF8 .pq
  let config ← configWithValue name replacements
  let state ← decodeInput (BeaconState preset fork) pre
  components.mapM fun component => do
    encodeDeltas preset (← runDeltas config component state)

/-- The deltas of several kinds of vote for one state, as SSZ bytes, in the order of the kinds.

The state is decoded once for all the kinds.

Each kind gives the same bytes as the export for one kind.

The first kind that fails gives the error. -/
@[export eth_consensus_rewards_deltas_batch]
def rewardsDeltasBatchExport (args : PyValue) : Result PyValue := pyExport rewardsDeltasBatchOf args

end EthLib.Consensus.Exports
