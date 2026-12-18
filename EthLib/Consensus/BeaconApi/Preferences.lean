module

public import EthLib.Consensus.BeaconApi.Outcome
public import EthLib.Consensus.BeaconApi.Pool
public import EthLib.Consensus.Containers.BuilderConfig
public import EthLib.Consensus.Containers.ProposerPreferences

/-!
# `Consensus.BeaconApi.Preferences`

From Gloas, the two endpoints of a beacon node that carry the preferences of proposers.

A validator client submits [builder preferences], which the node sends on to each builder.

A builder reads the [proposer preferences] that the node knows, if it missed their event.

[builder preferences]: https://github.com/ethereum/beacon-APIs/blob/64763d44e4ed09eef432c5b94d9688a444064b13/apis/validator/builder_preferences.yaml
[proposer preferences]: https://github.com/ethereum/beacon-APIs/blob/64763d44e4ed09eef432c5b94d9688a444064b13/apis/beacon/proposer_preferences.yaml
-/

@[expose] public section

namespace EthLib.Consensus.BeaconApi

open Base Cryptography.Bls

/-! ## Builder preferences -/

/-- The answer of a builder to the request for an entry: none when it accepts, else its error.

The node calls the builder at the URL of the entry, for the key of its proposer. -/
abbrev BuilderAnswer :=
  (url : String) → (proposerPubkey : BLSPubkey) → (request : BuilderPreferencesRequest) →
    Option String

/-- Why an entry fails, if it does: an empty URL or auth data, or the error of its builder. -/
def _root_.EthLib.Consensus.BuilderPreferencesEntry.failure (answer : BuilderAnswer)
    (entry : BuilderPreferencesEntry) : Option String :=
  -- The source: a URL of length 0 is invalid.
  --
  -- EthLib's choice: no builder receives the entry, and the node reports it with its index.
  if entry.url.text.isEmpty then some "the url of the entry is empty"
  -- The source: auth data of length 0 is invalid.
  --
  -- EthLib's choice: no builder receives the entry, and the node reports it with its index.
  else if entry.auth.message.data.data.isEmpty then some "the auth data of the entry is empty"
  -- The node passes on the error of the builder.
  else answer entry.url.text entry.proposerPubkey entry.request

/-- The position and the reason of each entry that fails, in the order of the request. -/
def builderPreferencesFailures (answer : BuilderAnswer) (entries : List BuilderPreferencesEntry) :
    List (Nat × String) :=
  -- The source: a failed entry gives its index in the request, and a message.
  entries.zipIdx.filterMap fun (entry, index) => (entry.failure answer).map (index, ·)

/-- The answer to a submission of builder preferences, from Gloas.

Before Gloas, and for a list over its bound, the answer is an error with code 400.

The source names no code for these two cases, so that code is a choice of EthLib. -/
def submitBuilderPreferences (preset : Preset) (fork : Fork) (answer : BuilderAnswer)
    (entries : List BuilderPreferencesEntry) : Except ErrorMessage SubmitOutcome :=
  -- The fork stands for the version header of the source, which is not modelled.
  if .glamsterdam ≤ fork then
    -- The source bounds the list: 4096 in JSON, and the preset formula in SSZ.
    --
    -- EthLib's choice: the formula for both, and code 400 with no index over it.
    if maxBuilderPreferencesEntries preset < entries.length then
      .error { code := 400, message := "too many builder preferences entries", stacktraces := none }
    -- The source: each entry is sent on its own, even when another fails.
    --
    -- It answers code 200 when every builder accepted, else code 400 with the failed entries.
    else .ok (.ofFailures (builderPreferencesFailures answer entries))
  -- The source names no error for an earlier fork.
  --
  -- EthLib's choice: code 400.
  else .error { code := 400, message := "builder preferences start at Gloas", stacktraces := none }

/-! ## Proposer preferences -/

/-- The proposer preferences that match the filters that are present, in the order of the node.

With no filter, every one of them. -/
def selectProposerPreferences {fork : Fork} (known : List (SignedProposerPreferences fork))
    (slot : Option Slot) (dependentRoot : Option Root) : List (SignedProposerPreferences fork) :=
  known.filter fun signed =>
    -- The slot filter: the proposal slot of the preferences.
    slot.all (· == signed.message.proposalSlot) &&
      -- The root filter: the dependent root of the preferences.
      dependentRoot.all (· == signed.message.dependentRoot)

/-- From Gloas: the response of the proposer preferences endpoint, from those the node knows.

Which preferences a node keeps is its own matter, so the caller gives them.

Before Gloas the response is an error with code 400.

The source names no error for an earlier fork, so that code is a choice of EthLib. -/
def proposerPreferencesResponse (fork : Fork) (known : List (SignedProposerPreferences fork))
    (slot : Option Slot) (dependentRoot : Option Root) : Except ErrorMessage ApiEnvelope :=
  if .glamsterdam ≤ fork then do
    -- The source: the version of the fork, and the array of the matching preferences as data.
    --
    -- The source gives the version at the proposal slot of the preferences.
    --
    -- EthLib's choice: the version of the fork of the node.
    --
    -- The source names no version after Gloas, so from Hegotá the version is absent.
    --
    -- The schema requires a version, so from Hegotá the answer does not meet it yet.
    --
    -- The source also gives an SSZ body and the Eth-Consensus-Version header, not modelled here.
    return { version := fork.consensusVersion?,
             data := ← poolJson (selectProposerPreferences known slot dependentRoot) }
  -- The source names no error for an earlier fork.
  --
  -- EthLib's choice: code 400.
  else .error { code := 400, message := "proposer preferences start at Gloas", stacktraces := none }

end EthLib.Consensus.BeaconApi
