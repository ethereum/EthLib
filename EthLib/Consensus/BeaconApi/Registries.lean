module

public import EthLib.Consensus.BeaconApi.Identifiers
public import EthLib.Consensus.BeaconApi.StateQueries
public import EthLib.Consensus.BeaconApi.Validators

/-!
# `Consensus.BeaconApi.Registries`

The answers of the Beacon API that read the registries of validators and of builders of a state.

The [validators], [balances] and [identities] endpoints give one entry per named validator.

The [validator] endpoint gives the entry of one validator.

From Gloas, the [builders] endpoint gives the builders alike.

From PQ a validator may also be named by its leanXMSS key, as [the PQ validator ID text] adds.

A builder is named alike, as [the PQ builder ID text] proposes.

From PQ an identity holds the leanXMSS key, as [the PQ identity schema] has it.

The source gives no order, so an answer is any permutation of the entries.

The flags `execution_optimistic` and `finalized` come from the store, not from the state.

SOUNDNESS.md records the points that the source leaves open.

[validators]: https://github.com/ethereum/beacon-APIs/blob/0145e001d497de23313ea9263469f43077067afd/apis/beacon/states/validators.yaml
[validator]: https://github.com/ethereum/beacon-APIs/blob/0145e001d497de23313ea9263469f43077067afd/apis/beacon/states/validator.yaml
[balances]: https://github.com/ethereum/beacon-APIs/blob/0145e001d497de23313ea9263469f43077067afd/apis/beacon/states/validator_balances.yaml
[identities]: https://github.com/ethereum/beacon-APIs/blob/0145e001d497de23313ea9263469f43077067afd/apis/beacon/states/validator_identities.yaml
[builders]: https://github.com/ethereum/beacon-APIs/blob/0145e001d497de23313ea9263469f43077067afd/apis/beacon/states/builders.yaml
[the PQ validator ID text]: https://github.com/barnabasbusa/beacon-APIs/blob/e20171e840de95fe00df0964ade75c6da017d209/apis/beacon/states/validator.yaml
[the PQ builder ID text]: https://github.com/tcoratger/beacon-APIs/blob/e04a462036fd969529b83eeaf112567d94d2b98e/apis/beacon/states/builders.yaml
[the PQ identity schema]: https://github.com/barnabasbusa/beacon-APIs/blob/e20171e840de95fe00df0964ade75c6da017d209/types/api.yaml
-/

@[expose] public section

namespace EthLib.Consensus.BeaconApi

open Lean Base Serialization.Ssz Cryptography.Bls Cryptography.Xmss

variable {preset : Preset} {fork : Fork}

/-! ## Selection -/

/-- The indices that a list of identifiers names in a registry of a given size, once each. -/
def selectIndices {Id : Type} (size : Nat) (resolve : Id → Option UInt64) (ids : List Id) :
    List UInt64 :=
  -- The source: an empty or omitted list names them all.
  --
  -- Here that is every index of the registry that fits in 64 bits.
  if ids.isEmpty then
    (List.range (min size UInt64.size)).map UInt64.ofNat
  else
    -- The source: an identifier that names nothing gives no entry, and no error.
    --
    -- Each named index once, also when an index and a key, or a repeated text, name it.
    --
    -- EthLib's choice: the schema marks the list unique, but gives no code for a repeat.
    --
    -- The indices in increasing order, EthLib's choice, since the source gives no order.
    ((ids.filterMap resolve).eraseDups).mergeSort fun a b => a.toNat ≤ b.toNat

/-- The indices that a list of identifiers names in the registry of validators, once each. -/
def selectValidators (state : BeaconState preset fork) (ids : List ValidatorId) :
    List ValidatorIndex :=
  selectIndices state.validators.data.size (resolveValidatorId state) ids

/-- A name in a status filter: one status, or a group of statuses. -/
inductive StatusName where
  /-- One status. -/
  | status (status : ValidatorStatus)
  /-- Every status of a group. -/
  | group (group : CoarseStatus)
  deriving DecidableEq, Repr

namespace StatusName

/-- Whether a name covers a status: the status itself, or its group. -/
def covers : StatusName → ValidatorStatus → Bool
  -- A status covers itself.
  | .status named, actual => named == actual
  -- A group covers each status in it.
  | .group named, actual => actual.coarse == named

/-- The name that a text gives, as the API writes it, or an error with code 400. -/
def parse (text : String) : Except ErrorMessage StatusName :=
  -- The validators endpoint: one of the nine statuses of the schema, or one of the four groups.
  let statuses := [ValidatorStatus.pendingInitialized, .pendingQueued, .activeOngoing,
    .activeExiting, .activeSlashed, .exitedUnslashed, .exitedSlashed, .withdrawalPossible,
    .withdrawalDone]
  let groups := [CoarseStatus.pending, .active, .exited, .withdrawal]
  match statuses.find? (·.name == text), groups.find? (·.name == text) with
  | some found, _ => .ok (.status found)
  | none, some found => .ok (.group found)
  -- Else an invalid status: code 400, with EthLib's message.
  | none, none => .error { code := 400, message := s!"Invalid validator status: {text}" }

end StatusName

/-- A filter on the status of a validator: a list of names of statuses or of groups. -/
abbrev StatusFilter := List StatusName

/-- Whether a status passes a filter: the filter is empty, or one of its names covers it. -/
def StatusFilter.passes (filter : StatusFilter) (status : ValidatorStatus) : Bool :=
  -- The source: an empty or omitted list takes all statuses.
  filter.isEmpty || filter.any (·.covers status)

/-! ## Entries -/

/-- An entry of the validators answer: the index, balance, status and record of a validator. -/
structure ValidatorResponse where
  /-- The index in the registry. -/
  index : ValidatorIndex
  /-- The balance. -/
  balance : Gwei
  /-- The status at the current epoch of the state. -/
  status : ValidatorStatus
  /-- The record of the validator. -/
  validator : Validator
  deriving DecidableEq, Repr

/-- An entry of the balances answer: the index and balance of a validator. -/
structure ValidatorBalanceResponse where
  /-- The index in the registry. -/
  index : ValidatorIndex
  /-- The balance. -/
  balance : Gwei
  deriving DecidableEq, Repr

instance : SszType ValidatorBalanceResponse :=
  .container ["index", "balance"] (fun r => (r.index, r.balance))
    (fun (index, balance) => { index, balance })

instance : ApiSpelling ValidatorBalanceResponse := .unmarked

/-- An entry of the identities answer: the index, keys and activation epoch of a validator. -/
structure ValidatorIdentityResponse where
  /-- The index in the registry. -/
  index : ValidatorIndex
  /-- The 48-byte key of the record: before PQ, the BLS public key. -/
  pubkey : BLSPubkey
  /-- From PQ: the leanXMSS public key of the record. -/
  xmssPubkey : XMSSPubkey
  /-- The epoch of activation, or the far future epoch before it is set. -/
  activationEpoch : Epoch
  deriving DecidableEq, Repr

namespace ValidatorIdentityResponse

/-- Before PQ: the index, the BLS key and the epoch; the leanXMSS key reads back as zero. -/
@[instance_reducible] def sszPhase0 : SszType ValidatorIdentityResponse :=
  .container ["index", "pubkey", "activation_epoch"]
    (fun r => (r.index, r.pubkey, r.activationEpoch))
    (fun (index, pubkey, activationEpoch) =>
      { index, pubkey, xmssPubkey := Validator.zeroXmssPubkey, activationEpoch })

/-- From PQ: the index, the leanXMSS key and the epoch, as the PQ identity schema has them.

The 48-byte key reads back as the request form of the leanXMSS key. -/
@[instance_reducible] def sszPq : SszType ValidatorIdentityResponse :=
  .container ["index", "pubkey", "activation_epoch"]
    (fun r => (r.index, r.xmssPubkey, r.activationEpoch))
    (fun (index, xmssPubkey, activationEpoch) =>
      { index, pubkey := requestPubkey xmssPubkey, xmssPubkey, activationEpoch })

/-- The layout of an entry of the identities answer: the PQ one from PQ, the first one before. -/
@[instance_reducible] def sszAt (fork : Fork) : SszType ValidatorIdentityResponse :=
  if .pq ≤ fork then sszPq else sszPhase0

end ValidatorIdentityResponse

instance : ApiSpelling ValidatorIdentityResponse := .unmarked

/-- The JSON of an entry of the validators answer at a fork, with the status as the API names it. -/
def ValidatorResponse.toJson (fork : Fork) (entry : ValidatorResponse) : Except Err Json := do
  -- The record of the validator takes the layout of the fork.
  return Json.mkObj [("index", .str (toString entry.index.toNat)),
    ("balance", .str (toString entry.balance.toNat)), ("status", .str entry.status.name),
    ("validator", ← @toApiJson _ (Validator.sszAt fork) _ entry.validator)]

/-! ## Answers -/

/-- The entries of the validators answer. -/
def stateValidators (state : BeaconState preset fork) (ids : List ValidatorId)
    (filter : StatusFilter) : List ValidatorResponse :=
  (selectValidators state ids).filterMap fun index => do
    let validator ← state.validators.data[index.toNat]?
    -- An index with no balance in the state gives no entry.
    let balance ← state.balances.data[index.toNat]?
    -- The schema writes each condition at the current epoch, the epoch of the state.
    let status := validatorStatus validator balance (getCurrentEpoch state)
    -- The validators endpoint: only a validator whose status passes the filter.
    if filter.passes status then some { index, balance, status, validator } else none

/-- Whether a list is an answer of the validators endpoint: the entries in any order. -/
def IsValidatorsAnswer (state : BeaconState preset fork) (ids : List ValidatorId)
    (filter : StatusFilter) (answer : List ValidatorResponse) : Prop :=
  answer.Perm (stateValidators state ids filter)

/-- The entries of the balances answer. -/
def stateBalances (state : BeaconState preset fork) (ids : List ValidatorId) :
    List ValidatorBalanceResponse :=
  (selectValidators state ids).filterMap fun index =>
    -- The index and the balance; an index with no balance in the state gives no entry.
    (state.balances.data[index.toNat]?).map fun balance => { index, balance }

/-- Whether a list is an answer of the balances endpoint: the entries in any order. -/
def IsBalancesAnswer (state : BeaconState preset fork) (ids : List ValidatorId)
    (answer : List ValidatorBalanceResponse) : Prop :=
  answer.Perm (stateBalances state ids)

/-- The entries of the identities answer. -/
def stateIdentities (state : BeaconState preset fork) (ids : List ValidatorId) :
    List ValidatorIdentityResponse :=
  (selectValidators state ids).filterMap fun index =>
    -- The index, the public key and the activation epoch of the record.
    (state.validators.data[index.toNat]?).map fun validator =>
      { index, pubkey := validator.pubkey, xmssPubkey := validator.xmssPubkey,
        activationEpoch := validator.activationEpoch }

/-- Whether a list is an answer of the identities endpoint: the entries in any order. -/
def IsIdentitiesAnswer (state : BeaconState preset fork) (ids : List ValidatorId)
    (answer : List ValidatorIdentityResponse) : Prop :=
  answer.Perm (stateIdentities state ids)

/-- The entry of the endpoint for one validator, or the error with code 404 for none.

An identifier that names no validator, or an index with no balance, gives that error. -/
def stateValidator (state : BeaconState preset fork) (id : ValidatorId) :
    Except ErrorMessage ValidatorResponse :=
  -- The entry that the validators answer gives the identifier, with no status filter.
  match stateValidators state [id] [] with
  | entry :: _ => .ok entry
  -- The validator endpoint: else code 404, with the example message of the source.
  | [] => .error { code := 404, message := "Validator not found" }

/-! ## Requests -/

/-- The most identifiers that a request in a query string may carry.

The schema of the [validators endpoint][validators] sets `maxItems: 64` on the identifiers.

So does that of the [balances endpoint][balances].

[validators]: https://github.com/ethereum/beacon-APIs/blob/0145e001d497de23313ea9263469f43077067afd/apis/beacon/states/validators.yaml#L23
[balances]: https://github.com/ethereum/beacon-APIs/blob/0145e001d497de23313ea9263469f43077067afd/apis/beacon/states/validator_balances.yaml#L25 -/
def MAX_QUERY_IDS : Nat := 64

/-- The identifiers of a request at a fork, or an error for a text that is no identifier. -/
def readValidatorIds (fork : Fork) (inQuery : Bool) (texts : List String) :
    Except ErrorMessage (List ValidatorId) :=
  -- The GET endpoints: more than 64 identifiers get code 414, with the example message.
  --
  -- A body, which the POST endpoints take to enable larger requests, may carry any number.
  --
  -- The count comes before the texts are read, an order that the source does not fix.
  if inQuery && texts.length > MAX_QUERY_IDS then
    .error { code := 414, message := "Too many validator IDs in request" }
  -- Each text is an index or a public key of the fork, else code 400.
  else texts.mapM (parseValidatorId fork)

/-- The status filter of a request, or an error with code 400 for a text that is no name. -/
def readStatusFilter (texts : List String) : Except ErrorMessage StatusFilter :=
  -- Each text is a status or a group, else code 400.
  texts.mapM StatusName.parse

/-- The builder identifiers of a request at a fork, or an error with code 400. -/
def readBuilderIds (fork : Fork) (texts : List String) : Except ErrorMessage (List BuilderId) :=
  -- The builders endpoint: a body with any number of identifiers.
  --
  -- Each is a builder index or a public key of the fork, else code 400.
  texts.mapM (parseBuilderId fork)

/-! ## Responses -/

/-- The response of the validators endpoint, without the two flags that come from the store. -/
def validatorsResponse (state : BeaconState preset fork) (ids : List ValidatorId)
    (filter : StatusFilter) : Except ErrorMessage ApiEnvelope := do
  -- An entry with no JSON gives code 500.
  let entries ← (stateValidators state ids filter).mapM fun entry =>
    (entry.toJson fork).mapError fun _ => internalError "no JSON of an entry"
  -- The validators endpoint: the data is the array of the entries, with no version.
  return { data := .arr entries.toArray }

/-- The response of the balances endpoint, without the two flags that come from the store. -/
def balancesResponse (state : BeaconState preset fork) (ids : List ValidatorId) :
    Except ErrorMessage ApiEnvelope := do
  -- The balances endpoint: the array of the entries, with no version.
  return { data := .arr (← (stateBalances state ids).mapM apiJsonOr500).toArray }

/-- The SSZ body of the balances answer. -/
def balancesSsz (state : BeaconState preset fork) (ids : List ValidatorId) :
    Except ErrorMessage ByteArray :=
  let entries := (stateBalances state ids).toArray
  -- The balances endpoint: a list of index and balance pairs, bounded by the registry limit.
  if bound : entries.size ≤ preset.VALIDATOR_REGISTRY_LIMIT.toNat then
    apiSszOr500 (SszList.mk entries bound)
  -- A longer answer has no SSZ form: code 500.
  else .error (internalError "more balances than the registry limit")

/-- The response of the identities endpoint, without the two flags that come from the store. -/
def identitiesResponse (state : BeaconState preset fork) (ids : List ValidatorId) :
    Except ErrorMessage ApiEnvelope := do
  -- Each entry takes the layout of the fork.
  let entries ← (stateIdentities state ids).mapM
    (@apiJsonOr500 _ (ValidatorIdentityResponse.sszAt fork) _)
  return { data := .arr entries.toArray }

/-- The SSZ body of the identities answer. -/
def identitiesSsz (state : BeaconState preset fork) (ids : List ValidatorId) :
    Except ErrorMessage ByteArray :=
  let entries := (stateIdentities state ids).toArray
  -- The identities endpoint: a list of index, public key and activation epoch triples.
  --
  -- Each triple takes the layout of the fork, and the list is bounded by the registry limit.
  letI : SszType ValidatorIdentityResponse := ValidatorIdentityResponse.sszAt fork
  if bound : entries.size ≤ preset.VALIDATOR_REGISTRY_LIMIT.toNat then
    apiSszOr500 (SszList.mk entries bound)
  -- A longer answer has no SSZ form: code 500.
  else .error (internalError "more identities than the registry limit")

/-! ## Builders -/

/-- From Gloas: the index of the builder that an identifier names in a state, or none. -/
def resolveBuilderId (state : BeaconState preset fork) (gloas : .glamsterdam ≤ fork) :
    BuilderId → Option BuilderIndex :=
  -- The PQ builder ID text: a builder is named as a validator is, in the registry of builders.
  resolveRegistryId fork (state.builders gloas).data (·.pubkey) (·.xmssPubkey)

/-- The builder status that a text gives, as the API writes it, or an error with code 400. -/
def BuilderStatus.parse (text : String) : Except ErrorMessage BuilderStatus :=
  -- The builders endpoint: one of the three builder statuses of the schema.
  match [BuilderStatus.pending, .active, .exited].find? (·.name == text) with
  | some found => .ok found
  -- Else an invalid status: code 400, with EthLib's message.
  | none => .error { code := 400, message := s!"Invalid builder status: {text}" }

/-- Whether a builder status passes a filter: the filter is empty, or it holds the status. -/
def builderStatusPasses (filter : List BuilderStatus) (status : BuilderStatus) : Bool :=
  -- The builders endpoint: an empty or omitted list takes all statuses.
  filter.isEmpty || filter.contains status

/-- An entry of the builders answer: the index, status and record of a builder. -/
structure BuilderResponse where
  /-- The index in the registry of builders. -/
  index : BuilderIndex
  /-- The status of the builder. -/
  status : BuilderStatus
  /-- The record of the builder. -/
  builder : Builder
  deriving DecidableEq, Repr

/-- The JSON of an entry of the builders answer at a fork, with the status as the API names it. -/
def BuilderResponse.toJson (fork : Fork) (entry : BuilderResponse) : Except Err Json := do
  -- The record of the builder takes the layout of the fork.
  return Json.mkObj [("index", .str (toString entry.index.toNat)),
    ("status", .str entry.status.name),
    ("builder", ← @toApiJson _ (Builder.sszAt fork) _ entry.builder)]

/-- From Gloas: the entries of the builders answer, for the requested builders. -/
def stateBuilders (state : BeaconState preset fork) (gloas : .glamsterdam ≤ fork)
    (ids : List BuilderId) (filter : List BuilderStatus) : List BuilderResponse :=
  -- The builders that the identifiers name, as for validators.
  (selectIndices (state.builders gloas).data.size (resolveBuilderId state gloas) ids).filterMap
    fun index => do
      let builder ← (state.builders gloas).data[index.toNat]?
      -- The status that the state gives the builder.
      let status ← (builderStatus state gloas index).toOption
      -- Only a builder whose status passes the filter.
      if builderStatusPasses filter status then some { index, status, builder } else none

/-- Whether a list is an answer of the builders endpoint: the entries in any order. -/
def IsBuildersAnswer (state : BeaconState preset fork) (gloas : .glamsterdam ≤ fork)
    (ids : List BuilderId) (filter : List BuilderStatus) (answer : List BuilderResponse) :
    Prop :=
  answer.Perm (stateBuilders state gloas ids filter)

/-- The response of the builders endpoint, without the two flags that come from the store.

A state before Gloas gives the error with code 400. -/
def buildersResponse (state : BeaconState preset fork) (ids : List BuilderId)
    (filter : List BuilderStatus) : Except ErrorMessage ApiEnvelope := do
  if gloas : .glamsterdam ≤ fork then
    -- An entry with no JSON gives code 500.
    let entries ← (stateBuilders state gloas ids filter).mapM fun entry =>
      (entry.toJson fork).mapError fun _ => internalError "no JSON of an entry"
    return { data := .arr entries.toArray }
  -- The builders endpoint: 400 for a state before Gloas.
  else .error (beforeForkError "builders" .glamsterdam)

end EthLib.Consensus.BeaconApi
