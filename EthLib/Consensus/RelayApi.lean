module

public import EthLib.Consensus.BeaconApi.Spelling
public import EthLib.Consensus.BuilderApi.Bid
public import EthLib.Consensus.Containers.RelayApi
public import EthLib.Serialization.Ssz.Codec.HexBytes

/-!
# `Consensus.RelayApi`

What a relay keeps from the blocks that builders submit, and the bid that it serves from one.

A new signed submission replaces the previous one of the same builder key, even if worth less.

The [submission endpoint] states this rule.

The rule names no slot, so a store here holds the submissions for one slot, and ignores others.

From Bellatrix to Fulu, the relay serves the header of the payload as a bid of the Builder API.

From Deneb the bid carries the commitments to the blobs, by the [Deneb relaying rules].

From Electra it also carries the requests of the submission, by the [Electra bid].

A relay lists for builders the registered proposers of the current and next epoch.

Each entry holds a slot, the index of its proposer and its signed registration: [`responses.yaml`].

A slot whose proposer has no registration has no entry, by [`validators.yaml`].

The source says "scheduled to propose", but not how a relay learns that proposer schedule.

So the rule here holds for any proposer schedule, and from Fulu the lookahead gives one: [EIP-7917].

The data API lists the [delivered payloads] and the [received bids].

Their entries have the types of [`bids.yaml`].

The limit and the cursor of a query are not modelled here.

The JSON of a received bid is that of its bid, plus the two timestamps as strings.

This library writes each timestamp in decimal, as the example of [`misc.yaml`] does.

Delivered payloads may also be sorted by value, lowest or highest first, as [`misc.yaml`] says.

[submission endpoint]: https://github.com/flashbots/relay-specs/blob/a4e0a50d9d46bfe881fd74cc7e0db366371f4eed/apis/relay/builder/blocks.yaml
[Deneb relaying rules]: https://github.com/ethereum/builder-specs/blob/fdd16ac22577b012460588fef7c9e3e5f816c320/specs/deneb/builder.md#bidding
[Electra bid]: https://github.com/ethereum/builder-specs/blob/fdd16ac22577b012460588fef7c9e3e5f816c320/specs/electra/builder.md#builderbid
[`validators.yaml`]: https://github.com/flashbots/relay-specs/blob/a4e0a50d9d46bfe881fd74cc7e0db366371f4eed/apis/relay/builder/validators.yaml
[`responses.yaml`]: https://github.com/flashbots/relay-specs/blob/a4e0a50d9d46bfe881fd74cc7e0db366371f4eed/types/responses.yaml
[EIP-7917]: https://eips.ethereum.org/EIPS/eip-7917#specification
[delivered payloads]: https://github.com/flashbots/relay-specs/blob/a4e0a50d9d46bfe881fd74cc7e0db366371f4eed/apis/relay/data/proposer_payload_delivered.yaml
[received bids]: https://github.com/flashbots/relay-specs/blob/a4e0a50d9d46bfe881fd74cc7e0db366371f4eed/apis/relay/data/builder_blocks_received.yaml
[`bids.yaml`]: https://github.com/flashbots/relay-specs/blob/a4e0a50d9d46bfe881fd74cc7e0db366371f4eed/types/bids.yaml
[`misc.yaml`]: https://github.com/flashbots/relay-specs/blob/a4e0a50d9d46bfe881fd74cc7e0db366371f4eed/types/misc.yaml
-/

@[expose] public section

namespace EthLib.Consensus

open Base Cryptography.Bls Serialization.Ssz BuilderApi

variable {preset : Preset} {fork : Fork}

namespace RelayApi

/-- The latest submission of each builder for one slot. -/
structure SubmissionStore (preset : Preset) (fork : Fork) where
  /-- The slot of the submissions. -/
  slot : Slot
  /-- The submissions, latest first; a submission keeps at most one per builder key. -/
  entries : List (SubmitBlockRequest preset fork) := []

namespace SubmissionStore

/-- The submission kept for a builder key, if any. -/
def get (store : SubmissionStore preset fork) (pubkey : BLSPubkey) :
    Option (SubmitBlockRequest preset fork) :=
  store.entries.find? (·.message.builderPubkey = pubkey)

/-- The store after a submission.

It keeps the submission only when its builder key signed its bid trace.

The source does not require this check; EthLib adds it so that no one else replaces the entry.

It verifies the signing root under the domain of bids of the Builder API, which the source omits. -/
def submit (store : SubmissionStore preset fork) (config : Config) (checks : SignatureChecks)
    (request : SubmitBlockRequest preset fork) : SubmissionStore preset fork :=
  -- The rule names no slot, so the store holds one slot, and another slot leaves it as it was.
  if request.message.slot = store.slot then
    -- The builder key of the bid trace signed it, or the store keeps its previous entry.
    match verifyBuilderApiSignature config checks request.message request.message.builderPubkey
        request.signature with
    | .ok true =>
      -- A new submission overwrites the previous one of the same builder key.
      --
      -- It does so even when it is less profitable.
      { store with
        entries := request ::
          store.entries.filter (·.message.builderPubkey ≠ request.message.builderPubkey) }
    | _ => store
  else store

end SubmissionStore

/-! ## The validators that a relay lists -/

/-- An entry of the list of validators that a relay serves to builders.

It names a slot, the index of its proposer and the signed registration of that proposer. -/
structure ValidatorsResponseEntry where
  /-- The slot. -/
  slot : Slot
  /-- The index of the validator that proposes in the slot. -/
  validatorIndex : ValidatorIndex
  /-- The signed registration of that validator. -/
  entry : SignedValidatorRegistrationV1
  deriving DecidableEq

instance : SszType ValidatorsResponseEntry :=
  .container ["slot", "validator_index", "entry"]
    (fun e => (e.slot, e.validatorIndex, e.entry))
    (fun (slot, validatorIndex, entry) => { slot, validatorIndex, entry })

/-- The JSON writes the slot and the index as decimal strings, as `Uint64` values of the API. -/
instance : BeaconApi.ApiSpelling ValidatorsResponseEntry := .unmarked

/-- The list of validators that a relay serves to builders. -/
abbrev ValidatorsResponse := List ValidatorsResponseEntry

/-- Whether a slot lies in an epoch or in the next one. -/
def InTwoEpochs (preset : Preset) (epoch : Epoch) (slot : Slot) : Prop :=
  epoch.toNat * preset.SLOTS_PER_EPOCH.toNat ≤ slot.toNat ∧
    slot.toNat < (epoch.toNat + 2) * preset.SLOTS_PER_EPOCH.toNat

/-- Whether a list is what a relay serves for an epoch and the next, by a proposer schedule.

The proposer schedule gives the proposer of a slot, and the key map gives the key of a validator.

Every entry lies in the two epochs, and names the proposer of its slot and its registration.

Every slot of the two epochs whose proposer has a registration has exactly one entry. -/
structure ValidatorsResponse.Sound (preset : Preset)
    (proposerSchedule : Slot → Option ValidatorIndex)
    (keyOf : ValidatorIndex → Option BLSPubkey) (registry : Registry) (epoch : Epoch)
    (response : ValidatorsResponse) : Prop where
  /-- Each entry lies in the two epochs and names the proposer of its slot and its registration. -/
  listed : ∀ entry ∈ response, InTwoEpochs preset epoch entry.slot ∧
    proposerSchedule entry.slot = some entry.validatorIndex ∧
    ∃ key, keyOf entry.validatorIndex = some key ∧ registry.find? key = some entry.entry
  /-- Each slot of the two epochs whose proposer has a registration has exactly one entry. -/
  complete : ∀ slot index key signed, InTwoEpochs preset epoch slot →
    proposerSchedule slot = some index → keyOf index = some key → registry.find? key = some signed →
    response.countP (·.slot = slot) = 1

/-- The entries of a proposer schedule for a count of slots from a first slot, in slot order. -/
def scheduledEntries (proposerSchedule : Slot → Option ValidatorIndex)
    (keyOf : ValidatorIndex → Option BLSPubkey) (registry : Registry) (first count : Nat) :
    ValidatorsResponse :=
  (List.range count).filterMap fun offset =>
    -- A slot is a 64-bit integer, so a slot number of 2^64 or more has no entry.
    if fits : first + offset < 2 ^ 64 then do
      let slot : Slot := ⟨⟨first + offset, fits⟩⟩
      -- The validator with the duty to propose in the slot, by the proposer schedule.
      let index ← proposerSchedule slot
      -- Its signed registration: a slot without a registered validator is omitted.
      let key ← keyOf index
      let entry ← registry.find? key
      -- Each entry includes the slot and the validator with the duty.
      some { slot, validatorIndex := index, entry }
    else none

/-- From Fulu: the list of validators that a relay serves, by the lookahead of its state.

It covers the current and next epoch, in the order of the slots. -/
def validatorsResponse (state : BeaconState preset fork) (fulu : .fusaka ≤ fork)
    (registry : Registry) : ValidatorsResponse :=
  -- The validators scheduled to propose in the current and next epoch.
  scheduledEntries (lookaheadSchedule state fulu) (validatorPubkey? state) registry
    (currentEpochStart state) (2 * preset.SLOTS_PER_EPOCH.toNat)

/-! ## The data API -/

/-- A payload that a relay delivered to a proposer.

It is the bid trace with the number of the block and the number of its transactions.

A received bid adds two timestamps to it.

The source does not say which field of the payload each number comes from.

So both are fields of the entry, not values computed from the payload. -/
structure BidTraceV2 where
  /-- The bid trace. -/
  trace : BidTrace
  /-- The number of the block. -/
  blockNumber : UInt64
  /-- The number of transactions in the block. -/
  numTx : UInt64
  deriving DecidableEq

/-- The JSON holds the fields of the bid trace, the number of the block and the count, flat. -/
instance : SszType BidTraceV2 :=
  .container (BidTrace.names ++ ["block_number", "num_tx"])
    (fun b => (b.trace.slot, b.trace.parentHash, b.trace.blockHash, b.trace.builderPubkey,
      b.trace.proposerPubkey, b.trace.proposerFeeRecipient, b.trace.gasLimit, b.trace.gasUsed,
      b.trace.value, b.blockNumber, b.numTx))
    (fun (slot, parentHash, blockHash, builderPubkey, proposerPubkey, proposerFeeRecipient,
        gasLimit, gasUsed, value, blockNumber, numTx) =>
      { trace :=
          { slot
            parentHash
            blockHash
            builderPubkey
            proposerPubkey
            proposerFeeRecipient
            gasLimit
            gasUsed
            value }
        blockNumber
        numTx })

/-- The JSON writes the integers as decimal strings, as `Uint64` and `Uint256` values of the API. -/
instance : BeaconApi.ApiSpelling BidTraceV2 := .unmarked

/-- A bid that a relay received from a builder: a delivered payload entry with two timestamps.

The source gives each timestamp the type `Int64`, written as a string.

It names them but does not say what they measure. -/
structure BidTraceV2WithTimestamp where
  /-- The bid. -/
  bid : BidTraceV2
  /-- The timestamp under the key `timestamp`. -/
  timestamp : Int64
  /-- The timestamp under the key `timestamp_ms`. -/
  timestampMs : Int64
  deriving DecidableEq

namespace BidTraceV2WithTimestamp

/-- The JSON of a signed integer of 64 bits: its decimal digits, after a minus sign if negative. -/
def int64Json (x : Int64) : Lean.Json :=
  -- An Int64 of the API is a string, and EthLib writes it in decimal, as the example does.
  .str (toString x.toInt)

/-- The integer that a text spells as decimal digits, after a minus sign if negative.

Any text gives an integer, so the reader checks that writing it again gives the text back. -/
def decimalInt (text : String) : Int :=
  match text.toList with
  -- A minus sign negates the digits that follow.
  | '-' :: digits => -(Nat.ofDigitChars 10 digits 0 : Int)
  | digits => Nat.ofDigitChars 10 digits 0

/-- The signed integer of 64 bits that a JSON string holds.

Only the string that the writer gives is read, so any other spelling of the number is refused.

The relay source gives the value the type string, so a JSON number is refused as well.

The reader of an unsigned integer accepts a JSON number, by the mapping of SSZ to JSON. -/
def readInt64 : Lean.Json → Except Err Int64
  | .str text =>
    let i := decimalInt text
    -- The text that the writer gives for i, with -2^63 ≤ i < 2^63.
    if toString i = text ∧ -2 ^ 63 ≤ i ∧ i < 2 ^ 63 then .ok (Int64.ofInt i)
    else .error .typeMismatch
  -- The type of an Int64 of the API is string, so any other JSON value is refused.
  | _ => .error .typeMismatch

/-- The JSON object of a received bid: the object of the bid, with the two timestamps added. -/
def toJson (entry : BidTraceV2WithTimestamp) : Except Err Lean.Json := do
  -- The object of the bid, with its fields flat.
  let .obj fields ← BeaconApi.toApiJson entry.bid | throw .typeMismatch
  -- Then the two timestamps, each under its key.
  return .obj ((fields.insert "timestamp" (int64Json entry.timestamp)).insert "timestamp_ms"
    (int64Json entry.timestampMs))

/-- The received bid that a JSON object holds.

The reader takes the two timestamps out of the object, then reads the rest as a bid.

So, as for a bid, a key that the source does not declare is refused. -/
def ofJson (document : Lean.Json) : Except Err BidTraceV2WithTimestamp := do
  let .obj fields := document | throw .structNotAnObject
  -- The schema marks no field as required, and EthLib reads each one, as for the bid.
  let some timestamp := (document.getObjVal? "timestamp").toOption
    | throw (.missingField "timestamp")
  let some timestampMs := (document.getObjVal? "timestamp_ms").toOption
    | throw (.missingField "timestamp_ms")
  let bid ← BeaconApi.ofApiJson BidTraceV2 (.obj ((fields.erase "timestamp_ms").erase "timestamp"))
  return { bid, timestamp := ← readInt64 timestamp, timestampMs := ← readInt64 timestampMs }

end BidTraceV2WithTimestamp

/-- The order of the delivered payloads by their value: lowest first, or highest first. -/
inductive OrderBy where
  /-- Lowest value first. -/
  | ascending
  /-- Highest value first. -/
  | descending
  deriving DecidableEq, Repr

namespace OrderBy

/-- The string of an order in a query. -/
def name : OrderBy → String
  -- Ascending value, lowest value first.
  | .ascending => "value"
  -- Descending value, highest value first.
  | .descending => "-value"

/-- The order that a string names, if any. -/
def ofName? : String → Option OrderBy
  | "value" => some .ascending
  | "-value" => some .descending
  | _ => none

end OrderBy

/-- The filters of a query of delivered payloads; an absent filter keeps every payload. -/
structure DeliveredFilter where
  /-- The slot. -/
  slot : Option Slot := none
  /-- The hash of the block. -/
  blockHash : Option Hash32 := none
  /-- The number of the block. -/
  blockNumber : Option UInt64 := none
  /-- The key of the proposer. -/
  proposerPubkey : Option BLSPubkey := none
  /-- The key of the builder. -/
  builderPubkey : Option BLSPubkey := none

/-- Whether a filter keeps a delivered payload: each present filter equals its field. -/
def DeliveredFilter.keeps (filter : DeliveredFilter) (entry : BidTraceV2) : Bool :=
  -- Query arguments are used as filters: each one given keeps the entries with that field.
  filter.slot.all (· = entry.trace.slot) &&
    filter.blockHash.all (· = entry.trace.blockHash) &&
    filter.blockNumber.all (· = entry.blockNumber) &&
    filter.proposerPubkey.all (· = entry.trace.proposerPubkey) &&
    filter.builderPubkey.all (· = entry.trace.builderPubkey)

/-- The filters of a query of received bids; an absent filter keeps every bid. -/
structure ReceivedFilter where
  /-- The slot. -/
  slot : Option Slot := none
  /-- The hash of the block. -/
  blockHash : Option Hash32 := none
  /-- The number of the block. -/
  blockNumber : Option UInt64 := none
  /-- The key of the builder. -/
  builderPubkey : Option BLSPubkey := none

/-- Whether a filter keeps a received bid: each present filter equals its field. -/
def ReceivedFilter.keeps (filter : ReceivedFilter) (entry : BidTraceV2WithTimestamp) : Bool :=
  -- The source says so of delivered payloads only, and EthLib reads received bids the same way.
  filter.slot.all (· = entry.bid.trace.slot) &&
    filter.blockHash.all (· = entry.bid.trace.blockHash) &&
    filter.blockNumber.all (· = entry.bid.blockNumber) &&
    filter.builderPubkey.all (· = entry.bid.trace.builderPubkey)

/-- Delivered payloads, sorted by value in the given order. -/
def sortBy (order : OrderBy) (entries : List BidTraceV2) : List BidTraceV2 :=
  -- The source does not order payloads of equal value, and the stable sort keeps their order.
  match order with
  | .ascending => entries.mergeSort fun a b => a.trace.value ≤ b.trace.value
  | .descending => entries.mergeSort fun a b => b.trace.value ≤ a.trace.value

/-- The answer of a relay to a request for the registration of a key, by the data API.

The [source] answers 200 with the latest registration that the relay holds for the key.

It answers 400 with an error message when the key is missing or does not read.

It lists no answer for a key that the relay does not hold, so that case has no status here.

[source]: https://github.com/flashbots/relay-specs/blob/a4e0a50d9d46bfe881fd74cc7e0db366371f4eed/apis/relay/data/validator_registration.yaml
-/
inductive RegistrationAnswer where
  /-- Status 200, with the signed registration that the relay holds for the key. -/
  | found (signed : SignedValidatorRegistrationV1)
  /-- Status 400, with the error message. -/
  | badRequest (error : BeaconApi.ErrorMessage)
  /-- The relay holds no registration for the key, which the source answers in no way. -/
  | notHeld
  deriving DecidableEq

/-- The status of an answer, if the source gives one. -/
def RegistrationAnswer.status : RegistrationAnswer → Option Nat
  -- Success: 200, with the signed registration.
  | .found _ => some 200
  -- Error: 400, with an error message.
  | .badRequest _ => some 400
  -- The source lists no answer for a key that the relay does not hold.
  | .notHeld => none

/-- The answer of a relay to a request for the registration of a key.

The key is the text of the `pubkey` query parameter. -/
def getValidatorRegistration (registry : Registry) (pubkey : Option String) : RegistrationAnswer :=
  match pubkey with
  -- The parameter is required: without it, 400, with the message of the source's example.
  | none => .badRequest { code := 400, message := "missing pubkey argument", stacktraces := none }
  | some text =>
    -- A key is `0x` and 96 hex digits, so 48 bytes.
    match parseHexBytes 48 text with
    -- A key that does not read gets 400, with a message of EthLib's, since the source gives none.
    | none => .badRequest { code := 400, message := "invalid pubkey argument", stacktraces := none }
    | some key =>
      -- The latest registration that the relay holds for the key.
      match registry.find? ⟨key⟩ with
      | some signed => .found signed
      | none => .notHeld

/-! ## Block scoring -/

/-- From Deneb: the sum of the withdrawals of a payload to an address, in Wei. -/
def excludedWithdrawals (payload : ExecutionPayload preset fork) (deneb : .dencun ≤ fork)
    (feeRecipient : ExecutionAddress) : Nat :=
  let withdrawals := (payload.withdrawals (Nat.le_trans (by decide) deneb)).data.toList
  -- A withdrawal amount is in Gwei, and one Gwei is `10^9` Wei.
  ((withdrawals.filter (·.address = feeRecipient)).map (·.amount.toNat * 10 ^ 9)).sum

/-- From Deneb: whether the value of a bid is the payment of its builder to the fee recipient.

The [block scoring] rules define it, with the change of the recipient's balance over the payload.

[block scoring]: https://github.com/ethereum/builder-specs/blob/fdd16ac22577b012460588fef7c9e3e5f816c320/specs/deneb/builder.md#block-scoring-1
-/
def verifyBidValue (payload : ExecutionPayload preset fork) (deneb : .dencun ≤ fork)
    (feeRecipient : ExecutionAddress) (bidValue balanceDifference : U256) : Bool :=
  -- The withdrawals of the payload to the fee recipient are not part of the payment.
  let excluded := excludedWithdrawals payload deneb feeRecipient
  -- The payment is the balance difference less those withdrawals, as a 256-bit integer.
  --
  -- A subtraction below zero raises an error, so the check fails.
  excluded ≤ balanceDifference.toNat && balanceDifference.toNat - excluded == bidValue.toNat

end RelayApi

/-- From Bellatrix to Fulu: the bid that a relay serves from a submission, under a key.

It holds the header of the payload and the value of the bid trace, which it does not check.

From Deneb it holds the commitments of the blobs bundle, and from Electra the requests.

The relay source does not fix the key that signs the served bid, so it is an argument.

It fails when the header of the payload cannot be computed, which never happens. -/
def SubmitBlockRequest.bid (request : SubmitBlockRequest preset fork)
    (range : HasBuilderApi fork) (pubkey : BLSPubkey) : Except Err (BuilderBid preset fork) :=
  -- The header of the payload, the value of the bid trace as it is, and the key.
  getBid request.executionPayload request.message.value pubkey
    -- From Deneb: the commitments to the blobs of the payload, which the relay returns.
    (fun deneb => .ofSszList (request.blobsBundle ⟨deneb, range.2⟩).commitments)
    -- From Electra: the requests of the submission.
    (fun electra => request.executionRequests ⟨electra, range.2⟩)

/-- From Bellatrix to Fulu: whether the block scoring rule lets a relay serve a submission.

The relay rules hold only in that range, so other forks get no answer.

Other rules on serving are not checked here. -/
def SubmitBlockRequest.servable (request : SubmitBlockRequest preset fork)
    (_range : HasBuilderApi fork) (registration : ValidatorRegistrationV1)
    (balanceDifference : U256) : Bool :=
  -- The range is a hypothesis, since the relay rules name no other fork.
  --
  -- Before Bellatrix there is no payload, and from Gloas the Builder API deprecates registrations.
  --
  -- The caller passes the registration of the proposer of the slot, which is not checked here.
  --
  -- The balance difference is the change of its fee recipient over the payload.
  --
  -- From Deneb: a submission whose bid value fails the check must not be served.
  --
  -- The fee recipient is that of the registration, not the one that the builder writes.
  --
  -- That of the payload may be the builder's own address, when it pays with a transaction.
  if deneb : .dencun ≤ fork then
    RelayApi.verifyBidValue request.executionPayload deneb registration.feeRecipient
      request.message.value balanceDifference
  -- Before Deneb, the source sets no rule on the value.
  else true

end EthLib.Consensus
