module

public import EthLib.Consensus.Proofs.HonestProposer
public import EthLib.Engine.Proofs.ConsensusRoute
public import EthLib.Engine.Proofs.Node.ProposalReplay
public import EthLib.Engine.Proofs.PreparePayload
import EthLib.Consensus.Proofs.Containers.Execution

/-!
# Proofs: the signed envelope of a served Gloas build

The [bid][bid] takes its payload fields, commitments and requests root from the [V6 response][get].

The envelope sends the same [V5 parameters][new] back to the chain that built the payload.

The conversion needs a preset with the 256-byte logs Bloom filter of the [V4 payload][payload].

[get]: https://github.com/ethereum/execution-apis/blob/074c220c6a19b89f5c75642c23a44e036c35a60c/src/engine/amsterdam.md#engine_getpayloadv6
[bid]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-7732.md#executionpayloadbid
[new]: https://github.com/ethereum/execution-apis/blob/074c220c6a19b89f5c75642c23a44e036c35a60c/src/engine/amsterdam.md#engine_newpayloadv5
[payload]: https://github.com/ethereum/execution-apis/blob/074c220c6a19b89f5c75642c23a44e036c35a60c/src/engine/amsterdam.md#executionpayloadv4
-/

@[expose] public section

namespace EthLib.Engine

open EthLib.Base EthLib.Consensus EthLib.Serialization.Ssz
open EthLib.Cryptography.Bls EthLib.Cryptography.Kzg
open EthLib.Execution.Blocks (BlockChain)

variable {preset : Preset} {r : GetPayloadResponse} {gloas : .glamsterdam ≤ r.stored.fork}

namespace GetPayloadResponse

/-- The fields of a V6 response fit the SSZ types of the preset. -/
structure GloasBounds (r : GetPayloadResponse) (preset : Preset)
    (gloas : .glamsterdam ≤ r.stored.fork) : Prop where
  /-- The extra data fits. -/
  extra : r.payload.extraData.size ≤ preset.MAX_EXTRA_DATA_BYTES.toNat
  /-- The transactions fit in their list. -/
  transactions : r.payload.transactions.length ≤ preset.MAX_TRANSACTIONS_PER_PAYLOAD.toNat
  /-- The withdrawals fit in their list. -/
  withdrawals : (r.payload.withdrawals (Nat.le_trans (by decide) gloas)).length ≤
    preset.MAX_WITHDRAWALS_PER_PAYLOAD.toNat
  /-- The commitments fit in the bid. -/
  commitments : r.stored.bundle.commitments.length ≤ preset.MAX_BLOB_COMMITMENTS_PER_BLOCK.toNat

/-- The bid takes the commitments of the returned bundle in order. -/
def consensusCommitments (r : GetPayloadResponse) {gloas : .glamsterdam ≤ r.stored.fork}
    (fits : r.GloasBounds preset gloas) : BlobKZGCommitments preset r.stored.fork :=
  { data := r.stored.bundle.commitments.toArray
    bound := withinBound_forkLimit_same (by simpa using fits.commitments) }

/-- The consensus V4 payload of the response, with the access list and slot of the build. -/
def consensusPayload (r : GetPayloadResponse) {gloas : .glamsterdam ≤ r.stored.fork}
    -- The preset has the 256-byte logs Bloom filter of the V4 payload.
    (bloom : preset.BYTES_PER_LOGS_BLOOM.toNat = 256)
    (fits : r.GloasBounds preset gloas) : Consensus.ExecutionPayload preset r.stored.fork :=
  let p := r.payload
  { parentHash := p.parentHash, feeRecipient := p.feeRecipient, stateRoot := p.stateRoot
    receiptsRoot := p.receiptsRoot, logsBloom := p.logsBloom.cast bloom.symm
    prevRandao := p.prevRandao, blockNumber := p.blockNumber, gasLimit := p.gasLimit
    gasUsed := p.gasUsed, timestamp := p.timestamp
    extraData := { data := p.extraData.data, bound := fits.extra }
    baseFeePerGas := p.baseFeePerGas, blockHash := p.blockHash
    -- From Gloas the list keeps its count limit and each transaction has no byte limit.
    transactions := {
      data := p.transactions.toArray.map fun tx =>
        { data := tx.data, bound := by simp [forkLimit, gloas, withinBound] }
      bound := withinBound_forkLimit_same (by simpa [p] using fits.transactions) }
    withdrawals := fun capella => {
      data := (p.withdrawals capella).toArray.map fun w =>
        { index := w.index, validatorIndex := w.validatorIndex
          address := w.address, amount := w.amount }
      bound := withinBound_forkLimit_same (by simpa [p] using fits.withdrawals) }
    blobGasUsed := p.blobGasUsed, excessBlobGas := p.excessBlobGas
    blockAccessList := fun h => { data := (r.stored.built.blockAccessList h).data }
    slotNumber := r.stored.built.block.header.slotNumber }

/-- Reading the withdrawals back on the execution layer preserves every entry. -/
private theorem withdrawals_consensusPayload {bloom : preset.BYTES_PER_LOGS_BLOOM.toNat = 256}
    (fits : r.GloasBounds preset gloas) (capella : .shapella ≤ r.stored.fork) :
    ((r.consensusPayload bloom fits).withdrawals capella).data.toList.map executionWithdrawal =
      r.payload.withdrawals capella := by
  simp [consensusPayload, Function.comp_def, executionWithdrawal]

/-- The request of an envelope writes the V5 parameters of the response. -/
theorem newPayloadRequestJson_of_consensusPayload
    -- Assumed: the preset has the 256-byte logs Bloom filter of the V4 payload.
    (bloom : preset.BYTES_PER_LOGS_BLOOM.toNat = 256)
    -- Assumed: the response fits the preset.
    (fits : r.GloasBounds preset gloas)
    -- The envelope to check.
    {envelope : ExecutionPayloadEnvelope preset r.stored.fork}
    -- The envelope carries the payload of the response.
    (payload : envelope.payload = r.consensusPayload bloom fits)
    -- Assumed: the consensus layer decodes the requests of the response.
    (decoded : getExecutionRequests r.stored.built.requests = .ok envelope.executionRequests)
    -- The envelope names the parent beacon block of the build.
    (parent : envelope.parentBeaconBlockRoot =
      r.stored.built.block.header.parentBeaconBlockRoot (Nat.le_trans (by decide) gloas)) :
    -- The request uses the versioned hashes of the commitments in the bid.
    ∀ bound, newPayloadRequestJson (envelope.newPayloadRequest
      (r.consensusCommitments fits).data bound) = some (Node.proposalParams r 5) := by
  intro bound
  have deneb : .dencun ≤ r.stored.fork := Nat.le_trans (by decide) gloas
  have capella : .shapella ≤ r.stored.fork := Nat.le_trans (by decide) gloas
  have electra : .pectra ≤ r.stored.fork := Nat.le_trans (by decide) gloas
  -- Each nonempty request list writes its original type byte and data.
  have listed := getExecutionRequests_eq_ok_iff.mp decoded
  have txs : beaconTransactions (r.consensusPayload bloom fits) = r.payload.transactions := by
    simp [beaconTransactions, consensusPayload, Function.comp_def]
  simp [newPayloadRequestJson, newPayloadVersion, ExecutionPayloadEnvelope.newPayloadRequest,
    NewPayloadRequest.requestsList, payload, parent, anyPayloadOf, bloom, txs,
    withdrawals_consensusPayload, sinceValue, gloas, deneb, capella, electra, listed,
    Json.AnyPayload.atFork, Json.sinceOfOption, Node.proposalParams, consensusCommitments,
    bind, Except.bind, pure, Except.pure, Except.toOption, Option.bind_some,
    show Fork.shapella ≤ .dencun by decide]
  simp [consensusPayload, newPayloadParamsJson, Json.executionPayloadV4Json,
    Json.executionPayloadFields, deneb, capella, show Fork.shapella ≤ .dencun by decide]
  rfl

end GetPayloadResponse

variable {chain : BlockChain} {setup : TrustedSetup} {builds : PayloadStore} {pid : PayloadId}
  {attributes : PayloadAttributes r.stored.fork} {choices : BuildChoices}
  {transactions : List Execution.Transactions.Transaction}
  {transition : TransitionConfiguration} {totalDifficulty : Nat}

/-- A V6 response from a build carries its inputs, and the chain of the build validates it. -/
private theorem valid_of_served_build
    -- The build succeeds with the choices and transactions that produced the stored block.
    (built : buildPayload chain attributes choices transactions = .ok r.stored.built)
    -- The engine returns that build.
    (served : getPayload chain.config setup builds 6 pid = .ok r)
    -- The parent passes the terminal check.
    (terminal : ∀ parent, chain.recent.getLast? = some parent →
      passesTerminalCheck transition totalDifficulty parent = true) :
    -- The payload names the parent of the build.
    r.payload.parentHash = r.stored.built.block.header.parentHash ∧
      -- Its time is the time of the attributes.
      r.payload.timestamp = attributes.timestamp ∧
      -- It carries the withdrawals of the attributes.
      r.payload.withdrawals = attributes.withdrawals ∧
      -- The chain validates the returned payload.
      ∃ answer, newPayloadOnChain transition totalDifficulty chain 5 (Node.proposalParams r 5) =
        .ok answer ∧ answer.payloadStatus.status = .valid := by
  obtain ⟨-, -, version, -, -, encoded, -⟩ := of_getPayload_eq_ok served
  have paris := ((acceptsGetPayloadFork_eq_true_iff _ _).mp version).2.2.1
  simp only [payloadOfBlock, paris, dite_true] at encoded
  have ofBlock := (Option.filter_eq_some_iff.mp encoded).1
  -- The stored requests, access list and slot recover the very block that ran.
  have round := toBlock_of_buildPayload built paris ofBlock
  have checked := checkNewPayload_of_getPayload (version' := 5) served round version
  have valid := newPayloadOnChain_of_buildPayload checked built rfl terminal
  obtain ⟨time, -, withdrawals, -⟩ := buildPayload_fields built
  refine ⟨?_, UInt64.toNat_inj.mp
    ((ExecutionPayload.toBlock_number_timestamp round).2.symm.trans time), ?_, _, valid, rfl⟩
  -- The payload form copies the parent hash and withdrawals directly from the block.
  all_goals
    simp only [ExecutionPayload.ofBlock, Option.bind_eq_bind, Option.bind_eq_some_iff,
      pure, Option.some.injEq] at ofBlock
    obtain ⟨_, -, _, -, _, -, _, -, _, -, _, -, _, -, same⟩ := ofBlock
    rw [← same]
  exact withdrawals

/-- The signed envelope of a served Gloas build passes verification on the chain of the build. -/
theorem verifyExecutionPayloadEnvelope_of_getPayload
    -- The preparation state, store, head, proposer inputs and update.
    {config : Config} {checks : SignatureChecks} {store : Store preset r.stored.fork}
    {head : ForkChoiceNode} {state post : BeaconState preset r.stored.fork}
    {safe finalized : Hash32} {feeRecipient : ExecutionAddress} {targetGasLimit : UInt64}
    {update : ForkchoiceState}
    -- The requests, the bid inputs, the block and the signed envelope.
    {requests : ExecutionRequests preset r.stored.fork} {slot : Slot} {recipient : ExecutionAddress}
    {builderIndex : BuilderIndex} {value : Gwei} {block : BeaconBlock preset r.stored.fork}
    {envelope : ExecutionPayloadEnvelope preset r.stored.fork} {key : Signatures.SecretKey}
    {signature : BLSSignature}
    -- The proposer prepares the update and its attributes.
    (prepared : prepareExecutionPayloadGloas config checks store head state gloas safe finalized
      feeRecipient targetGasLimit = .ok (update, attributes))
    -- Assumed: the chain ends at the execution head selected by the proposer.
    (selected : ∀ parent, chain.recent.getLast? = some parent →
      parent.header.hash = .ok update.headBlockHash)
    -- Assumed: that parent passes the terminal check.
    (terminal : ∀ parent, chain.recent.getLast? = some parent →
      passesTerminalCheck transition totalDifficulty parent = true)
    -- The build uses the prepared attributes, with any transactions, none included.
    (built : buildPayload chain attributes choices transactions = .ok r.stored.built)
    -- The engine serves the build at version 6.
    (served : getPayload chain.config setup builds 6 pid = .ok r)
    -- Assumed: the preset has the 256-byte logs Bloom filter of the V4 payload.
    (bloom : preset.BYTES_PER_LOGS_BLOOM.toNat = 256)
    -- Assumed: the response fits the preset.
    (fits : r.GloasBounds preset gloas)
    -- Assumed: the consensus layer decodes the served request lists.
    (decoded : getExecutionRequests r.stored.built.requests = .ok requests)
    -- The block carries the bid made from the response.
    (bid : getExecutionPayloadBid state (r.consensusPayload bloom fits) requests
      (r.consensusCommitments fits) slot recipient builderIndex value =
        .ok (block.body.signedExecutionPayloadBid gloas).message)
    -- Assumed: the hashes of the latest bid differ.
    (distinct : (state.latestExecutionPayloadBid gloas).blockHash ≠
      (state.latestExecutionPayloadBid gloas).parentBlockHash)
    -- On a full parent the block carries the requests of the stored parent envelope.
    (parentRequests : update.headBlockHash = (state.latestExecutionPayloadBid gloas).blockHash →
      ∀ previous, (store.payloads gloas)[head.root]? = some previous →
        block.body.parentExecutionRequests gloas = previous.executionRequests)
    -- The block passes processing from the preparation state.
    (processed : processBlock config checks (executionEngine chain) state block = .ok post)
    -- It commits to the state after processing.
    (committed : SszType.hashTreeRoot post = .ok block.stateRoot)
    -- The envelope reveals the same payload and requests.
    (revealed : getExecutionPayloadEnvelope block gloas (r.consensusPayload bloom fits) requests =
      .ok envelope)
    -- Assumed: the signer owns the key of the builder or self-building proposer.
    (owned : envelopeSignerKey post gloas envelope.builderIndex = .ok (Signatures.skToPk key))
    -- The signer signs the envelope on the state after the block.
    (signedBy : getExecutionPayloadEnvelopeSignature config post envelope key = .ok signature) :
    -- The signature, bid, slot and execution checks all pass on the chain of the build.
    verifyExecutionPayloadEnvelope config .bls (executionEngine chain) post gloas
      { message := envelope, signature } = .ok () := by
  obtain ⟨parent, time, paid, answer, valid, status⟩ := valid_of_served_build built served terminal
  obtain ⟨-, -, -, root, slotNumber, -, -, -, last, recent, hashed, -⟩ :=
    buildPayload_fields built
  obtain ⟨-, -, bidParent, -, -, -, -, -, -, -, -, commitments⟩ :=
    getExecutionPayloadBid_eq_ok_iff.mp bid
  -- The bid names the selected execution head, since the build used the last block.
  have onHead := bidParent.trans (parent.trans (Except.ok.inj (hashed.symm.trans
    (selected last recent))))
  obtain ⟨-, payload, requestLists, -, beacon⟩ := getExecutionPayloadEnvelope_eq_ok_iff.mp revealed
  have fit := envelopePayloadForSlot_of_prepareExecutionPayloadGloas (envelope := envelope)
    prepared distinct onHead parentRequests processed (by rw [payload]; exact time)
    (by rw [payload]; exact congrFun slotNumber gloas)
    (by rw [payload, GetPayloadResponse.withdrawals_consensusPayload, paid])
    (Withdrawals.sized_of_ge gloas _)
  -- The parent and header steps link the beacon parent to the root in the same build.
  obtain ⟨_, _, _, _, parented, headed, -⟩ :=
    payloadExpectedWithdrawals_processBlock gloas processed
  have beaconRoot := parentRoot_of_prepareExecutionPayloadGloas prepared distinct onHead
    parentRequests parented headed (Nat.le_trans (by decide) gloas)
  have params := GetPayloadResponse.newPayloadRequestJson_of_consensusPayload bloom fits payload
    (by rw [requestLists]; exact decoded) (by rw [beacon, beaconRoot, root])
  -- Processing records the commitments of the bid in the state used by verification.
  rw [← commitments, ← latestExecutionPayloadBid_processBlock gloas processed] at params
  -- The valid answer comes from running the built block on this chain.
  have accepted : ∀ bound, (executionEngine chain).verifyAndNotifyNewPayload
      (envelope.newPayloadRequest (post.latestExecutionPayloadBid gloas).blobKzgCommitments.data
        bound) = .ok true := by
    intro bound
    apply (newPayloadOnChain_valid_iff_accepts (Nat.le_trans (by decide) gloas) terminal).mp
    exact ⟨_, answer, params bound, by simpa [newPayloadVersion, gloas] using valid, status⟩
  exact verifyExecutionPayloadEnvelope_of_payloadForSlot gloas bid processed committed revealed fit
    accepted owned signedBy

end EthLib.Engine
