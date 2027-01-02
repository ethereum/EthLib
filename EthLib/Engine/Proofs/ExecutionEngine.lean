module

public import EthLib.Consensus.Proofs.Containers.Bid
public import EthLib.Consensus.Proofs.Containers.Execution
public import EthLib.Consensus.Proofs.Transition.Execution
public import EthLib.Consensus.Transition.Payload
public import EthLib.Engine.ExecutionEngine
public import EthLib.Engine.Proofs.Block
public import EthLib.Engine.Proofs.Json
public import EthLib.Execution.Proofs.Blocks.Header
public import EthLib.Execution.Proofs.Blocks.Roots
public import EthLib.Serialization.Proofs.Ssz.Typed.Bounds

/-!
# Proofs: the execution layer of the beacon chain

The execution layer built from the checks of `engine_newPayload` answers from the payload's block.

It accepts a request exactly when the payload has a block at the active fork of the chain.

The beacon chain calls a version of the method at each fork from Bellatrix to Gloas.
-/

public section

namespace EthLib.Engine

open EthLib.Base
open EthLib.Execution.Blocks (Block BlockChain stateTransition)
open EthLib.Execution.Transactions (Transaction decodeTransaction)

variable {preset : Consensus.Preset} {fork : Fork}

/-- Each byte array of a list whose transactions decode has at least one byte. -/
theorem size_pos_of_decodeTransactions {f : Fork} {index : Nat} {bytes : List ByteArray}
    {txs : List Transaction} (h : decodeTransactions f index bytes = .ok txs) :
    ∀ b ∈ bytes, 0 < b.size := by
  -- Each transaction decodes; its index only labels the error of its step.
  obtain ⟨_, each⟩ := (eq_ok_iff_of_indexed_recursion
    (step := fun index bytes =>
      (decodeTransaction f bytes).mapError (.invalidTransaction index))
    (fun _ => rfl) fun _ _ _ => rfl).mp h
  intro b mem
  obtain ⟨k, inside, rfl⟩ := List.getElem_of_mem mem
  have decoded := mapError_ok_iff.mp (each k inside)
  unfold decodeTransaction at decoded
  split at decoded
  · assumption
  · cases decoded

/-- The transactions of the block of a payload are those of the payload, decoded at its fork. -/
theorem decodeTransactions_of_toBlock {f : Fork}
    {p : ExecutionPayload f} {beacon : Since .dencun f Hash32}
    {requests : Since .pectra f (List ByteArray)} {accessList : Since .glamsterdam f ByteArray}
    {slot : Since .glamsterdam f UInt64} {b : Block f Transaction}
    (h : p.toBlock beacon requests accessList slot = .ok b) :
    decodeTransactions f 0 p.transactions = .ok b.transactions := by
  simp only [ExecutionPayload.toBlock, ExecutionPayload.toBlockUnchecked, bind_ok_iff] at h
  obtain ⟨_, ⟨txs, decoded, _, _, _, _, _, _, built⟩, _, _, result⟩ := h
  cases built
  cases result
  exact decoded

/-- A payload at a fork keeps the transactions of the structure that it comes from. -/
theorem atFork_transactions {any : Json.AnyPayload} {f : Fork} {q : ExecutionPayload f}
    (h : any.atFork f = .ok q) : q.transactions = any.common.transactions := by
  simp only [Json.AnyPayload.atFork, bind_ok_iff] at h
  obtain ⟨_, _, _, _, _, _, result⟩ := h
  cases result
  rfl

/-- The structure of a payload of the beacon chain holds its transactions. -/
theorem common_transactions {p : Consensus.ExecutionPayload preset fork} {any : Json.AnyPayload}
    (h : anyPayloadOf p = some any) : any.common.transactions = beaconTransactions p := by
  unfold anyPayloadOf at h
  split at h
  · cases h
    rfl
  · cases h

/-- A payload of the beacon chain has a block exactly when each of its steps succeeds. -/
theorem payloadBlock_eq_some_iff
    -- A chain configuration, a payload `p`, its parent beacon root and its request lists.
    {config : ChainConfig}
    {p : Consensus.ExecutionPayload preset fork} {root : Since .dencun fork Consensus.Root}
    {requests : Since .pectra fork (List ByteArray)}
    -- A fork `f` of the execution layer and a block `b` at that fork.
    {f : Fork}
    {b : Execution.Blocks.Block f Execution.Transactions.Transaction} :
    -- The block of the payload is `b`, at the fork `f`.
    payloadBlock config p root requests = some ⟨f, b⟩ ↔
      -- The payload has a structure `any` of the Engine API.
      ∃ any, anyPayloadOf p = some any ∧
        -- The active fork of the configuration at the number and timestamp of `p` is `f`.
        config.activeFork p.blockNumber.toNat p.timestamp.toNat = some f ∧
        -- The version of the method that the beacon chain calls takes payloads of `f`.
        acceptsNewPayloadFork (newPayloadVersion fork) f = true ∧
        -- Some payload, root, request lists, access list and slot at `f` exist.
        ∃ (payload : ExecutionPayload f) (beacon : Since .dencun f Hash32)
          (lists : Since .pectra f (List ByteArray)) (accessList : Since .glamsterdam f ByteArray)
          (slot : Since .glamsterdam f UInt64),
          -- The structure has exactly the fields of `f`, and reads as `payload`.
          any.atFork f = .ok payload ∧
          -- The parent beacon root is present exactly when `f` is Dencun or later, as `beacon`.
          Json.sinceOfOption "parentBeaconBlockRoot" (sinceValue root) = .ok beacon ∧
          -- The request lists are present exactly when `f` is Pectra or later, as `lists`.
          Json.sinceOfOption "executionRequests" (sinceValue requests) = .ok lists ∧
          -- The access list is present exactly when `f` is Glamsterdam or later, as `accessList`.
          Json.sinceOfOption "blockAccessList"
            ((sinceValue p.blockAccessList).map fun list => ⟨list.data⟩) = .ok accessList ∧
          -- The slot is present exactly when `f` is Glamsterdam or later, as `slot`.
          Json.sinceOfOption "slotNumber" (sinceValue p.slotNumber) = .ok slot ∧
          -- With those values, the payload builds `b`, and its header hashes to its block hash.
          payload.toBlock beacon lists accessList slot = .ok b := by
  unfold payloadBlock
  constructor
  · intro h
    cases hAny : anyPayloadOf p with
    | none => simp [hAny] at h
    | some any =>
    cases hActive : config.activeFork p.blockNumber.toNat p.timestamp.toNat with
    | none => simp [hAny, hActive] at h
    | some active =>
    simp only [hAny, hActive, Option.bind_eq_bind, Option.bind_some] at h
    split at h
    · rename_i hAccepted
      simp only [Option.bind_eq_some_iff] at h
      obtain ⟨payload, hPayload, beacon, hBeacon, lists, hLists, accessList, hAccess, slot, hSlot,
        block, hBlock, result⟩ := h
      cases result
      exact ⟨any, rfl, rfl, hAccepted, payload, beacon, lists, accessList, slot,
        toOption_eq_some hPayload, toOption_eq_some hBeacon, toOption_eq_some hLists,
        toOption_eq_some hAccess, toOption_eq_some hSlot, toOption_eq_some hBlock⟩
    · cases h
  · rintro ⟨any, hAny, hActive, hAccepted, payload, beacon, lists, accessList, slot, hPayload,
      hBeacon, hLists, hAccess, hSlot, hBlock⟩
    simp [hAny, hActive, hAccepted, hPayload, hBeacon, hLists, hAccess, hSlot, hBlock,
      Except.toOption]

/-- The transactions of the block of a payload of the beacon chain are those of the payload. -/
theorem decodeTransactions_of_payloadBlock {config : ChainConfig}
    {p : Consensus.ExecutionPayload preset fork} {root : Since .dencun fork Consensus.Root}
    {requests : Since .pectra fork (List ByteArray)} {f : Fork} {b : Block f Transaction}
    (h : payloadBlock config p root requests = some ⟨f, b⟩) :
    decodeTransactions f 0 (beaconTransactions p) = .ok b.transactions := by
  unfold payloadBlock at h
  cases hAny : anyPayloadOf p with
  | none => simp [hAny] at h
  | some any =>
  cases hActive : config.activeFork p.blockNumber.toNat p.timestamp.toNat with
  | none => simp [hAny, hActive] at h
  | some active =>
  simp only [hAny, hActive, Option.bind_eq_bind, Option.bind_some] at h
  split at h
  · simp only [Option.bind_eq_some_iff] at h
    obtain ⟨payload, hPayload, beacon, -, lists, -, accessList, -, slot, -, block, hBlock,
      result⟩ := h
    cases result
    have decoded := decodeTransactions_of_toBlock (toOption_eq_some hBlock)
    rwa [atFork_transactions (toOption_eq_some hPayload), common_transactions hAny] at decoded
  · cases h

/-- A payload of the beacon chain with a block holds no transaction of no bytes. -/
theorem hasEmptyTransaction_of_payloadBlock {config : ChainConfig}
    {p : Consensus.ExecutionPayload preset fork} {root : Since .dencun fork Consensus.Root}
    {requests : Since .pectra fork (List ByteArray)} {f : Fork} {b : Block f Transaction}
    (h : payloadBlock config p root requests = some ⟨f, b⟩) :
    p.hasEmptyTransaction = false := by
  have pos := size_pos_of_decodeTransactions (decodeTransactions_of_payloadBlock h)
  simp only [beaconTransactions, List.mem_map, Array.mem_toList_iff] at pos
  simp only [Consensus.ExecutionPayload.hasEmptyTransaction, Array.any_eq_false']
  intro tx mem empty
  have := pos _ ⟨tx, mem, rfl⟩
  simp only [ByteArray.size] at this
  simp only [Array.isEmpty_iff_size_eq_zero] at empty
  omega

/-- The execution layer accepts a payload request exactly when the payload has a block. -/
theorem executionEngine_accepts_iff
    -- A chain of the execution layer and a payload request of the beacon chain.
    {chain : BlockChain}
    {request : Consensus.NewPayloadRequest preset fork} :
    -- The execution layer of the beacon chain on that chain accepts the request.
    (executionEngine chain).verifyAndNotifyNewPayload request = .ok true ↔
      -- The request lists are well formed, as `requests`, and some fork `f` and block `b` exist.
      ∃ requests, request.requestsList = .ok requests ∧ ∃ f b,
        -- The block of the payload, at the active fork of the chain, is `b` at `f`.
        payloadBlock chain.config request.executionPayload request.parentBeaconBlockRoot
          requests = some ⟨f, b⟩ ∧
        -- From Dencun, the blob transactions of `b` carry the versioned hashes of the request.
        (∀ deneb : .dencun ≤ fork, b.blobVersionedHashes =
          (request.versionedHashes deneb).data.toList) ∧
        -- The block passes the state transition of the chain, without the seal check.
        ∃ post, stateTransition chain b (checkSeal := false) = .ok post := by
  unfold executionEngine
  rw [Consensus.ExecutionEngine.verifyAndNotifyNewPayload_default,
    Consensus.verifyAndNotify_ok_true_iff]
  constructor
  · rintro ⟨requests, found, -, -, hashes, notified⟩
    cases hBlock : payloadBlock chain.config request.executionPayload
        request.parentBeaconBlockRoot requests with
    | none => simp [hBlock] at notified
    | some block =>
      obtain ⟨f, b⟩ := block
      simp only [hBlock] at notified
      refine ⟨requests, found, f, b, hBlock, fun deneb => ?_, ?_⟩
      · simpa [found, hBlock, sinceValue, deneb] using hashes deneb
      · cases transition : stateTransition chain b (checkSeal := false) with
        | error => simp [transition, Except.toBool] at notified
        | ok post => exact ⟨post, rfl⟩
  · rintro ⟨requests, found, f, b, hBlock, hashes, post, transition⟩
    refine ⟨requests, found, hasEmptyTransaction_of_payloadBlock hBlock, ?_, fun deneb => ?_, ?_⟩
    · simp [hBlock]
    · simp [found, hBlock, sinceValue, deneb, hashes deneb]
    · simp [hBlock, transition, Except.toBool]

/-- From Bellatrix to Fulu, the execution layer of a chain accepts a block's request as follows. -/
theorem executionEngine_accepts_newPayloadRequest_iff
    -- A chain of the execution layer, a beacon state and the body of a beacon block.
    {chain : BlockChain}
    {state : Consensus.BeaconState preset fork} {body : Consensus.BeaconBlockBody preset fork}
    -- The fork is Bellatrix or later, and before Glamsterdam.
    {bellatrix : .bellatrix ≤ fork ∧ fork < .glamsterdam} :
    -- The execution layer of the beacon chain accepts the payload request of the body.
    (executionEngine chain).verifyAndNotifyNewPayload (body.newPayloadRequest state bellatrix) =
        .ok true ↔
      -- Some request lists `requests` exist, from Pectra.
      ∃ requests : Since .pectra fork (List ByteArray),
        -- From Pectra, the requests of the body make the well-formed lists `requests`.
        (∀ electra : .pectra ≤ fork,
          Consensus.getExecutionRequestsList (body.executionRequests ⟨electra, bellatrix.2⟩) =
            .ok (requests electra)) ∧
        -- The payload of the body has a block `b` at a fork `f`, the active one of the chain.
        ∃ f b, payloadBlock chain.config (body.executionPayload bellatrix)
            -- From Dencun, the block reads the parent root of the state's latest block header.
            (fun _ => state.latestBlockHeader.parentRoot) requests = some ⟨f, b⟩ ∧
          -- From Dencun, the versioned hashes of `b` are those of the commitments, in their order.
          (∀ deneb : .dencun ≤ fork, b.blobVersionedHashes =
            (body.blobKzgCommitments ⟨deneb, bellatrix.2⟩).data.toList.map
              Consensus.commitmentVersionedHash) ∧
          -- The block passes the state transition of the chain, without the seal check.
          ∃ post, stateTransition chain b (checkSeal := false) = .ok post := by
  rw [executionEngine_accepts_iff]
  simp only [Consensus.NewPayloadRequest.requestsList_eq_ok_iff]
  refine exists_congr fun requests => and_congr Iff.rfl <| exists_congr fun f =>
    exists_congr fun b => and_congr Iff.rfl <| and_congr ?_ Iff.rfl
  exact forall_congr' fun deneb => by
    simp [Consensus.BeaconBlockBody.newPayloadRequest]

/-- From Bellatrix, the version of the method at a fork takes some fork. -/
theorem exists_acceptsNewPayloadFork_newPayloadVersion (low : .bellatrix ≤ fork) :
    ∃ f, acceptsNewPayloadFork (newPayloadVersion fork) f = true := by
  cases fork <;> first
    | exact absurd low (by decide)
    | exact ⟨.paris, by decide⟩
    | exact ⟨.dencun, by decide⟩
    | exact ⟨.pectra, by decide⟩
    | exact ⟨.glamsterdam, by decide⟩

/-- A payload with a block has it at a fork that the version of the method takes. -/
theorem acceptsNewPayloadFork_of_payloadBlock {config : ChainConfig}
    {p : Consensus.ExecutionPayload preset fork} {root : Since .dencun fork Consensus.Root}
    {requests : Since .pectra fork (List ByteArray)} {f : Fork} {b : Block f Transaction}
    (h : payloadBlock config p root requests = some ⟨f, b⟩) :
    acceptsNewPayloadFork (newPayloadVersion fork) f = true :=
  let ⟨_, _, _, accepted, _⟩ := payloadBlock_eq_some_iff.mp h
  accepted

/-- From Gloas, a payload with a block has a block of Amsterdam. -/
theorem fork_of_payloadBlock_of_gloas (gloas : .glamsterdam ≤ fork) {config : ChainConfig}
    {p : Consensus.ExecutionPayload preset fork}
    {root : Since .dencun fork Consensus.Root} {requests : Since .pectra fork (List ByteArray)}
    {f : Fork} {b : Block f Transaction} (h : payloadBlock config p root requests = some ⟨f, b⟩) :
    f = .glamsterdam := by
  have version : newPayloadVersion fork = 5 := by simp [newPayloadVersion, gloas]
  have accepted := acceptsNewPayloadFork_of_payloadBlock h
  rw [version] at accepted
  simpa [acceptsNewPayloadFork] using accepted

/-- The block of a payload of the beacon chain has the parent hash of the payload.

Its header hashes to the block hash of the payload. -/
theorem header_of_payloadBlock {config : ChainConfig}
    {p : Consensus.ExecutionPayload preset fork} {root : Since .dencun fork Consensus.Root}
    {requests : Since .pectra fork (List ByteArray)} {f : Fork}
    {b : Execution.Blocks.Block f Execution.Transactions.Transaction}
    (h : payloadBlock config p root requests = some ⟨f, b⟩) :
    b.header.parentHash = p.parentHash ∧ b.header.hash = .ok p.blockHash := by
  obtain ⟨any, hAny, -, -, payload, _, _, _, _, hPayload, -, -, -, -, hBlock⟩ :=
    payloadBlock_eq_some_iff.mp h
  -- The structure of the payload, and the payload at the fork, keep both hashes.
  have hp : payload.parentHash = p.parentHash ∧ payload.blockHash = p.blockHash := by
    unfold anyPayloadOf at hAny
    split at hAny
    · cases hAny
      simp only [Json.AnyPayload.atFork, bind_ok_iff] at hPayload
      obtain ⟨_, _, _, _, _, _, result⟩ := hPayload
      cases result
      exact ⟨rfl, rfl⟩
    · cases hAny
  -- The header of the block takes the parent hash of the payload.
  have hParent : b.header.parentHash = payload.parentHash := by
    have h' := hBlock
    simp only [ExecutionPayload.toBlock, ExecutionPayload.toBlockUnchecked,
      ExecutionPayload.toHeader, bind_ok_iff] at h'
    obtain ⟨_, ⟨_, -, _, -, _, -, _, ⟨_, -, built⟩, result⟩, _, -, final⟩ := h'
    cases final
    cases result
    cases built
    rfl
  -- The block hash check makes the hash of the header the block hash of the payload.
  exact ⟨hParent.trans hp.1, (ExecutionPayload.toBlock_shape hBlock).1.trans (by rw [hp.2])⟩

/-- From Gloas, the header of the block of a payload holds the slot number of the payload.

It also holds the Keccak-256 hash of the block access list of the payload. -/
theorem header_of_payloadBlock_of_gloas (gloas : .glamsterdam ≤ fork) {config : ChainConfig}
    {p : Consensus.ExecutionPayload preset fork} {root : Since .dencun fork Consensus.Root}
    {requests : Since .pectra fork (List ByteArray)} {b : Block .glamsterdam Transaction}
    (h : payloadBlock config p root requests = some ⟨.glamsterdam, b⟩) :
    b.header.slotNumber (Nat.le_refl _) = p.slotNumber gloas ∧
      b.header.blockAccessListHash (Nat.le_refl _) =
        Cryptography.Hash.Keccak.keccak256 ⟨(p.blockAccessList gloas).data⟩ := by
  obtain ⟨-, -, -, -, payload, beacon, lists, accessList, slot, -, -, -, hAcc, hSlot, hBlock⟩ :=
    payloadBlock_eq_some_iff.mp h
  have acc := Json.sinceValue_of_sinceOfOption hAcc
  have sl := Json.sinceValue_of_sinceOfOption hSlot
  have pa : sinceValue p.blockAccessList = some (p.blockAccessList gloas) := by
    simp [sinceValue, gloas]
  have ps : sinceValue p.slotNumber = some (p.slotNumber gloas) := by simp [sinceValue, gloas]
  rw [pa] at acc
  rw [ps] at sl
  have acc' : accessList (Nat.le_refl _) = ⟨(p.blockAccessList gloas).data⟩ := by
    simpa [sinceValue] using acc
  have sl' : slot (Nat.le_refl _) = p.slotNumber gloas := by simpa [sinceValue] using sl
  exact ⟨(ExecutionPayload.toBlock_slotNumber hBlock (Nat.le_refl _)).trans sl',
    (ExecutionPayload.toBlock_accessList hBlock (Nat.le_refl _)).2.trans (congrArg _ acc')⟩

/-- From Gloas, the execution layer accepts exactly the requests whose Amsterdam block passes. -/
theorem executionEngine_accepts_iff_of_gloas
    -- The fork is Glamsterdam or later.
    (gloas : .glamsterdam ≤ fork)
    -- A chain of the execution layer and a payload request of the beacon chain.
    {chain : BlockChain}
    {request : Consensus.NewPayloadRequest preset fork} :
    -- The execution layer of the beacon chain on that chain accepts the request.
    (executionEngine chain).verifyAndNotifyNewPayload request = .ok true ↔
      -- The request lists are well formed, as `requests`, and some Glamsterdam block `b` exists.
      ∃ requests, request.requestsList = .ok requests ∧ ∃ b : Block .glamsterdam Transaction,
        -- The block of the payload is `b` at Glamsterdam.
        payloadBlock chain.config request.executionPayload request.parentBeaconBlockRoot
          requests = some ⟨.glamsterdam, b⟩ ∧
        -- The blob transactions of `b` carry the versioned hashes of the request, in order.
        b.blobVersionedHashes =
          (request.versionedHashes (Nat.le_trans (by decide) gloas)).data.toList ∧
        -- The block passes the state transition of the chain, without the seal check.
        ∃ post, stateTransition chain b (checkSeal := false) = .ok post := by
  rw [executionEngine_accepts_iff]
  constructor
  · rintro ⟨requests, found, f, b, hBlock, hashes, post, transition⟩
    obtain rfl := fork_of_payloadBlock_of_gloas gloas hBlock
    exact ⟨requests, found, b, hBlock, hashes _, post, transition⟩
  · rintro ⟨requests, found, b, hBlock, hashes, post, transition⟩
    exact ⟨requests, found, _, b, hBlock, fun _ => hashes, post, transition⟩

/-! ## A payload at a fork -/

/-- A payload takes a fork exactly when its optional fields are present from their forks on.

The withdrawals must be present exactly from Shapella.

The two blob gas fields must be present exactly from Dencun.

The block access list and the slot number of version 4 are not part of the payload here.

The fork is not checked to be from Paris on. -/
theorem exists_atFork_iff {p : Json.AnyPayload} :
    (∃ q : ExecutionPayload fork, p.atFork fork = .ok q) ↔
      (p.withdrawals.isSome ↔ .shapella ≤ fork) ∧ (p.blobGasUsed.isSome ↔ .dencun ≤ fork) ∧
        (p.excessBlobGas.isSome ↔ .dencun ≤ fork) := by
  constructor
  · rintro ⟨q, h⟩
    simp only [Json.AnyPayload.atFork, bind_ok_iff] at h
    obtain ⟨w, hw, b, hb, e, he, -⟩ := h
    exact ⟨Json.exists_sinceOfOption_iff.mp ⟨w, hw⟩, Json.exists_sinceOfOption_iff.mp ⟨b, hb⟩,
      Json.exists_sinceOfOption_iff.mp ⟨e, he⟩⟩
  · rintro ⟨h1, h2, h3⟩
    obtain ⟨w, hw⟩ := Json.exists_sinceOfOption_iff (what := "withdrawals") |>.mpr h1
    obtain ⟨b, hb⟩ := Json.exists_sinceOfOption_iff (what := "blobGasUsed") |>.mpr h2
    obtain ⟨e, he⟩ := Json.exists_sinceOfOption_iff (what := "excessBlobGas") |>.mpr h3
    simp only [Json.AnyPayload.atFork, hw, hb, he, bind, Except.bind, pure, Except.pure]
    exact ⟨_, rfl⟩

/-- A payload at a fork reads back the optional fields of the structure that it comes from. -/
theorem sinceValue_of_atFork {p : Json.AnyPayload} {q : ExecutionPayload fork}
    (h : p.atFork fork = .ok q) :
    sinceValue q.withdrawals = p.withdrawals ∧ sinceValue q.blobGasUsed = p.blobGasUsed ∧
      sinceValue q.excessBlobGas = p.excessBlobGas := by
  simp only [Json.AnyPayload.atFork, bind_ok_iff] at h
  obtain ⟨w, hw, b, hb, e, he, h⟩ := h
  cases h
  exact ⟨Json.sinceValue_of_sinceOfOption hw, Json.sinceValue_of_sinceOfOption hb,
      Json.sinceValue_of_sinceOfOption he⟩

/-- From Capella, the block of a payload holds the withdrawals of the payload in order. -/
theorem withdrawals_of_payloadBlock {config : ChainConfig}
    -- A payload, its parent beacon root and its request lists.
    {payload : Consensus.ExecutionPayload preset fork} {root : Since .dencun fork Consensus.Root}
    {requests : Since .pectra fork (List ByteArray)}
    -- A fork of the execution layer and a block at that fork.
    {executionFork : Fork} {block : Block executionFork Transaction}
    -- Both forks are Capella or later, where payloads carry withdrawals.
    (capella : .shapella ≤ fork) (shapella : .shapella ≤ executionFork)
    -- The payload builds that block at that fork.
    (built : payloadBlock config payload root requests = some ⟨executionFork, block⟩) :
    -- The withdrawals of the block are those of the payload, converted one by one.
    block.withdrawals shapella =
      (payload.withdrawals capella).data.toList.map executionWithdrawal := by
  obtain ⟨any, structured, -, -, read, _, _, _, _, readOk, -, -, -, -, made⟩ :=
    payloadBlock_eq_some_iff.mp built
  have kept := (sinceValue_of_atFork readOk).1
  unfold anyPayloadOf at structured
  split at structured
  · cases structured
    simp only [ExecutionPayload.toBlock, ExecutionPayload.toBlockUnchecked, bind_ok_iff,
      Base.pure_eq_ok, Except.ok.injEq] at made
    obtain ⟨_, ⟨_, -, _, -, _, -, _, -, rfl⟩, -, -, rfl⟩ := made
    -- Both structures have withdrawals at these forks.
    simp only [sinceValue, dite_eq_left shapella, dite_eq_left capella] at kept
    exact Option.some.inj kept
  · cases structured

/-- From Pectra, the header of the block of a payload commits to the request lists sent with it. -/
theorem requestsHash_of_payloadBlock {config : ChainConfig}
    -- A payload, its parent beacon root and its request lists.
    {payload : Consensus.ExecutionPayload preset fork} {root : Since .dencun fork Consensus.Root}
    {requests : Since .pectra fork (List ByteArray)}
    -- A fork of the execution layer and a block at that fork.
    {executionFork : Fork} {block : Block executionFork Transaction}
    -- Both forks are Pectra or later, where the engine receives request lists.
    (pectra : .pectra ≤ fork) (prague : .pectra ≤ executionFork)
    -- The payload builds that block at that fork.
    (built : payloadBlock config payload root requests = some ⟨executionFork, block⟩) :
    -- The header's requests hash is the hash of the lists sent with the payload.
    block.header.requestsHash prague = Execution.Blocks.requestsHash (requests pectra) := by
  obtain ⟨-, -, -, -, _, _, lists, _, _, -, -, given, -, -, made⟩ :=
    payloadBlock_eq_some_iff.mp built
  have same := Json.sinceValue_of_sinceOfOption given
  simp only [sinceValue, dite_eq_left prague, dite_eq_left pectra, Option.some.injEq] at same
  rw [ExecutionPayload.toBlock_requestsHash made prague, same]

/-- Two structures that give one payload at some fork give the same result at every fork.

The payload at a fork reads only the common fields and the optional fields, never the version. -/
theorem atFork_eq_of_atFork {p₁ p₂ : Json.AnyPayload} {f : Fork} {q : ExecutionPayload f}
    (h₁ : p₁.atFork f = .ok q) (h₂ : p₂.atFork f = .ok q) (g : Fork) :
    p₁.atFork g = p₂.atFork g := by
  obtain ⟨w₁, b₁, e₁⟩ := sinceValue_of_atFork h₁
  obtain ⟨w₂, b₂, e₂⟩ := sinceValue_of_atFork h₂
  -- The common fields are those of the payload at the fork, on both sides.
  have common : p₁.common = p₂.common := by
    obtain ⟨_, c₁, _, _, _⟩ := p₁
    obtain ⟨_, c₂, _, _, _⟩ := p₂
    simp only [Json.AnyPayload.atFork, bind_ok_iff] at h₁ h₂
    obtain ⟨_, _, _, _, _, _, r₁⟩ := h₁
    obtain ⟨_, _, _, _, _, _, r₂⟩ := h₂
    cases r₁
    simp only [pure, Except.pure, Except.ok.injEq, ExecutionPayload.mk.injEq] at r₂
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, -⟩ := r₂
    cases c₁
    cases c₂
    simp_all only
    -- The fields from later forks are absent at Paris on both sides.
    congr <;> funext h <;> exact absurd h (by decide)
  unfold Json.AnyPayload.atFork
  rw [common, ← w₁.symm.trans w₂, ← b₁.symm.trans b₂, ← e₁.symm.trans e₂]

/-- A decoded payload takes a fork exactly when its version is the version of that fork.

Version 1 takes the forks before Shapella.

Version 2 takes Shapella, and version 3 the forks from Dencun.

At Glamsterdam the payload here holds the fields of version 3 of a payload of version 4.

So version 3 also takes Glamsterdam.

The fork is not checked to be from Paris on. -/
theorem exists_atFork_iff_of_anyPayload {j : Lean.Json} {p : Json.AnyPayload}
    (h : Json.anyPayload j = .ok p) :
    (∃ q : ExecutionPayload fork, p.atFork fork = .ok q) ↔
      (p.version = 1 ∧ fork < .shapella) ∨ (p.version = 2 ∧ fork = .shapella) ∨
        (p.version = 3 ∧ .dencun ≤ fork) := by
  obtain ⟨hv, hw, hb, he⟩ := Json.shape_of_anyPayload h
  rw [exists_atFork_iff]
  -- Each version fixes which fields are present, and the order of the forks does the rest.
  rcases hv with hv | hv | hv <;> simp only [hw, hb, he, hv] <;> cases fork <;> decide

/-! ## The structure of a payload of the beacon chain -/

/-- The structure of a payload of the beacon chain has the version and fields of its fork. -/
private theorem facts_of_anyPayloadOf {p : Consensus.ExecutionPayload preset fork}
    {any : Json.AnyPayload} (h : anyPayloadOf p = some any) :
    any.version = (if .dencun ≤ fork then 3 else if .shapella ≤ fork then 2 else 1) ∧
      (any.withdrawals.isSome ↔ .shapella ≤ fork) ∧ (any.blobGasUsed.isSome ↔ .dencun ≤ fork) ∧
        (any.excessBlobGas.isSome ↔ .dencun ≤ fork) := by
  unfold anyPayloadOf at h
  split at h
  · cases h
    refine ⟨rfl, ?_, ?_, ?_⟩
    · by_cases hf : .shapella ≤ fork <;> simp [sinceValue, hf]
    · by_cases hf : .dencun ≤ fork <;> simp [sinceValue, hf]
    · by_cases hf : .dencun ≤ fork <;> simp [sinceValue, hf]
  · cases h

/-- The structure of a payload of the beacon chain has version 1, 2 or 3. -/
theorem version_of_anyPayloadOf {p : Consensus.ExecutionPayload preset fork}
    {any : Json.AnyPayload} (h : anyPayloadOf p = some any) :
    any.version = 1 ∨ any.version = 2 ∨ any.version = 3 := by
  rw [(facts_of_anyPayloadOf h).1]
  split <;> try split
  all_goals simp

/-- The structure of a payload of the beacon chain holds withdrawals exactly from version 2. -/
theorem withdrawals_isSome_iff_of_anyPayloadOf {p : Consensus.ExecutionPayload preset fork}
    {any : Json.AnyPayload} (h : anyPayloadOf p = some any) :
    any.withdrawals.isSome ↔ 2 ≤ any.version := by
  obtain ⟨hv, hw, -⟩ := facts_of_anyPayloadOf h
  rw [hw, hv]
  cases fork <;> decide

/-- The structure of a payload of the beacon chain holds the blob gas used exactly in version 3. -/
theorem blobGasUsed_isSome_iff_of_anyPayloadOf {p : Consensus.ExecutionPayload preset fork}
    {any : Json.AnyPayload} (h : anyPayloadOf p = some any) :
    any.blobGasUsed.isSome ↔ 3 ≤ any.version := by
  obtain ⟨hv, -, hb, -⟩ := facts_of_anyPayloadOf h
  rw [hb, hv]
  cases fork <;> decide

/-- The structure of a payload of the beacon chain has the excess blob gas exactly in version 3. -/
theorem excessBlobGas_isSome_iff_of_anyPayloadOf {p : Consensus.ExecutionPayload preset fork}
    {any : Json.AnyPayload} (h : anyPayloadOf p = some any) :
    any.excessBlobGas.isSome ↔ 3 ≤ any.version := by
  obtain ⟨hv, -, -, he⟩ := facts_of_anyPayloadOf h
  rw [he, hv]
  cases fork <;> decide

/-- The structure of a payload of the beacon chain has the shape of a decoded payload.

Its version is 1, 2 or 3, and its optional fields match that version. -/
theorem shape_of_anyPayloadOf {p : Consensus.ExecutionPayload preset fork}
    {any : Json.AnyPayload} (h : anyPayloadOf p = some any) :
    (any.version = 1 ∨ any.version = 2 ∨ any.version = 3) ∧
      (any.withdrawals.isSome ↔ 2 ≤ any.version) ∧ (any.blobGasUsed.isSome ↔ 3 ≤ any.version) ∧
        (any.excessBlobGas.isSome ↔ 3 ≤ any.version) :=
  ⟨version_of_anyPayloadOf h, withdrawals_isSome_iff_of_anyPayloadOf h,
    blobGasUsed_isSome_iff_of_anyPayloadOf h, excessBlobGas_isSome_iff_of_anyPayloadOf h⟩

/-- The structure of a payload of the beacon chain takes the fork of that payload. -/
theorem exists_atFork_of_anyPayloadOf {p : Consensus.ExecutionPayload preset fork}
    {any : Json.AnyPayload} (h : anyPayloadOf p = some any) :
    ∃ q : ExecutionPayload fork, any.atFork fork = .ok q := by
  obtain ⟨-, hw, hb, he⟩ := facts_of_anyPayloadOf h
  exact exists_atFork_iff.mpr ⟨hw, hb, he⟩

/-- From Gloas, the block hash gossip computes for an envelope is the hash of its block header. -/
theorem envelopeBlockHash_eq_of_toBlockUnchecked
    -- An envelope, the structure and payload it converts to, its request lists and a block.
    {envelope : Consensus.ExecutionPayloadEnvelope preset fork} {any : Json.AnyPayload}
    {payload : ExecutionPayload fork} {requests : List ByteArray} {block : Block fork Transaction}
    -- The fork is Glamsterdam or later.
    (gloas : .glamsterdam ≤ fork)
    -- The payload of the envelope has the structure `any` of the Engine API.
    (converted : anyPayloadOf envelope.payload = some any)
    -- That structure has exactly the fields of the fork, and reads as `payload`.
    (shaped : any.atFork fork = .ok payload)
    -- The requests of the envelope make the request lists `requests`.
    (listed : Consensus.getExecutionRequestsList envelope.executionRequests = .ok requests)
    -- The execution layer builds `block` from the payload, before its block hash check.
    (built : payload.toBlockUnchecked (fun _ => envelope.parentBeaconBlockRoot) (fun _ => requests)
      (fun _ => ⟨(envelope.payload.blockAccessList gloas).data⟩)
      (fun _ => envelope.payload.slotNumber gloas) = .ok block) :
    -- The block hash of the envelope is that of the header of `block`, or none if that fails.
    envelopeBlockHash envelope = block.header.hash.toOption := by
  simp only [ExecutionPayload.toBlockUnchecked, bind_ok_iff] at built
  obtain ⟨_, _, root, rooted, hashes, hashed, header, headed, result⟩ := built
  cases result
  simp only [Since.sequence, gloas, ↓reduceDIte] at hashed
  unfold ExecutionPayload.blockAccessListHashOf at hashed
  split at hashed <;>
    simp only [Functor.map, Except.map, reduceCtorEq] at hashed
  cases hashed
  have hr : Execution.Blocks.indexedRoot payload.transactions = .ok root := by
    revert rooted
    cases Execution.Blocks.indexedRoot payload.transactions <;> simp [Except.mapError]
  unfold envelopeBlockHash
  simp only [converted, shaped, listed, hr, sinceValue, gloas, ↓reduceDIte, Except.toOption,
    bind, Option.bind, headed]

/-- From Gloas, a payload passing the block hash check of the execution layer passes gossip's. -/
theorem envelopeBlockHash_eq_of_toBlock
    -- An envelope, the structure and payload it converts to, its request lists and a block.
    {envelope : Consensus.ExecutionPayloadEnvelope preset fork} {any : Json.AnyPayload}
    {payload : ExecutionPayload fork} {requests : List ByteArray} {block : Block fork Transaction}
    -- The fork is Glamsterdam or later.
    (gloas : .glamsterdam ≤ fork)
    -- The payload of the envelope has the structure `any` of the Engine API.
    (converted : anyPayloadOf envelope.payload = some any)
    -- That structure has exactly the fields of the fork, and reads as `payload`.
    (shaped : any.atFork fork = .ok payload)
    -- The requests of the envelope make the request lists `requests`.
    (listed : Consensus.getExecutionRequestsList envelope.executionRequests = .ok requests)
    -- The execution layer builds `block` from the payload, and its block hash check passes.
    (built : payload.toBlock (fun _ => envelope.parentBeaconBlockRoot) (fun _ => requests)
      (fun _ => ⟨(envelope.payload.blockAccessList gloas).data⟩)
      (fun _ => envelope.payload.slotNumber gloas) = .ok block) :
    -- The block hash that gossip computes for the envelope is the block hash of the payload.
    envelopeBlockHash envelope = some envelope.payload.blockHash := by
  simp only [ExecutionPayload.toBlock, bind_ok_iff] at built
  obtain ⟨unchecked, unbuilt, _, checked, -⟩ := built
  rw [envelopeBlockHash_eq_of_toBlockUnchecked gloas converted shaped listed unbuilt]
  -- The structure of the payload, and the payload at the fork, keep the block hash.
  have same : payload.blockHash = envelope.payload.blockHash := by
    unfold anyPayloadOf at converted
    split at converted
    · cases converted
      simp only [Json.AnyPayload.atFork, bind_ok_iff] at shaped
      obtain ⟨_, _, _, _, _, _, result⟩ := shaped
      cases result
      rfl
    · cases converted
  -- The block hash check makes the hash of the header the block hash of the payload.
  simp only [ExecutionPayload.checkBlockHash, bind_ok_iff] at checked
  obtain ⟨computed, hashed, equal⟩ := checked
  split at equal
  · rename_i h
    revert hashed
    cases unchecked.header.hash <;> simp_all [Except.mapError, Except.toOption]
  · cases equal

/-! ## The envelopes that have a block hash -/

/-- A payload at a fork keeps the extra data of the structure that it comes from. -/
private theorem atFork_extraData {any : Json.AnyPayload} {f : Fork} {q : ExecutionPayload f}
    (h : any.atFork f = .ok q) : q.extraData = any.common.extraData := by
  simp only [Json.AnyPayload.atFork, bind_ok_iff] at h
  obtain ⟨_, _, _, _, _, _, result⟩ := h
  cases result
  rfl

/-- A payload has no empty transaction exactly when each of its transactions has a byte. -/
private theorem hasEmptyTransaction_eq_false_iff {p : Consensus.ExecutionPayload preset fork} :
    p.hasEmptyTransaction = false ↔ ∀ value ∈ beaconTransactions p, value.size ≠ 0 := by
  unfold Consensus.ExecutionPayload.hasEmptyTransaction beaconTransactions
  constructor
  · intro h value hv hz
    obtain ⟨tx, htx, rfl⟩ := List.mem_map.1 hv
    apply Bool.false_ne_true
    rw [← h, ← Array.any_toList, List.any_eq_true]
    exact ⟨tx, htx, Array.isEmpty_iff_size_eq_zero.2 hz⟩
  · intro h
    rw [Bool.eq_false_iff]
    intro ht
    rw [← Array.any_toList, List.any_eq_true] at ht
    obtain ⟨tx, htx, he⟩ := ht
    exact h ⟨tx.data⟩ (List.mem_map_of_mem htx) (Array.isEmpty_iff_size_eq_zero.1 he)

/-- From Gloas, an envelope has a block hash exactly when its requests and transactions allow it. -/
theorem envelopeBlockHash_isSome_iff
    -- An envelope of a payload.
    {envelope : Consensus.ExecutionPayloadEnvelope preset fork}
    -- The fork is Glamsterdam or later.
    (gloas : .glamsterdam ≤ fork)
    -- The preset gives the logs Bloom filter 256 bytes.
    (bloom : preset.BYTES_PER_LOGS_BLOOM.toNat = 256)
    -- The preset limits extra data to fewer than `2^32` bytes.
    (extra : preset.MAX_EXTRA_DATA_BYTES.toNat < 2 ^ 32)
    -- The payload has fewer than `2^32` transactions.
    (fewTransactions : envelope.payload.transactions.data.size < 2 ^ 32)
    -- Each transaction of the payload has fewer than `2^32` bytes.
    (shortTransactions : ∀ tx ∈ envelope.payload.transactions.data, tx.data.size < 2 ^ 32)
    -- The payload has fewer than `2^32` withdrawals.
    (fewWithdrawals :
      (envelope.payload.withdrawals (Nat.le_trans (by decide) gloas)).data.size < 2 ^ 32) :
    -- The envelope has a block hash.
    (envelopeBlockHash envelope).isSome ↔
      -- The requests of the envelope make a list of requests.
      (∃ requests, Consensus.getExecutionRequestsList envelope.executionRequests = .ok requests) ∧
        -- No transaction of the payload is empty.
        envelope.payload.hasEmptyTransaction = false := by
  -- SSZ encodes no list of `2^32` bytes or more, since its offsets have four bytes.
  --
  -- So the bounds on the lists hold for every payload that encodes, as the corollary shows.
  have shapella : Fork.shapella ≤ fork := Nat.le_trans (by decide) gloas
  -- The payload has a structure, since its Bloom filter has 256 bytes.
  obtain ⟨any, hany⟩ : ∃ any, anyPayloadOf envelope.payload = some any :=
    ⟨_, by unfold anyPayloadOf; exact dite_eq_left bloom⟩
  have hw : any.withdrawals = (sinceValue envelope.payload.withdrawals).map
      fun ws => ws.data.toList.map executionWithdrawal := by
    unfold anyPayloadOf at hany
    rw [dite_eq_left bloom] at hany
    cases hany
    rfl
  have hx : any.common.extraData = ⟨envelope.payload.extraData.data⟩ := by
    unfold anyPayloadOf at hany
    rw [dite_eq_left bloom] at hany
    cases hany
    rfl
  obtain ⟨payload, hpayload⟩ := exists_atFork_of_anyPayloadOf hany
  have hpw : payload.withdrawals shapella =
      (envelope.payload.withdrawals shapella).data.toList.map executionWithdrawal := by
    have := (sinceValue_of_atFork hpayload).1
    rw [hw] at this
    simp only [sinceValue, dite_eq_left shapella, Option.map_some, Option.some.injEq] at this
    exact this
  obtain ⟨wroot, hwroot⟩ := Execution.Blocks.withdrawalsRoot_exists_ok
    (withdrawals := payload.withdrawals shapella) (by rw [hpw]; simpa using fewWithdrawals)
  -- Every header of the payload has a hash, whatever its roots and fields from later forks.
  have hheader : ∀ (r : Hash32) beacon reqs bal slot, ∃ header,
      payload.toHeader r beacon reqs bal slot = .ok header ∧
        ∃ digest, header.hash = .ok digest := by
    intro r beacon reqs bal slot
    have hseq : Since.sequence (fun h => (Execution.Blocks.withdrawalsRoot
        (payload.withdrawals h)).mapError fun _ => PayloadError.noEncoding) =
        .ok (fun _ => wroot) := by
      simp only [Since.sequence, dite_eq_left shapella, hwroot, Except.mapError, Functor.map,
        Except.map]
    refine ⟨_, by simp only [ExecutionPayload.toHeader, hseq, bind, Except.bind, pure,
      Except.pure]; rfl, ?_⟩
    apply Execution.Blocks.Header.hash_exists_ok
    · intro n hn
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
      have := payload.blockNumber.toNat_lt
      have := payload.gasLimit.toNat_lt
      have := payload.gasUsed.toNat_lt
      rcases hn with rfl | rfl | rfl | rfl <;> omega
    · intro _
      exact payload.baseFeePerGas.isLt
    · show payload.extraData.size < 2 ^ 32
      rw [atFork_extraData hpayload, hx]
      exact Nat.lt_of_le_of_lt envelope.payload.extraData.bound extra
  have htx : payload.transactions = beaconTransactions envelope.payload :=
    (atFork_transactions hpayload).trans (common_transactions hany)
  have hroot := Execution.Blocks.indexedRoot_exists_ok_iff (values := payload.transactions)
    (by rw [htx]; simpa [beaconTransactions] using fewTransactions)
    (by
      rw [htx]
      intro value hv
      obtain ⟨tx, hmem, rfl⟩ := List.mem_map.1 hv
      exact shortTransactions tx (Array.mem_toList_iff.1 hmem))
  -- The transactions have a root exactly when none of them is empty.
  rw [htx, ← hasEmptyTransaction_eq_false_iff] at hroot
  unfold envelopeBlockHash
  simp only [hany, hpayload, sinceValue, dite_eq_left gloas, Except.toOption, bind, Option.bind]
  rw [htx, ← hroot]
  cases hreq : Consensus.getExecutionRequestsList envelope.executionRequests with
  | error e => simp
  | ok requests =>
    cases hr : Execution.Blocks.indexedRoot (beaconTransactions envelope.payload) with
    | error e => simp
    | ok r =>
      obtain ⟨header, hh, digest, hd⟩ := hheader r (fun _ => envelope.parentBeaconBlockRoot)
        (fun _ => requests)
        (fun _ =>
          Cryptography.Hash.Keccak.keccak256 ⟨(envelope.payload.blockAccessList gloas).data⟩)
        (fun _ => envelope.payload.slotNumber gloas)
      simp [hh, hd]

/-- A sum of terms each at least `k` is at least `k` times their count. -/
private theorem mul_length_le_sum {α : Type} (f : α → Nat) (k : Nat) :
    (l : List α) → (∀ x ∈ l, k ≤ f x) → k * l.length ≤ (l.map f).sum
  | [], _ => by simp
  | x :: xs, h => by
    have := h x List.mem_cons_self
    have := mul_length_le_sum f k xs fun y hy => h y (List.mem_cons_of_mem _ hy)
    simp only [List.length_cons, List.map_cons, List.sum_cons, Nat.mul_succ]
    omega

open Serialization.Ssz in
/-- From Gloas, a payload that encodes has fewer than `2^32` transactions and withdrawals.

Each of its transactions has fewer than `2^32` bytes. -/
private theorem bounds_of_serialize [NeZero preset.BYTES_PER_LOGS_BLOOM.toNat]
    {p : Consensus.ExecutionPayload preset fork} (gloas : .glamsterdam ≤ fork)
    (encoded : ∃ bytes, SszType.serialize p = .ok bytes) :
    p.transactions.data.size < 2 ^ 32 ∧ (∀ tx ∈ p.transactions.data, tx.data.size < 2 ^ 32) ∧
      (p.withdrawals (Nat.le_trans (by decide) gloas)).data.size < 2 ^ 32 := by
  have shapella : Fork.shapella ≤ fork := Nat.le_trans (by decide) gloas
  have dencun : Fork.dencun ≤ fork := Nat.le_trans (by decide) gloas
  obtain ⟨bytes, h⟩ := encoded
  rw [SszType.serialize_ok_iff, Consensus.ExecutionPayload.desc_eq,
    Consensus.ExecutionPayload.toValue_eq] at h
  have rep := representable_of_serialize _ _ _ h
  unfold Consensus.ExecutionPayload.fieldsDesc at rep
  rw [ite_eq_left gloas] at rep
  obtain ⟨sizes, each⟩ := progressiveContainer_of_representable rep
  simp only [Consensus.ExecutionPayload.fieldDescs, Consensus.ExecutionPayload.fieldValues,
    gloas, shapella, dencun, ↓reduceIte, ↓reduceDIte, List.cons_append, List.nil_append,
    List.zip_cons_cons, List.zip_nil_left, List.forall_mem_cons] at each
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, htx, hw, -⟩ := each
  -- The transactions: each one is a list behind an offset of 4 bytes.
  obtain ⟨txSizes, txEach, txBounded⟩ := progressiveList_of_representable
    (e := .progressiveList (.uint 1) none) (l := some preset.MAX_TRANSACTIONS_PER_PAYLOAD.toNat)
    (values := p.transactions.data.toList.map SszType.toValue) htx
  have txCount := mul_length_le_sum
    (fun v => fieldSize (.progressiveList (.uint 1) none) (txSizes v)) 4 _
    fun v (_ : v ∈ p.transactions.data.toList.map SszType.toValue) =>
      show 4 ≤ txSizes v + 4 by omega
  -- The withdrawals: each one is a container of 44 bytes.
  obtain ⟨wSizes, wEach, wBounded⟩ := progressiveList_of_representable
    (e := SszType.desc Consensus.Withdrawal) (l := some preset.MAX_WITHDRAWALS_PER_PAYLOAD.toNat)
    (values := (p.withdrawals shapella).data.toList.map SszType.toValue) hw
  have wCount := mul_length_le_sum
    (fun v => fieldSize (SszType.desc Consensus.Withdrawal) (wSizes v)) 1 _
    fun v (hv : v ∈ (p.withdrawals shapella).data.toList.map SszType.toValue) => by
    obtain ⟨w, -, rfl⟩ := List.mem_map.1 hv
    have := (withinBounds_of_representable (wEach _ hv) (LawfulSszType.fits w)).1
    have : (SszType.desc Consensus.Withdrawal).minSize = 44 := by decide
    show 1 ≤ wSizes _ + offsetWidth _
    omega
  simp only [List.length_map, Array.length_toList] at txCount wCount
  refine ⟨by omega, fun tx hmem => ?_, by omega⟩
  -- A transaction: each of its bytes takes 1 byte.
  have hv : SszType.toValue tx ∈ p.transactions.data.toList.map SszType.toValue :=
    List.mem_map_of_mem (Array.mem_toList_iff.2 hmem)
  have rep := txEach _ hv
  have value : SszType.toValue tx = .seq (tx.data.toList.map SszType.toValue) := by
    show (if Fork.glamsterdam ≤ fork then Value.seq (tx.data.toList.map SszType.toValue)
      else Value.bytes ⟨tx.data⟩) = _
    rw [ite_eq_left gloas]
  rw [value] at rep
  obtain ⟨bSizes, bEach, bBounded⟩ := progressiveList_of_representable rep
  have bCount := mul_length_le_sum (fun v => fieldSize (.uint 1) (bSizes v)) 1 _
      fun v (hv : v ∈ tx.data.toList.map SszType.toValue) => by
    have one := size_of_representable_uint (bEach v hv)
    show 1 ≤ bSizes v + offsetWidth _
    omega
  simp only [List.length_map, Array.length_toList] at bCount
  omega

/-- From Gloas, on mainnet and minimal, the block hash of an envelope whose payload encodes.

It exists exactly when its requests make a list and no transaction is empty.

The presets fix the Bloom filter and the extra data, and the SSZ encoding bounds the lists. -/
theorem envelopeBlockHash_isSome_iff_of_presets
    (presets : preset = .mainnet ∨ preset = .minimal)
    {envelope : Consensus.ExecutionPayloadEnvelope preset fork} (gloas : .glamsterdam ≤ fork)
    (encoded : ∃ bytes, Serialization.Ssz.SszType.serialize envelope.payload = .ok bytes) :
    (envelopeBlockHash envelope).isSome ↔
      (∃ requests, Consensus.getExecutionRequestsList envelope.executionRequests = .ok requests) ∧
        envelope.payload.hasEmptyTransaction = false := by
  have bloom : preset.BYTES_PER_LOGS_BLOOM.toNat = 256 := by
    rcases presets with rfl | rfl <;> decide
  have extra : preset.MAX_EXTRA_DATA_BYTES.toNat < 2 ^ 32 := by
    rcases presets with rfl | rfl <;> decide
  have : NeZero preset.BYTES_PER_LOGS_BLOOM.toNat := ⟨by rw [bloom]; decide⟩
  -- The SSZ encoding bounds the lists of the payload.
  obtain ⟨fewTransactions, shortTransactions, fewWithdrawals⟩ := bounds_of_serialize gloas encoded
  exact envelopeBlockHash_isSome_iff gloas bloom extra fewTransactions shortTransactions
    fewWithdrawals

open Serialization.Ssz in
/-- From Gloas, on mainnet and minimal, the block hash of an envelope that encodes.

It exists exactly when no transaction is empty, since the requests of the envelope encode too. -/
theorem envelopeBlockHash_isSome_iff_of_serialize
    (presets : preset = .mainnet ∨ preset = .minimal)
    {envelope : Consensus.ExecutionPayloadEnvelope preset fork} (gloas : .glamsterdam ≤ fork)
    (encoded : ∃ bytes, SszType.serialize envelope = .ok bytes) :
    (envelopeBlockHash envelope).isSome ↔ envelope.payload.hasEmptyTransaction = false := by
  have bloom : preset.BYTES_PER_LOGS_BLOOM.toNat = 256 := by
    rcases presets with rfl | rfl <;> decide
  have : NeZero preset.BYTES_PER_LOGS_BLOOM.toNat := ⟨by rw [bloom]; decide⟩
  obtain ⟨bytes, wrote⟩ := encoded
  rw [SszType.serialize_ok_iff] at wrote
  have sized := representable_of_serialize _ _ _ wrote
  simp only [SszType.desc, SszType.toValue, SszFields.descs, SszFields.toValues] at sized
  -- The payload and the requests are fields of the envelope, so they encode too.
  obtain ⟨sizes, each⟩ := progressiveContainer_of_representable sized
  simp only [List.zip_cons_cons, List.forall_mem_cons] at each
  obtain ⟨payload, requests, -⟩ := each
  rw [envelopeBlockHash_isSome_iff_of_presets presets gloas
    (SszType.serialize_exists_ok_of_representable payload)]
  simp [Consensus.getExecutionRequestsList_exists_ok
    (SszType.serialize_exists_ok_of_representable requests)]

open Serialization.Ssz in
/-- From Gloas, a decoded envelope has a block hash exactly when no transaction is empty. -/
theorem envelopeBlockHash_isSome_iff_of_deserialize
    -- The preset is mainnet or minimal.
    (presets : preset = .mainnet ∨ preset = .minimal)
    -- A signed envelope and bytes.
    {signed : Consensus.SignedExecutionPayloadEnvelope preset fork} {data : ByteArray}
    -- The fork is Glamsterdam or later.
    (gloas : .glamsterdam ≤ fork)
    -- The bytes decode by SSZ as the signed envelope.
    (read : SszType.deserialize (Consensus.SignedExecutionPayloadEnvelope preset fork) data =
      .ok signed) :
    -- The envelope of the signed envelope has a block hash.
    (envelopeBlockHash signed.message).isSome ↔
      -- No transaction is empty, a check that gossip makes before the hash.
      signed.message.payload.hasEmptyTransaction = false := by
  have bloom : preset.BYTES_PER_LOGS_BLOOM.toNat = 256 := by
    rcases presets with rfl | rfl <;> decide
  have : NeZero preset.BYTES_PER_LOGS_BLOOM.toNat := ⟨by rw [bloom]; decide⟩
  -- Bytes that decode are the bytes of the signed envelope.
  have wrote := SszType.serialize_ok_iff.mp (SszType.serialize_deserialize read)
  have sized := representable_of_serialize _ _ _ wrote
  simp only [SszType.desc, SszType.toValue, SszFields.descs, SszFields.toValues] at sized
  -- The envelope is a field of the signed envelope, so it encodes too.
  obtain ⟨sizes, each⟩ := container_of_representable sized
  simp only [List.zip_cons_cons, List.forall_mem_cons] at each
  obtain ⟨message, -⟩ := each
  exact envelopeBlockHash_isSome_iff_of_serialize presets gloas
    (SszType.serialize_exists_ok_of_representable message)

/-- On mainnet and minimal, the execution layer accepts no payload without a block hash. -/
theorem verifyAndNotifyNewPayload_ne_of_envelopeBlockHash_eq_none
    -- The preset is mainnet or minimal.
    (presets : preset = .mainnet ∨ preset = .minimal)
    -- An envelope of a payload.
    {envelope : Consensus.ExecutionPayloadEnvelope preset fork}
    -- The fork is Glamsterdam or later.
    (gloas : .glamsterdam ≤ fork)
    -- The payload of the envelope encodes by SSZ.
    (encoded : ∃ bytes, Serialization.Ssz.SszType.serialize envelope.payload = .ok bytes)
    -- The envelope has no block hash.
    (noHash : envelopeBlockHash envelope = none)
    -- A chain of the execution layer.
    {chain : Execution.Blocks.BlockChain}
    -- Any blob commitments.
    (commitments : Array Cryptography.Kzg.KZGCommitment)
    -- There are at most as many commitments as the preset allows in a block.
    (bound : commitments.size ≤ preset.MAX_BLOB_COMMITMENTS_PER_BLOCK.toNat) :
    -- The execution layer does not accept the request that the envelope makes with them.
    (executionEngine chain).verifyAndNotifyNewPayload
      (envelope.newPayloadRequest commitments bound) ≠ .ok true := by
  intro accepted
  -- An accepted request has its requests and a block, so no transaction is empty.
  obtain ⟨requests, hreq, f, b, hb, -⟩ := executionEngine_accepts_iff.1 accepted
  have hempty := hasEmptyTransaction_of_payloadBlock hb
  have hsome := (envelopeBlockHash_isSome_iff_of_presets presets gloas encoded).2
  rw [noHash] at hsome
  have electra : Fork.pectra ≤ fork := Nat.le_trans (by decide) gloas
  simp only [Consensus.NewPayloadRequest.requestsList, bind, Except.bind] at hreq
  revert hsome hreq
  -- The requests of the envelope make a list, so the block hash would exist.
  cases h : Consensus.getExecutionRequestsList envelope.executionRequests with
  | error e =>
    intro hr _
    simp only [Consensus.ExecutionPayloadEnvelope.newPayloadRequest, dite_eq_left electra, h] at hr
    cases hr
  | ok r => intro _ hsome; exact absurd (hsome ⟨⟨r, rfl⟩, hempty⟩) (by simp)

/-- The import action of an Engine API payload status, per status and latest valid hash. -/
theorem importAction_toAnswer (payloadStatus : PayloadStatus) :
    -- The import action of the answer is chosen by the status and the latest valid hash.
    Consensus.importAction payloadStatus.toAnswer =
      match payloadStatus.status, payloadStatus.latestValidHash with
      -- `VALID`, `SYNCING` and `ACCEPTED` accept the unit.
      | .valid, _ | .syncing, _ | .accepted, _ => .accept
      -- An invalid status invalidates from its latest valid hash.
      | .invalid, some hash | .invalidBlockHash, some hash => .invalidate hash
      -- Without that hash it rejects the unit only.
      | .invalid, none | .invalidBlockHash, none => .reject := by
  obtain ⟨status, latestValidHash⟩ := payloadStatus
  cases status <;> cases latestValidHash <;>
    simp [PayloadStatus.toAnswer, Status.validationStatus, Consensus.importAction,
      Consensus.PAYLOAD_STATUS_VALID, Consensus.PAYLOAD_STATUS_NOT_VALIDATED,
      Consensus.PAYLOAD_STATUS_INVALIDATED]

/-- No Engine API payload status defers the import. -/
theorem importAction_toAnswer_ne_defer (payloadStatus : PayloadStatus) :
    Consensus.importAction payloadStatus.toAnswer ≠ .defer := by
  rw [importAction_toAnswer]
  split <;> simp

end EthLib.Engine
