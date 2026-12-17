module

public import EthLib.Engine.Testing
public import EthLib.Engine.Proofs.BuildPayload
public import EthLib.Engine.Proofs.ForkchoiceUpdated
public import EthLib.Execution.Proofs.Rpc.View

/-!
# Proofs: the testing methods of the chain view

A block that the build method returns sits on the canonical block of the parent hash.

It passes the state transition there, without the proof of work.

It holds exactly the given transactions and extra data.

On a valid view, its parent hash is the given one.

It takes the fields of the given attributes.

A parent hash that names no canonical block gives invalid parameters.
-/

public section

namespace EthLib.Engine

open EthLib.Base
open EthLib.Execution.Blocks
open EthLib.Execution.Rpc (ChainView)
open EthLib.Serialization.JsonRpc (RpcError)

/-- What a build that succeeds gives, from the payload builder, at the index of its parent. -/
private theorem buildBlock_core {v : ChainView} {p : BuildBlockParams} {fork : Fork}
    {built : BuiltPayload fork}
    -- The build succeeds with a block of the fork `fork`.
    (h : buildBlock v p = .ok ⟨fork, built⟩) :
    -- The parent is the canonical block at the index `i` that the lookup finds.
    ∃ i, v.canonical.findFinIdx? (·.hash == p.parentHash) = some i ∧
      -- The parent hash of the block is the header hash of that block.
      v.canonical[i].block.header.hash = .ok built.block.header.parentHash ∧
      -- The block passes the state transition on the chain up to it, without the proof of work.
      stateTransition (v.chainAt i i.isLt) built.block false = .ok built.state ∧
      -- The block holds exactly the given transactions, or none for `null`.
      decodeTransactions fork 0 (p.transactions.getD []) = .ok built.block.transactions ∧
      -- The block holds the given extra data, or none.
      built.block.header.extraData = p.extraData.getD .empty ∧
      -- The fee recipient is the one that the attributes suggest.
      built.block.header.coinbase = p.attributes.2.suggestedFeeRecipient ∧
      -- The timestamp is that of the attributes.
      built.block.header.timestamp.toNat = p.attributes.2.timestamp.toNat ∧
      -- The RANDAO mix is that of the attributes.
      built.block.header.prevRandao = p.attributes.2.prevRandao ∧
      -- At the forks that have them, the withdrawals are those of the attributes.
      sinceValue built.block.withdrawals = sinceValue p.attributes.2.withdrawals ∧
      -- At the forks that have it, the beacon root is that of the attributes.
      sinceValue built.block.header.parentBeaconBlockRoot =
        sinceValue p.attributes.2.parentBeaconBlockRoot ∧
      -- At the forks that have it, the slot number is that of the attributes.
      sinceValue built.block.header.slotNumber = sinceValue p.attributes.2.slotNumber := by
  unfold buildBlock at h
  split at h
  · rename_i i hi
    unfold buildBlockAt at h
    obtain ⟨parent, attributes, transactions, -, hCheck, hDecode, hBuild⟩ :=
      buildPayload_of_buildPayloadOnChain (mapError_ok_iff.mp h)
    -- The checked attributes keep the fields of the given ones.
    obtain ⟨-, -, hAt, -⟩ := checkAttributes_eq_ok_iff.mp hCheck
    obtain ⟨hT, hR, -, hW, hB, hS, -⟩ := PayloadAttributes.atFork_fields hAt
    obtain ⟨hTs, hRa, hW', hB', hS', hCoinbase, hExtra, hTxs, parent', hParent', hParentHash,
      -⟩ := buildPayload_fields hBuild
    -- The last block of the chain up to `i` is the canonical block at `i`.
    rw [ChainView.chainAt_getLast] at hParent'
    cases hParent'
    exact ⟨i, hi, hParentHash, stateTransition_of_buildPayload hBuild, hTxs ▸ hDecode, hExtra,
      hCoinbase, hTs.trans (by rw [hT]), hRa.trans hR, by rw [hW', hW], by rw [hB', hB],
      by rw [hS', hS]⟩
  · cases h

/-- The index that the lookup finds holds the hash, and no index before it does. -/
private theorem hash_of_findFinIdx? {v : ChainView} {hash : Hash32} {i : Fin v.canonical.length}
    (h : v.canonical.findFinIdx? (·.hash == hash) = some i) :
    v.canonical[i].hash = hash ∧
      ∀ j : Fin v.canonical.length, j < i → v.canonical[j].hash ≠ hash := by
  obtain ⟨hi, hj⟩ := List.findFinIdx?_eq_some_iff.mp h
  exact ⟨by simpa using hi, fun j hji => by simpa using hj j hji⟩

/-- A build that succeeds builds on the first canonical block whose stored hash is the parent hash.

The parent hash of the block is the header hash of that block.

The block passes the state transition on the chain up to that block, without the proof of work. -/
theorem stateTransition_of_buildBlock {v : ChainView} {p : BuildBlockParams} {fork : Fork}
    {built : BuiltPayload fork} (h : buildBlock v p = .ok ⟨fork, built⟩) :
    ∃ i : Fin v.canonical.length, v.canonical[i].hash = p.parentHash ∧
      (∀ j : Fin v.canonical.length, j < i → v.canonical[j].hash ≠ p.parentHash) ∧
      v.canonical[i].block.header.hash = .ok built.block.header.parentHash ∧
      stateTransition (v.chainAt i i.isLt) built.block false = .ok built.state := by
  obtain ⟨i, hi, hParent, hState, -⟩ := buildBlock_core h
  obtain ⟨hHash, hFirst⟩ := hash_of_findFinIdx? hi
  exact ⟨i, hHash, hFirst, hParent, hState⟩

/-- On a valid view, a block that a build returns has the given parent hash.

The view ties the stored hash of each block to the hash of its header. -/
theorem parentHash_of_buildBlock {v : ChainView} {checkSeal : Bool} (hv : v.Valid checkSeal)
    {p : BuildBlockParams} {fork : Fork} {built : BuiltPayload fork}
    (h : buildBlock v p = .ok ⟨fork, built⟩) :
    built.block.header.parentHash = p.parentHash := by
  obtain ⟨i, hi, hParent, -⟩ := buildBlock_core h
  -- The stored hash of the parent is its header hash.
  have hStored := hv.hash v.canonical[i] (List.mem_append_left _ (List.getElem_mem i.isLt))
  rw [hStored] at hParent
  exact (Except.ok.inj hParent).symm.trans (hash_of_findFinIdx? hi).1

/-- A block that a build returns holds the given transactions, in order, and the given extra data.

Its fee recipient is the one that the attributes suggest.

Without transactions or extra data it holds none. -/
theorem buildBlock_fields {v : ChainView} {p : BuildBlockParams} {fork : Fork}
    {built : BuiltPayload fork} (h : buildBlock v p = .ok ⟨fork, built⟩) :
    decodeTransactions fork 0 (p.transactions.getD []) = .ok built.block.transactions ∧
      built.block.header.extraData = p.extraData.getD .empty ∧
      built.block.header.coinbase = p.attributes.2.suggestedFeeRecipient := by
  obtain ⟨-, -, -, -, hTxs, hExtra, hCoinbase, -⟩ := buildBlock_core h
  exact ⟨hTxs, hExtra, hCoinbase⟩

/-- A block that a build returns takes the fields of the given attributes. -/
theorem buildBlock_attributes {v : ChainView} {p : BuildBlockParams} {fork : Fork}
    {built : BuiltPayload fork}
    -- The build succeeds with a block of the fork `fork`.
    (h : buildBlock v p = .ok ⟨fork, built⟩) :
    -- The timestamp is that of the attributes.
    built.block.header.timestamp.toNat = p.attributes.2.timestamp.toNat ∧
      -- The RANDAO mix is that of the attributes.
      built.block.header.prevRandao = p.attributes.2.prevRandao ∧
      -- At the forks that have them, the withdrawals are those of the attributes.
      sinceValue built.block.withdrawals = sinceValue p.attributes.2.withdrawals ∧
      -- At the forks that have it, the beacon root is that of the attributes.
      sinceValue built.block.header.parentBeaconBlockRoot =
        sinceValue p.attributes.2.parentBeaconBlockRoot ∧
      -- At the forks that have it, the slot number is that of the attributes.
      sinceValue built.block.header.slotNumber = sinceValue p.attributes.2.slotNumber := by
  obtain ⟨-, -, -, -, -, -, -, hA⟩ := buildBlock_core h
  exact hA

/-- A build on a parent hash that no canonical block stores fails with invalid parameters. -/
theorem buildBlock_eq_error_of_not_canonical {v : ChainView} {p : BuildBlockParams}
    (h : ∀ r ∈ v.canonical, r.hash ≠ p.parentHash) :
    buildBlock v p = .error (RpcError.invalidParams "unknown or non-canonical parent block") := by
  have hn : v.canonical.findFinIdx? (·.hash == p.parentHash) = none := by
    rw [List.findFinIdx?_eq_none_iff]
    intro r hr
    simpa using h r hr
  unfold buildBlock
  rw [hn]

end EthLib.Engine
