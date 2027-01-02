module

public import EthLib.Consensus.Proofs.ForkChoice.Handlers
public import EthLib.Consensus.Proofs.Gossip.CrossSeed
import EthLib.Base.Proofs.Uint64
import EthLib.Consensus.Proofs.DataAvailability.ColumnReads

/-!
# Proofs: published columns and Gloas payload envelopes

A node that rebuilds the [PeerDAS] columns of a block publishes the new ones on its subnets.

A peer that gets those columns at the indices it samples checks a [Gloas] payload envelope.

If each sampled column is new to the node and on a joined subnet, the result is as with all columns.

[PeerDAS]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-7594.md#specification
[Gloas]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-7732.md#fork-choice-changes
-/

@[expose] public section

namespace EthLib.Consensus

open Base Cryptography.Kzg

variable {preset : Preset} {fork : Fork} {config : Config}

/-- The columns rebuilt from one column have distinct indices. -/
private theorem nodup_index_of_rebuild {seed : DataColumnSidecar preset fork}
    {rows : List (Array Cell × Array KZGProof)} {sidecars : List (DataColumnSidecar preset fork)}
    (built : getDataColumnSidecarsFromColumnSidecar seed rows = .ok sidecars) :
    (sidecars.map (·.index)).Nodup := by
  obtain ⟨-, -, length, entries⟩ := getDataColumnSidecarsFromColumnSidecar_eq_ok_iff.mp built
  -- Each position is below the number of columns, so it fits in the index.
  have fits {i : Nat} (inside : i < sidecars.length) : i.toUInt64.toNat = i := by
    refine Uint64.toNat_toUInt64 (Nat.lt_of_lt_of_le inside ?_)
    rw [length]
    split
    · exact Nat.zero_le _
    · exact Nat.le_of_lt (UInt64.toNat_lt _)
  refine List.pairwise_iff_getElem.mpr fun i j first second _ same => ?_
  simp only [List.length_map] at first second
  simp only [List.getElem_map, (entries i first).1, (entries j second).1] at same
  have equal := congrArg UInt64.toNat same
  rw [fits first, fits second] at equal
  omega

namespace Store

open Networking.Gossip (SubnetID)

/-- A peer that gets the columns a node rebuilt and published checks them as the full batch.

It holds when each sampled column is new to the node and on a subnet that the node joined. -/
theorem onExecutionPayloadEnvelope_of_published_columns {gloas : .glamsterdam ≤ fork}
    {store : Store preset fork} {checks : SignatureChecks}
    {signed : SignedExecutionPayloadEnvelope preset fork} {sources : BlockSources preset fork}
    -- The peer's answer for each block, and the columns that it returns for this one.
    {inbox : Root → Option (Array (DataColumnSidecar preset fork))}
    {received : Array (DataColumnSidecar preset fork)}
    -- The column that the node rebuilds from, the cells and proofs of each blob, and the result.
    {seed : DataColumnSidecar preset fork} {rows : List (Array Cell × Array KZGProof)}
    {sidecars : List (DataColumnSidecar preset fork)}
    -- The subnets of the node, its seen keys before and after, and what it publishes.
    {subscribed : List SubnetID} {seen seen' : Seen}
    {published : List (SubnetID × DataColumnSidecar preset fork)}
    -- The node rebuilds the columns `sidecars`.
    (built : getDataColumnSidecarsFromColumnSidecar seed rows = .ok sidecars)
    -- The node imports them, and publishes `published`.
    (imported : importBuiltDataColumnSidecars config subscribed seen sidecars =
      .ok (published, seen'))
    -- Each rebuilt column at a sampled index has a new key.
    (unseen : ∀ s ∈ sidecars, s.index ∈ sources.sampled signed.message.beaconBlockRoot →
      seen.containsDataColumnSidecar s = false ∧
        -- Its subnet, its index modulo the number of column subnets, is one the node joined.
        s.index % config.DATA_COLUMN_SIDECAR_SUBNET_COUNT ∈ subscribed)
    -- The first source gives the full rebuilt batch for the block.
    (full : sources.columns signed.message.beaconBlockRoot = some sidecars.toArray)
    -- The peer's source gives the columns `received` for the block.
    (answer : inbox signed.message.beaconBlockRoot = some received)
    -- Network model: at sampled indices, the peer gets exactly what the node published.
    (sent : ∀ s, s.index ∈ sources.sampled signed.message.beaconBlockRoot →
      (s ∈ received ↔ s ∈ published.map Prod.snd)) :
    -- The peer's handler gives the same result as with the full rebuilt batch.
    store.onExecutionPayloadEnvelope config checks { sources with columns := inbox } gloas signed =
      store.onExecutionPayloadEnvelope config checks sources gloas signed := by
  refine onExecutionPayloadEnvelope_eq_of_mem_iff full answer fun s wanted => ?_
  -- At a sampled index, the node published exactly the rebuilt column.
  rw [sent s wanted, List.mem_map, List.mem_toArray]
  constructor
  · rintro ⟨⟨subnet, sidecar⟩, publishedOn, rfl⟩
    exact (mem_importBuilt_published imported publishedOn).1
  · intro member
    obtain ⟨fresh, joined⟩ := unseen s member wanted
    obtain ⟨before, after, parts⟩ := List.append_of_mem member
    -- No column rebuilt before it has its index, so none has its key.
    have apart := List.pairwise_map.mp (nodup_index_of_rebuild built)
    rw [parts, List.pairwise_append] at apart
    refine ⟨_, mem_importBuilt_published_of_new imported parts fresh ?_ joined, rfl⟩
    intro earlier there
    have different : earlier.index ≠ s.index := apart.2.2 earlier there s List.mem_cons_self
    simp [sameDataColumnSidecarKey, gloas, Ne.symm different]

end Store

end EthLib.Consensus
