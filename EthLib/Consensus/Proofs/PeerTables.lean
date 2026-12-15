module

public import EthLib.Consensus.Enr
public import EthLib.Consensus.ReqResp.Chunk
import EthLib.Base.Except
import EthLib.Base.Proofs.Fork

/-!
# Proofs: the fork tables of the request protocols, and the fork entries of a node record

From Phase 0, a chunk may carry the digest of a fork exactly when the fork defines the protocol.

Blocks by head is the exception: it serves the blocks of every fork from Phase 0.

Only PQ removes protocols: the four light client protocols.

A bootnode record has the digest of the genesis epoch under a zero root, and no next fork.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Networking.Enr

/-- PQ removes exactly the four light client protocols, and no fork removes another one. -/
theorem ReqRespProtocol.removedAt?_eq_some_iff {protocol : ReqRespProtocol} {last : Fork} :
    protocol.removedAt? = some last ↔
      last = .pq ∧ protocol ∈ [.lightClientBootstrap, .lightClientUpdatesByRange,
        .lightClientFinalityUpdate, .lightClientOptimisticUpdate] := by
  cases protocol <;> simp [ReqRespProtocol.removedAt?, eq_comm]

/-- From the first fork of the chunks of a protocol to its removal, the forks are those where:

- the fork is Phase 0 or later;
- and the protocol is blocks by head, or the fork defines a version of the protocol. -/
private theorem ReqRespProtocol.window_iff (protocol : ReqRespProtocol) (fork : Fork) :
    (protocol.firstChunkFork ≤ fork ∧ ∀ last ∈ protocol.removedAt?, fork < last) ↔
      .phase0 ≤ fork ∧ (protocol = .beaconBlocksByHead ∨ protocol.versions fork ≠ []) := by
  have first : .phase0 ≤ protocol.firstChunkFork := by cases protocol <;> decide
  by_cases after : .phase0 ≤ fork
  · simp only [after, true_and]
    cases protocol <;>
      simp only [ReqRespProtocol.firstChunkFork, ReqRespProtocol.removedAt?,
        ReqRespProtocol.versions, Option.mem_def, Option.some.injEq, forall_eq', reduceCtorEq,
        false_imp_iff, implies_true] <;>
      (repeat' split) <;> simp_all
  · simp only [after, false_and, iff_false, not_and]
    exact fun below => absurd (Nat.le_trans first below) after

/-- A chunk of a protocol may carry the digest of a fork exactly when:

- the fork is Phase 0 or later;
- and the protocol is blocks by head, or the fork defines a version of the protocol.

Blocks by head serves the blocks of every fork from Phase 0. -/
theorem ReqRespProtocol.typedAt_eq_true_iff (protocol : ReqRespProtocol) (fork : Fork) :
    protocol.typedAt fork = true ↔
      .phase0 ≤ fork ∧ (protocol = .beaconBlocksByHead ∨ protocol.versions fork ≠ []) := by
  rw [← ReqRespProtocol.window_iff, ReqRespProtocol.typedAt]
  cases protocol.removedAt? <;> simp

/-- The first fork of the chunks of a protocol is the least fork from Phase 0 at which:

- the protocol is blocks by head;
- or the fork defines a version of the protocol. -/
theorem ReqRespProtocol.firstChunkFork_eq_iff (protocol : ReqRespProtocol) (first : Fork) :
    protocol.firstChunkFork = first ↔
      (.phase0 ≤ first ∧ (protocol = .beaconBlocksByHead ∨ protocol.versions first ≠ [])) ∧
        ∀ fork : Fork, .phase0 ≤ fork →
          (protocol = .beaconBlocksByHead ∨ protocol.versions fork ≠ []) → first ≤ fork := by
  -- The first fork lies before the removal of the protocol.
  have kept : ∀ last ∈ protocol.removedAt?, protocol.firstChunkFork < last := by
    cases protocol <;> simp [ReqRespProtocol.firstChunkFork, ReqRespProtocol.removedAt?] <;>
      decide
  have self := (ReqRespProtocol.window_iff protocol _).mp ⟨Nat.le_refl _, kept⟩
  have least : ∀ fork : Fork, .phase0 ≤ fork →
      (protocol = .beaconBlocksByHead ∨ protocol.versions fork ≠ []) →
        protocol.firstChunkFork ≤ fork :=
    fun fork after defined => ((ReqRespProtocol.window_iff protocol fork).mpr ⟨after, defined⟩).1
  constructor
  · rintro rfl
    exact ⟨self, least⟩
  · rintro ⟨⟨after, defined⟩, minimal⟩
    exact Fork.ctorIdx_injective
      (Nat.le_antisymm (least first after defined) (minimal _ self.1 self.2))

/-- A bootnode record has the digest of the genesis epoch under a root of 32 zero bytes.

Its next version is the genesis version, at the far future epoch. -/
theorem bootnodeForkId_eq_ok_iff {config : Config} {id : EnrForkId} :
    bootnodeForkId config = .ok id ↔
      ∃ digest, computeForkDigest config (Vector.replicate 32 0) GENESIS_EPOCH = .ok digest ∧
        id = ⟨digest, config.GENESIS_FORK_VERSION, FAR_FUTURE_EPOCH⟩ := by
  simp only [bootnodeForkId, bind_ok_iff]
  exact exists_congr fun _ => and_congr_right fun _ => by
    simp only [pure, Except.pure, Except.ok.injEq, eq_comm]

/-- At an epoch of a fork, a node writes the Fulu entries exactly when:

- Fulu has an epoch;
- or the fork is Fulu or later. -/
theorem writesFuluEntries_eq_true_iff {config : Config} {epoch : Epoch} {fork : Fork}
    (atEpoch : config.consensusForkAtEpoch epoch = fork) :
    writesFuluEntries config epoch = true ↔
      config.FULU_FORK_EPOCH ≠ FAR_FUTURE_EPOCH ∨ .fusaka ≤ fork := by
  subst atEpoch
  simp [writesFuluEntries]

end EthLib.Consensus
