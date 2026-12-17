module

public import EthLib.Consensus.ReqResp.Concurrency

/-!
# `Consensus.Proofs.ReqResp.Concurrency`

The check of concurrent requests keeps every protocol ID within the limit.
-/

@[expose] public section

namespace EthLib.Consensus.Proofs.ReqResp.Concurrency

open EthLib.Consensus

/-- The check allows a new stream exactly when its protocol ID stays within the limit after it. -/
theorem mayOpenStream_iff {openStreams : List ProtocolId} {id : ProtocolId} :
    mayOpenStream openStreams id = true ↔
      (id :: openStreams).count id ≤ MAX_CONCURRENT_REQUESTS.toNat := by
  simp only [mayOpenStream, decide_eq_true_eq, List.count_cons_self]
  omega

/-- A requester that opens a stream only when the check allows it keeps every ID within the limit.

The open streams are within the limit before it. -/
theorem count_cons_le_of_mayOpenStream {openStreams : List ProtocolId} {id : ProtocolId}
    (h : ∀ p, openStreams.count p ≤ MAX_CONCURRENT_REQUESTS.toNat)
    (allowed : mayOpenStream openStreams id = true) (p : ProtocolId) :
    (id :: openStreams).count p ≤ MAX_CONCURRENT_REQUESTS.toNat := by
  by_cases hp : id = p
  · subst hp
    exact mayOpenStream_iff.mp allowed
  · rw [List.count_cons]
    simp only [beq_iff_eq, hp, ite_false, Nat.add_zero]
    exact h p

end EthLib.Consensus.Proofs.ReqResp.Concurrency
