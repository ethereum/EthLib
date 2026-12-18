module

public import EthLib.Networking.Gossip.Parameters

/-!
# Proofs: `gossipsubParameters`

Characterizes the overflow boundary and `seen_ttl` formula of `gossipsubParameters`.
-/

@[expose] public section

namespace EthLib.Networking.Proofs.Gossip.Parameters

open EthLib.Networking.Gossip

/-- Exact overflow condition, field values, and mainnet `seen_ttl` of `gossipsubParameters`. -/
theorem gossipsubParameters_spec
    -- The slot duration in milliseconds and the number of slots per epoch.
    (s e : UInt64) :
    -- Overflow occurs iff `s * e * 2` reaches `2^64`.
    (gossipsubParameters s e = .error .overflow ↔
      2 ^ 64 ≤ s.toNat * e.toNat * 2) ∧
    -- Every successful result carries the fixed constants and `seen_ttl`.
    (∀ p : GossipsubParameters, gossipsubParameters s e = .ok p →
      p = ⟨8, 6, 12, 6, 700, 60, 6, 3,
        (s.toNat * e.toNat * 2) / 1000⟩) ∧
    -- Below the overflow bound, the call succeeds with the expected `seen_ttl`.
    (s.toNat * e.toNat * 2 < 2 ^ 64 →
      ∃ p : GossipsubParameters, gossipsubParameters s e = .ok p ∧
        p.seen_ttl = (s.toNat * e.toNat * 2) / 1000) ∧
    -- Mainnet parameters (`12000` ms, `32` slots) yield `seen_ttl = 768`.
    (∃ p : GossipsubParameters, gossipsubParameters 12000 32 = .ok p ∧
      p.seen_ttl = 768) := by
  have key : gossipsubParameters s e =
      if s.toNat * e.toNat * 2 < 2 ^ 64 then
        .ok ⟨8, 6, 12, 6, 700, 60, 6, 3, (s.toNat * e.toNat * 2) / 1000⟩
      else .error .overflow := by
    unfold gossipsubParameters EthLib.Base.Uint64.mulChecked
    by_cases h1 : s.toNat * e.toNat < 2 ^ 64
    · have hse : (s * e).toNat = s.toNat * e.toNat := by
        rw [UInt64.toNat_mul]; exact Nat.mod_eq_of_lt h1
      by_cases h2 : s.toNat * e.toNat * 2 < 2 ^ 64
      · simp only [h1, ite_true, h2]
        change ((fun a : UInt64 => (⟨8, 6, 12, 6, 700, 60, 6, 3,
            a.toNat / 1000⟩ : GossipsubParameters)) <$>
          (if (s * e).toNat * 2 < 2 ^ 64 then Except.ok ((s * e) * 2)
           else Except.error EthLib.Base.ArithError.overflow)) = _
        simp only [hse, h2, ite_true]
        change Except.ok (⟨8, 6, 12, 6, 700, 60, 6, 3,
          ((s * e * 2).toNat) / 1000⟩ : GossipsubParameters) = _
        congr 2
        rw [UInt64.toNat_mul, hse]
        show s.toNat * e.toNat * 2 % 2 ^ 64 / 1000 = _
        rw [Nat.mod_eq_of_lt h2]
      · simp only [h1, ite_true, h2, ite_false]
        change ((fun a : UInt64 => (⟨8, 6, 12, 6, 700, 60, 6, 3,
            a.toNat / 1000⟩ : GossipsubParameters)) <$>
          (if (s * e).toNat * 2 < 2 ^ 64 then Except.ok ((s * e) * 2)
           else Except.error EthLib.Base.ArithError.overflow)) = _
        simp only [hse, h2, ite_false]
        rfl
    · have h2 : ¬ s.toNat * e.toNat * 2 < 2 ^ 64 := by omega
      simp only [h1, ite_false, h2]
      rfl
  have mainnet : ∃ p : GossipsubParameters,
      gossipsubParameters 12000 32 = .ok p ∧ p.seen_ttl = 768 := by
    refine ⟨⟨8, 6, 12, 6, 700, 60, 6, 3, 768⟩, ?_, rfl⟩
    unfold gossipsubParameters EthLib.Base.Uint64.mulChecked
    simp only [show (12000 : UInt64).toNat * (32 : UInt64).toNat < 2 ^ 64 by decide,
      ite_true]
    change ((fun a : UInt64 => (⟨8, 6, 12, 6, 700, 60, 6, 3,
        a.toNat / 1000⟩ : GossipsubParameters)) <$>
      (if (384000 : UInt64).toNat * 2 < 2 ^ 64 then
        Except.ok ((384000 : UInt64) * 2)
       else Except.error EthLib.Base.ArithError.overflow)) = _
    simp only [show (384000 : UInt64).toNat * 2 < 2 ^ 64 by decide, ite_true]
    change Except.ok (⟨8, 6, 12, 6, 700, 60, 6, 3,
      ((384000 : UInt64) * 2).toNat / 1000⟩ : GossipsubParameters) = _
    congr 2
  rw [key]
  by_cases h : s.toNat * e.toNat * 2 < 2 ^ 64
  · simp only [h, ite_true, reduceCtorEq, false_iff]
    refine ⟨by omega, ?_, fun _ => ⟨_, rfl, rfl⟩, mainnet⟩
    intro p hp
    injection hp with hp
    exact hp.symm
  · simp only [h, ite_false, reduceCtorEq, true_iff]
    exact ⟨by omega, fun p hp => hp.elim, fun hh => hh.elim, mainnet⟩

end EthLib.Networking.Proofs.Gossip.Parameters
