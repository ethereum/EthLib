module

public import EthLib.Cryptography.Proofs.Xmss.Security.XmssSecurity.VerifierReserve.Cut
public import EthLib.Cryptography.Proofs.Xmss.Security.XmssSecurity.VerifierReserve.Replay
public import EthLib.Cryptography.Proofs.Xmss.Security.Fresh.Main

/-!
# Proofs: the model's bound for a budget after key generation

The budget `r` counts every hash call of the model's game after key generation.

It counts the adversary's calls, the signer's and the final verification's.

An accepting verification makes `172` calls (`verify_accept_count`).

So a winning run leaves the adversary at most `r - 172` hash queries of its own.

Then `forgeAdvantage_le_afterKeygen` applies the own-query bound.

It gives `(2 (r - 172) + 344) / 2^128 = r / 2^127`.

Below `172` calls no run wins.
-/

@[expose] public section

open OracleComp OracleSpec ENNReal

namespace XmssSecurity.VerifierReserve

/-- A lower bound on the count of every accepting run also bounds the budget.

It bounds the budget of any supported run on which the computation accepts. -/
theorem reserve_le_budget_of_accept {v : OracleComp OracleWorld Bool}
    {cache : QueryCache HashSpec} {reserve q : Nat}
    (reserved : ∀ s ∈ support ((simulateQ romImpl
      (EthLib.Cryptography.HashSig.countHashQueries v)).run cache),
      s.1.1 = true → reserve ≤ s.1.2)
    (budget : HashQueryBound v cache q) {z : Bool × QueryCache HashSpec}
    (reachable : z ∈ support ((simulateQ romImpl v).run cache)) (accepted : z.1 = true) :
    reserve ≤ q := by
  rw [← countHashQueries_run_forget v cache, support_map] at reachable
  obtain ⟨s, hs, rfl⟩ := reachable
  exact (reserved s hs accepted).trans ((hashQueryBound_iff_run v cache q).1 budget s hs)

/-- How the cuts `cut r` carry a model adversary to one with at most `r` own hash queries.

The adversary's budget `r` counts every call after key generation.

Below `172` calls the adversary never wins.

From `172` on, the cut at `r - 172` wins at least as often. -/
structure WinTransport (cut : Nat → Adversary → Adversary) : Prop where
  /-- The cut at `r` makes at most `r` hash queries of its own. -/
  bounded : ∀ r a pk, IsQueryBoundP ((cut r a).main pk) Ghost.IsAdvHash r
  /-- Below the verifier's `172` calls, no run wins. -/
  zero : ∀ r a, HasAfterKeygenHashQueryBound Concrete.scheme a r → r < 172 →
    forgeAdvantage Concrete.scheme a = 0
  /-- The cut at `r - 172` wins at least as often. -/
  clip : ∀ r a, HasAfterKeygenHashQueryBound Concrete.scheme a r → 172 ≤ r →
    forgeAdvantage Concrete.scheme a ≤ forgeAdvantage Concrete.scheme (cut (r - 172) a)

/-- The forgery the cut adversary returns once its budget is spent. -/
def fallbackForgery : Forgery :=
  ⟨⟨0, by decide⟩, 0, ⟨0, fun _ => 0, fun _ => 0, ⟨0, fun _ => 0, fun _ => 0⟩⟩⟩

/-- The adversary cut off after `n` own hash queries. -/
noncomputable def clipped (n : Nat) : Adversary → Adversary := clipAdv n fallbackForgery

/-- Every accepting run of the model verifier counts `172` hash calls. -/
abbrev AcceptCount : Prop := ∀ (pk : PublicKey) (f : Forgery) (cache : QueryCache HashSpec),
  ∀ z ∈ support ((simulateQ romImpl (EthLib.Cryptography.HashSig.countHashQueries
    (Concrete.scheme.verify pk f.leafIndex f.message f.signature))).run cache),
    z.1.1 = true → z.1.2 = 172

/-- The exact count of accepting verifications gives the transport of `clipped`. -/
theorem transport_of_acceptCount (cost : AcceptCount) : WinTransport clipped := by
  have reserve : AcceptReserve 172 Concrete.scheme := by
    intro pk f c q h z hz win
    apply reserve_le_budget_of_accept _ h hz win
    intro s hs ok
    exact le_of_eq (cost pk f c s hs ok).symm
  constructor
  · intro q a pk
    apply (isQueryBoundP_map_iff _ _ _).2
    apply WeightedCap.isQueryBoundP_capCompOpt
    rintro (w | req) h
    · cases w <;> simp_all [fee, Ghost.IsAdvHash]
    · simp [Ghost.IsAdvHash] at h
  · intro r a h small
    exact forge_reserved_zero _ _ reserve r a h small
  · intro r a h _
    exact forge_reserved_le_clip _ _ reserve r fallbackForgery a h

/-- The transport for the model's verifier. -/
theorem concrete_transport : WinTransport clipped :=
  transport_of_acceptCount fun pk f cache =>
    verify_accept_count pk f.leafIndex f.message f.signature cache

/-- A budget below `172` calls after key generation makes model forgery impossible. -/
theorem zero_below_verify (r : Nat) (a : Adversary)
    (cap : HasAfterKeygenHashQueryBound Concrete.scheme a r) (small : r < 172) :
    forgeAdvantage Concrete.scheme a = 0 := concrete_transport.zero r a cap small

/-- **The model's forgery bound for `r` calls after key generation.**

It is `0` below `172` calls and `r / 2^127` from there on.

The verifier's `172` calls leave the adversary `r - 172` of its own.

The own-query bound gives `(2 (r - 172) + 344) / 2^128 = r / 2^127`. -/
theorem forgeAdvantage_le_afterKeygen (r : Nat) (a : Adversary)
    (hb : HasAfterKeygenHashQueryBound Concrete.scheme a r) :
    forgeAdvantage Concrete.scheme a ≤
      if r < 172 then 0 else (r : ℝ≥0∞) / ((2 ^ 127 : Nat) : ℝ≥0∞) := by
  split_ifs with h
  · exact (concrete_transport.zero r a hb h).le
  · have preserve := concrete_transport.clip r a hb (by omega)
    have bound := Fresh.forgeAdvantage_le_of_adversaryBound (r - 172) _
      (concrete_transport.bounded (r - 172) a)
    rw [show 2 * (r - 172) + 344 = 2 * r by omega] at bound
    refine (preserve.trans bound).trans_eq ?_
    rw [show (2 ^ 128 : Nat) = 2 * 2 ^ 127 by norm_num, Nat.cast_mul, Nat.cast_mul]
    exact ENNReal.mul_div_mul_left _ _ (by norm_num) (by norm_num)

/-- The model's forgery bound `r / 2^127` for `r` calls after key generation. -/
theorem forgeAdvantage_le_afterKeygen_div (r : Nat) (a : Adversary)
    (hb : HasAfterKeygenHashQueryBound Concrete.scheme a r) :
    forgeAdvantage Concrete.scheme a ≤ (r : ℝ≥0∞) / ((2 ^ 127 : Nat) : ℝ≥0∞) := by
  refine (forgeAdvantage_le_afterKeygen r a hb).trans ?_
  split
  · exact bot_le
  · exact le_rfl

/-- **The model meets the after-key-generation security statement.**

It pays two units of `2^-128` per call after key generation, within the slack. -/
theorem afterKeygenSecurity : HasAfterKeygenSecurity Concrete.scheme := by
  intro r _ a hb
  refine (forgeAdvantage_le_afterKeygen_div r a hb).trans ?_
  rw [show (2 ^ 128 : Nat) = 2 * 2 ^ 127 by norm_num, Nat.cast_mul,
    ← ENNReal.mul_div_mul_left (r : ℝ≥0∞) _ (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num)]
  refine ENNReal.div_le_div_right ?_ _
  exact_mod_cast (show 2 * r ≤ 2 * r + lowerOrderSlack by omega)

end XmssSecurity.VerifierReserve
