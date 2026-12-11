module

public import EthLib.Consensus.Proofs.DirectSafety.PayloadAttestationCalls
public import EthLib.Consensus.Proofs.DirectSafety.SignedAggregateForgeryStep
public import EthLib.Consensus.Proofs.DirectSafety.SignedForgeryStep

/-!
# Proofs: one deposit game for the header and aggregate checks of two runs

A header call is the aggregate call of its one key, so the deposit game covers both checks.

One bound for one forger covers the header and aggregate calls of two runs from a deposit genesis.

Source: after the proof-of-possession scheme of draft-irtf-cfrg-bls-signature-04, §3.3:
https://datatracker.ietf.org/doc/html/draft-irtf-cfrg-bls-signature-04#section-3.3
-/

@[expose] public section

namespace EthLib.Consensus.DirectSafety

open OracleComp OracleSpec ENNReal Base
open EthLib.Cryptography.Bls EthLib.Cryptography.Bls.Security

variable {preset : Preset} {n : ℕ}

/-- A header call as the aggregate call of its one key. -/
def headerAggregateCall (call : BLSPubkey × ByteArray × BLSSignature) :
    Array BLSPubkey × ByteArray × BLSSignature :=
  (#[call.1], call.2.1, call.2.2)

/-- The signed calls of two runs: their aggregate calls, and their header calls as one-key calls.
-/
def TwoRuns.signedCalls (r : TwoRuns preset) : Set (Array BLSPubkey × ByteArray × BLSSignature) :=
  r.aggregateCalls ∪ headerAggregateCall '' r.headerCalls

/-- The signed calls of the shared, left and right runs of a forger's output, each run listed once.
-/
def TwoRunsAggregateForgery.signedCallList (f : TwoRunsAggregateForgery preset) :
    List (Array BLSPubkey × ByteArray × BLSSignature) :=
  f.aggregateCallList ++ f.toTwoRuns.headerCallList.map headerAggregateCall

/-! ## A failed check is a winning signed call -/

/-- The key of a header call of either run from genesis has an accepted deposit in the runs. -/
theorem TwoRunsAggregateForgery.exists_hasDeposit_of_mem_headerCalls
    (f : TwoRunsAggregateForgery preset) {call : BLSPubkey × ByteArray × BLSSignature}
    (hcall : call ∈ f.toTwoRuns.headerCalls) : ∃ data, f.HasDeposit call.1 data := by
  rcases hcall with hleft | hright
  · obtain ⟨data, hin, hpk, hval⟩ := verifyCalls_deposited f.initialized hleft
    exact ⟨data, hin.imp_right Or.inl, hpk, hval⟩
  · obtain ⟨data, hin, hpk, hval⟩ := verifyCalls_deposited f.initialized hright
    exact ⟨data, hin.imp_right Or.inr, hpk, hval⟩

/-- When EthLib's header check accepts a forgery on two runs, a signed call wins at concrete hashes.

The winner is the header call as the aggregate call of its one key. -/
theorem exists_winsOn_signedCalls_of_not_bls_verifySoundOn (f : TwoRunsAggregateForgery preset)
    (hbls : f.checks = SignatureChecks.bls) (pks : Fin n → ByteArray)
    (signed : List (Fin n × ByteArray))
    (hfail : ¬SignatureChecks.bls.VerifySoundOn (· ∈ f.toTwoRuns.headerCalls)
      (HonestSigned pks signed)) :
    ∃ call, ({ f with call := call } : TwoRunsAggregateForgery preset).WinsOn TwoRuns.signedCalls
      pks signed (hashPoint call.2.1)
      ({ f with call := call } : TwoRunsAggregateForgery preset).depositHashPoints := by
  obtain ⟨c, hmem, ⟨j, hj⟩, hfresh, hverify⟩ := exists_wins_of_not_bls_verifySoundOn
    ({ f.toTwoRuns with call := default } : TwoRunsForgery preset) pks signed hfail
  let f' : TwoRunsAggregateForgery preset := { f with call := headerAggregateCall c }
  -- The key of the header call has an accepted deposit, which passes the byte check.
  have deposit : byteVerify (f'.depositOf c.1).1 (f'.depositOf c.1).2.2
      (depositHashPoint f.config c.1 (f'.depositOf c.1).2.1.2.1
        (f'.depositOf c.1).2.1.2.2) = true :=
    f'.byteVerify_depositOf hbls (f'.exists_hasDeposit_of_mem_headerCalls hmem)
  refine ⟨headerAggregateCall c, Or.inr ⟨c, hmem, rfl⟩,
    ⟨c.1, by simp [headerAggregateCall], ⟨j, hj⟩, hfresh⟩,
    by simp [TwoRunsAggregateForgery.depositHashPoints, headerAggregateCall], ?_, ?_⟩
  · simpa [TwoRunsAggregateForgery.depositHashPoints, headerAggregateCall, f'] using deposit
  · -- Fast aggregate verification of one key is the header check under that key.
    simpa [headerAggregateCall, byteFastAggregateVerify_singleton] using hverify

/-- When either EthLib check fails on the calls of two runs, a signed call wins at concrete hashes.

The aggregate check fails on an aggregate call, or the header check on a header call. -/
theorem exists_winsOn_signedCalls_of_not_bls (f : TwoRunsAggregateForgery preset)
    (hbls : f.checks = SignatureChecks.bls) (pks : Fin n → ByteArray)
    (signed : List (Fin n × ByteArray))
    (hfail : ¬SignatureChecks.bls.AggregateSoundOn (· ∈ f.toTwoRuns.aggregateCalls)
        (HonestSigned pks signed) ∨
      ¬SignatureChecks.bls.VerifySoundOn (· ∈ f.toTwoRuns.headerCalls)
        (HonestSigned pks signed)) :
    ∃ call, ({ f with call := call } : TwoRunsAggregateForgery preset).WinsOn TwoRuns.signedCalls
      pks signed (hashPoint call.2.1)
      ({ f with call := call } : TwoRunsAggregateForgery preset).depositHashPoints := by
  rcases hfail with aggregate | header
  · obtain ⟨call, hw⟩ := exists_wins_of_not_bls_aggregateSoundOn f hbls pks signed aggregate
    exact ⟨call, Or.inl hw.1, hw.2⟩
  · exact exists_winsOn_signedCalls_of_not_bls_verifySoundOn f hbls pks signed header

/-! ## The lists and their size -/

/-- Each signed call of the two runs of a forger's output is in its list. -/
theorem TwoRunsAggregateForgery.mem_signedCallList (f : TwoRunsAggregateForgery preset)
    {call : Array BLSPubkey × ByteArray × BLSSignature} (member : call ∈ f.toTwoRuns.signedCalls) :
    call ∈ f.signedCallList := by
  unfold TwoRunsAggregateForgery.signedCallList
  rcases member with aggregate | ⟨c, header, rfl⟩
  · exact List.mem_append_left _ (f.mem_aggregateCallList aggregate)
  · exact List.mem_append_right _ (List.mem_map_of_mem (f.toTwoRuns.mem_headerCallList header))

/-- The signed-call list of a forger's output whose runs hold at most `B` blocks has at most
`B` times the calls of a block, with at most their keys counted each time a call lists them. -/
theorem TwoRunsAggregateForgery.signedCallList_bounds (f : TwoRunsAggregateForgery preset)
    {B : ℕ} (blocks : f.shared.blockCount + f.left.blockCount + f.right.blockCount ≤ B) :
    f.signedCallList.length ≤
        B * (preset.largestAggregateCallsPerBlock + 2 * preset.MAX_PROPOSER_SLASHINGS.toNat) ∧
      (f.signedCallList.map fun call => call.1.size).sum ≤
        B * preset.largestAggregateCallsPerBlock * preset.largestAttesters +
          B * (2 * preset.MAX_PROPOSER_SLASHINGS.toNat) := by
  have aggregateCalls : f.aggregateCallList.length ≤ B * preset.largestAggregateCallsPerBlock :=
    f.length_stepList_le _ Run.length_aggregateCallList_le blocks
  have aggregateKeys := f.keyCount_aggregateCallList_le.trans
    (Nat.mul_le_mul_right preset.largestAttesters aggregateCalls)
  have headerCalls : f.toTwoRuns.headerCallList.length ≤
      B * (2 * preset.MAX_PROPOSER_SLASHINGS.toNat) :=
    f.toTwoRuns.length_stepList_le _ Run.length_headerCallList_le blocks
  unfold TwoRunsAggregateForgery.signedCallList
  simp only [List.length_append, List.length_map, List.map_append, List.sum_append,
    List.map_map, Function.comp_def, headerAggregateCall, List.size_toArray,
    List.length_singleton, List.map_const', List.sum_replicate_nat, Nat.mul_one, Nat.mul_add]
  omega

/-! ## The bound -/

/-- **A signed call of two runs with at most `B` blocks rarely wins at the oracle's hashes.**

The bound is the deposit game's at `q + H + 1` message and `qD + 2 * K` deposit hash calls.

Applying it to Ethereum assumes honest keys sign only their own deposits and Ethereum signing roots.

It also treats the hash to `G2` of a deposit signing root as the oracle on its tagged pair. -/
theorem twoRunsAggregateAnyFailProbabilityOn_signedCalls_le_coCdhAdvantage_of_blockCount_le
    [NeZero n]
    -- The game draws honest scalars uniformly, zero included.
    --
    -- Its honest signer signs deposit pairs only for its own key.
    --
    -- Its deposit oracle hashes tagged pairs of key bytes and extra data, not signing roots.
    (adversary : TwoRunsAggregateOnlyAdversary preset n)
    {q qD B : ℕ} (hq : TwoRunsAggregateOnlyHashCallBound adversary q qD)
    -- Assume that the shared, left and right runs of each forger output have at most `B` blocks.
    --
    -- The replay of a block lists at most `c` aggregate calls of at most `v` keys each.
    --
    -- It also lists two header calls of one key for each of at most `p` proposer slashings.
    --
    -- So the list has at most `H = B * (c + 2 * p)` calls.
    (hB : ∀ a, ∀ z ∈ support (adversary.runAt a),
      z.1.shared.blockCount + z.1.left.blockCount + z.1.right.blockCount ≤ B)
    -- Assume `2 * (qD + 2 * K) + 1 ≤ r`, with `r` the scalar field order.
    --
    -- Here `K = B * c * v + B * (2 * p)` counts each key every time a call lists it.
    (hchar : 2 * (qD + 2 * (B * preset.largestAggregateCallsPerBlock * preset.largestAttesters +
      B * (2 * preset.MAX_PROPOSER_SLASHINGS.toNat))) + 1 ≤ Fr.modulus) :
    twoRunsAggregateAnyFailProbabilityOn TwoRuns.signedCalls adversary (·.signedCallList) ≤
      n * ((q + B * (preset.largestAggregateCallsPerBlock +
          2 * preset.MAX_PROPOSER_SLASHINGS.toNat) + 1 : ℕ) *
        coCdhAdvantage Scalar g1 g2
          (Pop.reduction (F := Scalar) g2
            (((adversary.withCallsOn TwoRuns.signedCalls (·.signedCallList)).toMultiDeposit.toGroup
              |>.guess Scalar g1).toPop Scalar)
            (q + B * (preset.largestAggregateCallsPerBlock +
              2 * preset.MAX_PROPOSER_SLASHINGS.toNat) + 1)) +
        ((q + B * (preset.largestAggregateCallsPerBlock + 2 * preset.MAX_PROPOSER_SLASHINGS.toNat) +
          1 + 4 * (qD + 2 * (B * preset.largestAggregateCallsPerBlock * preset.largestAttesters +
            B * (2 * preset.MAX_PROPOSER_SLASHINGS.toNat))) + 1 : ℕ) : ℝ≥0∞) *
          (Fr.modulus : ℝ≥0∞)⁻¹) :=
  twoRunsAggregateAnyFailProbabilityOn_le_coCdhAdvantage TwoRuns.signedCalls adversary _
    (fun _ z _ _ member => z.1.mem_signedCallList member) hq
    (fun a z hz => z.1.signedCallList_bounds (hB a z hz)) hchar

end EthLib.Consensus.DirectSafety
