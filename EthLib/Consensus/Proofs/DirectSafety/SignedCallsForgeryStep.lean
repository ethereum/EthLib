module

public import EthLib.Consensus.Proofs.DirectSafety.PayloadAttestationCalls
public import EthLib.Consensus.Proofs.DirectSafety.SignedAggregateForgeryStep
public import EthLib.Consensus.Proofs.DirectSafety.SignedForgeryStep
public import EthLib.Consensus.Proofs.DirectSafety.SyncAggregateCalls

/-!
# Proofs: one deposit game for the header and aggregate checks of two runs

A header call is the aggregate call of its one key, so the deposit game covers both checks.

One bound for one forger covers the header and aggregate calls of two runs from a deposit genesis.

A second bound adds the payload attestation calls from Gloas, which the aggregate check reads.

A third bound adds the sync aggregate calls from Altair, each under the keys of its signers.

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

/-- The payload attestation calls of either of two runs, one for each accepted check. -/
def TwoRuns.payloadAttestationCalls (r : TwoRuns preset) :
    Set (Array BLSPubkey × ByteArray × BLSSignature) :=
  DirectSafety.payloadAttestationCalls (r.shared.append r.left) ∪
    DirectSafety.payloadAttestationCalls (r.shared.append r.right)

/-- The payload attestation calls of the shared, left and right runs, each run listed once. -/
def TwoRuns.payloadAttestationCallList (r : TwoRuns preset) :
    List (Array BLSPubkey × ByteArray × BLSSignature) :=
  r.stepList Step.payloadAttestationCallList

/-- The signed calls of two runs with their payload attestation calls. -/
def TwoRuns.signedPayloadCalls (r : TwoRuns preset) :
    Set (Array BLSPubkey × ByteArray × BLSSignature) :=
  r.signedCalls ∪ r.payloadAttestationCalls

/-- The signed calls and payload attestation calls of a forger's output, each run listed once. -/
def TwoRunsAggregateForgery.signedPayloadCallList (f : TwoRunsAggregateForgery preset) :
    List (Array BLSPubkey × ByteArray × BLSSignature) :=
  f.signedCallList ++ f.toTwoRuns.payloadAttestationCallList

/-- The sync aggregate calls of either of two runs, one for each accepted sync check. -/
def TwoRuns.syncAggregateCalls (r : TwoRuns preset) :
    Set (Array BLSPubkey × ByteArray × BLSSignature) :=
  DirectSafety.syncAggregateCalls (r.shared.append r.left) ∪
    DirectSafety.syncAggregateCalls (r.shared.append r.right)

/-- The sync aggregate calls of the shared, left and right runs, each run listed once. -/
def TwoRuns.syncAggregateCallList (r : TwoRuns preset) :
    List (Array BLSPubkey × ByteArray × BLSSignature) :=
  r.stepList Step.syncAggregateCallList

/-- The signed calls of two runs with their payload attestation and sync aggregate calls. -/
def TwoRuns.signedSyncCalls (r : TwoRuns preset) :
    Set (Array BLSPubkey × ByteArray × BLSSignature) :=
  r.signedPayloadCalls ∪ r.syncAggregateCalls

/-- The signed, payload attestation and sync aggregate calls of a forger's output.

Each of the shared, left and right runs is listed once. -/
def TwoRunsAggregateForgery.signedSyncCallList (f : TwoRunsAggregateForgery preset) :
    List (Array BLSPubkey × ByteArray × BLSSignature) :=
  f.signedPayloadCallList ++ f.toTwoRuns.syncAggregateCallList

/-! ## A failed check is a winning signed call -/

/-- The key of a header call of either run from genesis has an accepted deposit in the runs. -/
theorem TwoRunsAggregateForgery.exists_hasDeposit_of_mem_headerCalls
    (f : TwoRunsAggregateForgery preset) {call : BLSPubkey × ByteArray × BLSSignature}
    (hcall : call ∈ f.toTwoRuns.headerCalls) : ∃ data, f.HasDeposit call.1 data :=
  f.exists_hasDeposit_of_left_or_right
    (hcall.imp (verifyCalls_deposited f.initialized ·) (verifyCalls_deposited f.initialized ·))

/-- If EthLib's header check accepts a two-run forgery, a signed call wins at concrete hashes. -/
theorem exists_winsOn_signedCalls_of_not_bls_verifySoundOn
    -- The output of an aggregate forger.
    (f : TwoRunsAggregateForgery preset)
    -- Its runs check signatures with BLS.
    (hbls : f.checks = SignatureChecks.bls)
    -- The bytes of the `n` honest keys, and the messages that each of them signed.
    (pks : Fin n → ByteArray)
    (signed : List (Fin n × ByteArray))
    -- A header call of the two runs accepts, though its honest key never signed its message.
    (hfail : ¬SignatureChecks.bls.VerifySoundOn (· ∈ f.toTwoRuns.headerCalls)
      (HonestSigned pks signed)) :
    -- Some signed call wins in place of the call of the forger.
    ∃ call, ({ f with call := call } : TwoRunsAggregateForgery preset).WinsOn TwoRuns.signedCalls
      pks signed
      -- The message hash is the hash of its message to `G2`.
      (hashPoint call.2.1)
      -- Each key's deposit hash is its deposit hash point.
      ({ f with call := call } : TwoRunsAggregateForgery preset).depositHashPoints := by
  obtain ⟨c, hmem, ⟨j, hj⟩, hfresh, hverify⟩ := exists_wins_of_not_bls_verifySoundOn
    ({ f.toTwoRuns with call := default } : TwoRunsForgery preset) pks signed hfail
  -- The winner is the header call as the aggregate call of its one key.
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

/-- If either EthLib check fails on the calls of two runs, a signed call wins at concrete hashes. -/
theorem exists_winsOn_signedCalls_of_not_bls
    -- The output of an aggregate forger.
    (f : TwoRunsAggregateForgery preset)
    -- Its runs check signatures with BLS.
    (hbls : f.checks = SignatureChecks.bls)
    -- The bytes of the `n` honest keys, and the messages that each of them signed.
    (pks : Fin n → ByteArray)
    (signed : List (Fin n × ByteArray))
    -- An aggregate call of the runs accepts, and an honest key in it never signed its message.
    (hfail : ¬SignatureChecks.bls.AggregateSoundOn (· ∈ f.toTwoRuns.aggregateCalls)
        (HonestSigned pks signed) ∨
      -- Or a header call of the runs accepts, and its honest key never signed its message.
      ¬SignatureChecks.bls.VerifySoundOn (· ∈ f.toTwoRuns.headerCalls)
        (HonestSigned pks signed)) :
    -- Some signed call wins in place of the call of the forger.
    ∃ call, ({ f with call := call } : TwoRunsAggregateForgery preset).WinsOn TwoRuns.signedCalls
      pks signed
      -- The message hash is the hash of its message to `G2`.
      (hashPoint call.2.1)
      -- Each key's deposit hash is its deposit hash point.
      ({ f with call := call } : TwoRunsAggregateForgery preset).depositHashPoints := by
  rcases hfail with aggregate | header
  · obtain ⟨call, hw⟩ := exists_wins_of_not_bls_aggregateSoundOn f hbls pks signed aggregate
    exact ⟨call, TwoRunsAggregateForgery.WinsOn.mono (fun _ => Set.subset_union_left) hw⟩
  · exact exists_winsOn_signedCalls_of_not_bls_verifySoundOn f hbls pks signed header

/-- Every key of a payload attestation call of either run from genesis has an accepted deposit. -/
theorem TwoRunsAggregateForgery.exists_hasDeposit_of_mem_payloadAttestationCalls
    (f : TwoRunsAggregateForgery preset) {call : Array BLSPubkey × ByteArray × BLSSignature}
    (hcall : call ∈ f.toTwoRuns.payloadAttestationCalls) {key : BLSPubkey}
    (hkey : key ∈ call.1) : ∃ data, f.HasDeposit key data :=
  f.exists_hasDeposit_of_left_or_right (hcall.imp
    (payloadAttestationCalls_deposited f.initialized · hkey)
    (payloadAttestationCalls_deposited f.initialized · hkey))

/-- If an EthLib check fails on the calls of two runs, a signed or payload attestation call wins. -/
theorem exists_winsOn_signedPayloadCalls_of_not_bls
    -- The output of an aggregate forger.
    (f : TwoRunsAggregateForgery preset)
    -- Its runs check signatures with BLS.
    (hbls : f.checks = SignatureChecks.bls)
    -- The bytes of the `n` honest keys, and the messages that each of them signed.
    (pks : Fin n → ByteArray)
    (signed : List (Fin n × ByteArray))
    -- An aggregate call of the runs accepts, and an honest key in it never signed its message.
    (hfail : ¬SignatureChecks.bls.AggregateSoundOn (· ∈ f.toTwoRuns.aggregateCalls)
        (HonestSigned pks signed) ∨
      -- Or a header call of the runs accepts, and its honest key never signed its message.
      ¬SignatureChecks.bls.VerifySoundOn (· ∈ f.toTwoRuns.headerCalls)
        (HonestSigned pks signed) ∨
      -- Or a payload attestation call of the runs accepts, and an honest key in it never signed.
      ¬SignatureChecks.bls.AggregateSoundOn (· ∈ f.toTwoRuns.payloadAttestationCalls)
        (HonestSigned pks signed)) :
    -- Some signed or payload attestation call wins in place of the call of the forger.
    ∃ call, ({ f with call := call } : TwoRunsAggregateForgery preset).WinsOn
      TwoRuns.signedPayloadCalls pks signed
      -- The message hash is the hash of its message to `G2`.
      (hashPoint call.2.1)
      -- Each key's deposit hash is its deposit hash point.
      ({ f with call := call } : TwoRunsAggregateForgery preset).depositHashPoints := by
  rcases or_assoc.mpr hfail with signedFail | payload
  · obtain ⟨call, hw⟩ := exists_winsOn_signedCalls_of_not_bls f hbls pks signed signedFail
    exact ⟨call, hw.mono fun _ => Set.subset_union_left⟩
  · exact exists_winsOn_of_not_bls_aggregateSoundOn f hbls pks signed TwoRuns.signedPayloadCalls
      (fun _ member => Or.inr member)
      (fun _ member _ hkey => f.exists_hasDeposit_of_mem_payloadAttestationCalls member hkey)
      payload

/-- Every key of a sync aggregate call of either run from genesis has an accepted deposit. -/
theorem TwoRunsAggregateForgery.exists_hasDeposit_of_mem_syncAggregateCalls
    (f : TwoRunsAggregateForgery preset) {call : Array BLSPubkey × ByteArray × BLSSignature}
    (hcall : call ∈ f.toTwoRuns.syncAggregateCalls) {key : BLSPubkey}
    (hkey : key ∈ call.1) : ∃ data, f.HasDeposit key data :=
  f.exists_hasDeposit_of_left_or_right (hcall.imp
    (syncAggregateCalls_deposited f.initialized · hkey)
    (syncAggregateCalls_deposited f.initialized · hkey))

/-- If an EthLib check fails on the calls of two runs, one such call wins at concrete hashes. -/
theorem exists_winsOn_signedSyncCalls_of_not_bls
    -- The output of an aggregate forger.
    (f : TwoRunsAggregateForgery preset)
    -- Its runs check signatures with BLS.
    (hbls : f.checks = SignatureChecks.bls)
    -- The bytes of the `n` honest keys, and the messages that each of them signed.
    (pks : Fin n → ByteArray)
    (signed : List (Fin n × ByteArray))
    -- An aggregate call of the runs accepts, and an honest key in it never signed its message.
    (hfail : ¬SignatureChecks.bls.AggregateSoundOn (· ∈ f.toTwoRuns.aggregateCalls)
        (HonestSigned pks signed) ∨
      -- Or a header call of the runs accepts, and its honest key never signed its message.
      ¬SignatureChecks.bls.VerifySoundOn (· ∈ f.toTwoRuns.headerCalls)
        (HonestSigned pks signed) ∨
      -- Or a payload attestation call of the runs accepts, and an honest key in it never signed.
      ¬SignatureChecks.bls.AggregateSoundOn (· ∈ f.toTwoRuns.payloadAttestationCalls)
        (HonestSigned pks signed) ∨
      -- Or a sync aggregate call of the runs accepts, and an honest key in it never signed.
      ¬SignatureChecks.bls.AggregateSoundOn (· ∈ f.toTwoRuns.syncAggregateCalls)
        (HonestSigned pks signed)) :
    -- A signed, payload attestation or sync aggregate call wins in place of the call of the forger.
    ∃ call, ({ f with call := call } : TwoRunsAggregateForgery preset).WinsOn
      TwoRuns.signedSyncCalls pks signed
      -- The message hash is the hash of its message to `G2`.
      (hashPoint call.2.1)
      -- Each key's deposit hash is its deposit hash point.
      ({ f with call := call } : TwoRunsAggregateForgery preset).depositHashPoints := by
  rcases or_assoc.mpr (hfail.imp_right or_assoc.mpr) with earlier | sync
  · obtain ⟨call, hw⟩ := exists_winsOn_signedPayloadCalls_of_not_bls f hbls pks signed earlier
    exact ⟨call, hw.mono fun _ => Set.subset_union_left⟩
  · exact exists_winsOn_of_not_bls_aggregateSoundOn f hbls pks signed TwoRuns.signedSyncCalls
      (fun _ member => Or.inr member)
      (fun _ member _ hkey => f.exists_hasDeposit_of_mem_syncAggregateCalls member hkey) sync

/-! ## The lists and their size -/

/-- Each signed call of the two runs of a forger's output is in its list. -/
theorem TwoRunsAggregateForgery.mem_signedCallList (f : TwoRunsAggregateForgery preset)
    {call : Array BLSPubkey × ByteArray × BLSSignature} (member : call ∈ f.toTwoRuns.signedCalls) :
    call ∈ f.signedCallList := by
  unfold TwoRunsAggregateForgery.signedCallList
  rcases member with aggregate | ⟨c, header, rfl⟩
  · exact List.mem_append_left _ (f.mem_aggregateCallList aggregate)
  · exact List.mem_append_right _ (List.mem_map_of_mem (f.toTwoRuns.mem_headerCallList header))

/-- The signed-call list of runs of at most `B` blocks has at most `B` times a block's calls.

The same holds for their keys, counted each time a call lists them. -/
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

/-- Each payload attestation call of two runs is in their list. -/
theorem TwoRuns.mem_payloadAttestationCallList (r : TwoRuns preset)
    {call : Array BLSPubkey × ByteArray × BLSSignature}
    (member : call ∈ r.payloadAttestationCalls) : call ∈ r.payloadAttestationCallList :=
  r.mem_stepList _
    (member.imp Run.mem_payloadAttestationCallList Run.mem_payloadAttestationCallList)

/-- The payload attestation calls of two runs list at most `PTC_SIZE` keys per call.

The count takes each key every time a call lists it. -/
theorem TwoRuns.keyCount_payloadAttestationCallList_le (r : TwoRuns preset) :
    (r.payloadAttestationCallList.map fun call => call.1.size).sum ≤
      r.payloadAttestationCallList.length * preset.PTC_SIZE.toNat :=
  sum_map_le fun _ =>
    r.of_mem_stepList _ fun _ _ => Run.keys_size_le_of_mem_payloadAttestationCallList

/-- Each signed or payload attestation call of the two runs of a forger's output is in its list. -/
theorem TwoRunsAggregateForgery.mem_signedPayloadCallList (f : TwoRunsAggregateForgery preset)
    {call : Array BLSPubkey × ByteArray × BLSSignature}
    (member : call ∈ f.toTwoRuns.signedPayloadCalls) : call ∈ f.signedPayloadCallList := by
  unfold TwoRunsAggregateForgery.signedPayloadCallList
  rcases member with signed | payload
  · exact List.mem_append_left _ (f.mem_signedCallList signed)
  · exact List.mem_append_right _ (f.toTwoRuns.mem_payloadAttestationCallList payload)

/-- A list of calls joined to a second list has at most the calls and the keys of both.

The second list has at most `B * m` calls, of at most `s` keys each. -/
private theorem append_bounds {calls more : List (Array BLSPubkey × ByteArray × BLSSignature)}
    {B a k m s : ℕ} (length : calls.length ≤ B * a)
    (keys : (calls.map fun call => call.1.size).sum ≤ k) (moreLength : more.length ≤ B * m)
    (moreKeys : (more.map fun call => call.1.size).sum ≤ more.length * s) :
    (calls ++ more).length ≤ B * (a + m) ∧
      ((calls ++ more).map fun call => call.1.size).sum ≤ k + B * m * s := by
  have := moreKeys.trans (Nat.mul_le_mul_right s moreLength)
  simp only [List.length_append, List.map_append, List.sum_append, Nat.mul_add]
  omega

/-- The signed and payload attestation call list has at most `B` times a block's calls. -/
theorem TwoRunsAggregateForgery.signedPayloadCallList_bounds
    -- The output of an aggregate forger.
    (f : TwoRunsAggregateForgery preset)
    -- Its shared, left and right runs have at most `B` blocks in all.
    {B : ℕ} (blocks : f.shared.blockCount + f.left.blockCount + f.right.blockCount ≤ B) :
    -- The list has at most `B` times a block's aggregate, header and payload attestation calls.
    f.signedPayloadCallList.length ≤
        B * (preset.largestAggregateCallsPerBlock + 2 * preset.MAX_PROPOSER_SLASHINGS.toNat +
          preset.MAX_PAYLOAD_ATTESTATIONS.toNat) ∧
      -- The keys, counted with repeats, are at most `B` times the keys a block's calls can list.
      (f.signedPayloadCallList.map fun call => call.1.size).sum ≤
        B * preset.largestAggregateCallsPerBlock * preset.largestAttesters +
          B * (2 * preset.MAX_PROPOSER_SLASHINGS.toNat) +
          B * preset.MAX_PAYLOAD_ATTESTATIONS.toNat * preset.PTC_SIZE.toNat := by
  obtain ⟨calls, keys⟩ := f.signedCallList_bounds blocks
  exact append_bounds calls keys
    (f.toTwoRuns.length_stepList_le _ Run.length_payloadAttestationCallList_le blocks)
    f.toTwoRuns.keyCount_payloadAttestationCallList_le

/-- Each sync aggregate call of two runs is in their list. -/
theorem TwoRuns.mem_syncAggregateCallList (r : TwoRuns preset)
    {call : Array BLSPubkey × ByteArray × BLSSignature}
    (member : call ∈ r.syncAggregateCalls) : call ∈ r.syncAggregateCallList :=
  r.mem_stepList _ (member.imp Run.mem_syncAggregateCallList Run.mem_syncAggregateCallList)

/-- The sync aggregate calls of two runs list at most `SYNC_COMMITTEE_SIZE` keys per call.

The count takes each key every time a call lists it. -/
theorem TwoRuns.keyCount_syncAggregateCallList_le (r : TwoRuns preset) :
    (r.syncAggregateCallList.map fun call => call.1.size).sum ≤
      r.syncAggregateCallList.length * preset.SYNC_COMMITTEE_SIZE.toNat :=
  sum_map_le fun _ =>
    r.of_mem_stepList _ fun _ _ => Run.keys_size_le_of_mem_syncAggregateCallList

/-- Each signed, payload attestation or sync aggregate call of a forger's runs is in its list. -/
theorem TwoRunsAggregateForgery.mem_signedSyncCallList (f : TwoRunsAggregateForgery preset)
    {call : Array BLSPubkey × ByteArray × BLSSignature}
    (member : call ∈ f.toTwoRuns.signedSyncCalls) : call ∈ f.signedSyncCallList := by
  unfold TwoRunsAggregateForgery.signedSyncCallList
  rcases member with signed | sync
  · exact List.mem_append_left _ (f.mem_signedPayloadCallList signed)
  · exact List.mem_append_right _ (f.toTwoRuns.mem_syncAggregateCallList sync)

/-- The list with the sync aggregate calls has at most `B` times a block's calls. -/
theorem TwoRunsAggregateForgery.signedSyncCallList_bounds
    -- The output of an aggregate forger.
    (f : TwoRunsAggregateForgery preset)
    -- Its shared, left and right runs have at most `B` blocks in all.
    {B : ℕ} (blocks : f.shared.blockCount + f.left.blockCount + f.right.blockCount ≤ B) :
    -- The list has at most `B` times a block's aggregate, header, payload and one sync call.
    f.signedSyncCallList.length ≤
        B * (preset.largestAggregateCallsPerBlock + 2 * preset.MAX_PROPOSER_SLASHINGS.toNat +
          preset.MAX_PAYLOAD_ATTESTATIONS.toNat + 1) ∧
      -- The keys, counted with repeats, are at most `B` times the keys a block's calls can list.
      (f.signedSyncCallList.map fun call => call.1.size).sum ≤
        B * preset.largestAggregateCallsPerBlock * preset.largestAttesters +
          B * (2 * preset.MAX_PROPOSER_SLASHINGS.toNat) +
          B * preset.MAX_PAYLOAD_ATTESTATIONS.toNat * preset.PTC_SIZE.toNat +
          B * preset.SYNC_COMMITTEE_SIZE.toNat := by
  obtain ⟨calls, keys⟩ := f.signedPayloadCallList_bounds blocks
  -- A block gives at most one sync aggregate call.
  have bounds := append_bounds (m := 1) calls keys
    (f.toTwoRuns.length_stepList_le _
      (fun run => (Nat.mul_one _).symm ▸ run.length_syncAggregateCallList_le) blocks)
    f.toTwoRuns.keyCount_syncAggregateCallList_le
  rwa [Nat.mul_one] at bounds

/-! ## The bound -/

/-- **A signed call of two runs with at most `B` blocks rarely wins at the oracle's hashes.**

The bound is the deposit game's at `q + H + 1` message and `qD + 2 * K` deposit hash calls.

Applying it to Ethereum assumes honest keys sign only their own deposits and Ethereum signing roots.

It also treats the hash to `G2` of a deposit signing root as the oracle on its tagged pair.

In the game, the honest signer signs deposit pairs only for its own key.

The game's deposit oracle hashes tagged pairs of key bytes and extra data, not signing roots. -/
theorem twoRunsAggregateAnyFailProbabilityOn_signedCalls_le_coCdhAdvantage_of_blockCount_le
    [NeZero n]
    -- A forger of the deposit game, which draws honest scalars uniformly, zero included.
    (adversary : TwoRunsAggregateOnlyAdversary preset n)
    {q qD B : ℕ}
    -- Each run of the forger makes at most `q` message and `qD` deposit hash calls.
    (hq : TwoRunsAggregateOnlyHashCallBound adversary q qD)
    -- The shared, left and right runs of each forger output have at most `B` blocks in all.
    (hB : ∀ a, ∀ z ∈ support (adversary.runAt a),
      z.1.shared.blockCount + z.1.left.blockCount + z.1.right.blockCount ≤ B)
    -- `2 * (qD + 2 * K) + 1` is at most the field order, for `K` key listings in `B` blocks.
    (hchar : 2 * (qD + 2 * (B * preset.largestAggregateCallsPerBlock * preset.largestAttesters +
      B * (2 * preset.MAX_PROPOSER_SLASHINGS.toNat))) + 1 ≤ Fr.modulus) :
    -- The chance that a listed signed call wins at the oracle's hashes is at most this bound.
    twoRunsAggregateAnyFailProbabilityOn TwoRuns.signedCalls adversary (·.signedCallList) ≤
      -- It is `n` times a sum whose first term is `q + H + 1` times the co-CDH advantage.
      n * ((q + B * (preset.largestAggregateCallsPerBlock +
          2 * preset.MAX_PROPOSER_SLASHINGS.toNat) + 1 : ℕ) *
        coCdhAdvantage Scalar g1 g2
          (Pop.reduction (F := Scalar) g2
            (((adversary.withCallsOn TwoRuns.signedCalls (·.signedCallList)).toMultiDeposit.toGroup
              |>.guess Scalar g1).toPop Scalar)
            (q + B * (preset.largestAggregateCallsPerBlock +
              2 * preset.MAX_PROPOSER_SLASHINGS.toNat) + 1)) +
        -- The second term of the sum is `q + H + 1 + 4 * (qD + 2 * K) + 1` over the field order.
        ((q + B * (preset.largestAggregateCallsPerBlock + 2 * preset.MAX_PROPOSER_SLASHINGS.toNat) +
          1 + 4 * (qD + 2 * (B * preset.largestAggregateCallsPerBlock * preset.largestAttesters +
            B * (2 * preset.MAX_PROPOSER_SLASHINGS.toNat))) + 1 : ℕ) : ℝ≥0∞) *
          (Fr.modulus : ℝ≥0∞)⁻¹) :=
  -- The replay of a block lists at most `c` aggregate calls of at most `v` keys each.
  twoRunsAggregateAnyFailProbabilityOn_le_coCdhAdvantage TwoRuns.signedCalls adversary _
    -- It also lists two header calls of one key for each of at most `p` proposer slashings.
    (fun _ z _ _ member => z.1.mem_signedCallList member) hq
    -- So `H = B * (c + 2 * p)` bounds the calls, and `K = B * c * v + B * (2 * p)` the listings.
    (fun a z hz => z.1.signedCallList_bounds (hB a z hz)) hchar

/-- **A signed or payload attestation call of at most `B` blocks rarely wins at oracle hashes.**

The bound is the deposit game's at `q + H + 1` message and `qD + 2 * K` deposit hash calls.

Applying it to Ethereum assumes honest keys sign only their own deposits and Ethereum signing roots.

It also treats the hash to `G2` of a deposit signing root as the oracle on its tagged pair.

In the game, the honest signer signs deposit pairs only for its own key.

The game's deposit oracle hashes tagged pairs of key bytes and extra data, not signing roots. -/
theorem twoRunsAggregateAnyFailProbabilityOn_signedPayloadCalls_le_coCdhAdvantage_of_blockCount_le
    [NeZero n]
    -- A forger of the deposit game, which draws honest scalars uniformly, zero included.
    (adversary : TwoRunsAggregateOnlyAdversary preset n)
    {q qD B : ℕ}
    -- Each run of the forger makes at most `q` message and `qD` deposit hash calls.
    (hq : TwoRunsAggregateOnlyHashCallBound adversary q qD)
    -- The shared, left and right runs of each forger output have at most `B` blocks in all.
    (hB : ∀ a, ∀ z ∈ support (adversary.runAt a),
      z.1.shared.blockCount + z.1.left.blockCount + z.1.right.blockCount ≤ B)
    -- `2 * (qD + 2 * K) + 1` is at most the field order, for `K` key listings in `B` blocks.
    (hchar : 2 * (qD + 2 * (B * preset.largestAggregateCallsPerBlock * preset.largestAttesters +
      B * (2 * preset.MAX_PROPOSER_SLASHINGS.toNat) +
      B * preset.MAX_PAYLOAD_ATTESTATIONS.toNat * preset.PTC_SIZE.toNat)) + 1 ≤ Fr.modulus) :
    -- The chance that a listed signed or payload attestation call wins is at most this bound.
    twoRunsAggregateAnyFailProbabilityOn TwoRuns.signedPayloadCalls adversary
        (·.signedPayloadCallList) ≤
      -- It is `n` times a sum whose first term is `q + H + 1` times the co-CDH advantage.
      n * ((q + B * (preset.largestAggregateCallsPerBlock +
          2 * preset.MAX_PROPOSER_SLASHINGS.toNat + preset.MAX_PAYLOAD_ATTESTATIONS.toNat) +
          1 : ℕ) *
        coCdhAdvantage Scalar g1 g2
          (Pop.reduction (F := Scalar) g2
            (((adversary.withCallsOn TwoRuns.signedPayloadCalls
                (·.signedPayloadCallList)).toMultiDeposit.toGroup
              |>.guess Scalar g1).toPop Scalar)
            (q + B * (preset.largestAggregateCallsPerBlock +
              2 * preset.MAX_PROPOSER_SLASHINGS.toNat + preset.MAX_PAYLOAD_ATTESTATIONS.toNat) +
              1)) +
        -- The second term of the sum is `q + H + 1 + 4 * (qD + 2 * K) + 1` over the field order.
        ((q + B * (preset.largestAggregateCallsPerBlock + 2 * preset.MAX_PROPOSER_SLASHINGS.toNat +
            preset.MAX_PAYLOAD_ATTESTATIONS.toNat) + 1 +
          4 * (qD + 2 * (B * preset.largestAggregateCallsPerBlock * preset.largestAttesters +
            B * (2 * preset.MAX_PROPOSER_SLASHINGS.toNat) +
            B * preset.MAX_PAYLOAD_ATTESTATIONS.toNat * preset.PTC_SIZE.toNat)) + 1 : ℕ) : ℝ≥0∞) *
          (Fr.modulus : ℝ≥0∞)⁻¹) :=
  -- A block lists up to `c` aggregate calls of `v` keys and `m` payload attestations of `s` keys.
  twoRunsAggregateAnyFailProbabilityOn_le_coCdhAdvantage TwoRuns.signedPayloadCalls adversary _
    -- It also lists two header calls of one key for each of at most `p` proposer slashings.
    (fun _ z _ _ member => z.1.mem_signedPayloadCallList member) hq
    -- So `H = B * (c + 2 * p + m)` bounds the calls, and `K = B * c * v + B * (2 * p) + B * m * s`.
    (fun a z hz => z.1.signedPayloadCallList_bounds (hB a z hz)) hchar

/-- **A signed, payload attestation or sync aggregate call rarely wins at oracle hashes.**

The bound is the deposit game's at `q + H + 1` message and `qD + 2 * K` deposit hash calls.

Applying it to Ethereum assumes honest keys sign only their own deposits and Ethereum signing roots.

It also treats the hash to `G2` of a deposit signing root as the oracle on its tagged pair.

In the game, the honest signer signs deposit pairs only for its own key.

The game's deposit oracle hashes tagged pairs of key bytes and extra data, not signing roots. -/
theorem twoRunsAggregateAnyFailProbabilityOn_signedSyncCalls_le_coCdhAdvantage_of_blockCount_le
    [NeZero n]
    -- A forger of the deposit game, which draws honest scalars uniformly, zero included.
    (adversary : TwoRunsAggregateOnlyAdversary preset n)
    {q qD B : ℕ}
    -- Each run of the forger makes at most `q` message and `qD` deposit hash calls.
    (hq : TwoRunsAggregateOnlyHashCallBound adversary q qD)
    -- The shared, left and right runs of each forger output have at most `B` blocks in all.
    (hB : ∀ a, ∀ z ∈ support (adversary.runAt a),
      z.1.shared.blockCount + z.1.left.blockCount + z.1.right.blockCount ≤ B)
    -- `2 * (qD + 2 * K) + 1` is at most the field order, for `K` key listings in `B` blocks.
    (hchar : 2 * (qD + 2 * (B * preset.largestAggregateCallsPerBlock * preset.largestAttesters +
      B * (2 * preset.MAX_PROPOSER_SLASHINGS.toNat) +
      B * preset.MAX_PAYLOAD_ATTESTATIONS.toNat * preset.PTC_SIZE.toNat +
      B * preset.SYNC_COMMITTEE_SIZE.toNat)) + 1 ≤ Fr.modulus) :
    -- A listed signed, payload attestation or sync call wins with at most this probability.
    twoRunsAggregateAnyFailProbabilityOn TwoRuns.signedSyncCalls adversary
        (·.signedSyncCallList) ≤
      -- It is `n` times a sum whose first term is `q + H + 1` times the co-CDH advantage.
      n * ((q + B * (preset.largestAggregateCallsPerBlock +
          2 * preset.MAX_PROPOSER_SLASHINGS.toNat + preset.MAX_PAYLOAD_ATTESTATIONS.toNat + 1) +
          1 : ℕ) *
        coCdhAdvantage Scalar g1 g2
          (Pop.reduction (F := Scalar) g2
            (((adversary.withCallsOn TwoRuns.signedSyncCalls
                (·.signedSyncCallList)).toMultiDeposit.toGroup
              |>.guess Scalar g1).toPop Scalar)
            (q + B * (preset.largestAggregateCallsPerBlock +
              2 * preset.MAX_PROPOSER_SLASHINGS.toNat + preset.MAX_PAYLOAD_ATTESTATIONS.toNat +
              1) + 1)) +
        -- The second term of the sum is `q + H + 1 + 4 * (qD + 2 * K) + 1` over the field order.
        ((q + B * (preset.largestAggregateCallsPerBlock + 2 * preset.MAX_PROPOSER_SLASHINGS.toNat +
            preset.MAX_PAYLOAD_ATTESTATIONS.toNat + 1) + 1 +
          4 * (qD + 2 * (B * preset.largestAggregateCallsPerBlock * preset.largestAttesters +
            B * (2 * preset.MAX_PROPOSER_SLASHINGS.toNat) +
            B * preset.MAX_PAYLOAD_ATTESTATIONS.toNat * preset.PTC_SIZE.toNat +
            B * preset.SYNC_COMMITTEE_SIZE.toNat)) + 1 : ℕ) : ℝ≥0∞) *
          (Fr.modulus : ℝ≥0∞)⁻¹) :=
  -- A block lists up to `c` aggregate calls of `v` keys and `m` payload attestations of `s` keys.
  twoRunsAggregateAnyFailProbabilityOn_le_coCdhAdvantage TwoRuns.signedSyncCalls adversary _
    -- It also lists two one-key calls for each of `p` proposer slashings, a sync call of `y` keys.
    (fun _ z _ _ member => z.1.mem_signedSyncCallList member) hq
    -- So `H = B * (c + 2 * p + m + 1)`, and `K = B * c * v + B * (2 * p) + B * m * s + B * y`.
    (fun a z hz => z.1.signedSyncCallList_bounds (hB a z hz)) hchar

end EthLib.Consensus.DirectSafety
