module

public import EthLib.Base.U256
public import EthLib.Consensus.Proofs.HonestBuilder
public import EthLib.Consensus.Proofs.XmssLeaves
public import EthLib.Cryptography.Hash.Keccak
public import EthLib.Cryptography.Proofs.Xmss.SignatureLeaves

/-!
# Proofs of leaf freshness for the signatures released by one leanXMSS key

Count every [proof of possession][pop] and consensus signature as soon as the signer releases it.

The counter proves freshness independently of the [leaf schedule][schedule].

[pop]: https://github.com/ethereum/EIPs/blob/255a0b123e449404e1fa8c732cd14a5afda3ca2b/EIPS/eip-8483.md#reusing-a-leaf-for-proofs-of-possession
[schedule]: https://github.com/ethereum/EIPs/blob/255a0b123e449404e1fa8c732cd14a5afda3ca2b/EIPS/eip-8530.md#keys-and-signatures
-/

@[expose] public section

namespace EthLib.Consensus

open Base Cryptography.Bls Cryptography.Hash.Keccak Cryptography.Xmss

/-- The 40-byte message for a [validator][validator] or [builder][builder] registration.

[validator]: https://github.com/ethereum/EIPs/blob/255a0b123e449404e1fa8c732cd14a5afda3ca2b/EIPS/eip-8483.md#add-pq-registration-request
[builder]: https://github.com/ethereum/EIPs/blob/255a0b123e449404e1fa8c732cd14a5afda3ca2b/EIPS/eip-8483.md#builder-pq-registration-request-contract
-/
def xmssRegistrationMessage (chainId : U256) (bls : BLSPubkey) (pubkey : XMSSPubkey) : Bytes40 :=
  -- Hash the domain label without a trailing zero.
  let domain := keccak256 "leanXMSS registration proof of possession v1".toUTF8
  -- Pad the hash of the domain, big-endian chain ID and both keys with eight zero bytes.
  padToMessage (keccak256 (bytesOfVector domain ++ bytesOfVector (U256.toBeBytes chainId) ++
    bytesOfVector bls.bytes ++ bytesOfVector pubkey.bytes))

/-- The use of a new signature, independent of its inclusion on chain. -/
inductive XmssPurpose where
  | registration (chainId : U256) (bls : BLSPubkey)
  | validator (duty : XmssDuty)
  | bid
  | envelope

/-- The bytes released by a successful signing call at the given leaf. -/
inductive XmssPurpose.SignedAt (pubkey : XMSSPubkey) (prover : XMSSProver) (key : Bytes32)
    (leaf : UInt64) (signature : XMSSSignature) : XmssPurpose → Prop where
  /-- The external registration tool must supply this signing equation. -/
  | registration {chainId : U256} {bls : BLSPubkey}
      (signed : signature = prover.sign key leaf (xmssRegistrationMessage chainId bls pubkey)) :
      SignedAt pubkey prover key leaf signature (.registration chainId bls)
  | validator {preset : Preset} {fork : Fork} {config : Config} {state : BeaconState preset fork}
      {duty : XmssDuty} (signed : duty.SignedAt config state prover key leaf signature) :
      SignedAt pubkey prover key leaf signature (.validator duty)
  | bid {preset : Preset} {fork signerFork : Fork} {config : Config}
      {state : BeaconState preset signerFork} {bid : ExecutionPayloadBid preset fork}
      (signed : getExecutionPayloadBidXmssSignature config state prover bid key leaf =
        .ok signature) :
      SignedAt pubkey prover key leaf signature .bid
  | envelope {preset : Preset} {fork : Fork} {config : Config} {state : BeaconState preset fork}
      {envelope : ExecutionPayloadEnvelope preset fork}
      (signed : getExecutionPayloadEnvelopeXmssSignature config state prover envelope key leaf =
        .ok signature) :
      SignedAt pubkey prover key leaf signature .envelope

variable {pubkey : XMSSPubkey} {prover : XMSSProver} {key : Bytes32} {leaf : UInt64}
  {signature : XMSSSignature} {purpose : XmssPurpose}

/-- For each kind of call the prover signs at the supplied leaf. -/
theorem XmssPurpose.SignedAt.signs (signed : purpose.SignedAt pubkey prover key leaf signature) :
    ∃ message, signature = prover.sign key leaf message := by
  cases signed with
  | registration made => exact ⟨_, made⟩
  | validator made =>
    obtain ⟨_, equation⟩ := made.signs
    exact ⟨_, equation⟩
  | bid made =>
    obtain ⟨_, _, equation⟩ := getExecutionPayloadBidXmssSignature_signsAt made
    exact ⟨_, equation⟩
  | envelope made =>
    obtain ⟨_, _, equation⟩ := getExecutionPayloadEnvelopeXmssSignature_signsAt made
    exact ⟨_, equation⟩

/-- When the prover encodes the requested leaf, leanVM reads that leaf from the signature. -/
theorem XmssPurpose.SignedAt.leafIndex_eq
    (signed : purpose.SignedAt pubkey prover key leaf signature)
    (encodes : prover.EncodesLeafOn key) (valid : leaf < XMSS_KEY_LEAVES) :
    signature.toLeanVM.fields.leafIndex.val = leaf.toNat := by
  obtain ⟨message, rfl⟩ := signed.signs
  exact encodes leaf message valid

/-- The first four bytes of the 2,264-byte signature encode the draw in big-endian order. -/
theorem XmssPurpose.SignedAt.take_four (signed : purpose.SignedAt pubkey prover key leaf signature)
    (encodes : prover.EncodesLeafOn key) (valid : leaf < XMSS_KEY_LEAVES) :
    signature.toList.take 4 =
      (HashSig.littleEndianBytes 4 (BitVec.ofNat 32 leaf.toNat)).reverse := by
  rw [← signature.bigEndianBytes_leafIndex_toLeanVM, signed.leafIndex_eq encodes valid]

/-! ## One serialized allocator per public key -/

/-- An event in the signing history of one key. -/
inductive XmssEvent where
  | release (purpose : XmssPurpose) (signature : XMSSSignature)
  | retransmit (signature : XMSSSignature)
  | failed
  | exhausted
  /-- Persist, crash or restart. -/
  | control

/-- Only a fresh signing call adds bytes to the release history. -/
def XmssEvent.fresh : XmssEvent → Option (XmssPurpose × XMSSSignature)
  | .release purpose signature => some (purpose, signature)
  | _ => none

/-- Leaf indices read from the fresh signatures in order. -/
def xmssReleaseLeaves (events : List XmssEvent) : List Nat :=
  (events.filterMap XmssEvent.fresh).map fun (_, sig) => sig.toLeanVM.fields.leafIndex.val

/-- One trace contains every release for the 40-byte public key across roles, indices and chains.

The trusted key assignment maps each secret used by the prover to its public key.

All aliases share this trace and its starting history. -/
inductive XmssReleaseTrace (publicKey : Bytes32 → XMSSPubkey) (pubkey : XMSSPubkey)
    (prover : XMSSProver) (first : XmssSigner) : List XmssEvent → XmssSigner → Prop where
  | start : XmssReleaseTrace publicKey pubkey prover first [] first
  | control {events signer next}
      (prior : XmssReleaseTrace publicKey pubkey prover first events signer)
      (step : XmssSignerStep signer [] next) :
      XmssReleaseTrace publicKey pubkey prover first (events ++ [.control]) next
  /-- A failure before allocation changes neither counter. -/
  | failed {events signer} (prior : XmssReleaseTrace publicKey pubkey prover first events signer) :
      XmssReleaseTrace publicKey pubkey prover first (events ++ [.failed]) signer
  /-- A failed request may spend a covered leaf without releasing any bytes. -/
  | discard {events signer next leaf}
      (prior : XmssReleaseTrace publicKey pubkey prover first events signer)
      (step : XmssSignerStep signer [leaf] next) :
      XmssReleaseTrace publicKey pubkey prover first (events ++ [.failed]) next
  | exhausted {events signer counter}
      (prior : XmssReleaseTrace publicKey pubkey prover first events signer)
      (running : signer.memory = some counter)
      (refused : getNextXmssLeafIndex counter = .error (.keyExhausted counter.nextLeafIndex)) :
      XmssReleaseTrace publicKey pubkey prover first (events ++ [.exhausted]) signer
  /-- Send exactly the stored bytes of an earlier release without calling the signer. -/
  | retransmit {events signer purpose signature}
      (prior : XmssReleaseTrace publicKey pubkey prover first events signer)
      (stored : (purpose, signature) ∈ events.filterMap XmssEvent.fresh) :
      XmssReleaseTrace publicKey pubkey prover first (events ++ [.retransmit signature]) signer
  /-- The draw requires the durable record to cover the leaf before the call releases bytes. -/
  | release {events signer next leaf key purpose signature}
      (prior : XmssReleaseTrace publicKey pubkey prover first events signer)
      (step : XmssSignerStep signer [leaf] next) (owns : publicKey key = pubkey)
      (signed : XmssPurpose.SignedAt pubkey prover key leaf signature purpose) :
      XmssReleaseTrace publicKey pubkey prover first (events ++ [.release purpose signature]) next

namespace XmssReleaseTrace

variable {publicKey : Bytes32 → XMSSPubkey} {first middle last : XmssSigner}
  {events more : List XmssEvent} {used draws : List UInt64}

private theorem append_run (run : XmssSignerRun first draws middle) {later : List UInt64}
    (rest : XmssSignerRun middle later last) :
    XmssSignerRun first (draws ++ later) last := by
  induction run with
  | done => exact rest
  | step step _ ih =>
    rw [List.append_assoc]
    exact .step step (ih rest)

/-- Decoded releases form a sublist of the draws because a failed request can spend a leaf. -/
theorem exists_run (trace : XmssReleaseTrace publicKey pubkey prover first events last)
    (encodes : ∀ sk, publicKey sk = pubkey → prover.EncodesLeafOn sk) :
    ∃ draws, XmssSignerRun first draws last ∧
      (xmssReleaseLeaves events).Sublist (draws.map UInt64.toNat) := by
  induction trace with
  | start => exact ⟨[], .done _, .refl _⟩
  | control _ step ih =>
    obtain ⟨draws, run, sub⟩ := ih
    refine ⟨draws, ?_, ?_⟩
    · simpa using append_run run (.step step (.done _))
    · simpa [xmssReleaseLeaves, List.filterMap_cons, XmssEvent.fresh] using sub
  | failed _ ih | exhausted _ _ _ ih | retransmit _ _ ih =>
    simpa [xmssReleaseLeaves, List.filterMap_cons, XmssEvent.fresh] using ih
  | @discard _ _ _ leaf _ step ih =>
    obtain ⟨draws, run, sub⟩ := ih
    -- Count this draw in the allocator run alone.
    refine ⟨draws ++ [leaf], append_run run (.step step (.done _)), ?_⟩
    simpa [xmssReleaseLeaves, List.filterMap_cons, XmssEvent.fresh] using
      sub.trans (List.sublist_append_left _ [leaf.toNat])
  | @release _ _ _ leaf key _ _ _ step owns signed ih =>
    obtain ⟨draws, run, sub⟩ := ih
    have valid := step.lt_keyLeaves leaf (by simp)
    have decoded := signed.leafIndex_eq (encodes key owns) valid
    refine ⟨draws ++ [leaf], append_run run (.step step (.done _)), ?_⟩
    simpa [xmssReleaseLeaves, XmssEvent.fresh, decoded] using sub.append_right [leaf.toNat]

private theorem nodup_of_run {indices : List Nat} (run : XmssSignerRun first draws last)
    (sub : indices.Sublist (draws.map UInt64.toNat)) (distinct : used.Nodup)
    (below : ∀ i ∈ used, first.Below i) :
    (used.map UInt64.toNat ++ indices).Nodup := by
  have fresh := (run.nodup_append distinct below).1.map
    (f := UInt64.toNat) (fun _ _ => UInt64.toNat_inj.mp)
  rw [List.map_append] at fresh
  exact fresh.sublist (sub.append_left _)

/-- No decoded release repeats an earlier index or another release for the same public key.

The trusted history must include every earlier use and lie below both starting counters. -/
theorem nodup_append (trace : XmssReleaseTrace publicKey pubkey prover first events last)
    (encodes : ∀ sk, publicKey sk = pubkey → prover.EncodesLeafOn sk)
    (distinct : used.Nodup) (below : ∀ i ∈ used, first.Below i) :
    (used.map UInt64.toNat ++ xmssReleaseLeaves events).Nodup := by
  obtain ⟨_, run, sub⟩ := trace.exists_run encodes
  exact nodup_of_run run sub distinct below

/-- The same history protects each prefix, including one that ends during a reservation. -/
theorem nodup_append_prefix (trace : XmssReleaseTrace publicKey pubkey prover first events last)
    (encodes : ∀ sk, publicKey sk = pubkey → prover.EncodesLeafOn sk)
    (distinct : used.Nodup) (below : ∀ i ∈ used, first.Below i)
    {initial : List XmssEvent} (part : initial.IsPrefix events) :
    (used.map UInt64.toNat ++ xmssReleaseLeaves initial).Nodup := by
  have whole := trace.nodup_append encodes distinct below
  exact whole.sublist (((part.sublist.filterMap XmssEvent.fresh).map _).append_left _)

/-- Each fresh signature carries an index below the key's capacity. -/
theorem lt_keyLeaves (trace : XmssReleaseTrace publicKey pubkey prover first events last)
    (encodes : ∀ sk, publicKey sk = pubkey → prover.EncodesLeafOn sk) :
    ∀ i ∈ xmssReleaseLeaves events, i < 2 ^ 32 := by
  obtain ⟨_, run, sub⟩ := trace.exists_run encodes
  intro i member
  obtain ⟨leaf, drawn, rfl⟩ := List.mem_map.mp (sub.subset member)
  exact UInt64.lt_iff_toNat_lt.mp (run.lt_keyLeaves leaf drawn)

/-- The history and both sets of signatures stay disjoint through a crash and restart. -/
theorem nodup_append_restart
    -- Both traces use the same public key and the same assignment of secret keys.
    (trace : XmssReleaseTrace publicKey pubkey prover first events middle)
    -- A restart recovers the durable counter and loses any unused reservation.
    (rest : XmssReleaseTrace publicKey pubkey prover
      { middle with memory := some middle.record } more last)
    -- The prover encodes each draw for this public key.
    (encodes : ∀ sk, publicKey sk = pubkey → prover.EncodesLeafOn sk)
    -- The trusted history has no duplicate.
    (distinct : used.Nodup)
    -- Each starting counter is past every earlier use.
    (below : ∀ i ∈ used, first.Below i) :
    -- The decoded leaves before and after the restart extend that history without repetition.
    (used.map UInt64.toNat ++ (xmssReleaseLeaves events ++ xmssReleaseLeaves more)).Nodup := by
  obtain ⟨_, run, sub⟩ := trace.exists_run encodes
  obtain ⟨_, later, tail⟩ := rest.exists_run encodes
  have resumed := XmssSignerRun.step (.crash middle) (.step (.restart _) later)
  apply nodup_of_run (append_run run resumed) _ distinct below
  rw [List.map_append]
  exact sub.append tail

/-- After restart even unused leaves below the durable counter are lost. -/
theorem le_of_restart {record : XMSSLeafCounter}
    (trace : XmssReleaseTrace publicKey pubkey prover
      { record, memory := some record } events last)
    (encodes : ∀ sk, publicKey sk = pubkey → prover.EncodesLeafOn sk) :
    ∀ i ∈ xmssReleaseLeaves events, record.nextLeafIndex.toNat ≤ i := by
  obtain ⟨_, run, sub⟩ := trace.exists_run encodes
  intro i member
  obtain ⟨leaf, drawn, rfl⟩ := List.mem_map.mp (sub.subset member)
  -- Any smaller leaf could already have been spent before this restart.
  apply Nat.le_of_not_gt
  intro smaller
  have lt := UInt64.lt_iff_toNat_lt.mpr smaller
  have safe := run.nodup_append (List.nodup_singleton leaf) (by
    intro i hit
    obtain rfl := List.mem_singleton.mp hit
    exact ⟨lt, by simpa using lt⟩)
  exact (List.nodup_cons.mp safe.1).1 drawn

/-- Restarting at or beyond exhaustion cannot release another fresh signature. -/
theorem nil_of_exhausted {record : XMSSLeafCounter}
    (trace : XmssReleaseTrace publicKey pubkey prover
      { record, memory := some record } events last)
    (encodes : ∀ sk, publicKey sk = pubkey → prover.EncodesLeafOn sk)
    (full : XMSS_KEY_LEAVES ≤ record.nextLeafIndex) : xmssReleaseLeaves events = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro i member
  have lower := Nat.le_trans (UInt64.le_iff_toNat_le.mp full)
    (trace.le_of_restart encodes i member)
  exact Nat.not_lt.mpr lower (trace.lt_keyLeaves encodes i member)

/-- A covered draw at the last leaf releases its signature and the next request fails. -/
theorem release_last
    -- The signer has a running trace.
    (trace : XmssReleaseTrace publicKey pubkey prover first events middle)
    -- Its next draw is the last leaf.
    (running : middle.memory = some { nextLeafIndex := XMSS_KEY_LEAVES - 1 })
    -- Its record already covers that leaf.
    (covered : XMSS_KEY_LEAVES ≤ middle.record.nextLeafIndex)
    -- The signing key belongs to this public key.
    (owns : publicKey key = pubkey)
    -- The call at the last leaf succeeds.
    (signed : purpose.SignedAt pubkey prover key (XMSS_KEY_LEAVES - 1) signature) :
    -- The signer refuses the next request and keeps the counter at 2^32.
    XmssReleaseTrace publicKey pubkey prover first
      (events ++ [.release purpose signature, .exhausted])
      { middle with memory := some { nextLeafIndex := XMSS_KEY_LEAVES } } := by
  have lastLeaf : XMSS_KEY_LEAVES - 1 < XMSS_KEY_LEAVES := by decide
  have step := XmssSignerStep.sign_of_lt running (UInt64.lt_of_lt_of_le lastLeaf covered) lastLeaf
  rw [← List.singleton_append, ← List.append_assoc]
  exact (trace.release step owns signed).exhausted
    (counter := { nextLeafIndex := XMSS_KEY_LEAVES }) rfl
    (getNextXmssLeafIndex_error_of_le (UInt64.le_refl _))

/-! ## Constructing traces from successful calls -/

/-- A run with one successful call per draw extends the trace with those releases in order. -/
theorem exists_extension
    -- The trace ends where this run starts.
    (trace : XmssReleaseTrace publicKey pubkey prover first events middle)
    -- The allocator chooses the leaves.
    (run : XmssSignerRun middle draws last)
    {releases : List (XmssPurpose × XMSSSignature)}
    -- Each signature comes from one call at the corresponding draw for this public key.
    (signed : List.Forall₂ (fun leaf output => ∃ sk, publicKey sk = pubkey ∧
      XmssPurpose.SignedAt pubkey prover sk leaf output.2 output.1) draws releases) :
    -- The new events reach the same final state.
    ∃ more, XmssReleaseTrace publicKey pubkey prover first (events ++ more) last ∧
      -- Their fresh outputs keep each purpose and signature.
      more.filterMap XmssEvent.fresh = releases := by
  induction run generalizing events releases with
  | done =>
    cases signed
    exact ⟨[], by simpa using trace, rfl⟩
  | @step signer next last leaves rest step _ ih =>
    -- A step consumes either no signature or exactly one.
    have shape : leaves = [] ∨ ∃ leaf, leaves = [leaf] := by cases step <;> simp
    rcases shape with rfl | ⟨leaf, rfl⟩
    · obtain ⟨tail, extended, fresh⟩ := ih (trace.control step) signed
      exact ⟨.control :: tail, by simpa using extended, fresh⟩
    · cases signed with
      | @cons _ output _ _ head remaining =>
        obtain ⟨sk, owns, made⟩ := head
        obtain ⟨tail, extended, fresh⟩ := ih (trace.release step owns made) remaining
        exact ⟨.release output.1 output.2 :: tail, by simpa using extended,
          congrArg (output :: ·) fresh⟩

end XmssReleaseTrace

/-- A registration at any available leaf can precede all the duties that fit after it. -/
theorem XmssSigning.Room.exists_trace_after_registration
    -- A validator and the signing plan.
    {signing : XmssSigning} {validators : Finset ValidatorIndex} {index : ValidatorIndex}
    -- All validators in the set have room for their distinct duties.
    (room : signing.Room validators)
    -- This validator belongs to the set.
    (member : index ∈ validators)
    -- The prover uses this public key for both registration and duties.
    {publicKey : Bytes32 → XMSSPubkey} (owns : publicKey (signing.key index) = pubkey)
    {counter : XMSSLeafCounter}
    -- The duty counter starts one past the registration draw.
    (next : (signing.counter index).nextLeafIndex.toNat = counter.nextLeafIndex.toNat + 1)
    {chainId : U256} {bls : BLSPubkey} {pop : XMSSSignature}
    -- The registration tool releases this proof of possession.
    (registration : pop = signing.prover.sign (signing.key index) counter.nextLeafIndex
      (xmssRegistrationMessage chainId bls pubkey))
    -- The state and signature for each duty.
    {preset : Preset} {fork : Fork} {config : Config} {state : XmssDuty → BeaconState preset fork}
    {signatureOf : XmssDuty → XMSSSignature}
    -- Each listed duty succeeds at its assigned leaf.
    (signed : ∀ duty ∈ signing.duties index, duty.SignedAt config (state duty) signing.prover
      (signing.key index) (signing.leaf index duty) (signatureOf duty)) :
    -- Persist the reservation, release the proof, then run the duty signer.
    ∃ events last, XmssReleaseTrace publicKey pubkey signing.prover
      { record := counter, memory := some counter }
      (.control :: .release (.registration chainId bls) pop :: events) last ∧
      -- The duty signatures follow in order.
      events.filterMap XmssEvent.fresh =
        (signing.duties index).map fun duty => (.validator duty, signatureOf duty) := by
  have fits := (room index member).2
  have valid : counter.nextLeafIndex < XMSS_KEY_LEAVES := UInt64.lt_iff_toNat_lt.mpr (by omega)
  have covered : counter.nextLeafIndex < (signing.counter index).nextLeafIndex :=
    UInt64.lt_iff_toNat_lt.mpr (by omega)
  have drawn : getNextXmssLeafIndex counter =
      .ok (counter.nextLeafIndex, signing.counter index) :=
    getNextXmssLeafIndex_ok_iff.mpr ⟨valid, rfl, next⟩
  -- The record and memory agree after registration, exactly as the duty run requires.
  have registered : XmssReleaseTrace publicKey pubkey signing.prover
      { record := counter, memory := some counter }
      [.control, .release (.registration chainId bls) pop]
      { record := signing.counter index, memory := some (signing.counter index) } :=
    .release (.control .start (.persist (UInt64.le_of_lt covered)))
      (.sign rfl drawn covered) owns (.registration registration)
  obtain ⟨last, run⟩ := room.exists_run member
  have calls : List.Forall₂ (fun leaf (output : XmssPurpose × XMSSSignature) =>
      ∃ sk, publicKey sk = pubkey ∧
        XmssPurpose.SignedAt pubkey signing.prover sk leaf output.2 output.1)
      ((signing.duties index).map (signing.leaf index))
      ((signing.duties index).map fun duty => (.validator duty, signatureOf duty)) := by
    rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
    exact fun duty listed => ⟨_, owns, .validator (signed duty listed)⟩
  obtain ⟨events, trace, fresh⟩ := registered.exists_extension run calls
  exact ⟨events, last, trace, fresh⟩

end EthLib.Consensus
