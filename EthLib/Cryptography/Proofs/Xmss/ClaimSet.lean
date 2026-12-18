module

public import EthLib.Cryptography.Proofs.Xmss.Checks
public import Mathlib.Data.List.Basic
public import Mathlib.Data.Nat.Basic
public import Mathlib.Order.Basic

/-!
# Proofs: a claim-set model of the STARK proofs

A STARK proof of leanVM proves a set of claims: each claim says that a key signed a message.

By default a node publishes the sorted union of the claims it covers, once each.

That is what leanVM's [recursive aggregation][leanvm] says.

Checks of this kind accept a proof for statements when it proves exactly their claims.

The order and the repeats of the statements do not matter.

This module gives such checks and such a prover, from any check and any signer of one signature.

A proof here lists each claim with its signature, and a merge joins the lists.

Each entry takes 2,344 bytes, so a beacon chain proof of more than 447 signatures exceeds its limit.

The model meets the assumptions on the merge and on the proof of an aggregator.

So neither assumption is contradictory, and neither holds only for checks that accept everything.

[leanvm]: https://github.com/leanEthereum/leanVM/blob/9e2be15fa108cebd2b374f20e7e5955af6cacdbf/doc/leanvm/body/10-ethereum.tex
-/

@[expose] public section

namespace EthLib.Cryptography.Xmss

open Base

/-! ## Claims and their encoding -/

/-- A claim of a STARK proof: a key signed a message. -/
abbrev XMSSClaim := XMSSPubkey × Bytes40

/-- The claims of statements: each key of each statement, with the message of the statement. -/
def XMSSAggregateStatement.claims (statements : Array XMSSAggregateStatement) : List XMSSClaim :=
  statements.toList.flatMap fun statement => statement.pubkeys.toList.map (·, statement.message)

/-- The number of bytes of one entry of a proof: a key, a message, then a signature. -/
def claimEntrySize : Nat := XMSS_PUBKEY_SIZE + 40 + XMSS_SIGNATURE_SIZE.toNat

/-- The bytes of an entry: the key, the message, then the signature. -/
def encodeClaimEntry (entry : XMSSClaim × XMSSSignature) : List UInt8 :=
  entry.1.1.bytes.toList ++ entry.1.2.toList ++ entry.2.toList

/-- The entry of some bytes: the key, the message, then the signature, by position. -/
def decodeClaimEntry (bytes : List UInt8) : XMSSClaim × XMSSSignature :=
  ((⟨Vector.ofFn fun i : Fin XMSS_PUBKEY_SIZE => bytes.getD i.val 0⟩,
      Vector.ofFn fun i : Fin 40 => bytes.getD (40 + i.val) 0),
    Vector.ofFn fun i : Fin XMSS_SIGNATURE_SIZE.toNat => bytes.getD (80 + i.val) 0)

/-- The entries of some bytes, or none when their length is not a multiple of an entry. -/
def decodeClaimEntries (bytes : List UInt8) : Option (List (XMSSClaim × XMSSSignature)) :=
  if _empty : bytes = [] then some []
  else if _fits : claimEntrySize ≤ bytes.length then
    (decodeClaimEntries (bytes.drop claimEntrySize)).map
      (decodeClaimEntry (bytes.take claimEntrySize) :: ·)
  else none
termination_by bytes.length
decreasing_by
  have : 0 < claimEntrySize := by decide
  have : 0 < bytes.length := List.length_pos_of_ne_nil _empty
  simp only [List.length_drop]
  omega

/-! ## The model -/

/-- The claim-set check of a proof, over a check of one signature.

It accepts a proof for statements when its entries hold exactly the claims of the statements.

Each entry must also carry a signature of its claim that the check of one signature accepts. -/
def verifyClaimSet (verify : XMSSPubkey → Bytes40 → XMSSSignature → Bool)
    (statements : Array XMSSAggregateStatement) (proof : ByteArray) : Bool :=
  match decodeClaimEntries proof.data.toList with
  | none => false
  | some entries =>
    let claims := XMSSAggregateStatement.claims statements
    -- Each entry is a claim of the statements, with a signature of it.
    entries.all (fun entry => claims.contains entry.1 && verify entry.1.1 entry.1.2 entry.2) &&
      -- Each claim of the statements has an entry.
      claims.all fun claim => entries.any (·.1 == claim)

/-- Use the same signature check on each entry of a claim-set proof. -/
def XMSSChecks.claimSet (checks : XMSSChecks) : XMSSChecks :=
  { checks with verifyAggregates := verifyClaimSet checks.verify }

/-- The entries of a proof of signatures: each key of each statement, its message and signature.

A statement and its signatures pair up in order, and so do its keys and the signatures. -/
def claimSetEntries (statements : Array XMSSAggregateStatement)
    (signatures : Array (Array XMSSSignature)) : List (XMSSClaim × XMSSSignature) :=
  (statements.toList.zip signatures.toList).flatMap fun (statement, signed) =>
    (statement.pubkeys.toList.zip signed.toList).map fun (pubkey, signature) =>
      ((pubkey, statement.message), signature)

/-- The claim-set prover over a signer of one signature.

A proof lists each claim with its signature, and a merge joins the entries of the proofs. -/
def XMSSProver.claimSet (sign : Bytes32 → UInt64 → Bytes40 → XMSSSignature) : XMSSProver where
  sign := sign
  proveAggregates statements signatures :=
    ⟨((claimSetEntries statements signatures).flatMap encodeClaimEntry).toArray⟩
  mergeProofs proofs := ⟨(proofs.toList.flatMap (·.data.toList)).toArray⟩

/-! ## Laws of the encoding -/

/-- No bytes decode to no entry. -/
private theorem decodeClaimEntries_nil : decodeClaimEntries [] = some [] := by
  rw [decodeClaimEntries]
  simp

/-- Bytes that decode, followed by more bytes, decode to their entries before those of the rest. -/
private theorem decodeClaimEntries_append_aux (rest : List UInt8) :
    ∀ n (bytes : List UInt8), bytes.length = n → ∀ entries,
      decodeClaimEntries bytes = some entries →
        decodeClaimEntries (bytes ++ rest) = (decodeClaimEntries rest).map (entries ++ ·) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro bytes length entries decoded
  by_cases empty : bytes = []
  · subst empty
    rw [decodeClaimEntries_nil, Option.some.injEq] at decoded
    subst decoded
    simp
  · rw [decodeClaimEntries, dite_eq_right empty] at decoded
    by_cases fits : claimEntrySize ≤ bytes.length
    · rw [dite_eq_left fits] at decoded
      obtain ⟨tail, tailDecoded, rfl⟩ := Option.map_eq_some_iff.mp decoded
      have nonempty : bytes ++ rest ≠ [] := by simp [empty]
      have fits' : claimEntrySize ≤ (bytes ++ rest).length := by
        simp only [List.length_append]
        omega
      have shorter : (bytes.drop claimEntrySize).length < n := by
        have : 0 < claimEntrySize := by decide
        have := List.length_pos_of_ne_nil empty
        simp only [List.length_drop]
        omega
      rw [decodeClaimEntries, dite_eq_right nonempty, dite_eq_left fits',
        List.take_append_of_le_length fits,
        List.drop_append_of_le_length fits, ih _ shorter _ rfl tail tailDecoded]
      cases decodeClaimEntries rest <;> simp
    · rw [dite_eq_right fits] at decoded
      cases decoded

/-- Bytes that decode, followed by more bytes, decode to their entries before those of the rest. -/
private theorem decodeClaimEntries_append {bytes : List UInt8} (rest : List UInt8)
    {entries : List (XMSSClaim × XMSSSignature)}
    (decoded : decodeClaimEntries bytes = some entries) :
    decodeClaimEntries (bytes ++ rest) = (decodeClaimEntries rest).map (entries ++ ·) :=
  decodeClaimEntries_append_aux rest _ bytes rfl entries decoded

/-- Pieces of bytes that each decode, joined, decode to their entries, joined. -/
private theorem decodeClaimEntries_flatMap {α : Type} (bytes : α → List UInt8)
    (entries : α → List (XMSSClaim × XMSSSignature)) :
    ∀ items : List α, (∀ item ∈ items, decodeClaimEntries (bytes item) = some (entries item)) →
      decodeClaimEntries (items.flatMap bytes) = some (items.flatMap entries)
  | [], _ => by simpa using decodeClaimEntries_nil
  | item :: items, decoded => by
    rw [List.flatMap_cons, decodeClaimEntries_append _ (decoded item (by simp)),
      decodeClaimEntries_flatMap bytes entries items fun other member =>
        decoded other (by simp [member])]
    simp

/-- An entry decodes from its bytes. -/
private theorem decodeClaimEntry_encodeClaimEntry (entry : XMSSClaim × XMSSSignature) :
    decodeClaimEntry (encodeClaimEntry entry) = entry := by
  obtain ⟨⟨⟨key⟩, message⟩, signature⟩ := entry
  simp only [decodeClaimEntry, encodeClaimEntry, Prod.mk.injEq, XMSSPubkey.mk.injEq]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · ext i bound
    simp (disch := (simp only [List.length_append, Vector.length_toList, XMSS_PUBKEY_SIZE]; omega))
      [List.getD_eq_getElem?_getD]
  · ext i bound
    simp (disch := (simp only [List.length_append, Vector.length_toList, XMSS_PUBKEY_SIZE]; omega))
      [List.getD_eq_getElem?_getD]
  · ext i bound
    simp (disch := (simp only [List.length_append, Vector.length_toList, XMSS_PUBKEY_SIZE]; omega))
      [List.getD_eq_getElem?_getD, show 80 + i - 40 - 40 = i by omega]

/-- The bytes of an entry decode to that entry alone. -/
private theorem decodeClaimEntries_encodeClaimEntry (entry : XMSSClaim × XMSSSignature) :
    decodeClaimEntries (encodeClaimEntry entry) = some [entry] := by
  have length : (encodeClaimEntry entry).length = claimEntrySize := by
    simp only [encodeClaimEntry, claimEntrySize, List.length_append, Vector.length_toList]
  have nonempty : encodeClaimEntry entry ≠ [] :=
    List.ne_nil_of_length_pos (by rw [length]; decide)
  rw [decodeClaimEntries, dite_eq_right nonempty, dite_eq_left length.ge,
    List.take_of_length_le length.le,
    List.drop_of_length_le length.le, decodeClaimEntries_nil, decodeClaimEntry_encodeClaimEntry]
  rfl

/-- The bytes of entries decode to those entries. -/
private theorem decodeClaimEntries_encode (entries : List (XMSSClaim × XMSSSignature)) :
    decodeClaimEntries (entries.flatMap encodeClaimEntry) = some entries := by
  simpa using decodeClaimEntries_flatMap encodeClaimEntry (fun entry => [entry]) entries
    fun entry _ => decodeClaimEntries_encodeClaimEntry entry

/-! ## The checks as a proposition -/

/-- The claim-set checks accept a proof when its entries are exactly the claims, each signed. -/
private theorem claimSet_verifyAggregates_iff
    -- The check of one leanXMSS signature.
    (verify : XMSSPubkey → Bytes40 → XMSSSignature → Bool)
    -- The statements and the bytes of a proof.
    (statements : Array XMSSAggregateStatement) (proof : ByteArray) :
    -- The claim-set checks accept the proof exactly when three facts hold.
    verifyClaimSet verify statements proof = true ↔
      -- The proof decodes to a list of entries.
      ∃ entries, decodeClaimEntries proof.data.toList = some entries ∧
        -- Each entry is a claim of the statements with a signature that verifies.
        (∀ entry ∈ entries, entry.1 ∈ XMSSAggregateStatement.claims statements ∧
          verify entry.1.1 entry.1.2 entry.2 = true) ∧
        -- Each claim of the statements has an entry.
        ∀ claim ∈ XMSSAggregateStatement.claims statements, ∃ entry ∈ entries, entry.1 = claim := by
  unfold verifyClaimSet
  split
  next decoded => simp [decoded]
  next entries decoded => simp [decoded, List.all_eq_true, List.any_eq_true]

/-- A claim of the statements of parts is a claim of the statements of one part. -/
private theorem mem_claims_flatMap {parts : Array (Array XMSSAggregateStatement × ByteArray)}
    {claim : XMSSClaim} :
    claim ∈ XMSSAggregateStatement.claims (parts.flatMap (·.1)) ↔
      ∃ part ∈ parts, claim ∈ XMSSAggregateStatement.claims part.1 := by
  simp only [XMSSAggregateStatement.claims, Array.toList_flatMap, List.mem_flatMap,
    Array.mem_toList_iff]
  constructor
  · rintro ⟨statement, ⟨part, inParts, inPart⟩, member⟩
    exact ⟨part, inParts, statement, inPart, member⟩
  · rintro ⟨part, inParts, statement, inPart, member⟩
    exact ⟨statement, ⟨part, inParts, inPart⟩, member⟩

/-! ## The entries of signatures -/

/-- The entries of one statement and its signatures carry its claims, each signed. -/
private theorem claimSetEntries_singleton {verify : XMSSPubkey → Bytes40 → XMSSSignature → Bool}
    -- The message of the one statement.
    {message : Bytes40} :
    -- Take the keys of the statement and their signatures.
    ∀ {pubkeys : List XMSSPubkey} {signatures : List XMSSSignature},
      -- Each signature verifies for its key and the message.
      List.Forall₂ (fun pubkey signature => verify pubkey message signature = true)
        pubkeys signatures →
      -- The entries carry the claims of the keys with the message.
      (claimSetEntries #[⟨⟨pubkeys⟩, message⟩] #[⟨signatures⟩]).map (·.1) =
          pubkeys.map (·, message) ∧
        -- Each entry verifies.
        ∀ entry ∈ claimSetEntries #[⟨⟨pubkeys⟩, message⟩] #[⟨signatures⟩],
          verify entry.1.1 entry.1.2 entry.2 = true
  | [], [], .nil => by simp [claimSetEntries]
  | pubkey :: pubkeys, signature :: signatures, .cons signed rest => by
    obtain ⟨claims, verified⟩ := claimSetEntries_singleton rest
    have step : claimSetEntries #[⟨⟨pubkey :: pubkeys⟩, message⟩] #[⟨signature :: signatures⟩] =
        ((pubkey, message), signature) ::
          claimSetEntries #[⟨⟨pubkeys⟩, message⟩] #[⟨signatures⟩] := by
      simp [claimSetEntries]
    rw [step, List.map_cons, claims]
    refine ⟨rfl, ?_⟩
    intro entry member
    rcases List.mem_cons.mp member with rfl | member
    · exact signed
    · exact verified entry member

/-- The entries of statements and their signatures carry their claims, each signed. -/
private theorem claimSetEntries_spec {verify : XMSSPubkey → Bytes40 → XMSSSignature → Bool} :
    -- Take statements and the signatures of their keys.
    ∀ {statements : List XMSSAggregateStatement} {signatures : List (Array XMSSSignature)},
      -- Each signature verifies for its key and the message of its statement.
      List.Forall₂ (fun statement signed => List.Forall₂
          (fun pubkey signature => verify pubkey statement.message signature = true)
          statement.pubkeys.toList signed.toList) statements signatures →
      -- The entries carry the claims of the statements.
      (claimSetEntries ⟨statements⟩ ⟨signatures⟩).map (·.1) =
          XMSSAggregateStatement.claims ⟨statements⟩ ∧
        -- Each entry verifies.
        ∀ entry ∈ claimSetEntries ⟨statements⟩ ⟨signatures⟩,
          verify entry.1.1 entry.1.2 entry.2 = true
  | [], [], .nil => by simp [claimSetEntries, XMSSAggregateStatement.claims]
  | ⟨⟨pubkeys⟩, message⟩ :: statements, ⟨signed⟩ :: signatures, .cons first rest => by
    obtain ⟨claims, verified⟩ := claimSetEntries_spec rest
    obtain ⟨firstClaims, firstVerified⟩ := claimSetEntries_singleton first
    have step : claimSetEntries ⟨⟨⟨pubkeys⟩, message⟩ :: statements⟩ ⟨⟨signed⟩ :: signatures⟩ =
        claimSetEntries #[⟨⟨pubkeys⟩, message⟩] #[⟨signed⟩] ++
          claimSetEntries ⟨statements⟩ ⟨signatures⟩ := by
      simp [claimSetEntries]
    have stepClaims : XMSSAggregateStatement.claims ⟨⟨⟨pubkeys⟩, message⟩ :: statements⟩ =
        pubkeys.map (·, message) ++ XMSSAggregateStatement.claims ⟨statements⟩ := by
      simp [XMSSAggregateStatement.claims]
    rw [step, stepClaims, List.map_append, firstClaims, claims]
    refine ⟨rfl, ?_⟩
    intro entry member
    rcases List.mem_append.mp member with member | member
    · exact firstVerified entry member
    · exact verified entry member

/-! ## The model meets the assumptions -/

/-- The claim-set checks reject a proof with no entry for statements with a claim.

So they are not the checks that accept every proof. -/
theorem verifyClaimSet_empty
    (verify : XMSSPubkey → Bytes40 → XMSSSignature → Bool) (pubkey : XMSSPubkey)
    (message : Bytes40) :
    verifyClaimSet verify #[⟨#[pubkey], message⟩] .empty = false := by
  rw [Bool.eq_false_iff]
  intro accepted
  obtain ⟨entries, decoded, -, complete⟩ :=
    (claimSet_verifyAggregates_iff verify _ _).mp accepted
  have none : ByteArray.empty.data.toList = [] := rfl
  rw [none, decodeClaimEntries_nil, Option.some.injEq] at decoded
  subst decoded
  obtain ⟨_, member, -⟩ := complete (pubkey, message) (by simp [XMSSAggregateStatement.claims])
  cases member

/-- The claim-set prover merges proofs into a proof of the claims of their parts.

This holds for every check and every signer of one signature. -/
theorem XMSSProver.claimSet_mergeSoundWith
    (verify : XMSSPubkey → Bytes40 → XMSSSignature → Bool)
    (sign : Bytes32 → UInt64 → Bytes40 → XMSSSignature) :
    (XMSSProver.claimSet sign).MergeSoundWith (verifyClaimSet verify) := by
  intro parts _ valid
  -- The proof of each part decodes.
  have each : ∀ part ∈ parts.toList, decodeClaimEntries part.2.data.toList =
      some ((decodeClaimEntries part.2.data.toList).getD []) := by
    intro part member
    obtain ⟨entries, decoded, -, -⟩ :=
      (claimSet_verifyAggregates_iff verify _ _).mp (valid part (Array.mem_toList_iff.mp member))
    rw [decoded]
    rfl
  -- The merge joins the bytes of the proofs of the parts.
  have bytes : ((XMSSProver.claimSet sign).mergeProofs (parts.map (·.2))).data.toList =
      parts.toList.flatMap fun part => part.2.data.toList := by
    simp [XMSSProver.claimSet, List.flatMap_map]
  rw [claimSet_verifyAggregates_iff, bytes,
    decodeClaimEntries_flatMap (fun part => part.2.data.toList)
      (fun part => (decodeClaimEntries part.2.data.toList).getD []) parts.toList each]
  refine ⟨_, rfl, ?_, ?_⟩
  · intro entry member
    obtain ⟨part, inParts, inPart⟩ := List.mem_flatMap.mp member
    obtain ⟨entries, decoded, sound, -⟩ :=
      (claimSet_verifyAggregates_iff verify _ _).mp (valid part (Array.mem_toList_iff.mp inParts))
    simp only [decoded, Option.getD_some] at inPart
    obtain ⟨claim, signed⟩ := sound entry inPart
    exact ⟨mem_claims_flatMap.mpr ⟨part, Array.mem_toList_iff.mp inParts, claim⟩, signed⟩
  · intro claim member
    obtain ⟨part, inParts, inPart⟩ := mem_claims_flatMap.mp member
    obtain ⟨entries, decoded, -, complete⟩ :=
      (claimSet_verifyAggregates_iff verify _ _).mp (valid part inParts)
    obtain ⟨entry, inEntries, rfl⟩ := complete claim inPart
    refine ⟨entry, List.mem_flatMap.mpr ⟨part, Array.mem_toList_iff.mpr inParts, ?_⟩, rfl⟩
    simpa [decoded] using inEntries

/-- The claim-set prover proves the signatures it is given.

This holds for every check and every signer of one signature. -/
theorem XMSSProver.claimSet_proveCompleteWith
    (verify : XMSSPubkey → Bytes40 → XMSSSignature → Bool)
    (sign : Bytes32 → UInt64 → Bytes40 → XMSSSignature) :
    (XMSSProver.claimSet sign).ProveCompleteWith verify (verifyClaimSet verify) := by
  intro statements signatures _ _ signed
  obtain ⟨statements⟩ := statements
  obtain ⟨signatures⟩ := signatures
  obtain ⟨claims, verified⟩ :=
    claimSetEntries_spec (verify := verify) (statements := statements) (signatures := signatures)
      signed
  rw [claimSet_verifyAggregates_iff]
  refine ⟨claimSetEntries ⟨statements⟩ ⟨signatures⟩, ?_, ?_, ?_⟩
  · exact decodeClaimEntries_encode _
  · intro entry member
    refine ⟨?_, verified entry member⟩
    rw [← claims]
    exact List.mem_map.mpr ⟨entry, member, rfl⟩
  · intro claim member
    rw [← claims] at member
    exact List.mem_map.mp member

/-! ## The model with the signature check of the specification -/

/-- The check of a claim with one key rejects a proof with no entries. -/
theorem XMSSChecks.claimSet_verifyAggregates_empty (checks : XMSSChecks) (pubkey : XMSSPubkey)
    (message : Bytes40) :
    checks.claimSet.verifyAggregates #[⟨#[pubkey], message⟩] .empty = false :=
  verifyClaimSet_empty checks.verify pubkey message

/-- The claim-set prover preserves the claims when it merges accepted proofs. -/
theorem XMSSProver.claimSet_mergeSoundOn (checks : XMSSChecks)
    (sign : Bytes32 → UInt64 → Bytes40 → XMSSSignature) :
    (XMSSProver.claimSet sign).MergeSoundOn checks.claimSet :=
  claimSet_mergeSoundWith checks.verify sign

/-- The claim-set prover proves the accepted signatures of a nonempty list of statements.

Each statement must have a key, with one accepted signature per key in order. -/
theorem XMSSProver.claimSet_proveCompleteOn (checks : XMSSChecks)
    (sign : Bytes32 → UInt64 → Bytes40 → XMSSSignature) :
    (XMSSProver.claimSet sign).ProveCompleteOn checks.claimSet :=
  claimSet_proveCompleteWith checks.verify sign

end EthLib.Cryptography.Xmss
