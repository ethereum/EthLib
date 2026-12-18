module

public import EthLib.Consensus.KeymanagerApi.Types
public import EthLib.Consensus.Proofs.BeaconApi.Encoding
public import EthLib.Consensus.Proofs.Containers.Misc
public import EthLib.Consensus.Proofs.SlashingProtection
public import EthLib.Serialization.Proofs.Ssz.Codec.JsonHexCase
public import EthLib.Base.Proofs.Digits
import EthLib.Base.Proofs.CodeInjective

/-!
# Proofs: the values of the Keymanager API

Each reader gives back the value that its writer writes.

Slashing protection data also reads back from its text, printed and read by this library.

A keystore reads back from its text as its rebuilt document.

An integer reads exactly from the strings of the source's pattern whose value is below 2^64.

A key and an address read the same with any characters after `0x` in uppercase.
-/

@[expose] public section

namespace EthLib.Consensus.KeymanagerApi

open Lean Base Cryptography.Bls Serialization.Ssz
open EthLib.Base.Json (getObjVal?_mkObj getObjVal?_mkObj_of_not_mem)

/-! ## Scalars -/

/-- A string reads back as itself. -/
theorem readString_stringJson (path text : String) :
    readString path (stringJson text) = .ok text := rfl

/-- A boolean reads back as itself. -/
theorem readBool_bool (path : String) (flag : Bool) : readBool path (.bool flag) = .ok flag := rfl

/-- A 64-bit integer reads back as itself. -/
theorem readUint64_uint64Json (path : String) (value : UInt64) :
    readUint64 path (Interchange.uint64Json value) = .ok value := by
  simp [readUint64, Interchange.readUInt64_uint64Json, liftProtectionError]

/-- A public key reads back as itself. -/
theorem readPubkey_bytesJson (path : String) (pubkey : BLSPubkey) :
    readPubkey path (Interchange.bytesJson pubkey.bytes) = .ok pubkey := by
  simp [readPubkey, Interchange.readBytes_bytesJson, liftProtectionError, Functor.map, Except.map]

/-- An address reads back as itself. -/
theorem readEthAddress_bytesJson (path : String) (address : ExecutionAddress) :
    readEthAddress path (Interchange.bytesJson address) = .ok address := by
  simp [readEthAddress, Interchange.readBytes_bytesJson, liftProtectionError]

/-- A signature reads back as itself. -/
theorem readSignature_bytesJson (path : String) (signature : BLSSignature) :
    readSignature path (Interchange.bytesJson signature) = .ok signature := by
  simp [readSignature, Interchange.readBytes_bytesJson, liftProtectionError]

/-! ## The letter case of hex -/

/-- Fixed-size bytes read the same with some characters after `0x` in uppercase. -/
theorem readBytes_hexCase {path text other : String} {size : Nat} (cased : HexCase text other) :
    Interchange.readBytes path size (.str text) = Interchange.readBytes path size (.str other) := by
  simp only [Interchange.readBytes, Interchange.readString, bind, Except.bind]
  rw [ofHex_hexCase cased]

/-- A public key reads the same with some characters after `0x` in uppercase. -/
theorem readPubkey_hexCase {path text other : String} (cased : HexCase text other) :
    readPubkey path (.str text) = readPubkey path (.str other) := by
  rw [readPubkey, readPubkey, readBytes_hexCase cased]

/-- An address reads the same with some characters after `0x` in uppercase. -/
theorem readEthAddress_hexCase {path text other : String} (cased : HexCase text other) :
    readEthAddress path (.str text) = readEthAddress path (.str other) := by
  rw [readEthAddress, readEthAddress, readBytes_hexCase cased]

/-! ## The pattern of an integer -/

/-- Whether a string matches `^(0|[1-9][0-9]{0,19})$`, the pattern of [`uint.yaml`].

That is `0` alone, or a digit other than `0` followed by at most 19 digits.

[`uint.yaml`]: https://github.com/ethereum/keymanager-APIs/blob/2d8a02843cbf91f7ebc6274bf68a89b908019130/types/uint.yaml
-/
def Uint64Pattern (text : String) : Prop :=
  text.toList = ['0'] ∨
    ∃ first rest, text.toList = first :: rest ∧ first.isDigit = true ∧ first ≠ '0' ∧
      (∀ c ∈ rest, c.isDigit = true) ∧ rest.length ≤ 19

/-- A string is the decimal form of a number below 2^64 exactly when it matches the pattern.

The number is then the one that its digits write. -/
private theorem eq_toString_iff {text : String} {n : Nat} (bound : n < 2 ^ 64) :
    text = toString n ↔ Uint64Pattern text ∧ Nat.ofDigitChars 10 text.toList 0 = n := by
  constructor
  · rintro rfl
    have digits : (toString n).toList = Nat.toDigits 10 n := by simp
    refine ⟨?_, by rw [digits, Nat.ofDigitChars_ten_toDigits]⟩
    rcases Nat.eq_zero_or_pos n with rfl | positive
    · exact .inl (by simp)
    · obtain ⟨first, rest, eq, ne⟩ := toDigits_head_ne_zero n positive
      have isDigit : ∀ c ∈ Nat.toDigits 10 n, c.isDigit = true := fun c mem =>
        Nat.isDigit_of_mem_toDigits (by decide) (by decide) mem
      have short :=
        (Nat.length_toDigits_le_iff (b := 10) (n := n) (k := 20) (by decide) (by decide)).mpr
        (Nat.lt_of_lt_of_le bound (by decide))
      rw [eq] at isDigit short
      refine .inr ⟨first, rest, by rw [digits, eq], isDigit first (by simp), ne,
        fun c mem => isDigit c (by simp [mem]), by simpa using short⟩
  · rintro ⟨pattern, rfl⟩
    apply String.toList_inj.mp
    rw [Nat.toString_eq_repr, Nat.toList_repr]
    rcases pattern with zero | ⟨first, rest, eq, digit, ne, digits, _⟩
    · rw [zero]
      simp [Nat.ofDigitChars_cons]
    · rw [eq, toDigits_ofDigitChars digit ne digits]

/-- An integer reads from a string as a value exactly when the string matches the pattern.

The value is then the number that the digits write, so that number is below 2^64. -/
theorem readUint64_str_eq_ok_iff {path text : String} {value : UInt64} :
    readUint64 path (.str text) = .ok value ↔
      Uint64Pattern text ∧ Nat.ofDigitChars 10 text.toList 0 = value.toNat := by
  rw [← eq_toString_iff value.toNat_lt]
  simp only [readUint64, Interchange.readUInt64, Interchange.readString, bind, Except.bind]
  constructor
  · intro read
    split at read
    · rename_i n parsed
      split at read
      · rename_i converted
        simp only [liftProtectionError, Except.ok.injEq] at read
        subst read
        rw [readNat_str_eq_ok_iff.mp parsed, Base.Uint64.ofNat?_eq_some_iff.mp converted]
      · simp [liftProtectionError] at read
    · simp [liftProtectionError] at read
  · intro eq
    have parsed : readNat (.str text) = .ok value.toNat := readNat_str_eq_ok_iff.mpr eq
    simp [parsed, Base.Uint64.ofNat?_toNat, liftProtectionError]

/-- An integer reads from a string exactly when it matches the pattern and is below 2^64. -/
theorem readUint64_str_ok_iff {path text : String} :
    (∃ value, readUint64 path (.str text) = .ok value) ↔
      Uint64Pattern text ∧ Nat.ofDigitChars 10 text.toList 0 < 2 ^ 64 := by
  simp only [readUint64_str_eq_ok_iff]
  constructor
  · rintro ⟨value, pattern, eq⟩
    exact ⟨pattern, eq ▸ value.toNat_lt⟩
  · rintro ⟨pattern, small⟩
    exact ⟨UInt64.ofNat (Nat.ofDigitChars 10 text.toList 0), pattern,
      (UInt64.toNat_ofNat_of_lt' small).symm⟩

/-- An integer reads only from a string. -/
theorem eq_str_of_readUint64 {path : String} {document : Json} {value : UInt64}
    (read : readUint64 path document = .ok value) : ∃ text, document = .str text := by
  cases document with
  | str text => exact ⟨text, rfl⟩
  | _ =>
    simp [readUint64, Interchange.readUInt64, Interchange.readString, liftProtectionError,
      bind, Except.bind] at read

/-! ## Documents held as text -/

/-- Slashing protection data reads back from its document. -/
theorem slashingProtectionOfDocument_toJson (interchange : Interchange) :
    slashingProtectionOfDocument interchange.toJson = .ok interchange := by
  simp [slashingProtectionOfDocument, Interchange.ofJson_toJson, Except.mapError]

/-- Slashing protection data reads back from its text, printed and read by this library. -/
theorem readSlashingProtection_slashingProtectionJson (path : String) (interchange : Interchange) :
    readSlashingProtection jsonText path (slashingProtectionJson jsonText interchange) =
        .ok interchange := by
  simp [jsonText, readSlashingProtection, slashingProtectionJson, readEmbedded, embeddedJson,
    Base.Json.ofText_toText (Interchange.distinct_toJson interchange),
    slashingProtectionOfDocument, Interchange.ofJson_canonical, Except.mapError, readString,
    Interchange.readString, liftProtectionError, bind, Except.bind]

/-- A keystore reads back from its text as its rebuilt document, when no object repeats a name.

The text is printed and read by this library. -/
theorem readKeystore_embeddedJson (path : String) {document : Json}
    (distinct : Base.Json.Distinct document) :
    readKeystore jsonText path (embeddedJson jsonText document) =
      .ok (Base.Json.canonical document) := by
  simp [jsonText, readKeystore, readEmbedded, embeddedJson, Base.Json.ofText_toText distinct,
    readString, Interchange.readString, liftProtectionError, bind, Except.bind]

/-! ## Objects -/

/-- An object built from pairs of distinct names gives the value of the pair with a name. -/
theorem getObjVal?_mkObj_eq {pairs : List (String × Json)}
    (distinct : pairs.Pairwise fun a b => a.1 ≠ b.1) (name : String) :
    (Json.mkObj pairs).getObjVal? name = match pairs.lookup name with
      | some value => .ok value
      | none => .error s!"property not found: {name}" := by
  cases found : pairs.lookup name with
  | none =>
    apply getObjVal?_mkObj_of_not_mem
    rw [List.lookup_eq_none_iff] at found
    intro mem
    obtain ⟨pair, member, rfl⟩ := List.mem_map.mp mem
    simpa using found pair member
  | some value =>
    obtain ⟨front, back, rfl, -⟩ := List.lookup_eq_some_iff.mp found
    exact getObjVal?_mkObj distinct (by simp)

/-- On an object built from pairs, an optional field reads the value of its name, if any. -/
theorem optionalField_mkObj {α : Type} (path name : String)
    (read : String → Json → Except KeymanagerError α) (pairs : List (String × Json)) :
    optionalField path name read (Json.mkObj pairs) =
      match (Json.mkObj pairs).getObjVal? name with
      | .ok value => do return some (← read s!"{path}.{name}" value)
      | .error _ => .ok none := by
  unfold optionalField
  rw [EthLib.Base.Toolchain.Json.mkObj_eq]
  rfl

/-- An optional field of a document that is no object fails at the path of the document.

So an array, `null`, a number, a string or a Boolean never reads as an object with no field. -/
theorem optionalField_nonObject {α : Type} {path name : String}
    {read : String → Json → Except KeymanagerError α} {document : Json}
    (notObject : ∀ fields, document ≠ .obj fields) :
    optionalField path name read document = .error (.field path) := by
  cases document
  case obj fields => exact absurd rfl (notObject fields)
  all_goals rfl

/-- The definition of a remote key reads back as itself. -/
theorem readSignerDefinition_signerDefinitionJson (path : String) (definition : SignerDefinition) :
    readSignerDefinition path (signerDefinitionJson definition) = .ok definition := by
  rcases definition with ⟨pubkey, url, readonly⟩
  rcases url with _ | url <;> rcases readonly with _ | readonly <;>
    simp (disch := simp) [readSignerDefinition, signerDefinitionJson, optionalFields,
      requiredField, optionalField_mkObj, Interchange.field, getObjVal?_mkObj_eq, List.lookup,
      readPubkey_bytesJson, readString_stringJson, readBool_bool, liftProtectionError, bind,
          Except.bind,
      pure, Except.pure]

/-- A remote key to import reads back as itself. -/
theorem readImportRemoteSignerDefinition_importRemoteSignerDefinitionJson (path : String)
    (definition : ImportRemoteSignerDefinition) :
    readImportRemoteSignerDefinition path (importRemoteSignerDefinitionJson definition) =
      .ok definition := by
  rcases definition with ⟨pubkey, url⟩
  rcases url with _ | url <;>
    simp (disch := simp) [readImportRemoteSignerDefinition, importRemoteSignerDefinitionJson,
      optionalFields, requiredField, optionalField_mkObj, Interchange.field, getObjVal?_mkObj_eq,
      List.lookup, readPubkey_bytesJson, readString_stringJson, liftProtectionError, bind,
          Except.bind,
      pure, Except.pure]

/-- A fee recipient reads back as itself. -/
theorem readFeeRecipient_feeRecipientJson (path : String) (recipient : FeeRecipient) :
    readFeeRecipient path (feeRecipientJson recipient) = .ok recipient := by
  rcases recipient with ⟨pubkey, ethaddress⟩
  rcases pubkey with _ | pubkey <;>
    simp (disch := simp) [readFeeRecipient, feeRecipientJson, optionalFields, requiredField,
      optionalField_mkObj, Interchange.field, getObjVal?_mkObj_eq, List.lookup,
      readPubkey_bytesJson, readEthAddress_bytesJson, liftProtectionError, bind, Except.bind,
      pure, Except.pure]

/-- A gas limit reads back as itself. -/
theorem readGasLimit_gasLimitJson (path : String) (limit : GasLimit) :
    readGasLimit path (gasLimitJson limit) = .ok limit := by
  rcases limit with ⟨pubkey, gasLimit⟩
  rcases pubkey with _ | pubkey <;>
    simp (disch := simp) [readGasLimit, gasLimitJson, optionalFields, requiredField,
      optionalField_mkObj, Interchange.field, getObjVal?_mkObj_eq, List.lookup,
      readPubkey_bytesJson, readUint64_uint64Json, liftProtectionError, bind, Except.bind,
      pure, Except.pure]

/-- The body of an error response reads back as itself. -/
theorem readErrorResponse_errorResponseJson (path : String) (response : ErrorResponse) :
    readErrorResponse path (errorResponseJson response) = .ok response := by
  simp (disch := simp) [readErrorResponse, errorResponseJson, requiredField, Interchange.field,
    getObjVal?_mkObj_eq, List.lookup, readString_stringJson, liftProtectionError, bind,
        Except.bind, pure,
    Except.pure]

/-- The writer of a signed voluntary exit never fails. -/
theorem signedVoluntaryExitJson_total (signed : SignedVoluntaryExit) :
    ∃ document, signedVoluntaryExitJson signed = .ok document := by
  obtain ⟨document, wrote⟩ := BeaconApi.toApiJson_total signed
  exact ⟨document, by simp [signedVoluntaryExitJson, wrote, Except.mapError]⟩

/-- A signed voluntary exit reads back from the document that its writer gives. -/
theorem readSignedVoluntaryExit_of_signedVoluntaryExitJson {path : String}
    {signed : SignedVoluntaryExit} {document : Json}
    (wrote : signedVoluntaryExitJson signed = .ok document) :
    readSignedVoluntaryExit path document = .ok signed := by
  cases written : BeaconApi.toApiJson signed with
  | error => simp [signedVoluntaryExitJson, written, Except.mapError] at wrote
  | ok other =>
    simp only [signedVoluntaryExitJson, written, Except.mapError, Except.ok.injEq] at wrote
    subst wrote
    simp [readSignedVoluntaryExit, BeaconApi.ofApiJson_toApiJson written, Except.mapError]

/-- Two errors with one code come from one constructor. -/
theorem _root_.EthLib.Consensus.KeymanagerApi.KeymanagerError.code_injective
    (e₁ e₂ : EthLib.Consensus.KeymanagerApi.KeymanagerError) (h : e₁.code = e₂.code) :
    e₁.ctorIdx = e₂.ctorIdx := by
  code_injective EthLib.Consensus.KeymanagerApi.KeymanagerError.code

end EthLib.Consensus.KeymanagerApi
