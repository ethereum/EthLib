module

public import EthLib.Execution.Proofs.Blocks.SystemCall.PqRegistrationBlock
public import EthLib.Execution.Proofs.Blocks.SystemCall.PqRegistrations
public import EthLib.Consensus.HonestProposer
import EthLib.Consensus.Proofs.HonestProposer

/-!
# Proofs: the consensus layer reads the requests of the system calls of EIP-8483

From Hegotá, each [system call][eip] returns up to 1,024 requests when its contract holds its code
and the queue head is not past the tail.

The proposer decodes the SSZ lists of [types 5 and 6][eip-cl] when the preset accepts both caps.

For one Hegotá body, the proof also needs all six contracts ready after withdrawals and the earlier
rows to decode.

It gives both lists in queue order and the records that remain in the output state.

[eip]: https://github.com/ethereum/EIPs/blob/255a0b123e449404e1fa8c732cd14a5afda3ca2b/EIPS/eip-8483.md#system-call
[eip-cl]: https://github.com/ethereum/EIPs/blob/255a0b123e449404e1fa8c732cd14a5afda3ca2b/EIPS/eip-8483.md#consensus-layer
-/

@[expose] public section

namespace EthLib.Engine

open EthLib.Base (Fork U256)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.Logic
open EthLib.Execution.State (BlockState TransactionState)
open EthLib.Execution.Blocks (systemCall VALIDATOR_PQ_REGISTRATION_REQUEST_PREDEPLOY_ADDRESS
  BUILDER_PQ_REGISTRATION_REQUEST_PREDEPLOY_ADDRESS MAX_VALIDATOR_PQ_REGISTRATION_REQUESTS_PER_BLOCK
  MAX_BUILDER_PQ_REGISTRATION_REQUESTS_PER_BLOCK)
open EthLib.Execution.Blocks.PqRegistrationPredeploys (VALIDATOR_CODE BUILDER_CODE)
open EthLib.Execution.Blocks.PqRegistrations
open EthLib.Execution.Blocks.SystemContract
open EthLib.Execution.Blocks.RequestQueue
open EthLib.Serialization.Ssz
open EthLib.Consensus

/-- The bytes `b` as a vector of `n` bytes, or zeros when `b` has another size. -/
private def bytesVector (n : Nat) (b : ByteArray) : Vector UInt8 n :=
  if h : b.data.size = n then ⟨b.data, h⟩ else Vector.replicate n 0

/-- A vector made of `n` bytes serializes back to those bytes. -/
private theorem serialize_bytesVector {n : Nat} {b : ByteArray} (h : b.size = n) (hn : n < 2 ^ 32) :
    SszType.serialize (bytesVector n b) = .ok b := by
  have h' : b.data.size = n := h
  simp only [SszType.serialize, SszType.encode, bytesVector, h', dite_true]
  simpa [bytesPerOffset] using hn

/-- The 2 bytes `b` read as a little-endian `UInt16`, or 0 when they do not decode. -/
private def uint16OfBytes (b : ByteArray) : UInt16 :=
  match SszType.deserialize UInt16 b with
  | .ok x => x
  | .error _ => 0

/-- A `UInt16` read from 2 bytes serializes back to those bytes. -/
private theorem serialize_uint16OfBytes {b : ByteArray} (h : b.size = 2) :
    SszType.serialize (uint16OfBytes b) = .ok b := by
  unfold uint16OfBytes
  cases hd : SszType.deserialize UInt16 b with
  | error e =>
    simp [SszType.deserialize, SszType.decode, SszType.decodeUint, h] at hd
  | ok x => exact SszType.serialize_deserialize hd

/-- Fixed parts below `2^32` bytes in all are laid out end to end. -/
private theorem assemble_inline_concatParts (parts : List ByteArray)
    (h : (concatParts parts).size < 2 ^ 32) :
    assemble (parts.map fun _ => true) parts = .ok (concatParts parts) := by
  rw [assemble_inline_eq, ite_eq_right (by simp only [bytesPerOffset]; omega)]

/-- The bytes 0 to 32 of a word are the whole word. -/
private theorem extract_wordBytes_all (w : U256) : (wordBytes w).extract 0 32 = wordBytes w := by
  conv => rhs; rw [← ByteArray.extract_zero_size (b := wordBytes w)]
  rw [size_wordBytes]

/-- The validator request at `index`, read from its five slots. -/
private def validatorRequest (read : U256 → U256) (index : U256) : ValidatorPQRegistrationRequest :=
  { sourceAddress := bytesVector 20 ((wordBytes (read (4 + 5 * index))).extract 12 32)
    validatorPubkey := ⟨bytesVector 48 (wordBytes (read (4 + 5 * index + 1)) ++
      (wordBytes (read (4 + 5 * index + 2))).extract 0 16)⟩
    pqData := bytesVector 80 ((wordBytes (read (4 + 5 * index + 2))).extract 16 32 ++
      wordBytes (read (4 + 5 * index + 3)) ++ wordBytes (read (4 + 5 * index + 4)))
    sweepThreshold := uint16OfBytes ((wordBytes (read (4 + 5 * index))).extract 0 2) }

/-- The validator request at `index` serializes to its record. -/
private theorem serialize_validatorRequest (read : U256 → U256) (index : U256) :
    SszType.serialize (validatorRequest read index) = .ok (validatorRecord read index) := by
  have e1 := serialize_bytesVector (n := 20) (b := (wordBytes (read (4 + 5 * index))).extract 12 32)
    (by simp [size_wordBytes]) (by decide)
  have e2 := serialize_bytesVector (n := 48) (b := wordBytes (read (4 + 5 * index + 1)) ++
      (wordBytes (read (4 + 5 * index + 2))).extract 0 16)
    (by simp [size_wordBytes]) (by decide)
  have e3 := serialize_bytesVector (n := 80)
    (b := (wordBytes (read (4 + 5 * index + 2))).extract 16 32 ++
      wordBytes (read (4 + 5 * index + 3)) ++ wordBytes (read (4 + 5 * index + 4)))
    (by simp [size_wordBytes]) (by decide)
  have e4 := serialize_uint16OfBytes (b := (wordBytes (read (4 + 5 * index))).extract 0 2)
    (by simp [size_wordBytes])
  simp only [SszType.serialize] at e1 e2 e3 e4
  have hd : List.map Desc.isFixed
      (SszFields.descs (ExecutionAddress × EthLib.Cryptography.Bls.BLSPubkey × Vector UInt8 80 ×
        UInt16)) = [true, true, true, true] := by decide
  simp only [SszType.serialize]
  show encodeStruct _ = _
  simp only [encodeStruct, validatorRequest, SszFields.encodes, hd]
  have e2' : SszType.encode (⟨bytesVector 48 (wordBytes (read (4 + 5 * index + 1)) ++
      (wordBytes (read (4 + 5 * index + 2))).extract 0 16)⟩ : EthLib.Cryptography.Bls.BLSPubkey) =
      .ok (wordBytes (read (4 + 5 * index + 1)) ++
        (wordBytes (read (4 + 5 * index + 2))).extract 0 16) := e2
  simp only [e1, e2', e3, e4, bind, Except.bind, pure, Except.pure]
  refine (assemble_inline_concatParts [_, _, _, _] ?_).trans ?_
  · simp [concatParts, size_wordBytes]
  · simp only [concatParts, validatorRecord, ByteArray.append_assoc, ByteArray.append_empty]
    rw [← ByteArray.append_assoc (a := (wordBytes (read (4 + 5 * index + 2))).extract 0 16),
      ByteArray.extract_append_extract]
    simp only [show min 0 16 = 0 from rfl, show max 16 32 = 32 from rfl, extract_wordBytes_all]

/-- The records of the first `k` requests, laid end to end, are those the call takes. -/
private theorem concatParts_eq_taken (record : (U256 → U256) → U256 → ByteArray)
    (read : U256 → U256) (k : Nat) :
    concatParts ((List.range k).map fun i => record read (read 2 + BitVec.ofNat 256 i)) =
      taken record read k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [taken_succ, List.range_succ, List.map_append, concatParts_append, ih]
    simp only [List.map_cons, List.map_nil, concatParts, ByteArray.append_empty]

/-- Serializing each element of a list gives the list of their bytes. -/
private theorem serializeEach_map {α : Type} [SszType α] (l : List α) (f : α → ByteArray)
    (h : ∀ x ∈ l,
      EthLib.Serialization.Ssz.serialize (SszType.desc α) (SszType.toValue x) = .ok (f x)) :
    serializeEach (SszType.desc α) (l.map SszType.toValue) = .ok (l.map f) := by
  induction l with
  | nil => exact serializeEach_nil _
  | cons x l ih =>
    rw [List.map_cons, serializeEach_cons, h x List.mem_cons_self,
      ih fun y hy => h y (List.mem_cons_of_mem _ hy)]
    rfl

/-- A list of fixed-size elements serializes to the bytes of its elements, laid end to end. -/
private theorem serialize_fixedList {α : Type} [SszType α] [LawfulSszType α] {limit : Nat}
    (fixed : (SszType.desc α).isFixed = true) (l : LimitedProgressiveList α limit)
    (f : α → ByteArray) (h : ∀ x ∈ l.data.toList, SszType.serialize x = .ok (f x))
    (hs : (concatParts (l.data.toList.map f)).size < 2 ^ 32) :
    SszType.serialize l = .ok (concatParts (l.data.toList.map f)) := by
  show (if (SszType.desc α).isFixed then SszType.encodeFixedElements l.data else _) = _
  rw [ite_eq_left fixed, encodeFixedElements_eq fixed]
  simp only [serializeSequence, bind, Except.bind]
  rw [serializeEach_map _ f fun x hx => (LawfulSszProjection.encode_eq x).symm.trans (h x hx)]
  simp only [assembleSequence, fixed]
  exact assemble_inline_concatParts _ hs

/-- A BLS key made of 48 bytes serializes back to those bytes. -/
private theorem serialize_pubkey {b : ByteArray} (h : b.size = 48) :
    SszType.serialize (⟨bytesVector 48 b⟩ : EthLib.Cryptography.Bls.BLSPubkey) = .ok b := by
  have e := serialize_bytesVector h (by decide)
  simp only [SszType.serialize] at e ⊢
  exact e

/-- Each field of the validator request at `index` serializes to its bytes in the slots. -/
private theorem validatorRequest_fields (read : U256 → U256) (index : U256) :
    -- Each validator request matches its storage slots.
    SszType.serialize (validatorRequest read index).sourceAddress =
        .ok ((wordBytes (read (4 + 5 * index))).extract 12 32) ∧
      -- The SSZ serialization matches the contract output.
      SszType.serialize (validatorRequest read index).validatorPubkey =
        .ok (wordBytes (read (4 + 5 * index + 1)) ++
          (wordBytes (read (4 + 5 * index + 2))).extract 0 16) ∧
      SszType.serialize (validatorRequest read index).pqData =
        .ok ((wordBytes (read (4 + 5 * index + 2))).extract 16 32 ++
          wordBytes (read (4 + 5 * index + 3)) ++ wordBytes (read (4 + 5 * index + 4))) ∧
      SszType.serialize (validatorRequest read index).sweepThreshold =
        .ok ((wordBytes (read (4 + 5 * index))).extract 0 2) := by
  dsimp only [validatorRequest]
  refine ⟨serialize_bytesVector (n := 20) (b := (wordBytes (read (4 + 5 * index))).extract 12 32)
      (by simp [size_wordBytes]) (by decide),
    serialize_pubkey (b := wordBytes (read (4 + 5 * index + 1)) ++
      (wordBytes (read (4 + 5 * index + 2))).extract 0 16) (by simp [size_wordBytes]),
    serialize_bytesVector (n := 80) (b := (wordBytes (read (4 + 5 * index + 2))).extract 16 32 ++
      wordBytes (read (4 + 5 * index + 3)) ++ wordBytes (read (4 + 5 * index + 4)))
      (by simp [size_wordBytes]) (by decide),
    serialize_uint16OfBytes (b := (wordBytes (read (4 + 5 * index))).extract 0 2)
      (by simp [size_wordBytes])⟩

/-- The first `n` validator requests form a list that serializes to their records. -/
private theorem validatorRequests_exist {preset : Preset} (read : U256 → U256) (n : Nat)
    -- There are at most 1,024 requests.
    (hn : n ≤ 1024)
    -- The preset accepts 1,024 requests per payload.
    (hlimit : 1024 ≤ preset.MAX_VALIDATOR_PQ_REGISTRATION_REQUESTS_PER_PAYLOAD.toNat) :
    -- Some list holds `n` requests.
    ∃ requests : ValidatorPQRegistrationRequests preset,
      requests.data.size = n ∧
      -- Each request is read from its five slots, field by field.
      (∀ i request slot, requests.data[i]? = some request →
        slot = 4 + 5 * (read 2 + BitVec.ofNat 256 i) →
        SszType.serialize request.sourceAddress = .ok ((wordBytes (read slot)).extract 12 32) ∧
        SszType.serialize request.validatorPubkey =
          .ok (wordBytes (read (slot + 1)) ++ (wordBytes (read (slot + 2))).extract 0 16) ∧
        SszType.serialize request.pqData =
          .ok ((wordBytes (read (slot + 2))).extract 16 32 ++ wordBytes (read (slot + 3)) ++
            wordBytes (read (slot + 4))) ∧
        SszType.serialize request.sweepThreshold = .ok ((wordBytes (read slot)).extract 0 2)) ∧
      -- The list serializes to the records of the first `n` requests from the head.
      SszType.serialize requests = .ok (taken validatorRecord read n) := by
  refine ⟨⟨((List.range n).map fun i =>
      validatorRequest read (read 2 + BitVec.ofNat 256 i)).toArray,
    by simp only [List.size_toArray, List.length_map, List.length_range]; omega⟩,
    by simp only [List.size_toArray, List.length_map, List.length_range], ?_, ?_⟩
  · intro i request slot hi hslot
    simp only [List.getElem?_toArray, List.getElem?_map, Option.map_eq_some_iff] at hi
    obtain ⟨j, hj, rfl⟩ := hi
    simp only [List.getElem?_eq_some_iff, List.getElem_range] at hj
    obtain ⟨-, rfl⟩ := hj
    subst hslot
    exact validatorRequest_fields read _
  · have hmap : ((List.range n).map fun i =>
        validatorRequest read (read 2 + BitVec.ofNat 256 i)).map
        (fun x => (SszType.serialize x).toOption.getD ByteArray.empty) =
        (List.range n).map fun i => validatorRecord read (read 2 + BitVec.ofNat 256 i) := by
      rw [List.map_map]
      apply List.map_congr_left
      intro i _
      simp only [Function.comp_apply, serialize_validatorRequest]
      rfl
    rw [serialize_fixedList (f := fun x => (SszType.serialize x).toOption.getD .empty) (by decide)]
    · simp only [hmap, concatParts_eq_taken]
    · intro x hx
      simp only [List.mem_map] at hx
      obtain ⟨i, -, rfl⟩ := hx
      rw [serialize_validatorRequest]
      rfl
    · simp only [hmap, concatParts_eq_taken, size_taken size_validatorRecord]
      omega

/-- The builder request at `index`, read from its four slots. -/
private def builderRequest (read : U256 → U256) (index : U256) : BuilderPQRegistrationRequest :=
  { sourceAddress := bytesVector 20 ((wordBytes (read (4 + 4 * index))).extract 12 32)
    builderPubkey := ⟨bytesVector 48 (wordBytes (read (4 + 4 * index + 1)) ++
      (wordBytes (read (4 + 4 * index + 2))).extract 0 16)⟩
    pqData := bytesVector 40 ((wordBytes (read (4 + 4 * index + 2))).extract 16 32 ++
      (wordBytes (read (4 + 4 * index + 3))).extract 0 24) }

/-- The builder request at `index` serializes to its record. -/
private theorem serialize_builderRequest (read : U256 → U256) (index : U256) :
    SszType.serialize (builderRequest read index) = .ok (builderRecord read index) := by
  have e1 := serialize_bytesVector (n := 20) (b := (wordBytes (read (4 + 4 * index))).extract 12 32)
    (by simp [size_wordBytes]) (by decide)
  have e2 := serialize_bytesVector (n := 48) (b := wordBytes (read (4 + 4 * index + 1)) ++
      (wordBytes (read (4 + 4 * index + 2))).extract 0 16)
    (by simp [size_wordBytes]) (by decide)
  have e3 := serialize_bytesVector (n := 40)
    (b := (wordBytes (read (4 + 4 * index + 2))).extract 16 32 ++
      (wordBytes (read (4 + 4 * index + 3))).extract 0 24)
    (by simp [size_wordBytes]) (by decide)
  simp only [SszType.serialize] at e1 e2 e3
  have hd : List.map Desc.isFixed
      (SszFields.descs (ExecutionAddress × EthLib.Cryptography.Bls.BLSPubkey × Vector UInt8 40)) =
      [true, true, true] := by decide
  simp only [SszType.serialize]
  show encodeStruct _ = _
  simp only [encodeStruct, builderRequest, SszFields.encodes, hd]
  have e2' : SszType.encode (⟨bytesVector 48 (wordBytes (read (4 + 4 * index + 1)) ++
      (wordBytes (read (4 + 4 * index + 2))).extract 0 16)⟩ : EthLib.Cryptography.Bls.BLSPubkey) =
      .ok (wordBytes (read (4 + 4 * index + 1)) ++
        (wordBytes (read (4 + 4 * index + 2))).extract 0 16) := e2
  simp only [e1, e2', e3, bind, Except.bind, pure, Except.pure]
  refine (assemble_inline_concatParts [_, _, _] ?_).trans ?_
  · simp [concatParts, size_wordBytes]
  · simp only [concatParts, builderRecord, ByteArray.append_assoc, ByteArray.append_empty]
    rw [← ByteArray.append_assoc (a := (wordBytes (read (4 + 4 * index + 2))).extract 0 16),
      ByteArray.extract_append_extract]
    simp only [show min 0 16 = 0 from rfl, show max 16 32 = 32 from rfl, extract_wordBytes_all]

/-- Each field of the builder request at `index` serializes to its bytes in the slots. -/
private theorem builderRequest_fields (read : U256 → U256) (index : U256) :
    -- Each builder request matches its storage slots.
    SszType.serialize (builderRequest read index).sourceAddress =
        .ok ((wordBytes (read (4 + 4 * index))).extract 12 32) ∧
      -- The SSZ serialization matches the contract output.
      SszType.serialize (builderRequest read index).builderPubkey =
        .ok (wordBytes (read (4 + 4 * index + 1)) ++
          (wordBytes (read (4 + 4 * index + 2))).extract 0 16) ∧
      SszType.serialize (builderRequest read index).pqData =
        .ok ((wordBytes (read (4 + 4 * index + 2))).extract 16 32 ++
          (wordBytes (read (4 + 4 * index + 3))).extract 0 24) := by
  dsimp only [builderRequest]
  refine ⟨serialize_bytesVector (n := 20) (b := (wordBytes (read (4 + 4 * index))).extract 12 32)
      (by simp [size_wordBytes]) (by decide),
    serialize_pubkey (b := wordBytes (read (4 + 4 * index + 1)) ++
      (wordBytes (read (4 + 4 * index + 2))).extract 0 16) (by simp [size_wordBytes]),
    serialize_bytesVector (n := 40) (b := (wordBytes (read (4 + 4 * index + 2))).extract 16 32 ++
      (wordBytes (read (4 + 4 * index + 3))).extract 0 24) (by simp [size_wordBytes]) (by decide)⟩

/-- The first `n` builder requests form a list that serializes to their records. -/
private theorem builderRequests_exist {preset : Preset} (read : U256 → U256) (n : Nat)
    -- There are at most 1,024 requests.
    (hn : n ≤ 1024)
    -- The preset accepts 1,024 requests per payload.
    (hlimit : 1024 ≤ preset.MAX_BUILDER_PQ_REGISTRATION_REQUESTS_PER_PAYLOAD.toNat) :
    -- Some list holds `n` requests.
    ∃ requests : BuilderPQRegistrationRequests preset,
      requests.data.size = n ∧
      -- Each request is read from its four slots, field by field.
      (∀ i request slot, requests.data[i]? = some request →
        slot = 4 + 4 * (read 2 + BitVec.ofNat 256 i) →
        SszType.serialize request.sourceAddress = .ok ((wordBytes (read slot)).extract 12 32) ∧
        SszType.serialize request.builderPubkey =
          .ok (wordBytes (read (slot + 1)) ++ (wordBytes (read (slot + 2))).extract 0 16) ∧
        SszType.serialize request.pqData =
          .ok ((wordBytes (read (slot + 2))).extract 16 32 ++
            (wordBytes (read (slot + 3))).extract 0 24)) ∧
      -- The list serializes to the records of the first `n` requests from the head.
      SszType.serialize requests = .ok (taken builderRecord read n) := by
  refine ⟨⟨((List.range n).map fun i => builderRequest read (read 2 + BitVec.ofNat 256 i)).toArray,
    by simp only [List.size_toArray, List.length_map, List.length_range]; omega⟩,
    by simp only [List.size_toArray, List.length_map, List.length_range], ?_, ?_⟩
  · intro i request slot hi hslot
    simp only [List.getElem?_toArray, List.getElem?_map, Option.map_eq_some_iff] at hi
    obtain ⟨j, hj, rfl⟩ := hi
    simp only [List.getElem?_eq_some_iff, List.getElem_range] at hj
    obtain ⟨-, rfl⟩ := hj
    subst hslot
    exact builderRequest_fields read _
  · have hmap : ((List.range n).map fun i => builderRequest read (read 2 + BitVec.ofNat 256 i)).map
        (fun x => (SszType.serialize x).toOption.getD ByteArray.empty) =
        (List.range n).map fun i => builderRecord read (read 2 + BitVec.ofNat 256 i) := by
      rw [List.map_map]
      apply List.map_congr_left
      intro i _
      simp only [Function.comp_apply, serialize_builderRequest]
      rfl
    rw [serialize_fixedList (f := fun x => (SszType.serialize x).toOption.getD .empty) (by decide)]
    · simp only [hmap, concatParts_eq_taken]
    · intro x hx
      simp only [List.mem_map] at hx
      obtain ⟨i, -, rfl⟩ := hx
      rw [serialize_builderRequest]
      rfl
    · simp only [hmap, concatParts_eq_taken, size_taken size_builderRecord]
      omega

/-- From Hegotá, the SSZ of validator requests decodes as the list of type 5. -/
private theorem setRequestList_validatorPq {preset : Preset} {fork : Fork} (hfork : .hegota ≤ fork)
    {requests : ValidatorPQRegistrationRequests preset} {data : ByteArray}
    (h : SszType.serialize requests = .ok data) (lists : ExecutionRequests preset fork) :
    setRequestList lists VALIDATOR_PQ_REGISTRATION_REQUEST_TYPE[0] data =
      .ok { lists with validatorPqRegistrations := fun _ => requests } := by
  have gloas : Fork.glamsterdam ≤ fork := Nat.le_trans (by decide) hfork
  simp [setRequestList, DEPOSIT_REQUEST_TYPE,
    WITHDRAWAL_REQUEST_TYPE,
    CONSOLIDATION_REQUEST_TYPE, BUILDER_DEPOSIT_REQUEST_TYPE,
    BUILDER_EXIT_REQUEST_TYPE,
    VALIDATOR_PQ_REGISTRATION_REQUEST_TYPE,
    SszType.deserialize_serialize h, bind, Except.bind, Except.mapError, pure, Except.pure,
    gloas, hfork]

/-- From Hegotá, the SSZ of builder requests decodes as the list of type 6. -/
private theorem setRequestList_builderPq {preset : Preset} {fork : Fork} (hfork : .hegota ≤ fork)
    {requests : BuilderPQRegistrationRequests preset} {data : ByteArray}
    (h : SszType.serialize requests = .ok data) (lists : ExecutionRequests preset fork) :
    setRequestList lists BUILDER_PQ_REGISTRATION_REQUEST_TYPE[0] data =
      .ok { lists with builderPqRegistrations := fun _ => requests } := by
  have gloas : Fork.glamsterdam ≤ fork := Nat.le_trans (by decide) hfork
  simp [setRequestList, DEPOSIT_REQUEST_TYPE,
    WITHDRAWAL_REQUEST_TYPE,
    CONSOLIDATION_REQUEST_TYPE, BUILDER_DEPOSIT_REQUEST_TYPE,
    BUILDER_EXIT_REQUEST_TYPE,
    VALIDATOR_PQ_REGISTRATION_REQUEST_TYPE,
    BUILDER_PQ_REGISTRATION_REQUEST_TYPE,
    SszType.deserialize_serialize h, bind, Except.bind, Except.mapError, pure, Except.pure,
    gloas, hfork]

/-- From Hegotá, the validator registration call returns requests the consensus layer decodes. -/
theorem validatorPqRegistration_systemCall {preset : Preset} {fork : Fork}
    {env : BlockEnvironment fork} {block : BlockState} {data : ByteArray} {read : U256 → U256}
    -- The fork is Hegotá or later.
    (hfork : .hegota ≤ fork)
    -- The account at the validator registration address holds the code that EthLib installs.
    (hcode : (TransactionState.ofBlock block).getAccountCode
      VALIDATOR_PQ_REGISTRATION_REQUEST_PREDEPLOY_ADDRESS = .ok VALIDATOR_CODE)
    -- The storage of the contract before the call is `read`.
    (hread : storageOf (.ofBlock block) VALIDATOR_PQ_REGISTRATION_REQUEST_PREDEPLOY_ADDRESS = read)
    -- The head of the queue is not past the tail.
    (hq : (read 2).toNat ≤ (read 3).toNat)
    -- The data has fewer than `2^256` bytes.
    (hdata : data.size < 2 ^ 256)
    -- The preset accepts as many requests per payload as a block takes.
    (hlimit : MAX_VALIDATOR_PQ_REGISTRATION_REQUESTS_PER_BLOCK ≤
      preset.MAX_VALIDATOR_PQ_REGISTRATION_REQUESTS_PER_PAYLOAD.toNat) :
    -- The call succeeds, with a list of requests.
    ∃ out, ∃ requests : ValidatorPQRegistrationRequests preset,
      systemCall env block VALIDATOR_PQ_REGISTRATION_REQUEST_PREDEPLOY_ADDRESS data = .ok out ∧
      -- It ends with no error.
      out.error = none ∧
      -- The list has the at most 1,024 requests that the call takes from the head.
      requests.data.size = numDequeued MAX_VALIDATOR_PQ_REGISTRATION_REQUESTS_PER_BLOCK read ∧
      -- Each request is read from its five slots, as the EIP lays them out.
      (∀ i request slot, requests.data[i]? = some request →
        slot = 4 + 5 * (read 2 + BitVec.ofNat 256 i) →
        -- The source address is the low 20 bytes of the first slot.
        SszType.serialize request.sourceAddress = .ok ((wordBytes (read slot)).extract 12 32) ∧
        -- The BLS key is the second slot, then the first 16 bytes of the third.
        SszType.serialize request.validatorPubkey =
          .ok (wordBytes (read (slot + 1)) ++ (wordBytes (read (slot + 2))).extract 0 16) ∧
        -- The PQ data is the rest of the third slot, then the fourth and the fifth.
        SszType.serialize request.pqData =
          .ok ((wordBytes (read (slot + 2))).extract 16 32 ++ wordBytes (read (slot + 3)) ++
            wordBytes (read (slot + 4))) ∧
        -- The bytes of the sweep threshold are the top 2 bytes of the first slot.
        SszType.serialize request.sweepThreshold = .ok ((wordBytes (read slot)).extract 0 2)) ∧
      -- The output is the SSZ of the list.
      SszType.serialize requests = .ok out.returnData ∧
      -- The consensus layer decodes the output as the list of type 5.
      (∀ lists : ExecutionRequests preset fork,
        setRequestList lists VALIDATOR_PQ_REGISTRATION_REQUEST_TYPE[0] out.returnData =
          .ok { lists with validatorPqRegistrations := fun _ => requests }) ∧
      -- The contract holds the storage after the call; other storage, accounts and codes stay.
      WritesStorage VALIDATOR_PQ_REGISTRATION_REQUEST_PREDEPLOY_ADDRESS
        (afterSystemCall MAX_VALIDATOR_PQ_REGISTRATION_REQUESTS_PER_BLOCK data read)
        (.ofBlock block) out.postState := by
  subst hread
  obtain ⟨out, hcall, herr, hout, hw⟩ := systemCall_dequeue_validator hfork hcode hq hdata
  obtain ⟨requests, hsize, hfields, hser⟩ := validatorRequests_exist (preset := preset)
    (storageOf (.ofBlock block) VALIDATOR_PQ_REGISTRATION_REQUEST_PREDEPLOY_ADDRESS)
    (numDequeued 1024 _) (Nat.min_le_right _ _) hlimit
  refine ⟨out, requests, hcall, herr, hsize, hfields, hout ▸ hser, fun lists => ?_, hw⟩
  exact setRequestList_validatorPq hfork (hout ▸ hser) lists

/-- From Hegotá, the builder registration call returns requests that the consensus layer decodes. -/
theorem builderPqRegistration_systemCall {preset : Preset} {fork : Fork}
    {env : BlockEnvironment fork} {block : BlockState} {data : ByteArray} {read : U256 → U256}
    -- The fork is Hegotá or later.
    (hfork : .hegota ≤ fork)
    -- The account at the builder registration address holds the code that EthLib installs.
    (hcode : (TransactionState.ofBlock block).getAccountCode
      BUILDER_PQ_REGISTRATION_REQUEST_PREDEPLOY_ADDRESS = .ok BUILDER_CODE)
    -- The storage of the contract before the call is `read`.
    (hread : storageOf (.ofBlock block) BUILDER_PQ_REGISTRATION_REQUEST_PREDEPLOY_ADDRESS = read)
    -- The head of the queue is not past the tail.
    (hq : (read 2).toNat ≤ (read 3).toNat)
    -- The data has fewer than `2^256` bytes.
    (hdata : data.size < 2 ^ 256)
    -- The preset accepts as many requests per payload as a block takes.
    (hlimit : MAX_BUILDER_PQ_REGISTRATION_REQUESTS_PER_BLOCK ≤
      preset.MAX_BUILDER_PQ_REGISTRATION_REQUESTS_PER_PAYLOAD.toNat) :
    -- The call succeeds, with a list of requests.
    ∃ out, ∃ requests : BuilderPQRegistrationRequests preset,
      systemCall env block BUILDER_PQ_REGISTRATION_REQUEST_PREDEPLOY_ADDRESS data = .ok out ∧
      -- It ends with no error.
      out.error = none ∧
      -- The list has the at most 1,024 requests that the call takes from the head.
      requests.data.size = numDequeued MAX_BUILDER_PQ_REGISTRATION_REQUESTS_PER_BLOCK read ∧
      -- Each request is read from its four slots, as the EIP lays them out.
      (∀ i request slot, requests.data[i]? = some request →
        slot = 4 + 4 * (read 2 + BitVec.ofNat 256 i) →
        -- The source address is the low 20 bytes of the first slot.
        SszType.serialize request.sourceAddress = .ok ((wordBytes (read slot)).extract 12 32) ∧
        -- The BLS key is the second slot, then the first 16 bytes of the third.
        SszType.serialize request.builderPubkey =
          .ok (wordBytes (read (slot + 1)) ++ (wordBytes (read (slot + 2))).extract 0 16) ∧
        -- The leanXMSS key is the rest of the third slot, then the first 24 bytes of the fourth.
        SszType.serialize request.pqData =
          .ok ((wordBytes (read (slot + 2))).extract 16 32 ++
            (wordBytes (read (slot + 3))).extract 0 24)) ∧
      -- The output is the SSZ of the list.
      SszType.serialize requests = .ok out.returnData ∧
      -- The consensus layer decodes the output as the list of type 6.
      (∀ lists : ExecutionRequests preset fork,
        setRequestList lists BUILDER_PQ_REGISTRATION_REQUEST_TYPE[0] out.returnData =
          .ok { lists with builderPqRegistrations := fun _ => requests }) ∧
      -- The contract holds the storage after the call; other storage, accounts and codes stay.
      WritesStorage BUILDER_PQ_REGISTRATION_REQUEST_PREDEPLOY_ADDRESS
        (afterSystemCall MAX_BUILDER_PQ_REGISTRATION_REQUESTS_PER_BLOCK data read)
        (.ofBlock block) out.postState := by
  subst hread
  obtain ⟨out, hcall, herr, hout, hw⟩ := systemCall_dequeue_builder hfork hcode hq hdata
  obtain ⟨requests, hsize, hfields, hser⟩ := builderRequests_exist (preset := preset)
    (storageOf (.ofBlock block) BUILDER_PQ_REGISTRATION_REQUEST_PREDEPLOY_ADDRESS)
    (numDequeued 1024 _) (Nat.min_le_right _ _) hlimit
  refine ⟨out, requests, hcall, herr, hsize, hfields, hout ▸ hser, fun lists => ?_, hw⟩
  exact setRequestList_builderPq hfork (hout ▸ hser) lists

/-! ## The requests of one Hegotá body -/

open EthLib.Execution.Blocks (ApplyBodyRun Block BodyOverrides depositRequests
  requestList)

/-- The proposer reads the five earlier types unchanged, then each nonempty registration list. -/
private theorem getExecutionRequests_append_registrations
    {preset : Preset} {rows : List ByteArray} {prior : ExecutionRequests preset .glamsterdam}
    -- The previous rows decode in the five-list format.
    (prefixRead : getExecutionRequests rows = .ok prior)
    {vs : ValidatorPQRegistrationRequests preset} {v : ByteArray}
    -- The validator list serializes to these bytes.
    (vbytes : SszType.serialize vs = .ok v)
    -- The bytes are empty exactly when the validator list is.
    (vempty : v.size = 0 ↔ vs.data.size = 0)
    {bs : BuilderPQRegistrationRequests preset} {b : ByteArray}
    -- The builder list serializes to these bytes.
    (bbytes : SszType.serialize bs = .ok b)
    -- The bytes are empty exactly when the builder list is.
    (bempty : b.size = 0 ↔ bs.data.size = 0) :
    -- The proposer keeps the five earlier lists and adds both registration lists.
    getExecutionRequests (rows ++ requestList .validatorPqRegistration v ++
      requestList .builderPqRegistration b) = .ok
        { prior.toFork .hegota (by decide) with
          validatorPqRegistrations := fun _ => vs
          builderPqRegistrations := fun _ => bs } := by
  rw [getExecutionRequests_eq_ok_iff] at prefixRead ⊢
  unfold getExecutionRequestsList at prefixRead ⊢
  have lists : ExecutionRequests.typedLists
      { prior.toFork .hegota (by decide) with
        validatorPqRegistrations := fun _ => vs
        builderPqRegistrations := fun _ => bs } = prior.typedLists ++
      [{ type := VALIDATOR_PQ_REGISTRATION_REQUEST_TYPE, count := vs.data.size,
         bytes := SszType.serialize vs },
       { type := BUILDER_PQ_REGISTRATION_REQUEST_TYPE, count := bs.data.size,
         bytes := SszType.serialize bs }] := by rfl
  rw [lists, List.filter_append, List.mapM_append, prefixRead, vbytes, bbytes]
  by_cases hv : vs.data.size = 0 <;> by_cases hb : bs.data.size = 0 <;>
    simp [requestList, vempty, bempty, hv, hb, List.mapM_cons, bind, Except.bind, pure,
      Except.pure, VALIDATOR_PQ_REGISTRATION_REQUEST_TYPE, BUILDER_PQ_REGISTRATION_REQUEST_TYPE]

/-- One Hegotá body determines both registration lists and the records left in each queue. -/
theorem getExecutionRequests_of_hegotaBody
    -- The successful body and the preset of the proposer.
    {config : Base.ChainConfig} {env : BlockEnvironment .hegota}
    {block : Block .hegota Execution.Transactions.Transaction}
    {start : BlockState} {overrides : BodyOverrides} {preset : Preset}
    (run : ApplyBodyRun config env block start overrides)
    -- The earlier contracts hold their code and bounded counters after withdrawals.
    (earlierReady : EarlierQueuesReady run.withdrawn.blockState)
    -- The validator queue holds its code and its record slots fit.
    (validatorReady : validator.Ready run.withdrawn.blockState)
    -- The builder queue meets the same conditions.
    (builderReady : builder.Ready run.withdrawn.blockState)
    -- The preset accepts the validator cap.
    (vlimit : MAX_VALIDATOR_PQ_REGISTRATION_REQUESTS_PER_BLOCK ≤
      preset.MAX_VALIDATOR_PQ_REGISTRATION_REQUESTS_PER_PAYLOAD.toNat)
    -- It accepts the builder cap too.
    (blimit : MAX_BUILDER_PQ_REGISTRATION_REQUESTS_PER_BLOCK ≤
      preset.MAX_BUILDER_PQ_REGISTRATION_REQUESTS_PER_PAYLOAD.toNat)
    {prior : ExecutionRequests preset .glamsterdam}
    -- The deposit row and the four earlier queue rows decode in the five-list format.
    (prefixRead : ∀ data, depositRequests config.depositContractAddress run.txs.logs = .ok data →
      getExecutionRequests (earlierRows run.withdrawn.blockState data) = .ok prior) :
    -- Take the oldest records up to each cap from the state after withdrawals.
    let b := run.withdrawn.blockState
    let validatorBatch :=
      (validator.records b).take MAX_VALIDATOR_PQ_REGISTRATION_REQUESTS_PER_BLOCK
    let builderBatch :=
      (builder.records b).take MAX_BUILDER_PQ_REGISTRATION_REQUESTS_PER_BLOCK
    -- The proposer decodes the block rows and keeps the five earlier lists.
    ∃ vs bs, getExecutionRequests run.requests = .ok
        { prior.toFork .hegota (by decide) with
          validatorPqRegistrations := fun _ => vs
          builderPqRegistrations := fun _ => bs } ∧
      -- There is one validator request for each record taken.
      vs.data.size = validatorBatch.length ∧
      -- Their SSZ bytes are those records in order.
      SszType.serialize vs = .ok (validatorBatch.foldl (· ++ ·) .empty) ∧
      -- There is one builder request for each record taken.
      bs.data.size = builderBatch.length ∧
      -- Their SSZ bytes are those builder records in order.
      SszType.serialize bs = .ok (builderBatch.foldl (· ++ ·) .empty) ∧
      -- The output state retains exactly the validator suffix.
      validator.records run.result.body.blockState =
        (validator.records b).drop MAX_VALIDATOR_PQ_REGISTRATION_REQUESTS_PER_BLOCK ∧
      -- The same state retains exactly the builder suffix.
      builder.records run.result.body.blockState =
        (builder.records b).drop MAX_BUILDER_PQ_REGISTRATION_REQUESTS_PER_BLOCK := by
  intro b validatorBatch builderBatch
  obtain ⟨data, parsed, rows, leftV, leftB⟩ :=
    run.pqRegistrationQueues earlierReady validatorReady builderReady
  let rv := storageOf (.ofBlock b) validator.address
  let rb := storageOf (.ofBlock b) builder.address
  let nv := numDequeued MAX_VALIDATOR_PQ_REGISTRATION_REQUESTS_PER_BLOCK rv
  let nb := numDequeued MAX_BUILDER_PQ_REGISTRATION_REQUESTS_PER_BLOCK rb
  obtain ⟨vs, cv, _, sv⟩ := validatorRequests_exist (preset := preset) rv nv
    (Nat.min_le_right _ _) vlimit
  obtain ⟨bs, cb, _, sb⟩ := builderRequests_exist (preset := preset) rb nb
    (Nat.min_le_right _ _) blimit
  have vout : validatorBatch.foldl (· ++ ·) .empty = taken validatorRecord rv nv :=
    (dequeued_eq_take_queuedRecords validator rv
      MAX_VALIDATOR_PQ_REGISTRATION_REQUESTS_PER_BLOCK).symm
  have bout : builderBatch.foldl (· ++ ·) .empty = taken builderRecord rb nb :=
    (dequeued_eq_take_queuedRecords builder rb MAX_BUILDER_PQ_REGISTRATION_REQUESTS_PER_BLOCK).symm
  rw [← vout] at sv
  rw [← bout] at sb
  refine ⟨vs, bs, ?_, ?_, sv, ?_, sb, leftV, leftB⟩
  · rw [rows]
    refine getExecutionRequests_append_registrations (prefixRead data parsed) sv ?_ sb ?_
    · rw [vout, size_taken size_validatorRecord, cv]
      simp
    · rw [bout, size_taken size_builderRecord, cb]
      simp
  · rw [cv]
    simp [validatorBatch, Registration.records, queuedRecords, nv, numDequeued, rv, Nat.min_comm]
  · rw [cb]
    simp [builderBatch, Registration.records, queuedRecords, nb, numDequeued, rb, Nat.min_comm]

end EthLib.Engine
