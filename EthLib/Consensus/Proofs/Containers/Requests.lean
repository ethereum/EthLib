module

public import EthLib.Consensus.Containers.Requests
public import EthLib.Consensus.Proofs.Containers.Builder
public import EthLib.Consensus.Proofs.Containers.Execution
public import EthLib.Consensus.Proofs.Containers.Misc
import Batteries.Data.List.Lemmas
import EthLib.Base.Proofs.MapM
import EthLib.Serialization.Proofs.Ssz.Codec.RoundTripComposite
import EthLib.Serialization.Proofs.Ssz.Typed.Bounds
public import Mathlib.Data.List.Forall2

/-!
# Proofs: the request and queue containers are lawful

Each container has distinct field names, and converts to and from its fields.

So its bytes decode back to it, at every fork.

The list that the execution layer receives keeps the nonempty lists, in increasing order of type.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Serialization.Ssz

instance : LawfulSszType PendingDeposit := .container (by decide) (fun _ => rfl) (fun _ => rfl)

instance : LawfulSszType PendingPartialWithdrawal :=
  .container (by decide) (fun _ => rfl) (fun _ => rfl)

instance : LawfulSszType PendingConsolidation :=
  .container (by decide) (fun _ => rfl) (fun _ => rfl)

instance : LawfulSszType DepositRequest := .container (by decide) (fun _ => rfl) (fun _ => rfl)

instance : LawfulSszType WithdrawalRequest := .container (by decide) (fun _ => rfl) (fun _ => rfl)

instance : LawfulSszType ConsolidationRequest :=
  .container (by decide) (fun _ => rfl) (fun _ => rfl)

instance : LawfulSszType ValidatorPQRegistrationRequest :=
  .container (by decide) (fun _ => rfl) (fun _ => rfl)

instance : LawfulSszType ValidatorPQRegistration :=
  .container (by decide) (fun _ => rfl) (fun _ => rfl)

instance : LawfulSszType BuilderPQRegistrationRequest :=
  .container (by decide) (fun _ => rfl) (fun _ => rfl)

instance : LawfulSszType BuilderPQRegistration :=
  .container (by decide) (fun _ => rfl) (fun _ => rfl)

instance : LawfulSszType VoluntaryExitRequest :=
  .container (by decide) (fun _ => rfl) (fun _ => rfl)

/-- A validator PQ registration request serializes to 150 bytes: `20 + 48 + 80 + 2`. -/
theorem ValidatorPQRegistrationRequest.size_serialize (request : ValidatorPQRegistrationRequest) :
    ByteArray.size <$> SszType.serialize request = .ok 150 :=
  SszType.size_serialize_of_fixedSize request (by decide) (by decide)

/-- The PQ data of a validator PQ registration request serializes to 80 bytes. -/
theorem ValidatorPQRegistrationRequest.size_serialize_pqData
    (request : ValidatorPQRegistrationRequest) :
    ByteArray.size <$> SszType.serialize request.pqData = .ok 80 :=
  SszType.size_serialize_of_fixedSize request.pqData (by decide) (by decide)

/-- A validator PQ registration in the state serializes to 106 bytes: `8 + 80 + 8 + 2 + 8`. -/
theorem ValidatorPQRegistration.size_serialize (registration : ValidatorPQRegistration) :
    ByteArray.size <$> SszType.serialize registration = .ok 106 :=
  SszType.size_serialize_of_fixedSize registration (by decide) (by decide)

/-- A builder PQ registration request serializes to 108 bytes: `20 + 48 + 40`. -/
theorem BuilderPQRegistrationRequest.size_serialize (request : BuilderPQRegistrationRequest) :
    ByteArray.size <$> SszType.serialize request = .ok 108 :=
  SszType.size_serialize_of_fixedSize request (by decide) (by decide)

/-- The PQ data of a builder PQ registration request serializes to 40 bytes. -/
theorem BuilderPQRegistrationRequest.size_serialize_pqData
    (request : BuilderPQRegistrationRequest) :
    ByteArray.size <$> SszType.serialize request.pqData = .ok 40 :=
  SszType.size_serialize_of_fixedSize request.pqData (by decide) (by decide)

/-- The PQ registration of a builder in the state serializes to 96 bytes: `48 + 40 + 8`. -/
theorem BuilderPQRegistration.size_serialize (registration : BuilderPQRegistration) :
    ByteArray.size <$> SszType.serialize registration = .ok 96 :=
  SszType.size_serialize_of_fixedSize registration (by decide) (by decide)

namespace ExecutionRequests

variable {preset : Preset} {fork : Fork}

/-- The field names of the requests are distinct at every fork. -/
theorem names_nodup : (names fork).Nodup := by
  have all : (["deposits", "withdrawals", "consolidations", "builder_deposits",
      "builder_exits", "validator_pq_registrations", "builder_pq_registrations",
      "voluntary_exits"] :
      List String).Nodup := by decide
  exact all.sublist
    ((((List.Sublist.refl _).append (sinceNames_sublist _)).append (sinceNames_sublist _)).append
      (sinceNames_sublist _))

instance : LawfulSszType (ExecutionRequests preset fork) :=
  .forkContainer
    (fun gloas => by
      by_cases pq : Fork.pq ≤ fork
      · have heze : Fork.hegota ≤ fork := Nat.le_trans (by decide) pq
        exact ⟨by simp [activeFields, pq], by simp [activeFields, pq, maxActiveFields],
          by simp [activeFields, SszFields.descs, gloas, heze, pq]⟩
      by_cases heze : Fork.hegota ≤ fork
      · exact ⟨by simp [activeFields, heze, pq], by simp [activeFields, heze, pq, maxActiveFields],
          by simp [activeFields, SszFields.descs, gloas, heze, pq]⟩
      · exact ⟨by simp [activeFields, heze, pq], by simp [activeFields, heze, pq, maxActiveFields],
          by simp [activeFields, SszFields.descs, gloas, heze, pq]⟩)
    ⟨by
      by_cases gloas : Fork.glamsterdam ≤ fork <;> by_cases heze : Fork.hegota ≤ fork <;>
        by_cases pq : Fork.pq ≤ fork <;>
        simp [names, sinceNames, SszFields.descs, gloas, heze, pq],
     by simp [names],
     names_nodup⟩
    (fun _ => rfl) (fun _ => rfl)

/-- The empty requests are sized at every fork, since every list of them is empty. -/
theorem sized_empty : SszType.Sized (empty preset fork) := by
  unfold SszType.Sized SszType.desc SszType.toValue instSszType SszType.forkContainer
  by_cases gloas : Fork.glamsterdam ≤ fork <;> by_cases heze : Fork.hegota ≤ fork <;>
    by_cases pq : Fork.pq ≤ fork <;>
    simp [gloas, heze, pq, activeFields, names, sinceNames, SszType.progressiveContainer,
      SszType.container, SszFields.descs, SszFields.toValues, empty]
  -- Each list holds no element, so its count is zero, at every fork.
  all_goals first
    | refine .progressiveContainer fun pair member => ?_
    | refine .container fun pair member => ?_
  all_goals
    simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_cons, List.not_mem_nil,
      or_false] at member
    repeat' rcases member with rfl | member
    all_goals
      simp only [SszType.desc, SszType.toValue, List.map_nil]
      (try split) <;>
        first
          | refine .progressiveList ?_ ?_ <;> simp
          | refine .list ?_ ?_ <;> simp

/-- The types of the request lists, in their order: three, from Gloas five, from Heze seven.

From PQ there are eight. -/
theorem typedLists_types (requests : ExecutionRequests preset fork) :
    requests.typedLists.map (·.type) =
      [DEPOSIT_REQUEST_TYPE, WITHDRAWAL_REQUEST_TYPE, CONSOLIDATION_REQUEST_TYPE] ++
        (if .glamsterdam ≤ fork then [BUILDER_DEPOSIT_REQUEST_TYPE, BUILDER_EXIT_REQUEST_TYPE]
        else []) ++
        (if .hegota ≤ fork then
          [VALIDATOR_PQ_REGISTRATION_REQUEST_TYPE, BUILDER_PQ_REGISTRATION_REQUEST_TYPE]
        else []) ++
        if .pq ≤ fork then
          [VOLUNTARY_EXIT_REQUEST_TYPE]
        else [] := by
  unfold typedLists
  split <;> split <;> split <;> simp_all

/-- The types of the request lists strictly increase. -/
theorem typedLists_increasing (requests : ExecutionRequests preset fork) :
    (requests.typedLists.map (·.type[0])).Pairwise (· < ·) := by
  have types := congrArg (List.map (·[0])) (typedLists_types requests)
  rw [List.map_map] at types
  rw [show (fun list : TypedList => list.type[0]) = (fun type : Vector UInt8 1 => type[0]) ∘
    (·.type) from rfl, types]
  split <;> split <;> split <;> decide

/-- The bytes of the requests take at least four bytes per list, for the table of offsets. -/
theorem size_serialize {requests : ExecutionRequests preset fork} {data : ByteArray}
    (wrote : SszType.serialize requests = .ok data) :
    (names fork).length * bytesPerOffset ≤ data.size := by
  -- Each of the first three lists is a list or a progressive list, of no fixed size.
  have forkList {α : Type} [SszType α] {limit : Nat} {progressive : Option Nat} :
      (SszType.desc (ForkList .glamsterdam fork α limit progressive)).fixedSize = none := by
    simp only [SszType.desc]
    split <;> rfl
  rw [SszType.serialize_ok_iff] at wrote
  unfold SszType.desc SszType.toValue instSszType SszType.forkContainer at wrote
  -- Every list varies in size, so the fixed part is a table of one offset per list.
  by_cases gloas : Fork.glamsterdam ≤ fork
  · simp only [gloas, ↓reduceIte, SszType.progressiveContainer,
      serialize_progressiveContainer_seq] at wrote
    have sized := size_serializeStruct_of_variable ?_ wrote
    · by_cases pq : Fork.pq ≤ fork
      · have heze : Fork.hegota ≤ fork := Nat.le_trans (by decide) pq
        simpa [names, sinceNames, SszFields.descs, gloas, heze, pq] using sized
      by_cases heze : Fork.hegota ≤ fork <;>
        simpa [names, sinceNames, SszFields.descs, gloas, heze, pq] using sized
    by_cases pq : Fork.pq ≤ fork
    · have heze : Fork.hegota ≤ fork := Nat.le_trans (by decide) pq
      simp [SszFields.descs, Desc.fixedSize, forkList, gloas, heze, pq]
    by_cases heze : Fork.hegota ≤ fork <;>
      simp [SszFields.descs, Desc.fixedSize, forkList, gloas, heze, pq]
  · have heze : ¬Fork.hegota ≤ fork := fun heze => gloas (Nat.le_trans (by decide) heze)
    have pq : ¬Fork.pq ≤ fork := fun pq => gloas (Nat.le_trans (by decide) pq)
    simp only [gloas, ↓reduceIte, SszType.container, serialize_container_seq] at wrote
    have sized := size_serializeStruct_of_variable ?_ wrote
    · simpa [names, sinceNames, SszFields.descs, gloas, heze, pq] using sized
    simp [SszFields.descs, forkList, gloas, heze, pq]

/-- The bytes of the requests hold a first offset, since there are at least three lists. -/
theorem room_of_serialize {requests : ExecutionRequests preset fork} {data : ByteArray}
    (wrote : SszType.serialize requests = .ok data) : 0 + bytesPerOffset ≤ data.size := by
  have sized := size_serialize wrote
  have three : 3 ≤ (names fork).length := by
    by_cases gloas : Fork.glamsterdam ≤ fork <;> by_cases heze : Fork.hegota ≤ fork <;>
      by_cases pq : Fork.pq ≤ fork <;> simp [names, sinceNames, gloas, heze, pq]
  simp only [bytesPerOffset] at sized ⊢
  omega

/-- The bytes of the requests begin with an offset of four times the number of their lists.

There are three lists before Gloas, five at Gloas, seven at Heze and eight from PQ. -/
theorem readUint_serialize {requests : ExecutionRequests preset fork} {data : ByteArray}
    (wrote : SszType.serialize requests = .ok data) :
    readUint data 0 bytesPerOffset (room_of_serialize wrote) =
      (names fork).length * bytesPerOffset := by
  -- Each of the first three lists is a list or a progressive list, of no fixed size.
  have forkList {α : Type} [SszType α] {limit : Nat} {progressive : Option Nat} :
      (SszType.desc (ForkList .glamsterdam fork α limit progressive)).fixedSize = none := by
    simp only [SszType.desc]
    split <;> rfl
  have room := room_of_serialize wrote
  rw [SszType.serialize_ok_iff] at wrote
  unfold SszType.desc SszType.toValue instSszType SszType.forkContainer at wrote
  -- Every list varies in size, so the fixed part is a table of one offset per list.
  by_cases gloas : Fork.glamsterdam ≤ fork
  · simp only [gloas, ↓reduceIte, SszType.progressiveContainer,
      serialize_progressiveContainer_seq] at wrote
    rw [readUint_serializeStruct_of_variable ?_ wrote room]
    all_goals
      by_cases pq : Fork.pq ≤ fork
      · have heze : Fork.hegota ≤ fork := Nat.le_trans (by decide) pq
        simp [names, sinceNames, SszFields.descs, Desc.fixedSize, forkList, gloas, heze, pq]
      by_cases heze : Fork.hegota ≤ fork <;>
        simp [names, sinceNames, SszFields.descs, Desc.fixedSize, forkList, gloas, heze, pq]
  · have heze : ¬Fork.hegota ≤ fork := fun heze => gloas (Nat.le_trans (by decide) heze)
    have pq : ¬Fork.pq ≤ fork := fun pq => gloas (Nat.le_trans (by decide) pq)
    simp only [gloas, ↓reduceIte, SszType.container, serialize_container_seq] at wrote
    rw [readUint_serializeStruct_of_variable ?_ wrote room]
    all_goals
      simp [names, sinceNames, SszFields.descs, forkList, gloas, heze, pq]

/-- Bytes of requests never decode at a fork with another number of lists.

So a decoder at Heze refuses the bytes of requests of Gloas, and the other way round. -/
theorem deserialize_ne_ok_of_length_ne {other : Fork}
    (counts : (names fork).length ≠ (names other).length)
    {requests : ExecutionRequests preset fork} {data : ByteArray}
    (wrote : SszType.serialize requests = .ok data) (decoded : ExecutionRequests preset other) :
    SszType.deserialize (ExecutionRequests preset other) data ≠ .ok decoded := by
  intro read
  -- Bytes that decode are the bytes of what they decode to, whose first offset differs.
  have mine := readUint_serialize wrote
  have theirs := readUint_serialize (SszType.serialize_deserialize read)
  simp only [bytesPerOffset] at mine theirs
  omega

/-- At Heze, the bytes of requests of Gloas, with their five lists, never decode.

Their first offset is 20, where requests of Heze, with seven lists, have 28. -/
theorem deserialize_hegota_ne_ok_of_glamsterdam {requests : ExecutionRequests preset .glamsterdam}
    {data : ByteArray} (wrote : SszType.serialize requests = .ok data)
    (decoded : ExecutionRequests preset .hegota) :
    SszType.deserialize (ExecutionRequests preset .hegota) data ≠ .ok decoded :=
  deserialize_ne_ok_of_length_ne (by decide) wrote decoded

end ExecutionRequests

/-- The list that the execution layer receives: the nonempty request lists, in their order.

Each one gives its type byte followed by its SSZ bytes. -/
theorem getExecutionRequestsList_spec {preset : Preset} {fork : Fork}
    {requests : ExecutionRequests preset fork} {out : List ByteArray}
    (made : getExecutionRequestsList requests = .ok out) :
    List.Forall₂
      (fun list bytes => ∃ data, list.bytes = .ok data ∧ bytes = ⟨list.type.toArray⟩ ++ data)
      (requests.typedLists.filter (·.count != 0)) out := by
  refine (List.mapM_eq_ok_iff_forall₂.mp made).imp fun list bytes step => ?_
  cases data : list.bytes with
  | error e => simp [data, bind, Except.bind] at step
  | ok data' =>
    simp only [data, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at step
    exact ⟨data', rfl, step.symm⟩

/-- In the list that the execution layer receives, every entry comes from a nonempty list. -/
theorem getExecutionRequestsList_length {preset : Preset} {fork : Fork}
    {requests : ExecutionRequests preset fork} {out : List ByteArray}
    (made : getExecutionRequestsList requests = .ok out) :
    out.length = (requests.typedLists.filter (·.count != 0)).length :=
  (getExecutionRequestsList_spec made).length_eq.symm

/-- Each list of requests that has a request has SSZ bytes of at least one byte. -/
theorem ExecutionRequests.size_pos_of_mem_typedLists {preset : Preset} {fork : Fork}
    {requests : ExecutionRequests preset fork} {list : ExecutionRequests.TypedList}
    (mem : list ∈ requests.typedLists) (count : list.count ≠ 0) {data : ByteArray}
    (bytes : list.bytes = .ok data) : 0 < data.size := by
  unfold ExecutionRequests.typedLists at mem
  have forkList := @Serialization.Ssz.forkList_size_eq_zero_iff
  have progressive := @Serialization.Ssz.limitedProgressiveList_size_eq_zero_iff
  split at mem <;> split at mem <;> split at mem <;>
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at mem
  -- Each list is a list of SSZ, whose bytes are empty exactly when it has no request.
  all_goals rcases mem with (((rfl | rfl | rfl) | rfl | rfl) | rfl | rfl) | rfl | rfl | rfl
  all_goals
    simp only at count bytes
    first
      | exact Nat.pos_of_ne_zero fun zero => count ((forkList bytes).mpr zero)
      | exact Nat.pos_of_ne_zero fun zero => count ((progressive bytes).mpr zero)

/-- Each entry of the request lists has its type byte and at least one byte of data. -/
theorem getExecutionRequestsList_size_gt_one {preset : Preset} {fork : Fork}
    {requests : ExecutionRequests preset fork} {out : List ByteArray}
    (made : getExecutionRequestsList requests = .ok out) : ∀ b ∈ out, 1 < b.size := by
  have spec := getExecutionRequestsList_spec made
  have mem : ∀ list ∈ requests.typedLists.filter (·.count != 0),
      list ∈ requests.typedLists ∧ list.count ≠ 0 := by
    intro list h
    simpa using List.mem_filter.mp h
  clear made
  generalize requests.typedLists.filter (·.count != 0) = lists at spec mem
  induction spec with
  | nil => simp
  | @cons list _ _ _ head _ rest =>
    obtain ⟨data, bytes, rfl⟩ := head
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · -- The entry is the type byte, then the bytes of a list that has a request.
      obtain ⟨m, c⟩ := mem list (by simp)
      have pos := ExecutionRequests.size_pos_of_mem_typedLists m c bytes
      have one : (⟨list.type.toArray⟩ : ByteArray).size = 1 := by simp [ByteArray.size]
      simp only [ByteArray.size_append]
      omega
    · exact rest (fun l hl => mem l (by simp [hl])) b hb

/-- In the list that the execution layer receives, every entry has at least one byte. -/
theorem getExecutionRequestsList_size_pos {preset : Preset} {fork : Fork}
    {requests : ExecutionRequests preset fork} {out : List ByteArray}
    (made : getExecutionRequestsList requests = .ok out) :
    ∀ b ∈ out, 0 < b.size :=
  fun b mem => Nat.lt_trans Nat.zero_lt_one (getExecutionRequestsList_size_gt_one made b mem)

/-- In the list that the execution layer receives, the type bytes strictly increase. -/
theorem getExecutionRequestsList_increasing {preset : Preset} {fork : Fork}
    {requests : ExecutionRequests preset fork} {out : List ByteArray}
    (made : getExecutionRequestsList requests = .ok out) :
    (out.map (·.data[0]?)).Pairwise (· < ·) := by
  have first : ((requests.typedLists.filter (·.count != 0)).map (·.type[0])).map some =
      out.map (·.data[0]?) := by
    have spec := getExecutionRequestsList_spec made
    clear made
    generalize requests.typedLists.filter (·.count != 0) = lists at spec ⊢
    induction spec with
    | nil => rfl
    | cons head _ rest =>
      obtain ⟨data, -, bytes⟩ := head
      subst bytes
      simp only [List.map_cons, rest, List.cons.injEq, and_true]
      rw [ByteArray.data_append, Array.getElem?_append_left (by simp)]
      simp
  rw [← first, List.pairwise_map]
  simp only [Option.some_lt_some]
  exact (ExecutionRequests.typedLists_increasing requests).sublist
    ((List.filter_sublist).map _)

/-- Requests that encode in SSZ give the list that the execution layer receives. -/
theorem getExecutionRequestsList_exists_ok {preset : Preset} {fork : Fork}
    {requests : ExecutionRequests preset fork}
    (encoded : ∃ bytes, SszType.serialize requests = .ok bytes) :
    ∃ out, getExecutionRequestsList requests = .ok out := by
  obtain ⟨bytes, wrote⟩ := encoded
  rw [SszType.serialize_ok_iff] at wrote
  have sized := representable_of_serialize _ _ _ wrote
  unfold SszType.desc SszType.toValue ExecutionRequests.instSszType SszType.forkContainer at sized
  -- Each list of the requests is a field of their container, so it encodes too.
  have lists : ∀ list ∈ requests.typedLists, ∃ data, list.bytes = .ok data := by
    by_cases gloas : Fork.glamsterdam ≤ fork
    · simp only [gloas, ↓reduceIte, SszType.progressiveContainer] at sized
      obtain ⟨sizes, each⟩ := progressiveContainer_of_representable sized
      by_cases pq : Fork.pq ≤ fork
      · have heze : Fork.hegota ≤ fork := Nat.le_trans (by decide) pq
        simp only [SszFields.descs, SszFields.toValues, gloas, heze, pq, ↓reduceIte, ↓reduceDIte,
          List.zip_cons_cons, List.forall_mem_cons] at each
        obtain ⟨deposits, withdrawals, consolidations, builderDeposits, builderExits,
          validatorPqRegistrations, builderPqRegistrations, voluntaryExits, -⟩ := each
        simp only [ExecutionRequests.typedLists, gloas, heze, pq, ↓reduceDIte, List.cons_append,
          List.nil_append, List.forall_mem_cons]
        exact ⟨SszType.serialize_exists_ok_of_representable deposits,
          SszType.serialize_exists_ok_of_representable withdrawals,
          SszType.serialize_exists_ok_of_representable consolidations,
          SszType.serialize_exists_ok_of_representable builderDeposits,
          SszType.serialize_exists_ok_of_representable builderExits,
          SszType.serialize_exists_ok_of_representable validatorPqRegistrations,
          SszType.serialize_exists_ok_of_representable builderPqRegistrations,
          SszType.serialize_exists_ok_of_representable voluntaryExits, by simp⟩
      by_cases heze : Fork.hegota ≤ fork
      · simp only [SszFields.descs, SszFields.toValues, gloas, heze, pq, ↓reduceIte, ↓reduceDIte,
          List.zip_cons_cons, List.forall_mem_cons] at each
        obtain ⟨deposits, withdrawals, consolidations, builderDeposits, builderExits,
          validatorPqRegistrations, builderPqRegistrations, -⟩ := each
        simp only [ExecutionRequests.typedLists, gloas, heze, pq, ↓reduceDIte, List.cons_append,
          List.nil_append, List.append_nil, List.forall_mem_cons]
        exact ⟨SszType.serialize_exists_ok_of_representable deposits,
          SszType.serialize_exists_ok_of_representable withdrawals,
          SszType.serialize_exists_ok_of_representable consolidations,
          SszType.serialize_exists_ok_of_representable builderDeposits,
          SszType.serialize_exists_ok_of_representable builderExits,
          SszType.serialize_exists_ok_of_representable validatorPqRegistrations,
          SszType.serialize_exists_ok_of_representable builderPqRegistrations, by simp⟩
      · have notPq : ¬Fork.pq ≤ fork := fun pq => heze (Nat.le_trans (by decide) pq)
        simp only [SszFields.descs, SszFields.toValues, gloas, heze, notPq, ↓reduceIte,
          ↓reduceDIte, List.zip_cons_cons, List.forall_mem_cons] at each
        obtain ⟨deposits, withdrawals, consolidations, builderDeposits, builderExits, -⟩ := each
        simp only [ExecutionRequests.typedLists, gloas, heze, notPq, ↓reduceDIte, List.cons_append,
          List.nil_append, List.append_nil, List.forall_mem_cons]
        exact ⟨SszType.serialize_exists_ok_of_representable deposits,
          SszType.serialize_exists_ok_of_representable withdrawals,
          SszType.serialize_exists_ok_of_representable consolidations,
          SszType.serialize_exists_ok_of_representable builderDeposits,
          SszType.serialize_exists_ok_of_representable builderExits, by simp⟩
    · simp only [gloas, ↓reduceIte, SszType.container] at sized
      obtain ⟨sizes, each⟩ := container_of_representable sized
      simp only [SszFields.descs, SszFields.toValues, gloas, ↓reduceIte, ↓reduceDIte,
        List.zip_cons_cons, List.forall_mem_cons] at each
      obtain ⟨deposits, withdrawals, consolidations, -⟩ := each
      have heze : ¬Fork.hegota ≤ fork := fun heze => gloas (Nat.le_trans (by decide) heze)
      have notPq : ¬Fork.pq ≤ fork := fun pq => gloas (Nat.le_trans (by decide) pq)
      simp only [ExecutionRequests.typedLists, gloas, heze, notPq, ↓reduceDIte, List.append_nil,
        List.forall_mem_cons]
      exact ⟨SszType.serialize_exists_ok_of_representable deposits,
        SszType.serialize_exists_ok_of_representable withdrawals,
        SszType.serialize_exists_ok_of_representable consolidations, by simp⟩
  -- Then each nonempty list gives its type byte and its bytes.
  unfold getExecutionRequestsList
  refine mapM_exists_ok fun list member => ?_
  obtain ⟨data, wrote⟩ := lists list (List.mem_filter.1 member).1
  exact ⟨⟨list.type.toArray⟩ ++ data, by simp [wrote, bind, Except.bind, pure, Except.pure]⟩

/-- At Gloas, with no builder request, the list is that of Electra for the same requests. -/
theorem getExecutionRequestsList_glamsterdam {preset : Preset}
    -- The execution requests at Gloas, and those at Electra.
    {requests : ExecutionRequests preset .glamsterdam} {electra : ExecutionRequests preset .pectra}
    -- The deposit requests are the same as at Electra.
    (deposits : requests.deposits.data = electra.deposits.data)
    -- The withdrawal requests are the same as at Electra.
    (withdrawals : requests.withdrawals.data = electra.withdrawals.data)
    -- The consolidation requests are the same as at Electra.
    (consolidations : requests.consolidations.data = electra.consolidations.data)
    -- The new list of builder deposits is empty.
    (noBuilderDeposits : (requests.builderDeposits (by decide)).data = #[])
    -- The new list of builder exits is empty.
    (noBuilderExits : (requests.builderExits (by decide)).data = #[]) :
    -- The typed request lists then have the same bytes as at Electra.
    getExecutionRequestsList requests = getExecutionRequestsList electra := by
  unfold getExecutionRequestsList ExecutionRequests.typedLists
  simp [deposits, withdrawals, consolidations, noBuilderDeposits, noBuilderExits,
    serialize_forkList_across (by decide) (by decide) deposits,
    serialize_forkList_across (by decide) (by decide) withdrawals,
    serialize_forkList_across (by decide) (by decide) consolidations, List.filter_cons,
    (by decide : ¬Fork.glamsterdam ≤ Fork.pectra), (by decide : ¬Fork.hegota ≤ Fork.glamsterdam),
    (by decide : ¬Fork.hegota ≤ Fork.pectra), (by decide : ¬Fork.pq ≤ Fork.glamsterdam),
    (by decide : ¬Fork.pq ≤ Fork.pectra)]

/-- The eight request types are eight distinct bytes.

So a request list names its type without doubt. -/
theorem requestTypes_nodup :
    [DEPOSIT_REQUEST_TYPE, WITHDRAWAL_REQUEST_TYPE, CONSOLIDATION_REQUEST_TYPE,
      BUILDER_DEPOSIT_REQUEST_TYPE, BUILDER_EXIT_REQUEST_TYPE,
      VALIDATOR_PQ_REGISTRATION_REQUEST_TYPE, BUILDER_PQ_REGISTRATION_REQUEST_TYPE,
      VOLUNTARY_EXIT_REQUEST_TYPE].Nodup := by
  decide

namespace NewPayloadRequest

variable {preset : Preset} {fork : Fork}

/-- The field names of a new payload request are distinct at every fork. -/
theorem names_nodup : (names fork).Nodup := by
  have all : (["execution_payload", "versioned_hashes", "parent_beacon_block_root",
      "execution_requests"] : List String).Nodup := by decide
  exact all.sublist (((List.Sublist.refl _).append (sinceNames_sublist _)).append
    (sinceNames_sublist _))

/-- At every fork, a new payload request is lawful, when its logs bloom has a byte. -/
instance [NeZero preset.BYTES_PER_LOGS_BLOOM.toNat] :
    LawfulSszType (NewPayloadRequest preset fork) :=
  .forkContainer
    (fun gloas => by
      have electra : Fork.pectra ≤ fork := Nat.le_trans (by decide) gloas
      have deneb : Fork.dencun ≤ fork := Nat.le_trans (by decide) gloas
      exact ⟨rfl, by decide, by simp [activeFields, SszFields.descs, electra, deneb]⟩)
    ⟨by
      by_cases deneb : Fork.dencun ≤ fork <;> by_cases electra : Fork.pectra ≤ fork <;>
        simp [names, sinceNames, SszFields.descs, deneb, electra],
     by simp [names],
     names_nodup⟩
    (fun _ => rfl) (fun _ => rfl)

end NewPayloadRequest

end EthLib.Consensus
