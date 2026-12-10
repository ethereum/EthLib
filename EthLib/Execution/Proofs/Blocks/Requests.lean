module

public import EthLib.Base.Proofs.ByteOrder
public import EthLib.Base.Proofs.MapM
public import EthLib.Execution.Blocks.Requests
import EthLib.Base.Proofs.Bytes
import EthLib.Base.Proofs.CodeInjective

/-!
# Proofs: the requests of a block

A list of requests with no data, only its type byte, leaves the requests hash unchanged.

The parser accepts a deposit log exactly when it has 576 bytes and the ten words of the layout.

The deposit requests of a block succeed exactly when the parser accepts every deposit log.
-/

@[expose] public section

namespace EthLib.Execution.Blocks

open EthLib.Base

/-- Two errors with one code come from one constructor. -/
theorem DepositError.code_injective (e₁ e₂ : DepositError) (h : e₁.code = e₂.code) :
    e₁.ctorIdx = e₂.ctorIdx := by
  code_injective DepositError.code

/-! ## The requests hash -/

/-- A list with no data, only its type byte, does not enter the requests hash. -/
theorem requestsHash_cons_of_size_le {r : ByteArray} (h : r.size ≤ 1) (requests : List ByteArray) :
    requestsHash (r :: requests) = requestsHash requests := by
  simp [requestsHash, Nat.not_lt.mpr h]

/-- Dropping the lists with no data leaves the requests hash unchanged. -/
theorem requestsHash_filter (requests : List ByteArray) :
    requestsHash (requests.filter (·.size > 1)) = requestsHash requests := by
  simp [requestsHash, List.filter_filter]

/-! ## Deposit logs -/

/-- The data of a deposit log, in the layout of the Solidity ABI.

The head gives the offset of each field.

Each field follows its 32-byte size, padded with zeros to a multiple of 32 bytes. -/
def depositEvent (pubkey : Vector UInt8 48) (credentials : Bytes32) (amount : Bytes8)
    (signature : Vector UInt8 96) (index : Bytes8) : List UInt8 :=
  (ByteOrder.toBE 32 160).toList ++ (ByteOrder.toBE 32 256).toList
    ++ (ByteOrder.toBE 32 320).toList ++ (ByteOrder.toBE 32 384).toList
    ++ (ByteOrder.toBE 32 512).toList
    ++ (ByteOrder.toBE 32 48).toList ++ pubkey.toList ++ List.replicate 16 0
    ++ (ByteOrder.toBE 32 32).toList ++ credentials.toList
    ++ (ByteOrder.toBE 32 8).toList ++ amount.toList ++ List.replicate 24 0
    ++ (ByteOrder.toBE 32 96).toList ++ signature.toList
    ++ (ByteOrder.toBE 32 8).toList ++ index.toList ++ List.replicate 24 0

/-- A deposit log in the layout of the Solidity ABI gives its five fields, one after the other. -/
theorem depositRequestOfEvent_depositEvent (pubkey : Vector UInt8 48) (credentials : Bytes32)
    (amount : Bytes8) (signature : Vector UInt8 96) (index : Bytes8) :
    depositRequestOfEvent ⟨(depositEvent pubkey credentials amount signature index).toArray⟩ =
      .ok ⟨(pubkey.toList ++ credentials.toList ++ amount.toList ++ signature.toList
        ++ index.toList).toArray⟩ := by
  simp [depositRequestOfEvent, depositEvent, DEPOSIT_EVENT_FIELDS, DEPOSIT_EVENT_LENGTH, wordAt,
    fieldAt, List.drop_append, List.take_append, List.zipIdx,
    List.take_of_length_le, List.drop_of_length_le]
  rfl

/-- One check succeeds exactly when its condition holds. -/
private theorem check_eq_ok {ε : Type} (c : Prop) [Decidable c] (e : ε) :
    (if c then (Except.ok () : Except ε Unit) else throw e) = .ok () ↔ c := by
  split <;> simp_all [throw, throwThe, MonadExceptOf.throw]

/-- The parser accepts a log exactly when it has 576 bytes and the words of the layout. -/
theorem depositRequestOfEvent_eq_ok_iff (data request : ByteArray) :
    depositRequestOfEvent data = .ok request ↔
      data.size = DEPOSIT_EVENT_LENGTH ∧
      -- The parser checks ten words of the layout: five offsets in the head and five sizes.
      --
      -- The head gives each field its offset, and each field starts with its size.
      (∀ p ∈ DEPOSIT_EVENT_FIELDS.zipIdx,
        wordAt data.data.toList (32 * p.2) = p.1.1 ∧ wordAt data.data.toList p.1.1 = p.1.2) ∧
      -- The request is then the five fields, one after the other.
      request = ⟨(DEPOSIT_EVENT_FIELDS.flatMap fun (offset, size) =>
        fieldAt data.data.toList offset size).toArray⟩ := by
  have hsize : data.data.toList.length = data.size := rfl
  unfold depositRequestOfEvent
  dsimp only
  rw [hsize]
  by_cases hlen : data.size = DEPOSIT_EVENT_LENGTH
  · simp only [hlen, ne_eq, not_true_eq_false, ↓reduceIte, true_and, bind_unit_ok_iff,
      forM_ok_iff, check_eq_ok, pure, Except.pure, Except.ok.injEq]
    constructor
    · rintro ⟨h1, h2, rfl⟩
      exact ⟨fun p hp => ⟨h1 p hp, h2 p hp⟩, rfl⟩
    · rintro ⟨h, rfl⟩
      exact ⟨fun p hp => (h p hp).1, fun p hp => (h p hp).2, rfl⟩
  · simp [hlen, throw, throwThe, MonadExceptOf.throw, bind, Except.bind]

/-- An accepted deposit log gives a request of 192 bytes: 48, 32, 8, 96 and 8 bytes of fields. -/
theorem size_of_depositRequestOfEvent {data request : ByteArray}
    (h : depositRequestOfEvent data = .ok request) : request.size = 192 := by
  obtain ⟨hlen, -, rfl⟩ := (depositRequestOfEvent_eq_ok_iff data request).mp h
  have hbytes : data.data.toList.length = 576 := hlen
  simp [ByteArray.size, DEPOSIT_EVENT_FIELDS, fieldAt, hbytes]

/-- Joining byte strings onto a start adds up their sizes. -/
private theorem size_foldl_append (requests : List ByteArray) (start : ByteArray) :
    (requests.foldl (· ++ ·) start).size = start.size + (requests.map (·.size)).sum := by
  induction requests generalizing start with
  | nil => simp
  | cons r rest ih =>
    simp only [List.foldl_cons, ih, ByteArray.size_append, List.map_cons, List.sum_cons]
    omega

/-- The deposit requests of a block succeed exactly when the parser accepts every deposit log. -/
theorem depositRequests_isOk_iff (depositContract : Address) (logs : List Log) :
    (∃ data, depositRequests depositContract logs = .ok data) ↔
      ∀ log ∈ logs, isDepositLog depositContract log = true →
        ∃ request, depositRequestOfEvent log.data = .ok request := by
  unfold depositRequests
  constructor
  · rintro ⟨data, h⟩ log hlog hdeposit
    obtain ⟨requests, hrequests, -⟩ := bind_ok_iff.mp h
    exact mapM_ok_of_mem hrequests log (List.mem_filter.mpr ⟨hlog, hdeposit⟩)
  · intro h
    obtain ⟨requests, hrequests⟩ := mapM_exists_ok (f := fun log => depositRequestOfEvent log.data)
      fun log hlog => h log (List.mem_filter.mp hlog).1 (List.mem_filter.mp hlog).2
    exact ⟨_, by simp only [hrequests, bind, Except.bind, pure, Except.pure]; rfl⟩

/-- When the deposit requests of a block succeed, they hold 192 bytes for each deposit log. -/
theorem size_of_depositRequests {depositContract : Address} {logs : List Log} {data : ByteArray}
    (h : depositRequests depositContract logs = .ok data) :
    data.size = 192 * (logs.filter (isDepositLog depositContract)).length := by
  unfold depositRequests at h
  obtain ⟨requests, hrequests, h⟩ := bind_ok_iff.mp h
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  -- Each request has 192 bytes, and there is one request for each deposit log.
  have hsizes : requests.map (·.size) = requests.map fun _ => 192 := by
    apply List.map_congr_left
    intro r hr
    obtain ⟨log, -, hlog⟩ := mapM_ok_mem hrequests r hr
    exact size_of_depositRequestOfEvent hlog
  rw [size_foldl_append, hsizes, ← mapM_ok_length hrequests, List.map_const']
  simp [Nat.mul_comm]

/-- A slice at a fixed-width record's offset in the append fold gives that record. -/
private theorem extract_foldl_append_getElem {requests : List ByteArray} {width : Nat}
    (hsizes : ∀ request ∈ requests, request.size = width) (start : ByteArray)
    (i : Nat) (hi : i < requests.length) :
    (requests.foldl (· ++ ·) start).extract
      (start.size + width * i) (start.size + width * (i + 1)) = requests[i] := by
  induction requests generalizing start i with
  | nil => exact (Nat.not_lt_zero i hi).elim
  | cons request rest ih =>
    have hsize := hsizes request List.mem_cons_self
    rw [List.foldl_cons]
    cases i with
    | zero =>
      -- Split the join into the bytes before the record, the record itself, and the tail.
      have hfold : rest.foldl (· ++ ·) (start ++ request) =
          (start ++ request) ++ rest.foldl (· ++ ·) .empty := by
        simpa only [ByteArray.append_empty] using
          (List.foldl_hom ((start ++ request) ++ ·) (g₁ := (· ++ ·)) (g₂ := (· ++ ·))
            (l := rest) (init := ByteArray.empty) fun _ _ => ByteArray.append_assoc)
      rw [hfold, ByteArray.append_assoc]
      simpa only [Nat.mul_zero, Nat.add_zero, Nat.zero_add, Nat.mul_one, List.getElem_cons_zero,
        hsize] using byteArray_extract_append_append_size start request
          (rest.foldl (· ++ ·) .empty)
    | succ i =>
      -- Advancing past the head adds one record's width to the accumulated byte offset.
      have hshift (j : Nat) :
          (start ++ request).size + width * j = start.size + width * (j + 1) := by
        rw [ByteArray.size_append, hsize, Nat.mul_succ]
        omega
      simpa only [hshift, List.getElem_cons_succ] using
        ih (fun r hr => hsizes r (List.mem_cons_of_mem _ hr)) (start ++ request) i
          (Nat.lt_of_succ_lt_succ hi)

/-- When deposit collection succeeds, each matching log gives 192 bytes at its filtered position.

See EIP-6110, Block validity. -/
theorem depositRequestOfEvent_eq_extract_of_depositRequests
    {depositContract : Address} {logs : List Log} {data : ByteArray} {i : Nat} {log : Log}
    (h : depositRequests depositContract logs = .ok data)
    (hlog : (logs.filter (isDepositLog depositContract))[i]? = some log) :
    depositRequestOfEvent log.data = .ok (data.extract (192 * i) (192 * (i + 1))) := by
  unfold depositRequests at h
  obtain ⟨requests, hrequests, h⟩ := bind_ok_iff.mp h
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hlog
  have hrequest := mapM_ok_getElem hrequests i hi
  have hsizes : ∀ request ∈ requests, request.size = 192 := by
    intro request hmem
    obtain ⟨log, -, hparsed⟩ := mapM_ok_mem hrequests request hmem
    exact size_of_depositRequestOfEvent hparsed
  have hi' : i < requests.length := by simpa only [mapM_ok_length hrequests] using hi
  have hextract := extract_foldl_append_getElem hsizes ByteArray.empty i hi'
  simp only [ByteArray.size_empty, Nat.zero_add] at hextract
  rw [hextract]
  exact hrequest

/-- A log that is not a deposit adds nothing to the deposit requests, wherever it stands. -/
theorem depositRequests_of_not_isDepositLog (depositContract : Address) (before after : List Log)
    {log : Log} (h : isDepositLog depositContract log = false) :
    depositRequests depositContract (before ++ log :: after) =
      depositRequests depositContract (before ++ after) := by
  simp [depositRequests, h]

/-- A log whose first topic is not the deposit event adds no request, wherever it comes from.

The deposit contract can emit other events, such as a transfer, and their logs are not deposits. -/
theorem depositRequests_of_topic_ne (depositContract : Address) (before after : List Log)
    {log : Log} (h : log.topics.head? ≠ some DEPOSIT_EVENT_SIGNATURE_HASH) :
    depositRequests depositContract (before ++ log :: after) =
      depositRequests depositContract (before ++ after) :=
  depositRequests_of_not_isDepositLog depositContract before after (by simp [isDepositLog, h])

/-- A log from another address than the deposit contract adds no deposit request. -/
theorem depositRequests_of_address_ne (depositContract : Address) (before after : List Log)
    {log : Log} (h : log.address ≠ depositContract) :
    depositRequests depositContract (before ++ log :: after) =
      depositRequests depositContract (before ++ after) :=
  depositRequests_of_not_isDepositLog depositContract before after (by simp [isDepositLog, h])

end EthLib.Execution.Blocks
