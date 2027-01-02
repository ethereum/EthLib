module

public import EthLib.Base.Proofs.ByteOrder
public import EthLib.Base.Proofs.MapM
public import EthLib.Execution.Blocks.Requests
import EthLib.Base.Proofs.Bytes
import EthLib.Base.Proofs.CodeInjective
import EthLib.Cryptography.Proofs.Hash.Sha256

/-!
# Proofs: the requests of a block

A list of requests with no data, only its type byte, leaves the requests hash unchanged.

The parser accepts a deposit log exactly when it has 576 bytes and the ten words of the layout.

The deposit requests of a block succeed exactly when the parser accepts every deposit log.

Each deposit log then gives its request at its own place, 192 bytes each.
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

/-- Two lists with one requests hash agree on their lists with data, or SHA-256 collides. -/
theorem eq_or_collision_of_requestsHash_eq {xs ys : List ByteArray}
    -- The two lists of request lists have one requests hash.
    (h : requestsHash xs = requestsHash ys) :
    -- Case 1: they agree on their lists with data, those with more than their type byte.
    xs.filter (·.size > 1) = ys.filter (·.size > 1) ∨
      -- Case 2: the joined digests of the lists with data differ between the two sides.
      ((xs.filter (·.size > 1)).foldl (fun acc r => acc ++ Cryptography.Hash.sha256 r) .empty ≠
          (ys.filter (·.size > 1)).foldl (fun acc r => acc ++ Cryptography.Hash.sha256 r) .empty ∧
        -- The two joined digests have one SHA-256 hash, so they collide.
        Cryptography.Hash.Sha256.hash32
            ((xs.filter (·.size > 1)).foldl (fun acc r => acc ++ Cryptography.Hash.sha256 r)
              .empty) =
          Cryptography.Hash.Sha256.hash32
            ((ys.filter (·.size > 1)).foldl (fun acc r => acc ++ Cryptography.Hash.sha256 r)
              .empty)) ∨
      -- Case 3: the first side holds a list `a` with data, and the second a list `b` with data.
      ∃ a ∈ xs.filter (·.size > 1), ∃ b ∈ ys.filter (·.size > 1),
        -- The two lists differ and have one SHA-256 digest, so they collide.
        a ≠ b ∧ Cryptography.Hash.sha256 a = Cryptography.Hash.sha256 b := by
  -- Distinct joined digests with one hash are the outer collision.
  by_cases hj : (xs.filter (·.size > 1)).foldl (fun acc r => acc ++ Cryptography.Hash.sha256 r)
      .empty =
    (ys.filter (·.size > 1)).foldl (fun acc r => acc ++ Cryptography.Hash.sha256 r) .empty
  case neg => exact .inr (.inl ⟨hj, h⟩)
  -- Every digest has 32 bytes, so equal joins have equal lists of digests.
  have hmap := map_eq_of_foldl_append_eq (by decide : 0 < 32)
    (fun r => Cryptography.Hash.Sha256.hash_size r) hj
  by_cases hc : ∃ a ∈ xs.filter (·.size > 1), ∃ b ∈ ys.filter (·.size > 1),
      a ≠ b ∧ Cryptography.Hash.sha256 a = Cryptography.Hash.sha256 b
  case pos => exact .inr (.inr hc)
  left
  -- With no inner collision, the digest is injective on the members of the two lists.
  have hinj : ∀ a ∈ xs.filter (·.size > 1), ∀ b ∈ ys.filter (·.size > 1),
      Cryptography.Hash.sha256 a = Cryptography.Hash.sha256 b → a = b := fun a ha b hb e =>
    Classical.byContradiction fun hne => hc ⟨a, ha, b, hb, hne, e⟩
  generalize xs.filter (·.size > 1) = X at hmap hinj ⊢
  generalize ys.filter (·.size > 1) = Y at hmap hinj ⊢
  induction X generalizing Y with
  | nil =>
    cases Y with
    | nil => rfl
    | cons => simp at hmap
  | cons a X ih =>
    cases Y with
    | nil => simp at hmap
    | cons b Y =>
      simp only [List.map_cons, List.cons.injEq] at hmap
      rw [hinj a (by simp) b (by simp) hmap.1,
        ih Y hmap.2 fun x hx y hy => hinj x (by simp [hx]) y (by simp [hy])]

/-- SHA-256 collides on the joined digests of two lists, or on a list from each side. -/
def RequestHashCollision (xs ys : List ByteArray) : Prop :=
  let joined := fun requests : List ByteArray =>
    requests.foldl (fun acc r => acc ++ Cryptography.Hash.sha256 r) ByteArray.empty
  -- The joined digests differ but have one hash.
  (joined xs ≠ joined ys ∧
    Cryptography.Hash.Sha256.hash32 (joined xs) = Cryptography.Hash.Sha256.hash32 (joined ys)) ∨
  -- Or a list of each side differs from the other but has the same digest.
  ∃ a ∈ xs, ∃ b ∈ ys, a ≠ b ∧ Cryptography.Hash.sha256 a = Cryptography.Hash.sha256 b

/-- Lists that all carry data and have one requests hash are equal, or SHA-256 collides. -/
theorem eq_or_requestHashCollision_of_requestsHash_eq {xs ys : List ByteArray}
    -- Every list on either side has more than its type byte.
    (hx : ∀ r ∈ xs, r.size > 1) (hy : ∀ r ∈ ys, r.size > 1)
    -- The two sides have one requests hash.
    (h : requestsHash xs = requestsHash ys) :
    xs = ys ∨ RequestHashCollision xs ys := by
  have cases := eq_or_collision_of_requestsHash_eq h
  rw [List.filter_eq_self.mpr fun r mem => by simpa using hx r mem,
    List.filter_eq_self.mpr fun r mem => by simpa using hy r mem] at cases
  exact cases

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
    -- The parser turns the log into the request exactly when the three facts below hold.
    depositRequestOfEvent data = .ok request ↔
      -- The log has the length of a deposit event, 576 bytes.
      data.size = DEPOSIT_EVENT_LENGTH ∧
      -- Each of the five head words gives a field its offset, and the field starts with its size.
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
  rw [byteArray_size_foldl_append, hsizes, ← mapM_ok_length hrequests, List.map_const']
  simp [Nat.mul_comm]

/-- When the deposit requests of a block succeed, the i-th deposit log gives their i-th 192 bytes.

The requests follow the order of the logs, as [EIP-6110, Block validity][eip-6110] requires.

[eip-6110]: https://eips.ethereum.org/EIPS/eip-6110#block-validity -/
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
  have hextract := byteArray_extract_foldl_append hsizes ByteArray.empty i hi'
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
