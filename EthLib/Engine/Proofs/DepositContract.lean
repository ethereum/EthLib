module

public import EthLib.Consensus.Proofs.Containers.Requests
public import EthLib.Consensus.Proofs.DepositContract.Deposit
public import EthLib.Consensus.Proofs.Transition.RegisteredDeposits
public import EthLib.Execution.Proofs.Blocks.Requests
public import EthLib.Serialization.Proofs.Ssz.Codec.Table
public import EthLib.Serialization.Proofs.Ssz.Typed.Collections

/-!
# Proofs: the log of the deposit contract

The execution layer reads the log of a deposit that succeeds as the request of its arguments.

Across a run of deposits, execution request bytes recover every call and decode to consensus.
-/

@[expose] public section

namespace EthLib.Engine

open Base Consensus Execution.Blocks Serialization.Ssz

/-- The log of a deposit that succeeds gives the request of its arguments, amount and index. -/
theorem depositRequestOfEvent_of_deposit_eq_ok {contract next : DepositContract}
    {call : DepositCall} {event : DepositEvent}
    -- The deposit succeeds, with the event `event`.
    (deposited : contract.deposit call = .ok (next, event)) :
    -- The log of the event, in the layout of the Solidity ABI, reads as a deposit request.
    Execution.Blocks.depositRequestOfEvent ⟨(Execution.Blocks.depositEvent event.pubkey
        event.withdrawalCredentials event.amount event.signature event.index).toArray⟩ =
      -- It holds the arguments of the call, the amount in Gwei, and the count before the deposit.
      .ok ⟨(call.pubkey ++ call.withdrawalCredentials ++
        (ByteOrder.toLE 8 (call.value / GWEI_TO_WEI)).toList ++ call.signature ++
        (ByteOrder.toLE 8 contract.depositCount).toList).toArray⟩ := by
  obtain ⟨data, pubkey, credentials, signature, value, -, -, -, -, rfl⟩ :=
    DepositContract.exists_of_deposit_eq_ok deposited
  have amount : call.value / GWEI_TO_WEI = data.amount.toNat := by
    rw [value]; exact Nat.mul_div_cancel _ (by decide)
  rw [Execution.Blocks.depositRequestOfEvent_depositEvent, pubkey, credentials, signature, amount]

/-- ABI-encoded log data bytes of a deposit event. -/
def depositEventBytes (event : DepositEvent) : ByteArray :=
  ⟨(depositEvent event.pubkey event.withdrawalCredentials event.amount event.signature
    event.index).toArray⟩

/-- A deposit call and its zero-based deposit index recovered from a 192-byte request record. -/
structure RecoveredDeposit where
  /-- The deposit call reconstructed from the SSZ request fields and hash tree root. -/
  call : DepositCall
  /-- The deposit index stored in the SSZ request. -/
  index : Nat

/-- Recover a deposit call and its index from a single 192-byte SSZ deposit request record. -/
def recoverDepositCall (part : ByteArray) : Except Err RecoveredDeposit := do
  let req ← SszType.deserialize DepositRequest part
  let root ← SszType.hashTreeRoot req.depositData
  let call : DepositCall :=
    { pubkey := req.pubkey.bytes.toList
      withdrawalCredentials := req.withdrawalCredentials.toList
      signature := req.signature.toList
      depositDataRoot := root
      value := req.amount.toNat * GWEI_TO_WEI }
  return { call, index := req.index.toNat }

/-- Record a deposit call while appending its emitted event to the log trace. -/
def depositStepWithEvent (state : DepositContract × List DepositEvent) (call : DepositCall) :
    Except DepositContractError (DepositContract × List DepositEvent) :=
  (fun out => (out.1, state.2 ++ [out.2])) <$> state.1.deposit call

/-- Canonical 192-byte SSZ encoding of a single deposit request. -/
private def requestRecordBytes (req : DepositRequest) : ByteArray :=
  ⟨(req.pubkey.bytes.toList ++ req.withdrawalCredentials.toList ++
      (ByteOrder.toLE 8 req.amount.toNat).toList ++ req.signature.toList ++
      (ByteOrder.toLE 8 req.index.toNat).toList).toArray⟩

/-- Serializing a deposit request yields its 192-byte concatenated field encoding. -/
private theorem serialize_depositRequest (req : DepositRequest) :
    SszType.serialize req = .ok (requestRecordBytes req) := by
  unfold requestRecordBytes
  let parts : List ByteArray :=
    [⟨req.pubkey.bytes.toArray⟩, ⟨req.withdrawalCredentials.toArray⟩,
      uintBytes 8 req.amount.toNat, ⟨req.signature.toArray⟩, uintBytes 8 req.index.toNat]
  change assemble (parts.map fun _ => true) parts = _
  rw [assemble_inline_eq]
  have width : (concatParts parts).size = 192 := by
    have widthOf {n} (v : Vector UInt8 n) : ByteArray.size ⟨v.toArray⟩ = n := v.size_toArray
    simp only [parts, concatParts, ByteArray.size_append, uintBytes_size, widthOf,
      ByteArray.size_empty]
  rw [width, ite_eq_right (by change ¬ 192 ≥ 2 ^ 32; omega)]
  apply congrArg
  apply ByteArray.ext
  simp [parts, concatParts, uintBytes, List.append_assoc, Vector.toList]

/-- Concatenated 192-byte request payload of a list of deposit requests. -/
private def requestsPayload (reqs : List DepositRequest) : ByteArray :=
  concatParts (reqs.map requestRecordBytes)

/-- The concatenated request payload has 192 bytes per request. -/
private theorem size_requestsPayload (reqs : List DepositRequest) :
    (requestsPayload reqs).size = 192 * reqs.length := by
  induction reqs with
  | nil => rfl
  | cons r rs ih =>
    have single : (requestRecordBytes r).size = 192 := by
      simp [requestRecordBytes, ByteArray.size]
    change (requestRecordBytes r ++ requestsPayload rs).size = _
    rw [ByteArray.size_append, single, ih, List.length_cons, Nat.mul_succ, Nat.add_comm]

/-- Serializing every request in a list maps each request to its 192-byte record. -/
private theorem serializeEach_depositRequest (reqs : List DepositRequest) :
    serializeEach (SszType.desc DepositRequest) (reqs.map SszType.toValue) =
      .ok (reqs.map requestRecordBytes) := by
  induction reqs with
  | nil => exact serializeEach_nil _
  | cons r rs ih =>
    rw [List.map_cons, List.map_cons, serializeEach_cons, ← SszType.serialize_eq,
      serialize_depositRequest, ih]
    rfl

/-- Serializing a typed `DepositRequests` list yields its concatenated payload when under `2^32`. -/
private theorem serialize_depositRequests {preset : Preset} {fork : Fork}
    (list : DepositRequests preset fork) :
    SszType.serialize list =
      if (requestsPayload list.data.toList).size ≥ 2 ^ 32 then
        .error (.offsetOverflow (requestsPayload list.data.toList).size)
      else .ok (requestsPayload list.data.toList) := by
  change SszType.encodeFixedElements list.data = _
  rw [encodeFixedElements_eq (by rfl)]
  simp only [serializeSequence, serializeEach_depositRequest, bind, Except.bind]
  exact assemble_inline_eq _

/-- Exact SSZ deserialization characterization for a concatenated deposit request payload. -/
private theorem deserialize_requestsPayload_iff
    -- Take any preset, fork, and list of deposit requests.
    (preset : Preset) (fork : Fork) (reqs : List DepositRequest) :
    -- Deserialization succeeds iff total bytes fit `2^32` and pre-Glamsterdam count fits the cap.
    ((∃ list : DepositRequests preset fork,
        SszType.deserialize (DepositRequests preset fork) (requestsPayload reqs) = .ok list) ↔
      192 * reqs.length < 2 ^ 32 ∧
        (fork < .glamsterdam → reqs.length ≤ preset.MAX_DEPOSIT_REQUESTS_PER_PAYLOAD.toNat)) ∧
    -- Every decoded list holds the original requests in order.
    ∀ list : DepositRequests preset fork,
      SszType.deserialize (DepositRequests preset fork) (requestsPayload reqs) = .ok list →
      list.data.toList = reqs := by
  have iff (list : DepositRequests preset fork) :
      SszType.deserialize (DepositRequests preset fork) (requestsPayload reqs) = .ok list ↔
        SszType.serialize list = .ok (requestsPayload reqs) :=
    ⟨SszType.serialize_deserialize, SszType.deserialize_serialize⟩
  have make (small : 192 * reqs.length < 2 ^ 32)
      (cap : fork < .glamsterdam → reqs.length ≤ preset.MAX_DEPOSIT_REQUESTS_PER_PAYLOAD.toNat) :
      ∃ list : DepositRequests preset fork,
        SszType.deserialize (DepositRequests preset fork) (requestsPayload reqs) = .ok list ∧
        list.data.toList = reqs := by
    let list : DepositRequests preset fork :=
      ⟨reqs.toArray, withinBound_forkLimit_none (by simpa using cap)⟩
    have data : list.data.toList = reqs := List.toList_toArray
    refine ⟨list, (iff list).mpr ?_, data⟩
    rw [serialize_depositRequests, data,
      ite_eq_right (by rw [size_requestsPayload]; exact Nat.not_le_of_lt small)]
  have need (list : DepositRequests preset fork)
      (h : SszType.deserialize (DepositRequests preset fork) (requestsPayload reqs) = .ok list) :
      192 * reqs.length < 2 ^ 32 ∧
        (fork < .glamsterdam → reqs.length ≤ preset.MAX_DEPOSIT_REQUESTS_PER_PAYLOAD.toNat) := by
    have out := (iff list).mp h
    rw [serialize_depositRequests] at out
    split at out
    · contradiction
    · rename_i fits
      have eq := Except.ok.inj out
      rw [eq, size_requestsPayload] at fits
      have sizes := congrArg ByteArray.size eq
      rw [size_requestsPayload, size_requestsPayload, Array.length_toList] at sizes
      have len : reqs.length = list.data.size := by omega
      exact ⟨Nat.lt_of_not_ge fits, fun before => len ▸ list.size_le before⟩
  refine ⟨⟨fun ⟨list, h⟩ => need list h, ?_⟩, ?_⟩
  · rintro ⟨small, cap⟩
    obtain ⟨list, h, _⟩ := make small cap
    exact ⟨list, h⟩
  · intro list h
    obtain ⟨small, cap⟩ := need list h
    obtain ⟨list', h', data⟩ := make small cap
    have eq := Except.ok.inj (h.symm.trans h')
    exact eq.symm ▸ data

/-- One successful deposit yields its matching consensus request, root, leaf push, and log bytes. -/
private theorem depositRequest_of_deposit_step {contract next : DepositContract}
    {call : DepositCall} {event : DepositEvent}
    -- The deposit call succeeds with next contract state and event.
    (deposited : contract.deposit call = .ok (next, event)) :
    -- There is a matching consensus request with the call's data, root, index, and ABI bytes.
    ∃ req : DepositRequest, call.Carries req.depositData ∧
      SszType.hashTreeRoot req.depositData = .ok call.depositDataRoot ∧
      req.index.toNat = contract.depositCount ∧ next.depositCount = contract.depositCount + 1 ∧
      contract.pushLeaf call.depositDataRoot = .ok next ∧
      depositRequestOfEvent (depositEventBytes event) = .ok (requestRecordBytes req) := by
  obtain ⟨data, pk, wc, sig, value, _, root, pushed, count, _⟩ :=
    DepositContract.exists_of_deposit_eq_ok deposited
  have below := (DepositContract.depositCount_of_pushLeaf_eq_ok pushed).1
  have fits : contract.depositCount < 2 ^ 64 :=
    Nat.lt_trans below (show 2 ^ 32 - 1 < 2 ^ 64 by omega)
  let req : DepositRequest :=
    { pubkey := data.pubkey
      withdrawalCredentials := data.withdrawalCredentials
      amount := data.amount
      signature := data.signature
      index := UInt64.ofNat contract.depositCount }
  have index : req.index.toNat = contract.depositCount := by
    change (UInt64.ofNat contract.depositCount).toNat = _
    exact UInt64.toNat_ofNat_of_lt' fits
  refine ⟨req, ⟨pk, wc, sig, value⟩, root, index, count, pushed, ?_⟩
  have amount : call.value / GWEI_TO_WEI = data.amount.toNat := by
    rw [value]
    exact Nat.mul_div_cancel _ (Nat.pow_pos (Nat.succ_pos 9))
  unfold depositEventBytes requestRecordBytes
  rw [depositRequestOfEvent_of_deposit_eq_ok deposited, index, pk, wc, sig, amount]

/-- Slicing a concatenated request payload into 192-byte chunks recovers every record in order. -/
private theorem extract_chunks_requestsPayload (reqs : List DepositRequest) :
    (List.range ((requestsPayload reqs).size / 192)).map
      (fun i => (requestsPayload reqs).extract (i * 192) ((i + 1) * 192)) =
      reqs.map requestRecordBytes := by
  have span : (requestsPayload reqs).size / 192 = (reqs.map requestRecordBytes).length := by
    rw [size_requestsPayload, List.length_map, Nat.mul_comm,
      Nat.mul_div_cancel _ (Nat.succ_pos 191)]
  rw [span]
  apply map_extract_concatParts
  intro part hp
  obtain ⟨r, _, rfl⟩ := List.mem_map.mp hp
  exact SszType.serialize_size (by rfl) (serialize_depositRequest r)

/-- Recovering a single 192-byte record returns the original deposit call and its index. -/
private theorem recoverDepositCall_requestRecordBytes {call : DepositCall} {req : DepositRequest}
    {index : Nat} (fields : call.Carries req.depositData)
    (root : SszType.hashTreeRoot req.depositData = .ok call.depositDataRoot)
    (indexEq : req.index.toNat = index) :
    recoverDepositCall (requestRecordBytes req) = .ok { call, index } := by
  rcases call with ⟨pk, wc, sig, node, value⟩
  obtain ⟨rfl, rfl, rfl, rfl⟩ := fields
  unfold recoverDepositCall
  simp only [SszType.deserialize_serialize (serialize_depositRequest req), bind, Except.bind,
    root, indexEq]
  rfl

/-- Folding `ByteArray.append` from a prefix agrees with appending `concatParts`. -/
private theorem foldl_append_eq_concatParts (parts : List ByteArray) (pre : ByteArray) :
    parts.foldl (· ++ ·) pre = pre ++ concatParts parts := by
  induction parts generalizing pre with
  | nil => exact ByteArray.append_empty.symm
  | cons x xs ih =>
    rw [List.foldl_cons, ih, ByteArray.append_assoc, concatParts]

/-- Execution's `depositRequests` yields `requestsPayload` when selected logs match the events. -/
private theorem depositRequests_eq_requestsPayload {addr : Address} {logs : List Log}
    {events : List DepositEvent} {reqs : List DepositRequest}
    (data : (logs.filter (isDepositLog addr)).map (·.data) = events.map depositEventBytes)
    (parsed : (events.map depositEventBytes).mapM depositRequestOfEvent =
      .ok (reqs.map requestRecordBytes)) :
    depositRequests addr logs = .ok (requestsPayload reqs) := by
  have traverse (xs : List Log) :
      xs.mapM (fun log => depositRequestOfEvent log.data) =
        (xs.map (·.data)).mapM depositRequestOfEvent := by
    induction xs with
    | nil => rfl
    | cons x xs ih => rw [List.map_cons, List.mapM_cons, List.mapM_cons, ih]
  unfold depositRequests
  rw [traverse, data, parsed]
  change Except.ok ((reqs.map requestRecordBytes).foldl (· ++ ·) ByteArray.empty) = _
  rw [foldl_append_eq_concatParts, ByteArray.empty_append]
  rfl

/-- A successful deposit run yields matching events, consensus requests, and recovery facts. -/
private theorem trace_of_foldlM_deposit {contract last : DepositContract} {calls : List DepositCall}
    -- The deposit run succeeds from `contract` to `last`.
    (run : calls.foldlM (fun s a => Prod.fst <$> s.deposit a) contract = .ok last) :
    -- There exist emitted events and matching consensus requests.
    ∃ (events : List DepositEvent) (reqs : List DepositRequest),
      -- Event-collecting replay appends `events` to any prefix.
      (∀ pre, calls.foldlM depositStepWithEvent (contract, pre) = .ok (last, pre ++ events)) ∧
      -- The deposit count advances by the number of calls.
      last.depositCount = contract.depositCount + calls.length ∧
      -- Each request carries its call's data and zero-based deposit index.
      List.Forall₂ (fun pair (req : DepositRequest) =>
        pair.1.Carries req.depositData ∧ req.index.toNat = pair.2)
        (calls.zipIdx contract.depositCount) reqs ∧
      -- Request hash tree roots match the deposit data roots of the calls.
      reqs.mapM (fun req => SszType.hashTreeRoot req.depositData) =
        .ok (calls.map (·.depositDataRoot)) ∧
      -- Pushing those roots into `contract` rebuilds `last`.
      (calls.map (·.depositDataRoot)).foldlM DepositContract.pushLeaf contract = .ok last ∧
      -- Recovering each 192-byte record returns the calls and indices in order.
      (reqs.map requestRecordBytes).mapM recoverDepositCall =
        .ok ((calls.zipIdx contract.depositCount).map fun pair =>
          ({ call := pair.1, index := pair.2 } : RecoveredDeposit)) ∧
      -- Parsing the emitted ABI event bytes produces the 192-byte records.
      (events.map depositEventBytes).mapM depositRequestOfEvent =
        .ok (reqs.map requestRecordBytes) := by
  induction calls generalizing contract with
  | nil =>
    cases run
    exact ⟨[], [], fun pre => by rw [List.append_nil]; rfl, rfl, .nil, rfl, rfl, rfl, rfl⟩
  | cons call rest ih =>
    rw [List.foldlM_cons] at run
    cases first : contract.deposit call with
    | error err => simp [first, Functor.map, Except.map, bind, Except.bind] at run
    | ok out =>
      obtain ⟨next, event⟩ := out
      rw [first] at run
      change rest.foldlM _ next = _ at run
      obtain ⟨events, reqs, em, count, matchAll, roots, push, back, bytes⟩ := ih run
      obtain ⟨req, fields, root, index, inc, inserted, read⟩ := depositRequest_of_deposit_step first
      refine ⟨event :: events, req :: reqs, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro pre
        rw [List.foldlM_cons, show depositStepWithEvent (contract, pre) call =
            .ok (next, pre ++ [event]) by
          unfold depositStepWithEvent
          rw [first]
          rfl]
        exact (em (pre ++ [event])).trans (by rw [List.append_assoc]; rfl)
      · rw [count, inc, List.length_cons]
        omega
      · rw [List.zipIdx_cons, ← inc]
        exact .cons ⟨fields, index⟩ matchAll
      · rw [List.map_cons, List.mapM_cons, root, roots]
        rfl
      · rw [List.map_cons, List.foldlM_cons, inserted]
        exact push
      · rw [List.map_cons, List.mapM_cons, recoverDepositCall_requestRecordBytes fields root index,
          back, List.zipIdx_cons, ← inc, List.map_cons]
        rfl
      · rw [List.map_cons, List.map_cons, List.mapM_cons, read, bytes]
        rfl

/-- Execution request bytes from a deposit run recover every call and decode to consensus. -/
theorem depositRequests_of_foldlM_deposit
    -- Take any starting and ending deposit contract states and sequence of deposit calls.
    {contract last : DepositContract} {calls : List DepositCall}
    -- The deposit run succeeds from `contract` to `last`.
    (run : calls.foldlM (fun s a => Prod.fst <$> s.deposit a) contract = .ok last) :
    -- There exist emitted events and matching consensus requests.
    ∃ (events : List DepositEvent) (reqs : List DepositRequest),
      -- Replaying the run with event collection emits `events` and ends at `last`.
      calls.foldlM depositStepWithEvent (contract, []) = .ok (last, events) ∧
      -- The deposit count advances by the number of calls.
      last.depositCount = contract.depositCount + calls.length ∧
      -- Each request carries its call's fields and its zero-based deposit index.
      List.Forall₂ (fun pair (req : DepositRequest) =>
        pair.1.Carries req.depositData ∧ req.index.toNat = pair.2)
        (calls.zipIdx contract.depositCount) reqs ∧
      -- The hash tree roots of the requests are the deposit data roots of the calls.
      reqs.mapM (fun req => SszType.hashTreeRoot req.depositData) =
        .ok (calls.map (·.depositDataRoot)) ∧
      -- Pushing those roots into `contract` rebuilds `last`.
      (calls.map (·.depositDataRoot)).foldlM DepositContract.pushLeaf contract = .ok last ∧
      -- For any log stream whose selected deposit logs carry `events` in ABI form.
      ∀ (addr : Address) (logs : List Log),
        (logs.filter (isDepositLog addr)).map (·.data) = events.map depositEventBytes →
        ∃ bytes,
          -- Execution's request parser succeeds with 192 bytes per call.
          depositRequests addr logs = .ok bytes ∧
          bytes.size = 192 * calls.length ∧
          -- Slicing by 192 bytes recovers every call and its deposit index in order.
          ((List.range (bytes.size / 192)).map (fun i =>
            bytes.extract (i * 192) ((i + 1) * 192))).mapM recoverDepositCall =
            .ok ((calls.zipIdx contract.depositCount).map fun pair =>
              ({ call := pair.1, index := pair.2 } : RecoveredDeposit)) ∧
          -- At every preset and fork, SSZ deserialization succeeds iff size and fork limits fit.
          ∀ (preset : Preset) (fork : Fork),
            ((∃ list, SszType.deserialize (DepositRequests preset fork) bytes = .ok list) ↔
              192 * calls.length < 2 ^ 32 ∧
                (fork < .glamsterdam →
                  calls.length ≤ preset.MAX_DEPOSIT_REQUESTS_PER_PAYLOAD.toNat)) ∧
            ∀ list, SszType.deserialize (DepositRequests preset fork) bytes = .ok list →
              list.data.toList = reqs := by
  obtain ⟨events, reqs, em, count, matchAll, roots, push, back, parsed⟩ :=
    trace_of_foldlM_deposit run
  have len : calls.length = reqs.length := by simpa using matchAll.length_eq
  refine ⟨events, reqs, em [], count, matchAll, roots, push, ?_⟩
  intro addr logs data
  refine ⟨requestsPayload reqs, depositRequests_eq_requestsPayload data parsed, ?_, ?_, ?_⟩
  · rw [len, size_requestsPayload]
  · rw [extract_chunks_requestsPayload]
    exact back
  · intro preset fork
    rw [len]
    exact deserialize_requestsPayload_iff preset fork reqs

end EthLib.Engine
