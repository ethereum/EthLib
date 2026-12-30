module

public import EthLib.Consensus.Proofs.HonestProposer
public import EthLib.Execution.Proofs.Blocks.SystemCall.BuilderFifo

/-!
# Proofs: the [builder queues][queue] return the [SSZ requests][requests] of the submissions

Each nonempty return gives one [typed row][row].

The queues start empty.

[queue]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-8282.md#system-call
[requests]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-8282.md#consensus-layer-processing
[row]: https://eips.ethereum.org/EIPS/eip-7685#requests
-/

@[expose] public section

namespace EthLib.Execution.Blocks.BuilderQueue

open Base Consensus Evm RequestQueue Serialization.Ssz

/-- The fields of a [deposit][deposit] in the original input, with the amount in gwei.

[deposit]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-8282.md#deposit-requests -/
def IsDeposit (call : Address × ByteArray) (r : BuilderDepositRequest) : Prop :=
  bytesOfVector r.pubkey.bytes = call.2.extract 0 48 ∧
  bytesOfVector r.withdrawalCredentials = call.2.extract 48 80 ∧
  r.amount.toNat = BuilderDeposits.amount call.2 ∧
  bytesOfVector r.signature = call.2.extract 88 184

/-- An [exit][exit] carries the address of the caller and the key in the input.

[exit]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-8282.md#exit-requests -/
def IsExit (call : Address × ByteArray) (r : BuilderExitRequest) : Prop :=
  r.sourceAddress = call.1 ∧ bytesOfVector r.pubkey.bytes = call.2

private theorem amount_bytes {input : ByteArray} (size : input.size = 184) :
    uintBytes 8 (BuilderDeposits.amount input) =
      ⟨(input.extract 80 88).data.reverse⟩ := by
  -- The word used to check payment ends at byte 88.
  let w := loadWord input 56 32
  have low : input.extract 80 88 = (wordBytes w).extract 24 32 := by
    rw [wordBytes_loadWord_eq_extract (s := 56) (by omega), ByteArray.extract_extract]
    rfl
  -- Its last eight bytes are the big-endian encoding of the low 64 bits.
  rw [low, wordBytes_eq_append w (show 24 + 8 = 32 from rfl),
    ByteArray.extract_append_eq_right (by simp [ByteArray.size]) (by simp [ByteArray.size])]
  rw [BuilderDeposits.amount, show (2 : Nat) ^ 64 = 256 ^ 8 from rfl,
    uintBytes, ByteOrder.toLE_mod, ByteOrder.toBE_eq_reverse_toLE]
  simp [w]

private theorem deposit_record (caller : Address) (input : ByteArray)
    (size : input.size = 184) :
    ∃ r, IsDeposit (caller, input) r ∧
      SszType.serialize r = .ok (Kind.deposit.encode caller input) := by
  let r : BuilderDepositRequest :=
    { pubkey := { bytes := readBytes input 0 48 (by omega) }
      withdrawalCredentials := readBytes input 48 32 (by omega)
      amount := UInt64.ofNat (BuilderDeposits.amount input)
      signature := readBytes input 88 96 (by omega) }
  have fields : IsDeposit (caller, input) r := by
    refine ⟨bytesOfVector_readBytes input 0 48 (by omega),
      bytesOfVector_readBytes input 48 32 (by omega), ?_,
      bytesOfVector_readBytes input 88 96 (by omega)⟩
    have bound : BuilderDeposits.amount input < 2 ^ 64 := Nat.mod_lt _ (by decide)
    exact UInt64.toNat_ofNat_of_lt' bound
  refine ⟨r, fields, ?_⟩
  clear_value r
  obtain ⟨key, credentials, amount, signature⟩ := fields
  dsimp only at key credentials amount signature
  let parts := [bytesOfVector r.pubkey.bytes, bytesOfVector r.withdrawalCredentials,
    uintBytes 8 r.amount.toNat, bytesOfVector r.signature]
  change assemble (parts.map fun _ => true) parts = _
  rw [assemble_inline_eq]
  -- Join the two fixed fields before the amount.
  have bytes : concatParts parts = Kind.deposit.encode caller input := by
    simp only [parts, concatParts, key, credentials, amount, signature, amount_bytes size,
      ByteArray.append_empty]
    rw [← ByteArray.append_assoc, ← ByteArray.extract_eq_extract_append_extract 48
      (by decide) (by decide), ← ByteArray.append_assoc]
    rfl
  rw [bytes, ite_eq_right]
  simp [Kind.encode, size, bytesPerOffset]

private theorem exit_record (caller : Address) (input : ByteArray) (size : input.size = 48) :
    ∃ r, IsExit (caller, input) r ∧ SszType.serialize r = .ok (Kind.exit.encode caller input) := by
  let r : BuilderExitRequest :=
    { sourceAddress := caller, pubkey := { bytes := readBytes input 0 48 (by omega) } }
  have key : bytesOfVector r.pubkey.bytes = input := by
    rw [show r.pubkey.bytes = readBytes input 0 48 (by omega) from rfl, bytesOfVector_readBytes]
    simpa only [size] using ByteArray.extract_zero_size (b := input)
  refine ⟨r, ⟨rfl, key⟩, ?_⟩
  -- The low 20 bytes of the caller word give back the address itself.
  have address : (wordBytes caller.toU256).extract 12 32 = bytesOfVector caller := by
    have h := congrArg Vector.toArray (toAddressMasked_toU256 caller)
    apply ByteArray.ext
    simpa only [wordBytes, ByteArray.data_extract, bytesOfVector, toAddressMasked,
      Vector.toArray_drop] using h
  have source : r.sourceAddress = caller := rfl
  clear_value r
  let parts := [bytesOfVector r.sourceAddress, bytesOfVector r.pubkey.bytes]
  change assemble (parts.map fun _ => true) parts = _
  rw [assemble_inline_eq]
  simp only [parts, concatParts, source, key, Kind.encode, requestLog, address,
    ByteArray.append_empty]
  rw [ite_eq_right]
  simp [size, bytesPerOffset]

/-- The callers and inputs returned at each drain, including drains of an empty queue. -/
def batches (limit : Nat) (waiting : List (Address × ByteArray)) :
    List QueueEvent → List (List (Address × ByteArray))
  | [] => []
  | .add caller input :: rest => batches limit (waiting ++ [(caller, input)]) rest
  | .endBlock :: rest => waiting.take limit :: batches limit (waiting.drop limit) rest

variable {α : Type} [SszType α] [LawfulSszType α] {k : Kind}
  {initial final : U256 → U256} {events : List QueueEvent} {returns : List ByteArray}

private theorem deserialize_batch
    -- Each record has a fixed SSZ width.
    {width : Nat} (fixed : (SszType.desc α).fixedSize = some width)
    -- Even a full batch fits the SSZ offset bound.
    (fits : k.contract.maxPerBlock * width < 2 ^ 32)
    -- Relate an input and its caller to the fields of a request.
    (fields : Address × ByteArray → α → Prop)
    -- Each input supplies a request whose bytes are those of the contract.
    (record : ∀ caller input, ByteArray.size input = k.contract.inputSize →
      ∃ r, fields (caller, input) r ∧ SszType.serialize r = .ok (k.encode caller input))
    -- The batch fits the cap.
    (calls : List (Address × ByteArray)) (cap : calls.length ≤ k.contract.maxPerBlock)
    -- Each input has the required size.
    (sizes : ∀ c ∈ calls, c.2.size = k.contract.inputSize) :
    -- The bytes decode to a bounded list.
    ∃ rs : LimitedProgressiveList α k.contract.maxPerBlock,
      SszType.deserialize _ ((calls.map (Function.uncurry k.encode)).foldl (· ++ ·) .empty) =
        .ok rs ∧
      -- The request at each position carries the fields of that submission.
      List.Forall₂ fields calls rs.data.toList := by
  -- Assemble one typed witness per call in the same order.
  have each : ∃ rs : List α, List.Forall₂ fields calls rs ∧
      serializeEach (SszType.desc α) (rs.map SszType.toValue) =
        .ok (calls.map (Function.uncurry k.encode)) := by
    clear cap
    induction calls with
    | nil => exact ⟨[], .nil, serializeEach_nil _⟩
    | cons c cs ih =>
      obtain ⟨r, head, wrote⟩ := record c.1 c.2 (sizes c (by simp))
      obtain ⟨rs, tail, rest⟩ := ih fun x hx => sizes x (.tail _ hx)
      refine ⟨r :: rs, .cons head tail, ?_⟩
      rw [List.map_cons, List.map_cons, serializeEach_cons, ← SszType.serialize_eq, wrote, rest]
      rfl
  obtain ⟨rs, paired, wrote⟩ := each
  have widths : ∀ part ∈ calls.map (Function.uncurry k.encode), part.size = width := by
    intro part mem
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp mem
    obtain ⟨_, _, bytes⟩ := record c.1 c.2 (sizes c hc)
    exact SszType.serialize_size fixed bytes
  have small : (concatParts (calls.map (Function.uncurry k.encode))).size < 2 ^ 32 := by
    rw [concatParts_size width _ widths, List.length_map]
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ cap) fits
  let list : LimitedProgressiveList α k.contract.maxPerBlock :=
    { data := rs.toArray, bound := by simpa [← paired.length_eq] using cap }
  refine ⟨list, SszType.deserialize_serialize ?_, by simpa [list] using paired⟩
  -- A list of fixed-width records serializes by concatenation.
  have inline : (SszType.desc α).isFixed := by simp [Desc.isFixed, fixed]
  rw [fold_parts_eq_concat, ByteArray.empty_append]
  change SszType.serialize (ProgressiveList.mk rs.toArray) = _
  simp only [SszType.serialize, SszType.encode, inline, ite_true, encodeFixedElements_eq inline,
    serializeSequence, wrote, bind, Except.bind, assembleSequence,
    assemble_inline_eq]
  exact ite_eq_right (Nat.not_le_of_lt small)

private theorem Run.decode
    -- Each record has a fixed SSZ width.
    {width : Nat} (fixed : (SszType.desc α).fixedSize = some width)
    -- Even a full batch fits the SSZ offset bound.
    (fits : k.contract.maxPerBlock * width < 2 ^ 32)
    -- Relate an input and its caller to the fields of a request.
    (fields : Address × ByteArray → α → Prop)
    -- Each input supplies a request whose bytes are those of the contract.
    (record : ∀ caller input, ByteArray.size input = k.contract.inputSize →
      ∃ r, fields (caller, input) r ∧ SszType.serialize r = .ok (k.encode caller input))
    -- The storage links the calls.
    (run : Run k initial events returns final)
    -- No earlier record is waiting.
    (empty : queuedRecords k.contract.record initial = []) :
    -- Pair each batch with the corresponding system call return.
    List.Forall₂ (fun calls data =>
      -- The SSZ list holds one typed request per call in order.
      ∃ rs : LimitedProgressiveList α k.contract.maxPerBlock,
        SszType.deserialize _ data = .ok rs ∧ List.Forall₂ fields calls rs.data.toList)
      (batches k.contract.maxPerBlock [] events) returns := by
  -- Use the FIFO theorem for the actual bytes, keeping the input sizes from the run.
  have fifo := congrArg Prod.fst run.fifo
  rw [empty] at fifo
  let paired := fun calls data =>
    ∃ rs : LimitedProgressiveList α k.contract.maxPerBlock,
      SszType.deserialize _ data = .ok rs ∧ List.Forall₂ fields calls rs.data.toList
  suffices all : ∀ waiting : List (Address × ByteArray),
      (∀ c ∈ waiting, c.2.size = k.contract.inputSize) →
      List.Forall₂ paired (batches k.contract.maxPerBlock waiting events)
        (delivery k.contract.maxPerBlock k.encode
          (waiting.map (Function.uncurry k.encode)) events).1 by
    exact (show returns = _ from fifo).symm ▸ all [] (by simp)
  clear empty fifo
  induction run with
  | nil => exact fun _ _ => .nil
  | @add _ msg _ _ _ _ _ _ _ _ call _ _ _ _ ih =>
    intro waiting sizes
    have next := ih (waiting ++ [(msg.caller, msg.calldata)]) (by
      simpa only [List.forall_mem_append, List.forall_mem_singleton] using
        And.intro sizes call.size)
    simpa only [batches, delivery, List.map_append, List.map_singleton, Function.uncurry] using next
  | system _ _ ih =>
    intro waiting sizes
    rw [batches, delivery, ← List.map_take, ← List.map_drop]
    exact .cons (deserialize_batch fixed fits fields record _ (List.length_take_le _ _)
      fun c hc => sizes c (List.mem_of_mem_take hc))
      (ih _ fun c hc => sizes c (List.mem_of_mem_drop hc))

/-- Every deposit return decodes in order with the amount used to check payment. -/
theorem Run.deposits
    -- The surviving deposits and actual returns form a run.
    (run : Run .deposit initial events returns final)
    -- No deposit was waiting at the start.
    (empty : queuedRecords Kind.deposit.contract.record initial = []) :
    -- Match one return to each drain, including empty drains.
    List.Forall₂ (fun calls data =>
      -- Each typed deposit carries the fields of the corresponding input.
      ∃ rs : BuilderDepositRequests .mainnet, SszType.deserialize _ data = .ok rs ∧
        List.Forall₂ IsDeposit calls rs.data.toList)
      (batches BuilderDeposits.MAX_DEPOSIT_REQUESTS_PER_BLOCK [] events) returns :=
  run.decode (k := .deposit) (width := 184) rfl (by decide) IsDeposit deposit_record empty

/-- Every exit return decodes in order with the caller and key of each submission. -/
theorem Run.exits
    -- The surviving exits and actual returns form a run.
    (run : Run .exit initial events returns final)
    -- No exit was waiting at the start.
    (empty : queuedRecords Kind.exit.contract.record initial = []) :
    -- Match one return to each drain, including empty drains.
    List.Forall₂ (fun calls data =>
      -- Each typed exit carries the caller and key at the corresponding position.
      ∃ rs : BuilderExitRequests .mainnet, SszType.deserialize _ data = .ok rs ∧
        List.Forall₂ IsExit calls rs.data.toList)
      (batches BuilderExits.MAX_EXIT_REQUESTS_PER_BLOCK [] events) returns :=
  run.decode (k := .exit) (width := 68) rfl (by decide) IsExit exit_record empty

end EthLib.Execution.Blocks.BuilderQueue

namespace EthLib.Engine

open Base Consensus Execution.Blocks BuilderQueue RequestQueue Serialization.Ssz

/-- A deposit list and an exit list that decode give rows `0x03` and `0x04`, each only if nonempty. -/
theorem getExecutionRequests_builderRows
    -- The bytes of both lists and the requests they decode to.
    {depositData exitData : ByteArray} {deposits : BuilderDepositRequests .mainnet}
    {exits : BuilderExitRequests .mainnet}
    -- The deposit bytes decode.
    (depositsRead : SszType.deserialize _ depositData = .ok deposits)
    -- The exit bytes decode.
    (exitsRead : SszType.deserialize _ exitData = .ok exits) :
    -- The rows give exactly these two lists, with every other list empty.
    getExecutionRequests
        (requestList .builderDeposit depositData ++ requestList .builderExit exitData) =
      .ok { ExecutionRequests.empty .mainnet .glamsterdam with
        builderDeposits := fun _ => deposits, builderExits := fun _ => exits } := by
  apply getExecutionRequests_eq_ok_iff.mpr
  have depositBytes := SszType.serialize_deserialize depositsRead
  have exitBytes := SszType.serialize_deserialize exitsRead
  -- The encoder filters by count, while the execution layer filters by byte length.
  have depositsEmpty := limitedProgressiveList_size_eq_zero_iff depositBytes
  have exitsEmpty := limitedProgressiveList_size_eq_zero_iff exitBytes
  by_cases depositSize : depositData.size = 0 <;> by_cases exitSize : exitData.size = 0 <;>
    simp [getExecutionRequestsList, ExecutionRequests.typedLists, ExecutionRequests.empty,
      requestList, depositBytes, exitBytes, depositsEmpty, exitsEmpty, depositSize, exitSize,
      List.mapM_cons, bind, Except.bind, pure, Except.pure,
      BUILDER_DEPOSIT_REQUEST_TYPE, BUILDER_EXIT_REQUEST_TYPE]

/-- The builder rows of the returns at one index of each run decode to the drained submissions.

The two runs are not tied to one block. -/
theorem getExecutionRequests_of_builderRuns
    -- The storage, surviving submissions and actual returns of both queues.
    {depositStart depositEnd exitStart exitEnd : U256 → U256}
    {depositEvents exitEvents : List QueueEvent} {depositReturns exitReturns : List ByteArray}
    -- The deposit calls form a run.
    (depositRun : Run .deposit depositStart depositEvents depositReturns depositEnd)
    -- The deposit queue starts empty.
    (depositsEmpty : queuedRecords Kind.deposit.contract.record depositStart = [])
    -- The exit calls form a run.
    (exitRun : Run .exit exitStart exitEvents exitReturns exitEnd)
    -- The exit queue starts empty.
    (exitsEmpty : queuedRecords Kind.exit.contract.record exitStart = [])
    -- Select the same drain index in both runs, counting empty returns.
    (i : Nat) (depositIndex : i < depositReturns.length) (exitIndex : i < exitReturns.length) :
    -- Take the submissions returned at that index in each queue.
    ∃ depositCalls exitCalls requests,
      (batches BuilderDeposits.MAX_DEPOSIT_REQUESTS_PER_BLOCK [] depositEvents)[i]? =
        some depositCalls ∧
      -- Take the exits returned at the same index, under the exit cap.
      (batches BuilderExits.MAX_EXIT_REQUESTS_PER_BLOCK [] exitEvents)[i]? = some exitCalls ∧
      -- Row 0x03 precedes row 0x04, with each empty return omitted.
      getExecutionRequests (requestList .builderDeposit depositReturns[i] ++
          requestList .builderExit exitReturns[i]) =
        .ok (requests : ExecutionRequests .mainnet .glamsterdam) ∧
      -- The deposit amounts and all other fields match the inputs in order.
      List.Forall₂ IsDeposit depositCalls (requests.builderDeposits (by decide)).data.toList ∧
      -- The exits retain each caller and key in order.
      List.Forall₂ IsExit exitCalls (requests.builderExits (by decide)).data.toList := by
  have deposits := depositRun.deposits depositsEmpty
  have exits := exitRun.exits exitsEmpty
  have depositBatch :
      i < (batches BuilderDeposits.MAX_DEPOSIT_REQUESTS_PER_BLOCK [] depositEvents).length :=
    deposits.length_eq.symm ▸ depositIndex
  have exitBatch : i < (batches BuilderExits.MAX_EXIT_REQUESTS_PER_BLOCK [] exitEvents).length :=
    exits.length_eq.symm ▸ exitIndex
  obtain ⟨_, depositsRead, depositFields⟩ := deposits.get depositBatch depositIndex
  obtain ⟨_, exitsRead, exitFields⟩ := exits.get exitBatch exitIndex
  exact ⟨_, _, _, List.getElem?_eq_getElem depositBatch, List.getElem?_eq_getElem exitBatch,
    getExecutionRequests_builderRows depositsRead exitsRead, depositFields, exitFields⟩

end EthLib.Engine
