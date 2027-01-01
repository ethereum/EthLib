module

public import EthLib.Consensus.Proofs.HonestProposer
public import EthLib.Execution.Proofs.Blocks.SystemCall.BuilderBlock

/-!
# Proofs: the [builder queues][queue] return the [SSZ requests][requests] of the submissions

Each nonempty return gives one [typed row][row].

A Glamsterdam body ties both returns and the remaining queues to one block.

[queue]: https://github.com/ethereum/EIPs/blob/f47b12ce76f518c65223aa782e7defa3f8bf5e9e/EIPS/eip-8282.md#system-call
[requests]: https://github.com/ethereum/EIPs/blob/f47b12ce76f518c65223aa782e7defa3f8bf5e9e/EIPS/eip-8282.md#consensus-layer-processing
[row]: https://eips.ethereum.org/EIPS/eip-7685#requests
-/

@[expose] public section

namespace EthLib.Execution.Blocks.BuilderQueue

open Base Consensus Evm RequestQueue Serialization.Ssz

/-- The fields of a [deposit][deposit] in the original input, with the amount in gwei.

It reads the 184 bytes of a deposit.

[deposit]: https://github.com/ethereum/EIPs/blob/f47b12ce76f518c65223aa782e7defa3f8bf5e9e/EIPS/eip-8282.md#deposit-requests -/
def IsDeposit (call : Address × ByteArray) (r : BuilderDepositRequest) : Prop :=
  bytesOfVector r.pubkey.bytes = call.2.extract 0 48 ∧
  bytesOfVector r.withdrawalCredentials = call.2.extract 48 80 ∧
  r.amount.toNat = BuilderDeposits.amount call.2 ∧
  bytesOfVector r.signature = call.2.extract 88 184

/-- An [exit][exit] carries the address of the caller and the key in the input.

[exit]: https://github.com/ethereum/EIPs/blob/f47b12ce76f518c65223aa782e7defa3f8bf5e9e/EIPS/eip-8282.md#exit-requests -/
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
    { sourceAddress := caller
      pubkey := { bytes := readBytes input 0 48 (by omega) } }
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

private theorem deserialize_batch {β : Type}
    -- Each record has a fixed SSZ width.
    {width limit : Nat} (fixed : (SszType.desc α).fixedSize = some width)
    -- Even a full batch fits the SSZ offset bound.
    (fits : limit * width < 2 ^ 32)
    -- The bytes of each call, and the fields of a request that it carries.
    (encode : β → ByteArray) (fields : β → α → Prop)
    -- The batch fits the cap.
    (calls : List β) (cap : calls.length ≤ limit)
    -- Each call supplies a request whose bytes are those of the call.
    (record : ∀ c ∈ calls, ∃ r, fields c r ∧ SszType.serialize r = .ok (encode c)) :
    -- The bytes decode to a bounded list.
    ∃ rs : LimitedProgressiveList α limit,
      SszType.deserialize _ ((calls.map encode).foldl (· ++ ·) .empty) = .ok rs ∧
      -- The request at each position carries the fields of that call.
      List.Forall₂ fields calls rs.data.toList := by
  -- Assemble one typed witness per call in the same order.
  have each : ∃ rs : List α, List.Forall₂ fields calls rs ∧
      serializeEach (SszType.desc α) (rs.map SszType.toValue) = .ok (calls.map encode) := by
    clear cap
    induction calls with
    | nil => exact ⟨[], .nil, serializeEach_nil _⟩
    | cons c cs ih =>
      obtain ⟨r, head, wrote⟩ := record c (by simp)
      obtain ⟨rs, tail, rest⟩ := ih fun x hx => record x (.tail _ hx)
      refine ⟨r :: rs, .cons head tail, ?_⟩
      rw [List.map_cons, List.map_cons, serializeEach_cons, ← SszType.serialize_eq, wrote, rest]
      rfl
  obtain ⟨rs, paired, wrote⟩ := each
  have widths : ∀ part ∈ calls.map encode, part.size = width := by
    intro part mem
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp mem
    obtain ⟨_, _, bytes⟩ := record c hc
    exact SszType.serialize_size fixed bytes
  have small : (concatParts (calls.map encode)).size < 2 ^ 32 := by
    rw [concatParts_size width _ widths, List.length_map]
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ cap) fits
  let list : LimitedProgressiveList α limit :=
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
    -- The inputs of the records live at the start, oldest first.
    (waiting : List (Address × ByteArray))
    -- The live records at the start are exactly their encodings.
    (start : queuedRecords k.contract.record initial = waiting.map (Function.uncurry k.encode))
    -- Each waiting input has the required size.
    (sizes : ∀ c ∈ waiting, c.2.size = k.contract.inputSize) :
    -- Pair each batch with the corresponding system call return.
    List.Forall₂ (fun calls data =>
      -- The SSZ list holds one typed request per call in order.
      ∃ rs : LimitedProgressiveList α k.contract.maxPerBlock,
        SszType.deserialize _ data = .ok rs ∧ List.Forall₂ fields calls rs.data.toList)
      (batches k.contract.maxPerBlock waiting events) returns := by
  -- Use the FIFO theorem for the actual bytes, keeping the input sizes from the run.
  have fifo := congrArg Prod.fst run.fifo
  rw [start] at fifo
  let paired := fun calls data =>
    ∃ rs : LimitedProgressiveList α k.contract.maxPerBlock,
      SszType.deserialize _ data = .ok rs ∧ List.Forall₂ fields calls rs.data.toList
  suffices all : ∀ queued : List (Address × ByteArray),
      (∀ c ∈ queued, c.2.size = k.contract.inputSize) →
      List.Forall₂ paired (batches k.contract.maxPerBlock queued events)
        (delivery k.contract.maxPerBlock k.encode
          (queued.map (Function.uncurry k.encode)) events).1 by
    exact (show returns = _ from fifo).symm ▸ all waiting sizes
  clear start sizes fifo waiting
  induction run with
  | nil => exact fun _ _ => .nil
  | @add _ msg _ _ _ _ _ _ _ _ call _ _ _ _ ih =>
    intro queued sizes
    have next := ih (queued ++ [(msg.caller, msg.calldata)]) (by
      simpa only [List.forall_mem_append, List.forall_mem_singleton] using
        And.intro sizes call.size)
    simpa only [batches, delivery, List.map_append, List.map_singleton, Function.uncurry] using next
  | system _ _ ih =>
    intro queued sizes
    rw [batches, delivery, ← List.map_take, ← List.map_drop]
    exact .cons (deserialize_batch fixed fits (Function.uncurry k.encode) fields _
      (List.length_take_le _ _) fun c hc => record c.1 c.2 (sizes c (List.mem_of_mem_take hc)))
      (ih _ fun c hc => sizes c (List.mem_of_mem_drop hc))

/-- Every deposit return decodes in order with the amount used to check payment.

The deposits live at the start, such as those accepted before the fork, come first. -/
theorem Run.deposits
    -- The surviving deposits and actual returns form a run.
    (run : Run .deposit initial events returns final)
    -- The inputs of the records live at the start, oldest first.
    (waiting : List (Address × ByteArray))
    -- The live records at the start are exactly their encodings.
    (start : queuedRecords Kind.deposit.contract.record initial =
      waiting.map (Function.uncurry Kind.deposit.encode))
    -- Each waiting input has the size of a deposit.
    (sizes : ∀ c ∈ waiting, c.2.size = Kind.deposit.contract.inputSize) :
    -- Match one return to each drain, including empty drains.
    List.Forall₂ (fun calls data =>
      -- Each typed deposit carries the fields of the corresponding input.
      ∃ rs : BuilderDepositRequests .mainnet, SszType.deserialize _ data = .ok rs ∧
        List.Forall₂ IsDeposit calls rs.data.toList)
      (batches BuilderDeposits.MAX_DEPOSIT_REQUESTS_PER_BLOCK waiting events) returns :=
  run.decode (k := .deposit) (width := 184) rfl (by decide) IsDeposit deposit_record waiting start
    sizes

/-- Every exit return decodes in order with the caller and key of each submission.

The exits live at the start come first. -/
theorem Run.exits
    -- The surviving exits and actual returns form a run.
    (run : Run .exit initial events returns final)
    -- The inputs of the records live at the start, oldest first.
    (waiting : List (Address × ByteArray))
    -- The live records at the start are exactly their encodings.
    (start : queuedRecords Kind.exit.contract.record initial =
      waiting.map (Function.uncurry Kind.exit.encode))
    -- Each waiting input has the size of an exit.
    (sizes : ∀ c ∈ waiting, c.2.size = Kind.exit.contract.inputSize) :
    -- Match one return to each drain, including empty drains.
    List.Forall₂ (fun calls data =>
      -- Each typed exit carries the caller and key at the corresponding position.
      ∃ rs : BuilderExitRequests .mainnet, SszType.deserialize _ data = .ok rs ∧
        List.Forall₂ IsExit calls rs.data.toList)
      (batches BuilderExits.MAX_EXIT_REQUESTS_PER_BLOCK waiting events) returns :=
  run.decode (k := .exit) (width := 68) rfl (by decide) IsExit exit_record waiting start sizes

/-- The records the block leaves are the inputs past the cap, in order. -/
private theorem Run.live_drop {waiting : List (Address × ByteArray)} {data : ByteArray}
    (run : Run k initial [.endBlock] [data] final) (live : Live k initial waiting) :
    Live k final (waiting.drop k.contract.maxPerBlock) := by
  have left := congrArg Prod.snd run.fifo
  rw [live.records] at left
  refine ⟨?_, fun c hc => live.sizes c (List.mem_of_mem_drop hc)⟩
  rw [List.map_drop]
  exact left

end EthLib.Execution.Blocks.BuilderQueue

namespace EthLib.Engine

open Base Consensus Execution.Blocks BuilderQueue RequestQueue Serialization.Ssz

/-- Prepend one row when its list has at least one record. -/
private theorem row_cons
    -- The type, the row to prepend and the remaining rows.
    (t : RequestType) {row : ExecutionRequests.TypedList} {data : ByteArray}
    {rest : List ExecutionRequests.TypedList} {rows : List ByteArray}
    -- The type and bytes agree with the execution layer.
    (tag : row.type = #v[t.toByte]) (bytes : row.bytes = .ok data)
    -- Filtering by count agrees with filtering by byte length.
    (empty : row.count = 0 ↔ data.size = 0)
    -- The remaining lists give the remaining rows.
    (tail : (rest.filter (·.count != 0)).mapM (fun r => do
      return ByteArray.mk r.type.toArray ++ (← r.bytes)) = .ok rows) :
    -- The head adds just its nonempty row.
    ((row :: rest).filter (·.count != 0)).mapM (fun r => do
      return ByteArray.mk r.type.toArray ++ (← r.bytes)) = .ok (requestList t data ++ rows) := by
  by_cases zero : data.size = 0
  · simpa only [List.filter_cons, empty.mpr zero, bne_self_eq_false, Bool.false_eq_true,
      ↓reduceIte, requestList, zero, List.nil_append] using tail
  · rw [List.filter_cons_of_pos (by simp [empty, zero]), requestList, ite_eq_right zero]
    exact mapM_cons_ok.mpr ⟨_, _, by rw [bytes, tag]; rfl, tail, rfl⟩

/-- The nonempty rows in type order decode to the five Gloas request lists. -/
theorem getExecutionRequests_rows
    -- The five byte strings and their SSZ lists.
    {preset : Preset} {depositData withdrawalData consolidationData builderDepositData
      builderExitData : ByteArray}
    {deposits : DepositRequests preset .glamsterdam}
    {withdrawals : Consensus.WithdrawalRequests preset .glamsterdam}
    {consolidations : Consensus.ConsolidationRequests preset .glamsterdam}
    {builderDeposits : BuilderDepositRequests preset} {builderExits : BuilderExitRequests preset}
    -- The validator deposits decode.
    (depositsRead : SszType.deserialize _ depositData = .ok deposits)
    -- The withdrawals decode.
    (withdrawalsRead : SszType.deserialize _ withdrawalData = .ok withdrawals)
    -- The consolidations decode.
    (consolidationsRead : SszType.deserialize _ consolidationData = .ok consolidations)
    -- The builder deposits decode.
    (builderDepositsRead :
      SszType.deserialize _ builderDepositData = .ok builderDeposits)
    -- The builder exits decode.
    (builderExitsRead : SszType.deserialize _ builderExitData = .ok builderExits) :
    -- Each empty list contributes no row and keeps its empty field.
    getExecutionRequests (requestList .deposit depositData ++
        requestList .withdrawal withdrawalData ++ requestList .consolidation consolidationData ++
        requestList .builderDeposit builderDepositData ++
        requestList .builderExit builderExitData) =
      .ok {
        ExecutionRequests.empty preset .glamsterdam with
          deposits, withdrawals, consolidations
          builderDeposits := fun _ => builderDeposits
          builderExits := fun _ => builderExits } := by
  apply getExecutionRequests_eq_ok_iff.mpr
  have sa := SszType.serialize_deserialize depositsRead
  have sb := SszType.serialize_deserialize withdrawalsRead
  have sc := SszType.serialize_deserialize consolidationsRead
  have sd := SszType.serialize_deserialize builderDepositsRead
  have se := SszType.serialize_deserialize builderExitsRead
  -- Use the encoder in type order so each emptiness test is independent.
  unfold getExecutionRequestsList ExecutionRequests.typedLists
  simp only [(by decide : ¬Fork.heze ≤ Fork.glamsterdam), ↓reduceDIte, List.append_nil]
  rw [List.append_assoc, List.append_assoc, List.append_assoc]
  refine row_cons .deposit rfl sa (forkList_size_eq_zero_iff sa) ?_
  refine row_cons .withdrawal rfl sb (forkList_size_eq_zero_iff sb) ?_
  refine row_cons .consolidation rfl sc (forkList_size_eq_zero_iff sc) ?_
  refine row_cons .builderDeposit rfl sd (limitedProgressiveList_size_eq_zero_iff sd) ?_
  rw [← List.append_nil (requestList .builderExit builderExitData)]
  exact row_cons .builderExit rfl se (limitedProgressiveList_size_eq_zero_iff se) rfl

/-- Reading rows `0x03` and `0x04` gives the two decoded lists; an empty list has no row. -/
theorem getExecutionRequests_builderRows
    -- The bytes of both lists and the requests they decode to.
    {preset : Preset} {depositData exitData : ByteArray}
    {deposits : BuilderDepositRequests preset} {exits : BuilderExitRequests preset}
    -- The deposit bytes decode.
    (depositsRead : SszType.deserialize _ depositData = .ok deposits)
    -- The exit bytes decode.
    (exitsRead : SszType.deserialize _ exitData = .ok exits) :
    -- The rows give exactly these two lists, with every other list empty.
    getExecutionRequests
        (requestList .builderDeposit depositData ++ requestList .builderExit exitData) =
      .ok { ExecutionRequests.empty preset .glamsterdam with
        builderDeposits := fun _ => deposits, builderExits := fun _ => exits } := by
  exact getExecutionRequests_rows (depositData := .empty) (withdrawalData := .empty)
    (consolidationData := .empty)
    deserialize_forkList_empty deserialize_forkList_empty deserialize_forkList_empty
    depositsRead exitsRead

open Execution.Blocks.WithdrawalRequests (WITHDRAWAL_REQUEST)
open Execution.Blocks.ConsolidationRequests (CONSOLIDATION_REQUEST)

/-- Any record of 76 bytes in the withdrawal queue is the SSZ encoding of a withdrawal request. -/
private theorem withdrawal_record (read : U256 → U256) (index : U256) :
    ∃ r : Consensus.WithdrawalRequest,
      SszType.serialize r = .ok (Execution.Blocks.WithdrawalRequests.record read index) := by
  have size := Execution.Blocks.WithdrawalRequests.size_record read index
  generalize Execution.Blocks.WithdrawalRequests.record read index = bytes at size ⊢
  have bound := readUint_lt bytes 68 8 (by omega)
  let r : Consensus.WithdrawalRequest :=
    { sourceAddress := readBytes bytes 0 20 (by omega)
      validatorPubkey := { bytes := readBytes bytes 20 48 (by omega) }
      amount := UInt64.ofNat (readUint bytes 68 8 (by omega)) }
  have address : bytesOfVector r.sourceAddress = bytes.extract 0 20 :=
    bytesOfVector_readBytes bytes 0 20 (by omega)
  have key : bytesOfVector r.validatorPubkey.bytes = bytes.extract 20 68 :=
    bytesOfVector_readBytes bytes 20 48 (by omega)
  have amount : uintBytes 8 r.amount.toNat = bytes.extract 68 76 := by
    rw [show r.amount.toNat = readUint bytes 68 8 (by omega) from UInt64.toNat_ofNat_of_lt' bound]
    exact uintBytes_readUint_slice bytes 68 8 (by omega)
  refine ⟨r, ?_⟩
  clear_value r
  let parts := [bytesOfVector r.sourceAddress, bytesOfVector r.validatorPubkey.bytes,
    uintBytes 8 r.amount.toNat]
  change assemble (parts.map fun _ => true) parts = _
  rw [assemble_inline_eq]
  have joined : concatParts parts = bytes := by
    simp only [parts, concatParts, address, key, amount, ByteArray.append_empty]
    rw [← ByteArray.extract_eq_extract_append_extract 68 (by decide) (by decide),
      ← ByteArray.extract_eq_extract_append_extract 20 (by decide) (by decide)]
    simpa only [size] using ByteArray.extract_zero_size (b := bytes)
  rw [joined, ite_eq_right]
  simp [size, bytesPerOffset]

/-- Any record of 116 bytes in the consolidation queue is the SSZ encoding of a request. -/
private theorem consolidation_record (read : U256 → U256) (index : U256) :
    ∃ r : Consensus.ConsolidationRequest,
      SszType.serialize r = .ok (Execution.Blocks.ConsolidationRequests.record read index) := by
  have size := Execution.Blocks.ConsolidationRequests.size_record read index
  generalize Execution.Blocks.ConsolidationRequests.record read index = bytes at size ⊢
  let r : Consensus.ConsolidationRequest :=
    { sourceAddress := readBytes bytes 0 20 (by omega)
      sourcePubkey := { bytes := readBytes bytes 20 48 (by omega) }
      targetPubkey := { bytes := readBytes bytes 68 48 (by omega) } }
  have address : bytesOfVector r.sourceAddress = bytes.extract 0 20 :=
    bytesOfVector_readBytes bytes 0 20 (by omega)
  have source : bytesOfVector r.sourcePubkey.bytes = bytes.extract 20 68 :=
    bytesOfVector_readBytes bytes 20 48 (by omega)
  have target : bytesOfVector r.targetPubkey.bytes = bytes.extract 68 116 :=
    bytesOfVector_readBytes bytes 68 48 (by omega)
  refine ⟨r, ?_⟩
  clear_value r
  let parts := [bytesOfVector r.sourceAddress, bytesOfVector r.sourcePubkey.bytes,
    bytesOfVector r.targetPubkey.bytes]
  change assemble (parts.map fun _ => true) parts = _
  rw [assemble_inline_eq]
  have joined : concatParts parts = bytes := by
    simp only [parts, concatParts, address, source, target, ByteArray.append_empty]
    rw [← ByteArray.extract_eq_extract_append_extract 68 (by decide) (by decide),
      ← ByteArray.extract_eq_extract_append_extract 20 (by decide) (by decide)]
    simpa only [size] using ByteArray.extract_zero_size (b := bytes)
  rw [joined, ite_eq_right]
  simp [size, bytesPerOffset]

/-- The oldest records of a queue up to its cap decode as one bounded SSZ list. -/
private theorem deserialize_payload {α : Type} [SszType α] [LawfulSszType α]
    -- The queue, and the fixed SSZ width of its requests.
    (c : QueueContract) {width : Nat} (fixed : (SszType.desc α).fixedSize = some width)
    -- Even a full batch fits the SSZ offset bound.
    (fits : c.maxPerBlock * width < 2 ^ 32)
    -- Every record is the encoding of some request.
    (record : ∀ read index, ∃ r : α, SszType.serialize r = .ok (c.record read index))
    -- The block state the system call reads.
    (state : Execution.State.BlockState) :
    -- The progressive list, with the cap as its limit, decodes.
    ∃ rs : LimitedProgressiveList α c.maxPerBlock,
      SszType.deserialize _ (c.payload state) = .ok rs := by
  have live : ∀ x ∈ (queuedRecords c.record (c.store state)).take c.maxPerBlock,
      ∃ r : α, True ∧ SszType.serialize r = .ok (id x) := by
    intro x mem
    obtain ⟨_, -, rfl⟩ := List.mem_map.mp (List.mem_of_mem_take mem)
    obtain ⟨r, wrote⟩ := record _ _
    exact ⟨r, trivial, wrote⟩
  obtain ⟨rs, read, -⟩ := deserialize_batch fixed fits id (fun _ _ => True) _
    (List.length_take_le _ _) live
  rw [List.map_id] at read
  exact ⟨rs, by rw [QueueContract.payload, dequeued_eq_take_queuedRecords]; exact read⟩

/-- From the switch, bytes that decode as a progressive list also decode as the fork list. -/
private theorem deserialize_forkList_of_limited {α : Type} [SszType α] [LawfulSszType α]
    {switch fork : Fork} (after : switch ≤ fork) {limit : Nat} {data : ByteArray}
    {rs : LimitedProgressiveList α limit} (read : SszType.deserialize _ data = .ok rs) :
    ∃ list : ForkList switch fork α limit (some limit),
      SszType.deserialize _ data = .ok list := by
  refine ⟨{ data := rs.data, bound := withinBound_forkLimit_same rs.bound }, ?_⟩
  apply SszType.deserialize_serialize
  rw [← SszType.serialize_deserialize read]
  simp only [SszType.serialize, SszType.encode, after, ite_true]
  have within : rs.data.size ≤ limit := rs.bound
  simp [Serialization.Ssz.serialize, boundCheck, within, bind, Except.bind]

/-- The bytes of the withdrawal call decode as the withdrawal requests of a block. -/
theorem deserialize_withdrawalPayload (state : Execution.State.BlockState) :
    ∃ withdrawals : Consensus.WithdrawalRequests .mainnet .glamsterdam,
      SszType.deserialize _ (WITHDRAWAL_REQUEST.payload state) = .ok withdrawals := by
  obtain ⟨rs, read⟩ := deserialize_payload (α := Consensus.WithdrawalRequest) WITHDRAWAL_REQUEST
    (width := 76) rfl (by decide) withdrawal_record state
  exact deserialize_forkList_of_limited (switch := .glamsterdam) (by decide) read

/-- The bytes of the consolidation call decode as the consolidation requests of a block. -/
theorem deserialize_consolidationPayload (state : Execution.State.BlockState) :
    ∃ consolidations : Consensus.ConsolidationRequests .mainnet .glamsterdam,
      SszType.deserialize _ (CONSOLIDATION_REQUEST.payload state) = .ok consolidations := by
  obtain ⟨rs, read⟩ := deserialize_payload (α := Consensus.ConsolidationRequest)
    CONSOLIDATION_REQUEST (width := 116) rfl (by decide) consolidation_record state
  exact deserialize_forkList_of_limited (switch := .glamsterdam) (by decide) read

/-- One Glamsterdam body decodes to all five request lists and keeps both builder suffixes live. -/
theorem getExecutionRequests_of_applyBodyRun
    -- The block runs through withdrawals, requests and rewards.
    {config : ChainConfig} {env : Execution.Evm.BlockEnvironment .glamsterdam}
    {block : Block .glamsterdam Execution.Transactions.Transaction}
    {start : Execution.State.BlockState} {overrides : BodyOverrides}
    (run : ApplyBodyRun config env block start overrides)
    -- After withdrawals, the withdrawal contract has its code and bounded counters.
    (withdrawalReady : WITHDRAWAL_REQUEST.Ready run.withdrawn.blockState)
    -- So does the consolidation contract.
    (consolidationReady : CONSOLIDATION_REQUEST.Ready run.withdrawn.blockState)
    -- So does the builder deposit contract.
    (depositReady : Kind.deposit.contract.Ready run.withdrawn.blockState)
    -- So does the builder exit contract.
    (exitReady : Kind.exit.contract.Ready run.withdrawn.blockState)
    -- The live records of both builder queues fit in storage.
    (slots : ∀ k : Kind,
      firstSlot k.width (k.contract.store run.withdrawn.blockState 3).toNat ≤ 2 ^ 256)
    -- The callers and inputs of the live records of each builder queue, oldest first.
    {waitingDeposits waitingExits : List (Address × ByteArray)}
    -- The live deposit records encode the deposit inputs; the callers may be any addresses.
    (depositsLive : Live .deposit (Kind.deposit.contract.store run.withdrawn.blockState)
      waitingDeposits)
    -- The live exit records encode the exit callers and inputs.
    (exitsLive : Live .exit (Kind.exit.contract.store run.withdrawn.blockState) waitingExits)
    -- The validator deposits that the block returns.
    {deposits : DepositRequests .mainnet .glamsterdam}
    -- The deposit bytes parsed from the logs of this run decode.
    (logsRead : ∀ data, depositRequests config.depositContractAddress run.txs.logs = .ok data →
      SszType.deserialize _ data = .ok deposits) :
    -- The withdrawal, consolidation and builder lists of the block.
    ∃ withdrawals consolidations builderDeposits builderExits,
      -- The bytes the withdrawal call returns decode.
      SszType.deserialize _ (WITHDRAWAL_REQUEST.payload run.withdrawn.blockState) =
        .ok withdrawals ∧
      -- The bytes the consolidation call returns decode.
      SszType.deserialize _ (CONSOLIDATION_REQUEST.payload run.withdrawn.blockState) =
        .ok consolidations ∧
      -- The actual rows decode to the three earlier lists and the two builder lists.
      getExecutionRequests run.requests = .ok {
        ExecutionRequests.empty .mainnet .glamsterdam with
          deposits, withdrawals, consolidations
          builderDeposits := fun _ => builderDeposits
          builderExits := fun _ => builderExits } ∧
      -- The oldest deposits up to the cap give one typed request each, in order.
      List.Forall₂ IsDeposit (waitingDeposits.take BuilderDeposits.MAX_DEPOSIT_REQUESTS_PER_BLOCK)
        builderDeposits.data.toList ∧
      -- The oldest exits up to the cap give one typed request each, in order.
      List.Forall₂ IsExit (waitingExits.take BuilderExits.MAX_EXIT_REQUESTS_PER_BLOCK)
        builderExits.data.toList ∧
      -- The returned block state retains exactly the remaining deposits.
      Live .deposit (Kind.deposit.contract.store run.result.body.blockState)
        (waitingDeposits.drop BuilderDeposits.MAX_DEPOSIT_REQUESTS_PER_BLOCK) ∧
      -- It also retains exactly the remaining exits.
      Live .exit (Kind.exit.contract.store run.result.body.blockState)
        (waitingExits.drop BuilderExits.MAX_EXIT_REQUESTS_PER_BLOCK) := by
  obtain ⟨depositData, parsed, rows, depositRun, exitRun⟩ :=
    run.builderQueues withdrawalReady consolidationReady depositReady exitReady slots
  -- Each run has one batch, even when its return is empty.
  have typedDeposits := depositRun.deposits waitingDeposits depositsLive.records depositsLive.sizes
  have typedExits := exitRun.exits waitingExits exitsLive.records exitsLive.sizes
  rw [batches, List.forall₂_cons] at typedDeposits typedExits
  obtain ⟨builderDeposits, depositsRead, depositsPaired⟩ := typedDeposits.1
  obtain ⟨builderExits, exitsRead, exitsPaired⟩ := typedExits.1
  obtain ⟨withdrawals, withdrawalsRead⟩ := deserialize_withdrawalPayload run.withdrawn.blockState
  obtain ⟨consolidations, consolidationsRead⟩ :=
    deserialize_consolidationPayload run.withdrawn.blockState
  refine ⟨withdrawals, consolidations, builderDeposits, builderExits, withdrawalsRead,
    consolidationsRead, ?_, depositsPaired, exitsPaired, depositRun.live_drop depositsLive,
    exitRun.live_drop exitsLive⟩
  rw [rows]
  exact getExecutionRequests_rows (logsRead depositData parsed) withdrawalsRead consolidationsRead
    depositsRead exitsRead

/-- Direct builder transactions determine the rows, decoded requests and remaining queues. -/
theorem getExecutionRequests_of_directSubmissions
    -- The ordinary body runs at Glamsterdam.
    {config : ChainConfig} {env : Execution.Evm.BlockEnvironment .glamsterdam}
    {block : Block .glamsterdam Execution.Transactions.Transaction}
    {start : Execution.State.BlockState}
    (run : ApplyBodyRun config env block start {})
    -- Start before transactions with the deployed queues and both lists of waiting inputs.
    {waiting : Kind → List (Address × ByteArray)}
    (initial : ReadyQueues run.started.blockState waiting)
    -- Each transaction submits a deposit or exit directly within the input and gas bounds.
    (inputs : DirectInputs run.started.blockState block.transactions) :
    -- The signed transactions give the accepted inputs and the queue storage after withdrawals.
    ∃ added : Kind → List (Address × ByteArray),
      (∀ k : Kind, k.submissions (k.contract.store run.started.blockState) block.transactions =
        .ok { store := k.contract.store run.withdrawn.blockState, added := added k }) ∧
      -- Each queue contains its old inputs followed by the new ones.
      let pending := fun k => waiting k ++ added k
      (∀ k : Kind, Live k (k.contract.store run.withdrawn.blockState) (pending k)) ∧
      -- The rows are the four queues' nonempty rows, with no validator deposit row.
      run.requests =
        requestList .withdrawal (WITHDRAWAL_REQUEST.payload run.withdrawn.blockState) ++
        requestList .consolidation (CONSOLIDATION_REQUEST.payload run.withdrawn.blockState) ++
        Kind.deposit.row (pending .deposit) ++ Kind.exit.row (pending .exit) ∧
      -- The decoder recovers all four lists and no validator deposits.
      ∃ withdrawals consolidations builderDeposits builderExits,
        -- The withdrawal row decodes to its contract's requests.
        SszType.deserialize _ (WITHDRAWAL_REQUEST.payload run.withdrawn.blockState) =
          .ok withdrawals ∧
        -- So does the consolidation row.
        SszType.deserialize _ (CONSOLIDATION_REQUEST.payload run.withdrawn.blockState) =
          .ok consolidations ∧
        -- The same lists occur in the decoded block.
        getExecutionRequests run.requests = .ok {
          ExecutionRequests.empty .mainnet .glamsterdam with
            withdrawals, consolidations
            builderDeposits := fun _ => builderDeposits
            builderExits := fun _ => builderExits } ∧
        -- The oldest deposits give the typed requests, including duplicates.
        List.Forall₂ IsDeposit
          ((pending .deposit).take BuilderDeposits.MAX_DEPOSIT_REQUESTS_PER_BLOCK)
          builderDeposits.data.toList ∧
        -- Each exit records the original sender and key.
        List.Forall₂ IsExit
          ((pending .exit).take BuilderExits.MAX_EXIT_REQUESTS_PER_BLOCK)
          builderExits.data.toList ∧
        -- Both queues retain exactly the inputs beyond their caps.
        ∀ k : Kind, Live k (k.contract.store run.result.body.blockState)
          ((pending k).drop k.contract.maxPerBlock) := by
  obtain ⟨added, computed, queues, empty⟩ := run.builderSubmissions initial inputs
  refine ⟨added, computed, queues.live, ?_, ?_⟩
  · obtain ⟨data, parsed, rows, _⟩ := run.builderQueues queues.withdrawal queues.consolidation
      (queues.ready .deposit) (queues.ready .exit) queues.slots
    have none := Except.ok.inj (parsed.symm.trans empty)
    rw [none, show requestList .deposit .empty = [] from rfl, List.nil_append] at rows
    rw [rows, ← (queues.live .deposit).row, ← (queues.live .exit).row]
    rfl
  · have read : ∀ data, depositRequests config.depositContractAddress run.txs.logs = .ok data →
        SszType.deserialize _ data = .ok (ExecutionRequests.empty .mainnet .glamsterdam).deposits :=
      by
        intro data parsed
        rw [Except.ok.inj (parsed.symm.trans empty)]
        exact deserialize_forkList_empty
    obtain ⟨w, c, ds, es, wr, cr, decoded, deposits, exits, retainedD, retainedE⟩ :=
      getExecutionRequests_of_applyBodyRun run queues.withdrawal queues.consolidation
        (queues.ready .deposit) (queues.ready .exit) queues.slots (queues.live .deposit)
        (queues.live .exit) read
    refine ⟨w, c, ds, es, wr, cr, decoded, deposits, exits, ?_⟩
    exact fun | .deposit => retainedD | .exit => retainedE

end EthLib.Engine
