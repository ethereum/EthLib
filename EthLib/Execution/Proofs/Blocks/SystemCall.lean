module

public import EthLib.Base.Except
public import EthLib.Base.Proofs.MapM
public import EthLib.Execution.Blocks.SystemCall
public import EthLib.Execution.Blocks.Transition
public import EthLib.Execution.Proofs.Blocks.Unfold

/-!
# Proofs: the system calls of a block

The proofs state three things about the system calls of a block:

- the gas and the accesses that a system call starts with, at each fork;
- when a checked system call succeeds, and how it fails;
- the order and the form of the requests of a block.

The calls at the start of a block, and the requests of a block, are stated call by call.
-/

@[expose] public section

namespace EthLib.Execution.Blocks

open EthLib.Base
open EthLib.Execution.Evm
open EthLib.Execution.State (BlockState)
open EthLib.Execution.Transactions (processMessageCall)
open EthLib.Execution.State (TransactionState)

variable {fork : Fork} {env : BlockEnvironment fork} {block : BlockState} {target : Address}
  {data : ByteArray}

/-! ## The call -/

/-- A system call has 30,000,000 gas at every fork. -/
theorem gas_systemMessage : (systemMessage env target data).gas = 30000000 := rfl

/-- Up to BPO5, a system call has no reservoir of state gas. -/
theorem systemReservoir_of_lt_glamsterdam (h : fork < .glamsterdam) : systemReservoir fork = 0 := by
  have hpre : ¬fork ≥ .glamsterdam := Nat.not_le_of_lt h
  simp only [systemReservoir, hpre, ↓reduceIte]

/-- From Glamsterdam, a system call has the state gas of 16 new slots: 1,566,720. -/
theorem systemReservoir_of_glamsterdam (h : .glamsterdam ≤ fork) :
    systemReservoir fork = 1566720 := by
  simp only [systemReservoir, h, ↓reduceIte]
  rfl

/-- Up to BPO5, a system call starts with no access. -/
theorem systemSubstate_of_lt_glamsterdam (h : fork < .glamsterdam) :
    systemSubstate env target = Substate.empty := by
  have hpre : ¬fork ≥ .glamsterdam := Nat.not_le_of_lt h
  simp only [systemSubstate, hpre, ↓reduceIte]
  rfl

/-- From Glamsterdam, a system call starts with the accessed addresses of a transaction.

The transaction is from the system address to the contract, with no access list. -/
theorem systemSubstate_of_glamsterdam (h : .glamsterdam ≤ fork) :
    systemSubstate env target = { Substate.empty with
      accessedAddresses :=
        Transactions.startAccessedAddressesOf fork env.coinbase SYSTEM_ADDRESS target [] } := by
  simp only [systemSubstate, h, ↓reduceIte]

/-- From Glamsterdam, a system call starts with exactly these addresses accessed.

They are the beneficiary, the system address, the contract and the precompiles of the fork. -/
theorem mem_systemSubstate_accessedAddresses (h : .glamsterdam ≤ fork) {address : Address} :
    address ∈ (systemSubstate env target).accessedAddresses ↔
      address = env.coinbase ∨ address = SYSTEM_ADDRESS ∨ address = target ∨
        address ∈ Transactions.precompileAddresses fork := by
  have berlin : Fork.berlin ≤ fork := Nat.le_trans (by decide) h
  have shapella : Fork.shapella ≤ fork := Nat.le_trans (by decide) h
  simp only [systemSubstate, h, ↓reduceIte, Transactions.startAccessedAddressesOf, berlin,
    shapella, Std.ExtTreeSet.mem_insert, Std.ExtTreeSet.mem_insertMany_list,
    List.contains_iff_mem]
  grind

/-- Up to BPO5, a system call runs its message with one counter of the gas left.

It starts with no access. -/
theorem systemCall_of_lt_glamsterdam (h : fork < .glamsterdam) :
    systemCall env block target data =
      (processMessageCall (Meter := Nat) env.chainId.toNat (systemMessage env target data)
        (.ofBlock block) Substate.empty).map fun out => ⟨out.state, out.output, out.error⟩ := by
  have hpre : ¬fork ≥ .glamsterdam := Nat.not_le_of_lt h
  simp only [systemCall_unfold, hpre, ↓reduceIte, systemSubstate_of_lt_glamsterdam h]
  cases processMessageCall (Meter := Nat) env.chainId.toNat (systemMessage env target data)
    (.ofBlock block) Substate.empty <;> rfl

/-- From Glamsterdam, a system call runs its message with the meter of EIP-8037.

It starts with the accesses of a transaction from the system address, with no access list. -/
theorem systemCall_of_glamsterdam (h : .glamsterdam ≤ fork) :
    systemCall env block target data =
      (processMessageCall (Meter := StateGasMeter) env.chainId.toNat (systemMessage env target data)
        (.ofBlock block) (systemSubstate env target)).map
          fun out => ⟨out.state, out.output, out.error⟩ := by
  simp only [systemCall_unfold, h, ↓reduceIte]
  cases processMessageCall (Meter := StateGasMeter) env.chainId.toNat
    (systemMessage env target data) (.ofBlock block) (systemSubstate env target) <;> rfl

/-- A checked system call to a contract with no code makes the block invalid. -/
theorem checkedSystemCall_of_size_eq_zero {code : ByteArray}
    (hCode : (TransactionState.ofBlock block).getAccountCode target = .ok code)
    (hEmpty : code.size = 0) :
    checkedSystemCall env block target data = .error (.systemContractEmpty target) := by
  simp [checkedSystemCall_unfold, hCode, hEmpty, Except.mapError, bind, Except.bind, throw,
    throwThe, MonadExceptOf.throw]

/-- A checked system call that succeeds calls a contract with code, and stops with no error. -/
theorem checkedSystemCall_ok {out : SystemCallOutput}
    (h : checkedSystemCall env block target data = .ok out) :
    (∃ code, (TransactionState.ofBlock block).getAccountCode target = .ok code ∧ code.size ≠ 0) ∧
      systemCall env block target data = .ok out ∧ out.error = none := by
  rw [checkedSystemCall_unfold] at h
  obtain ⟨code, hCode, h⟩ := bind_ok_iff.mp h
  by_cases hEmpty : code.size = 0
  · simp [hEmpty, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
  · simp only [hEmpty, ↓reduceIte] at h
    obtain ⟨call, hCall, h⟩ := bind_ok_iff.mp h
    cases hError : call.error with
    | some e => simp [hError, throw, throwThe, MonadExceptOf.throw] at h
    | none =>
      simp only [hError] at h
      cases h
      exact ⟨⟨code, mapError_ok_iff.mp (mapError_ok_iff.mp hCode), hEmpty⟩,
        mapError_ok_iff.mp hCall, hError⟩

/-- A checked system call succeeds exactly when its contract has code and the call stops cleanly.

It then returns the output of the call. -/
theorem checkedSystemCall_eq_ok_iff {out : SystemCallOutput} :
    checkedSystemCall env block target data = .ok out ↔
      (∃ code, (TransactionState.ofBlock block).getAccountCode target = .ok code ∧ code.size ≠ 0) ∧
        systemCall env block target data = .ok out ∧ out.error = none := by
  refine ⟨checkedSystemCall_ok, fun ⟨⟨code, hCode, hSize⟩, hCall, hError⟩ => ?_⟩
  simp [checkedSystemCall_unfold, hCode, hSize, hCall, hError, Except.mapError, bind, Except.bind,
    pure, Except.pure]

/-- A checked system call fails as an empty contract exactly when its contract has no code. -/
theorem checkedSystemCall_eq_systemContractEmpty_iff {address : Address} :
    checkedSystemCall env block target data = .error (.systemContractEmpty address) ↔
      address = target ∧
        ∃ code, (TransactionState.ofBlock block).getAccountCode target = .ok code ∧
          code.size = 0 := by
  rw [checkedSystemCall_unfold]
  cases hCode : (TransactionState.ofBlock block).getAccountCode target with
  | error e => simp [Except.mapError, bind, Except.bind]
  | ok code =>
    by_cases hSize : code.size = 0
    · have hEmpty := ByteArray.size_eq_zero_iff.mp hSize
      simp [hEmpty, Except.mapError, bind, Except.bind, throw, throwThe, MonadExceptOf.throw,
        eq_comm]
    · simp only [Except.mapError, bind, Except.bind, hSize, ↓reduceIte, Except.ok.injEq,
        exists_eq_left', and_false, iff_false]
      cases systemCall env block target data with
      | error e => simp
      | ok call =>
        simp only
        cases call.error <;> simp [throw, throwThe, MonadExceptOf.throw, pure, Except.pure]

/-- A checked system call fails with the error of its call exactly in one case.

Its contract has code, and the call stops with that error. -/
theorem checkedSystemCall_eq_systemCallFailed_iff {address : Address} {error : EvmError} :
    checkedSystemCall env block target data = .error (.systemCallFailed address error) ↔
      address = target ∧
        (∃ code, (TransactionState.ofBlock block).getAccountCode target = .ok code ∧
          code.size ≠ 0) ∧
        ∃ out, systemCall env block target data = .ok out ∧ out.error = some error := by
  rw [checkedSystemCall_unfold]
  cases hCode : (TransactionState.ofBlock block).getAccountCode target with
  | error e => simp [Except.mapError, bind, Except.bind]
  | ok code =>
    by_cases hSize : code.size = 0
    · have hEmpty := ByteArray.size_eq_zero_iff.mp hSize
      simp [hEmpty, Except.mapError, bind, Except.bind, throw, throwThe,
        MonadExceptOf.throw]
    · have hNe : code ≠ ByteArray.empty := fun h => hSize (ByteArray.size_eq_zero_iff.mpr h)
      simp only [Except.mapError, bind, Except.bind, hSize, ↓reduceIte, Except.ok.injEq,
        exists_eq_left']
      cases systemCall env block target data with
      | error e => simp
      | ok call =>
        simp only [Except.ok.injEq, exists_eq_left']
        cases call.error <;>
          simp [throw, throwThe, MonadExceptOf.throw, pure, Except.pure, eq_comm, hNe]

/-! ## A call that joins the body -/

/-- A call that joins the body is recorded by its builder.

Its writes join the block state, and the builder after the record is the new builder. -/
theorem BodyState.joinCall_eq_ok {body body' : BodyState} {tx : State.TransactionState}
    (h : body.joinCall tx = .ok body') :
    ∃ builder, body.accessListBuilder.recordCall tx = .ok builder ∧
      body' = ⟨tx.incorporateTxIntoBlock.blockState, builder⟩ := by
  unfold BodyState.joinCall at h
  obtain ⟨b, hb, h⟩ := bind_ok_iff.mp h
  cases h
  exact ⟨b, hb, rfl⟩

/-- Joining a call that only read its target keeps the block state and records that address. -/
theorem BodyState.joinCall_recordAccountRead (body : BodyState) (target : Address) :
    body.joinCall ((State.TransactionState.ofBlock body.blockState).recordAccountRead target) =
      .ok { body with accessListBuilder := body.accessListBuilder.modifyRecord target id } := by
  have hlist : ((∅ : Std.ExtTreeSet Address).insert target).toList = [target] := rfl
  simp [BodyState.joinCall, AccessListBuilder.recordCall, State.TransactionState.ofBlock,
    State.TransactionState.recordAccountRead, State.TransactionState.incorporateTxIntoBlock,
    Std.ExtTreeMap.foldl_eq_foldl_toList, Std.ExtTreeMap.foldlM_eq_foldlM_toList,
    Std.ExtTreeSet.foldl_eq_foldl_toList, Std.ExtTreeMap.toList_eq_nil_iff.mpr,
    Std.ExtTreeSet.toList_eq_nil_iff.mpr, hlist,
    bind, Except.bind, pure, Except.pure]

/-! ## The calls at the start of a block -/

/-- The system calls at the start of a block pass through one body between the two calls. -/
theorem startSystemCalls_eq_ok {parentHash : Hash32} {body body' : BodyState}
    -- The system calls at the start of the block turn the body `body` into the body `body'`.
    (h : startSystemCalls env parentHash body = .ok body') :
    -- Some body `mid` lies between the two calls.
    ∃ mid : BodyState,
      -- From Dencun, the call to the beacon roots contract on the body gives an output `out`.
      (∀ hDencun : .dencun ≤ fork, ∃ out,
        systemCall env body.blockState BEACON_ROOTS_ADDRESS
          ⟨(env.parentBeaconBlockRoot hDencun).toArray⟩ = .ok out ∧
        -- That call joins the body to give the body between.
        body.joinCall out.postState = .ok mid) ∧
      -- Before Dencun, the body between is the body at the start.
      (¬.dencun ≤ fork → mid = body) ∧
      -- From Pectra, the call to the history storage contract on the body between gives `out`.
      (.pectra ≤ fork → ∃ out,
        systemCall env mid.blockState HISTORY_STORAGE_ADDRESS ⟨parentHash.toArray⟩ = .ok out ∧
        -- That call joins the body between to give the body at the end.
        mid.joinCall out.postState = .ok body') ∧
      -- Before Pectra, the body at the end is the body between.
      (¬.pectra ≤ fork → body' = mid) := by
  -- The second call, from the body after the first.
  have second : ∀ mid : BodyState,
      (if Fork.pectra ≤ fork then do
          let out ← systemCall env mid.blockState HISTORY_STORAGE_ADDRESS ⟨parentHash.toArray⟩
          (mid.joinCall out.postState).mapError EvmError.state
        else pure mid) = .ok body' →
      (.pectra ≤ fork → ∃ out,
        systemCall env mid.blockState HISTORY_STORAGE_ADDRESS ⟨parentHash.toArray⟩ = .ok out ∧
        mid.joinCall out.postState = .ok body') ∧
      (¬.pectra ≤ fork → body' = mid) := by
    intro mid h
    split at h
    · rename_i hPectra
      obtain ⟨out, hOut, hJoin⟩ := bind_ok_iff.mp h
      exact ⟨fun _ => ⟨out, hOut, mapError_ok_iff.mp hJoin⟩, fun h => absurd hPectra h⟩
    · rename_i hPectra
      exact ⟨fun h => absurd h hPectra, fun _ => (Except.ok.inj h).symm⟩
  rw [startSystemCalls_unfold] at h
  dsimp only at h
  split at h
  · rename_i hDencun
    obtain ⟨out, hOut, h⟩ := bind_ok_iff.mp h
    obtain ⟨mid, hMid, h⟩ := bind_ok_iff.mp h
    exact ⟨mid, fun _ => ⟨out, hOut, mapError_ok_iff.mp hMid⟩, fun h => absurd hDencun h,
      second mid h⟩
  · rename_i hDencun
    obtain ⟨mid, hMid, h⟩ := bind_ok_iff.mp h
    cases hMid
    exact ⟨body, fun h => absurd h hDencun, fun _ => rfl, second _ h⟩

/-! ## The requests -/

/-- Reading a request contract with empty code rejects the block before joining any state. -/
theorem readRequest_of_empty {soFar : RequestsOutput} {requestContract : RequestContract}
    (hcode : (TransactionState.ofBlock soFar.body.blockState).getAccountCode
      requestContract.address = .ok .empty) :
    readRequest env soFar requestContract =
      .error (.systemContractEmpty requestContract.address) := by
  simp [readRequest_unfold, checkedSystemCall_of_size_eq_zero hcode rfl, bind, Except.bind]

/-- The call to one request contract must succeed on the body so far, and then joins it.

Its requests follow those read so far. -/
theorem readRequest_eq_ok {soFar next : RequestsOutput} {requestContract : RequestContract}
    -- Reading the requests of the contract after `soFar` gives `next`.
    (h : readRequest env soFar requestContract = .ok next) :
    -- Some output of the call to the contract satisfies the three parts below.
    ∃ callOutput,
      -- The checked call to the contract, on the body so far, succeeds.
      checkedSystemCall env soFar.body.blockState requestContract.address .empty =
        .ok callOutput ∧
      -- Its state joins the body, which gives the body of `next`.
      soFar.body.joinCall callOutput.postState = .ok next.body ∧
      -- Its requests follow those read so far.
      next.requestLists =
        soFar.requestLists ++ requestList requestContract.requestType callOutput.returnData := by
  rw [readRequest_unfold] at h
  obtain ⟨out, hOut, h⟩ := bind_ok_iff.mp h
  obtain ⟨body, hBody, h⟩ := bind_ok_iff.mp h
  cases h
  exact ⟨out, hOut, mapError_ok_iff.mp hBody, rfl⟩

/-- A list made by `requestList` holds its type byte first, then at least one byte. -/
theorem mem_requestList {requestType : RequestType} {r : ByteArray}
    (h : r ∈ requestList requestType data) :
    1 < r.size ∧ r.data[0]? = some requestType.toByte := by
  unfold requestList at h
  split at h
  · simp at h
  · rename_i hSize
    simp only [List.mem_singleton] at h
    subst h
    refine ⟨?_, ?_⟩
    · simp only [ByteArray.size_append]
      have : (ByteArray.mk #[requestType.toByte] : ByteArray).size = 1 := rfl
      omega
    · rfl

/-- The requests that a fold over request contracts adds come in the order of the contracts. -/
theorem foldlM_requests {contracts : List RequestContract}
    {start result : RequestsOutput}
    (h : contracts.foldlM (readRequest env) start = .ok result) :
    ∃ added, result.requestLists = start.requestLists ++ added ∧ (∀ r ∈ added, 1 < r.size) ∧
      (added.map (·.data[0]?)).Sublist ((contracts.map (·.requestType.toByte)).map some) := by
  induction contracts generalizing start with
  | nil =>
    simp only [List.foldlM_nil] at h
    cases h
    exact ⟨[], by simp, by simp, by simp⟩
  | cons contract rest ih =>
    simp only [List.foldlM_cons] at h
    obtain ⟨next, hNext, hRest⟩ := bind_ok_iff.mp h
    obtain ⟨out, -, -, hNext⟩ := readRequest_eq_ok hNext
    obtain ⟨added, hAdded, hSize, hSub⟩ := ih hRest
    refine ⟨requestList contract.requestType out.returnData ++ added, by simp [hAdded, hNext], ?_,
      ?_⟩
    · intro r hr
      rcases List.mem_append.mp hr with hr | hr
      · exact (mem_requestList hr).1
      · exact hSize r hr
    · simp only [List.map_append, List.map_cons]
      unfold requestList
      split
      · exact hSub.cons _
      · simp only [List.map_cons, List.map_nil, List.singleton_append]
        have : (ByteArray.mk #[contract.requestType.toByte] ++ out.returnData).data[0]? =
            some contract.requestType.toByte := rfl
        rw [this]
        exact hSub.cons_cons _

/-- The contracts that a block calls at its start are the beacon roots and history storage ones.

Each comes from its own fork. -/
theorem systemContracts_beforeTransactions :
    (systemContracts fork).filter (·.kind = .beforeTransactions) =
      [BEACON_ROOTS_CONTRACT, HISTORY_STORAGE_CONTRACT].filter (·.since ≤ fork) := by
  cases fork <;> rfl

/-- Before Pectra, a block calls no request contract. -/
theorem requestContracts_of_lt_pectra (h : fork < .pectra) : requestContracts fork = [] := by
  cases fork <;> first | rfl | exact absurd h (by decide)

/-- From Pectra, a block reads withdrawals, then consolidations, then from Glamsterdam builders.

From Heze, the two registration contracts of EIP-8483 follow. -/
theorem requestContracts_of_pectra
    -- The fork is Pectra or later.
    (h : .pectra ≤ fork) :
    -- The request contracts of the fork, each with its request type, are the list below.
    requestContracts fork =
      -- The withdrawal request contract comes first.
      { requestType := .withdrawal, address := WITHDRAWAL_REQUEST_PREDEPLOY_ADDRESS } ::
        -- The consolidation request contract comes second.
        { requestType := .consolidation, address := CONSOLIDATION_REQUEST_PREDEPLOY_ADDRESS } ::
          -- From Glamsterdam, the builder deposit contract and then the builder exit one follow.
          if .glamsterdam ≤ fork then
            [{ requestType := .builderDeposit, address := BUILDER_DEPOSIT_CONTRACT_ADDRESS },
              { requestType := .builderExit, address := BUILDER_EXIT_CONTRACT_ADDRESS }] ++
              -- From Heze, the validator registration contract and then the builder one follow.
              if .heze ≤ fork then
                [{ requestType := .validatorPqRegistration,
                    address := VALIDATOR_PQ_REGISTRATION_REQUEST_PREDEPLOY_ADDRESS },
                  { requestType := .builderPqRegistration,
                    address := BUILDER_PQ_REGISTRATION_REQUEST_PREDEPLOY_ADDRESS }]
              else []
          -- Before Glamsterdam, no other contract follows.
          else [] := by
  cases fork <;> first | rfl | exact absurd h (by decide)

/-- Before Pectra, a block reads no request and its body is unchanged. -/
theorem readRequests_of_lt_pectra {body : BodyState} (h : fork < .pectra) :
    readRequests env body = .ok { body, requestLists := [] } := by
  rw [readRequests_unfold, requestContracts_of_lt_pectra h]
  rfl

/-- A block calls each of its request contracts in turn, from no request. -/
theorem readRequests_of_pectra {body : BodyState} (_h : .pectra ≤ fork) :
    readRequests env body =
      (requestContracts fork).foldlM (readRequest env) { body, requestLists := [] } := rfl

/-- Empty code at a request contract rejects the requests of a block. -/
theorem readRequests_of_empty_after {body : BodyState} {pre post : List RequestContract}
    -- A request contract, and a body with the requests read so far.
    {requestContract : RequestContract} {mid : RequestsOutput}
    -- The block calls the contracts `pre`, then the contract, then the contracts `post`.
    (hsplit : requestContracts fork = pre ++ requestContract :: post)
    -- The calls to `pre` from the body with no request give `mid`, as an earlier failure would win.
    (hpre : pre.foldlM (readRequest env) { body, requestLists := [] } = .ok mid)
    -- The contract has no code in the block after those calls.
    (hcode : (TransactionState.ofBlock mid.body.blockState).getAccountCode
      requestContract.address = .ok .empty) :
    -- Reading the requests of the block fails with the error of empty code at that contract.
    readRequests env body = .error (.systemContractEmpty requestContract.address) := by
  rw [readRequests_unfold, hsplit, List.foldlM_append, hpre]
  simp [List.foldlM_cons, readRequest_of_empty hcode, bind, Except.bind]

/-- The requests of a block have data, and come in the order of their types, each at most once. -/
theorem readRequests_requests {body : BodyState} {result : RequestsOutput}
    -- Reading the requests of the block from the body gives `result`.
    (h : readRequests env body = .ok result) :
    -- Each list holds its type byte and at least one byte of data.
    (∀ r ∈ result.requestLists, 1 < r.size) ∧
      -- The type bytes keep the contract order: withdrawals 1, consolidations 2, each at most once.
      (result.requestLists.map (·.data[0]?)).Sublist
        (((requestContracts fork).map (·.requestType.toByte)).map some) := by
  -- From Glamsterdam only, by EIP-8282, builder deposits (type 3) then exits (type 4) follow.
  by_cases hPectra : .pectra ≤ fork
  · rw [readRequests_of_pectra hPectra] at h
    obtain ⟨added, hAdded, hSize, hSub⟩ := foldlM_requests h
    simp only [List.nil_append] at hAdded
    rw [hAdded]
    exact ⟨hSize, hSub⟩
  · rw [readRequests_of_lt_pectra (Nat.lt_of_not_le hPectra)] at h
    cases h
    simp

/-- A fold over request contracts adds the request lists of each call's return data, in order. -/
private theorem foldlM_requestLists {contracts : List RequestContract}
    {start result : RequestsOutput}
    -- The calls to `contracts` from `start` give `result`.
    (h : contracts.foldlM (readRequest env) start = .ok result) :
    -- One return data per contract exists, with the two properties below.
    ∃ returnData : List ByteArray, returnData.length = contracts.length ∧
      -- The fold adds the request lists of each contract and its return data, in order.
      result.requestLists = start.requestLists ++
        (List.zipWith (fun c d => requestList c.requestType d) contracts returnData).flatten ∧
      -- The return data at index `j` is that of the call to contract `j` after those before it.
      ∀ j (hj : j < contracts.length), ∃ mid out,
        -- The calls to the contracts before index `j`, from `start`, give `mid`.
        (contracts.take j).foldlM (readRequest env) start = .ok mid ∧
        -- The checked call to contract `j`, on the body of `mid`, gives `out`.
        checkedSystemCall env mid.body.blockState contracts[j].address .empty = .ok out ∧
        -- Its return data is the entry at index `j`.
        returnData[j]? = some out.returnData := by
  induction contracts generalizing start with
  | nil =>
    simp only [List.foldlM_nil] at h
    cases h
    exact ⟨[], rfl, by simp, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
  | cons contract rest ih =>
    rw [List.foldlM_cons] at h
    obtain ⟨next, hNext, hRest⟩ := bind_ok_iff.mp h
    obtain ⟨first, hFirst, -, hLists⟩ := readRequest_eq_ok hNext
    obtain ⟨returnData, hLength, hResult, hCalls⟩ := ih hRest
    refine ⟨first.returnData :: returnData, by simp [hLength], ?_, fun j hj => ?_⟩
    · rw [hResult, hLists, List.zipWith_cons_cons, List.flatten_cons, List.append_assoc]
    · cases j with
      | zero => exact ⟨start, first, rfl, hFirst, rfl⟩
      | succ j =>
        obtain ⟨mid, out, hMid, hOut, hData⟩ := hCalls j (Nat.lt_of_succ_lt_succ hj)
        refine ⟨mid, out, ?_, hOut, hData⟩
        rw [List.take_succ_cons, List.foldlM_cons, hNext]
        exact hMid

/-- The requests of a block are the request lists of its contract calls, in contract order. -/
theorem readRequests_requestLists {body : BodyState} {result : RequestsOutput}
    -- Reading the requests of the block from the body gives `result`.
    (h : readRequests env body = .ok result) :
    -- One return data per request contract of the fork exists, with the two properties below.
    ∃ returnData : List ByteArray, returnData.length = (requestContracts fork).length ∧
      -- The request lists are those of each contract and its return data, in contract order.
      result.requestLists = (List.zipWith (fun c d => requestList c.requestType d)
        (requestContracts fork) returnData).flatten ∧
      -- The return data at index `j` is that of the call to contract `j`, as the block runs it.
      ∀ j (hj : j < (requestContracts fork).length), ∃ mid out,
        -- The calls to the contracts before index `j`, from the body with no request, give `mid`.
        ((requestContracts fork).take j).foldlM (readRequest env) { body, requestLists := [] } =
          .ok mid ∧
        -- The checked call to contract `j`, on the body of `mid`, gives `out`.
        checkedSystemCall env mid.body.blockState (requestContracts fork)[j].address .empty =
          .ok out ∧
        -- Its return data is the entry at index `j`.
        returnData[j]? = some out.returnData := by
  rw [readRequests_unfold] at h
  obtain ⟨returnData, hLength, hResult, hCalls⟩ := foldlM_requestLists h
  exact ⟨returnData, hLength, by rw [hResult, List.nil_append], hCalls⟩

/-- From Pectra up to BPO5, a block reads the withdrawal and consolidation requests only. -/
theorem requestContracts_types_of_lt_glamsterdam (hpectra : .pectra ≤ fork)
    (h : fork < .glamsterdam) :
    (requestContracts fork).map (·.requestType) =
      [RequestType.withdrawal, RequestType.consolidation] := by
  cases fork <;> first | rfl | exact absurd h (by decide) | exact absurd hpectra (by decide)

/-- At Glamsterdam, a block reads the request types with bytes 1 to 4, in ascending order. -/
theorem requestContracts_types_of_glamsterdam (h : .glamsterdam ≤ fork) (hHeze : fork < .heze) :
    (requestContracts fork).map (·.requestType) =
      [RequestType.withdrawal, .consolidation, .builderDeposit, .builderExit] := by
  cases fork <;> first | rfl | exact absurd h (by decide) | exact absurd hHeze (by decide)

/-- From Heze, a block reads the request types with bytes 1 to 6, in ascending order. -/
theorem requestContracts_types_of_heze (h : .heze ≤ fork) :
    (requestContracts fork).map (·.requestType) =
      [RequestType.withdrawal, .consolidation, .builderDeposit, .builderExit,
        .validatorPqRegistration, .builderPqRegistration] := by
  cases fork <;> first | rfl | exact absurd h (by decide)

/-- A Heze block calls the system contracts of a Glamsterdam block, then the two of EIP-8483.

So Heze adds the two registration contracts and changes no earlier system call. -/
theorem systemContracts_heze :
    systemContracts .heze =
      systemContracts .glamsterdam ++
        [VALIDATOR_PQ_REGISTRATION_CONTRACT, BUILDER_PQ_REGISTRATION_CONTRACT] :=
  rfl

/-- The requests of a block, after its transactions and withdrawals. -/
theorem blockRequests_eq_ok {depositContract : Address} {body : BodyState} {logs : List Log}
    -- A body with a list of requests.
    {result : RequestsOutput}
    -- The requests of the block, from the body and the logs, give `result`.
    (h : blockRequests depositContract env body logs = .ok result) :
    -- Before Pectra, the body stays as it was and there is no request.
    (¬.pectra ≤ fork → result = { body, requestLists := [] }) ∧
      -- From Pectra, some deposit data `deposits` and some read requests `read` exist.
      (.pectra ≤ fork → ∃ deposits read,
        -- The deposits come from the logs of the deposit contract.
        depositRequests depositContract logs = .ok deposits ∧
        -- Each request contract is called in turn, from the body with no request, giving `read`.
        (requestContracts fork).foldlM (readRequest env) { body, requestLists := [] } = .ok read ∧
        -- The deposits come first, then the requests of the contracts.
        result =
          { read with requestLists := requestList .deposit deposits ++ read.requestLists }) := by
  rw [blockRequests_unfold] at h
  refine ⟨fun hPectra => ?_, fun hPectra => ?_⟩
  · simp only [hPectra, ↓reduceIte] at h
    exact (Except.ok.inj h).symm
  · simp only [hPectra, ↓reduceIte] at h
    obtain ⟨deposits, hDeposits, h⟩ := bind_ok_iff.mp h
    obtain ⟨read, hRead, h⟩ := bind_ok_iff.mp h
    rw [readRequests_of_pectra hPectra] at hRead
    exact ⟨deposits, read, mapError_ok_iff.mp hDeposits, hRead, (Except.ok.inj h).symm⟩

/-- From Pectra, a failed read of the request contracts prevents success.

The error returned may be another one, such as that of the deposits. -/
theorem blockRequests_ne_ok_of_readRequests_error {depositContract : Address} {body : BodyState}
    {logs : List Log} {result : RequestsOutput} {error : BlockError}
    (hfork : .pectra ≤ fork) (hread : readRequests env body = .error error) :
    blockRequests depositContract env body logs ≠ .ok result := by
  intro h
  obtain ⟨_, read, _, hr, _⟩ := (blockRequests_eq_ok h).2 hfork
  rw [← readRequests_of_pectra hfork, hread] at hr
  cases hr

end EthLib.Execution.Blocks
