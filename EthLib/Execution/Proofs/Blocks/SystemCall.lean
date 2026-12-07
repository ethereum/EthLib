module

public import EthLib.Base.Except
public import EthLib.Base.Proofs.MapM
public import EthLib.Execution.Blocks.SystemCall
public import EthLib.Execution.Blocks.Transition
public import EthLib.Execution.Proofs.Blocks.Unfold
public import EthLib.Execution.Proofs.State.Tracker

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

variable {fork : Fork} {env : BlockEnvironment fork} {block : BlockState} {target : Address}
  {data : ByteArray} {created : Std.ExtTreeSet Address}

/-! ## The call -/

/-- A system call has 30,000,000 gas at every fork. -/
theorem gas_systemMessage : (systemMessage env created target data).gas = 30000000 := rfl

/-- Up to BPO5, a system call has no reservoir of state gas. -/
theorem systemReservoir_of_lt_glamsterdam (h : fork < .glamsterdam) : systemReservoir fork = 0 := by
  have hpre : ¬fork ≥ .glamsterdam := Nat.not_le_of_lt h
  simp only [systemReservoir, gasSchedule, hpre, ↓reduceIte]

/-- From Glamsterdam, a system call has the state gas of 16 new slots: 1,566,720. -/
theorem systemReservoir_of_glamsterdam (h : .glamsterdam ≤ fork) :
    systemReservoir fork = 1566720 := by
  simp only [systemReservoir, gasSchedule, h, ↓reduceIte]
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
    systemCall env block created target data =
      (processMessageCall (Meter := Nat) env.chainId.toNat (systemMessage env created target data)
        (.ofBlock block) Substate.empty).map fun out => ⟨out.state, out.output, out.error⟩ := by
  have hpre : ¬fork ≥ .glamsterdam := Nat.not_le_of_lt h
  simp only [systemCall_unfold, hpre, ↓reduceIte, systemSubstate_of_lt_glamsterdam h]
  cases processMessageCall (Meter := Nat) env.chainId.toNat (systemMessage env created target data)
    (.ofBlock block) Substate.empty <;> rfl

/-- From Glamsterdam, a system call runs its message with the meter of EIP-8037.

It starts with the accesses of a transaction from the system address, with no access list. -/
theorem systemCall_of_glamsterdam (h : .glamsterdam ≤ fork) :
    systemCall env block created target data =
      (processMessageCall (Meter := StateGasMeter) env.chainId.toNat
        (systemMessage env created target data) (.ofBlock block) (systemSubstate env target)).map
          fun out => ⟨out.state, out.output, out.error⟩ := by
  simp only [systemCall_unfold, h, ↓reduceIte]
  cases processMessageCall (Meter := StateGasMeter) env.chainId.toNat
    (systemMessage env created target data) (.ofBlock block) (systemSubstate env target) <;> rfl

/-- A checked system call to a contract with no code makes the block invalid. -/
theorem checkedSystemCall_of_size_eq_zero {code : ByteArray}
    (hCode : codeAt block target = .ok code) (hEmpty : code.size = 0) :
    checkedSystemCall env block created target data = .error (.systemContractEmpty target) := by
  simp [checkedSystemCall_unfold, hCode, hEmpty, Except.mapError, bind, Except.bind, throw,
    throwThe, MonadExceptOf.throw]

/-- A checked system call that succeeds calls a contract with code, and stops with no error. -/
theorem checkedSystemCall_ok {out : SystemCallOutput}
    (h : checkedSystemCall env block created target data = .ok out) :
    (∃ code, codeAt block target = .ok code ∧ code.size ≠ 0) ∧
      systemCall env block created target data = .ok out ∧ out.error = none := by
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
      exact ⟨⟨code, mapError_ok_iff.mp hCode, hEmpty⟩, mapError_ok_iff.mp hCall, hError⟩

/-- A checked system call succeeds exactly when its contract has code and the call stops cleanly.

It then returns the output of the call. -/
theorem checkedSystemCall_eq_ok_iff {out : SystemCallOutput} :
    checkedSystemCall env block created target data = .ok out ↔
      (∃ code, codeAt block target = .ok code ∧ code.size ≠ 0) ∧
        systemCall env block created target data = .ok out ∧ out.error = none := by
  refine ⟨checkedSystemCall_ok, fun ⟨⟨code, hCode, hSize⟩, hCall, hError⟩ => ?_⟩
  simp [checkedSystemCall_unfold, hCode, hSize, hCall, hError, Except.mapError, bind, Except.bind,
    pure, Except.pure]

/-- A checked system call fails as an empty contract exactly when its contract has no code. -/
theorem checkedSystemCall_eq_systemContractEmpty_iff {address : Address} :
    checkedSystemCall env block created target data = .error (.systemContractEmpty address) ↔
      address = target ∧ ∃ code, codeAt block target = .ok code ∧ code.size = 0 := by
  rw [checkedSystemCall_unfold]
  cases hCode : codeAt block target with
  | error e => simp [Except.mapError, bind, Except.bind]
  | ok code =>
    by_cases hSize : code.size = 0
    · have hEmpty := ByteArray.size_eq_zero_iff.mp hSize
      simp [hEmpty, Except.mapError, bind, Except.bind, throw, throwThe, MonadExceptOf.throw,
        eq_comm]
    · simp only [Except.mapError, bind, Except.bind, hSize, ↓reduceIte, Except.ok.injEq,
        exists_eq_left', and_false, iff_false]
      cases systemCall env block created target data with
      | error e => simp
      | ok call =>
        simp only
        cases call.error <;> simp [throw, throwThe, MonadExceptOf.throw, pure, Except.pure]

/-- A checked system call fails with the error of its call exactly in one case.

Its contract has code, and the call stops with that error. -/
theorem checkedSystemCall_eq_systemCallFailed_iff {address : Address} {error : EvmError} :
    checkedSystemCall env block created target data = .error (.systemCallFailed address error) ↔
      address = target ∧ (∃ code, codeAt block target = .ok code ∧ code.size ≠ 0) ∧
        ∃ out, systemCall env block created target data = .ok out ∧ out.error = some error := by
  rw [checkedSystemCall_unfold]
  cases hCode : codeAt block target with
  | error e => simp [Except.mapError, bind, Except.bind]
  | ok code =>
    by_cases hSize : code.size = 0
    · have hEmpty := ByteArray.size_eq_zero_iff.mp hSize
      simp [hEmpty, Except.mapError, bind, Except.bind, throw, throwThe,
        MonadExceptOf.throw]
    · have hNe : code ≠ ByteArray.empty := fun h => hSize (ByteArray.size_eq_zero_iff.mpr h)
      simp only [Except.mapError, bind, Except.bind, hSize, ↓reduceIte, Except.ok.injEq,
        exists_eq_left']
      cases systemCall env block created target data with
      | error e => simp
      | ok call =>
        simp only [Except.ok.injEq, exists_eq_left']
        cases call.error <;>
          simp [throw, throwThe, MonadExceptOf.throw, pure, Except.pure, eq_comm, hNe]

/-! ## A call that joins the body -/

/-- A call that joins the body is recorded by its builder.

Its writes join the block state, and the builder after the record is the new builder. -/
theorem BodyState.join_eq_ok {body body' : BodyState} {tx : State.TransactionState}
    (h : body.join tx = .ok body') :
    ∃ builder, body.builder.recordTransaction tx = .ok builder ∧
      body' = ⟨tx.incorporateTxIntoBlock.parent, builder, body.created ∪ tx.createdAccounts⟩ := by
  unfold BodyState.join at h
  obtain ⟨b, hb, h⟩ := bind_ok_iff.mp h
  cases h
  exact ⟨b, hb, rfl⟩

/-- Joining a call that only read its target keeps the block and records that address.

The position keeps its created accounts, since the call created none. -/
theorem BodyState.join_recordAccountRead (body : BodyState) (target : Address) :
    body.join ((State.TransactionState.ofBlock body.block).recordAccountRead target) =
      .ok { body with builder := body.builder.record target id } := by
  have hlist : ((∅ : Std.ExtTreeSet Address).insert target).toList = [target] := rfl
  have hunion : body.created ∪ ∅ = body.created :=
    Std.ExtTreeSet.ext_mem fun _ => by simp [Std.ExtTreeSet.mem_union_iff]
  simp [BodyState.join, AccessListBuilder.recordTransaction, State.TransactionState.ofBlock,
    State.TransactionState.recordAccountRead, State.TransactionState.incorporateTxIntoBlock,
    Std.ExtTreeMap.foldl_eq_foldl_toList, Std.ExtTreeMap.foldlM_eq_foldlM_toList,
    Std.ExtTreeSet.foldl_eq_foldl_toList, Std.ExtTreeMap.toList_eq_nil_iff.mpr,
    Std.ExtTreeSet.toList_eq_nil_iff.mpr, hlist, hunion,
    bind, Except.bind, pure, Except.pure]

/-! ## The nonces of EIP-8253 -/

/-- A property of states that each write of a nonce of 1 keeps holds after the writes of a list. -/
theorem bumpNonces_induction {P : State.TransactionState → Prop} {block : State.BlockState}
    {accounts : List Address} {tx : State.TransactionState}
    (start : P (.ofBlock block))
    (step : ∀ tx tx' address, P tx →
      tx.modifyState fork address (fun account => .ok { account with nonce := 1 }) = .ok tx' →
      P tx')
    (h : bumpNonces fork block accounts = .ok tx) : P tx := by
  unfold bumpNonces at h
  generalize State.TransactionState.ofBlock block = tx0 at start h
  induction accounts generalizing tx0 with
  | nil => cases h; exact start
  | cons address rest ih =>
    rw [List.foldlM_cons] at h
    obtain ⟨tx1, h1, h⟩ := bind_ok_iff.mp h
    exact ih tx1 (step _ _ _ start h1) h

/-- After the writes of a list, a listed account has nonce 1, and every other field stays.

Every account outside the list stays. -/
theorem getAccount_bumpNonces {block : State.BlockState} {accounts : List Address}
    {tx : State.TransactionState} (h : bumpNonces fork block accounts = .ok tx)
    (address : Address) :
    tx.getAccount address =
      if address ∈ accounts then
        { (State.TransactionState.ofBlock block).getAccount address with nonce := 1 }
      else (State.TransactionState.ofBlock block).getAccount address := by
  unfold bumpNonces at h
  generalize State.TransactionState.ofBlock block = tx0 at h
  induction accounts generalizing tx0 with
  | nil =>
    cases h
    simp
  | cons first rest ih =>
    rw [List.foldlM_cons] at h
    obtain ⟨tx1, h1, h⟩ := bind_ok_iff.mp h
    obtain ⟨account, hf, hself, hother⟩ := State.TransactionState.modifyState_eq_ok h1
    cases hf
    rw [ih tx1 h]
    by_cases ha : address = first
    · subst ha
      simp [hself]
    · simp only [hother address ha, List.mem_cons, ha, false_or]

/-- The writes of the nonces of a list never fail. -/
theorem bumpNonces_ne_error {block : State.BlockState} {accounts : List Address}
    {e : State.StateError} : bumpNonces fork block accounts ≠ .error e := by
  unfold bumpNonces
  generalize State.TransactionState.ofBlock block = tx0
  induction accounts generalizing tx0 with
  | nil => simp [pure, Except.pure]
  | cons first rest ih =>
    rw [List.foldlM_cons]
    intro h
    rcases Base.bind_eq_error h with h | ⟨tx1, -, h⟩
    · exact absurd (State.TransactionState.modifyState_eq_error.mp h) (by simp)
    · exact ih tx1 h

/-- At a block that lists no account, the bump keeps the body. -/
theorem bumpBody_of_isEmpty {body : BodyState} (h : env.zeroNonceAccounts.isEmpty = true) :
    bumpBody env body = .ok body := by
  simp [bumpBody, h, pure, Except.pure]

/-- The bump keeps the body, or joins to it the writes of the nonces of the listed accounts. -/
theorem bumpBody_eq_ok {body body' : BodyState} (h : bumpBody env body = .ok body') :
    body' = body ∨ ∃ tx, bumpNonces fork body.block env.zeroNonceAccounts = .ok tx ∧
      body.join tx = .ok body' := by
  unfold bumpBody at h
  split at h
  · cases h
    exact .inl rfl
  · obtain ⟨tx, htx, h⟩ := bind_ok_iff.mp h
    exact .inr ⟨tx, htx, h⟩

/-! ## The calls at the start of a block -/

/-- The system calls at the start of a block pass through the bump, then one body between them.

The bump is the change of EIP-8253, which keeps the body at every block but the fork block. -/
theorem startSystemCalls_eq_ok {parentHash : Hash32} {body0 body' : BodyState}
    (h : startSystemCalls env parentHash body0 = .ok body') :
    ∃ body mid : BodyState, bumpBody env body0 = .ok body ∧
      -- From Dencun, the beacon roots contract runs on the body.
      --
      -- Its call joins the body to give the body between.
      (∀ hDencun : .dencun ≤ fork, ∃ out,
        systemCall env body.block body.created BEACON_ROOTS_ADDRESS
          ⟨(env.parentBeaconBlockRoot hDencun).toArray⟩ = .ok out ∧
        body.join out.state = .ok mid) ∧
      -- Before Dencun, the body between is the body at the start.
      (¬.dencun ≤ fork → mid = body) ∧
      -- From Pectra, the history storage contract runs on the body between.
      --
      -- Its call joins that body to give the body at the end.
      (.pectra ≤ fork → ∃ out,
        systemCall env mid.block mid.created HISTORY_STORAGE_ADDRESS ⟨parentHash.toArray⟩ =
          .ok out ∧
        mid.join out.state = .ok body') ∧
      -- Before Pectra, the body at the end is the body between.
      (¬.pectra ≤ fork → body' = mid) := by
  -- The second call, from the body after the first.
  have second : ∀ mid : BodyState,
      (if Fork.pectra ≤ fork then do
          let out ← systemCall env mid.block mid.created HISTORY_STORAGE_ADDRESS
            ⟨parentHash.toArray⟩
          (mid.join out.state).mapError EvmError.state
        else pure mid) = .ok body' →
      (.pectra ≤ fork → ∃ out,
        systemCall env mid.block mid.created HISTORY_STORAGE_ADDRESS ⟨parentHash.toArray⟩ =
          .ok out ∧
        mid.join out.state = .ok body') ∧
      (¬.pectra ≤ fork → body' = mid) := by
    intro mid h
    split at h
    · rename_i hPectra
      obtain ⟨out, hOut, hJoin⟩ := bind_ok_iff.mp h
      exact ⟨fun _ => ⟨out, hOut, mapError_ok_iff.mp hJoin⟩, fun h => absurd hPectra h⟩
    · rename_i hPectra
      exact ⟨fun h => absurd h hPectra, fun _ => (Except.ok.inj h).symm⟩
  rw [startSystemCalls_unfold] at h
  obtain ⟨body, hBump, h⟩ := bind_ok_iff.mp h
  have hBump := mapError_ok_iff.mp hBump
  dsimp only at h
  split at h
  · rename_i hDencun
    obtain ⟨out, hOut, h⟩ := bind_ok_iff.mp h
    obtain ⟨mid, hMid, h⟩ := bind_ok_iff.mp h
    exact ⟨body, mid, hBump, fun _ => ⟨out, hOut, mapError_ok_iff.mp hMid⟩,
      fun h => absurd hDencun h, second mid h⟩
  · rename_i hDencun
    obtain ⟨mid, hMid, h⟩ := bind_ok_iff.mp h
    cases hMid
    exact ⟨body, body, hBump, fun h => absurd h hDencun, fun _ => rfl, second _ h⟩

/-! ## The requests -/

/-- Reading a request contract with empty code rejects the block before joining any state. -/
theorem readRequest_of_empty {state : BodyState × List ByteArray} {contract : UInt8 × Address}
    (hcode : codeAt state.1.block contract.2 = .ok .empty) :
    readRequest env state contract = .error (.systemContractEmpty contract.2) := by
  simp [readRequest_unfold, checkedSystemCall_of_size_eq_zero hcode rfl, bind, Except.bind]

/-- The call to one request contract must succeed on the body so far, and then joins it.

Its requests follow those read so far. -/
theorem readRequest_eq_ok {state state' : BodyState × List ByteArray}
    {contract : UInt8 × Address} (h : readRequest env state contract = .ok state') :
    ∃ out, checkedSystemCall env state.1.block state.1.created contract.2 .empty = .ok out ∧
      state.1.join out.state = .ok state'.1 ∧
      state'.2 = state.2 ++ requestList contract.1 out.output := by
  rw [readRequest_unfold] at h
  obtain ⟨out, hOut, h⟩ := bind_ok_iff.mp h
  obtain ⟨body, hBody, h⟩ := bind_ok_iff.mp h
  cases h
  exact ⟨out, hOut, mapError_ok_iff.mp hBody, rfl⟩

/-- A list made by `requestList` holds its type byte first, then at least one byte. -/
theorem mem_requestList {type : UInt8} {r : ByteArray} (h : r ∈ requestList type data) :
    1 < r.size ∧ r.data[0]? = some type := by
  unfold requestList at h
  split at h
  · simp at h
  · rename_i hSize
    simp only [List.mem_singleton] at h
    subst h
    refine ⟨?_, ?_⟩
    · simp only [ByteArray.size_append]
      have : (⟨#[type]⟩ : ByteArray).size = 1 := rfl
      omega
    · rfl

/-- The requests that a fold over request contracts adds come in the order of the contracts. -/
theorem foldlM_requests {contracts : List (UInt8 × Address)} {start : BodyState × List ByteArray}
    {result : BodyState × List ByteArray}
    (h : contracts.foldlM (readRequest env) start = .ok result) :
    ∃ added, result.2 = start.2 ++ added ∧ (∀ r ∈ added, 1 < r.size) ∧
      (added.map (·.data[0]?)).Sublist ((contracts.map Prod.fst).map some) := by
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
    refine ⟨requestList contract.1 out.output ++ added, by simp [hAdded, hNext], ?_, ?_⟩
    · intro r hr
      rcases List.mem_append.mp hr with hr | hr
      · exact (mem_requestList hr).1
      · exact hSize r hr
    · simp only [List.map_append, List.map_cons]
      unfold requestList
      split
      · exact hSub.cons _
      · simp only [List.map_cons, List.map_nil, List.singleton_append]
        have : (⟨#[contract.1]⟩ ++ out.output : ByteArray).data[0]? = some contract.1 := rfl
        rw [this]
        exact hSub.cons_cons _

/-- The contracts that a block calls at its start are the beacon roots and history storage ones.

Each comes from its own fork. -/
theorem systemContracts_start :
    (systemContracts fork).filter (·.kind = .start) =
      [BEACON_ROOTS_CONTRACT, HISTORY_STORAGE_CONTRACT].filter (·.since ≤ fork) := by
  cases fork <;> rfl

/-- Before Pectra, a block calls no request contract. -/
theorem requestContracts_of_lt_pectra (h : fork < .pectra) : requestContracts fork = [] := by
  cases fork <;> first | rfl | exact absurd h (by decide)

/-- From Pectra, a block reads withdrawals, then consolidations, then from Glamsterdam builders.

From Hegotá, it then reads the PQ registrations of validators, then those of builders. -/
theorem requestContracts_of_pectra (h : .pectra ≤ fork) :
    requestContracts fork =
      (WITHDRAWAL_REQUEST_TYPE, WITHDRAWAL_REQUEST_PREDEPLOY_ADDRESS) ::
        (CONSOLIDATION_REQUEST_TYPE, CONSOLIDATION_REQUEST_PREDEPLOY_ADDRESS) ::
          ((if .glamsterdam ≤ fork then
            [(BUILDER_DEPOSIT_REQUEST_TYPE, BUILDER_DEPOSIT_CONTRACT_ADDRESS),
              (BUILDER_EXIT_REQUEST_TYPE, BUILDER_EXIT_CONTRACT_ADDRESS)]
          else []) ++
          if .hegota ≤ fork then
            [(PQ_VALIDATOR_REGISTRATION_REQUEST_TYPE,
                PQ_VALIDATOR_REGISTRATION_REQUEST_PREDEPLOY_ADDRESS),
              (PQ_BUILDER_REGISTRATION_REQUEST_TYPE,
                PQ_BUILDER_REGISTRATION_REQUEST_PREDEPLOY_ADDRESS)]
          else []) := by
  cases fork <;> first | rfl | exact absurd h (by decide)

/-- Before Pectra, a block reads no request and its body is unchanged. -/
theorem readRequests_of_lt_pectra {body : BodyState} (h : fork < .pectra) :
    readRequests env body = .ok (body, []) := by
  rw [readRequests_unfold, requestContracts_of_lt_pectra h]
  rfl

/-- A block calls each of its request contracts in turn, from no request. -/
theorem readRequests_of_pectra {body : BodyState} (_h : .pectra ≤ fork) :
    readRequests env body = (requestContracts fork).foldlM (readRequest env) (body, []) := rfl

/-- Empty code at a request contract rejects the requests of a block. -/
theorem readRequests_of_empty_after {body : BodyState} {pre post : List (UInt8 × Address)}
    {contract : UInt8 × Address} {mid : BodyState × List ByteArray}
    -- The block calls the contracts `pre`, then the contract, then the contracts `post`.
    (hsplit : requestContracts fork = pre ++ contract :: post)
    -- The calls to the contracts before it succeed, since an earlier failure takes precedence.
    (hpre : pre.foldlM (readRequest env) (body, []) = .ok mid)
    -- The contract has no code in the block after those calls.
    (hcode : codeAt mid.1.block contract.2 = .ok .empty) :
    readRequests env body = .error (.systemContractEmpty contract.2) := by
  rw [readRequests_unfold, hsplit, List.foldlM_append, hpre]
  simp [List.foldlM_cons, readRequest_of_empty hcode, bind, Except.bind]

/-- The requests of a block have data, and come in the order of their types, each at most once.

Withdrawals, of type 1, come before consolidations, of type 2. -/
theorem readRequests_requests {body : BodyState} {result : BodyState × List ByteArray}
    (h : readRequests env body = .ok result) :
    -- Each list holds its type byte and at least one byte of data.
    (∀ r ∈ result.2, 1 < r.size) ∧
      -- From Glamsterdam, by EIP-8282, builder deposits (type 3) then exits (type 4) follow.
      --
      -- Before Glamsterdam no builder type comes.
      --
      -- From Hegotá, by EIP-8483, PQ registrations of validators (type 5) then builders (6) follow.
      (result.2.map (·.data[0]?)).Sublist (((requestContracts fork).map Prod.fst).map some) := by
  by_cases hPectra : .pectra ≤ fork
  · rw [readRequests_of_pectra hPectra] at h
    obtain ⟨added, hAdded, hSize, hSub⟩ := foldlM_requests h
    simp only [List.nil_append] at hAdded
    rw [hAdded]
    exact ⟨hSize, hSub⟩
  · rw [readRequests_of_lt_pectra (Nat.lt_of_not_le hPectra)] at h
    cases h
    simp

/-- From Pectra up to BPO5, a block reads the withdrawal and consolidation requests only. -/
theorem requestContracts_types_of_lt_glamsterdam (hpectra : .pectra ≤ fork)
    (h : fork < .glamsterdam) :
    (requestContracts fork).map Prod.fst =
      [WITHDRAWAL_REQUEST_TYPE, CONSOLIDATION_REQUEST_TYPE] := by
  cases fork <;> first | rfl | exact absurd h (by decide) | exact absurd hpectra (by decide)

/-- From Glamsterdam up to Hegotá, a block reads the request types 1 to 4, in ascending order. -/
theorem requestContracts_types_of_glamsterdam (h : .glamsterdam ≤ fork) (early : fork < .hegota) :
    (requestContracts fork).map Prod.fst = [1, 2, 3, 4] := by
  cases fork <;> first | rfl | exact absurd h (by decide) | exact absurd early (by decide)

/-- From Hegotá, a block reads the request types 1 to 6, in ascending order.

Types 5 and 6 are the PQ registrations of EIP-8483. -/
theorem requestContracts_types_of_hegota (h : .hegota ≤ fork) :
    (requestContracts fork).map Prod.fst = [1, 2, 3, 4, 5, 6] := by
  cases fork <;> first | rfl | exact absurd h (by decide)

/-- The requests of a block, after its transactions and withdrawals. -/
theorem blockRequests_eq_ok {depositContract : Address} {body : BodyState} {logs : List Log}
    {result : BodyState × List ByteArray}
    (h : blockRequests depositContract env body logs = .ok result) :
    -- Before Pectra, the body stays as it was and there is no request.
    (¬.pectra ≤ fork → result = (body, [])) ∧
      -- From Pectra, the deposits come from the logs, and each request contract is called in turn.
      (.pectra ≤ fork → ∃ deposits read,
        depositRequests depositContract logs = .ok deposits ∧
        (requestContracts fork).foldlM (readRequest env) (body, []) = .ok read ∧
        -- The deposits come first, then the requests of the contracts.
        result = (read.1, requestList DEPOSIT_REQUEST_TYPE deposits ++ read.2)) := by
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
    {logs : List Log} {result : BodyState × List ByteArray} {error : BlockError}
    (hfork : .pectra ≤ fork) (hread : readRequests env body = .error error) :
    blockRequests depositContract env body logs ≠ .ok result := by
  intro h
  obtain ⟨_, read, _, hr, _⟩ := (blockRequests_eq_ok h).2 hfork
  rw [← readRequests_of_pectra hfork, hread] at hr
  cases hr

end EthLib.Execution.Blocks
