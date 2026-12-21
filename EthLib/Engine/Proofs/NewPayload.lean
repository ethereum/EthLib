module

public import EthLib.Engine.NewPayload
public import EthLib.Engine.Proofs.Block
public import EthLib.Engine.Proofs.Json
import EthLib.Base.Proofs.Toolchain.JsonBasic
import EthLib.Execution.Proofs.Rpc.Json
import EthLib.Execution.Proofs.Blocks.SystemCall
import EthLib.Execution.Proofs.Blocks.Transition
import EthLib.Base.Proofs.CodeInjective

/-!
# Proofs: the checks of `engine_newPayload`

A fork has a version of the method exactly when it is from Paris on.

The decoders read back its parameters at a version that takes their fork, within their bounds.

Without its parent's state, a payload is never valid.

With it, a payload is valid exactly when the method gives back its block and the state after it.
-/

public section

namespace EthLib.Engine

open EthLib.Base
open EthLib.Execution.Blocks (BlockChain RecentBlock stateTransition MAX_EXTRA_DATA_BYTES)
open EthLib.Execution.Blocks (BodyState Log blockRequests blockRequests_eq_ok readRequests_of_pectra
  readRequests_requests requestList mem_requestList requestContracts
  requestContracts_types_of_lt_glamsterdam requestContracts_types_of_glamsterdam
  requestContracts_types_of_hegota)
open EthLib.Execution.Evm (BlockEnvironment)
open EthLib.Serialization.JsonRpc (fields hasExactly)
open EthLib.Cryptography.Kzg (VersionedHash)

/-- Two errors with one code come from one constructor. -/
theorem EngineError.code_injective (e₁ e₂ : EngineError) (h : e₁.code = e₂.code) :
    e₁.ctorIdx = e₂.ctorIdx := by
  code_injective EngineError.code

/-- Two reasons with one code come from one constructor. -/
theorem PayloadError.code_injective (e₁ e₂ : PayloadError) (h : e₁.code = e₂.code) :
    e₁.ctorIdx = e₂.ctorIdx := by
  code_injective PayloadError.code

/-- Some version of the method takes a fork exactly when the fork is from Paris to Glamsterdam. -/
theorem exists_acceptsNewPayloadFork_iff (fork : Fork) :
    (∃ version, acceptsNewPayloadFork version fork = true) ↔ .paris ≤ fork ∧ fork < .hegota := by
  constructor
  · rintro ⟨version, h⟩
    revert h
    unfold acceptsNewPayloadFork
    split <;> cases fork <;> decide
  · intro ⟨hLow, hHigh⟩
    cases fork <;> first
      | exact absurd hLow (by decide)
      | exact absurd hHigh (by decide)
      | exact ⟨1, rfl⟩
      | exact ⟨2, rfl⟩
      | exact ⟨3, rfl⟩
      | exact ⟨4, rfl⟩
      | exact ⟨5, rfl⟩

/-- Version 5 of the method takes exactly Glamsterdam. -/
theorem acceptsNewPayloadFork_five_iff (fork : Fork) : acceptsNewPayloadFork 5 fork = true ↔ fork =
    .glamsterdam := by
  simp [acceptsNewPayloadFork]

/-- A version takes a fork exactly when its parameters are those of the fork.

Versions 3 to 5 start at the forks that add their parameters: Dencun, Pectra and Glamsterdam.

Each ends where the next one starts, and version 5 ends after Glamsterdam.

Version 2 takes Paris and Shapella, and version 1 Paris alone. -/
theorem acceptsNewPayloadFork_eq_true_iff (version : Nat) (fork : Fork) :
    acceptsNewPayloadFork version fork = true ↔
      1 ≤ version ∧ version ≤ 5 ∧ .paris ≤ fork ∧ fork < .hegota ∧
        (version = 1 → fork < .shapella) ∧ (3 ≤ version ↔ .dencun ≤ fork) ∧
        (4 ≤ version ↔ .pectra ≤ fork) ∧ (5 ≤ version ↔ .glamsterdam ≤ fork) := by
  match version with
  | 0 | 1 | 2 | 3 | 4 | 5 => cases fork <;> decide
  | n + 6 => simp [acceptsNewPayloadFork]

/-- The payload decoder of version 5 rejects a payload without its block access list.

The error is an invalid parameter, as step 2 of `engine_newPayloadV5` asks. -/
theorem payloadParam_five_of_not_mem {j : Lean.Json} {fs : List (String × Lean.Json)}
    (hfs : fields "payload" j = .ok fs) (hmiss : "blockAccessList" ∉ fs.map Prod.fst) :
    payloadParam 5 j = .error (.invalidParams "payload: not the fields of version 4") := by
  -- No field has the name of the list, so the payload does not have the fields of version 4.
  have hany : (fs.any fun field => field.1 == "blockAccessList") = false := by
    rw [List.any_eq_false]
    intro field hmem heq
    exact hmiss (List.mem_map.mpr ⟨field, hmem, by simpa using heq⟩)
  have hfields : hasExactly fs Json.payloadFieldsV4 = false := by
    simp [hasExactly, Json.payloadFieldsV4, Json.amsterdamFields, hany]
  simp [payloadParam, Json.payloadV4, hfs, hfields, bind, Except.bind]

/-- Below version 5, the payload decodes exactly as a structure of a version that the method takes.

Version 1 takes structure version 1, version 2 takes 1 or 2, and versions 3 and 4 take 3.

No access list or slot comes with it. -/
theorem payloadParam_eq_ok_iff_of_lt {version : Nat} {j : Lean.Json}
    {r : Json.AnyPayload × Option (ByteArray × UInt64)} (hv : version < 5) :
    payloadParam version j = .ok r ↔
      Json.anyPayload j = .ok r.1 ∧ acceptsNewPayloadStructure version r.1.version = true ∧
          r.2 = none := by
  obtain ⟨any, extra⟩ := r
  have hlt : ¬ version ≥ 5 := by omega
  simp only [payloadParam, hlt, ↓reduceIte]
  constructor
  · intro h
    obtain ⟨a, ha, h⟩ := bind_ok_iff.mp h
    -- A structure version that the method does not take fails with an invalid parameter.
    by_cases hs : acceptsNewPayloadStructure version a.version = true
    · simp only [hs, ↓reduceIte, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨ha, hs, rfl⟩
    · simp [hs, bind, Except.bind] at h
  · rintro ⟨ha, hs, rfl⟩
    simp [ha, hs, bind, Except.bind, pure, Except.pure]

/-- From version 5, the payload decodes exactly as a payload of version 4.

Its access list and its slot come with it. -/
theorem payloadParam_eq_ok_iff_of_le {version : Nat} {j : Lean.Json}
    {r : Json.AnyPayload × Option (ByteArray × UInt64)} (hv : 5 ≤ version) :
    payloadParam version j = .ok r ↔
      ∃ blockAccessList slotNumber, Json.payloadV4 j = .ok (r.1, blockAccessList, slotNumber) ∧
        r.2 = some (blockAccessList, slotNumber) := by
  obtain ⟨any, extra⟩ := r
  have hge : version ≥ 5 := hv
  simp only [payloadParam, hge, ↓reduceIte]
  constructor
  · intro h
    obtain ⟨⟨a, bal, slot⟩, ha, h⟩ := bind_ok_iff.mp h
    cases h
    exact ⟨bal, slot, ha, rfl⟩
  · rintro ⟨bal, slot, ha, rfl⟩
    simp [ha, bind, Except.bind, pure, Except.pure]

/-- A list passes the check exactly when two conditions hold.

Each request has more than one byte, so its first byte is its type.

The types strictly increase along the list, with gaps between them allowed. -/
theorem validRequests_iff : ∀ {requests : List ByteArray},
    validRequests requests = true ↔
      (∀ r ∈ requests, 1 < r.size) ∧ (requests.map fun r => r[0]!).Pairwise (· < ·)
  | [] => by simp [validRequests]
  | [r] => by simp [validRequests]
  | r :: s :: rest => by
    have ih := @validRequests_iff (s :: rest)
    -- A request of more than one byte has a first byte, its type.
    by_cases hr : 1 < r.size
    · by_cases hs : 1 < s.size
      · have hr0 : r[0]? = some r[0]! := by
          rw [getElem!_def, getElem?_pos r 0 (by omega)]
        have hs0 : s[0]? = some s[0]! := by
          rw [getElem!_def, getElem?_pos s 0 (by omega)]
        simp only [validRequests, hr0, hs0, hr, hs, decide_true, Bool.true_and,
          Bool.and_eq_true, decide_eq_true_eq, ih]
        simp only [List.forall_mem_cons, List.map_cons, List.pairwise_cons, List.mem_map,
          forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, hr, hs, true_and]
        constructor
        · rintro ⟨hab, hSize, hTail, hPair⟩
          exact ⟨hSize, ⟨hab, fun t ht => UInt8.lt_trans hab (hTail t ht)⟩, hTail, hPair⟩
        · rintro ⟨hSize, ⟨hab, -⟩, hTail, hPair⟩
          exact ⟨hab, hSize, hTail, hPair⟩
      · simp only [validRequests]
        constructor
        · intro h
          split at h
          · simp [hs] at h
          · exact absurd h (by simp)
        · rintro ⟨hSize, -⟩
          exact absurd (hSize s (by simp)) hs
    · simp only [validRequests]
      constructor
      · intro h
        split at h
        · simp [hr] at h
        · exact absurd h (by simp)
      · rintro ⟨hSize, -⟩
        exact absurd (hSize r (by simp)) hr

/-- At every fork, the requests that a block collects pass the request check of the Engine API.

Before Pectra they are empty.

The check is that of [`engine_newPayloadV4`][v4] and its later versions.

[v4]: https://github.com/ethereum/execution-apis/blob/074c220c6a19b89f5c75642c23a44e036c35a60c/src/engine/prague.md#engine_newpayloadv4 -/
theorem validRequests_of_blockRequests {fork : Fork} {depositContract : Address}
    {env : BlockEnvironment fork} {body body' : BodyState} {logs : List Log}
    {requests : List ByteArray}
    (h : blockRequests depositContract env body logs =
      .ok { body := body', requestLists := requests }) :
    validRequests requests = true := by
  obtain ⟨hBeforePectra, hFromPectra⟩ := blockRequests_eq_ok h
  by_cases hPectra : .pectra ≤ fork
  · obtain ⟨deposits, read, -, hRead, hResult⟩ := hFromPectra hPectra
    obtain ⟨hReadSize, hReadTypes⟩ :=
      readRequests_requests ((readRequests_of_pectra hPectra).trans hRead)
    have hRequests : requests = requestList RequestType.deposit deposits ++ read.requestLists :=
      congrArg (·.requestLists) hResult
    subst requests
    have hSize :
        ∀ r ∈ requestList RequestType.deposit deposits ++ read.requestLists, 1 < r.size := by
      intro r hr
      rcases List.mem_append.mp hr with hr | hr
      · exact (mem_requestList hr).1
      · exact hReadSize r hr
    refine validRequests_iff.mpr ⟨hSize, ?_⟩
    -- The Engine list omits entries with empty data, as does the header commitment of EIP-7685.
    have hTypes :
        ((requestList RequestType.deposit deposits ++ read.requestLists).map (·.data[0]?)).Sublist
          (some RequestType.deposit.toByte ::
            ((requestContracts fork).map (·.requestType.toByte)).map some) := by
      rw [List.map_append]
      by_cases hEmpty : deposits.size = 0
      · simpa only [requestList, ite_eq_left hEmpty, List.map_nil, List.nil_append] using
          hReadTypes.cons (some RequestType.deposit.toByte)
      · let deposit : ByteArray := ByteArray.mk #[RequestType.deposit.toByte] ++ deposits
        have hDeposit : requestList RequestType.deposit deposits = [deposit] := by
          simp [requestList, hEmpty, deposit]
        have hMem : deposit ∈ requestList RequestType.deposit deposits := by simp [hDeposit]
        rw [hDeposit, List.map_cons, List.map_nil, List.singleton_append, (mem_requestList hMem).2]
        exact hReadTypes.cons_cons _
    have hTypeOrder :
        ((RequestType.deposit.toByte ::
          (requestContracts fork).map (·.requestType.toByte)).map some).Pairwise
          (· < ·) := by
      have hBytes : (requestContracts fork).map (·.requestType.toByte) =
          ((requestContracts fork).map (·.requestType)).map RequestType.toByte := by
        rw [List.map_map]; rfl
      rw [hBytes, List.pairwise_map]
      simp only [Option.some_lt_some]
      by_cases hHegota : .hegota ≤ fork
      · rw [requestContracts_types_of_hegota hHegota]
        decide
      by_cases hGlamsterdam : .glamsterdam ≤ fork
      · rw [requestContracts_types_of_glamsterdam hGlamsterdam (Nat.lt_of_not_le hHegota)]
        decide
      · rw [requestContracts_types_of_lt_glamsterdam hPectra (Nat.lt_of_not_le hGlamsterdam)]
        decide
    have hIncreasing := hTypeOrder.sublist hTypes
    -- Every emitted request has a first byte, so the order of the optional bytes is their order.
    have hFirst : (requestList RequestType.deposit deposits ++ read.requestLists).map (·.data[0]?) =
        (requestList RequestType.deposit deposits ++ read.requestLists).map
          (fun r => some r[0]!) := by
      refine List.map_congr_left fun r hr => ?_
      have hPos : 0 < r.data.size := Nat.lt_trans Nat.zero_lt_one (hSize r hr)
      rw [getElem!_def, getElem?_pos r 0 hPos, Array.getElem?_eq_getElem hPos]
      rfl
    rw [hFirst, List.pairwise_map] at hIncreasing
    rw [List.pairwise_map]
    simpa only [Option.some_lt_some] using hIncreasing
  · have hRequests : requests = [] := congrArg (·.requestLists) (hBeforePectra hPectra)
    rw [hRequests]
    rfl

/-- Request lists that pass the check have strictly increasing types. -/
theorem pairwise_of_validRequests {requests : List ByteArray}
    (h : validRequests requests = true) :
    requests.Pairwise fun r s => ∃ a b, r[0]? = some a ∧ s[0]? = some b ∧ a < b := by
  obtain ⟨hSize, hTypes⟩ := validRequests_iff.mp h
  rw [List.pairwise_map] at hTypes
  refine List.Pairwise.imp_of_mem (fun {r s} hr hs hlt => ⟨r[0]!, s[0]!, ?_, ?_, hlt⟩) hTypes
  · rw [getElem!_def, getElem?_pos r 0 (by have := hSize r hr; omega)]
  · rw [getElem!_def, getElem?_pos s 0 (by have := hSize s hs; omega)]

/-- Each request of a list that passes the check has more than one byte: its type and its data. -/
theorem size_of_validRequests {requests : List ByteArray} (h : validRequests requests = true) :
    ∀ r ∈ requests, 1 < r.size :=
  (validRequests_iff.mp h).1

/-- Request lists that pass the check have distinct types, their first bytes.

Each request has a first byte, so no type here is a default value. -/
theorem nodup_types_of_validRequests {requests : List ByteArray}
    (h : validRequests requests = true) : (requests.map fun r => r[0]!).Nodup :=
  (validRequests_iff.mp h).2.imp UInt8.ne_of_lt

/-! ## The parameters of the checks -/

/-- Decoded parameters are an array of as many values as the version takes, none of them null. -/
private theorem params_of_newPayloadParams_ok {version : Nat} {params : Lean.Json}
    {x : Json.AnyPayload × Option (ByteArray × UInt64) × Option (List VersionedHash) ×
      Option Hash32 × Option (List ByteArray)}
    (h : newPayloadParams version params = .ok x) :
    ∃ items : Array Lean.Json, params = .arr items ∧ items.size = newPayloadParamCount version ∧
      ∀ j ∈ items, j.isNull = false := by
  cases params with
  | arr items =>
    refine ⟨items, rfl, ?_⟩
    by_cases hc : (items.toList.length == newPayloadParamCount version) = true ∧
        (items.toList.all fun x => !x.isNull) = true
    · simp only [List.all_eq_true, Bool.not_eq_true', beq_iff_eq] at hc
      exact ⟨by simpa using hc.1, fun j hj => hc.2 j (by simpa using hj)⟩
    · unfold newPayloadParams at h
      rw [bind_ok_iff] at h
      obtain ⟨l, hl, h⟩ := h
      cases hl
      -- Reduce without inlining the join points of the do block, so the check is the outer `if`.
      dsimp -zeta only at h
      rw [ite_eq_right hc, bind_ok_iff] at h
      -- A failed check is an error, never a result.
      obtain ⟨_, hInvalid, -⟩ := h
      cases hInvalid
  -- Any other JSON value is not an array, so the read fails at once.
  | _ => cases h

/-- Without a JSON-RPC error, the parameters are an array of the values of the version.

None of them is null. -/
theorem params_of_checkNewPayload_ok {config : ChainConfig} {version : Nat} {params : Lean.Json}
    {r : Except RejectedPayload (CheckedBlock version)}
    (h : checkNewPayload config version params = .ok r) :
    ∃ items : Array Lean.Json, params = .arr items ∧ items.size = newPayloadParamCount version ∧
      ∀ j ∈ items, j.isNull = false := by
  unfold checkNewPayload at h
  obtain ⟨_, hx, -⟩ := bind_ok_iff.mp h
  exact params_of_newPayloadParams_ok hx

/-! ## A payload that fails the checks -/

/-- When the checks fail, the latest valid hash is null; the version and reason set the status. -/
private theorem status_cases_of_checkNewPayload {config : ChainConfig} {version : Nat}
    -- The parameters, the status and the reason of the failure.
    {params : Lean.Json} {status : PayloadStatus} {reason : PayloadError}
    -- The payload fails the checks before execution with that status and that reason.
    (h : checkNewPayload config version params =
      .ok (.error { payloadStatus := status, reason := reason })) :
    -- The latest valid hash is null.
    status.latestValidHash = none ∧
      -- Either the status is an invalid block hash.
      (status.status = .invalidBlockHash ∧
          -- In that case the version is 1 and the reason is a wrong block hash.
          (version = 1 ∧ ∃ expected computed, reason = .wrongBlockHash expected computed) ∨
        -- Or the status is invalid.
        status.status = .invalid ∧
          -- In that case the version is not 1, or the reason is not a wrong block hash.
          ¬(version = 1 ∧ ∃ expected computed, reason = .wrongBlockHash expected computed)) := by
  unfold checkNewPayload at h
  -- The decoded parameters stay free; each later check is walked step by step.
  obtain ⟨⟨any, amsterdam, hashes, beaconRoot, requests⟩, -, h⟩ := bind_ok_iff.mp h
  dsimp only at h
  -- Walk every step: a failing step contradicts the result, and each value read is kept.
  repeat' (first
    | (cases h; done)
    | (obtain ⟨_, step, h⟩ := bind_ok_iff.mp h
       first | cases step | obtain ⟨_, -, rfl⟩ := map_ok_iff.mp step | skip)
    | split at h)
  -- Only a wrong block hash at version 1 has that status; every other case is invalid.
  all_goals
    cases h
    first
      | exact ⟨rfl, .inl ⟨rfl, ‹version = 1›, _, _, rfl⟩⟩
      | (refine ⟨rfl, .inr ⟨rfl, ?_⟩⟩
         rintro ⟨hv, a, b, he⟩
         first
           | exact ‹¬version = 1› hv
           | solve_by_elim
           | (cases he; done))
      | ((by_cases hv : version = 1 <;> simp [hv]) <;> done)

/-- A payload that fails the checks is invalid, or has an invalid block hash at version 1.

At any other version, its status is invalid.

Its latest valid hash is null. -/
theorem status_of_checkNewPayload {config : ChainConfig} {version : Nat} {params : Lean.Json}
    {status : PayloadStatus} {reason : PayloadError}
    (h : checkNewPayload config version params =
      .ok (.error { payloadStatus := status, reason := reason })) :
    status.latestValidHash = none ∧
      (status.status = .invalid ∨ status.status = .invalidBlockHash ∧ version = 1) := by
  obtain ⟨hn, ⟨hs, hv, -⟩ | ⟨hs, -⟩⟩ := status_cases_of_checkNewPayload h
  · exact ⟨hn, .inr ⟨hs, hv⟩⟩
  · exact ⟨hn, .inl hs⟩

/-- A failed check answers an invalid block hash exactly for a wrong block hash at version 1. -/
theorem invalidBlockHash_iff_of_checkNewPayload {config : ChainConfig} {version : Nat}
    {params : Lean.Json} {status : PayloadStatus} {reason : PayloadError}
    (h : checkNewPayload config version params =
      .ok (.error { payloadStatus := status, reason := reason })) :
    status.status = .invalidBlockHash ↔
      version = 1 ∧ ∃ expected computed, reason = .wrongBlockHash expected computed := by
  obtain ⟨-, ⟨hs, hw⟩ | ⟨hs, hw⟩⟩ := status_cases_of_checkNewPayload h
  · exact iff_of_true hs hw
  · rw [hs]
    exact iff_of_false (by simp) hw

/-- Without the parent's state, a payload is never valid, and its latest valid hash is null.

It is syncing with no reason when it passes the checks, and invalid with a reason otherwise.

The status of an invalid block hash comes only at version 1. -/
theorem status_of_newPayloadWithoutState {config : ChainConfig} {version : Nat}
    {params : Lean.Json} {status : PayloadStatus} {reason : Option PayloadError}
    -- The method without a state answers the status `status` and the reason `reason`.
    (h : newPayloadWithoutState config version params =
      .ok { payloadStatus := status, reason := reason }) :
    -- The latest valid hash is null.
    status.latestValidHash = none ∧
      -- Either the status is syncing, with no reason.
      (status.status = .syncing ∧ reason = none ∨
        -- Or it is invalid, or an invalid block hash at version 1, with a reason.
        (status.status = .invalid ∨ status.status = .invalidBlockHash ∧ version = 1) ∧
          reason.isSome) := by
  unfold newPayloadWithoutState at h
  cases hc : checkNewPayload config version params with
  | error e => simp [hc, bind, Except.bind] at h
  | ok r =>
    cases r with
    | error p =>
      obtain ⟨st, re⟩ := p
      simp only [hc, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨hn, hs⟩ := status_of_checkNewPayload hc
      exact ⟨hn, .inr ⟨hs, rfl⟩⟩
    | ok _ =>
      simp only [hc, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨rfl, .inl ⟨rfl, rfl⟩⟩

/-! ## The status on a chain that holds the parent -/

/-- A payload that gives back a block and a state is valid. -/
theorem of_newPayloadOnChain_some {transition : TransitionConfiguration}
    -- The parent's total difficulty, the chain, the version and the parameters.
    {totalDifficulty : Nat} {chain : BlockChain} {version : Nat} {params : Lean.Json}
    -- The status, the reason, the block and the state that the method gives back.
    {status : PayloadStatus} {reason : Option PayloadError} {block : RecentBlock}
    {post : Execution.State.State}
    -- On the chain, the method gives back a block and the state after it.
    (h : newPayloadOnChain transition totalDifficulty chain version params =
      .ok
        { payloadStatus := status
          reason := reason
          imported := some { block := block, postState := post } }) :
    -- The status is valid.
    status.status = .valid ∧
      -- The payload passed the checks before execution, as a checked block.
      ∃ checked, checkNewPayload chain.config version params = .ok (.ok checked) ∧
        -- The block passed the transition, without the seal check, to that state.
        stateTransition chain checked.block false = .ok post ∧
        -- The block given back has the fork and the header of the checked block, with no ommers.
        block = ⟨checked.fork, checked.block.header, []⟩ := by
  unfold newPayloadOnChain at h
  cases hC : checkNewPayload chain.config version params with
  | error e => simp [hC, bind, Except.bind] at h
  | ok r =>
    cases r with
    | error p => simp [hC, bind, Except.bind, pure, Except.pure] at h
    | ok checked =>
      simp only [hC, bind, Except.bind] at h
      split at h
      · split at h
        · split at h
          · split at h
            · rename_i post' hRun
              simp only [pure, Except.pure, Except.ok.injEq] at h
              obtain ⟨rfl, -, rfl, rfl⟩ := h
              exact ⟨rfl, checked, rfl, hRun, rfl⟩
            · simp [pure, Except.pure] at h
            · simp [pure, Except.pure] at h
          · simp [pure, Except.pure] at h
        · simp [pure, Except.pure] at h
      · simp [pure, Except.pure] at h

/-- A payload that gives back a block and a state has a parent that passes the terminal check. -/
theorem passesTerminalCheck_of_newPayloadOnChain_some {transition : TransitionConfiguration}
    -- The parent's total difficulty, the chain, the version and the parameters.
    {totalDifficulty : Nat} {chain : BlockChain} {version : Nat} {params : Lean.Json}
    -- The status, the reason, the block and the state that the method gives back.
    {status : PayloadStatus} {reason : Option PayloadError} {block : RecentBlock}
    {post : Execution.State.State}
    -- On the chain, the method gives back a block and the state after it.
    (h : newPayloadOnChain transition totalDifficulty chain version params =
      .ok
        { payloadStatus := status
          reason := reason
          imported := some { block := block, postState := post } }) :
    -- The chain has a last recent block, the parent.
    ∃ parent, chain.recent.getLast? = some parent ∧
      -- The parent passes the terminal check: it is no proof of work block that is not terminal.
      passesTerminalCheck transition totalDifficulty parent = true := by
  unfold newPayloadOnChain at h
  cases hC : checkNewPayload chain.config version params with
  | error e => simp [hC, bind, Except.bind] at h
  | ok r =>
    cases r with
    | error p => simp [hC, bind, Except.bind, pure, Except.pure] at h
    | ok checked =>
      cases hL : chain.recent.getLast? with
      | none => simp [hC, hL, bind, Except.bind, pure, Except.pure] at h
      | some parent =>
        refine ⟨parent, rfl, ?_⟩
        cases hT : passesTerminalCheck transition totalDifficulty parent
        · simp only [hC, hL, hT, bind, Except.bind] at h
          split at h <;> simp [pure, Except.pure] at h
        · rfl

/-- A payload on a chain is valid exactly when a block and a state come back.

So a valid answer always comes from a block that passed the state transition. -/
theorem valid_iff_of_newPayloadOnChain {transition : TransitionConfiguration}
    {totalDifficulty : Nat} {chain : BlockChain} {version : Nat} {params : Lean.Json}
    {status : PayloadStatus} {reason : Option PayloadError}
    {next : Option ImportedPayload}
    (h : newPayloadOnChain transition totalDifficulty chain version params =
      .ok { payloadStatus := status, reason := reason, imported := next }) :
    status.status = .valid ↔ ∃ block post, next = some { block := block, postState := post } := by
  constructor
  · intro hValid
    unfold newPayloadOnChain at h
    cases hC : checkNewPayload chain.config version params with
    | error e => simp [hC, bind, Except.bind] at h
    | ok r =>
      cases r with
      | error p =>
        -- A payload that fails the checks is invalid, never valid.
        obtain ⟨st, re⟩ := p
        simp only [hC, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h
        obtain ⟨rfl, -, -⟩ := h
        rcases (status_of_checkNewPayload hC).2 with hs | ⟨hs, -⟩ <;> rw [hs] at hValid <;>
          cases hValid
      | ok checked =>
        simp only [hC, bind, Except.bind] at h
        -- Every answer of the execution is syncing or invalid, except the one with a block.
        repeat' split at h
        all_goals simp only [pure, Except.pure, Except.ok.injEq] at h
        all_goals obtain ⟨rfl, -, rfl⟩ := h
        all_goals first | exact ⟨_, _, rfl⟩ | cases hValid
  · rintro ⟨block, post, rfl⟩
    exact (of_newPayloadOnChain_some h).1

/-- A payload that passes the checks before execution is syncing without its parent. -/
theorem newPayloadOnChain_of_not_parent {transition : TransitionConfiguration}
    -- The parent's total difficulty, the chain, the version and the parameters.
    {totalDifficulty : Nat} {chain : BlockChain} {version : Nat} {params : Lean.Json}
    -- The block that the checks give.
    {checked : CheckedBlock version}
    -- The payload passes the checks before execution, with that block.
    (hCheck : checkNewPayload chain.config version params = .ok (.ok checked))
    -- The chain has no last block, or its last block is not the parent the payload names.
    (hParent : ∀ parent, chain.recent.getLast? = some parent →
      parent.header.hash ≠ .ok checked.block.header.parentHash) :
    -- The status is syncing, with no latest valid hash, no reason, and no block or state.
    newPayloadOnChain transition totalDifficulty chain version params =
      .ok
        { payloadStatus := { status := .syncing, latestValidHash := none }
          reason := none
          imported := none } := by
  cases hLast : chain.recent.getLast? with
  | none => simp [newPayloadOnChain, hCheck, hLast, bind, Except.bind, pure, Except.pure]
  | some parent =>
    have hHash := hParent parent hLast
    cases hP : parent.header.hash <;>
      simp_all [newPayloadOnChain, bind, Except.bind, pure, Except.pure, Except.toOption]

/-- A payload whose active fork this version does not take fails as an unsupported fork.

The parameters must decode, and the requests must pass their check, which comes first. -/
theorem checkNewPayload_eq_error_of_not_acceptsNewPayloadFork {config : ChainConfig} {version : Nat}
    {params : Lean.Json} {any : Json.AnyPayload} {amsterdam hashes beacon requests} {fork : Fork}
    (hDecode : newPayloadParams version params = .ok (any, amsterdam, hashes, beacon, requests))
    (hValid : ∀ rs, requests = some rs → validRequests rs = true)
    (hFork : config.activeFork any.common.blockNumber.toNat any.common.timestamp.toNat = some fork)
    (hNot : acceptsNewPayloadFork version fork = false) :
    checkNewPayload config version params = .error (.unsupportedFork (some fork)) := by
  have hn : ¬acceptsNewPayloadFork version fork = true := by simp [hNot]
  unfold checkNewPayload
  rw [hDecode]
  -- The requests pass their check, then the version refuses the active fork.
  cases requests with
  | none =>
    dsimp only [bind, Except.bind]
    rw [hFork]
    exact dite_eq_right hn
  | some rs =>
    dsimp only [bind, Except.bind]
    rw [ite_eq_left (hValid rs rfl), hFork]
    exact dite_eq_right hn

/-- On a chain, a payload at a fork this version does not take fails as an unsupported fork. -/
theorem newPayloadOnChain_eq_error_of_not_acceptsNewPayloadFork
    -- The transition configuration, the parent's total difficulty and the chain.
    {transition : TransitionConfiguration} {totalDifficulty : Nat} {chain : BlockChain}
    -- The version and the parameters.
    {version : Nat} {params : Lean.Json}
    -- The decoded payload, its access list and slot, hashes, root and requests, and a fork.
    {any : Json.AnyPayload} {amsterdam hashes beacon requests} {fork : Fork}
    -- The parameters decode to those values.
    (hDecode : newPayloadParams version params = .ok (any, amsterdam, hashes, beacon, requests))
    -- The request lists, when given, pass their check of size and order.
    (hValid : ∀ rs, requests = some rs → validRequests rs = true)
    -- The fork is the active fork at the number and the timestamp of the payload.
    (hFork : chain.config.activeFork any.common.blockNumber.toNat any.common.timestamp.toNat =
      some fork)
    -- The version does not take payloads of that fork.
    (hNot : acceptsNewPayloadFork version fork = false) :
    -- The method fails with an unsupported fork error that names the fork.
    newPayloadOnChain transition totalDifficulty chain version params =
      .error (.unsupportedFork (some fork)) := by
  unfold newPayloadOnChain
  rw [checkNewPayload_eq_error_of_not_acceptsNewPayloadFork hDecode hValid hFork hNot]
  rfl

/-- A payload from Hegotá fails as an unsupported fork: EthLib's method has no version for it.

The one version for Hegotá in the Engine API takes an inclusion list.

Heze, the consensus side of Hegotá, holds no inclusion list. -/
theorem newPayloadOnChain_eq_error_of_hegota_le {transition : TransitionConfiguration}
    {totalDifficulty : Nat} {chain : BlockChain} {version : Nat} {params : Lean.Json}
    {any : Json.AnyPayload} {amsterdam hashes beacon requests} {fork : Fork}
    (hDecode : newPayloadParams version params = .ok (any, amsterdam, hashes, beacon, requests))
    (hValid : ∀ rs, requests = some rs → validRequests rs = true)
    (hFork : chain.config.activeFork any.common.blockNumber.toNat any.common.timestamp.toNat =
      some fork)
    (hHegota : .hegota ≤ fork) :
    newPayloadOnChain transition totalDifficulty chain version params =
      .error (.unsupportedFork (some fork)) := by
  -- No version takes a fork from Hegotá.
  have hNot : acceptsNewPayloadFork version fork = false := by
    cases ha : acceptsNewPayloadFork version fork
    · rfl
    · exact absurd ((exists_acceptsNewPayloadFork_iff fork).mp ⟨version, ha⟩).2
        (Nat.not_lt.mpr hHegota)
  exact newPayloadOnChain_eq_error_of_not_acceptsNewPayloadFork hDecode hValid hFork hNot

/-- A payload that passes the checks is invalid on a parent that is not terminal. -/
theorem newPayloadOnChain_of_not_terminal {transition : TransitionConfiguration}
    -- The parent's total difficulty, the chain, the version and the parameters.
    {totalDifficulty : Nat} {chain : BlockChain} {version : Nat} {params : Lean.Json}
    -- The block that the checks give, and the parent.
    {checked : CheckedBlock version} {parent : RecentBlock}
    -- The payload passes the checks before execution, with that block.
    (hCheck : checkNewPayload chain.config version params = .ok (.ok checked))
    -- The parent is the last recent block of the chain.
    (hParent : chain.recent.getLast? = some parent)
    -- The hash of the parent is the parent hash of the block.
    (hHash : parent.header.hash = .ok checked.block.header.parentHash)
    -- The parent is from before Paris, a block of proof of work.
    (hPow : parent.fork < .paris)
    -- The total difficulty is less than the parent's difficulty, or the parent is not terminal.
    (hTerminal : parent.header.difficulty ≤ totalDifficulty → isTerminalPowBlock transition
      totalDifficulty (totalDifficulty - parent.header.difficulty) = false) :
    -- The status is invalid with the zero latest valid hash, as payload validation step 2 asks.
    newPayloadOnChain transition totalDifficulty chain version params =
      -- The reason is an invalid terminal block at the parent hash, and no block or state comes.
      .ok
        { payloadStatus := { status := .invalid, latestValidHash := some 0 }
          reason := some (.invalidTerminalBlock checked.block.header.parentHash)
          imported := none } := by
  have hFail : passesTerminalCheck transition totalDifficulty parent = false := by
    have hp : decide (Fork.paris ≤ parent.fork) = false := decide_eq_false (Nat.not_le.mpr hPow)
    rw [passesTerminalCheck, hp, Bool.false_or]
    by_cases hd : parent.header.difficulty ≤ totalDifficulty
    · rw [hTerminal hd, Bool.and_false]
    · simp [hd]
  simp [newPayloadOnChain, hCheck, hParent, hHash, hFail, bind, Except.bind, pure, Except.pure,
    Except.toOption]

/-- A payload that passes the checks is valid on its parent when its block passes the transition. -/
theorem newPayloadOnChain_of_stateTransition_ok {transition : TransitionConfiguration}
    -- The parent's total difficulty, the chain and the version.
    {totalDifficulty : Nat} {chain : BlockChain} {version : Nat}
    -- The parameters, the block that the checks give, and the parent.
    {params : Lean.Json} {checked : CheckedBlock version} {parent : RecentBlock}
    -- The state after the block.
    {post : Execution.State.State}
    -- The payload passes the checks before execution, with that block.
    (hCheck : checkNewPayload chain.config version params = .ok (.ok checked))
    -- The parent is the last recent block of the chain.
    (hParent : chain.recent.getLast? = some parent)
    -- The hash of the parent is the parent hash of the block.
    (hHash : parent.header.hash = .ok checked.block.header.parentHash)
    -- The parent passes the terminal block check.
    (hTerminal : passesTerminalCheck transition totalDifficulty parent = true)
    -- The block passes the transition, without the seal check, to the state `post`.
    (hRun : stateTransition chain checked.block false = .ok post) :
    -- The status is valid, with the block hash of the payload as latest valid hash, and no reason.
    newPayloadOnChain transition totalDifficulty chain version params =
      .ok
        { payloadStatus :=
            { status := .valid, latestValidHash := checked.block.header.hash.toOption }
          reason := none
          -- The method gives back the block, with no ommers, and the state `post`.
          imported := some
            { block := { fork := checked.fork, header := checked.block.header, ommers := [] }
              postState := post } } := by
  simp [newPayloadOnChain, hCheck, hParent, hHash, hTerminal, hRun, bind, Except.bind, pure,
    Except.pure, Except.toOption]

/-- A payload that passes the checks is invalid on its parent if its block fails the transition. -/
theorem newPayloadOnChain_of_stateTransition_error {transition : TransitionConfiguration}
    -- The parent's total difficulty, the chain and the version.
    {totalDifficulty : Nat} {chain : BlockChain} {version : Nat}
    -- The parameters, the block that the checks give, and the parent.
    {params : Lean.Json} {checked : CheckedBlock version} {parent : RecentBlock}
    -- The error of the transition.
    {e : Execution.Blocks.BlockError}
    -- The payload passes the checks before execution, with that block.
    (hCheck : checkNewPayload chain.config version params = .ok (.ok checked))
    -- The parent is the last recent block of the chain.
    (hParent : chain.recent.getLast? = some parent)
    -- The hash of the parent is the parent hash of the block.
    (hHash : parent.header.hash = .ok checked.block.header.parentHash)
    -- The parent passes the terminal block check.
    (hTerminal : passesTerminalCheck transition totalDifficulty parent = true)
    -- The block fails the transition, without the seal check, with the error `e`.
    (hRun : stateTransition chain checked.block false = .error e)
    -- The error is not an abort.
    (hAbort : ∀ cause, e ≠ .aborted cause) :
    -- The status is invalid; its latest valid hash is the parent hash, or zero before Paris.
    newPayloadOnChain transition totalDifficulty chain version params =
      .ok
        { payloadStatus :=
            { status := .invalid
              latestValidHash :=
                some (if parent.fork < .paris then 0 else checked.block.header.parentHash) }
          -- The reason carries the error `e`, and no block or state comes.
          reason := some (.invalidBlock e)
          imported := none } := by
  cases e with
  | aborted cause => exact absurd rfl (hAbort cause)
  | _ =>
    simp [newPayloadOnChain, hCheck, hParent, hHash, hTerminal, hRun, bind, Except.bind, pure,
      Except.pure, Except.toOption]

/-! ## The writer of the parameters -/

open EthLib.Serialization.JsonRpc (listJson dataJson array fixedBytes bytes array_listJson
  fixedBytes_dataJson bytes_hexString) in
/-- The hashes, the root and the requests read back from their JSON. -/
private theorem params_read_back (hashes : List VersionedHash) (beaconRoot : Hash32)
    (requests : List ByteArray) :
    array "expectedBlobVersionedHashes" (Execution.Rpc.versionedHash "versioned hash")
        (listJson Execution.Rpc.versionedHashJson hashes) = .ok hashes ∧
      fixedBytes "parentBeaconBlockRoot" 32 (dataJson beaconRoot.toList) = .ok beaconRoot ∧
      array "executionRequests" (bytes "request")
        (listJson (dataJson ·.data.toList) requests) = .ok requests := by
  refine ⟨Execution.Rpc.array_versionedHash_listJson _ _ hashes,
    fixedBytes_dataJson _ beaconRoot false, ?_⟩
  · rw [array_listJson]
    refine (mapM_eq_ok_map (g := id) fun r _ => ?_).trans (by simp)
    rw [dataJson, bytes_hexString]
    exact congrArg Except.ok (ByteArray.ext (Array.toList_inj.mp (by simp)))

open EthLib.Serialization.JsonRpc (listJson dataJson array fixedBytes bytes array_listJson
  fixedBytes_dataJson bytes_hexString) in
/-- The decoder reads back an array of a decodable payload, then the values of the version. -/
private theorem newPayloadParams_arr {version : Nat} {pj : Lean.Json} {any : Json.AnyPayload}
    -- The access list and the slot of the payload, if any.
    {amsterdam : Option (ByteArray × UInt64)}
    -- The version is one of 1 to 5.
    (hv : 1 ≤ version ∧ version ≤ 5)
    -- The JSON of the payload is not null.
    (hnull : pj.isNull = false)
    -- That JSON decodes as the payload `any` with the access list and the slot.
    (hp : payloadParam version pj = .ok (any, amsterdam))
    -- The versioned hashes, the parent beacon block root and the request lists.
    (hashes : List VersionedHash) (beaconRoot : Hash32) (requests : List ByteArray) :
    -- The decoder reads an array that starts with the JSON of the payload.
    newPayloadParams version (.arr ([pj] ++
      -- From version 3, the JSON of the hashes and of the root follow.
      (if 3 ≤ version then
          [listJson Execution.Rpc.versionedHashJson hashes, dataJson beaconRoot.toList]
        else []) ++
      -- From version 4, the JSON of the requests follows.
      (if 4 ≤ version then [listJson (dataJson ·.data.toList) requests] else [])).toArray) =
      -- It gives the payload, its access list and slot, and the hashes from version 3.
      .ok (any, amsterdam, if 3 ≤ version then some hashes else none,
        -- It gives the root from version 3.
        if 3 ≤ version then some beaconRoot else none,
        -- It gives the requests from version 4.
        if 4 ≤ version then some requests else none) := by
  -- Each value after the payload reads back, and none of them is null.
  obtain ⟨hh, hb, hr⟩ := params_read_back hashes beaconRoot requests
  have nh : (listJson Execution.Rpc.versionedHashJson hashes).isNull = false :=
    Base.Toolchain.Json.isNull_arr _
  have nr : (listJson (dataJson ·.data.toList) requests).isNull = false :=
    Base.Toolchain.Json.isNull_arr _
  have nb : (dataJson beaconRoot.toList).isNull = false := Base.Toolchain.Json.isNull_str _
  obtain rfl | rfl | rfl | rfl | rfl :
      version = 1 ∨ version = 2 ∨ version = 3 ∨ version = 4 ∨ version = 5 := by omega
  -- What is left binds values that already read back.
  all_goals
    simp [newPayloadParams, newPayloadParamCount, hnull, hp,
      hh, hr, hb, nh, nr, nb]
    rfl

/-- A decoded payload that gives a payload at a fork has the structure version of that fork.

It is version 3 from Dencun, version 2 at Shapella, and version 1 before. -/
private theorem version_of_atFork {fork : Fork} {j : Lean.Json} {any : Json.AnyPayload}
    {p : ExecutionPayload fork} (hj : Json.anyPayload j = .ok any)
    (hat : any.atFork fork = .ok p) :
    any.version = if .dencun ≤ fork then 3 else if .shapella ≤ fork then 2 else 1 := by
  obtain ⟨hver, hw, hb, -⟩ := Json.shape_of_anyPayload hj
  simp only [Json.AnyPayload.atFork, bind_ok_iff] at hat
  obtain ⟨w, hw', b, hb', -⟩ := hat
  -- The fields present fix the version of the structure from the fork.
  have hw'' := Json.exists_sinceOfOption_iff.mp ⟨w, hw'⟩
  have hb'' := Json.exists_sinceOfOption_iff.mp ⟨b, hb'⟩
  rw [hw] at hw''
  rw [hb] at hb''
  rcases hver with h | h | h <;> rw [h] at hw'' hb'' ⊢ <;> cases fork <;>
    revert hw'' hb'' <;> decide

/-- The decoder of the parameters reads back their JSON when the version takes the structure. -/
theorem newPayloadParams_json_of_structure {fork : Fork} {version : Nat}
    -- The payload at its fork, with its access list and its slot, if any.
    (payload : ExecutionPayload fork) (amsterdam : Option (ByteArray × UInt64))
    -- The versioned hashes, the parent beacon block root and the request lists.
    (hashes : List VersionedHash) (beaconRoot : Hash32) (requests : List ByteArray)
    -- The version is one of 1 to 5.
    (hv : 1 ≤ version ∧ version ≤ 5)
    -- Below version 5, the version takes the structure version of the fork of the payload.
    (layout : version < 5 → acceptsNewPayloadStructure version
      (if .dencun ≤ fork then 3 else if .shapella ≤ fork then 2 else 1) = true)
    -- From version 5, the fork of the payload is from Dencun on.
    (dencun : 5 ≤ version → .dencun ≤ fork)
    -- The extra data of the payload holds at most 32 bytes.
    (extra : payload.extraData.size ≤ MAX_EXTRA_DATA_BYTES)
    -- The access list and the slot are given exactly from version 5.
    (five : amsterdam.isSome ↔ 5 ≤ version) :
    -- The decoder reads the JSON of the parameters back as some payload `any`.
    ∃ any, newPayloadParams version
        (newPayloadParamsJson version payload amsterdam hashes beaconRoot requests) =
        -- It gives `any`, the access list and the slot, and the hashes from version 3.
        .ok (any, amsterdam, if 3 ≤ version then some hashes else none,
          -- It gives the root from version 3.
          if 3 ≤ version then some beaconRoot else none,
          -- It gives the requests from version 4.
          if 4 ≤ version then some requests else none) ∧
      -- The form of `any` at the fork is the given payload.
      any.atFork fork = .ok payload := by
  unfold newPayloadParamsJson
  cases amsterdam with
  | none =>
    -- Below version 5 the payload has the structure of its fork.
    have hlt : version < 5 := by simpa using five
    obtain ⟨any, hj, hat⟩ := Json.anyPayload_executionPayloadJson payload extra
    have hs : acceptsNewPayloadStructure version any.version = true := by
      rw [version_of_atFork hj hat]
      exact layout hlt
    have hp : payloadParam version (Json.executionPayloadJson payload) = .ok (any, none) :=
      (payloadParam_eq_ok_iff_of_lt hlt).mpr ⟨hj, hs, rfl⟩
    exact ⟨any,
      newPayloadParams_arr hv (Base.Toolchain.Json.isNull_mkObj _) hp hashes beaconRoot requests,
      hat⟩
  | some x =>
    -- Version 5 reads the structure of version 4, from Dencun on.
    obtain ⟨accessList, slot⟩ := x
    have h5 : 5 ≤ version := five.mp rfl
    obtain ⟨any, hj, hat⟩ :=
      Json.payloadV4_executionPayloadV4Json payload accessList slot (dencun h5) extra
    have hp : payloadParam version (Json.executionPayloadV4Json payload accessList slot) =
        .ok (any, some (accessList, slot)) :=
      (payloadParam_eq_ok_iff_of_le h5).mpr ⟨accessList, slot, hj, rfl⟩
    exact ⟨any,
      newPayloadParams_arr hv (Base.Toolchain.Json.isNull_mkObj _) hp hashes beaconRoot requests,
      hat⟩

/-- The decoder of the parameters reads back the JSON of the parameters of a version. -/
theorem newPayloadParams_json {fork : Fork} {version : Nat} (payload : ExecutionPayload fork)
    -- The access list and the slot, if any, the versioned hashes and the parent beacon block root.
    (amsterdam : Option (ByteArray × UInt64)) (hashes : List VersionedHash) (beaconRoot : Hash32)
    -- The request lists.
    (requests : List ByteArray)
    -- The version takes payloads of the fork of the payload.
    (accepts : acceptsNewPayloadFork version fork = true)
    -- The extra data of the payload holds at most 32 bytes.
    (extra : payload.extraData.size ≤ MAX_EXTRA_DATA_BYTES)
    -- The access list and the slot are given exactly from version 5.
    (five : amsterdam.isSome ↔ 5 ≤ version) :
    -- The decoder reads the JSON of the parameters back as some payload `any`.
    ∃ any, newPayloadParams version
        (newPayloadParamsJson version payload amsterdam hashes beaconRoot requests) =
        -- It gives `any`, the access list and the slot, and the hashes from version 3.
        .ok (any, amsterdam, if 3 ≤ version then some hashes else none,
          -- It gives the root from version 3.
          if 3 ≤ version then some beaconRoot else none,
          -- It gives the requests from version 4.
          if 4 ≤ version then some requests else none) ∧
      -- The form of `any` at the fork is the given payload.
      any.atFork fork = .ok payload := by
  -- A version that takes a fork is one of 1 to 5.
  have hv : 1 ≤ version ∧ version ≤ 5 := by
    unfold acceptsNewPayloadFork at accepts
    split at accepts <;> first | omega | simp at accepts
  -- The fork fixes the structure that the version takes, and version 5 takes Glamsterdam alone.
  refine newPayloadParams_json_of_structure payload amsterdam hashes beaconRoot requests hv
    (fun h => ?_) (fun h => ?_) extra five
  all_goals
    revert h
    obtain rfl | rfl | rfl | rfl | rfl :
        version = 1 ∨ version = 2 ∨ version = 3 ∨ version = 4 ∨ version = 5 := by omega
    all_goals (cases fork <;> revert accepts <;> decide)

/-- Decoded parameters whose first value is a payload decode that payload. -/
private theorem payloadParam_of_newPayloadParams {version : Nat} {pj : Lean.Json}
    {rest : List Lean.Json}
    {x : Json.AnyPayload × Option (ByteArray × UInt64) × Option (List VersionedHash) ×
      Option Hash32 × Option (List ByteArray)}
    (h : newPayloadParams version (.arr (pj :: rest).toArray) = .ok x) :
    ∃ a, payloadParam version pj = .ok a := by
  unfold newPayloadParams at h
  obtain ⟨l, hl, h⟩ := bind_ok_iff.mp h
  cases hl
  dsimp only [List.getElem?_cons_zero] at h
  -- Walk every step: a failing step contradicts the result, and each value read is kept.
  repeat' (first
    | (cases h; done)
    | (obtain ⟨_, step, h⟩ := bind_ok_iff.mp h
       first | cases step | skip)
    | split at h)
  all_goals exact ⟨_, ‹payloadParam _ _ = _›⟩

/-- Decoded parameters written from a payload hold its extra data within 32 bytes. -/
theorem extraData_le_of_newPayloadParams_json {fork : Fork} {version : Nat}
    -- The payload at its fork, with its access list and its slot, if any.
    {payload : ExecutionPayload fork} {amsterdam : Option (ByteArray × UInt64)}
    -- The versioned hashes, the parent beacon block root and the request lists.
    {hashes : List VersionedHash} {beaconRoot : Hash32} {requests : List ByteArray}
    -- The access list and the slot, of structure version 4, are given exactly from version 5.
    (five : amsterdam.isSome ↔ 5 ≤ version)
    -- When they are given, the fork of the payload is from Dencun on.
    (dencun : amsterdam.isSome → .dencun ≤ fork)
    -- The decoded parameters.
    {x : Json.AnyPayload × Option (ByteArray × UInt64) × Option (List VersionedHash) ×
      Option Hash32 × Option (List ByteArray)}
    -- The decoder reads the JSON of those parameters as `x`.
    (h : newPayloadParams version
      (newPayloadParamsJson version payload amsterdam hashes beaconRoot requests) = .ok x) :
    -- The extra data of the payload holds at most 32 bytes.
    payload.extraData.size ≤ MAX_EXTRA_DATA_BYTES := by
  unfold newPayloadParamsJson at h
  obtain ⟨a, ha⟩ := payloadParam_of_newPayloadParams h
  cases amsterdam with
  | none =>
    -- Below version 5 the payload decodes as a structure of version 1, 2 or 3.
    have hlt : version < 5 := by simpa using five
    exact Json.extraData_le_of_anyPayload_executionPayloadJson
      ((payloadParam_eq_ok_iff_of_lt hlt).mp ha).1
  | some x =>
    -- From version 5 it decodes as a payload of version 4.
    obtain ⟨_, _, hj, -⟩ := (payloadParam_eq_ok_iff_of_le (five.mp rfl)).mp ha
    exact Json.extraData_le_of_payloadV4_executionPayloadV4Json (dencun rfl) hj

/-! ## The checks on decoded parameters -/

/-- A payload at a fork keeps the number, the timestamp and the extra data of its structure. -/
theorem Json.AnyPayload.atFork_common {any : Json.AnyPayload} {f : Fork}
    {q : ExecutionPayload f} (h : any.atFork f = .ok q) :
    q.blockNumber = any.common.blockNumber ∧ q.timestamp = any.common.timestamp ∧
      q.extraData = any.common.extraData := by
  simp only [Json.AnyPayload.atFork, bind_ok_iff] at h
  obtain ⟨_, _, _, _, _, _, result⟩ := h
  cases result
  exact ⟨rfl, rfl, rfl⟩

/-- Decoded parameters whose payload has a block at the active fork pass the checks. -/
theorem checkNewPayload_eq_ok {config : ChainConfig} {version : Nat}
    -- The parameters, the decoded payload, and its access list and slot, if any.
    {params : Lean.Json} {any : Json.AnyPayload} {amsterdam : Option (ByteArray × UInt64)}
    -- The decoded versioned hashes, parent beacon block root and request lists, if any.
    {hashes : Option (List VersionedHash)} {beaconRoot : Option Hash32}
    {requests : Option (List ByteArray)}
    -- The parameters decode to those values.
    (hDecode : newPayloadParams version params =
      .ok (any, amsterdam, hashes, beaconRoot, requests))
    -- The request lists, when given, pass their check of size and order.
    (hValid : ∀ rs, requests = some rs → validRequests rs = true)
    -- A fork.
    {f : Fork}
    -- The fork is the active fork at the number and the timestamp of the payload.
    (hActive : config.activeFork any.common.blockNumber.toNat any.common.timestamp.toNat = some f)
    -- The version takes payloads of that fork.
    (hAccepted : acceptsNewPayloadFork version f = true)
    -- The payload at the fork, with the root, the requests, the access list and the slot.
    {payload : ExecutionPayload f}
    {beacon : Since .dencun f Hash32} {lists : Since .pectra f (List ByteArray)}
    {accessList : Since .glamsterdam f ByteArray} {slot : Since .glamsterdam f UInt64}
    -- The decoded payload has that form at the fork.
    (hPayload : any.atFork f = .ok payload)
    -- The decoded root is given exactly from Dencun, as `beacon`.
    (hBeacon : Json.sinceOfOption "parentBeaconBlockRoot" beaconRoot = .ok beacon)
    -- The decoded requests are given exactly from Pectra, as `lists`.
    (hLists : Json.sinceOfOption "executionRequests" requests = .ok lists)
    -- The decoded access list is given exactly from Glamsterdam, as `accessList`.
    (hAccess : Json.sinceOfOption "blockAccessList" (amsterdam.map (·.1)) = .ok accessList)
    -- The decoded slot is given exactly from Glamsterdam, as `slot`.
    (hSlot : Json.sinceOfOption "slotNumber" (amsterdam.map (·.2)) = .ok slot)
    -- A block at the fork.
    {b : Execution.Blocks.Block f Execution.Transactions.Transaction}
    -- The payload, with the root, the requests, the access list and the slot, gives the block `b`.
    (hBlock : payload.toBlock beacon lists accessList slot = .ok b)
    -- The blob transactions of `b` carry the decoded versioned hashes, when they are given.
    (hHashes : ∀ hs, hashes = some hs →
      b.blobVersionedHashes = hs) :
    -- The payload passes the checks with the fork and the block `b`.
    checkNewPayload config version params = .ok (.ok ⟨f, hAccepted, b⟩) := by
  unfold checkNewPayload
  rw [hDecode]
  dsimp only
  cases requests <;> cases hashes <;>
    simp [hValid, hActive, hAccepted, hPayload, hBeacon, hLists, hAccess, hSlot, hBlock,
      hHashes, bind, Except.bind, pure, Except.pure]

/-- A payload that passes the checks has its block at the active fork of its decoded structure. -/
theorem of_checkNewPayload_ok {config : ChainConfig} {version : Nat}
    -- The parameters, the decoded payload, and its access list and slot, if any.
    {params : Lean.Json} {any : Json.AnyPayload} {amsterdam : Option (ByteArray × UInt64)}
    -- The decoded versioned hashes, parent beacon block root and request lists, if any.
    {hashes : Option (List Cryptography.Kzg.VersionedHash)} {beaconRoot : Option Hash32}
    {requests : Option (List ByteArray)}
    -- The parameters decode to those values.
    (hDecode : newPayloadParams version params =
      .ok (any, amsterdam, hashes, beaconRoot, requests))
    -- The block that the checks give.
    {checked : CheckedBlock version}
    -- The payload passes the checks before execution, with that block.
    (h : checkNewPayload config version params = .ok (.ok checked)) :
    -- The fork of the block is the active fork at the number and the timestamp of the payload.
    config.activeFork any.common.blockNumber.toNat any.common.timestamp.toNat =
        some checked.fork ∧
      -- The request lists, when given, pass their check of size and order.
      (∀ rs, requests = some rs → validRequests rs = true) ∧
      -- Some payload at the fork, root, requests, access list and slot exist.
      ∃ (payload : ExecutionPayload checked.fork) (beacon : Since .dencun checked.fork Hash32)
        (lists : Since .pectra checked.fork (List ByteArray))
        (accessList : Since .glamsterdam checked.fork ByteArray)
        (slot : Since .glamsterdam checked.fork UInt64),
        -- The decoded payload has that form at the fork.
        any.atFork checked.fork = .ok payload ∧
        -- The decoded root is given exactly from Dencun, as `beacon`.
        Json.sinceOfOption "parentBeaconBlockRoot" beaconRoot = .ok beacon ∧
        -- The decoded requests are given exactly from Pectra, as `lists`.
        Json.sinceOfOption "executionRequests" requests = .ok lists ∧
        -- The decoded access list is given exactly from Glamsterdam, as `accessList`.
        Json.sinceOfOption "blockAccessList" (amsterdam.map (·.1)) = .ok accessList ∧
        -- The decoded slot is given exactly from Glamsterdam, as `slot`.
        Json.sinceOfOption "slotNumber" (amsterdam.map (·.2)) = .ok slot ∧
        -- The payload, with the root, the requests, the access list and the slot, gives the block.
        payload.toBlock beacon lists accessList slot = .ok checked.block ∧
        -- The blob transactions of the block carry the decoded versioned hashes, when given.
        ∀ hs, hashes = some hs →
          checked.block.blobVersionedHashes = hs := by
  unfold checkNewPayload at h
  rw [hDecode] at h
  dsimp only at h
  -- Walk every step: a failing step contradicts the result, and each value read is kept.
  repeat' (first
    | (cases h; done)
    | (have step := bind_ok_iff.mp h
       clear h
       obtain ⟨_, step, h⟩ := step
       try cases step)
    | split at h)
  -- Each success gives the block of the payload, with every value read on the way.
  all_goals
    cases h
    refine ⟨by assumption, fun rs e => ?_, _, _, _, _, _, by assumption, by assumption,
      by assumption, by assumption, by assumption, by assumption, fun hs e => ?_⟩
    -- The requests and the hashes, when given, passed their checks.
    all_goals
      subst e
      simp_all

end EthLib.Engine
