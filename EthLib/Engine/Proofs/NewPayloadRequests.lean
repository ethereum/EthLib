module

public import EthLib.Engine.Proofs.NewPayload
public import EthLib.Execution.Proofs.Blocks.Transition
public import EthLib.Execution.Proofs.Blocks.SystemCall
public import EthLib.Cryptography.Proofs.Hash.Sha256

/-!
# Proofs: execution requests at the Engine API boundary

The Engine decodes nonempty requests in ascending order of their type.

The header commits to the requests under [EIP-7685](https://eips.ethereum.org/EIPS/eip-7685).

Successful execution gives the same request commitment.

The byte comparison uses separation assumptions restricted to the actual SHA-256 inputs.

The current Engine API rejects Hegotá.

Hegotá executes the [EIP-8483](https://eips.ethereum.org/EIPS/eip-8483) registration reads.
-/

public section

namespace EthLib.Engine

open EthLib.Base EthLib.Execution EthLib.Execution.Blocks EthLib.Execution.Transactions
open EthLib.Execution.Evm EthLib.Execution.State
open EthLib.Cryptography.Hash

private theorem toBlock_requestsHash {fork : Fork} {p : ExecutionPayload fork}
    {beacon : Since .dencun fork Hash32} {requests : Since .pectra fork (List ByteArray)}
    {accessList : Since .glamsterdam fork ByteArray} {slot : Since .glamsterdam fork UInt64}
    {b : Block fork Transaction} (h : p.toBlock beacon requests accessList slot = .ok b)
    (hf : .pectra ≤ fork) : b.header.requestsHash hf = requestsHash (requests hf) := by
  simp only [ExecutionPayload.toBlock, ExecutionPayload.toBlockUnchecked,
    ExecutionPayload.toHeader, bind_ok_iff, pure, Except.pure, Except.ok.injEq,
    mapError_ok_iff] at h
  obtain ⟨_, ⟨_, -, _, -, _, -, _, ⟨_, -, rfl⟩, rfl⟩, _, _, rfl⟩ := h
  rfl

private theorem checkedPayload_canonical_requests {config : ChainConfig} {version : Nat}
    {params : Lean.Json} {checked : CheckedBlock version}
    (h : checkNewPayload config version params = .ok (.ok checked))
    (hf : .pectra ≤ checked.fork) :
    ∃ any amsterdam hashes beacon requests,
      newPayloadParams version params = .ok (any, amsterdam, hashes, beacon, some requests) ∧
      (∀ r ∈ requests, 1 < r.size) ∧ (requests.map fun r => r[0]!).Pairwise (· < ·) ∧
      checked.block.header.requestsHash hf = requestsHash requests := by
  unfold checkNewPayload at h
  obtain ⟨⟨any, amsterdam, hashes, beacon, requests⟩, hDecode, h⟩ := bind_ok_iff.mp h
  cases hRequests : requests
  case' none => rw [hRequests] at h
  case' some rs =>
    rw [hRequests] at h
    dsimp only at h
    by_cases hValid : validRequests rs = true
    case' neg =>
      simp only [ite_eq_right hValid] at h
      cases h
    simp only [ite_eq_left hValid] at h
  all_goals
    try dsimp only at h
    cases hActive : config.activeFork any.common.blockNumber.toNat any.common.timestamp.toNat
    case' none =>
      rw [hActive] at h
      cases h
    case' some fork =>
      rw [hActive] at h
      dsimp only at h
      by_cases hAccepted : acceptsFork version fork = true
      case' neg =>
        simp only [dite_eq_right hAccepted] at h
        cases h
      simp only [dite_eq_left hAccepted] at h
    obtain ⟨payload, _, h⟩ := bind_ok_iff.mp h
    obtain ⟨root, _, h⟩ := bind_ok_iff.mp h
    obtain ⟨lists, hLists, h⟩ := bind_ok_iff.mp h
    obtain ⟨access, _, h⟩ := bind_ok_iff.mp h
    obtain ⟨slot, _, h⟩ := bind_ok_iff.mp h
    cases hBlock : payload.toBlock root lists access slot
    case' error err =>
      rw [hBlock] at h
      cases h
    case' ok block =>
      rw [hBlock] at h
    have hChecked : (⟨fork, hAccepted, block⟩ : CheckedBlock version) = checked := by
      cases hashes with
      | none => exact Except.ok.inj (Except.ok.inj h)
      | some hashes =>
        dsimp only at h
        by_cases hHashes : block.blobVersionedHashes ≠ hashes
        · simp only [ite_eq_left hHashes] at h
          cases h
        · simp only [ite_eq_right hHashes] at h
          exact Except.ok.inj (Except.ok.inj h)
    subst checked
    have hLists' := Json.sinceValue_of_since hLists
    simp [sinceValue, hf] at hLists'
  refine ⟨any, amsterdam, hashes, beacon, _, hRequests ▸ hDecode,
    (validRequests_iff.mp hValid).1,
    (validRequests_iff.mp hValid).2, by rw [toBlock_requestsHash hBlock hf, hLists']⟩

private theorem producedRequestsHash {fork : Fork} {header : Header fork}
    {output : BlockOutput fork} {roots : OutputRoots} (hf : .pectra ≤ fork)
    (h : firstFailure (outputChecks header output roots) = .ok ()) :
    requestsHash output.requests = header.requestsHash hf := by
  apply of_decide_eq_true
  exact (firstFailure_eq_ok_iff _).mp h
    (decide (requestsHash output.requests = header.requestsHash hf),
      .wrongRequestsHash (header.requestsHash hf) (requestsHash output.requests))
    (by simp [outputChecks, hf])

private theorem digestBytes_fold (rs : List ByteArray) (acc : ByteArray) :
    (rs.foldl (fun acc r => acc ++ sha256 r) acc).data.toList =
      acc.data.toList ++ rs.flatMap (fun r => (sha256 r).data.toList) := by
  induction rs generalizing acc with
  | nil => simp
  | cons r rs ih =>
    simp [ih, ByteArray.data_append, List.append_assoc]

private theorem eq_of_digestBytes_eq {xs ys : List ByteArray}
    (hInner : ∀ a ∈ xs, ∀ b ∈ ys, sha256 a = sha256 b → a = b)
    (h : xs.flatMap (fun r => (sha256 r).data.toList) =
      ys.flatMap (fun r => (sha256 r).data.toList)) :
    xs = ys := by
  have hWidth (b : ByteArray) : (sha256 b).data.toList.length = 32 :=
    Sha256.hash_size b
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons b bs =>
      have hh := congrArg List.length h
      simp [hWidth] at hh
      omega
  | cons a as ih =>
    cases ys with
    | nil =>
      have hh := congrArg List.length h
      simp [hWidth] at hh
    | cons b bs =>
      simp only [List.flatMap_cons] at h
      have hFirst := congrArg (List.take 32) h
      simp [hWidth] at hFirst
      have hRest := congrArg (List.drop 32) h
      simp [hWidth] at hRest
      have hDigest : sha256 a = sha256 b := by
        cases ha : sha256 a with
        | mk ba =>
          cases hb : sha256 b with
          | mk bb =>
            simp only [ha, hb] at hFirst
            exact congrArg ByteArray.mk hFirst
      have hab := hInner a (by simp) b (by simp) hDigest
      have hTail := ih (ys := bs)
        (fun x hx y hy => hInner x (by simp [hx]) y (by simp [hy])) hRest
      rw [hab, hTail]

private theorem body_request_types {fork : Fork} {config : ChainConfig}
    {env : BlockEnvironment fork} {block : Block fork Transaction} {start : BlockState}
    {output : BlockOutput fork} (hf : .glamsterdam ≤ fork) (hBeforeHegota : fork < .hegota)
    (h : applyBody config env block start = .ok output) :
    ∀ r ∈ output.requests,
      r.data[0]? ≠ some (5 : UInt8) ∧ r.data[0]? ≠ some (6 : UInt8) := by
  obtain ⟨_, _, txs, withdrawn, requested, _, _, _, _, _, hRequests, _⟩ :=
    applyBody_eq_ok h
  have hp : .pectra ≤ fork := Nat.le_trans (by decide : Fork.pectra ≤ .glamsterdam) hf
  obtain ⟨deposits, read, _, hRead, hResult⟩ := (blockRequests_eq_ok hRequests).2 hp
  have hRead' : readRequests env withdrawn = .ok read :=
    (readRequests_of_pectra hp).trans hRead
  have hTypes := (readRequests_requests hRead').2
  rw [requestContracts_types_of_glamsterdam hf hBeforeHegota] at hTypes
  have hOut := congrArg Prod.snd hResult
  intro r hr
  change output.requests = requestList DEPOSIT_REQUEST_TYPE deposits ++ read.2 at hOut
  rw [hOut] at hr
  rcases List.mem_append.mp hr with hd | hs
  · have hType := (mem_requestList hd).2
    rw [hType]
    decide
  · have hType := hTypes.subset (List.mem_map_of_mem hs)
    constructor <;> (intro heq; rw [heq] at hType; simp at hType)

/-- The Engine rejects a payload selecting Hegotá after decoding and validating its requests. -/
theorem newPayloadOnChain_unsupported_hegota {transition : TransitionConfiguration}
    {totalDifficulty : Nat} {chain : BlockChain} {version : Nat} {params : Lean.Json}
    {any : Json.AnyPayload} {amsterdam hashes beacon requests}
    (hDecode : newPayloadParams version params = .ok (any, amsterdam, hashes, beacon, requests))
    (hValid : ∀ rs, requests = some rs → validRequests rs = true)
    (hFork : chain.config.activeFork any.common.blockNumber.toNat any.common.timestamp.toNat =
      some .hegota) :
    newPayloadOnChain transition totalDifficulty chain version params =
      .error (.unsupportedFork (some .hegota)) := by
  have hn : acceptsFork version .hegota ≠ true := by
    intro ha
    exact Nat.lt_irrefl _ ((exists_acceptsFork_iff .hegota).mp ⟨version, ha⟩).2
  have hCheck : checkNewPayload chain.config version params =
      .error (.unsupportedFork (some .hegota)) := by
    unfold checkNewPayload
    rw [hDecode]
    cases requests with
    | none =>
      dsimp only [bind, Except.bind]
      rw [hFork]
      exact dite_eq_right hn
    | some rs =>
      dsimp only [bind, Except.bind]
      rw [ite_eq_left (hValid rs rfl), hFork]
      exact dite_eq_right hn
  unfold newPayloadOnChain
  rw [hCheck]
  rfl

/-- At a successful Engine payload, the decoded and execution-produced requests have equal digests.

If the actual outer and cross-list inner hash inputs separate, the filtered lists agree exactly.

Execution output for an accepted Glamsterdam payload excludes Hegotá’s two PQ request types. -/
theorem newPayloadOnChain_requests_agree {transition : TransitionConfiguration}
    {totalDifficulty : Nat} {chain : BlockChain} {version : Nat} {params : Lean.Json}
    {status : PayloadStatus} {reason : Option PayloadError} {block : RecentBlock}
    {post : EthLib.Execution.State.State} :
    newPayloadOnChain transition totalDifficulty chain version params =
      .ok (status, reason, some (block, post)) →
    .pectra ≤ block.fork →
    ∃ any amsterdam hashes beacon requests,
      newPayloadParams version params = .ok (any, amsterdam, hashes, beacon, some requests) ∧
      (∀ r ∈ requests, 1 < r.size) ∧ (requests.map fun r => r[0]!).Pairwise (· < ·) ∧
      ∃ (checked : CheckedBlock version) (hc : .pectra ≤ checked.fork)
        (bodyHashes : List Hash32) (output : BlockOutput checked.fork),
        checkNewPayload chain.config version params = .ok (.ok checked) ∧
        block = ⟨checked.fork, checked.block.header, []⟩ ∧
        recentHashes chain.recent = .ok bodyHashes ∧
        applyBody chain.config
          (blockEnvironment chain.config bodyHashes checked.block.header chain.parentFork
            none chain.verifiers)
          checked.block ⟨chain.state, ∅, ∅, ∅, ∅⟩ = .ok output ∧
        post = output.block.applyChanges ∧
        checked.block.header.requestsHash hc = requestsHash requests ∧
        requestsHash output.requests = requestsHash requests ∧
        (.glamsterdam ≤ checked.fork → ∀ r ∈ output.requests,
          r.data[0]? ≠ some (5 : UInt8) ∧ r.data[0]? ≠ some (6 : UInt8)) ∧
        (∀ (_hOuter :
          Sha256.hash32 ((output.requests.filter (·.size > 1)).foldl
            (fun acc r => acc ++ sha256 r) .empty) =
          Sha256.hash32 (requests.foldl (fun acc r => acc ++ sha256 r) .empty) →
          (output.requests.filter (·.size > 1)).foldl (fun acc r => acc ++ sha256 r) .empty =
            requests.foldl (fun acc r => acc ++ sha256 r) .empty)
          (_hInner : ∀ a ∈ output.requests.filter (·.size > 1), ∀ b ∈ requests,
            sha256 a = sha256 b → a = b),
          output.requests.filter (·.size > 1) = requests ∧
          (.glamsterdam ≤ checked.fork → ∀ r ∈ requests,
            r.data[0]? ≠ some (5 : UInt8) ∧ r.data[0]? ≠ some (6 : UInt8))) := by
  intro h hf
  obtain ⟨_, checked, hCheck, hTransition, hBlock⟩ := of_newPayloadOnChain_some h
  subst block
  have hBeforeHegota := ((exists_acceptsFork_iff checked.fork).mp ⟨version, checked.accepted⟩).2
  obtain ⟨any, amsterdam, hashes, beacon, requests, hDecode, hSize, hOrder, hHeader⟩ :=
    checkedPayload_canonical_requests hCheck hf
  obtain ⟨_, _, bodyHashes, output, _, hHashes, hBody, _, hOutputCheck, hPost⟩ :=
    stateTransition_eq_ok hTransition
  refine ⟨any, amsterdam, hashes, beacon, requests, hDecode, hSize, hOrder, checked, hf,
    bodyHashes, output, hCheck, rfl, hHashes, hBody, hPost,
    hHeader, (producedRequestsHash hf hOutputCheck).trans hHeader,
    fun hg => body_request_types hg hBeforeHegota hBody, ?_⟩
  intro hOuter hInner
  have hCanonical : requests.filter (·.size > 1) = requests := by
    apply List.filter_eq_self.mpr
    intro r hr
    simpa using hSize r hr
  have hDigest := (producedRequestsHash hf hOutputCheck).trans hHeader
  unfold requestsHash at hDigest
  rw [hCanonical] at hDigest
  have hBytes := congrArg (fun b : ByteArray => b.data.toList) (hOuter hDigest)
  simp only [digestBytes_fold] at hBytes
  have hLists := eq_of_digestBytes_eq hInner hBytes
  refine ⟨hLists, fun hg r hr => body_request_types hg hBeforeHegota hBody r ?_⟩
  have hr' : r ∈ output.requests.filter (·.size > 1) := hLists ▸ hr
  exact (List.mem_filter.mp hr').1

end EthLib.Engine
