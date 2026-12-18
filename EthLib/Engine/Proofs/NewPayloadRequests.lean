module

public import EthLib.Engine.Proofs.NewPayload
public import EthLib.Execution.Blocks.Transition
public import EthLib.Cryptography.Hash.Sha256
import EthLib.Engine.Proofs.Block
import EthLib.Execution.Proofs.Blocks.BodyRequests
import EthLib.Execution.Proofs.Blocks.Requests
import EthLib.Execution.Proofs.Blocks.Transition

/-!
# Proofs: execution requests at the Engine API boundary

An accepted payload commits to the requests its execution produces, as [EIP-7685][7685] hashes them.

Their exact equality holds unless SHA-256 collides on the compared inputs.

[7685]: https://eips.ethereum.org/EIPS/eip-7685#block-header
-/

public section

namespace EthLib.Engine

open EthLib.Base EthLib.Execution EthLib.Execution.Blocks EthLib.Execution.Transactions

/-- From Pectra, an accepted payload gives checked requests, and its header commits to them. -/
theorem requests_of_checkNewPayload {config : ChainConfig} {version : Nat} {params : Lean.Json}
    {any : Json.AnyPayload} {amsterdam hashes beacon requests} {checked : CheckedBlock version}
    (hDecode : newPayloadParams version params = .ok (any, amsterdam, hashes, beacon, requests))
    (h : checkNewPayload config version params = .ok (.ok checked)) (hf : .pectra ≤ checked.fork) :
    ∃ rs, requests = some rs ∧ validRequests rs = true ∧
      checked.block.header.requestsHash hf = requestsHash rs := by
  obtain ⟨-, hValid, _, _, lists, _, _, -, -, hLists, -, -, hBlock, -⟩ :=
    of_checkNewPayload_ok hDecode h
  -- From Pectra the requests are given, and they are the lists of the block.
  have hSome : requests = some (lists hf) := by
    rw [← Json.sinceValue_of_sinceOfOption hLists]
    simp [sinceValue, hf]
  exact ⟨lists hf, hSome, hValid _ hSome, ExecutionPayload.toBlock_requestsHash hBlock hf⟩

/-- From Pectra, a valid payload's execution produces requests with the hash of the decoded ones. -/
theorem requestsHash_of_newPayloadOnChain {transition : TransitionConfiguration}
    -- The chain, the parameters and the values that the method and the run give.
    {totalDifficulty : Nat} {chain : BlockChain} {version : Nat} {params : Lean.Json}
    {status : PayloadStatus} {reason : Option PayloadError} {block : RecentBlock}
    {post : EthLib.Execution.State.State} {any : Json.AnyPayload} {amsterdam hashes beacon}
    {requests : List ByteArray} {checked : CheckedBlock version} {bodyHashes : List Hash32}
    {output : BlockOutput checked.fork}
    -- The method on the chain gives a new block and the state after it.
    (h : newPayloadOnChain transition totalDifficulty chain version params =
      .ok
        { payloadStatus := status
          reason := reason
          imported := some { block := block, postState := post } })
    -- The parameters decode, with the execution requests `requests`.
    (hDecode : newPayloadParams version params =
      .ok (any, amsterdam, hashes, beacon, some requests))
    -- The payload passes the checks before execution, as the block `checked`.
    (hCheck : checkNewPayload chain.config version params = .ok (.ok checked))
    -- The recent blocks of the chain give the hashes `bodyHashes` of the blocks before it.
    (hHashes : recentHashes chain.recent = .ok bodyHashes)
    -- The body of the block runs on the state of the chain with the output `output`.
    (hBody : applyBody chain.config (blockEnvironment chain.config bodyHashes checked.block.header)
      checked.block
          { preState := chain.state
            accountWrites := ∅
            storageWrites := ∅
            codeWrites := ∅
            storageClears := ∅ } = .ok output)
    -- The fork of the payload is Pectra or later.
    (hf : .pectra ≤ checked.fork) :
    -- The produced requests have the same hash as the decoded ones.
    requestsHash output.requests = requestsHash requests := by
  obtain ⟨-, checked', hCheck', hTransition, -⟩ := of_newPayloadOnChain_some h
  -- The checks give one block, so the block that runs is the checked one.
  obtain rfl : checked' = checked := Except.ok.inj (Except.ok.inj (hCheck'.symm.trans hCheck))
  obtain ⟨-, -, -, bodyHashes', output', _, hHashes', hBody', -, hOutput, -⟩ :=
    stateTransition_eq_ok hTransition
  -- The recent hashes and the body run are functions, so they give the same values.
  obtain rfl : bodyHashes' = bodyHashes := Except.ok.inj (hHashes'.symm.trans hHashes)
  obtain rfl : output' = output := Except.ok.inj (hBody'.symm.trans hBody)
  obtain ⟨rs, hrs, -, hHeader⟩ := requests_of_checkNewPayload hDecode hCheck hf
  obtain rfl : requests = rs := Option.some.inj hrs
  exact (requestsHash_of_outputChecks hf hOutput).trans hHeader

/-- From Pectra, a valid payload's execution produces the decoded requests, or SHA-256 collides. -/
theorem requests_eq_or_collision_of_newPayloadOnChain {transition : TransitionConfiguration}
    -- The chain, the parameters and the values that the method and the run give.
    {totalDifficulty : Nat} {chain : BlockChain} {version : Nat} {params : Lean.Json}
    {status : PayloadStatus} {reason : Option PayloadError} {block : RecentBlock}
    {post : EthLib.Execution.State.State} {any : Json.AnyPayload} {amsterdam hashes beacon}
    {requests : List ByteArray} {checked : CheckedBlock version} {bodyHashes : List Hash32}
    {output : BlockOutput checked.fork}
    -- The method on the chain gives a new block and the state after it.
    (h : newPayloadOnChain transition totalDifficulty chain version params =
      .ok
        { payloadStatus := status
          reason := reason
          imported := some { block := block, postState := post } })
    -- The parameters decode, with the execution requests `requests`.
    (hDecode : newPayloadParams version params =
      .ok (any, amsterdam, hashes, beacon, some requests))
    -- The payload passes the checks before execution, as the block `checked`.
    (hCheck : checkNewPayload chain.config version params = .ok (.ok checked))
    -- The recent blocks of the chain give the hashes `bodyHashes` of the blocks before it.
    (hHashes : recentHashes chain.recent = .ok bodyHashes)
    -- The body of the block runs on the state of the chain with the output `output`.
    (hBody : applyBody chain.config (blockEnvironment chain.config bodyHashes checked.block.header)
      checked.block
          { preState := chain.state
            accountWrites := ∅
            storageWrites := ∅
            codeWrites := ∅
            storageClears := ∅ } = .ok output)
    -- The fork of the payload is Pectra or later.
    (hf : .pectra ≤ checked.fork) :
    -- The produced requests are the decoded ones.
    output.requests = requests ∨
      -- Or the concatenations of the SHA-256 hashes of the two lists differ.
      (output.requests.foldl (fun acc r => acc ++ Cryptography.Hash.sha256 r) .empty ≠
          requests.foldl (fun acc r => acc ++ Cryptography.Hash.sha256 r) .empty ∧
        -- Yet SHA-256 maps the two concatenations to one value.
        Cryptography.Hash.Sha256.hash32
            (output.requests.foldl (fun acc r => acc ++ Cryptography.Hash.sha256 r) .empty) =
          Cryptography.Hash.Sha256.hash32
            (requests.foldl (fun acc r => acc ++ Cryptography.Hash.sha256 r) .empty)) ∨
      -- Or a produced and a decoded request differ but have the same SHA-256 hash.
      ∃ a ∈ output.requests, ∃ b ∈ requests,
        a ≠ b ∧ Cryptography.Hash.sha256 a = Cryptography.Hash.sha256 b := by
  have hEq := requestsHash_of_newPayloadOnChain h hDecode hCheck hHashes hBody hf
  obtain ⟨rs, hrs, hValid, -⟩ := requests_of_checkNewPayload hDecode hCheck hf
  obtain rfl : requests = rs := Option.some.inj hrs
  -- Every produced request has data, so the hash keeps them all.
  have hOut : output.requests.filter (·.size > 1) = output.requests :=
    List.filter_eq_self.mpr fun r hr => by simpa using size_of_applyBody hBody r hr
  -- Every decoded request passed the check of size, so the hash keeps them all too.
  have hReq : requests.filter (·.size > 1) = requests :=
    List.filter_eq_self.mpr fun r hr => by simpa using (validRequests_iff.mp hValid).1 r hr
  have hCases := eq_or_collision_of_requestsHash_eq hEq
  rw [hOut, hReq] at hCases
  exact hCases

end EthLib.Engine
