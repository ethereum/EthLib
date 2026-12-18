module

public import EthLib.Engine.Testing
public import EthLib.Engine.Proofs.BuildPayload
public import EthLib.Engine.Proofs.ForkchoiceUpdated
public import EthLib.Execution.Proofs.Rpc.View
public import EthLib.Execution.Proofs.Rpc.Methods

/-!
# Proofs: the testing methods of the chain view

A build gives a block on the canonical block of the parent hash, with the given contents.

That block passes the state transition there.

A parent hash that names no canonical block gives invalid parameters.

A commit appends the block of a build on the head, and keeps a valid view valid.

A commit that fails changes nothing.
-/

public section

namespace EthLib.Engine

open EthLib.Base
open EthLib.Execution.Blocks
open EthLib.Execution.Rpc (BlockRecord ChainView)
open EthLib.Serialization.JsonRpc (RpcError)

/-- A build on the canonical block at an index gives a block on it, with the given contents.

Its fork is Paris or later, and it passes the state transition there, without the proof of work. -/
theorem buildBlockAt_eq_ok {v : ChainView} {i : Fin v.canonical.length}
    {p : BuildBlockParams} {fork : Fork} {built : BuiltPayload fork}
    -- The build succeeds with a block of the fork `fork`.
    (h : buildBlockAt v i p = .ok ⟨fork, built⟩) :
    -- The fork is Paris or later.
    .paris ≤ fork ∧
      -- The block is numbered one above the block at `i`.
      built.block.header.number = v.canonical[i].block.header.number + 1 ∧
      -- The parent hash of the block is the header hash of the block at `i`.
      v.canonical[i].block.header.hash = .ok built.block.header.parentHash ∧
      -- The block passes the state transition on the chain up to it, without the proof of work.
      stateTransition (v.chainAt i i.isLt) built.block false = .ok built.postState ∧
      -- The block holds exactly the given transactions, or none for `null`.
      decodeTransactions fork 0 (p.transactions.getD []) = .ok built.block.transactions ∧
      -- The block holds the given extra data, or none.
      built.block.header.extraData = p.extraData.getD .empty ∧
      -- The fee recipient is the one that the attributes suggest.
      built.block.header.coinbase = p.attributes.2.suggestedFeeRecipient ∧
      -- The timestamp is that of the attributes.
      built.block.header.timestamp.toNat = p.attributes.2.timestamp.toNat ∧
      -- The RANDAO mix is that of the attributes.
      built.block.header.prevRandao = p.attributes.2.prevRandao ∧
      -- At the forks that have them, the withdrawals are those of the attributes.
      sinceValue built.block.withdrawals = sinceValue p.attributes.2.withdrawals ∧
      -- At the forks that have it, the beacon root is that of the attributes.
      sinceValue built.block.header.parentBeaconBlockRoot =
        sinceValue p.attributes.2.parentBeaconBlockRoot ∧
      -- At the forks that have it, the slot number is that of the attributes.
      sinceValue built.block.header.slotNumber = sinceValue p.attributes.2.slotNumber := by
  unfold buildBlockAt at h
  obtain ⟨parent, attributes, transactions, -, hCheck, hDecode, hBuild⟩ :=
    buildPayload_of_buildPayloadOnChain (mapError_ok_iff.mp h)
  -- The checked attributes keep the fields of the given ones, at a fork that a version takes.
  obtain ⟨-, hTake, hAt, -⟩ := checkAttributes_eq_ok_iff.mp hCheck
  have hParis := ((exists_attributesTakeFork_iff fork).mp ⟨_, hTake⟩).1
  obtain ⟨hT, hR, -, hW, hB, hS, -⟩ := PayloadAttributes.atFork_fields hAt
  obtain ⟨hTs, hRa, hW', hB', hS', hCoinbase, hExtra, hTxs, parent', hParent', hParentHash,
    hNumber, -⟩ := buildPayload_fields hBuild
  -- The last block of the chain up to `i` is the canonical block at `i`.
  rw [ChainView.chainAt_getLast] at hParent'
  cases hParent'
  exact ⟨hParis, hNumber, hParentHash, stateTransition_of_buildPayload hBuild, hTxs ▸ hDecode,
    hExtra, hCoinbase, hTs.trans (by rw [hT]), hRa.trans hR, by rw [hW', hW], by rw [hB', hB],
    by rw [hS', hS]⟩

/-- What a build that succeeds gives, from the payload builder, at the index of its parent. -/
private theorem buildBlock_core {v : ChainView} {p : BuildBlockParams} {fork : Fork}
    {built : BuiltPayload fork}
    -- The build succeeds with a block of the fork `fork`.
    (h : buildBlock v p = .ok ⟨fork, built⟩) :
    -- The parent is the canonical block at the index `i` that the lookup finds.
    ∃ i, v.canonical.findFinIdx? (·.hash == p.parentHash) = some i ∧
      -- The parent hash of the block is the header hash of that block.
      v.canonical[i].block.header.hash = .ok built.block.header.parentHash ∧
      -- The block passes the state transition on the chain up to it, without the proof of work.
      stateTransition (v.chainAt i i.isLt) built.block false = .ok built.postState ∧
      -- The block holds exactly the given transactions, or none for `null`.
      decodeTransactions fork 0 (p.transactions.getD []) = .ok built.block.transactions ∧
      -- The block holds the given extra data, or none.
      built.block.header.extraData = p.extraData.getD .empty ∧
      -- The fee recipient is the one that the attributes suggest.
      built.block.header.coinbase = p.attributes.2.suggestedFeeRecipient ∧
      -- The timestamp is that of the attributes.
      built.block.header.timestamp.toNat = p.attributes.2.timestamp.toNat ∧
      -- The RANDAO mix is that of the attributes.
      built.block.header.prevRandao = p.attributes.2.prevRandao ∧
      -- At the forks that have them, the withdrawals are those of the attributes.
      sinceValue built.block.withdrawals = sinceValue p.attributes.2.withdrawals ∧
      -- At the forks that have it, the beacon root is that of the attributes.
      sinceValue built.block.header.parentBeaconBlockRoot =
        sinceValue p.attributes.2.parentBeaconBlockRoot ∧
      -- At the forks that have it, the slot number is that of the attributes.
      sinceValue built.block.header.slotNumber = sinceValue p.attributes.2.slotNumber := by
  unfold buildBlock at h
  split at h
  · rename_i i hi
    obtain ⟨-, -, hRest⟩ := buildBlockAt_eq_ok h
    exact ⟨i, hi, hRest⟩
  · cases h

/-- The index that the lookup finds holds the hash, and no index before it does. -/
private theorem hash_of_findFinIdx? {v : ChainView} {hash : Hash32} {i : Fin v.canonical.length}
    (h : v.canonical.findFinIdx? (·.hash == hash) = some i) :
    v.canonical[i].hash = hash ∧
      ∀ j : Fin v.canonical.length, j < i → v.canonical[j].hash ≠ hash := by
  obtain ⟨hi, hj⟩ := List.findFinIdx?_eq_some_iff.mp h
  exact ⟨by simpa using hi, fun j hji => by simpa using hj j hji⟩

/-- A build that succeeds builds on the first canonical block whose stored hash is the parent hash.

The parent hash of the block is the header hash of that block.

The block passes the state transition on the chain up to that block, without the proof of work. -/
theorem stateTransition_of_buildBlock {v : ChainView} {p : BuildBlockParams} {fork : Fork}
    {built : BuiltPayload fork} (h : buildBlock v p = .ok ⟨fork, built⟩) :
    ∃ i : Fin v.canonical.length, v.canonical[i].hash = p.parentHash ∧
      (∀ j : Fin v.canonical.length, j < i → v.canonical[j].hash ≠ p.parentHash) ∧
      v.canonical[i].block.header.hash = .ok built.block.header.parentHash ∧
      stateTransition (v.chainAt i i.isLt) built.block false = .ok built.postState := by
  obtain ⟨i, hi, hParent, hState, -⟩ := buildBlock_core h
  obtain ⟨hHash, hFirst⟩ := hash_of_findFinIdx? hi
  exact ⟨i, hHash, hFirst, hParent, hState⟩

/-- On a valid view, a block that a build returns has the given parent hash.

The view ties the stored hash of each block to the hash of its header. -/
theorem parentHash_of_buildBlock {v : ChainView} {checkSeal : Bool} (hv : v.Valid checkSeal)
    {p : BuildBlockParams} {fork : Fork} {built : BuiltPayload fork}
    (h : buildBlock v p = .ok ⟨fork, built⟩) :
    built.block.header.parentHash = p.parentHash := by
  obtain ⟨i, hi, hParent, -⟩ := buildBlock_core h
  -- The stored hash of the parent is its header hash.
  have hStored := hv.hash v.canonical[i] (List.mem_append_left _ (List.getElem_mem i.isLt))
  rw [hStored] at hParent
  exact (Except.ok.inj hParent).symm.trans (hash_of_findFinIdx? hi).1

/-- A block that a build returns holds the given transactions, in order, and the given extra data.

Its fee recipient is the one that the attributes suggest.

Without transactions or extra data it holds none. -/
theorem buildBlock_fields {v : ChainView} {p : BuildBlockParams} {fork : Fork}
    {built : BuiltPayload fork} (h : buildBlock v p = .ok ⟨fork, built⟩) :
    decodeTransactions fork 0 (p.transactions.getD []) = .ok built.block.transactions ∧
      built.block.header.extraData = p.extraData.getD .empty ∧
      built.block.header.coinbase = p.attributes.2.suggestedFeeRecipient := by
  obtain ⟨-, -, -, -, hTxs, hExtra, hCoinbase, -⟩ := buildBlock_core h
  exact ⟨hTxs, hExtra, hCoinbase⟩

/-- A block that a build returns takes the fields of the given attributes. -/
theorem buildBlock_attributes {v : ChainView} {p : BuildBlockParams} {fork : Fork}
    {built : BuiltPayload fork}
    -- The build succeeds with a block of the fork `fork`.
    (h : buildBlock v p = .ok ⟨fork, built⟩) :
    -- The timestamp is that of the attributes.
    built.block.header.timestamp.toNat = p.attributes.2.timestamp.toNat ∧
      -- The RANDAO mix is that of the attributes.
      built.block.header.prevRandao = p.attributes.2.prevRandao ∧
      -- At the forks that have them, the withdrawals are those of the attributes.
      sinceValue built.block.withdrawals = sinceValue p.attributes.2.withdrawals ∧
      -- At the forks that have it, the beacon root is that of the attributes.
      sinceValue built.block.header.parentBeaconBlockRoot =
        sinceValue p.attributes.2.parentBeaconBlockRoot ∧
      -- At the forks that have it, the slot number is that of the attributes.
      sinceValue built.block.header.slotNumber = sinceValue p.attributes.2.slotNumber := by
  obtain ⟨-, -, -, -, -, -, -, hA⟩ := buildBlock_core h
  exact hA

/-- A build on a parent hash that no canonical block stores fails with invalid parameters. -/
theorem buildBlock_eq_error_of_not_canonical {v : ChainView} {p : BuildBlockParams}
    (h : ∀ r ∈ v.canonical, r.hash ≠ p.parentHash) :
    buildBlock v p = .error (RpcError.invalidParams "unknown or non-canonical parent block") := by
  have hn : v.canonical.findFinIdx? (·.hash == p.parentHash) = none := by
    rw [List.findFinIdx?_eq_none_iff]
    intro r hr
    simpa using h r hr
  unfold buildBlock
  rw [hn]

/-! ## The commit method -/

/-- A commit that succeeds appends one canonical block, the new head, and drops the pending block.

The block is the one that a build on the old head gives, and it follows the old head. -/
theorem commitBlock_eq_ok {v v' : ChainView} {p : BuildBlockParams}
    -- The commit succeeds with the view `v'`.
    (h : commitBlock v p = .ok v') :
    -- The record of the new block.
    ∃ r : BlockRecord,
      -- The new view appends it to the canonical chain, drops the pending block, keeps the rest.
      v' = v.pushHead r ∧
      -- Its block and its state are those of the build on the head.
      (∃ built : BuiltPayload r.fork, buildBlockAt v v.headIndex p = .ok ⟨r.fork, built⟩ ∧
        built.block = r.block ∧ built.postState = r.postState) ∧
      -- Its hash is the hash of its header.
      r.block.header.hash = .ok r.hash ∧
      -- It follows the old head by the state transition, with or without the seal.
      ∀ checkSeal, ChainView.Follows (v.chainAt _ v.headIndex.isLt) checkSeal r := by
  unfold commitBlock at h
  cases hb : buildBlockAt v v.headIndex p with
  | error e => simp [hb, bind, Except.bind] at h
  | ok b =>
    obtain ⟨fork, built⟩ := b
    cases hh : built.block.header.hash with
    | error e => simp [hb, hh, bind, Except.bind, Except.mapError] at h
    | ok hash =>
      cases hr : Execution.Rpc.BlockRecord.ofRun (v.chainAt _ v.headIndex.isLt) built.block hash
          built.postState with
      | error e => simp [hb, hh, hr, bind, Except.bind, Except.mapError] at h
      | ok r =>
        simp only [hb, hh, hr, bind, Except.bind, Except.mapError, pure, Except.pure,
          Except.ok.injEq] at h
        obtain ⟨hParis, -, -, hState, -⟩ := buildBlockAt_eq_ok hb
        -- From Paris, the seal changes nothing, so the record follows the head either way.
        have hFollows := fun checkSeal => ChainView.follows_of_ofRun
          ((stateTransition_seal_of_paris_le _ _ checkSeal hParis).trans hState) hr
        -- The record holds the block, its hash and its state.
        unfold Execution.Rpc.BlockRecord.ofRun at hr
        cases hrun : runBody (v.chainAt _ v.headIndex.isLt) built.block with
        | error e => simp [hrun, bind, Except.bind] at hr
        | ok result =>
          simp only [hrun, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hr
          subst hr
          exact ⟨_, h.symm, ⟨built, rfl, rfl, rfl⟩, hh, hFollows⟩

/-- The parameters that the build reads after the parent hash keep the given parent hash. -/
theorem buildOnParams_parentHash {hash : Hash32} {a t e : Lean.Json} {p : BuildBlockParams}
    (h : buildOnParams hash a t e = .ok p) : p.parentHash = hash := by
  unfold buildOnParams at h
  obtain ⟨_, -, h⟩ := bind_ok_iff.mp h
  obtain ⟨_, -, h⟩ := bind_ok_iff.mp h
  -- The check of the extra data passes, then the transactions read.
  simp only at h
  split at h
  · obtain ⟨_, hThrow, -⟩ := bind_ok_iff.mp h
    cases hThrow
  · obtain ⟨_, -, h⟩ := bind_ok_iff.mp h
    cases h
    rfl

/-- The parameters of a commit name the head as parent. -/
theorem commitBlockParams_parentHash {v : ChainView} {params : List Lean.Json}
    {p : BuildBlockParams} (h : commitBlockParams v params = .ok p) :
    p.parentHash = v.head.hash := by
  unfold commitBlockParams at h
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
  split at h <;> first | cases h | exact buildOnParams_parentHash h

/-- On a valid view, the head after a commit has the old head as parent, one number above it. -/
theorem commitBlock_head {v v' : ChainView} {checkSeal : Bool} (hv : v.Valid checkSeal)
    {p : BuildBlockParams} (h : commitBlock v p = .ok v') :
    v'.head.block.header.parentHash = v.head.hash ∧
      v'.head.block.header.number = v.head.block.header.number + 1 := by
  obtain ⟨r, rfl, ⟨built, hb, hBlock, -⟩, -, -⟩ := commitBlock_eq_ok h
  obtain ⟨-, hNumber, hParent, -⟩ := buildBlockAt_eq_ok hb
  -- The stored hash of the old head is its header hash.
  have hStored := hv.hash v.head (List.mem_append_left _ (List.getLast_mem _))
  have hNew : (v.pushHead r).head = r := by
    simp [ChainView.pushHead, ChainView.head]
  rw [hNew, ← hBlock, ChainView.head_eq_getElem]
  rw [ChainView.head_eq_getElem] at hStored
  simp only [Fin.getElem_fin] at hParent hNumber
  rw [hStored] at hParent
  exact ⟨(Except.ok.inj hParent).symm, hNumber⟩

/-- A commit that succeeds keeps a view valid. -/
theorem valid_commitBlock {v v' : ChainView} {checkSeal : Bool} (hv : v.Valid checkSeal)
    {p : BuildBlockParams} (h : commitBlock v p = .ok v') : v'.Valid checkSeal := by
  obtain ⟨r, rfl, -, hHash, hFollows⟩ := commitBlock_eq_ok h
  have hlen := List.length_pos_iff.mpr v.nonempty
  -- The lowest block stays.
  have hLowest : (v.pushHead r).lowest = v.lowest := by
    simp [ChainView.pushHead, ChainView.lowest, List.head_append_of_ne_nil v.nonempty]
  -- The chain after an old canonical block stays.
  have hChain : ∀ i (hi : i < v.canonical.length) hi',
      (v.pushHead r).chainAt i hi' = v.chainAt i hi := by
    intro i hi hi'
    simp only [ChainView.pushHead, ChainView.chainAt, List.getElem_append_left hi,
      List.take_append_of_le_length (by omega : i + 1 ≤ v.canonical.length)]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    simp only [ChainView.pushHead, List.mem_append, List.mem_singleton] at hx
    rcases hx with (hx | rfl) | hx
    · exact hv.hash x (List.mem_append_left _ hx)
    · exact hHash
    · exact hv.hash x (List.mem_append_right _ (List.mem_filter.mp hx).1)
  · rw [hLowest]
    intro x hx
    simp only [ChainView.pushHead, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact hv.fork _ List.mem_cons_self
    · exact hv.fork x (List.mem_cons_of_mem _ (List.mem_filter.mp hx).1)
  · rw [hLowest]; exact hv.history
  · rw [hLowest]; exact hv.lowest
  · intro i hi
    simp only [ChainView.pushHead, List.length_append, List.length_singleton] at hi
    by_cases hi' : i + 1 < v.canonical.length
    · rw [hChain i (by omega)]
      have hOld : (v.pushHead r).canonical[i + 1] = v.canonical[i + 1] :=
        List.getElem_append_left hi'
      rw [hOld]
      exact hv.follows i hi'
    · -- The new block follows the old head.
      obtain rfl : i = v.headIndex.1 := by simp only [ChainView.headIndex]; omega
      rw [hChain _ v.headIndex.isLt]
      have hNew : (v.pushHead r).canonical[v.headIndex.1 + 1] = r := by
        simp [ChainView.pushHead, ChainView.headIndex, Nat.sub_add_cancel hlen]
      rw [hNew]
      exact hFollows checkSeal
  · intro q hq
    cases hq

/-- Only a commit that succeeds changes the view, and it answers the hash of the new head.

Every other testing method, and every method that fails, leaves the view as it was. -/
theorem dispatchTesting_view {v v' : ChainView} {method : String} {params : List Lean.Json}
    {out : Except RpcError Lean.Json}
    -- A testing method answers `out`, with the view `v'` after it.
    (h : dispatchTesting v method params = some (out, v')) :
    -- The view stays.
    v' = v ∨
      -- Or the method is the commit.
      method = "testing_commitBlockV1" ∧
        -- Its parameters read as `p`.
        ∃ p, commitBlockParams v params = .ok p ∧
          -- The commit on `p` gives the view `v'`.
          commitBlock v p = .ok v' ∧
          -- The answer is the hash of the new head.
          out = .ok (Execution.Rpc.hash32Json v'.head.hash) := by
  unfold dispatchTesting at h
  split at h
  · exact .inl (Prod.mk.inj (Option.some.inj h)).2.symm
  · cases hc : commitBlockParams v params >>= commitBlock v with
    | error e =>
      rw [hc] at h
      exact .inl (Prod.mk.inj (Option.some.inj h)).2.symm
    | ok w =>
      rw [hc] at h
      obtain ⟨hout, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      obtain ⟨p, hp, hw⟩ := bind_ok_iff.mp hc
      exact .inr ⟨rfl, p, hp, hw, hout.symm⟩
  · cases h

/-- A testing method that fails leaves the view as it was: a failed commit keeps the head. -/
theorem dispatchTesting_error {v v' : ChainView} {method : String} {params : List Lean.Json}
    {e : RpcError} (h : dispatchTesting v method params = some (.error e, v')) : v' = v := by
  rcases dispatchTesting_view h with h | ⟨-, -, -, -, h⟩
  · exact h
  · cases h

/-- Every answer with the testing methods keeps a view valid. -/
theorem valid_answerTesting {v : ChainView} {checkSeal : Bool} (hv : v.Valid checkSeal)
    (r : Execution.Rpc.Request) : (answerTesting v r).2.Valid checkSeal := by
  unfold answerTesting
  cases hd : dispatchTesting v r.method r.params with
  | none => exact hv
  | some a =>
    obtain ⟨out, v'⟩ := a
    rcases dispatchTesting_view hd with rfl | ⟨-, p, -, hc, -⟩
    · exact hv
    · exact valid_commitBlock hv hc

/-- A request or a batch with the testing methods keeps a view valid. -/
theorem valid_serveTesting {v : ChainView} {checkSeal : Bool} (hv : v.Valid checkSeal)
    (request : Except String Lean.Json) : (serveTesting v request).2.Valid checkSeal :=
  ChainView.serveWith_preserves (P := fun w : ChainView => w.Valid checkSeal)
    (fun r _ hw => valid_answerTesting hw r) request hv

end EthLib.Engine
