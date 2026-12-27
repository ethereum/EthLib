module

public import EthLib.Engine.Testing
public import EthLib.Engine.Proofs.BuildPayload
public import EthLib.Engine.Proofs.ForkchoiceUpdated
public import EthLib.Execution.Proofs.Rpc.View
public import EthLib.Execution.Proofs.Rpc.Methods

/-!
# Proofs: the testing methods of the chain view

A build gives a block on the block of the parent hash, on or off the canonical chain.

That block passes the state transition there, with the given contents.

Off the canonical chain, it runs on the stored state of its parent, which the view does not check.

A parent hash that names no block of the view gives invalid parameters.

A commit appends a built block on the head and keeps a valid view valid; a failure changes nothing.
-/

public section

namespace EthLib.Engine

open EthLib.Base
open EthLib.Execution.Blocks
open EthLib.Execution.Rpc (BlockRecord ChainView)
open EthLib.Serialization.JsonRpc (RpcError)
open EthLib.Execution.State (stateRoot)
open EthLib.Cryptography.Hash.Keccak (keccak256)

/-- A build on a chain that ends at `parent` gives a block on it, with the given contents.

Its fork is Paris or later, and it passes the state transition there, without the proof of work. -/
theorem buildBlockOn_eq_ok {chain : BlockChain} {parent : BlockRecord}
    {p : BuildBlockParams} {fork : Fork} {built : BuiltPayload fork}
    -- The last recent block of the chain is `parent`.
    (hLast : chain.recent.getLast? = some parent.recent)
    -- The build succeeds with a block of the fork `fork`.
    (h : buildBlockOn chain parent p = .ok ⟨fork, built⟩) :
    -- The fork is Paris or later.
    .paris ≤ fork ∧
      -- The block is numbered one above `parent`.
      built.block.header.number = parent.block.header.number + 1 ∧
      -- The parent hash of the block is the header hash of `parent`.
      parent.block.header.hash = .ok built.block.header.parentHash ∧
      -- The block passes the state transition on the chain, without the proof of work.
      stateTransition chain built.block false = .ok built.postState ∧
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
  unfold buildBlockOn at h
  obtain ⟨_, attributes, transactions, -, hCheck, hDecode, hBuild⟩ :=
    buildPayload_of_buildPayloadOnChain (mapError_ok_iff.mp h)
  -- The checked attributes keep the fields of the given ones, at a fork that a version takes.
  obtain ⟨-, hTake, hAt, -⟩ := checkAttributes_eq_ok_iff.mp hCheck
  have hParis := (exists_attributesTakeFork_iff fork).mp ⟨_, hTake⟩
  obtain ⟨hT, hR, -, hW, hB, hS, -⟩ := PayloadAttributes.atFork_fields hAt
  obtain ⟨hTs, hRa, hW', hB', hS', hCoinbase, hExtra, hTxs, parent', hParent', hParentHash,
    hNumber, -⟩ := buildPayload_fields hBuild
  -- The last block of the chain is `parent`.
  rw [hLast] at hParent'
  cases hParent'
  exact ⟨hParis, hNumber, hParentHash, stateTransition_of_buildPayload hBuild, hTxs ▸ hDecode,
    hExtra, hCoinbase, hTs.trans (by rw [hT]), hRa.trans hR, by rw [hW', hW], by rw [hB', hB],
    by rw [hS', hS]⟩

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
      sinceValue built.block.header.slotNumber = sinceValue p.attributes.2.slotNumber :=
  -- The last block of the chain up to `i` is the canonical block at `i`.
  buildBlockOn_eq_ok (ChainView.chainAt_getLast i i.isLt) h

/-- The last recent block of a chain that ends at a block of the view is that block. -/
theorem recentTo_getLast? (v : ChainView) (n : Nat) (r : BlockRecord) :
    (recentTo v n r).getLast? = some r.recent := by
  cases n with
  | zero => rfl
  | succ n =>
    unfold recentTo
    simp only
    split
    · simp
    · split <;> simp

/-- The last recent block of the chain after a block off the canonical chain is that block. -/
theorem sideChain_getLast? (v : ChainView) (r : BlockRecord) :
    (sideChain v r).recent.getLast? = some r.recent :=
  recentTo_getLast? v _ r

/-- Where a build finds its parent: a canonical block, else a block off the canonical chain.

The parent `r` has the hash `hash`, and the build runs on the chain `chain` that ends at it. -/
def BuildParent (v : ChainView) (hash : Hash32) (r : BlockRecord) (chain : BlockChain) : Prop :=
  -- The first canonical block with that stored hash, and the chain up to it.
  (∃ i : Fin v.canonical.length, v.canonical[i] = r ∧ chain = v.chainAt i i.isLt ∧
      v.canonical[i].hash = hash ∧
      ∀ j : Fin v.canonical.length, j < i → v.canonical[j].hash ≠ hash) ∨
    -- Else no canonical block has the hash, and `r` is the first such block off the chain.
    ((∀ q ∈ v.canonical, q.hash ≠ hash) ∧ v.side.find? (·.hash == hash) = some r ∧
      chain = sideChain v r)

/-- A parent that a build finds has the hash that names it, and the view holds it. -/
theorem BuildParent.hash_mem {v : ChainView} {hash : Hash32} {r : BlockRecord}
    {chain : BlockChain} (h : BuildParent v hash r chain) :
    r.hash = hash ∧ r ∈ v.canonical ++ v.side := by
  rcases h with ⟨i, rfl, -, hHash, -⟩ | ⟨-, hFind, -⟩
  · exact ⟨hHash, List.mem_append_left _ (List.getElem_mem i.isLt)⟩
  · exact ⟨by simpa using List.find?_some hFind,
      List.mem_append_right _ (List.mem_of_find?_eq_some hFind)⟩

/-- What a build that succeeds gives, from the payload builder, on the chain of its parent. -/
private theorem buildBlock_core {v : ChainView} {p : BuildBlockParams} {fork : Fork}
    {built : BuiltPayload fork}
    -- The build succeeds with a block of the fork `fork`.
    (h : buildBlock v p = .ok ⟨fork, built⟩) :
    -- The build finds the parent `r`, with the chain `chain` that ends at it.
    ∃ r chain, BuildParent v p.parentHash r chain ∧
      -- The parent hash of the block is the header hash of `r`.
      r.block.header.hash = .ok built.block.header.parentHash ∧
      -- The block passes the state transition on that chain, without the proof of work.
      stateTransition chain built.block false = .ok built.postState ∧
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
    obtain ⟨hHash, hFirst⟩ := List.findFinIdx?_eq_some_iff.mp hi
    exact ⟨_, _, .inl ⟨i, rfl, rfl, by simpa using hHash,
      fun j hji => by simpa using hFirst j hji⟩, hRest⟩
  · rename_i hNone
    split at h
    · rename_i r hr
      obtain ⟨-, -, hRest⟩ := buildBlockOn_eq_ok (sideChain_getLast? v r) h
      have hNot : ∀ q ∈ v.canonical, q.hash ≠ p.parentHash := by
        intro q hq
        simpa using List.findFinIdx?_eq_none_iff.mp hNone q hq
      exact ⟨r, _, .inr ⟨hNot, hr, rfl⟩, hRest⟩
    · cases h

/-- A build that succeeds gives a block that passes the state transition on its parent.

Off the canonical chain, it runs on the stored parent state, which the view does not check. -/
theorem stateTransition_of_buildBlock {v : ChainView} {p : BuildBlockParams} {fork : Fork}
    {built : BuiltPayload fork}
    -- The build succeeds with a block of the fork `fork`.
    (h : buildBlock v p = .ok ⟨fork, built⟩) :
    -- The build finds the parent `r` of the parent hash, with the chain `chain` that ends at it.
    --
    -- Off the canonical chain, that chain has the ancestors of `r` that the view holds.
    ∃ r chain, BuildParent v p.parentHash r chain ∧
      -- The parent hash of the block is the header hash of the parent.
      r.block.header.hash = .ok built.block.header.parentHash ∧
      -- The block passes the state transition on that chain, without the proof of work.
      stateTransition chain built.block false = .ok built.postState := by
  obtain ⟨r, chain, hParent, hHash, hState, -⟩ := buildBlock_core h
  exact ⟨r, chain, hParent, hHash, hState⟩

/-- The chain of a parent that a build finds has the stored state of that parent. -/
theorem BuildParent.state_eq {v : ChainView} {hash : Hash32} {r : BlockRecord}
    {chain : BlockChain} (h : BuildParent v hash r chain) : chain.state = r.postState := by
  rcases h with ⟨i, rfl, rfl, -⟩ | ⟨-, -, rfl⟩ <;> rfl

/-- A build on a valid view runs on the state with the state root of its parent header.

A side block with the parent hash must store the state of its header. -/
theorem stateRoot_of_buildBlock {v : ChainView} {checkSeal : Bool} {p : BuildBlockParams}
    {fork : Fork} {built : BuiltPayload fork}
    -- The view follows the state transition from its lowest block on.
    (hv : v.Valid checkSeal)
    -- A block off the canonical chain with the parent hash stores the state root of its header.
    (hSide : ∀ q ∈ v.side, q.hash = p.parentHash →
      stateRoot keccak256 q.postState = .ok q.block.header.stateRoot)
    -- The build succeeds with a block of the fork `fork`.
    (h : buildBlock v p = .ok ⟨fork, built⟩) :
    -- The build finds the parent `r`, with the chain `chain` that ends at it.
    ∃ r chain, BuildParent v p.parentHash r chain ∧
      -- The state of the chain has the state root of the header of the parent.
      stateRoot keccak256 chain.state = .ok r.block.header.stateRoot ∧
      -- The block passes the state transition on that chain, without the proof of work.
      stateTransition chain built.block false = .ok built.postState := by
  obtain ⟨r, chain, hParent, -, hState⟩ := stateTransition_of_buildBlock h
  refine ⟨r, chain, hParent, ?_, hState⟩
  rw [hParent.state_eq]
  obtain ⟨hHash, hMem⟩ := BuildParent.hash_mem hParent
  rcases List.mem_append.mp hMem with hMem | hMem
  · exact hv.stateRoot_eq hMem
  · exact hSide r hMem hHash

/-- On a valid view, a block that a build returns has the given parent hash.

The view ties the stored hash of each block to the hash of its header. -/
theorem parentHash_of_buildBlock {v : ChainView} {checkSeal : Bool} (hv : v.Valid checkSeal)
    {p : BuildBlockParams} {fork : Fork} {built : BuiltPayload fork}
    (h : buildBlock v p = .ok ⟨fork, built⟩) :
    built.block.header.parentHash = p.parentHash := by
  obtain ⟨r, _, hParent, hHeader, -⟩ := buildBlock_core h
  obtain ⟨hHash, hMem⟩ := BuildParent.hash_mem hParent
  -- The stored hash of the parent is its header hash.
  rw [hv.hash r hMem] at hHeader
  exact (Except.ok.inj hHeader).symm.trans hHash

/-- A block that a build returns holds the given transactions, in order, and the given extra data.

Its fee recipient is the one that the attributes suggest.

Without transactions or extra data it holds none. -/
theorem buildBlock_fields {v : ChainView} {p : BuildBlockParams} {fork : Fork}
    {built : BuiltPayload fork} (h : buildBlock v p = .ok ⟨fork, built⟩) :
    decodeTransactions fork 0 (p.transactions.getD []) = .ok built.block.transactions ∧
      built.block.header.extraData = p.extraData.getD .empty ∧
      built.block.header.coinbase = p.attributes.2.suggestedFeeRecipient := by
  obtain ⟨-, -, -, -, -, hTxs, hExtra, hCoinbase, -⟩ := buildBlock_core h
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
  obtain ⟨-, -, -, -, -, -, -, -, hA⟩ := buildBlock_core h
  exact hA

/-- A build on a parent hash that no block of the view stores fails with invalid parameters.

The view holds the block neither on the canonical chain nor off it. -/
theorem buildBlock_eq_error_of_unknown {v : ChainView} {p : BuildBlockParams}
    -- No canonical block has the hash.
    (hCanonical : ∀ r ∈ v.canonical, r.hash ≠ p.parentHash)
    -- No block off the canonical chain has it.
    (hSide : ∀ r ∈ v.side, r.hash ≠ p.parentHash) :
    buildBlock v p = .error (RpcError.invalidParams "unknown parent block") := by
  have hn : v.canonical.findFinIdx? (·.hash == p.parentHash) = none := by
    rw [List.findFinIdx?_eq_none_iff]
    intro r hr
    simpa using hCanonical r hr
  have hs : v.side.find? (·.hash == p.parentHash) = none := by
    rw [List.find?_eq_none]
    intro r hr
    simpa using hSide r hr
  unfold buildBlock
  rw [hn, hs]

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
