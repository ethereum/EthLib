module

public import EthLib.Execution.Proofs.Blocks.AccessListRebuild
public import EthLib.Execution.Proofs.Blocks.NoncesFit
public import EthLib.Execution.Proofs.Blocks.SystemCallFollow
public import EthLib.Execution.Proofs.Blocks.WithdrawalFollow
public import EthLib.Execution.Proofs.Transactions.FrameRebuild
public import EthLib.Execution.Proofs.Transactions.Rebuild
import EthLib.Execution.Proofs.Transactions.FrameInclusion
import EthLib.Execution.Proofs.Transactions.FrameValidity

/-!
# Proofs: the access list of a block rebuilds the state after it

From Glamsterdam, the list that the header commits to rebuilds the state after the block.

It needs codes that match their hashes, no delegation at nonce 0, and few enough transactions.

It also needs that the block wipes no storage of an account that had nonce 0, no code and storage.

Source: [EIP-7928, Recording Semantics by Change Type][eip7928].

[eip7928]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-7928.md#recording-semantics-by-change-type
-/

@[expose] public section

namespace EthLib.Execution.Blocks

open EthLib.Base
open EthLib.Cryptography.Hash.Keccak (keccak256)
open EthLib.Execution.Evm
open EthLib.Execution.State
open EthLib.Execution.Transactions

/-- A block state that can be rebuilt, where no account with nonce 0 holds a delegation.

Each code read has its hash, and no account with nonce 0 and no code holds storage.

From Hegotá, the state also stores the code of each account with nonce 0. -/
def RebuildableBlock (fork : Fork) (block : BlockState) : Prop :=
  Rebuildable block ∧ DelegationsHaveNonce fork (.ofBlock block)

/-- From Hegotá, no code that a transaction of the block finds collides with an indicator it lists.

The block state before the transaction lists hashes of indicators of EIP-7702.

The codes are those that it returns at these hashes.

They are the codes of the state before the block and those that the block wrote, finitely many.

SETSELFDELEGATE, by [EIP-7851][eip7851], makes this needed.

It can give an account with nonce 0 the hash of its indicator.

An authorization would then store its own indicator under that hash, if the two hashes collide.

It binds nothing before Hegotá.

It is an assumption on Keccak-256: it fails only for an explicit collision.

[eip7851]: https://github.com/ethereum/EIPs/blob/2531ce094ea203db1999382143aa12b081b524e1/EIPS/eip-7851.md#setselfdelegate
-/
def IndicatorsApartIn {fork : Fork} (chain : BlockChain) (block : Block fork Transaction) : Prop :=
  .hegota ≤ fork → ∀ hashes, recentHashes chain.recent = .ok hashes →
    TransactionsMeet (blockEnvironment chain.config hashes block.header chain.parentFork none
        chain.verifiers) block
      ⟨chain.state, ∅, ∅, ∅, ∅⟩ fun before tx => IndicatorsApart tx.authorizations (.ofBlock before)

/-- The transactions of the block meet the hypothesis of each, which binds only from Hegotá. -/
theorem IndicatorsApartIn.meet {fork : Fork} {chain : BlockChain} {block : Block fork Transaction}
    (apart : IndicatorsApartIn chain block) (hashes : List Hash32)
    (hh : recentHashes chain.recent = .ok hashes) :
    TransactionsMeet (blockEnvironment chain.config hashes block.header chain.parentFork none
        chain.verifiers) block
      ⟨chain.state, ∅, ∅, ∅, ∅⟩
      fun before tx => .hegota ≤ fork → IndicatorsApart tx.authorizations (.ofBlock before) :=
  fun body hbody before item hv hf => apart hf hashes hh body hbody before item hv

/-- Each transaction of the block meets the indicator hypothesis and the nonce-manager hypothesis.

The first binds from Hegotá, the second from the provisional fork.

From the provisional fork, a keyed frame transaction needs a nonce or code at the nonce manager.

The state before the block must hold it. -/
theorem IndicatorsApartIn.meet_nonceManager {fork : Fork} {chain : BlockChain}
    {block : Block fork Transaction} (apart : IndicatorsApartIn chain block)
    (nonceManager : .provisional ≤ fork →
      (∃ frame, .frame frame ∈ block.transactions ∧ frame.nonceKeys ≠ []) →
      NonceManagerReady ⟨chain.state, ∅, ∅, ∅, ∅⟩)
    (hashes : List Hash32) (hh : recentHashes chain.recent = .ok hashes) :
    TransactionsMeet (blockEnvironment chain.config hashes block.header chain.parentFork none
        chain.verifiers) block
      ⟨chain.state, ∅, ∅, ∅, ∅⟩
      fun before tx => (.hegota ≤ fork → IndicatorsApart tx.authorizations (.ofBlock before)) ∧
        (.provisional ≤ fork → ∀ frame, tx = .frame frame → frame.nonceKeys ≠ [] →
          NonceManagerReady ⟨chain.state, ∅, ∅, ∅, ∅⟩) :=
  fun body hbody before item hv => ⟨apart.meet hashes hh body hbody before item hv,
    fun hf frame hframe hkeys => nonceManager hf ⟨frame, hframe ▸ List.fst_mem_of_mem_zipIdx (by
      -- The fold visits only the transactions of the block.
      obtain ⟨pre, post, hxs, -⟩ := hv
      rw [hxs]
      exact List.mem_append_right _ List.mem_cons_self), hkeys⟩⟩

/-- On a state where no account with nonce 0 and no code holds storage, every wipe is allowed. -/
theorem _root_.EthLib.Execution.State.Rebuildable.wipeAllowed {pre : State}
    (valid : Rebuildable ⟨pre, ∅, ∅, ∅, ∅⟩)
    (address : Address) : WipeAllowed pre address := by
  by_cases hnc : HasNonceOrCode (.ofBlock ⟨pre, ∅, ∅, ∅, ∅⟩) address
  · exact .inl hnc
  · obtain ⟨hnonce, hcode⟩ := not_hasNonceOrCode_iff.mp hnc
    refine .inr fun key => ?_
    have h := valid.storage address hnonce hcode key
    unfold TransactionState.getStorage TransactionState.ofBlock at h
    simpa [StorageMap.slot] using h

/-- From Dencun, the calls of a body keep a block state ready on `pre`.

The builder follows each call whose wipes are allowed on `pre`.

That covers the nonces of EIP-8253, the system calls, each transaction and the withdrawals.

From the provisional fork, a keyed frame transaction needs a nonce or code at the nonce manager.

The state before the block must hold it.

Dencun is needed for the transactions, which then delete only accounts that they created.

From Hegotá, no indicator of EIP-7851 may have the hash of the empty code. -/
theorem keepsFollowable_rebuildReady {fork : Fork} (hfork : .dencun ≤ fork)
    (pre : State) (env : BlockEnvironment fork)
    (nonempty : .hegota ≤ fork → Transactions.IndicatorsNotEmpty) :
    KeepsFollowable env (RebuildReady fork pre) (WipeAllowed pre)
      fun block tx => (.hegota ≤ fork → IndicatorsApart tx.authorizations (.ofBlock block)) ∧
        (.provisional ≤ fork → ∀ frame, tx = .frame frame → frame.nonceKeys ≠ [] →
          NonceManagerReady ⟨pre, ∅, ∅, ∅, ∅⟩) := by
  have hsd : .spuriousDragon ≤ fork := Nat.le_trans (by decide) hfork
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- The nonces of EIP-8253 only set nonces to 1.
    intro block tx ready h
    have valid := bumpNonces_induction (P := RebuildState fork block)
      (RebuildState.ofBlock ready.code ready.delegations)
      (fun _ _ _ hp hm => hp.setNonceOne hm) h
    exact ⟨valid.parent, valid.rebuildReady ready, valid.followable ready.plain⟩
  · intro block target data out ready h
    have valid := systemCall_rebuildState hsd ready.code ready.delegations nonempty h
    exact ⟨valid.parent, valid.rebuildReady ready, valid.followable ready.plain⟩
  · intro gas block tx included out ready apart _ h
    have valid :=
      processTransaction_rebuildEnd hfork apart.1 nonempty ready.code ready.delegations h
    exact ⟨valid.parent, valid.rebuildReady ready, valid.followable ready.plain⟩
  · rintro gas block frame included out ready ⟨-, hnm⟩ hincluded h
    -- An account with no nonce or code in the block state had none before the block.
    have nm : frame.nonceKeys = [] ∨ NonceManagerReady block := by
      by_cases late : Fork.provisional ≤ fork
      · exact or_iff_not_imp_left.mpr fun hkeys => Classical.byContradiction fun hnot =>
          (ready.plain _ hnot).1 (hnm late frame rfl hkeys)
      -- Before the provisional fork, the static rules leave the transaction no key.
      · exact .inl (checkFrameTransaction_nonceKeys (checkFrameInclusion_ok hincluded).1
          (Nat.lt_of_not_le late))
    have valid := processFrameTransaction_rebuildState hfork
      (checkFrameInclusion_rebuildState
        (RebuildState.ofBlock ready.code ready.delegations) hincluded)
      -- The checks start from the block state, with no pending code hash, and keep them.
      (fun _ => (checkFrameInclusion_pendingCode hincluded).trans rfl) nonempty nm h
    exact ⟨valid.parent, valid.rebuildReady ready, valid.followable ready.plain⟩
  · intro block withdrawals tx ready h
    have valid := withdrawalState_rebuildState ready.code ready.delegations h
    exact ⟨valid.parent, valid.rebuildReady ready, valid.followable ready.plain⟩

/-- From Glamsterdam, the list that the header commits to rebuilds the state after the block.

From the provisional fork, a keyed frame transaction needs a nonce or code at the nonce manager.

The state before the block must hold it.

From Hegotá, no code that a transaction finds may collide with an indicator that it lists.

The block must wipe no storage of an account that had nonce 0, no code and storage before it.

That is an assumption on the run: on mainnet, only a creation at one of 28 accounts breaks it.

From Hegotá, no indicator of EIP-7851 may have the hash of the empty code. -/
theorem stateTransition_rebuild_of_wipeAllowed {fork : Fork} {chain : BlockChain}
    {block : Block fork Transaction} {checkSeal : Bool} {post : State}
    (hFork : .glamsterdam ≤ fork)
    -- From the provisional fork, a keyed frame transaction needs a nonce or code at the manager.
    --
    -- The state before the block must hold it.
    --
    -- Keyed nonces write its slots outside its code, by EIP-8250.
    --
    -- An approval of EIP-8141 triggers those writes.
    (nonceManager : .provisional ≤ fork →
      (∃ frame, .frame frame ∈ block.transactions ∧ frame.nonceKeys ≠ []) →
      NonceManagerReady ⟨chain.state, ∅, ∅, ∅, ∅⟩)
    -- From Hegotá, no code that a transaction finds collides with an indicator it lists.
    (apart : IndicatorsApartIn chain block)
    -- From Hegotá, no indicator of EIP-7851 has the hash of the empty code.
    (nonempty : .hegota ≤ fork → Transactions.IndicatorsNotEmpty)
    -- Each code read in the state before the block has its hash.
    (hcode : ∀ hash code,
      (TransactionState.ofBlock ⟨chain.state, ∅, ∅, ∅, ∅⟩).getCode hash = .ok code →
        keccak256 code = hash)
    -- No account with nonce 0 there holds a delegation indicator.
    (hdelegations : DelegationsHaveNonce fork (.ofBlock ⟨chain.state, ∅, ∅, ∅, ∅⟩))
    -- The block has fewer than 2^32 - 1 transactions.
    (hlength : block.transactions.length < 2 ^ 32 - 1)
    -- Each account whose storage the body wipes had a nonce or code, or no storage, before it.
    --
    -- A creation wipes the storage at its address.
    --
    -- So no creation lands on an account with nonce 0, no code and storage.
    (hwipes : ∀ hashes output, recentHashes chain.recent = .ok hashes →
      applyBody chain.config (blockEnvironment chain.config hashes block.header
          chain.parentFork none chain.verifiers) block
        ⟨chain.state, ∅, ∅, ∅, ∅⟩ = .ok output →
      ∀ address ∈ output.block.storageClears, WipeAllowed chain.state address)
    (h : stateTransition chain block checkSeal = .ok post) :
    ∃ hashes output,
      recentHashes chain.recent = .ok hashes ∧
      applyBody chain.config (blockEnvironment chain.config hashes block.header
          chain.parentFork none chain.verifiers) block
        ⟨chain.state, ∅, ∅, ∅, ∅⟩ = .ok output ∧
      BlockAccessList.hash output.body.builder.build =
        .ok (block.header.blockAccessListHash hFork) ∧
      -- An account missing from a state reads as the empty account.
      ∀ address,
        ((post.getAccountOptional address).getD EMPTY_ACCOUNT).balance =
          output.body.builder.build.balanceAfter address
            ((chain.state.getAccountOptional address).getD EMPTY_ACCOUNT).balance ∧
        -- The nonce is in 64 bits, as the list holds it.
        UInt64.ofNat ((post.getAccountOptional address).getD EMPTY_ACCOUNT).nonce =
          output.body.builder.build.nonceAfter address
            (UInt64.ofNat ((chain.state.getAccountOptional address).getD EMPTY_ACCOUNT).nonce) ∧
        ((post.getAccountOptional address).getD EMPTY_ACCOUNT).codeHash =
          output.body.builder.build.codeHashAfter address
            ((chain.state.getAccountOptional address).getD EMPTY_ACCOUNT).codeHash ∧
        ∀ key, post.getStorage address key =
          output.body.builder.build.storageAfter address key
            (chain.state.getStorage address key) :=
  stateTransition_rebuild hFork
    (fun _ _ => keepsFollowable_rebuildReady (Nat.le_trans (by decide) hFork) chain.state _
      nonempty)
    (apart.meet_nonceManager nonceManager)
    (RebuildReady.start hcode hdelegations) hlength hwipes h

/-- From Glamsterdam, the list that the header commits to rebuilds the state after the block.

From the provisional fork, a keyed frame transaction needs a nonce or code at the nonce manager.

The state before the block must hold it.

From Hegotá, no code that a transaction finds may collide with an indicator that it lists.

Mainnet breaks its hypothesis with 28 accounts of nonce 0 and no code that hold storage.

From Hegotá, no indicator of EIP-7851 may have the hash of the empty code. -/
theorem stateTransition_rebuild_of_rebuildableBlock {fork : Fork} {chain : BlockChain}
    {block : Block fork Transaction} {checkSeal : Bool} {post : State}
    (hFork : .glamsterdam ≤ fork)
    -- From the provisional fork, a keyed frame transaction needs a nonce or code at the manager.
    --
    -- The state before the block must hold it.
    --
    -- Keyed nonces write its slots outside its code, by EIP-8250.
    --
    -- An approval of EIP-8141 triggers those writes.
    (nonceManager : .provisional ≤ fork →
      (∃ frame, .frame frame ∈ block.transactions ∧ frame.nonceKeys ≠ []) →
      NonceManagerReady ⟨chain.state, ∅, ∅, ∅, ∅⟩)
    -- From Hegotá, no code that a transaction finds collides with an indicator it lists.
    (apart : IndicatorsApartIn chain block)
    -- From Hegotá, no indicator of EIP-7851 has the hash of the empty code.
    (nonempty : .hegota ≤ fork → Transactions.IndicatorsNotEmpty)
    -- The state before the block must be rebuildable.
    --
    -- No account with nonce 0 there holds a delegation indicator.
    (hstart : RebuildableBlock fork ⟨chain.state, ∅, ∅, ∅, ∅⟩)
    -- The block has fewer than 2^32 - 1 transactions.
    (hlength : block.transactions.length < 2 ^ 32 - 1)
    (h : stateTransition chain block checkSeal = .ok post) :
    ∃ hashes output,
      recentHashes chain.recent = .ok hashes ∧
      applyBody chain.config (blockEnvironment chain.config hashes block.header
          chain.parentFork none chain.verifiers) block
        ⟨chain.state, ∅, ∅, ∅, ∅⟩ = .ok output ∧
      BlockAccessList.hash output.body.builder.build =
        .ok (block.header.blockAccessListHash hFork) ∧
      -- An account missing from a state reads as the empty account.
      ∀ address,
        ((post.getAccountOptional address).getD EMPTY_ACCOUNT).balance =
          output.body.builder.build.balanceAfter address
            ((chain.state.getAccountOptional address).getD EMPTY_ACCOUNT).balance ∧
        -- The nonce is in 64 bits, as the list holds it.
        UInt64.ofNat ((post.getAccountOptional address).getD EMPTY_ACCOUNT).nonce =
          output.body.builder.build.nonceAfter address
            (UInt64.ofNat ((chain.state.getAccountOptional address).getD EMPTY_ACCOUNT).nonce) ∧
        ((post.getAccountOptional address).getD EMPTY_ACCOUNT).codeHash =
          output.body.builder.build.codeHashAfter address
            ((chain.state.getAccountOptional address).getD EMPTY_ACCOUNT).codeHash ∧
        ∀ key, post.getStorage address key =
          output.body.builder.build.storageAfter address key
            (chain.state.getStorage address key) :=
  stateTransition_rebuild_of_wipeAllowed hFork nonceManager apart nonempty hstart.1.code hstart.2
    hlength
    (fun _ _ _ _ address _ => hstart.1.wipeAllowed address) h

/-- From Glamsterdam, the list that the header commits to gives each nonce after the block.

The hypotheses are those of the rebuild of the state after the block.

The state before the block must also hold every nonce at most 2^64 - 1.

From Hegotá, no indicator of EIP-7851 may have the hash of the empty code. -/
theorem stateTransition_rebuild_nonce_of_wipeAllowed {fork : Fork} {chain : BlockChain}
    {block : Block fork Transaction} {checkSeal : Bool} {post : State}
    (hFork : .glamsterdam ≤ fork)
    -- From the provisional fork, a keyed frame transaction needs a nonce or code at the manager.
    --
    -- The state before the block must hold it.
    --
    -- Keyed nonces write its slots outside its code, by EIP-8250.
    --
    -- An approval of EIP-8141 triggers those writes.
    (nonceManager : .provisional ≤ fork →
      (∃ frame, .frame frame ∈ block.transactions ∧ frame.nonceKeys ≠ []) →
      NonceManagerReady ⟨chain.state, ∅, ∅, ∅, ∅⟩)
    -- From Hegotá, no code that a transaction finds collides with an indicator it lists.
    (apart : IndicatorsApartIn chain block)
    -- From Hegotá, no indicator of EIP-7851 has the hash of the empty code.
    (nonempty : .hegota ≤ fork → Transactions.IndicatorsNotEmpty)
    (hcode : ∀ hash code,
      (TransactionState.ofBlock ⟨chain.state, ∅, ∅, ∅, ∅⟩).getCode hash = .ok code →
        keccak256 code = hash)
    (hdelegations : DelegationsHaveNonce fork (.ofBlock ⟨chain.state, ∅, ∅, ∅, ∅⟩))
    (hlength : block.transactions.length < 2 ^ 32 - 1)
    (hwipes : ∀ hashes output, recentHashes chain.recent = .ok hashes →
      applyBody chain.config (blockEnvironment chain.config hashes block.header
          chain.parentFork none chain.verifiers) block
        ⟨chain.state, ∅, ∅, ∅, ∅⟩ = .ok output →
      ∀ address ∈ output.block.storageClears, WipeAllowed chain.state address)
    (hfit : chain.state.NoncesFit) (h : stateTransition chain block checkSeal = .ok post) :
    ∃ hashes output,
      recentHashes chain.recent = .ok hashes ∧
      applyBody chain.config (blockEnvironment chain.config hashes block.header
          chain.parentFork none chain.verifiers) block
        ⟨chain.state, ∅, ∅, ∅, ∅⟩ = .ok output ∧
      BlockAccessList.hash output.body.builder.build =
        .ok (block.header.blockAccessListHash hFork) ∧
      ∀ address,
        ((post.getAccountOptional address).getD EMPTY_ACCOUNT).nonce =
          UInt64.toNat (output.body.builder.build.nonceAfter address
            (UInt64.ofNat ((chain.state.getAccountOptional address).getD EMPTY_ACCOUNT).nonce)) :=
  stateTransition_rebuild_nonce hFork
    (fun _ _ => keepsFollowable_rebuildReady (Nat.le_trans (by decide) hFork) chain.state _
      nonempty)
    (apart.meet_nonceManager nonceManager)
    (RebuildReady.start hcode hdelegations) hlength hwipes hfit h

/-- From Glamsterdam, the list that the header commits to gives each nonce after the block.

The state before the block must be rebuildable, and hold every nonce at most 2^64 - 1.

No account with nonce 0 there holds a delegation indicator.

The block has fewer than 2^32 - 1 transactions.

From the provisional fork, a keyed frame transaction needs a nonce or code at the nonce manager.

The state before the block must hold it.

From Hegotá, no code that a transaction finds may collide with an indicator that it lists.

From Hegotá, no indicator of EIP-7851 may have the hash of the empty code. -/
theorem stateTransition_rebuild_nonce_of_rebuildableBlock {fork : Fork} {chain : BlockChain}
    {block : Block fork Transaction} {checkSeal : Bool} {post : State}
    (hFork : .glamsterdam ≤ fork)
    -- From the provisional fork, a keyed frame transaction needs a nonce or code at the manager.
    --
    -- The state before the block must hold it.
    --
    -- Keyed nonces write its slots outside its code, by EIP-8250.
    --
    -- An approval of EIP-8141 triggers those writes.
    (nonceManager : .provisional ≤ fork →
      (∃ frame, .frame frame ∈ block.transactions ∧ frame.nonceKeys ≠ []) →
      NonceManagerReady ⟨chain.state, ∅, ∅, ∅, ∅⟩)
    -- From Hegotá, no code that a transaction finds collides with an indicator it lists.
    (apart : IndicatorsApartIn chain block)
    -- From Hegotá, no indicator of EIP-7851 has the hash of the empty code.
    (nonempty : .hegota ≤ fork → Transactions.IndicatorsNotEmpty)
    (hstart : RebuildableBlock fork ⟨chain.state, ∅, ∅, ∅, ∅⟩)
    (hlength : block.transactions.length < 2 ^ 32 - 1) (hfit : chain.state.NoncesFit)
    (h : stateTransition chain block checkSeal = .ok post) :
    ∃ hashes output,
      recentHashes chain.recent = .ok hashes ∧
      applyBody chain.config (blockEnvironment chain.config hashes block.header
          chain.parentFork none chain.verifiers) block
        ⟨chain.state, ∅, ∅, ∅, ∅⟩ = .ok output ∧
      BlockAccessList.hash output.body.builder.build =
        .ok (block.header.blockAccessListHash hFork) ∧
      ∀ address,
        ((post.getAccountOptional address).getD EMPTY_ACCOUNT).nonce =
          UInt64.toNat (output.body.builder.build.nonceAfter address
            (UInt64.ofNat ((chain.state.getAccountOptional address).getD EMPTY_ACCOUNT).nonce)) :=
  stateTransition_rebuild_nonce_of_wipeAllowed hFork nonceManager apart nonempty hstart.1.code
    hstart.2
    hlength (fun _ _ _ _ address _ => hstart.1.wipeAllowed address) hfit h

end EthLib.Execution.Blocks
