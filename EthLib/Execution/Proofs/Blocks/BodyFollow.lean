module

public import EthLib.Execution.Proofs.Blocks.AccessListRebuild
public import EthLib.Execution.Proofs.Blocks.NoEmptyAccount
public import EthLib.Execution.Proofs.Blocks.SystemCallFollow
public import EthLib.Execution.Proofs.Blocks.WithdrawalFollow
public import EthLib.Execution.Proofs.Transactions.FrameRebuild
public import EthLib.Execution.Proofs.Transactions.Inclusion
public import EthLib.Execution.Proofs.Transactions.Rebuild

/-!
# Proofs: the access list of a block rebuilds the state after it

From Glamsterdam, the list that the header commits to rebuilds the state after the block.

It needs codes that match their hashes and no delegation at nonce 0.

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

/-- From Hegotá, no code that a transaction of the block finds collides with an indicator it lists.

The block state before the transaction lists hashes of indicators of EIP-7702.

The codes are those that it returns at these hashes.

They are the codes of the state before the block and those that the block wrote, finitely many.

SETSELFDELEGATE, by [EIP-7851][eip7851], makes this needed.

It can give an account with nonce 0 the hash of its indicator.

An authorization would then store its own indicator under that hash, if the two hashes collide.

It binds nothing before Hegotá.

It is an assumption on Keccak-256: it fails only for an explicit collision.

[eip7851]: https://github.com/ethereum/EIPs/blob/870c91f28b184b0d2202b796a16a3b32ec56d355/EIPS/eip-7851.md#setselfdelegate
-/
def IndicatorsApartIn {fork : Fork} (chain : BlockChain) (block : Block fork Transaction) : Prop :=
  .hegota ≤ fork → ∀ hashes, recentHashes chain.recent = .ok hashes →
    TransactionsMeet (blockEnvironment chain.config hashes block.header none
        chain.verifiers) block
      ⟨chain.state, ∅, ∅, ∅, ∅⟩ fun before tx => IndicatorsApart tx.authorizations (.ofBlock before)

/-- The transactions of the block meet the hypothesis of each, which binds only from Hegotá. -/
theorem IndicatorsApartIn.meet {fork : Fork} {chain : BlockChain} {block : Block fork Transaction}
    (apart : IndicatorsApartIn chain block) (hashes : List Hash32)
    (hh : recentHashes chain.recent = .ok hashes) :
    TransactionsMeet (blockEnvironment chain.config hashes block.header none
        chain.verifiers) block
      ⟨chain.state, ∅, ∅, ∅, ∅⟩
      fun before tx => .hegota ≤ fork → IndicatorsApart tx.authorizations (.ofBlock before) :=
  fun body hbody before item hv hf => apart hf hashes hh body hbody before item hv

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

That covers the system calls, each transaction and the withdrawals.

Dencun is needed for the transactions, which then delete only accounts that they created.

From Hegotá, no indicator of EIP-7851 may have the hash of the empty code. -/
theorem keepsFollowable_rebuildReady {fork : Fork} (hfork : .dencun ≤ fork)
    (pre : State) (env : BlockEnvironment fork)
    (nonempty : .hegota ≤ fork → Transactions.IndicatorsNotEmpty) :
    KeepsFollowable env (RebuildReady fork pre) (WipeAllowed pre)
      fun block tx => .hegota ≤ fork → IndicatorsApart tx.authorizations (.ofBlock block) := by
  have hsd : .spuriousDragon ≤ fork := Nat.le_trans (by decide) hfork
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro block target data out ready h
    have valid := systemCall_rebuildState hsd ready.code ready.delegations nonempty h
    exact ⟨valid.blockState, valid.rebuildReady ready, valid.followable ready.plain⟩
  · intro gas block tx included out ready apart hcheck h
    have valid :=
      processTransaction_rebuildEnd hfork apart nonempty ready.code ready.delegations h
        (checkInclusion_sender_nonce_ne hcheck)
    exact ⟨valid.blockState, valid.rebuildReady ready, valid.followable ready.plain⟩
  · intro gas block frame included out ready _ hincluded h
    have valid := processFrameTransaction_rebuildState hsd
      (checkFrameInclusion_rebuildState
        (RebuildState.ofBlock ready.code ready.delegations) hincluded)
      -- The checks start from the block state, with no pending code hash, and keep them.
      (fun _ => (checkFrameInclusion_pendingCode hincluded).trans rfl) nonempty h
    exact ⟨valid.blockState, valid.rebuildReady ready, valid.followable ready.plain⟩
  · intro block withdrawals tx ready h
    have valid := withdrawalState_rebuildState ready.code ready.delegations h
    exact ⟨valid.blockState, valid.rebuildReady ready, valid.followable ready.plain⟩

/-- From Glamsterdam, the list that the header commits to rebuilds the state after the block.

From Hegotá, no code that a transaction finds may collide with an indicator that it lists.

The block must wipe no storage of an account that had nonce 0, no code and storage before it.

That is an assumption on the run: on mainnet, only a creation at one of 28 accounts breaks it.

Those 28 accounts hold storage, with nonce 0 and no code.

From Hegotá, no indicator of EIP-7851 may have the hash of the empty code. -/
theorem stateTransition_rebuild_of_wipeAllowed {fork : Fork} {chain : BlockChain}
    {block : Block fork Transaction} {checkSeal : Bool} {post : State}
    -- The fork is Glamsterdam or later.
    (hFork : .glamsterdam ≤ fork)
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
    -- Each account whose storage the body wipes had a nonce or code, or no storage, before it.
    (hwipes : ∀ hashes output, recentHashes chain.recent = .ok hashes →
      applyBody chain.config (blockEnvironment chain.config hashes block.header
          none chain.verifiers) block
        ⟨chain.state, ∅, ∅, ∅, ∅⟩ = .ok output →
      ∀ address ∈ output.block.storageClears, WipeAllowed chain.state address)
    -- The block passes the transition, so the fork is before Hegotá, where the transition fails.
    (h : stateTransition chain block checkSeal = .ok post) :
    -- The transition reads the recent hashes `hashes`, and the body gives `output`.
    ∃ hashes output,
      -- The hashes `hashes` come from the recent blocks of the chain.
      recentHashes chain.recent = .ok hashes ∧
      -- The body runs on the state of the chain, in the environment of the header.
      applyBody chain.config (blockEnvironment chain.config hashes block.header
          none chain.verifiers) block
        ⟨chain.state, ∅, ∅, ∅, ∅⟩ = .ok output ∧
      -- The hash in the header is the hash of the list that the builder built after the body.
      BlockAccessList.hash output.body.accessListBuilder.build =
        .ok (block.header.blockAccessListHash hFork) ∧
      -- An account missing from a state reads as the empty account.
      ∀ address,
        -- The balance after the block is its last change in the list, or else its balance before.
        ((post.getAccountOptional address).getD EMPTY_ACCOUNT).balance =
          output.body.accessListBuilder.build.balanceAfter address
            ((chain.state.getAccountOptional address).getD EMPTY_ACCOUNT).balance ∧
        -- The nonce after the block is its last change in the list, or else its nonce before.
        ((post.getAccountOptional address).getD EMPTY_ACCOUNT).nonce =
          output.body.accessListBuilder.build.nonceAfter address
            (((chain.state.getAccountOptional address).getD EMPTY_ACCOUNT).nonce) ∧
        -- The code hash after is that of its last code change in the list, or else its hash before.
        ((post.getAccountOptional address).getD EMPTY_ACCOUNT).codeHash =
          output.body.accessListBuilder.build.codeHashAfter address
            ((chain.state.getAccountOptional address).getD EMPTY_ACCOUNT).codeHash ∧
        -- Each word of storage after is its last change in the list, or else its word before.
        ∀ key, post.getStorage address key =
          output.body.accessListBuilder.build.storageAfter address key
            (chain.state.getStorage address key) :=
  -- A creation wipes its address, so none lands on a nonce 0 account with no code and storage.
  stateTransition_rebuild hFork
    (fun _ _ => keepsFollowable_rebuildReady (Nat.le_trans (by decide) hFork) chain.state _
      nonempty)
    apart.meet
    (RebuildReady.start hcode hdelegations) hwipes h

/-- With no empty account before a block, that state and its access list tell who has none after.

The fork is Glamsterdam or later.

From Hegotá, no code that a transaction finds may collide with an indicator that it lists.

From Hegotá, no indicator of EIP-7851 may have the hash of the empty code.

The other premises are those of the rebuild of the state from that list. -/
theorem stateTransition_absent_iff_of_wipeAllowed
    -- The fork, the chain, the block, the seal flag and the post state.
    {fork : Fork} {chain : BlockChain}
    {block : Block fork Transaction} {checkSeal : Bool} {post : State}
    -- The fork is Glamsterdam or later.
    (hFork : .glamsterdam ≤ fork)
    -- From Hegotá, no code that a transaction finds collides with an indicator it lists.
    (apart : IndicatorsApartIn chain block)
    -- No account in the state before the block is empty.
    (noEmpty : chain.state.NoEmptyAccount)
    -- From Hegotá, no indicator of EIP-7851 has the hash of the empty code.
    (nonempty : .hegota ≤ fork → Transactions.IndicatorsNotEmpty)
    -- Each code read in that state has its hash.
    (hcode : ∀ hash code,
      (TransactionState.ofBlock
        { preState := chain.state, accountWrites := ∅, storageWrites := ∅, codeWrites := ∅,
          storageClears := ∅ }).getCode hash = .ok code →
        keccak256 code = hash)
    -- No account with nonce 0 there has the code hash of a delegation indicator.
    (hdelegations : DelegationsHaveNonce fork (.ofBlock
      { preState := chain.state, accountWrites := ∅, storageWrites := ∅, codeWrites := ∅,
        storageClears := ∅ }))
    -- Each account whose storage the body wipes had a nonce or code, or no storage, before it.
    (hwipes : ∀ hashes output, recentHashes chain.recent = .ok hashes →
      applyBody chain.config (blockEnvironment chain.config hashes block.header
          none chain.verifiers) block
        { preState := chain.state, accountWrites := ∅, storageWrites := ∅, codeWrites := ∅,
          storageClears := ∅ } = .ok output →
      ∀ address ∈ output.block.storageClears, WipeAllowed chain.state address)
    -- The block passes the transition.
    (h : stateTransition chain block checkSeal = .ok post) :
    -- The transition reads the recent hashes `hashes`, and the body gives `output`.
    ∃ hashes output,
      -- The hashes `hashes` come from the recent blocks of the chain.
      recentHashes chain.recent = .ok hashes ∧
      -- The body runs on the state of the chain, in the environment of the header.
      applyBody chain.config (blockEnvironment chain.config hashes block.header
          none chain.verifiers) block
        { preState := chain.state, accountWrites := ∅, storageWrites := ∅, codeWrites := ∅,
          storageClears := ∅ } = .ok output ∧
      -- The hash in the header is the hash of the list that the builder built after the body.
      BlockAccessList.hash output.body.accessListBuilder.build =
        .ok (block.header.blockAccessListHash hFork) ∧
      -- An address has no account after the block exactly when that list leaves it empty.
      ∀ address, post.getAccountOptional address = none ↔
        -- Its nonce is 0: its last change in the list, or else its nonce before.
        output.body.accessListBuilder.build.nonceAfter address
          ((chain.state.getAccountOptional address).getD EMPTY_ACCOUNT).nonce = 0 ∧
        -- Its balance is 0: its last change in the list, or else its balance before.
        output.body.accessListBuilder.build.balanceAfter address
          ((chain.state.getAccountOptional address).getD EMPTY_ACCOUNT).balance = 0 ∧
        -- It has no code: its last code change in the list, or else its code before.
        output.body.accessListBuilder.build.codeHashAfter address
          ((chain.state.getAccountOptional address).getD EMPTY_ACCOUNT).codeHash =
            EMPTY_CODE_HASH := by
  obtain ⟨hashes, output, hhashes, hbody, hhash, fields⟩ :=
    stateTransition_rebuild_of_wipeAllowed hFork apart nonempty hcode hdelegations hwipes h
  refine ⟨hashes, output, hhashes, hbody, hhash, fun address => ?_⟩
  obtain ⟨hbalance, hnonce, hcodeHash, -⟩ := fields address
  -- From Paris, the block leaves no empty account, so an account that reads as empty is absent.
  rw [(stateTransition_noEmptyAccount (Nat.le_trans (by decide) hFork) nonempty noEmpty
    h).getAccountOptional_eq_none_iff, ← hnonce, ← hbalance, ← hcodeHash]
  generalize (post.getAccountOptional address).getD EMPTY_ACCOUNT = account
  cases account
  simp only [EMPTY_ACCOUNT, Account.mk.injEq]

/-- From Glamsterdam, the list that the header commits to gives the state after each transaction.

Take the balance, 64-bit nonce, code hash and storage that the list holds up to position `i`.

They are those of the state after the system calls and the first `i` transactions.

From Hegotá, no indicator of EIP-7851 may have the hash of the empty code. -/
theorem stateTransition_rebuild_upTo_of_wipeAllowed
    -- The fork, the chain, the block, the seal flag and the post state.
    {fork : Fork} {chain : BlockChain}
    {block : Block fork Transaction} {checkSeal : Bool} {post : State}
    -- The fork is Glamsterdam or later.
    (hFork : .glamsterdam ≤ fork)
    -- From Hegotá, no code that a transaction finds collides with an indicator it lists.
    (apart : IndicatorsApartIn chain block)
    -- From Hegotá, no indicator of EIP-7851 has the hash of the empty code.
    (nonempty : .hegota ≤ fork → Transactions.IndicatorsNotEmpty)
    -- Each code read in the state before the block has its hash.
    (hcode : ∀ hash code,
      (TransactionState.ofBlock
        { preState := chain.state, accountWrites := ∅, storageWrites := ∅, codeWrites := ∅,
          storageClears := ∅ }).getCode hash = .ok code →
        keccak256 code = hash)
    -- No account with nonce 0 there has the code hash of a delegation indicator.
    (hdelegations : DelegationsHaveNonce fork (.ofBlock
      { preState := chain.state, accountWrites := ∅, storageWrites := ∅, codeWrites := ∅,
        storageClears := ∅ }))
    -- Each account whose storage the body wipes had a nonce or code, or no storage, before it.
    (hwipes : ∀ hashes output, recentHashes chain.recent = .ok hashes →
      applyBody chain.config (blockEnvironment chain.config hashes block.header
          none chain.verifiers) block
        { preState := chain.state, accountWrites := ∅, storageWrites := ∅, codeWrites := ∅,
          storageClears := ∅ } = .ok output →
      ∀ address ∈ output.block.storageClears, WipeAllowed chain.state address)
    -- The block passes the transition, so the fork is before Hegotá, where the transition fails.
    (h : stateTransition chain block checkSeal = .ok post) :
    -- The transition reads the recent hashes `hashes`, the body gives `output`.
    --
    -- The system calls at the start give the body `started`.
    ∃ hashes output started,
      -- The hashes `hashes` come from the recent blocks of the chain.
      recentHashes chain.recent = .ok hashes ∧
      -- The body runs on the state of the chain, in the environment of the header.
      applyBody chain.config (blockEnvironment chain.config hashes block.header
          none chain.verifiers) block
        { preState := chain.state, accountWrites := ∅, storageWrites := ∅, codeWrites := ∅,
          storageClears := ∅ } = .ok output ∧
      -- The hash in the header is the hash of the list that the builder built after the body.
      BlockAccessList.hash output.body.accessListBuilder.build =
        .ok (block.header.blockAccessListHash hFork) ∧
      -- The system calls at the start run on the state of the chain, and give `started`.
      startSystemCalls (blockEnvironment chain.config hashes block.header
          none chain.verifiers)
        block.header.parentHash
        (.init
          { preState := chain.state, accountWrites := ∅, storageWrites := ∅, codeWrites := ∅,
            storageClears := ∅ }) = .ok started ∧
      -- Take a number `i` of transactions, at most their count, so below 2^32 - 1 and no wrap.
      ∀ i ≤ block.transactions.length, ∃ mid : BodyOutput fork,
        -- The first `i` transactions, from `started`, give `mid`.
        applyTransactions (blockEnvironment chain.config hashes block.header
          none chain.verifiers) started
          (block.transactions.take i) = .ok mid ∧
        -- Take an address; an account missing from a state reads as the empty account.
        ∀ address,
          -- The balance in `mid` is its last change up to `i`, or else its balance before.
          ((mid.block.applyChanges.getAccountOptional address).getD EMPTY_ACCOUNT).balance =
            (output.body.accessListBuilder.build.upTo (UInt32.ofNat i)).balanceAfter address
              ((chain.state.getAccountOptional address).getD EMPTY_ACCOUNT).balance ∧
          -- The nonce in `mid` is its last change up to `i`, or else its nonce before.
          ((mid.block.applyChanges.getAccountOptional address).getD EMPTY_ACCOUNT).nonce =
            (output.body.accessListBuilder.build.upTo (UInt32.ofNat i)).nonceAfter address
              (((chain.state.getAccountOptional address).getD EMPTY_ACCOUNT).nonce) ∧
          -- The code hash in `mid` is that of its last code change up to `i`, or else as before.
          ((mid.block.applyChanges.getAccountOptional address).getD EMPTY_ACCOUNT).codeHash =
            (output.body.accessListBuilder.build.upTo (UInt32.ofNat i)).codeHashAfter address
              ((chain.state.getAccountOptional address).getD EMPTY_ACCOUNT).codeHash ∧
          -- Each word of storage in `mid` is its last change up to `i`, or else its word before.
          ∀ key, mid.block.applyChanges.getStorage address key =
            (output.body.accessListBuilder.build.upTo (UInt32.ofNat i)).storageAfter address key
              (chain.state.getStorage address key) :=
  -- A creation wipes its address, so none lands on a nonce 0 account with no code and storage.
  stateTransition_rebuild_upTo hFork
    (fun _ _ => keepsFollowable_rebuildReady (Nat.le_trans (by decide) hFork) chain.state _
      nonempty)
    apart.meet
    (RebuildReady.start hcode hdelegations) hwipes h

end EthLib.Execution.Blocks
