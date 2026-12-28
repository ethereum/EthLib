module

public import EthLib.Execution.Proofs.Blocks.AccessListRebuild
public import EthLib.Execution.Proofs.Blocks.NoEmptyAccount
public import EthLib.Execution.Proofs.Blocks.SystemCallFollow
public import EthLib.Execution.Proofs.Blocks.WithdrawalFollow
public import EthLib.Execution.Proofs.Transactions.Inclusion
public import EthLib.Execution.Proofs.Transactions.Rebuild

/-!
# Proofs: the access list of a block rebuilds the state after it

From Glamsterdam, the list that the header commits to rebuilds the state after the block.

It needs codes that match their hashes and no delegation at nonce 0.

It also needs that the block wipes no storage of an account that had nonce 0, no code and storage.

From Dencun, each block keeps such codes and delegations, and a nonzero nonce or code.

From Spurious Dragon, a block adds no address with nonzero storage but no nonce or code.

Source: [EIP-7928, Recording Semantics by Change Type][eip7928].

[eip7928]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-7928.md#recording-semantics-by-change-type
-/

@[expose] public section

namespace EthLib.Execution.Blocks

open EthLib.Base
open EthLib.Cryptography.Hash.Keccak (keccak256)
open EthLib.Execution.Evm
open EthLib.Execution.State
open EthLib.Execution.State.TransactionState (KeptOrWiped keptOrWiped_createEther
  keptOrWiped_moveEther)
open EthLib.Execution.Transactions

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

That covers the system calls, each transaction that enters the block, and the withdrawals.

Dencun is needed for the transactions, which then delete only accounts that they created. -/
theorem keepsFollowable_rebuildReady {fork : Fork} (hfork : .dencun ≤ fork) (pre : State)
    (env : BlockEnvironment fork) : KeepsFollowable env (RebuildReady pre) (WipeAllowed pre) := by
  have hsd : .spuriousDragon ≤ fork := Nat.le_trans (by decide) hfork
  refine ⟨?_, ?_, ?_⟩
  · intro block target data out ready h
    have valid := systemCall_rebuildState hsd ready.code ready.delegations h
    exact ⟨valid.blockState, valid.rebuildReady ready, valid.followable ready.plain⟩
  · intro gas block tx included out ready hcheck h
    have valid := processTransaction_rebuildEnd hfork ready.code ready.delegations h
      (checkInclusion_sender_nonce_ne hcheck)
    exact ⟨valid.blockState, valid.rebuildReady ready, valid.followable ready.plain⟩
  · intro block withdrawals tx ready h
    have valid := withdrawalState_rebuildState ready.code ready.delegations h
    exact ⟨valid.blockState, valid.rebuildReady ready, valid.followable ready.plain⟩

/-- From Glamsterdam, the list that the header commits to rebuilds the state after the block. -/
theorem stateTransition_rebuild_of_wipeAllowed
    -- The fork, the chain, the block, the seal flag and the post state.
    {fork : Fork} {chain : BlockChain}
    {block : Block fork Transaction} {checkSeal : Bool} {post : State}
    -- The fork is Glamsterdam or later.
    (hFork : .glamsterdam ≤ fork)
    -- Each code read in the state before the block has its hash.
    (hcode : ∀ hash code,
      (TransactionState.ofBlock ⟨chain.state, ∅, ∅, ∅, ∅⟩).getCode hash = .ok code →
        keccak256 code = hash)
    -- No account with nonce 0 there has the code hash of a delegation indicator.
    (hdelegations : DelegationsHaveNonce (.ofBlock ⟨chain.state, ∅, ∅, ∅, ∅⟩))
    -- Each account whose storage the body wipes had a nonce or code, or no storage, before it.
    (hwipes : ∀ hashes output, recentHashes chain.recent = .ok hashes →
      applyBody chain.config (blockEnvironment chain.config hashes block.header) block
        ⟨chain.state, ∅, ∅, ∅, ∅⟩ = .ok output →
      ∀ address ∈ output.block.storageClears, WipeAllowed chain.state address)
    -- The block passes the transition.
    (h : stateTransition chain block checkSeal = .ok post) :
    -- The transition reads the recent hashes `hashes`, and the body gives `output`.
    ∃ hashes output,
      -- The hashes `hashes` come from the recent blocks of the chain.
      recentHashes chain.recent = .ok hashes ∧
      -- The body runs on the state of the chain, in the environment of the header.
      applyBody chain.config (blockEnvironment chain.config hashes block.header) block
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
    (fun _ _ => keepsFollowable_rebuildReady (Nat.le_trans (by decide) hFork) chain.state _)
    -- That assumption on the run fails on mainnet only for a creation at one of 28 accounts.
    (RebuildReady.start hcode hdelegations) hwipes h

/-- With no empty account before a block, that state and its access list tell who has none after.

The fork is Glamsterdam or later.

The other premises are those of the rebuild of the state from that list. -/
theorem stateTransition_absent_iff_of_wipeAllowed
    -- The fork, the chain, the block, the seal flag and the post state.
    {fork : Fork} {chain : BlockChain}
    {block : Block fork Transaction} {checkSeal : Bool} {post : State}
    -- The fork is Glamsterdam or later.
    (hFork : .glamsterdam ≤ fork)
    -- No account in the state before the block is empty.
    (noEmpty : chain.state.NoEmptyAccount)
    -- Each code read in that state has its hash.
    (hcode : ∀ hash code,
      (TransactionState.ofBlock
        { preState := chain.state, accountWrites := ∅, storageWrites := ∅, codeWrites := ∅,
          storageClears := ∅ }).getCode hash = .ok code →
        keccak256 code = hash)
    -- No account with nonce 0 there has the code hash of a delegation indicator.
    (hdelegations : DelegationsHaveNonce (.ofBlock
      { preState := chain.state, accountWrites := ∅, storageWrites := ∅, codeWrites := ∅,
        storageClears := ∅ }))
    -- Each account whose storage the body wipes had a nonce or code, or no storage, before it.
    (hwipes : ∀ hashes output, recentHashes chain.recent = .ok hashes →
      applyBody chain.config (blockEnvironment chain.config hashes block.header) block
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
      applyBody chain.config (blockEnvironment chain.config hashes block.header) block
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
    stateTransition_rebuild_of_wipeAllowed hFork hcode hdelegations hwipes h
  refine ⟨hashes, output, hhashes, hbody, hhash, fun address => ?_⟩
  obtain ⟨hbalance, hnonce, hcodeHash, -⟩ := fields address
  -- From Paris, the block leaves no empty account, so an account that reads as empty is absent.
  rw [(stateTransition_noEmptyAccount (Nat.le_trans (by decide) hFork) noEmpty
    h).getAccountOptional_eq_none_iff, ← hnonce, ← hbalance, ← hcodeHash]
  generalize (post.getAccountOptional address).getD EMPTY_ACCOUNT = account
  cases account
  simp only [EMPTY_ACCOUNT, Account.mk.injEq]

/-- From Glamsterdam, the list that the header commits to gives the state after each transaction.

Take the balance, 64-bit nonce, code hash and storage that the list holds up to position `i`.

They are those of the state after the system calls and the first `i` transactions. -/
theorem stateTransition_rebuild_upTo_of_wipeAllowed
    -- The fork, the chain, the block, the seal flag and the post state.
    {fork : Fork} {chain : BlockChain}
    {block : Block fork Transaction} {checkSeal : Bool} {post : State}
    -- The fork is Glamsterdam or later.
    (hFork : .glamsterdam ≤ fork)
    -- Each code read in the state before the block has its hash.
    (hcode : ∀ hash code,
      (TransactionState.ofBlock
        { preState := chain.state, accountWrites := ∅, storageWrites := ∅, codeWrites := ∅,
          storageClears := ∅ }).getCode hash = .ok code →
        keccak256 code = hash)
    -- No account with nonce 0 there has the code hash of a delegation indicator.
    (hdelegations : DelegationsHaveNonce (.ofBlock
      { preState := chain.state, accountWrites := ∅, storageWrites := ∅, codeWrites := ∅,
        storageClears := ∅ }))
    -- Each account whose storage the body wipes had a nonce or code, or no storage, before it.
    (hwipes : ∀ hashes output, recentHashes chain.recent = .ok hashes →
      applyBody chain.config (blockEnvironment chain.config hashes block.header) block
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
      applyBody chain.config (blockEnvironment chain.config hashes block.header) block
        { preState := chain.state, accountWrites := ∅, storageWrites := ∅, codeWrites := ∅,
          storageClears := ∅ } = .ok output ∧
      -- The hash in the header is the hash of the list that the builder built after the body.
      BlockAccessList.hash output.body.accessListBuilder.build =
        .ok (block.header.blockAccessListHash hFork) ∧
      -- The system calls at the start run on the state of the chain, and give `started`.
      startSystemCalls (blockEnvironment chain.config hashes block.header)
        block.header.parentHash
        (.init
          { preState := chain.state, accountWrites := ∅, storageWrites := ∅, codeWrites := ∅,
            storageClears := ∅ }) = .ok started ∧
      -- Take a number `i` of transactions, at most their count, so below 2^32 - 1 and no wrap.
      ∀ i ≤ block.transactions.length, ∃ mid : BodyOutput fork,
        -- The first `i` transactions, from `started`, give `mid`.
        applyTransactions (blockEnvironment chain.config hashes block.header) started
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
    (fun _ _ => keepsFollowable_rebuildReady (Nat.le_trans (by decide) hFork) chain.state _)
    (RebuildReady.start hcode hdelegations) hwipes h

/-! ## The next block -/

/-- Each code read has its hash, and no account with nonce 0 has a delegation indicator's hash. -/
private def CodesFit (tx : TransactionState) : Prop :=
  (∀ hash code, tx.getCode hash = .ok code → keccak256 code = hash) ∧ DelegationsHaveNonce tx

/-- What a step of a block body leaves, from the state `before` to the state `after`. -/
private structure FitStep (fork : Fork) (before after : TransactionState) : Prop where
  /-- After the step, each code read has its hash, and each delegation comes with a nonce. -/
  codes : CodesFit after
  /-- An account left with no nonce or code had none, and its storage stays or is wiped whole.

  Before Dencun, this holds only for an account that keeps a nonzero word. -/
  plain : ∀ address, ¬HasNonceOrCode after address →
    (.dencun ≤ fork ∨ after.getStorage address ≠ fun _ => 0) →
    ¬HasNonceOrCode before address ∧ KeptOrWiped address before after

variable {fork : Fork}

/-- From a state whose codes fit, one with the same codes, nonces and code hashes is a step.

It must also keep or wipe the storage of each account. -/
private theorem FitStep.of_same {tx tx' : TransactionState} (fits : CodesFit tx)
    (codes : ∀ hash, tx'.getCode hash = tx.getCode hash)
    (accounts : ∀ address, (tx'.getAccount address).nonce = (tx.getAccount address).nonce ∧
      (tx'.getAccount address).codeHash = (tx.getAccount address).codeHash)
    (storage : ∀ address, KeptOrWiped address tx tx') : FitStep fork tx tx' := by
  refine ⟨⟨fun hash code read => fits.1 hash code (codes hash ▸ read),
    fun address code zero => ?_⟩, fun address none _ => ⟨fun held => none ?_, storage address⟩⟩
  · rw [(accounts address).1] at zero
    exact (accounts address).2 ▸ fits.2 address code zero
  · unfold HasNonceOrCode
    rw [(accounts address).1, (accounts address).2]
    exact held

/-- Two steps in a row are a step. -/
private theorem FitStep.trans {a b c : TransactionState} (first : FitStep fork a b)
    (second : FitStep fork b c) : FitStep fork a c :=
  ⟨second.codes, fun address none evidence =>
    let ⟨middle, later⟩ := second.plain address none evidence
    -- A word that survives the second step rules out a wipe in either step.
    let ⟨start, earlier⟩ := first.plain address middle (evidence.imp_right fun live wiped =>
      live (later.elim (·.trans wiped) id))
    ⟨start, earlier.trans later⟩⟩

/-- A step to a transaction state is a step to the block state that takes its writes. -/
private theorem FitStep.incorporate {start tx : TransactionState} (taken : FitStep fork start tx) :
    FitStep fork start (.ofBlock tx.incorporateTxIntoBlock.blockState) :=
  taken.trans (.of_same taken.codes (TransactionState.getCode_incorporateTxIntoBlock tx)
    (fun _ => by rw [TransactionState.getAccount_ofBlock_incorporateTxIntoBlock]; exact ⟨rfl, rfl⟩)
    fun address => .of_eq (TransactionState.getStorage_incorporateTxIntoBlock tx address))

/-- A call that keeps the rebuild property is a step. -/
private theorem FitStep.of_rebuildEnd {block : BlockState} {tx : TransactionState}
    (valid : RebuildEnd block tx) : FitStep fork (.ofBlock block) tx :=
  ⟨⟨valid.code, valid.delegations⟩, fun address none _ =>
    ⟨(valid.plain address none).1, valid.keptOrWiped none⟩⟩

/-- Before Dencun, a deletion can remove an old contract, but it erases every word. -/
private theorem FitStep.deleteAccounts {tx tx' : TransactionState} {out : CallOutput}
    (early : ¬ .dencun ≤ fork) (fits : CodesFit tx)
    (h : deleteAccounts fork tx out = .ok tx') : FitStep fork tx tx' := by
  have old : ¬ fork ≥ .glamsterdam := fun later => early (Nat.le_trans (by decide) later)
  -- Both the self-destruct set and the touched empty accounts go at transaction end.
  have account (a : Address) : tx'.getAccount a = tx.getAccount a ∨
      tx'.getAccount a = EMPTY_ACCOUNT ∧ tx'.getStorage a = fun _ => 0 := by
    unfold TransactionState.getAccount
    rw [getAccountOptional_deleteAccounts h a]
    simp only [old, false_and, ↓reduceIte]
    split
    · rename_i marked
      exact .inr ⟨rfl, funext fun key => by simp [getStorage_deleteAccounts h, marked]⟩
    split
    · rename_i empty
      refine .inr ⟨rfl, funext fun key => ?_⟩
      rw [getStorage_deleteAccounts h, ite_eq_left (.inr empty)]
    · exact .inl rfl
  refine ⟨⟨fun hash code read => fits.1 hash code ?_, fun a code zero has => ?_⟩,
    fun a plain evidence => ⟨?_, keptOrWiped_deleteAccounts h⟩⟩
  · unfold TransactionState.getCode at read
    rw [codeWrites_deleteAccounts h, blockState_deleteAccounts h] at read
    exact read
  · rcases account a with same | ⟨gone, -⟩
    · rw [same] at zero has ⊢
      exact fits.2 a code zero has
    · exact absurd (congrArg Account.codeHash gone) has
  · have same := (account a).resolve_right fun gone => evidence.resolve_left early gone.2
    exact fun held => plain ((HasNonceOrCode.congr same).mpr held)

/-- From Spurious Dragon, a transaction is a step even when it deletes an old contract. -/
private theorem FitStep.transaction {env : BlockEnvironment fork} {block : BlockState}
    {inc : Included} {tx : Transaction} {out : TransactionOutput}
    -- The fork applies the creation nonce rule of EIP-161.
    (hfork : .spuriousDragon ≤ fork)
    -- The block state meets the code and delegation conditions.
    (fits : CodesFit (.ofBlock block))
    -- The nonce of the sender is below the maximum nonce.
    (guard : ((TransactionState.ofBlock block).getAccount inc.sender).nonce ≠ MAX_NONCE)
    -- The transaction runs to completion.
    (ran : processTransaction env block inc tx = .ok out) :
    -- The step includes the gas payments and the final deletions.
    FitStep fork (.ofBlock block) out.state := by
  by_cases dencun : .dencun ≤ fork
  · exact .of_rebuildEnd (processTransaction_rebuildEnd dencun fits.1 fits.2 ran guard)
  rw [processTransaction_of_lt_glamsterdam
    (Nat.lt_of_not_le fun later => dencun (Nat.le_trans (by decide) later))] at ran
  obtain ⟨_, _, message, output, settled, run⟩ := runTransaction_eq_ok ran
  obtain ⟨bought, caller, target⟩ := run.messageReady fits.1 fits.2 guard
  obtain ⟨-, -, -, called, -, paid, deleted⟩ := run
  have valid := processMessageCall_rebuildState hfork
    (message := { message with reservoir := (allocateGas fork tx inc.intrinsicGas).reservoir })
    bought caller target called
  -- Before Paris, a fee of 0 can delete an empty beneficiary, which wipes its storage.
  obtain ⟨-, -, -, -, -, codes⟩ := settleGas_accounts paid inc.sender
  have payment : FitStep fork output.state settled := .of_same ⟨valid.code, valid.delegations⟩ codes
    (fun a => ⟨(settleGas_accounts paid a).2.1, (settleGas_accounts paid a).2.2.1⟩)
    fun _ => keptOrWiped_settleGas paid
  exact (FitStep.of_rebuildEnd valid.toRebuildEnd).trans
    (payment.trans (.deleteAccounts dencun payment.codes deleted))

/-- From Spurious Dragon, the steps of a block body make one step from the state `start`.

The tracking of the builder drops its property after the requests, so this pass is separate. -/
private theorem bodyInvariant_fitStep (hfork : .spuriousDragon ≤ fork)
    (start : TransactionState) :
    BodyInvariant fork (fun b => FitStep fork start (.ofBlock b.blockState))
      (fun before after => CodesFit before → FitStep fork before after) where
  refl _ fits := .of_same fits (fun _ => rfl) (fun _ => ⟨rfl, rfl⟩) fun _ => .refl _ _
  trans first second fits := (first fits).trans (second (first fits).codes)
  -- A move or a creation of ether changes only balances, or deletes an empty account.
  move moved fits := .of_same fits
    (fun _ => by rw [TransactionState.getCode_moveEther moved])
    (TransactionState.moveEther_nonce_codeHash moved) fun _ => keptOrWiped_moveEther moved
  create created fits := .of_same fits
    (fun _ => by rw [TransactionState.getCode_modifyState created])
    (fun address => (TransactionState.getAccount_createEther created address).2)
    fun _ => keptOrWiped_createEther created
  reset _ held := held
  index _ _ held := held
  incorporate held step := (held.trans (step held.codes)).incorporate
  join held step joined := by
    obtain ⟨_, -, rfl⟩ := BodyState.joinCall_eq_ok joined
    exact (held.trans (step held.codes)).incorporate
  system called fits := .of_rebuildEnd
    (systemCall_rebuildState hfork fits.1 fits.2 called).toRebuildEnd
  transaction checked ran fits :=
    .transaction hfork fits (checkInclusion_sender_nonce_ne checked) ran

/-- From Spurious Dragon, a successful block is a step between its two states. -/
private theorem fitStep_stateTransition {chain : BlockChain}
    {block : Block fork Transaction} {checkSeal : Bool} {post : State}
    -- The fork is Spurious Dragon or later.
    (hfork : .spuriousDragon ≤ fork)
    -- The state before the block is ready for the rebuild of the block.
    (ready : RebuildReady chain.state
      { preState := chain.state, accountWrites := ∅, storageWrites := ∅, codeWrites := ∅,
        storageClears := ∅ })
    -- The block passes the transition, with the state `post` after it.
    (h : stateTransition chain block checkSeal = .ok post) :
    -- The states before and after the block, each with no write on it, make a step.
    FitStep fork
      (.ofBlock
        { preState := chain.state, accountWrites := ∅, storageWrites := ∅, codeWrites := ∅,
          storageClears := ∅ })
      (.ofBlock
        { preState := post, accountWrites := ∅, storageWrites := ∅, codeWrites := ∅,
          storageClears := ∅ }) := by
  obtain ⟨-, -, _, output, _, -, hbody, -, -, rfl⟩ := stateTransition_eq_ok h
  have inv := bodyInvariant_fitStep hfork (.ofBlock ⟨chain.state, ∅, ∅, ∅, ∅⟩)
  have body := inv.applyBody (inv.refl _ ⟨ready.code, ready.delegations⟩) hbody
  -- The state after the block gives the codes, the accounts and the storage that the body left.
  exact body.trans (.of_same body.codes
    (fun _ => by rw [← BlockState.getCode_applyChanges, BlockState.applyChanges_ofPreState,
      BlockState.getCode_applyChanges]; rfl)
    (fun address => by rw [BlockState.getAccount_applyChanges]; exact ⟨rfl, rfl⟩)
    fun address => .of_eq fun key => by
      rw [← BlockState.getStorage_applyChanges, BlockState.applyChanges_ofPreState,
        BlockState.getStorage_applyChanges]; rfl)

/-- From Dencun, a block keeps the state of its chain ready for the rebuild of the next block. -/
theorem rebuildReady_stateTransition {fork : Fork} {chain : BlockChain}
    {block : Block fork Transaction} {checkSeal : Bool} {post : State}
    -- The fork is Dencun or later.
    (hfork : .dencun ≤ fork)
    -- The state before the block is ready for the rebuild of the block.
    (ready : RebuildReady chain.state
      { preState := chain.state, accountWrites := ∅, storageWrites := ∅, codeWrites := ∅,
        storageClears := ∅ })
    -- The block passes the transition, with the state `post` after it.
    (h : stateTransition chain block checkSeal = .ok post) :
    -- The state after the block is ready for the rebuild of a block on it.
    RebuildReady post
      { preState := post, accountWrites := ∅, storageWrites := ∅, codeWrites := ∅,
        storageClears := ∅ } :=
  let fits := (fitStep_stateTransition (Nat.le_trans (by decide) hfork) ready h).codes
  .start fits.1 fits.2

/-! ## Accounts with no nonce or code

From Dencun, SELFDESTRUCT deletes only an account that the same transaction created.

A creation starts only at an account with no nonce or code, so no other account ends with neither.

Sources: [EIP-6780, Specification][eip6780], [EIP-684, Specification][eip684].

[eip6780]: https://eips.ethereum.org/EIPS/eip-6780#specification
[eip684]: https://eips.ethereum.org/EIPS/eip-684#specification -/

/-- From Dencun, an account with a nonzero nonce or code before a block has one after it. -/
theorem hasNonceOrCode_stateTransition {fork : Fork} {chain : BlockChain}
    {block : Block fork Transaction} {checkSeal : Bool} {post : State} {address : Address}
    -- The fork is Dencun or later.
    (hfork : .dencun ≤ fork)
    -- Assumed of the state before, as on mainnet: codes match hashes, no delegation at nonce 0.
    (ready : RebuildReady chain.state
      { preState := chain.state, accountWrites := ∅, storageWrites := ∅, codeWrites := ∅,
        storageClears := ∅ })
    -- The block passes the transition, with the state `post` after it.
    (h : stateTransition chain block checkSeal = .ok post)
    -- The account has a nonce above 0 or a code before the block.
    (held : HasNonceOrCode
      (.ofBlock
        { preState := chain.state, accountWrites := ∅, storageWrites := ∅, codeWrites := ∅,
          storageClears := ∅ }) address) :
    -- It has a nonce above 0 or a code after the block.
    HasNonceOrCode
      (.ofBlock
        { preState := post, accountWrites := ∅, storageWrites := ∅, codeWrites := ∅,
          storageClears := ∅ }) address :=
  Classical.byContradiction fun plain =>
    ((fitStep_stateTransition (Nat.le_trans (by decide) hfork) ready h).plain address plain
      (.inl hfork)).1 held

/-- From Dencun, a block keeps or wipes the storage of an account left with no nonce or code. -/
theorem keptOrWiped_stateTransition {fork : Fork} {chain : BlockChain}
    {block : Block fork Transaction} {checkSeal : Bool} {post : State} {address : Address}
    -- The fork is Dencun or later.
    (hfork : .dencun ≤ fork)
    -- Assumed of the state before, as on mainnet: codes match hashes, no delegation at nonce 0.
    (ready : RebuildReady chain.state
      { preState := chain.state, accountWrites := ∅, storageWrites := ∅, codeWrites := ∅,
        storageClears := ∅ })
    -- The block passes the transition, with the state `post` after it.
    (h : stateTransition chain block checkSeal = .ok post)
    -- The account has nonce 0 and no code after the block.
    (plain : ¬HasNonceOrCode
      (.ofBlock
        { preState := post, accountWrites := ∅, storageWrites := ∅, codeWrites := ∅,
          storageClears := ∅ }) address) :
    -- Its storage after the block reads as before the block, or reads 0 at every key.
    KeptOrWiped address
      (.ofBlock
        { preState := chain.state, accountWrites := ∅, storageWrites := ∅, codeWrites := ∅,
          storageClears := ∅ })
      (.ofBlock
        { preState := post, accountWrites := ∅, storageWrites := ∅, codeWrites := ∅,
          storageClears := ∅ }) :=
  ((fitStep_stateTransition (Nat.le_trans (by decide) hfork) ready h).plain address plain
    (.inl hfork)).2

/-! ## Storage from Spurious Dragon

[EIP-161][e161] gives a new contract a nonce before its code runs.

A [deletion at transaction end][deletion] removes all storage, even for an older contract.

[e161]: https://eips.ethereum.org/EIPS/eip-161#specification
[deletion]: https://github.com/ethereum/yellowpaper/blob/efc5f9a1f356cba376c978eedb63cb0363c2aa85/Paper.tex#L914-L919 -/

/-- From Spurious Dragon, a successful block adds no address with storage but no nonce or code.

If such an address holds a nonzero word after the block, its storage is unchanged. -/
theorem plain_storage_stateTransition {fork : Fork} {chain : BlockChain}
    {block : Block fork Transaction} {checkSeal : Bool} {post : State} {address : Address}
    -- The fork is Spurious Dragon or later.
    (hfork : .spuriousDragon ≤ fork)
    -- Codes match their hashes and no account at nonce 0 has a delegation indicator's hash.
    (ready : RebuildReady chain.state
      { preState := chain.state, accountWrites := ∅, storageWrites := ∅, codeWrites := ∅,
        storageClears := ∅ })
    -- The block passes the transition.
    (h : stateTransition chain block checkSeal = .ok post)
    -- The address ends with nonce 0 and the empty code hash, at any balance.
    (plain : ¬HasNonceOrCode
      (.ofBlock
        { preState := post, accountWrites := ∅, storageWrites := ∅, codeWrites := ∅,
          storageClears := ∅ }) address)
    -- At least one word is nonzero after the block.
    {key : Bytes32} (word : post.getStorage address key ≠ 0) :
    -- The address started with nonce 0 and the empty code hash.
    ¬HasNonceOrCode
      (.ofBlock
        { preState := chain.state, accountWrites := ∅, storageWrites := ∅, codeWrites := ∅,
          storageClears := ∅ }) address ∧
      -- Every word reads as it did before the block.
      ∀ k, post.getStorage address k = chain.state.getStorage address k := by
  have live : (TransactionState.ofBlock ⟨post, ∅, ∅, ∅, ∅⟩).getStorage address ≠ fun _ => 0 := by
    intro wiped
    apply word
    simpa only [← BlockState.getStorage_applyChanges, BlockState.applyChanges_ofPreState]
      using congrFun wiped key
  obtain ⟨start, storage⟩ := (fitStep_stateTransition hfork ready h).plain address plain (.inr live)
  refine ⟨start, fun k => ?_⟩
  simpa only [← BlockState.getStorage_applyChanges, BlockState.applyChanges_ofPreState]
    using congrFun (storage.resolve_right live) k

end EthLib.Execution.Blocks
