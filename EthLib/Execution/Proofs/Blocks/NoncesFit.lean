module

public import EthLib.Execution.Proofs.Blocks.AccessListRebuild
public import EthLib.Execution.Proofs.Blocks.BodyInvariant
public import EthLib.Execution.Proofs.Blocks.Replay
public import EthLib.Execution.Proofs.Transactions.FrameNoncesFit
public import EthLib.Execution.Proofs.Transactions.NoncesFit
public import EthLib.Execution.Proofs.Blocks.Unfold

/-!
# Proofs: the state transition keeps every nonce at most `2^64 - 1`

EIP-2681 limits every nonce to `2^64 - 1`.

A block that passes its transition on a state within the bound leaves a state within it.

From Glamsterdam, the block access list holds each nonce in 64 bits.

The bound then makes the nonces that the list rebuilds equal to the nonces after the block.
-/

@[expose] public section

namespace EthLib.Execution.Blocks

open EthLib.Base
open EthLib.Execution.Evm
open EthLib.Execution.State (BlockState EMPTY_ACCOUNT State TransactionState)
open EthLib.Execution.Transactions

variable {fork : Fork}

/-- Joining a state within the bound gives a body within the bound. -/
theorem BodyState.noncesFit_joinCall {body body' : BodyState} {tx : TransactionState}
    (h : body.joinCall tx = .ok body') (hfit : tx.NoncesFit) : body'.blockState.NoncesFit := by
  intro address
  rw [BodyState.getAccount_joinCall h]
  exact hfit address

/-- A frame transaction that enters the body keeps every nonce within the bound. -/
theorem applyFrameTransaction_noncesFit {env : BlockEnvironment fork} {index : Nat}
    {before after : BodyOutput fork} {tx : FrameTransactions.FrameTransaction}
    (hfit : before.block.NoncesFit)
    (h : applyFrameTransaction (N := Except BlockError) env index before tx = .ok after) :
    after.block.NoncesFit := by
  obtain ⟨included, out, hcheck, hout, hjoin, -⟩ := applyFrameTransaction_eq_ok h
  exact BodyState.noncesFit_joinCall hjoin (processFrameTransaction_noncesFit hfit hcheck hout)

/-- A system call keeps every nonce within the bound, at every fork. -/
theorem systemCall_noncesFit {env : BlockEnvironment fork} {block : BlockState}
    {target : Address} {data : ByteArray} {out : SystemCallOutput} (hfit : block.NoncesFit)
    (h : systemCall env block target data = .ok out) : out.postState.NoncesFit := by
  simp only [systemCall_unfold] at h
  split at h <;>
  · obtain ⟨call, hcall, h⟩ := bind_ok_iff.mp h
    cases h
    exact noncesFit_processMessageCall hfit hcall

/-- The steps of a block body keep every nonce within the bound.

A step relates a transaction state within the bound to one within the bound. -/
private theorem bodyInvariant_noncesFit :
    BodyInvariant fork (fun b => b.blockState.NoncesFit)
      (fun a t => a.NoncesFit → t.NoncesFit) where
  refl _ := id
  trans hab hbc fit := hbc (hab fit)
  -- The DAO transfer moves ether, and it changes only balances.
  move step fit address := by
    rw [(TransactionState.moveEther_nonce_codeHash step address).1]
    exact fit address
  -- Withdrawals and rewards create ether, and they change only balances.
  create step fit address := by
    rw [(TransactionState.getAccount_createEther step address).2.1]
    exact fit address
  reset _ hfit := hfit
  index _ _ hfit := hfit
  incorporate hfit keeps address := by
    rw [TransactionState.getAccount_ofBlock_incorporateTxIntoBlock]
    exact keeps hfit address
  join hfit keeps h := BodyState.noncesFit_joinCall h (keeps hfit)
  -- Each system call and each transaction keeps the bound.
  system h fit := systemCall_noncesFit fit h
  transaction hcheck h fit := noncesFit_processTransaction fit hcheck h

/-- A transaction that enters the body keeps every nonce within the bound. -/
theorem applyTransaction_noncesFit {env : BlockEnvironment fork} {index : Nat}
    {before after : BodyOutput fork} {tx : Transaction} (hfit : before.block.NoncesFit)
    (h : applyTransaction env index before tx = .ok after) :
    after.block.NoncesFit :=
  bodyInvariant_noncesFit.applyTransaction hfit h

/-- The transactions of a block keep every nonce within the bound. -/
theorem applyTransactions_noncesFit {env : BlockEnvironment fork} {body : BodyState}
    {transactions : List Transaction} {output : BodyOutput fork} (hfit : body.blockState.NoncesFit)
    (h : applyTransactions env body transactions = .ok output) :
    output.block.NoncesFit :=
  bodyInvariant_noncesFit.applyTransactions hfit h

/-- The system calls at the start of a block keep every nonce within the bound. -/
theorem startSystemCalls_noncesFit {env : BlockEnvironment fork} {parentHash : Hash32}
    {body body' : BodyState} (hfit : body.blockState.NoncesFit)
    (h : startSystemCalls env parentHash body = .ok body') :
    body'.blockState.NoncesFit :=
  bodyInvariant_noncesFit.startSystemCalls hfit h

/-- The requests of a block keep every nonce within the bound. -/
theorem blockRequests_noncesFit {depositContract : Address} {env : BlockEnvironment fork}
    {body : BodyState} {logs : List Log} {result : RequestsOutput}
    (hfit : body.blockState.NoncesFit)
      (h : blockRequests depositContract env body logs = .ok result) :
    result.body.blockState.NoncesFit :=
  bodyInvariant_noncesFit.blockRequests hfit h

/-- The DAO transfer keeps every nonce within the bound. -/
theorem daoTransfer_noncesFit {config : ChainConfig} {number : Nat}
    {start state : BlockState} (hfit : start.NoncesFit)
    (h : daoTransfer config fork number start = .ok state) : state.NoncesFit :=
  bodyInvariant_noncesFit.daoTransfer hfit h

/-- The body of a block keeps every nonce within the bound. -/
theorem applyBody_noncesFit {config : ChainConfig} {env : BlockEnvironment fork}
    {block : Block fork Transaction} {start : BlockState} {output : BlockOutput fork}
    (hfit : start.NoncesFit) (h : applyBody config env block start = .ok output) :
    output.block.NoncesFit :=
  bodyInvariant_noncesFit.applyBody hfit h

/-- A block that passes its transition keeps every nonce within the bound.

Every nonce of the state before the block must be within the bound. -/
theorem stateTransition_noncesFit {chain : BlockChain} {block : Block fork Transaction}
    {checkSeal : Bool} {post : State} (hfit : chain.state.NoncesFit)
    (h : stateTransition chain block checkSeal = .ok post) :
    post.NoncesFit := by
  obtain ⟨env, output, hbody, hread⟩ := stateTransition_body h
  have fit := applyBody_noncesFit ((State.BlockState.noncesFit_ofState_iff _).mpr hfit) hbody
  refine (State.BlockState.noncesFit_ofState_iff post).mp fun address => ?_
  rw [hread]
  exact fit address

/-- A nonce of a state within the bound keeps its value through 64 bits. -/
private theorem toNat_ofNat_nonce {state : State} (hfit : state.NoncesFit) (address : Address) :
    ((state.getAccountOptional address).getD EMPTY_ACCOUNT).nonce =
      (UInt64.ofNat ((state.getAccountOptional address).getD EMPTY_ACCOUNT).nonce).toNat := by
  have hle : ((state.getAccountOptional address).getD EMPTY_ACCOUNT).nonce ≤ MAX_NONCE := by
    cases hacc : state.getAccountOptional address with
    | none => exact Nat.zero_le _
    | some account => exact hfit address account hacc
  rw [UInt64.toNat_ofNat']
  unfold MAX_NONCE at hle
  omega

/-- From Glamsterdam, the list that a block commits to gives each nonce after the block. -/
theorem stateTransition_rebuild_nonce {chain : BlockChain} {block : Block fork Transaction}
    -- The seal flag, the state after, and the two properties of the rebuild of the state.
    {checkSeal : Bool} {post : State} {P : BlockState → Prop} {W : Address → Prop}
    {T : BlockState → Transaction → Prop}
    -- The fork is Glamsterdam or later.
    (hFork : .glamsterdam ≤ fork)
    -- The calls keep the property, and the builder follows each call whose wipes `W` allows.
    (hkeep : ∀ hashes, recentHashes chain.recent = .ok hashes →
      KeepsFollowable (blockEnvironment chain.config hashes block.header none
          chain.verifiers) P W T)
    (htx : ∀ hashes, recentHashes chain.recent = .ok hashes →
      TransactionsMeet (blockEnvironment chain.config hashes block.header none
          chain.verifiers) block
        ⟨chain.state, ∅, ∅, ∅, ∅⟩ T)
    -- The state before the block has that property.
    (hstart : P ⟨chain.state, ∅, ∅, ∅, ∅⟩)
    -- `W` holds at each address whose storage the body wipes.
    (hwipes : ∀ hashes output, recentHashes chain.recent = .ok hashes →
      applyBody chain.config (blockEnvironment chain.config hashes block.header
          none chain.verifiers) block
        ⟨chain.state, ∅, ∅, ∅, ∅⟩ = .ok output →
      ∀ address ∈ output.block.storageClears, W address)
    -- The state before the block holds every nonce at most `2^64 - 1`.
    (hfit : chain.state.NoncesFit)
    -- The block passes its transition, with the state `post` after it.
    (h : stateTransition chain block checkSeal = .ok post) :
    -- There are hashes of recent blocks and an output of the body.
    ∃ hashes output,
      -- The chain gives those hashes of its recent blocks.
      recentHashes chain.recent = .ok hashes ∧
      -- The body runs from the state before the block, with an output.
      applyBody chain.config (blockEnvironment chain.config hashes block.header
          none chain.verifiers) block
        ⟨chain.state, ∅, ∅, ∅, ∅⟩ = .ok output ∧
      -- The hash in the header is the hash of the list that the builder built after the body.
      BlockAccessList.hash output.body.accessListBuilder.build =
        .ok (block.header.blockAccessListHash hFork) ∧
      -- Each nonce after the block is its last change in that list, or else its nonce before.
      ∀ address,
        -- The list holds a nonce in 64 bits, which loses nothing for nonces at most `2^64 - 1`.
        ((post.getAccountOptional address).getD EMPTY_ACCOUNT).nonce =
          UInt64.toNat (output.body.accessListBuilder.build.nonceAfter address
            (UInt64.ofNat ((chain.state.getAccountOptional address).getD EMPTY_ACCOUNT).nonce)) :=
  let ⟨hashes, output, hHashes, hOutput, hHash, hall⟩ :=
    stateTransition_rebuild hFork hkeep htx hstart hwipes h
  ⟨hashes, output, hHashes, hOutput, hHash, fun address =>
    (toNat_ofNat_nonce (stateTransition_noncesFit hfit h) address).trans
      (congrArg UInt64.toNat (hall address).2.1)⟩

/-! ## The nonces that the builder records -/

/-- Every nonce that the builder records, at any account and position, is within the bound. -/
private def RecordedFit (b : AccessListBuilder) : Prop :=
  ∀ (address : Address) (blockAccessIndex : BlockAccessIndex) (nonce : Nat),
    (b.accounts[address]?.bind
      fun r : AccountRecord => r.nonceChanges[blockAccessIndex]?) = some nonce →
      nonce ≤ MAX_NONCE

/-- A change of a record that keeps its nonces keeps every recorded nonce within the bound. -/
private theorem RecordedFit.modifyRecord {b : AccessListBuilder} (hb : RecordedFit b)
    (address : Address)
    (f : AccountRecord → AccountRecord) (hget : ∀ r, (f r).nonceChanges = r.nonceChanges) :
    RecordedFit (b.modifyRecord address f) := by
  refine fun other blockAccessIndex nonce h => ?_
  rw [AccessListBuilder.modifyRecord_at_of_get b address other f (·.nonceChanges) hget rfl] at h
  exact hb other blockAccessIndex nonce h

/-- An account write whose new nonce is within the bound keeps every recorded nonce within it. -/
private theorem RecordedFit.recordAccountWrite {b b' : AccessListBuilder}
    {tx : TransactionState} {address : Address} {written : Option State.Account}
    (hb : RecordedFit b) (hle : (written.getD EMPTY_ACCOUNT).nonce ≤ MAX_NONCE)
    (h : b.recordAccountWrite tx address written = .ok b') : RecordedFit b' := by
  refine fun other blockAccessIndex nonce hn => ?_
  by_cases ha : address = other
  · subst ha
    rw [AccessListBuilder.recordAccountWrite_nonce_at h blockAccessIndex] at hn
    dsimp only at hn
    split at hn
    · -- At the current position, the write records its own nonce, or nothing.
      split at hn
      · cases hn
        exact hle
      · cases hn
    · exact hb address blockAccessIndex nonce hn
  · rw [AccessListBuilder.recordAccountWrite_ne h ha] at hn
    exact hb other blockAccessIndex nonce hn

/-- Recording a call within the bound keeps every recorded nonce within the bound. -/
private theorem RecordedFit.recordCall {b b' : AccessListBuilder} {tx : TransactionState}
    (hb : RecordedFit b) (hfit : tx.NoncesFit) (h : b.recordCall tx = .ok b') :
    RecordedFit b' := by
  unfold AccessListBuilder.recordCall at h
  obtain ⟨b₃, h₃, h⟩ := bind_ok_iff.mp h
  cases h
  -- The reads bring accounts into the list and keep every nonce.
  have h₂ : RecordedFit (tx.storageReads.foldl
      (fun b address keys => b.modifyRecord address fun r =>
        { r with storageReads := r.storageReads.insertMany keys.toList })
      (tx.accountReads.foldl (fun b address => b.modifyRecord address id) b)) := by
    rw [Std.ExtTreeMap.foldl_eq_foldl_toList, Std.ExtTreeSet.foldl_eq_foldl_toList]
    refine List.foldlRecOn _ _ (motive := RecordedFit) ?_
      fun c hc _ _ => hc.modifyRecord _ _ fun _ => rfl
    exact List.foldlRecOn _ _ (motive := RecordedFit) hb fun c hc _ _ => hc.modifyRecord _ _
      fun _ => rfl
  -- Each account write records the nonce of an account of the call.
  rw [Std.ExtTreeMap.foldlM_eq_foldlM_toList] at h₃
  have hfit₃ : RecordedFit b₃ := by
    refine foldlM_ok_invariant_of_mem RecordedFit (fun c x c' hx hc hstep => ?_) h₂ h₃
    have hw := Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mp hx
    refine hc.recordAccountWrite ?_ hstep
    have := hfit x.1
    simpa [TransactionState.getAccount, TransactionState.getAccountOptional, hw] using this
  -- The storage writes keep every nonce.
  rw [Std.ExtTreeMap.foldl_eq_foldl_toList]
  refine List.foldlRecOn _ _ (motive := RecordedFit) hfit₃ fun c hc x _ => ?_
  rw [Std.ExtTreeMap.foldl_eq_foldl_toList]
  refine List.foldlRecOn _ _ (motive := RecordedFit) hc fun d hd y _ => ?_
  refine fun other blockAccessIndex nonce hn => ?_
  rw [AccessListBuilder.recordStorageWrite_keep d x.1 other y.1 y.2 (·.nonceChanges)
    (fun _ _ _ => rfl) rfl] at hn
  exact hd other blockAccessIndex nonce hn

/-- The block state and the recorded nonces of a body are all within the bound. -/
private def BodyFits (body : BodyState) : Prop :=
  body.blockState.NoncesFit ∧ RecordedFit body.accessListBuilder

/-- A call within the bound that joins a body within the bound keeps it within the bound. -/
private theorem BodyFits.joinCall {body body' : BodyState} {tx : TransactionState}
    (hb : BodyFits body) (hfit : tx.NoncesFit) (h : body.joinCall tx = .ok body') :
    BodyFits body' := by
  refine ⟨BodyState.noncesFit_joinCall h hfit, ?_⟩
  obtain ⟨builder, hrecord, rfl⟩ := BodyState.joinCall_eq_ok h
  exact hb.2.recordCall hfit hrecord

/-- A body with no record, on a block state within the bound, is within the bound. -/
private theorem BodyFits.init {block : BlockState} (hfit : block.NoncesFit) :
    BodyFits (.init block) :=
  ⟨hfit, fun _ _ _ hn => by simp [BodyState.init, AccessListBuilder.init] at hn⟩

/-- The steps of a block body keep the block state and the recorded nonces within the bound.

A step relates a transaction state within the bound to one within the bound. -/
private theorem bodyInvariant_bodyFits :
    BodyInvariant fork BodyFits (fun a t => a.NoncesFit → t.NoncesFit) :=
  { bodyInvariant_noncesFit with
    reset _ hb := BodyFits.init hb.1
    index _ _ hb := hb
    -- A step that runs as its own transaction leaves the builder as it was.
    incorporate hb keeps := ⟨(bodyInvariant_noncesFit (fork := fork)).incorporate hb.1 keeps, hb.2⟩
    join hb keeps h := hb.joinCall (keeps hb.1) h }

/-- The body of a block records every new nonce within the bound of EIP-2681.

Every nonce of the block state that it starts from must be within the bound.

So the 64-bit nonces of its block access list hold every recorded nonce unchanged. -/
theorem applyBody_nonceChanges_le {config : ChainConfig} {env : BlockEnvironment fork}
    {block : Block fork Transaction} {start : BlockState} {output : BlockOutput fork}
    -- The state before the block meets the bound.
    (hfit : start.NoncesFit)
    -- The body runs on it and gives `output`.
    (h : applyBody config env block start = .ok output)
    {address : Address} {record : AccountRecord}
    -- An account has a record in the builder of the output.
    (hrecord : output.body.accessListBuilder.accounts[address]? = some record)
    {blockAccessIndex : BlockAccessIndex} {nonce : Nat}
    -- The record holds a nonce at some position.
    (hnonce : record.nonceChanges[blockAccessIndex]? = some nonce) :
    -- That nonce is within the bound.
    nonce ≤ MAX_NONCE := by
  -- The builder starts with no record, on a block state within the bound.
  refine (bodyInvariant_bodyFits.applyBody (BodyFits.init hfit) h).2 address blockAccessIndex
    nonce ?_
  rw [hrecord]
  exact hnonce

end EthLib.Execution.Blocks
