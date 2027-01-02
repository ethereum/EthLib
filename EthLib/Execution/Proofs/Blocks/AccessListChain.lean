module

public import EthLib.Execution.Proofs.Blocks.ApplyAccessList
public import EthLib.Execution.Proofs.Blocks.Replay

/-!
# Proofs: the block access lists of a run of blocks, applied in order

From Glamsterdam, the lists of a run update the part of the state that a node holds.

The premises on the state are on the state before the run, since each block keeps them.

Each block passes its transition, with conditions on indicators and wiped storage.

Source: [EIP-8189, Synchronization Algorithm][eip8189], steps 4 and 5.

[eip8189]: https://github.com/ethereum/EIPs/blob/255a0b123e449404e1fa8c732cd14a5afda3ca2b/EIPS/eip-8189.md#synchronization-algorithm
-/

@[expose] public section

namespace EthLib.Execution.Blocks

open EthLib.Base
open EthLib.Cryptography.Hash.Keccak (keccak256)
open EthLib.Execution.Evm
open EthLib.Execution.State
open EthLib.Execution.Transactions

/-- The initial state and the block conditions needed to apply the lists of a run. -/
structure AccessListReady (chain : BlockChain)
    (blocks : List ((fork : Fork) × Block fork Transaction)) : Prop where
  /-- The initial state has no empty account. -/
  noEmpty : chain.state.NoEmptyAccount
  /-- No empty or absent account holds a nonzero word. -/
  noStorage : EmptyAccountsHoldNoStorage
    { preState := chain.state, accountWrites := ∅, storageWrites := ∅, codeWrites := ∅,
      storageClears := ∅ }
  /-- Each code read in the initial state has its hash. -/
  code : ∀ hash bytes, (TransactionState.ofBlock
    { preState := chain.state, accountWrites := ∅, storageWrites := ∅, codeWrites := ∅,
      storageClears := ∅ }).getCode hash = .ok bytes → keccak256 bytes = hash
  /-- The initial state meets the delegation rule of the first block. -/
  delegations : ∀ entry, blocks[0]? = some entry → DelegationsHaveNonce entry.1 (.ofBlock
    { preState := chain.state, accountWrites := ∅, storageWrites := ∅, codeWrites := ∅,
      storageClears := ∅ })
  /-- To cross into Hegotá, the initial chain state must hold the code of each account. -/
  available : ∀ a ∈ blocks, a.1 < .hegota → ∀ b ∈ blocks, .hegota ≤ b.1 → chain.state.HasCodes
  /-- From Hegotá no EIP-7851 indicator has the hash of the empty code. -/
  nonempty : ∀ entry ∈ blocks, .hegota ≤ entry.1 → IndicatorsNotEmpty
  /-- From Hegotá each listed indicator is apart from other codes where its transaction runs. -/
  apart : ∀ i fork (block : Block fork Transaction) before, blocks[i]? = some ⟨fork, block⟩ →
    ChainRunTo chain (blocks.take i) before → IndicatorsApartIn before block
  /-- Each wipe is allowed on the state reached by the preceding blocks. -/
  wipes : ∀ i fork (block : Block fork Transaction) before, blocks[i]? = some ⟨fork, block⟩ →
    ChainRunTo chain (blocks.take i) before →
    ∀ hashes output, recentHashes before.recent = .ok hashes →
      applyBody before.config (blockEnvironment before.config hashes block.header
          none before.verifiers) block
        { preState := before.state, accountWrites := ∅, storageWrites := ∅, codeWrites := ∅,
          storageClears := ∅ } = .ok output →
      ∀ address ∈ output.block.storageClears, WipeAllowed before.state address

/-- Before Hegotá the condition on delegation hashes suffices. -/
theorem AccessListReady.of_lt_hegota
    -- The initial chain and the blocks to follow.
    {chain : BlockChain} {blocks : List ((fork : Fork) × Block fork Transaction)}
    -- No account in the state before the run is empty.
    (noEmpty : chain.state.NoEmptyAccount)
    -- No empty or absent account there holds a word of storage other than 0.
    (noStorage : EmptyAccountsHoldNoStorage
      { preState := chain.state, accountWrites := ∅, storageWrites := ∅, codeWrites := ∅,
        storageClears := ∅ })
    -- Each code read in that state has its hash.
    (hcode : ∀ hash code,
      (TransactionState.ofBlock
        { preState := chain.state, accountWrites := ∅, storageWrites := ∅, codeWrites := ∅,
          storageClears := ∅ }).getCode hash = .ok code →
        keccak256 code = hash)
    -- No account with nonce 0 there has the code hash of a delegation indicator.
    (hdelegations : DelegationHashesHaveNonce (.ofBlock
      { preState := chain.state, accountWrites := ∅, storageWrites := ∅, codeWrites := ∅,
        storageClears := ∅ }))
    -- Each block is before Hegotá, whose delegations need indicators apart from codes.
    (hlate : ∀ entry ∈ blocks, entry.1 < .hegota)
    -- Each account whose storage a block wipes had a nonce or code, or no storage, before it.
    (hwipes : ∀ i fork (block : Block fork Transaction) before, blocks[i]? = some ⟨fork, block⟩ →
      ChainRunTo chain (blocks.take i) before →
      ∀ hashes output, recentHashes before.recent = .ok hashes →
        applyBody before.config (blockEnvironment before.config hashes block.header
            none before.verifiers) block
          { preState := before.state, accountWrites := ∅, storageWrites := ∅, codeWrites := ∅,
            storageClears := ∅ } = .ok output →
        ∀ address ∈ output.block.storageClears, WipeAllowed before.state address) :
    -- These premises suffice for the run.
    AccessListReady chain blocks where
  noEmpty := noEmpty
  noStorage := noStorage
  code := hcode
  delegations _ found := ⟨fun _ => hdelegations,
    fun hf => absurd hf (Nat.not_le_of_lt (hlate _ (List.mem_of_getElem? found)))⟩
  available _ _ _ _ mem hf := absurd hf (Nat.not_le_of_lt (hlate _ mem))
  nonempty _ mem hf := absurd hf (Nat.not_le_of_lt (hlate _ mem))
  apart _ _ _ _ found _ hf := absurd hf (Nat.not_le_of_lt (hlate _ (List.mem_of_getElem? found)))
  wipes := hwipes

/-- The same initial state and block conditions suffice for a prefix of the run. -/
theorem AccessListReady.take {chain : BlockChain}
    {blocks : List ((fork : Fork) × Block fork Transaction)}
    -- The hypotheses hold for the whole run.
    (ready : AccessListReady chain blocks)
    -- The number of blocks to follow.
    (count : Nat) :
    -- Each block in the prefix has the same predecessors as in the whole run.
    AccessListReady chain (blocks.take count) := by
  have atIndex {i entry} (found : (blocks.take count)[i]? = some entry) :
      blocks[i]? = some entry ∧ (blocks.take count).take i = blocks.take i := by
    have inside := (List.getElem?_eq_some_iff.mp found).1
    rw [List.length_take] at inside
    have lt := (Nat.lt_min.mp inside).1
    rw [List.getElem?_take_of_lt lt] at found
    exact ⟨found, by rw [List.take_take, Nat.min_eq_left (Nat.le_of_lt lt)]⟩
  exact {
    noEmpty := ready.noEmpty
    noStorage := ready.noStorage
    code := ready.code
    delegations := fun _ found => ready.delegations _ (atIndex found).1
    available := fun _ a early _ b =>
      ready.available _ (List.mem_of_mem_take a) early _ (List.mem_of_mem_take b)
    nonempty := fun _ mem => ready.nonempty _ (List.mem_of_mem_take mem)
    apart := fun i f b before found run =>
      ready.apart i f b before (atIndex found).1 ((atIndex found).2 ▸ run)
    wipes := fun i f b before found run =>
      ready.wipes i f b before (atIndex found).1 ((atIndex found).2 ▸ run) }

/-- A successful block leaves the chain ready for the rest of the run, even across Hegotá. -/
theorem AccessListReady.tail
    -- The first block, its result and the remaining blocks.
    {chain last : BlockChain} {fork : Fork} {block : Block fork Transaction}
    {checkSeal : Bool} {post : State} {rest : List ((f : Fork) × Block f Transaction)}
    -- The run starts from a state ready for its first block.
    (ready : AccessListReady chain (⟨fork, block⟩ :: rest))
    -- The block has an access list.
    (hFork : .glamsterdam ≤ fork)
    -- The first transition succeeds.
    (transition : stateTransition chain block checkSeal = .ok post)
    -- The remaining blocks run from its result.
    (run : ChainRunTo (chain.addBlock block post) rest last) :
    -- The state after the first block meets the rule of the next one.
    AccessListReady (chain.addBlock block post) rest := by
  have paris := Nat.le_trans (by decide : Fork.paris ≤ .glamsterdam) hFork
  have nonempty := ready.nonempty _ List.mem_cons_self
  have kept := rebuildReady_stateTransition_of_indicatorsApart (Nat.le_trans (by decide) hFork)
    (ready.apart 0 _ _ _ rfl (.nil _)) nonempty (.start ready.code (ready.delegations _ rfl))
    transition
  refine {
    noEmpty := stateTransition_noEmptyAccount paris nonempty ready.noEmpty transition
    noStorage := emptyAccountsHoldNoStorage_stateTransition paris ready.noStorage nonempty
      transition
    code := kept.code
    delegations := ?_
    available := fun a ha early b hb late => stateTransition_hasCodes
      (ready.available a (List.mem_cons_of_mem _ ha) early b (List.mem_cons_of_mem _ hb) late)
      transition
    nonempty := fun _ mem => ready.nonempty _ (List.mem_cons_of_mem _ mem)
    apart := fun i f b before found first =>
      ready.apart (i + 1) f b before found (.cons checkSeal transition first)
    wipes := fun i f b before found first =>
      ready.wipes (i + 1) f b before found (.cons checkSeal transition first) }
  cases run with
  | nil => simp
  | @cons _ _ next child _ _ _ step _ =>
    intro entry found
    obtain rfl := Option.some.inj found
    -- The next block checks that its fork is at least that of its parent.
    obtain ⟨parent, lastBlock, le⟩ := stateTransition_parent step
    rw [BlockChain.addBlock_getLast?, Option.some.injEq] at lastBlock
    subst parent
    have mono : fork ≤ next := le
    refine ⟨fun early => kept.delegations.1 (Nat.lt_of_le_of_lt mono early), fun late => ?_⟩
    by_cases hf : .hegota ≤ fork
    · exact kept.delegations.2 hf
    -- Only the crossing needs the code table to turn the hash condition into a code read.
    have early := Nat.lt_of_not_le hf
    have has := ready.available _ List.mem_cons_self early ⟨next, child⟩
      (List.mem_cons_of_mem _ List.mem_cons_self) late
    exact DelegationCodesHaveNonce.of_hashes (kept.delegations.1 early) kept.code
      ((State.hasCodes_ofState_iff post).mpr (stateTransition_hasCodes has transition))

/-- Applying the lists in order preserves agreement across forks, unless a list collides. -/
theorem ChainRunTo.agreesOn_foldl_applyAccessList_of_ready
    -- The chains before and after the run, its blocks, their lists and a state.
    {chain last : BlockChain} {blocks : List ((fork : Fork) × Block fork Transaction)}
    {bals : List BlockAccessList} {state : State}
    -- The held addresses and the held slots.
    {account : Address → Prop} {slot : Address → Bytes32 → Prop}
    -- Each block passes its transition on the chain after the blocks before it.
    (run : ChainRunTo chain blocks last)
    -- The starting state and the blocks meet the rebuild conditions.
    (ready : AccessListReady chain blocks)
    -- Each block is from Glamsterdam or later, and has one list, with the hash in its header.
    (hbals : List.Forall₂ (fun bal entry => ∃ hFork : .glamsterdam ≤ entry.1,
      BlockAccessList.hash bal = .ok (entry.2.header.blockAccessListHash hFork)) bals blocks)
    -- Each held slot is at a held address.
    (owned : ∀ address key, slot address key → account address)
    -- The state `state` agrees with the state before the run on the held part.
    (agrees : state.AgreesOn account slot chain.state) :
    -- Case 1: after the lists, `state` agrees with the state after the run on the same part.
    (bals.foldl applyAccessList state).AgreesOn account slot last.state ∨
      -- Case 2: take a position `i` of the run, with the block `block`.
      ∃ (i : Nat) (fork : Fork) (block : Block fork Transaction) (bal : BlockAccessList)
        (before : BlockChain), blocks[i]? = some ⟨fork, block⟩ ∧
        -- The list given for that block is `bal`.
        bals[i]? = some bal ∧
        -- The blocks before it lead from the first chain to `before`.
        ChainRunTo chain (blocks.take i) before ∧
        -- That list and the one that the block built on `before` are a Keccak-256 collision.
        CollidesWithBuilt before block bal := by
  induction run generalizing bals state with
  | nil => cases hbals; exact .inl agrees
  | cons checkSeal transition tail ih =>
    cases hbals with
    | cons listed rest =>
      obtain ⟨hFork, hbal⟩ := listed
      rcases agreesOn_applyAccessList_of_stateTransition hFork ready.noEmpty ready.noStorage
        (ready.apart 0 _ _ _ rfl (.nil _)) (ready.nonempty _ List.mem_cons_self) ready.code
        (ready.delegations _ rfl) (ready.wipes 0 _ _ _ rfl (.nil _)) transition hbal owned
        agrees with applied | collided
      · refine (ih (ready.tail hFork transition tail) rest applied).imp_right ?_
        rintro ⟨i, _, _, _, _, found, given, first, collided⟩
        exact ⟨i + 1, _, _, _, _, found, given, .cons checkSeal transition first, collided⟩
      · exact .inr ⟨0, _, _, _, _, rfl, rfl, .nil _, collided⟩

/-- From Glamsterdam, the lists of a run of blocks update the part of the state that a node holds.

The blocks of the run come before Hegotá.

After the lists, in block order, that part agrees with the state after the run.

Or the list given for some block collides with the one that the block built. -/
theorem ChainRunTo.agreesOn_foldl_applyAccessList
    -- The chains before and after the run, its blocks, their lists and a state.
    {chain last : BlockChain} {blocks : List ((fork : Fork) × Block fork Transaction)}
    {bals : List BlockAccessList} {state : State}
    -- The held addresses and the held slots.
    {account : Address → Prop} {slot : Address → Bytes32 → Prop}
    -- Each block passes its transition on the chain after the blocks before it.
    (run : ChainRunTo chain blocks last)
    -- No account in the state before the run is empty.
    (noEmpty : chain.state.NoEmptyAccount)
    -- No empty or absent account there holds a word of storage other than 0.
    (noStorage : EmptyAccountsHoldNoStorage
      { preState := chain.state, accountWrites := ∅, storageWrites := ∅, codeWrites := ∅,
        storageClears := ∅ })
    -- Each code read in that state has its hash.
    (hcode : ∀ hash code,
      (TransactionState.ofBlock
        { preState := chain.state, accountWrites := ∅, storageWrites := ∅, codeWrites := ∅,
          storageClears := ∅ }).getCode hash = .ok code →
        keccak256 code = hash)
    -- No account with nonce 0 there has the code hash of a delegation indicator.
    (hdelegations : DelegationHashesHaveNonce (.ofBlock
      { preState := chain.state, accountWrites := ∅, storageWrites := ∅, codeWrites := ∅,
        storageClears := ∅ }))
    -- Each block is from Glamsterdam or later, and has one list, with the hash in its header.
    (hbals : List.Forall₂ (fun bal entry => ∃ hFork : .glamsterdam ≤ entry.1,
      BlockAccessList.hash bal = .ok (entry.2.header.blockAccessListHash hFork)) bals blocks)
    -- Each block is before Hegotá, whose delegations need indicators apart from codes.
    (hlate : ∀ entry ∈ blocks, entry.1 < .hegota)
    -- Each account whose storage a block wipes had a nonce or code, or no storage, before it.
    (hwipes : ∀ i fork (block : Block fork Transaction) before, blocks[i]? = some ⟨fork, block⟩ →
      ChainRunTo chain (blocks.take i) before →
      ∀ hashes output, recentHashes before.recent = .ok hashes →
        applyBody before.config (blockEnvironment before.config hashes block.header
            none before.verifiers) block
          { preState := before.state, accountWrites := ∅, storageWrites := ∅, codeWrites := ∅,
            storageClears := ∅ } = .ok output →
        ∀ address ∈ output.block.storageClears, WipeAllowed before.state address)
    -- Each held slot is at a held address.
    (owned : ∀ address key, slot address key → account address)
    -- The state `state` agrees with the state before the run on the held part.
    (agrees : state.AgreesOn account slot chain.state) :
    -- Case 1: after the lists, `state` agrees with the state after the run on the same part.
    (bals.foldl applyAccessList state).AgreesOn account slot last.state ∨
      -- Case 2: take a position `i` of the run, with the block `block`.
      ∃ (i : Nat) (fork : Fork) (block : Block fork Transaction) (bal : BlockAccessList)
        (before : BlockChain), blocks[i]? = some ⟨fork, block⟩ ∧
        -- The list given for that block is `bal`.
        bals[i]? = some bal ∧
        -- The blocks before it lead from the first chain to `before`.
        ChainRunTo chain (blocks.take i) before ∧
        -- That list and the one that the block built on `before` are a Keccak-256 collision.
        CollidesWithBuilt before block bal :=
  run.agreesOn_foldl_applyAccessList_of_ready
    (.of_lt_hegota noEmpty noStorage hcode hdelegations hlate hwipes) hbals owned agrees

/-- When each list of a run is the one that its block builds, the collision case fails. -/
theorem not_exists_collidesWithBuilt_build {chain : BlockChain}
    {blocks : List ((fork : Fork) × Block fork Transaction)} {bals : List BlockAccessList}
    -- Each list is the one that its block builds on the chain after the blocks before it.
    (built : ∀ i fork (block : Block fork Transaction) bal before hashes output,
      blocks[i]? = some ⟨fork, block⟩ → bals[i]? = some bal →
      ChainRunTo chain (blocks.take i) before → recentHashes before.recent = .ok hashes →
      applyBody before.config (blockEnvironment before.config hashes block.header
          none before.verifiers) block
        { preState := before.state, accountWrites := ∅, storageWrites := ∅, codeWrites := ∅,
          storageClears := ∅ } = .ok output → bal = output.body.accessListBuilder.build) :
    -- At no position of the run does the list collide with the one that its block built.
    ¬ ∃ (i : Nat) (fork : Fork) (block : Block fork Transaction) (bal : BlockAccessList)
      (before : BlockChain), blocks[i]? = some ⟨fork, block⟩ ∧ bals[i]? = some bal ∧
        ChainRunTo chain (blocks.take i) before ∧ CollidesWithBuilt before block bal := by
  rintro ⟨i, fork, block, bal, before, found, given, first, collided⟩
  have ⟨hashes, output, _, _, hhashes, hbody, _⟩ := collided
  obtain rfl := built i fork block bal before hashes output found given first hhashes hbody
  exact not_collidesWithBuilt_build hhashes hbody collided

end EthLib.Execution.Blocks
