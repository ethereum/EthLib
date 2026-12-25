module

public import EthLib.Execution.Proofs.Blocks.ApplyAccessList
public import EthLib.Execution.Proofs.Blocks.Replay

/-!
# Proofs: the block access lists of a run of blocks, applied in order

From Glamsterdam, the lists of a run update the part of the state that a node holds.

The premises on the state are on the state before the run, since each block keeps them.

Each block passes its transition, and three more premises are on it.

They are its fork, the hash of its list, and the storage that it wipes.

Source: [EIP-8189, Synchronization Algorithm][eip8189], steps 4 and 5.

[eip8189]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-8189.md#synchronization-algorithm
-/

@[expose] public section

namespace EthLib.Execution.Blocks

open EthLib.Base
open EthLib.Cryptography.Hash.Keccak (keccak256)
open EthLib.Execution.Evm
open EthLib.Execution.State
open EthLib.Execution.Transactions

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
        CollidesWithBuilt before block bal := by
  induction run generalizing bals state with
  | nil => cases hbals; exact .inl agrees
  | cons checkSeal transition tail ih =>
    cases hbals with
    | cons listed rest =>
      obtain ⟨hFork, hbal⟩ := listed
      have paris := Nat.le_trans (by decide : Fork.paris ≤ .glamsterdam) hFork
      -- Before Hegotá, the premises of Hegotá hold, and a delegation is ruled out by its hash.
      have early := Nat.not_le_of_lt (hlate _ List.mem_cons_self)
      have nonempty : Fork.hegota ≤ _ → IndicatorsNotEmpty := fun hf => absurd hf early
      have delegations : DelegationsHaveNonce _ _ :=
        ⟨fun _ => hdelegations, fun hf => absurd hf early⟩
      rcases agreesOn_applyAccessList_of_stateTransition hFork noEmpty noStorage
        (fun hf => absurd hf early) nonempty hcode delegations (hwipes 0 _ _ _ rfl (.nil _))
        transition hbal owned agrees with
        applied | collided
      · -- The block keeps each premise on the state, so the rest of the run meets them too.
        have ready := rebuildReady_stateTransition (Nat.le_trans (by decide) hFork)
          (hlate _ List.mem_cons_self) (.start hcode delegations) transition
        refine (ih (stateTransition_noEmptyAccount paris nonempty noEmpty transition)
          (emptyAccountsHoldNoStorage_stateTransition paris noStorage nonempty transition)
          ready.code (ready.delegations.1 (hlate _ List.mem_cons_self)) rest
          (fun entry member => hlate entry (List.mem_cons_of_mem _ member))
          (fun i fork block before found first =>
            hwipes (i + 1) fork block before found (.cons checkSeal transition first))
          applied).imp_right ?_
        rintro ⟨i, _, _, _, _, found, given, first, collided⟩
        exact ⟨i + 1, _, _, _, _, found, given, .cons checkSeal transition first, collided⟩
      · exact .inr ⟨0, _, _, _, _, rfl, rfl, .nil _, collided⟩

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
