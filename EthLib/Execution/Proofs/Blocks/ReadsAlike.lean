module

public import EthLib.Execution.Proofs.Blocks.Replay
public import EthLib.Execution.Proofs.Blocks.TransitionFromAccessList
public import EthLib.Execution.Proofs.State.Root

/-!
# Proofs: two states that read alike pass the same blocks

A block reads only the accounts, the words and the code of each account.

So, from Glamsterdam, a node can go on from a state that lacks each code that no account has.

The state root shows neither a missing code nor a word at an address without an account.

Source: Synchronization Algorithm of [EIP-8189][eip8189], whose nodes go on from such a state.

[eip8189]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-8189.md#synchronization-algorithm
-/

@[expose] public section

namespace EthLib.Execution.Blocks

open EthLib.Base
open EthLib.Cryptography.Hash (IsCollision)
open EthLib.Cryptography.Hash.Keccak (keccak256)
open EthLib.Execution.Evm
open EthLib.Execution.State
open EthLib.Execution.Transactions

variable {fork : Fork} {chain : BlockChain} {other : State}

/-! ## Step 1: the calls at the start and the transactions -/

/-- A system call on two bodies that read alike joins them alike. -/
private theorem joinSystemCall_of_readsAlike {env : BlockEnvironment fork}
    {body other next : BodyState} {target : Address} {data : ByteArray} {out : SystemCallOutput}
    -- The two bodies read alike.
    (alike : body.ReadsAlike other)
    -- The call runs on the first body, and gives `out`.
    (called : systemCall env body.blockState target data = .ok out)
    -- It joins that body, and gives `next`.
    (joined : body.joinCall out.postState = .ok next) :
    -- It runs on the other body and joins it too, and the body after it reads as `next`.
    ∃ out' next', systemCall env other.blockState target data = .ok out' ∧
      other.joinCall out'.postState = .ok next' ∧ next.ReadsAlike next' := by
  obtain ⟨out', called', -, agrees⟩ := systemCall_agrees ⟨fun address _ => ⟨address, rfl⟩⟩
    alike.blockState called ⟨fun _ _ => trivial, fun _ _ _ => trivial⟩
  obtain ⟨next', joined', alike⟩ := alike.joinCall (keepsCodeOrigin_systemCall called) agrees joined
  exact ⟨out', next', called', joined', alike⟩

/-- From Pectra, the system calls at the start run alike on two bodies that read alike. -/
private theorem startSystemCalls_of_readsAlike {env : BlockEnvironment fork} {parentHash : Hash32}
    {body other next : BodyState}
    -- The fork is Pectra or later.
    (hPectra : .pectra ≤ fork)
    -- The two bodies read alike.
    (alike : body.ReadsAlike other)
    -- The calls run on the first body, and give `next`.
    (h : startSystemCalls env parentHash body = .ok next) :
    -- They run on the other body too, and the body after them reads as `next`.
    ∃ next', startSystemCalls env parentHash other = .ok next' ∧ next.ReadsAlike next' := by
  have hDencun : Fork.dencun ≤ fork := Nat.le_trans (by decide) hPectra
  obtain ⟨_, first, -, second, -⟩ := startSystemCalls_eq_ok h
  obtain ⟨_, called, joined⟩ := first hDencun
  obtain ⟨_, _, called, joined, alike⟩ := joinSystemCall_of_readsAlike alike called joined
  obtain ⟨_, called', joined'⟩ := second hPectra
  obtain ⟨_, next', called', joined', alike⟩ := joinSystemCall_of_readsAlike alike called' joined'
  refine ⟨next', ?_, alike⟩
  simp only [startSystemCalls_unfold, show BEACON_ROOTS_CONTRACT.since ≤ fork from hDencun,
    show HISTORY_STORAGE_CONTRACT.since ≤ fork from hPectra, ↓reduceDIte, ↓reduceIte]
  exact bind_ok_iff.mpr ⟨_, called, bind_ok_iff.mpr ⟨_, mapError_ok_iff.mpr joined,
    bind_ok_iff.mpr ⟨_, called', mapError_ok_iff.mpr joined'⟩⟩⟩

/-- From Paris to before Hegotá, the transactions of a block run alike on two bodies alike. -/
private theorem applyTransactions_of_readsAlike {env : BlockEnvironment fork}
    {body other : BodyState} {transactions : List Transaction} {output : BodyOutput fork}
    -- The fork is Paris or later.
    (hfork : .paris ≤ fork)
    -- The fork is before Hegotá, so each transaction has one call.
    (hlate : fork < .hegota)
    -- The two bodies read alike.
    (alike : body.ReadsAlike other)
    -- The transactions run on the first body, and give `output`.
    (h : applyTransactions env body transactions = .ok output) :
    -- They run on the other body too, with the same output but the body.
    ∃ after, applyTransactions env other transactions = .ok { output with body := after } ∧
      -- The builders at the end hold the same records.
      after.accessListBuilder.accounts = output.body.accessListBuilder.accounts ∧
      -- The block states at the end read alike.
      output.block.ReadsAlike after.blockState := by
  rw [applyTransactions_unfold] at h ⊢
  suffices step : ∀ (left : List (Transaction × Nat)) (before : BodyOutput fork)
      (after : BodyState), before.block.ReadsAlike after.blockState →
      after.accessListBuilder.accounts = before.body.accessListBuilder.accounts →
      left.foldlM (fun before (tx, index) => applyBodyTransaction env index before tx {}) before =
        .ok output →
      ∃ last, left.foldlM (fun before (tx, index) => applyBodyTransaction env index before tx {})
          { before with body := after } = .ok { output with body := last } ∧
        last.accessListBuilder.accounts = output.body.accessListBuilder.accounts ∧
        output.block.ReadsAlike last.blockState from
    step _
      { body, gas := .zero, cumulativeGasUsed := 0, receipts := [], logs := []
        transactionResults := [] }
      other alike.blockState (by rw [alike.builder]) h
  intro left
  induction left with
  | nil =>
    intro before after alike records h
    cases h
    exact ⟨after, rfl, records, alike⟩
  | cons _ rest ih =>
    intro before after alike records h
    rw [List.foldlM_cons] at h
    obtain ⟨_, ran, h⟩ := bind_ok_iff.mp h
    obtain ⟨-, ran⟩ := applyBodyTransaction_regular ran (.inl hlate)
    obtain ⟨_, ran', records, alike, -⟩ := applyTransaction_of_readsAlike hfork alike records ran
    obtain ⟨last, h', ends⟩ := ih _ _ alike records h
    exact ⟨last, by
      rw [List.foldlM_cons]
      exact bind_ok_iff.mpr ⟨_, applyBodyTransaction_of_applyTransaction hlate ran', h'⟩, ends⟩

/-! ## Step 2: one block, then a run of blocks -/

/-- From Glamsterdam to before Hegotá, a block that passes on a state passes on each one alike.

The two states after the block read alike again. -/
theorem stateTransition_of_readsAlike {block : Block fork Transaction} {checkSeal : Bool}
    {post : State}
    -- The fork is Glamsterdam or later.
    (hFork : .glamsterdam ≤ fork)
    -- The fork is before Hegotá, so each transaction has one call.
    (hlate : fork < .hegota)
    -- The state of the chain and the other state read alike.
    (alike : chain.state.ReadsAlike other)
    -- The block passes on the chain, with the state `post` after it.
    (h : stateTransition chain block checkSeal = .ok post) :
    -- It passes on the other state too, and the state after it reads as `post`.
    ∃ post', stateTransition { chain with state := other } block checkSeal = .ok post' ∧
      post.ReadsAlike post' := by
  obtain ⟨result, passed, rfl⟩ := map_ok_iff.mp h
  rw [stateTransitionWith_eq_stateTransitionBy hFork] at passed
  obtain ⟨_, _, _, -, startedOk, ran, -, -, passes⟩ := stateTransitionBy_steps passed
  obtain ⟨started, startedOk, same⟩ := startSystemCalls_of_readsAlike
    (other := .init { preState := other, accountWrites := ∅, storageWrites := ∅, codeWrites := ∅,
                      storageClears := ∅ }) (Nat.le_trans (by decide) hFork)
    ⟨alike.blockState, alike.blockState, rfl⟩ startedOk
  obtain ⟨body, ran, records, same⟩ :=
    applyTransactions_of_readsAlike (Nat.le_trans (by decide) hFork) hlate same ran
  obtain ⟨result', passed', -, same⟩ := passes startedOk
    (fun env body => applyTransactions env body block.transactions) body ran records same
  refine ⟨result'.postState, ?_, same⟩
  rw [stateTransition, stateTransitionWith_eq_stateTransitionBy hFork, passed']
  rfl

variable {blocks : List ((fork : Fork) × Block fork Transaction)}

/-- From Glamsterdam to before Hegotá, a run of blocks also runs from each state that reads alike.

The two states at the end read alike again. -/
theorem ChainRunTo.of_readsAlike {last : BlockChain}
    -- Each block is from Glamsterdam or later.
    (forks : ∀ block ∈ blocks, .glamsterdam ≤ block.1)
    -- Each block is before Hegotá, so each of its transactions has one call.
    (late : ∀ block ∈ blocks, block.1 < .hegota)
    -- The state of the chain and the other state read alike.
    (alike : chain.state.ReadsAlike other)
    -- The blocks run from the chain to `last`.
    (run : ChainRunTo chain blocks last) :
    -- They run from the other state to a state `post`, and otherwise to the same chain.
    ∃ post, ChainRunTo { chain with state := other } blocks { last with state := post } ∧
      -- The two states at the end read alike.
      last.state.ReadsAlike post := by
  induction run generalizing other with
  | nil => exact ⟨other, .nil _, alike⟩
  | cons checkSeal transition _ ih =>
    obtain ⟨_, passed, alike⟩ := stateTransition_of_readsAlike (forks _ List.mem_cons_self)
      (late _ List.mem_cons_self) alike transition
    obtain ⟨post, tail, alike⟩ :=
      ih (fun block member => forks block (List.mem_cons_of_mem _ member))
        (fun block member => late block (List.mem_cons_of_mem _ member)) alike
    exact ⟨post, .cons checkSeal passed (by simpa only [BlockChain.addBlock] using tail), alike⟩

/-- From Glamsterdam to before Hegotá, the same runs of blocks pass on two states alike. -/
theorem chainRun_iff_of_readsAlike
    -- Each block is from Glamsterdam or later.
    (forks : ∀ block ∈ blocks, .glamsterdam ≤ block.1)
    -- Each block is before Hegotá, so each of its transactions has one call.
    (late : ∀ block ∈ blocks, block.1 < .hegota)
    -- The state of the chain and the other state read alike.
    (alike : chain.state.ReadsAlike other) :
    -- A run passes on one exactly when it passes on the other.
    ChainRun chain blocks ↔ ChainRun { chain with state := other } blocks := by
  constructor <;> intro run <;> obtain ⟨_, run⟩ := run.exists_chainRunTo
  · obtain ⟨_, run, -⟩ := run.of_readsAlike forks late alike
    exact run.chainRun
  · obtain ⟨_, run, -⟩ := run.of_readsAlike (other := chain.state) forks late alike.symm
    exact run.chainRun

/-! ## What a node can check -/

/-- From Glamsterdam, two states with the same accounts and words pass the same runs.

The blocks of the runs come before Hegotá.

Each must hold the code of each account, and each of its codes must match its hash.

A state can lack each code that no account has, or hold extra ones.

The only other case is a Keccak-256 collision of two codes. -/
theorem chainRun_iff_of_agreesOn
    -- Each block is from Glamsterdam or later.
    (forks : ∀ block ∈ blocks, .glamsterdam ≤ block.1)
    -- Each block is before Hegotá, so each of its transactions has one call.
    (late : ∀ block ∈ blocks, block.1 < .hegota)
    -- The state of the chain and that of the node have the same accounts and words.
    (agrees : chain.state.AgreesOn (fun _ => True) (fun _ _ => True) other)
    -- Each of the two states holds the code of each account.
    (available : chain.state.HasCodes) (available' : other.HasCodes)
    -- Each code read in the state of the chain has its hash.
    (hcode : ∀ hash code,
      (TransactionState.ofBlock
        { preState := chain.state, accountWrites := ∅, storageWrites := ∅, codeWrites := ∅,
          storageClears := ∅ }).getCode hash = .ok code →
        keccak256 code = hash)
    -- So has each code read in the state of the node.
    (hcode' : ∀ hash code,
      (TransactionState.ofBlock
        { preState := other, accountWrites := ∅, storageWrites := ∅, codeWrites := ∅,
          storageClears := ∅ }).getCode hash = .ok code →
        keccak256 code = hash) :
    -- Case 1: a run passes on one state exactly when it passes on the other.
    (ChainRun chain blocks ↔ ChainRun { chain with state := other } blocks) ∨
      -- Case 2: two codes of the two states are a Keccak-256 collision.
      CodesCollide
        { preState := chain.state, accountWrites := ∅, storageWrites := ∅, codeWrites := ∅,
          storageClears := ∅ } other := by
  refine Classical.or_iff_not_imp_right.mpr fun noCollision =>
    chainRun_iff_of_readsAlike forks late { agrees with code := fun address account held => ?_ }
  obtain ⟨first, read⟩ := available address account held
  obtain ⟨second, read'⟩ := available' address account ((agrees.account address trivial).trans held)
  simp only [← BlockState.getCode_applyChanges, BlockState.applyChanges_ofPreState] at hcode hcode'
  rw [read, read']
  -- Both codes have the code hash of the account, so they are equal or collide.
  refine congrArg Except.ok (Classical.byContradiction fun distinct => noCollision
    ⟨_, first, second, ?_, read', Ne.symm distinct, (hcode _ _ read).trans (hcode' _ _ read').symm⟩)
  rwa [← BlockState.getCode_applyChanges, BlockState.applyChanges_ofPreState]

/-- From Glamsterdam, a node passes the same runs as a full node after three checks on its state.

They are the state root, the codes with their hashes, and no word at an address without an account.

The blocks of the runs come before Hegotá.

The full node has the same configuration and recent blocks, and its state the same three facts.

The other cases are Keccak-256 collisions of two trie nodes, two keys or two codes of the states. -/
theorem chainRun_iff_of_stateRoot {root : Hash32}
    -- Each block is from Glamsterdam or later.
    (forks : ∀ block ∈ blocks, .glamsterdam ≤ block.1)
    -- Each block is before Hegotá, so each of its transactions has one call.
    (late : ∀ block ∈ blocks, block.1 < .hegota)
    -- The state of the chain has the state root `root`.
    (hroot : stateRoot keccak256 chain.state = .ok root)
    -- So has the state of the node.
    (hroot' : stateRoot keccak256 other = .ok root)
    -- Assumed of the state of the chain: no address without an account has a word other than 0.
    (noStorage : ∀ address key, chain.state.getAccountOptional address = none →
      chain.state.getStorage address key = 0)
    -- Nor has such an address a word in the state of the node, where the root does not show it.
    (noStorage' : ∀ address key, other.getAccountOptional address = none →
      other.getStorage address key = 0)
    -- Each of the two states holds the code of each account.
    (available : chain.state.HasCodes) (available' : other.HasCodes)
    -- Assumed of the state of the chain: each code read in it has its hash.
    (hcode : ∀ hash code,
      (TransactionState.ofBlock
        { preState := chain.state, accountWrites := ∅, storageWrites := ∅, codeWrites := ∅,
          storageClears := ∅ }).getCode hash = .ok code →
        keccak256 code = hash)
    -- So has each code read in the state of the node, which checks it.
    (hcode' : ∀ hash code,
      (TransactionState.ofBlock
        { preState := other, accountWrites := ∅, storageWrites := ∅, codeWrites := ∅,
          storageClears := ∅ }).getCode hash = .ok code →
        keccak256 code = hash) :
    -- Case 1: a run passes on one state exactly when it passes on the other.
    (ChainRun chain blocks ↔ ChainRun { chain with state := other } blocks) ∨
      -- Case 2: the search over the two states returns a Keccak-256 collision.
      (∃ pair, findStateCollision keccak256 chain.state other = some pair ∧
        IsCollision keccak256 pair) ∨
      -- Case 3: two codes of the two states are a Keccak-256 collision.
      CodesCollide
        { preState := chain.state, accountWrites := ∅, storageWrites := ∅, codeWrites := ∅,
          storageClears := ∅ } other := by
  obtain same | collided := stateRoot_binding keccak256 hroot hroot'
  swap
  · exact .inr (.inl collided)
  have agrees : chain.state.AgreesOn (fun _ => True) (fun _ _ => True) other :=
    { account := fun address _ => (same address).1.symm
      slot := fun address key _ => by
        cases held : chain.state.getAccountOptional address with
        | none =>
          -- Neither state has an account there, so both words are 0.
          exact (noStorage' address key ((same address).1.symm.trans held)).trans
            (noStorage address key held).symm
        | some account =>
          simpa only [getD_storage] using
            ((same address).2 (Std.ExtTreeMap.mem_iff_isSome_getElem?.mpr
              (Option.isSome_of_eq_some held)) key).symm }
  exact (chainRun_iff_of_agreesOn forks late agrees available available' hcode hcode').imp_right
    .inr

end EthLib.Execution.Blocks
