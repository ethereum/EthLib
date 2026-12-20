module

public import EthLib.Execution.Proofs.Blocks.BodyGas
public import EthLib.Execution.Proofs.Blocks.BodyInvariant
public import EthLib.Execution.Proofs.Blocks.SystemCall
public import EthLib.Execution.Proofs.Blocks.Transition
public import EthLib.Execution.Proofs.Transactions.CodeOrigin
public import EthLib.Execution.Proofs.Transactions.CodeRules
public import EthLib.Execution.Proofs.Blocks.Unfold

/-!
# Proofs: every code that a block changes meets the rules of its fork

A block writes code only through the messages of its transactions and of its system calls.

From Pectra, the authorizations of its transactions also write delegation indicators.

So each account whose code changes in a block gets the empty code, or a code that the block wrote.

Codes from the genesis or from an earlier block are out of scope, as they may break the rules.

Sources: [EIP-170][eip170], [EIP-3541][eip3541], [EIP-7702][eip7702], [EIP-7954][eip7954].

[eip170]: https://eips.ethereum.org/EIPS/eip-170#specification
[eip3541]: https://eips.ethereum.org/EIPS/eip-3541#specification
[eip7702]: https://eips.ethereum.org/EIPS/eip-7702#specification
[eip7954]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-7954.md#specification
-/

@[expose] public section

namespace EthLib.Execution.Blocks

open EthLib.Base (Address ChainConfig Fork Hash32 U256)
open EthLib.Execution.Evm
open EthLib.Execution.State (Account BlockState EMPTY_ACCOUNT EMPTY_CODE_HASH State
  TransactionState)
open EthLib.Execution.Transactions (Transaction TxCodeRules)

variable {fork : Fork}

/-! ## A step of a transaction state -/

/-- The second state keeps the origin of the code hashes of the first, and the rules of its codes.

Each code that it writes meets the rules of the fork, or is a delegation indicator from Pectra. -/
private def Keeps (fork : Fork) (tx tx' : TransactionState) : Prop :=
  KeepsCodeOrigin tx tx' ∧ KeepsCodeRules (TxCodeRules fork) tx tx'

/-- A change of one account that keeps its code hash keeps the origin and the rules. -/
private theorem keeps_modifyState {tx tx' : TransactionState} {address : Address}
    {f : Account → Except State.StateError Account}
    (hf : ∀ account updated, f account = .ok updated → updated.codeHash = account.codeHash)
    (h : tx.modifyState fork address f = .ok tx') : Keeps fork tx tx' :=
  ⟨.modifyState_of_keeps hf h, .of_codeWrites (codeWrites_modifyState h)⟩

/-- A creation of ether keeps the origin and the rules. -/
private theorem keeps_createEther {tx tx' : TransactionState} {address : Address}
    {amount : U256} (h : tx.createEther fork address amount = .ok tx') : Keeps fork tx tx' :=
  keeps_modifyState (fun _ _ hf => codeHash_credit hf) h

/-- A deletion of an account keeps the origin of the code hashes.

The empty account has no code. -/
private theorem keepsCodeOrigin_destroyAccount (tx : TransactionState) (address : Address) :
    KeepsCodeOrigin tx (tx.destroyAccount address) := by
  refine ⟨rfl, fun _ h => h, fun x => ?_⟩
  rw [TransactionState.getAccount_destroyAccount]
  split
  · exact .inl rfl
  · exact .inr (.inr rfl)

/-! ## The message and the transaction -/

/-- A message keeps the origin of the code hashes. -/
private theorem keepsCodeOrigin_processMessageCall {Meter : Type} [GasMeter Meter]
    [LawfulGasMeter Meter] {chainId : Nat} {message : Message fork} {state : TransactionState}
    {substate : Substate} {auths : List Transactions.Authorization}
    {paid : Std.ExtTreeSet Address} {output : Transactions.CallOutput}
    (h : Transactions.processMessageCall (Meter := Meter) chainId message state substate auths
      paid = .ok output) :
    KeepsCodeOrigin state output.state := by
  rw [Transactions.processMessageCall_unfold] at h
  rcases hprep : Transactions.prepareFirstFrame (Meter := Meter) chainId message state substate
    auths paid with ⟨e, read⟩ | first
  · rw [hprep] at h
    dsimp only at h
    split at h
    · cases h
    · cases h
      -- A halt before the first frame keeps the writes, with new reads.
      exact ⟨rfl, fun _ h => h, fun _ => .inr (.inr rfl)⟩
  · rw [hprep] at h
    dsimp only at h
    have vfirst := Transactions.keepsCodeOrigin_prepareFirstFrame hprep
    split at h
    · obtain ⟨⟨evm, used⟩, hrun, h⟩ := Base.bind_ok_iff.mp h
      cases h
      rw [Transactions.state_ofFrame]
      exact vfirst.trans (keepsCodeOrigin_processCreateMessage hrun)
    · obtain ⟨⟨evm, used⟩, hrun, h⟩ := Base.bind_ok_iff.mp h
      cases h
      rw [Transactions.state_ofFrame]
      exact vfirst.trans (keepsCodeOrigin_processMessage hrun)

/-- A message keeps the origin of the code hashes and the rules of its codes.

Its authorizations need Pectra, unless there is none. -/
private theorem keeps_processMessageCall {Meter : Type} [GasMeter Meter] [LawfulGasMeter Meter]
    {chainId : Nat} {message : Message fork} {state : TransactionState} {substate : Substate}
    {auths : List Transactions.Authorization} {paid : Std.ExtTreeSet Address}
    {output : Transactions.CallOutput} (hauth : auths = [] ∨ .pectra ≤ fork)
    (h : Transactions.processMessageCall (Meter := Meter) chainId message state substate auths
      paid = .ok output) :
    Keeps fork state output.state :=
  ⟨keepsCodeOrigin_processMessageCall h, Transactions.keepsCodeRules_processMessageCall hauth h⟩

/-- Buying gas keeps the origin of the code hashes, since it raises a nonce and takes a fee. -/
private theorem keepsCodeOrigin_buyGas {env : BlockEnvironment fork}
    {state state' : TransactionState} {sender : Address} {tx : Transaction}
    {lifted : Transactions.LiftedRules}
    (h : Transactions.buyGas env state sender tx lifted = .ok state') :
    KeepsCodeOrigin state state' := by
  unfold Transactions.buyGas at h
  obtain ⟨mid, h1, h2⟩ := Base.bind_ok_iff.mp h
  refine (KeepsCodeOrigin.incrementNonce h1).trans ?_
  refine KeepsCodeOrigin.modifyState_of_keeps (fun account updated hupd => ?_) h2
  split at hupd
  · cases hupd
    rfl
  · cases hupd

/-- A credit of ether keeps the origin of the code hashes. -/
private theorem keepsCodeOrigin_creditEther {tx tx' : TransactionState} {address : Address}
    {amount : Nat} (h : Transactions.creditEther fork tx address amount = .ok tx') :
    KeepsCodeOrigin tx tx' :=
  (keeps_createEther (Transactions.creditEther_eq_ok h).2).1

/-- Settling gas keeps the origin of the code hashes. -/
private theorem keepsCodeOrigin_settleGas {env : BlockEnvironment fork}
    {state state' : TransactionState} {sender : Address} {tx : Transaction}
    {gasLeft refundCounter used : Nat} {lifted : Transactions.LiftedRules}
    (h : Transactions.settleGas env state sender tx gasLeft refundCounter lifted =
      .ok (state', used)) :
    KeepsCodeOrigin state state' := by
  obtain ⟨mid, h1, h2, rfl⟩ := Transactions.settleGas_eq_ok_iff.mp h
  refine (keepsCodeOrigin_creditEther h1).trans ?_
  rcases Transactions.payBeneficiary_eq_ok_iff.mp h2 with ⟨-, -, -, rfl⟩ | ⟨-, h2⟩
  · split
    · exact keepsCodeOrigin_destroyAccount _ _
    · exact .refl _
  · exact keepsCodeOrigin_creditEther h2

/-- The deletions at the end of a transaction keep the origin of the code hashes.

From Glamsterdam, a deletion clears the code of an account and keeps its balance. -/
private theorem keepsCodeOrigin_deleteAccounts {state state' : TransactionState}
    {output : Transactions.CallOutput}
    (h : Transactions.deleteAccounts fork state output = .ok state') :
    KeepsCodeOrigin state state' := by
  refine ⟨Transactions.blockState_deleteAccounts h, ?_, fun address => ?_⟩
  · rw [Transactions.codeWrites_deleteAccounts h]
    exact fun _ hmem => hmem
  · unfold TransactionState.getAccount
    rw [Transactions.getAccountOptional_deleteAccounts h address]
    split <;> split <;> first | exact .inl rfl | exact .inr (.inr rfl)

/-- A run of a transaction keeps the origin of the code hashes of its block. -/
private theorem keepsCodeOrigin_runTransaction
    -- A lawful gas meter of type `Meter`.
    {Meter : Type} [GasMeter Meter]
    [LawfulGasMeter Meter]
    -- The environment, the block state, the checked transaction, the precompiles and lifted rules.
    {env : BlockEnvironment fork} {block : BlockState}
    {included : Transactions.Included} {tx : Transaction}
    {precompiles : Address → Option Address} {lifted : Transactions.LiftedRules}
    {output : Transactions.TransactionOutput}
    -- The transaction runs on `block` and gives `output`.
    (h : Transactions.runTransaction Meter env block included tx precompiles lifted =
      .ok output) :
    -- The final state keeps the origin of the code hashes of `block`.
    KeepsCodeOrigin (TransactionState.ofBlock block) output.state := by
  rw [Transactions.runTransaction_unfold] at h
  obtain ⟨target, -, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨bought, hBought, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨message, -, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨out, hOutput, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨⟨settled, used⟩, hSettle, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨deleted, hDeleted, h⟩ := Base.bind_ok_iff.mp h
  cases h
  exact (keepsCodeOrigin_buyGas (Base.mapError_ok_iff.mp hBought)).trans
    ((keepsCodeOrigin_processMessageCall hOutput).trans
      ((keepsCodeOrigin_settleGas (Base.mapError_ok_iff.mp hSettle)).trans
        (keepsCodeOrigin_deleteAccounts (Base.mapError_ok_iff.mp hDeleted))))

/-- A transaction keeps the origin of the code hashes of its block and the rules of its codes.

The type of the transaction must exist at the fork. -/
private theorem keeps_processTransaction {env : BlockEnvironment fork} {block : BlockState}
    {included : Transactions.Included} {tx : Transaction}
    {output : Transactions.TransactionOutput} (hfork : tx.type.since ≤ fork)
    (h : Transactions.processTransaction env block included tx = .ok output) :
    Keeps fork (TransactionState.ofBlock block) output.state := by
  refine ⟨?_, fun codeHash code hc =>
    .inr (Transactions.codeRules_processTransaction hfork h codeHash code hc)⟩
  rw [Transactions.processTransaction_unfold] at h
  split at h
  · exact keepsCodeOrigin_runTransaction h
  · exact keepsCodeOrigin_runTransaction h

/-- A system call keeps the origin of the code hashes of its block and the rules of its codes. -/
private theorem keeps_systemCall {env : BlockEnvironment fork} {block : BlockState}
    {target : Address} {data : ByteArray} {out : SystemCallOutput}
    (h : systemCall env block target data = .ok out) :
    Keeps fork (TransactionState.ofBlock block) out.postState := by
  simp only [systemCall_unfold] at h
  split at h <;>
  · obtain ⟨call, hcall, h⟩ := Base.bind_ok_iff.mp h
    cases h
    exact keeps_processMessageCall (.inl rfl) hcall

/-! ## The block state -/

/-- What a block state keeps of the codes, from the state `pre` before the block.

Each code that it wrote meets the rules of the fork, or is a delegation indicator from Pectra.

Each account has no code, a written code, or the code hash it had in `pre`. -/
private def Carried (pre : State) (fork : Fork) (block : BlockState) : Prop :=
  (∀ (codeHash : Hash32) (code : ByteArray), block.codeWrites[codeHash]? = some code →
    TxCodeRules fork code) ∧
    ∀ address, ((TransactionState.ofBlock block).getAccount address).codeHash = EMPTY_CODE_HASH ∨
      ((TransactionState.ofBlock block).getAccount address).codeHash ∈ block.codeWrites ∨
      ((TransactionState.ofBlock block).getAccount address).codeHash =
        ((pre.getAccountOptional address).getD EMPTY_ACCOUNT).codeHash

/-- The block state before any write carries the codes. -/
private theorem carried_start (pre : State) : Carried pre fork ⟨pre, ∅, ∅, ∅, ∅⟩ := by
  refine ⟨fun _ _ h => by simp at h, fun address => .inr (.inr ?_)⟩
  simp [TransactionState.getAccount, TransactionState.getAccountOptional,
    TransactionState.ofBlock]

/-- The block that a transaction joins reads each written code from the transaction first. -/
private theorem codeWrites_incorporateTxIntoBlock (tx : TransactionState) (codeHash : Hash32) :
    tx.incorporateTxIntoBlock.blockState.codeWrites[codeHash]? =
      tx.codeWrites[codeHash]?.or tx.blockState.codeWrites[codeHash]? := by
  simp only [TransactionState.incorporateTxIntoBlock, TransactionState.ofBlock]
  rw [State.getElem?_foldl_of_step (F := fun _ code _ => some code)]
  · cases tx.codeWrites[codeHash]? <;> rfl
  · intro acc k v k'
    by_cases hk : k = k' <;> simp_all [Std.ExtTreeMap.getElem?_insert]

/-- A transaction state that keeps the origin and the rules carries the codes once it joins. -/
private theorem Carried.incorporate {pre : State} {block : BlockState} {tx : TransactionState}
    (carried : Carried pre fork block) (keeps : Keeps fork (.ofBlock block) tx) :
    Carried pre fork tx.incorporateTxIntoBlock.blockState := by
  have hblockState : tx.blockState = block := keeps.1.1
  have hw : ∀ codeHash, tx.incorporateTxIntoBlock.blockState.codeWrites[codeHash]? =
      tx.codeWrites[codeHash]?.or block.codeWrites[codeHash]? := fun codeHash => by
    rw [codeWrites_incorporateTxIntoBlock, hblockState]
  -- A code written in the transaction or in the block is written in the block after.
  have mem : ∀ codeHash, codeHash ∈ tx.codeWrites ∨ codeHash ∈ block.codeWrites →
      codeHash ∈ tx.incorporateTxIntoBlock.blockState.codeWrites := by
    intro codeHash hh
    rw [Std.ExtTreeMap.mem_iff_isSome_getElem?, hw]
    rcases hh with hh | hh <;> rw [Std.ExtTreeMap.mem_iff_isSome_getElem?] at hh
    · obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp hh
      rw [hc]
      rfl
    · cases tx.codeWrites[codeHash]?
      · exact hh
      · rfl
  refine ⟨fun codeHash code hc => ?_, fun address => ?_⟩
  · rw [hw] at hc
    cases htx : tx.codeWrites[codeHash]? with
    | some written =>
      rw [htx, Option.some_or] at hc
      cases hc
      rcases keeps.2 codeHash _ htx with hb | hr
      · simp [TransactionState.ofBlock] at hb
      · exact hr
    | none =>
      rw [htx] at hc
      exact carried.1 codeHash code hc
  · rw [TransactionState.getAccount_ofBlock_incorporateTxIntoBlock]
    rcases keeps.1.2.2 address with he | hw' | heq
    · exact .inl he
    · exact .inr (.inl (mem _ (.inl hw')))
    · rw [heq]
      rcases carried.2 address with he | hb | hpre
      · exact .inl he
      · exact .inr (.inl (mem _ (.inr hb)))
      · exact .inr (.inr hpre)

/-- The steps of a block body carry the codes.

A step relates a transaction state to one that keeps the origin and the rules of its codes. -/
private theorem bodyInvariant_carried (pre : State) :
    BodyInvariant fork (fun b => Carried pre fork b.blockState) (Keeps fork) where
  refl tx := ⟨.refl tx, .refl tx⟩
  trans hab hbc := ⟨hab.1.trans hbc.1, hab.2.trans hbc.2⟩
  -- A move of ether changes only balances, and writes no code.
  move step := ⟨.moveEther step, .of_codeWrites (codeWrites_moveEther step)⟩
  -- A creation of ether changes only one balance, and writes no code.
  create := keeps_createEther
  reset _ carried := carried
  index _ _ carried := carried
  incorporate := Carried.incorporate
  join carried keeps h := by
    obtain ⟨_, -, rfl⟩ := BodyState.joinCall_eq_ok h
    exact carried.incorporate keeps
  system := keeps_systemCall
  transaction hcheck := keeps_processTransaction (Transactions.checkInclusion_type_since_le hcheck)

/-! ## The block -/

/-- Each code that a block changes meets the rules of its fork. -/
theorem stateTransition_codeRules
    -- The chain, the fork, the block, the seal flag and the post state.
    {chain : BlockChain} {fork : Fork}
    {block : Block fork Transaction} {checkSeal : Bool} {post : State}
    -- The block passes the transition.
    (h : stateTransition chain block checkSeal = .ok post)
    -- An address and an account.
    {address : Address} {account : Account}
    -- After the block, the address holds `account`.
    (hpost : post.getAccountOptional address = some account)
    -- The account is new, or its code hash differs from the one before the block.
    (changed : ∀ before, chain.state.getAccountOptional address = some before →
      before.codeHash ≠ account.codeHash)
    -- The code of `account` after the block is `code`.
    {code : ByteArray} (hcode : post.getCode account.codeHash = .ok code) :
    -- That code meets the rules of a deployed code, or from Pectra is a delegation indicator.
    TxCodeRules fork code := by
  obtain ⟨run, rfl⟩ := stateTransition_steps h
  obtain ⟨_, -, hbody, -⟩ := runBody_eq_ok.mp run.bodyOk
  -- The state after the block is the state that the output of its body gives.
  dsimp only [StateTransitionRun.result, BodyResult.postState] at hpost hcode
  have carried : Carried chain.state fork run.body.output.block :=
    (bodyInvariant_carried chain.state).applyBody (carried_start chain.state) hbody
  rw [State.BlockState.getAccountOptional_applyChanges] at hpost
  rw [State.BlockState.getCode_applyChanges] at hcode
  have hacc : (TransactionState.ofBlock run.body.output.block).getAccount address = account := by
    simp [TransactionState.getAccount, hpost]
  -- The empty code meets the rules: it has no byte.
  have empty : account.codeHash = EMPTY_CODE_HASH → TxCodeRules fork code := by
    intro he
    simp only [TransactionState.getCode, he, ↓reduceIte, Except.ok.injEq] at hcode
    subst hcode
    exact .inl ⟨fun _ _ => by simp, fun _ => by simp⟩
  rcases carried.2 address with he | hw | hpre <;> rw [hacc] at *
  · exact empty he
  · by_cases he : account.codeHash = EMPTY_CODE_HASH
    · exact empty he
    -- A code that the block wrote is read first.
    obtain ⟨written, hwritten⟩ := Option.isSome_iff_exists.mp
      (Std.ExtTreeMap.mem_iff_isSome_getElem?.mp hw)
    simp only [TransactionState.getCode, he, ↓reduceIte, TransactionState.ofBlock,
      Std.ExtTreeMap.getElem?_empty, hwritten, Except.ok.injEq] at hcode
    subst hcode
    exact carried.1 _ _ hwritten
  · -- The code hash before the block is excluded, so the account is new with no code.
    cases hbefore : chain.state.getAccountOptional address with
    | none =>
      rw [hbefore] at hpre
      exact empty hpre
    | some before =>
      rw [hbefore] at hpre
      exact absurd hpre.symm (changed before hbefore)

end EthLib.Execution.Blocks
