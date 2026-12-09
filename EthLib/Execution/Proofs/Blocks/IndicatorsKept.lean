module

public import EthLib.Execution.Proofs.Blocks.AccessListRebuild
public import EthLib.Execution.Proofs.Transactions.IndicatorsKept

/-!
# Proofs: a block keeps each account at an indicator of EIP-7851

From Cancun, a block keeps each account that holds an indicator of EIP-7851.

Its system calls are messages, and its withdrawals change only balances.

Each transaction and each frame transaction keeps the indicators.

Before each transaction, each code under the hash of an indicator must be an indicator.

Then an account that holds an indicator before the block has its key disabled after it.

That needs each code under the hash of an indicator to be an indicator after the block too.

SETSELFDELEGATE may change the delegate of such an account, never its marker.

[EIP-7851][eip7851] makes a disabled key final.

[eip7851]: https://github.com/ethereum/EIPs/blob/2531ce094ea203db1999382143aa12b081b524e1/EIPS/eip-7851.md#specification
-/

@[expose] public section

namespace EthLib.Execution.Blocks

open EthLib.Base
open EthLib.Execution.Evm
open EthLib.Execution.State (Account BlockState State StateError TransactionState)
open EthLib.Execution.Transactions (AuthorizationsApart EcdsaDisabled IndicatorsNotEmpty
  IndicatorsStored Transaction holdsIndicator_modifyState holdsIndicator_of_eq
  keepsIndicators_ofFrame)

variable {fork : Fork}

/-! ## Steps outside the messages -/

/-- A state that joins its block keeps each indicator. -/
private theorem holdsIndicator_incorporate {tx : TransactionState} {address : Address}
    (holds : HoldsIndicator tx address) :
    HoldsIndicator (.ofBlock tx.incorporateTxIntoBlock.parent) address :=
  holdsIndicator_of_eq (by rw [TransactionState.getAccount_ofBlock_incorporateTxIntoBlock])
    (TransactionState.getCode_incorporateTxIntoBlock tx) holds

/-- A state that joins a body keeps each indicator. -/
private theorem holdsIndicator_join {body body' : BodyState} {tx : TransactionState}
    {address : Address} (hj : body.join tx = .ok body') (holds : HoldsIndicator tx address) :
    HoldsIndicator (.ofBlock body'.block) address := by
  unfold BodyState.join at hj
  obtain ⟨builder, -, hj⟩ := bind_ok_iff.mp hj
  cases hj
  exact holdsIndicator_incorporate holds

/-! ## The system calls -/

/-- A call with no authorization keeps each indicator.

Its state must have no pending code hash. -/
private theorem holdsIndicator_processMessageCall {Meter : Type} [GasMeter Meter]
    [LawfulGasMeter Meter] (nonempty : IndicatorsNotEmpty) {chainId : Nat}
    {message : Message fork} {state : TransactionState} {substate : Substate}
    {paid : Std.ExtTreeSet Address} {output : Transactions.CallOutput}
    (h : Transactions.processMessageCall (Meter := Meter) chainId message state substate []
      paid = .ok output) (call : message.target ≠ none)
    (hpending : state.pendingCode = ∅) {address : Address} (holds : HoldsIndicator state address) :
    HoldsIndicator output.state address := by
  rw [Transactions.processMessageCall_unfold] at h
  split at h
  · split at h
    · cases h
    -- A halt before the first frame only records reads.
    · cases h
      exact holds
  rename_i first hfirst
  have valid1 : Transactions.PendingCodesValid first.state :=
    Transactions.pendingCodesValid_of_pendingCode_eq_empty
      ((Transactions.pendingCode_prepareFirstFrame hfirst).trans hpending)
  cases htgt : message.target with
  | none => exact absurd htgt call
  | some target =>
    rw [htgt] at h
    -- With no authorization, the first frame only records reads.
    have keeps : KeepsIndicators state first.state := by
      obtain ⟨done, hdone, s1, _, code, hs1, -, -, hframe⟩ :=
        Transactions.prepareFirstFrame_call_eq_ok htgt hfirst
      cases hdone
      have h1 : KeepsIndicators state s1 := by
        rw [hs1]
        split
        · exact fun a ha => ha
        · exact .refl _
      rcases hframe with ⟨-, rfl⟩ | ⟨delegate, _, _, -, -, -, rfl⟩
      · exact fun a ha => h1 a ha
      · exact fun a ha => h1 a ha
    obtain ⟨⟨evm, _⟩, hrun, h⟩ := bind_ok_iff.mp h
    cases h
    exact keepsIndicators_ofFrame (keepsIndicators_processMessage nonempty hrun)
      (pendingCodesValid_processMessage hrun valid1) address (keeps address holds)

/-- A system call keeps each indicator. -/
private theorem holdsIndicator_systemCall (nonempty : IndicatorsNotEmpty)
    {env : BlockEnvironment fork} {block : BlockState} {target : Address} {data : ByteArray}
    {out : SystemCallOutput} (h : systemCall env block target data = .ok out)
    {address : Address} (holds : HoldsIndicator (.ofBlock block) address) :
    HoldsIndicator out.state address := by
  rw [systemCall_unfold] at h
  dsimp only at h
  split at h <;>
  · obtain ⟨call, hcall, h⟩ := bind_ok_iff.mp h
    cases h
    exact holdsIndicator_processMessageCall nonempty hcall (by simp [systemMessage]) rfl holds

/-- Before each transaction of the block, each code under the hash of an indicator is one.

No authorization of the transaction stores a code under the hash of an indicator.

Both are assumptions on Keccak-256: they fail only for an explicit collision. -/
def IndicatorsStoredIn (chain : BlockChain) (block : Block fork Transaction) : Prop :=
  ∀ hashes, recentHashes chain.recent = .ok hashes →
    TransactionsMeet (blockEnvironment chain.config hashes block.header chain.parentFork) block
      ⟨chain.state, ∅, ∅, ∅, ∅⟩ fun before tx =>
        IndicatorsStored (.ofBlock before) ∧ AuthorizationsApart tx.authorizations

/-- From Cancun, the body of a block keeps each account that holds an indicator of EIP-7851.

Before each transaction, each code under the hash of an indicator must be an indicator.

No authorization may store a code under such a hash.

No indicator may have the hash of the empty code. -/
theorem applyBody_holdsIndicator (hfork : .dencun ≤ fork) {config : ChainConfig}
    {env : BlockEnvironment fork} {block : Block fork Transaction} {start : BlockState}
    {output : BlockOutput fork} (h : applyBody config env block start = .ok output)
    (nonempty : IndicatorsNotEmpty)
    (stored : TransactionsMeet env block start fun before tx =>
      IndicatorsStored (.ofBlock before) ∧ AuthorizationsApart tx.authorizations)
    {address : Address} (holds : HoldsIndicator (.ofBlock start) address) :
    HoldsIndicator (.ofBlock output.block) address := by
  have hParis : Fork.paris ≤ fork := Nat.le_trans (by decide) hfork
  let P : BlockState → Prop := fun b => HoldsIndicator (.ofBlock b) address
  obtain ⟨state, body, txs, withdrawn, requested, hState, hBody, hTxs, hW, hNotW, hRequests,
    hRewards, -⟩ := applyBody_eq_ok h
  -- From Paris, there is no DAO transfer.
  rw [daoTransfer_of_paris_le hParis] at hState
  cases hState
  -- The system calls at the start.
  have h₁ : P body.block := by
    obtain ⟨bumped, mid, hBump, hFirst, hNoFirst, hSecond, hNoSecond⟩ :=
      startSystemCalls_eq_ok hBody
    -- The nonces of EIP-8253 keep every code hash and every code.
    have hbumped : P bumped.block := by
      rcases bumpBody_eq_ok hBump with rfl | ⟨tx, htx, hJoin⟩
      · exact holds
      · exact holdsIndicator_join hJoin (bumpNonces_induction
          (P := fun tx => HoldsIndicator tx address) holds
          (fun _ _ _ hp hm => holdsIndicator_modifyState hm (fun _ _ hf => by cases hf; rfl) hp)
          htx)
    have hmid : P mid.block := by
      obtain ⟨out, hOut, hJoin⟩ := hFirst hfork
      exact holdsIndicator_join hJoin (holdsIndicator_systemCall nonempty hOut hbumped)
    by_cases hPectra : .pectra ≤ fork
    · obtain ⟨out, hOut, hJoin⟩ := hSecond hPectra
      exact holdsIndicator_join hJoin (holdsIndicator_systemCall nonempty hOut hmid)
    · rw [hNoSecond hPectra]
      exact hmid
  -- The transactions, each from the block state that the hypothesis names.
  have h₂ : P txs.body.block := by
    rw [applyTransactions_unfold] at hTxs
    refine foldlM_ok_invariant_of_visits (fun before : BodyOutput fork => P before.body.block)
      (fun before item after visits hb hstep => ?_) h₁ hTxs
    obtain ⟨tx, index⟩ := item
    obtain ⟨hstored, hapart⟩ := stored body hBody before (tx, index) visits
    rcases applyBodyTransaction_cases hstep with ⟨-, hstep⟩ | ⟨frame, rfl, -, hstep⟩
    · obtain ⟨included, out, -, hRun, -, -, hJoin⟩ := applyTransaction_eq_ok hstep
      exact holdsIndicator_join hJoin
        (Transactions.processTransaction_holdsIndicator hfork hRun hstored hapart hb)
    · obtain ⟨included, out, hi, ho, hJoin, -⟩ := applyFrameTransaction_eq_ok hstep
      exact holdsIndicator_join hJoin
        (Transactions.processFrameTransaction_holdsIndicator hb nonempty hi ho)
  -- The withdrawals change only balances.
  have h₃ : P withdrawn.block := by
    by_cases hShapella : .shapella ≤ fork
    · obtain ⟨tx, hTx, hJoin⟩ := hW hShapella
      refine holdsIndicator_join hJoin (foldlM_ok_rel
        (fun a b => HoldsIndicator a address → HoldsIndicator b address) (fun _ h => h)
        (fun hab hbc h => hbc (hab h))
        (fun _ _ _ hstep h => holdsIndicator_modifyState hstep
          (fun _ _ hc => by rw [Account.credit_frame hc]) h) hTx h₂)
    · rw [hNotW hShapella]
      exact h₂
  -- The requests are system calls.
  have h₄ : P requested.block := by
    obtain ⟨hNoPectra, hPectra⟩ := blockRequests_eq_ok hRequests
    by_cases hp : .pectra ≤ fork
    · obtain ⟨_, read, -, hRead, hResult⟩ := hPectra hp
      obtain ⟨rfl, -⟩ := Prod.mk.inj hResult
      refine foldlM_ok_invariant_of_visits (fun s : BodyState × List ByteArray => P s.1.block)
        (fun s contract s' _ hs hstep => ?_) h₃ hRead
      obtain ⟨out, hOut, hJoin, -⟩ := readRequest_eq_ok hstep
      exact holdsIndicator_join hJoin
        (holdsIndicator_systemCall nonempty (checkedSystemCall_ok hOut).2.1 hs)
    · obtain ⟨rfl, -⟩ := Prod.mk.inj (hNoPectra hp)
      exact h₃
  -- From Paris, the rewards write nothing.
  simp only [payRewards_of_paris_le hParis] at hRewards
  obtain ⟨tx, htx, hblock⟩ := onBlock_eq_ok hRewards
  cases htx
  rw [hblock]
  exact holdsIndicator_incorporate h₄

/-- From Cancun, a block keeps each account that holds an indicator of EIP-7851.

Before each transaction, each code under the hash of an indicator must be an indicator.

No authorization may store a code under such a hash.

No indicator may have the hash of the empty code. -/
theorem stateTransition_holdsIndicator (hfork : .dencun ≤ fork) {chain : BlockChain}
    {block : Block fork Transaction} {checkSeal : Bool} {post : State}
    (h : stateTransition chain block checkSeal = .ok post) (nonempty : IndicatorsNotEmpty)
    (stored : IndicatorsStoredIn chain block) {address : Address}
    (holds : HoldsIndicator (.ofBlock ⟨chain.state, ∅, ∅, ∅, ∅⟩) address) :
    HoldsIndicator (.ofBlock ⟨post, ∅, ∅, ∅, ∅⟩) address := by
  obtain ⟨-, -, hashes, output, _, hhashes, hbody, -, -, rfl⟩ := stateTransition_eq_ok h
  obtain ⟨delegate, hhash, code, hcode⟩ :=
    applyBody_holdsIndicator hfork hbody nonempty (stored hashes hhashes) holds
  refine ⟨delegate, ?_, code, ?_⟩
  · rw [State.BlockState.getAccount_applyChanges output.block address]
    exact hhash
  · have e : (TransactionState.ofBlock ⟨output.block.applyChanges, ∅, ∅, ∅, ∅⟩).getCode
        (Cryptography.Hash.Keccak.keccak256 (ecdsaDisabledIndicator delegate)) =
          output.block.applyChanges.getCode
            (Cryptography.Hash.Keccak.keccak256 (ecdsaDisabledIndicator delegate)) := by
      simp only [TransactionState.getCode, TransactionState.ofBlock]
      split
      · rename_i empty
        simp [State.getCode, empty]
      · rfl
    rw [e]
    exact (State.BlockState.getCode_applyChanges _ _).trans hcode

/-- From Cancun, an account that holds an indicator before a block has its key disabled after it.

The account must hold an indicator before the block.

After the block, each code under the hash of an indicator must be an indicator. -/
theorem stateTransition_ecdsaDisabled (hfork : .dencun ≤ fork) {chain : BlockChain}
    {block : Block fork Transaction} {checkSeal : Bool} {post : State}
    (h : stateTransition chain block checkSeal = .ok post) (nonempty : IndicatorsNotEmpty)
    (stored : IndicatorsStoredIn chain block)
    (storedAfter : IndicatorsStored (.ofBlock ⟨post, ∅, ∅, ∅, ∅⟩)) {address : Address}
    (holds : HoldsIndicator (.ofBlock ⟨chain.state, ∅, ∅, ∅, ∅⟩) address) :
    EcdsaDisabled (.ofBlock ⟨post, ∅, ∅, ∅, ∅⟩) address :=
  .of_holdsIndicator (stateTransition_holdsIndicator hfork h nonempty stored holds) storedAfter

end EthLib.Execution.Blocks
