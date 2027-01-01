module

public import EthLib.Execution.Proofs.Blocks.Transition
public import Mathlib.Data.Finset.Card
import EthLib.Execution.Proofs.Transactions.StateGasUsed
import EthLib.Execution.Proofs.Transactions.StorageAt

/-!
# Glamsterdam state gas bound on new storage slots

In an accepted Glamsterdam block, state gas bounds how often transactions make a zero slot nonzero.

Each such slot costs the state gas of a new slot ([EIP-8037, Parameter changes][eip8037]).

[eip8037]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-8037.md#parameter-changes
-/

@[expose] public section

namespace EthLib.Execution.Blocks

open EthLib.Base EthLib.Execution.Evm EthLib.Execution.State
open EthLib.Execution.Transactions
open EthLib.Execution.State.TransactionState
open EthLib.Execution.Evm.GasCosts (STORAGE_SET_STATE_GAS)

/-- A message keeps or wipes the storage of each address that it leaves without nonce or code. -/
private theorem keptOrWiped_processMessage_of_not_hasNonceOrCode (n : Nat) :
    -- An address without nonce or code cannot have gained a nonzero word.
    let plain (s t : TransactionState) := ∀ a, ¬HasNonceOrCode t a → KeptOrWiped a s t
    -- A call whose code is not empty runs at an account with nonce or code.
    (∀ (m : Message .glamsterdam) s u (g : StateGasMeter) h, m.gas = n → ∀ e,
      processMessage .glamsterdam m s u g h = .ok e → KeepsNonceOrCodeCall m s u g e.val ∧
        ((m.code.size ≠ 0 → HasNonceOrCode s m.currentTarget) → plain s e.val.state)) ∧
    -- A creation below the nonce limit supplies a nonce before running its init code.
    (∀ (m : Message .glamsterdam) s u (g : StateGasMeter) h, m.gas = n → ∀ e,
      processCreateMessage .glamsterdam m s u g h = .ok e →
        (s.getAccount m.currentTarget).nonce ≠ MAX_NONCE →
        KeepsNonceOrCodeCreate m s u g e.val ∧ plain s e.val.state) := by
  intro plain
  let F (a b : Evm .glamsterdam StateGasMeter) :=
    KeepsNonceOrCodeFrame a b ∧ (CodeAtNonceOrCode a → plain a.state b.state)
  have T := stepRules_keepsNonceOrCodeFrame (fork := .glamsterdam) (Meter := StateGasMeter)
  have static : ∀ {a b}, StaticStep a b → F a b := fun h =>
    ⟨T.static h, fun _ _ _ => .of_sameOutside h.state List.not_mem_nil⟩
  refine processMessage_rel_guarded_byKind (R := F) (Inv := fun _ => True)
    (Mcall := fun m s u g e => KeepsNonceOrCodeCall m s u g e ∧
      ((m.code.size ≠ 0 → HasNonceOrCode s m.currentTarget) → plain s e.state))
    (Mcreate := fun m s u g e => KeepsNonceOrCodeCreate m s u g e ∧ plain s e.state)
    (fun e => static (.refl e)) ?_ (fun _ _ => trivial)
    (fun e err _ => static (staticStep_exceptionalHalt e err)) ?_
    (fun _ _ => static (.of_sameContext ⟨rfl, rfl, rfl, rfl⟩))
    (fun h _ => static (staticStep_runPrecompile h)) ?_ ?_ n
  · intro a b c ab bc
    refine ⟨T.trans ab.1 bc.1, fun ha x hx =>
      (ab.2 ha x (hx ∘ bc.1.1.1.2 x)).trans (bc.2 ?_ x hx)⟩
    intro hs
    rw [ab.1.2.1]
    exact ab.1.1.1.2 _ (ha (ab.1.2.2 ▸ hs))
  · intro e result _ hs
    have hk := keepsNonceOrCodeFrame_step hs
    have away := fun x => (stepRules_keptOrWiped x).step hs
    cases result with
    | next after =>
      refine ⟨hk, fun hc x hx => ?_⟩
      by_cases hz : e.code.size = 0
      · rw [step_of_size_le (by omega)] at hs
        cases hs
        exact .refl _ _
      exact (away x).2 fun he => hx (hk.1.1.2 x (he ▸ hc hz))
    | child caller m resume =>
      have kept {b : Evm .glamsterdam StateGasMeter} (k : KeepsNonceOrCodeFrame e b)
          (hc : CodeAtNonceOrCode e) (x : Address) (hx : ¬HasNonceOrCode b.state x) :
          KeptOrWiped x e.state caller.state :=
        (away x).1.2 fun he => hx (k.1.1.2 x (he ▸ hc (code_size_ne_zero_of_step_child hs)))
      refine ⟨⟨hk.1, kept hk.1⟩, ?_⟩
      intro child after resumed sub
      have keep : ChildRelByKind KeepsNonceOrCodeCall KeepsNonceOrCodeCreate caller m child :=
        sub.mono (fun _ _ _ _ _ h => h.1) (fun _ _ _ _ _ h => h.1)
      have next := hk.2 child after resumed keep
      refine ⟨next, fun hc x hx => ?_⟩
      have before := kept next hc x hx
      let W := fun (_ : Message .glamsterdam) s (_ : Substate) (_ : StateGasMeter)
        (b : Evm .glamsterdam StateGasMeter) => plain s b.state
      have childKeeps : ChildRelByKind W W caller m child :=
        childRelByKind_of_step hc hs hk.1.1.1 (sub.mono (fun _ _ _ _ _ h => h.2)
          (fun _ _ _ _ _ h _ => h.2))
      rw [childRelByKind_self] at childKeeps
      rw [(sameContext_of_step_eq_child hs resumed).state, state_incorporateChild] at hx ⊢
      exact before.trans (childKeeps x hx)
  · intro m s entry u v g e he run
    have frame := run trivial
    refine ⟨keepsNonceOrCodeCall_rollbackOnError he frame.1, fun hc x hx => ?_⟩
    rcases rollbackOnError_cases s e with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h] at hx ⊢
    · exact .of_eq (getStorage_restoreTxState (frame.1.1.2.trans (blockState_entered he)) x)
    exact (keptOrWiped_entered he).trans
      (frame.2 (fun hz => (keepsNonceOrCode_entered he).2 _ (hc hz)) x hx)
  · intro m s p u g e after guard hp call hd
    refine ⟨keepsNonceOrCodeCreate_depositCode (by decide) guard hp call.1 hd, fun x hx => ?_⟩
    have hn := nonce_prepareCreation (by decide) guard hp
    have init := fun h => (keptOrWiped_prepareCreation (address := x) hp).trans
      (call.2 (fun _ => .inl hn) x h)
    have pos : 1 ≤ (e.state.getAccount e.message.currentTarget).nonce := by
      rw [call.1.2]
      exact UInt64.le_trans hn (call.1.1.1.1 _)
    rcases (depositCode_cases hd).2.2 with h | h | h
    · rw [h]
      exact .of_eq (getStorage_restoreTxState (call.1.1.2.trans (blockState_prepareCreation hp)) x)
    · rw [h] at hx ⊢
      exact init hx
    · exact (init (hx ∘ (keepsNonceOrCode_setCode pos h).2 x)).trans (keptOrWiped_setCode h)

/-- A transaction message pays for each fresh slot at an account with nonce or code.

It keeps or wipes the storage of every account left without nonce or code. -/
private theorem processMessageCall_newStorageSlots {m : Message .glamsterdam}
    {state : TransactionState} {sub : Substate} {auths : List Authorization}
    {paid : Std.ExtTreeSet Address} {out : CallOutput} {id : Nat}
    -- No slot is fresh yet, and a call runs at its recipient.
    (empty : state.freshSlots = ∅) (target : ∀ t, m.target = some t → t = m.currentTarget)
    -- The message returns an output, possibly a halt.
    (h : processMessageCall (Meter := StateGasMeter) id m state sub auths paid = .ok out) :
    -- The block state under the transaction stays the same.
    out.state.blockState = state.blockState ∧
      -- An account left without nonce or code keeps all its storage or reads 0 at every key.
      (∀ a, ¬HasNonceOrCode out.state a → KeptOrWiped a state out.state) ∧
      -- Each fresh slot at an account with nonce or code costs the state gas of a new slot.
      STORAGE_SET_STATE_GAS * (nonceOrCodeFreshSlots out.state).card ≤ out.stateGasUsed.toNat := by
  have pay := processMessageCall_nonceOrCodeFreshSlots_le (by decide) empty target h
  suffices out.state.blockState = state.blockState ∧
      ∀ a, ¬HasNonceOrCode out.state a → KeptOrWiped a state out.state from
    ⟨this.1, this.2, by omega⟩
  rcases hfirst : prepareFirstFrame (Meter := StateGasMeter) id m state sub auths paid with
    ⟨e, read⟩ | first <;> rw [processMessageCall_unfold, hfirst] at h <;> dsimp only at h
  · split at h <;> cases h
    exact ⟨rfl, fun _ _ => .inl rfl⟩
  have parent := rel_prepareFirstFrame (R := fun s t => t.blockState = s.blockState)
    (fun _ => rfl) (fun h k => k.trans h) (fun _ _ => rfl)
    (fun h => blockState_modifyState h) (fun h => blockState_setCode h) hfirst
  obtain ⟨calls, creates⟩ := keptOrWiped_processMessage_of_not_hasNonceOrCode first.message.gas
  cases ht : m.target <;> rw [ht] at h <;> dsimp only at h <;>
    obtain ⟨⟨e, held⟩, hr, h⟩ := bind_ok_iff.mp h <;> cases h <;> rw [state_ofFrame]
  · obtain ⟨hk, hw⟩ := creates _ _ _ _ _ rfl _ hr (by
      rw [prepareFirstFrame_create_nonce ht hfirst]
      decide)
    exact ⟨hk.2.trans parent, fun a ha => (keptOrWiped_prepareFirstFrame hfirst).trans (hw a ha)⟩
  · rename_i t
    have code : first.message.code.size ≠ 0 →
        HasNonceOrCode first.state first.message.currentTarget := by
      obtain ⟨-, current, -, call⟩ := prepareFirstFrame_slots hfirst
      rw [current, ← target t ht]
      exact call t ht
    obtain ⟨hk, hw⟩ := calls _ _ _ _ _ rfl _ hr
    exact ⟨hk.1.2.trans parent,
      fun a ha => (keptOrWiped_prepareFirstFrame hfirst).trans (hw code a ha)⟩

/-- A slot that goes from zero to nonzero is fresh and at an account with nonce or code.

A wipe reads 0 at every key, so it cannot give the nonzero value. -/
private theorem mem_nonceOrCodeFreshSlots_of_getStorage_ne_zero {tx : TransactionState}
    {b : BlockState} {a : Address} {k : Bytes32}
    (parent : tx.blockState = b) (plain : ¬HasNonceOrCode tx a → KeptOrWiped a (.ofBlock b) tx)
    (hz : (ofBlock b).getStorage a k = 0) (hn : tx.getStorage a k ≠ 0) :
    (a, k) ∈ nonceOrCodeFreshSlots tx := by
  refine mem_nonceOrCodeFreshSlots.mpr ⟨?_, ?_, hn⟩
  · by_contra h
    rcases plain h with kept | wiped <;> apply hn
    · rwa [kept]
    · exact congrFun wiped k
  · subst b
    unfold getStorageOriginal
    split
    · rfl
    · exact hz

/-- A transaction pays state gas for each slot that it takes from zero to nonzero. -/
private theorem processTransaction_newStorageSlots {env : BlockEnvironment .glamsterdam}
    {b : BlockState}
    {tx : Transaction} {out : TransactionOutput} {inc : Included}
    (h : processTransaction env b inc tx = .ok out) :
    ∃ s : Finset (Address × Bytes32), STORAGE_SET_STATE_GAS * s.card ≤ out.blockGas.state ∧
      ∀ a k, (a, k) ∈ s ↔ (ofBlock b).getStorage a k = 0 ∧ out.state.getStorage a k ≠ 0 := by
  rw [processTransaction_of_glamsterdam (by decide)] at h
  obtain ⟨t, bought, msg, output, settled, ht, hb, hm, hc, hg, hs, hd⟩ := runTransaction_eq_ok h
  have he := freshSlots_buyGas hb
  rw [freshSlots_ofBlock, Finset.subset_empty] at he
  let m := { msg with reservoir := (allocateGas .glamsterdam tx inc.intrinsicGas).reservoir }
  have target := recipient_of_transactionMessage ht hm
  obtain ⟨parent, plain, pay⟩ := processMessageCall_newStorageSlots (m := m) he target hc
  -- Settlement and deletion can erase a fresh slot but cannot supply a new nonzero value.
  let s := (nonceOrCodeFreshSlots output.state).filter fun p =>
    (ofBlock b).getStorage p.1 p.2 = 0 ∧ out.state.getStorage p.1 p.2 ≠ 0
  refine ⟨s, ?_, fun a k => ?_⟩
  · rw [hg, transactionBlockGas_state (by decide)]
    exact (Nat.mul_le_mul_left _ (Finset.card_le_card (Finset.filter_subset _ _))).trans pay
  · refine Finset.mem_filter.trans (and_iff_right_of_imp ?_)
    rintro ⟨hz, hn⟩
    refine mem_nonceOrCodeFreshSlots_of_getStorage_ne_zero (parent.trans (blockState_buyGas hb))
      (fun h => (keptOrWiped_buyGas hb).trans (plain a h)) hz ?_
    rcases (keptOrWiped_settleGas (address := a) hs).trans (keptOrWiped_deleteAccounts hd) with
      kept | wiped
    · rwa [← kept]
    · exact absurd (congrFun wiped k) hn

/-- A body step adds state gas for each slot that its transaction takes from zero to nonzero. -/
private theorem applyTransaction_newStorageSlots {env : BlockEnvironment .glamsterdam} {i : Nat}
    {tx : Transaction}
    {x y : BodyOutput .glamsterdam}
    (h : applyTransaction env i x tx = .ok y) :
    ∃ s : Finset (Address × Bytes32), x.gas.state + STORAGE_SET_STATE_GAS * s.card ≤ y.gas.state ∧
      ∀ a k, (a, k) ∈ s ↔ (ofBlock x.block).getStorage a k = 0 ∧
        (ofBlock y.block).getStorage a k ≠ 0 := by
  obtain ⟨run, rfl⟩ := applyTransaction_steps h
  obtain ⟨_, -, joined⟩ := bind_ok_iff.mp run.bodyOk
  have hj : run.result.block = run.out.state.incorporateTxIntoBlock.blockState :=
    congrArg BodyState.blockState (Except.ok.inj joined).symm
  obtain ⟨s, hp, mem⟩ := processTransaction_newStorageSlots run.outOk
  refine ⟨s, Nat.add_le_add_left hp _, fun a k => ?_⟩
  rw [hj]
  change (a, k) ∈ s ↔ _ ∧ run.out.state.incorporateTxIntoBlock.getStorage a k ≠ 0
  rw [TransactionState.getStorage_incorporateTxIntoBlock, mem]

/-- Transaction state gas pays for each pair of a transaction and a slot it makes nonzero. -/
theorem applyTransactions_newStorageSlots_le {env : BlockEnvironment .glamsterdam}
    {body : BodyState}
    {txs : List Transaction} {out : BodyOutput .glamsterdam}
    -- All transactions run in order.
    (h : applyTransactions env body txs = .ok out) :
    -- The state gas of the transactions pays the state gas of a new slot per element of `s`.
    ∃ s : Finset (Nat × Address × Bytes32), STORAGE_SET_STATE_GAS * s.card ≤ out.gas.state ∧
      -- `(i, a, k)` is in `s` exactly when transaction `i`, from 0, takes `k` of `a` from zero.
      ∀ i a k, (i, a, k) ∈ s ↔ i < txs.length ∧ ∃ x y,
        -- The first `i` transactions give the body output `x`.
        applyTransactions env body (txs.take i) = .ok x ∧
        -- The first `i + 1` transactions give the body output `y`.
        applyTransactions env body (txs.take (i + 1)) = .ok y ∧
        -- Slot `k` of `a` reads 0 before transaction `i`.
        (TransactionState.ofBlock x.block).getStorage a k = 0 ∧
        -- It reads nonzero after transaction `i`.
        (TransactionState.ofBlock y.block).getStorage a k ≠ 0 := by
  induction txs using List.reverseRecOn generalizing out with
  | nil =>
    rw [applyTransactions_unfold, List.zipIdx_nil, List.foldlM_nil] at h
    cases h
    exact ⟨∅, by simp, by simp⟩
  | append_singleton xs t ih =>
    obtain ⟨mid, hm, hstep⟩ := bind_ok_iff.mp (applyTransactions_append ▸ h)
    obtain ⟨s, hs, ms⟩ := ih hm
    obtain ⟨fresh, hf, mf⟩ := applyTransaction_newStorageSlots hstep
    -- Tag the last step so that recreating a cleared slot counts again.
    let last := fresh.image (Prod.mk xs.length)
    refine ⟨s ∪ last, ?_, fun i a k => ?_⟩
    · have hc : (s ∪ last).card ≤ s.card + fresh.card :=
        (Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_image_le _)
      have hmul := Nat.mul_le_mul_left STORAGE_SET_STATE_GAS hc
      rw [Nat.mul_add] at hmul
      omega
    · have ml : (i, a, k) ∈ last ↔ i = xs.length ∧ (a, k) ∈ fresh := by
        simp [last, eq_comm, and_comm]
      rw [Finset.mem_union, ms, ml, List.length_append, List.length_singleton]
      rcases Nat.lt_trichotomy i xs.length with lt | eq | gt
      · rw [List.take_append_of_le_length lt.le, List.take_append_of_le_length lt]
        simp [lt, lt.ne, Nat.lt_succ_of_lt lt]
      · subst i
        have hall : (xs ++ [t]).take (xs.length + 1) = xs ++ [t] :=
          List.take_of_length_le (by simp)
        rw [hall, List.take_append_of_le_length (Nat.le_refl _), List.take_length, hm, h]
        simp [mf, eq_comm]
      · simp [Nat.not_lt.mpr gt.le, Ne.symm gt.ne, Nat.not_lt.mpr gt]

/-- The gas in a Glamsterdam header bounds how often transactions make zero slots nonzero. -/
theorem stateTransition_newStorageSlots_le {chain : BlockChain}
    {block : Block .glamsterdam Transaction}
    -- The block passes the state transition, including the check on gas used.
    {checkSeal : Bool} {post : State} (h : stateTransition chain block checkSeal = .ok post) :
    -- Begin with no changes to the state before the block.
    let start : BlockState :=
      { preState := chain.state, accountWrites := ∅, storageWrites := ∅,
        codeWrites := ∅, storageClears := ∅ }
    -- Recover the hashes, the state after the first system calls, the run output `txs` and `s`.
    ∃ (hashes : List Hash32) (started : BodyState) (txs : BodyOutput .glamsterdam)
      (s : Finset (Nat × Address × Bytes32)),
      -- The block environment is built from the header and those hashes.
      let env := blockEnvironment chain.config hashes block.header none
      -- `hashes` are the recent block hashes of the chain.
      recentHashes chain.recent = .ok hashes ∧
      -- The system calls at the start of the block give `started`, before any transaction.
      startSystemCalls env block.header.parentHash (.init start) = .ok started ∧
      -- The transactions of the block run from `started` to `txs`.
      applyTransactions env started block.transactions = .ok txs ∧
      -- `s` has at most `gasUsed / 97920` elements, 97920 being the state gas of a new slot.
      s.card ≤ block.header.gasUsed / STORAGE_SET_STATE_GAS ∧
      -- `(i, a, k)` is in `s` exactly when transaction `i`, from 0, takes `k` of `a` from zero.
      ∀ i a k, (i, a, k) ∈ s ↔ i < block.transactions.length ∧ ∃ x y,
        -- The first `i` transactions give the body output `x`.
        applyTransactions env started (block.transactions.take i) = .ok x ∧
        -- The first `i + 1` transactions give the body output `y`.
        applyTransactions env started (block.transactions.take (i + 1)) = .ok y ∧
        -- Slot `k` of `a` reads 0 before transaction `i`.
        (TransactionState.ofBlock x.block).getStorage a k = 0 ∧
        -- It reads nonzero after transaction `i`.
        (TransactionState.ofBlock y.block).getStorage a k ≠ 0 := by
  obtain ⟨run, -⟩ := stateTransition_steps h
  obtain ⟨hashes, hh, hApply, -⟩ := runBody_eq_ok.mp run.bodyOk
  obtain ⟨r, hOutput⟩ := applyBody_steps hApply
  have hstart := r.startedOk
  have htransfer := r.transferredOk
  rw [daoTransfer_of_paris_le (by decide)] at htransfer
  rw [← Except.ok.inj htransfer] at hstart
  obtain ⟨s, hb, ms⟩ := applyTransactions_newStorageSlots_le r.txsOk
  have header : r.txs.gas.state ≤ block.header.gasUsed := by
    rw [← (of_outputChecks run.outputChecksOk).1, hOutput]
    exact Nat.le_max_right r.txs.gas.execution r.txs.gas.state
  refine ⟨hashes, r.started, r.txs, s, hh, hstart, r.txsOk, ?_, ms⟩
  rw [Nat.le_div_iff_mul_le (by decide), Nat.mul_comm]
  exact hb.trans header

end EthLib.Execution.Blocks
