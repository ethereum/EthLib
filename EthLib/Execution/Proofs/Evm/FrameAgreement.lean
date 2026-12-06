module

public import EthLib.Execution.Proofs.Evm.Instructions.FrameData
public import EthLib.Execution.Proofs.State.Agreement

/-!
# Proofs: what a frame transaction reads on agreeing states

APPROVE reads the balance of the payer, the nonce of the sender and the slots of its nonce keys.

TXTRACE reads the value before the transaction of every account and slot that it wrote.

So both read the same values from two states that agree on sets which hold those reads.

[EIP-8141][eip-8141] and [EIP-8250][eip-8250] define APPROVE, and [EIP-7906][eip-7906] TXTRACE.

[eip-8141]: https://github.com/ethereum/EIPs/blob/f1bcca1b56ee91fe115d2a8d8fd731fd6ca38bb3/EIPS/eip-8141.md#approve-instruction-0xaa
[eip-8250]: https://github.com/ethereum/EIPs/blob/247fb3ff622b0f7b652bdfcb8d58d20170b51e89/EIPS/eip-8250.md#nonce-consumption
[eip-7906]: https://github.com/ethereum/EIPs/blob/25ac2920ea3a958911e380498bb7c8fbca201542/EIPS/eip-7906.md#state-difference-semantics
-/

@[expose] public section

namespace EthLib.Execution.Evm

open EthLib.Base (Address Bytes32 U256)
open EthLib.Execution.FrameTransactions
open EthLib.Execution.State (TransactionState)
open EthLib.Execution.State.TransactionState (AgreesOn)

variable {fork : Base.Fork}

/-! ## The sets that a frame transaction needs -/

/-- In a frame transaction, the sets hold what APPROVE reads of the sender and its nonce domain.

That is the sender, the slot of each nonce key, and the nonce manager when there are keys. -/
def FrameReadsIn (account : Address → Prop) (slot : Address → Bytes32 → Prop)
    (txEnv : TransactionEnvironment fork) : Prop :=
  ∀ view, txEnv.frame = some view →
    account view.env.tx.sender ∧
      (∀ key ∈ view.env.tx.nonceKeys, slot NONCE_MANAGER (nonceSlot view.env.tx.sender key)) ∧
      (view.env.tx.nonceKeys ≠ [] → account NONCE_MANAGER)

/-- Outside a frame transaction, the sets hold what APPROVE reads. -/
theorem FrameReadsIn.of_none {account : Address → Prop} {slot : Address → Bytes32 → Prop}
    {txEnv : TransactionEnvironment fork} (h : txEnv.frame = none) :
    FrameReadsIn account slot txEnv := fun _ hv => by
  rw [h] at hv
  cases hv

/-- The sets hold each account and each slot that the transaction wrote. -/
structure WritesIn (account : Address → Prop) (slot : Address → Bytes32 → Prop)
    (tx : TransactionState) : Prop where
  /-- Each written account. -/
  account : ∀ address, address ∈ tx.accountWrites → account address
  /-- Each written slot. -/
  slot : ∀ address key, (tx.storageWrites.slot address key).isSome → slot address key

/-- The frame that runs is an assertion frame of a frame transaction. -/
def AssertFrame (txEnv : TransactionEnvironment fork) : Prop :=
  ∃ view frame, txEnv.frame = some view ∧ view.frame? = some frame ∧ frame.mode = .assert

/-- Outside a frame transaction, no assertion frame runs. -/
theorem not_assertFrame_of_none {txEnv : TransactionEnvironment fork} (h : txEnv.frame = none) :
    ¬AssertFrame txEnv := fun ⟨_, _, hv, _⟩ => by
  rw [h] at hv
  cases hv

/-! ## The net change of the transaction -/

/-- The word before the transaction is the word of its block. -/
theorem preStateStorage_eq (state : TransactionState) (address : Address) (key : Bytes32) :
    preStateStorage state address key =
      (TransactionState.ofBlock state.parent).getStorage address key := by
  simp [preStateStorage, TransactionState.getStorage, TransactionState.ofBlock,
    State.StorageMap.slot]
  rfl

/-- Two agreeing states give the same net change, when the sets hold every write.

The net change compares each written account and slot with its value before the transaction. -/
theorem transactionDiff_congr {account : Address → Prop} {slot : Address → Bytes32 → Prop}
    {code : Base.Hash32 → Prop} {s1 s2 : TransactionState} (h : AgreesOn account slot code s1 s2)
    (hw : WritesIn account slot s1) (receipts : List FrameReceipt) :
    transactionDiff s2 receipts = transactionDiff s1 receipts := by
  -- Both states wrote the same accounts and slots, whose values before agree.
  have hacc : ∀ p ∈ s1.accountWrites.toList, s2.getPreStateAccount p.1 =
      s1.getPreStateAccount p.1 := fun p hp => by
    have hget := Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mp hp
    exact h.getPreStateAccount_eq (hw.account _
      (Std.ExtTreeMap.mem_iff_isSome_getElem?.mpr (by rw [hget]; rfl)))
  have hslot : ∀ p ∈ s1.storageWrites.toList, ∀ q ∈ p.2.toList,
      preStateStorage s2 p.1 q.1 = preStateStorage s1 p.1 q.1 := fun p hp q hq => by
    have hp' := Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mp hp
    have hq' := Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mp hq
    rw [preStateStorage_eq, preStateStorage_eq]
    refine h.parent.slot _ _ (hw.slot _ _ ?_)
    simp [State.StorageMap.slot, hp', hq']
  unfold transactionDiff
  rw [h.tracker.accountWrites, h.tracker.storageWrites]
  dsimp only
  have hA : ∀ p ∈ s1.accountWrites.toList,
      (p.1, s2.getPreStateAccount p.1, p.2.getD State.EMPTY_ACCOUNT) =
        (p.1, s1.getPreStateAccount p.1, p.2.getD State.EMPTY_ACCOUNT) :=
    fun p hp => by rw [hacc p hp]
  rw [List.map_congr_left hA]
  have filterMap_congr : ∀ {α β : Type} {f g : α → Option β} (l : List α),
      (∀ x ∈ l, f x = g x) → l.filterMap f = l.filterMap g := by
    intro α β f g l hfg
    induction l with
    | nil => rfl
    | cons x xs ih =>
      rw [List.filterMap_cons, List.filterMap_cons, hfg x List.mem_cons_self,
        ih fun y hy => hfg y (List.mem_cons_of_mem _ hy)]
  simp only [List.flatMap_def]
  rw [List.map_congr_left (fun p hp => filterMap_congr _ (fun q hq => by rw [hslot p hp q hq]))]

/-! ## An approval -/

section Approval

variable {account : Address → Prop} {slot : Address → Bytes32 → Prop}
  {code : Base.Hash32 → Prop} {s1 s2 : TransactionState}

/-- Two agreeing states charge the same state gas for the nonce domain.

The sets must hold the sender and the slots of its nonce keys. -/
theorem nonceStateGas_congr (h : AgreesOn account slot code s1 s2) {tx : FrameTransaction}
    (hsender : account tx.sender)
    (hslots : ∀ key ∈ tx.nonceKeys, slot NONCE_MANAGER (nonceSlot tx.sender key)) :
    nonceStateGas s2 tx = nonceStateGas s1 tx := by
  unfold nonceStateGas countFirstUses currentNonceSeq
  rw [h.isAccountAlive_eq (.inr hsender),
    List.filter_congr fun key hk => by rw [h.getStorage_eq (.inr (.inr (hslots key hk)))]]

/-- Two agreeing states consume the nonce domain alike.

The sets must hold the sender, and the nonce manager when the domain has keys. -/
theorem consumeNonceSet_agrees (h : AgreesOn account slot code s1 s2) {tx : FrameTransaction}
    (hsender : account tx.sender) (hnm : tx.nonceKeys ≠ [] → account NONCE_MANAGER) :
    Base.ExceptRel (AgreesOn account slot code) (consumeNonceSet fork s1 tx)
      (consumeNonceSet fork s2 tx) := by
  unfold consumeNonceSet
  split
  · exact h.incrementNonce fork (.inr hsender)
  · rename_i hne
    have ha : account NONCE_MANAGER := hnm fun he => hne (by rw [he]; rfl)
    dsimp only
    generalize tx.nonceKeys = keys
    induction keys generalizing s1 s2 with
    | nil => exact h
    | cons key keys ih =>
      rw [List.foldlM_cons, List.foldlM_cons]
      exact (h.setStorage (.inr ha) _ _).bind fun hab _ _ => ih hab

/-- Two outcomes of an approval that agree.

A refusal or a halt in the first is the same in the second.

An approval in the first is one in the second with agreeing states.

An abort in the first says nothing of the second. -/
def ApprovalAgrees (account : Address → Prop) (slot : Address → Bytes32 → Prop)
    (code : Base.Hash32 → Prop) : ApprovalOutcome → ApprovalOutcome → Prop
  | .refused, o2 => o2 = .refused
  | .halted, o2 => o2 = .halted
  | .aborted _, _ => True
  | .approved state pool st, o2 =>
    ∃ state', o2 = .approved state' pool st ∧ AgreesOn account slot code state state'

/-- Two agreeing states give agreeing approvals.

The sets must hold the payer, the sender and the slots of its nonce keys.

With keys, they must hold the nonce manager too. -/
theorem attemptApproval_agrees (h : AgreesOn account slot code s1 s2) {view : FrameView}
    {frame : Frame} (hframe : view.frame? = some frame)
    (htarget : account (view.env.tx.resolveTarget frame)) (hsender : account view.env.tx.sender)
    (hslots : ∀ key ∈ view.env.tx.nonceKeys,
      slot NONCE_MANAGER (nonceSlot view.env.tx.sender key))
    (hnm : view.env.tx.nonceKeys ≠ [] → account NONCE_MANAGER) (pool : Nat) (st : FrameTxState)
    (scope : Nat) :
    ApprovalAgrees account slot code (attemptApproval fork s1 view pool st scope)
      (attemptApproval fork s2 view pool st scope) := by
  have hb := h.getAccount_eq (.inr htarget)
  have hs := h.getAccount_eq (.inr hsender)
  have hg := nonceStateGas_congr h hsender hslots
  unfold attemptApproval
  simp only [Id.run, hframe, hb, hs, hg]
  -- The two approvals take the same branches, up to the consumption of the nonce domain.
  by_cases c1 : scope = 0 ∨ 4 ≤ scope ∨
      scope.testBit 0 = true ∧ (!frame.flags.approvePayment) = true ∨
      scope.testBit 1 = true ∧ (!frame.flags.approveExecution) = true
  · simp only [c1, ↓reduceIte]
    rfl
  simp only [c1, ↓reduceIte]
  split
  · rfl
  split
  · rfl
  split
  · split
    · rfl
    split
    · rfl
    cases hm1 : consumeNonceSet fork s1 view.env.tx with
    | error e => trivial
    | ok m1 =>
      dsimp only
      cases hb1 : m1.setAccountBalance fork (view.env.tx.resolveTarget frame) (BitVec.ofNat 256
          ((s1.getAccount (view.env.tx.resolveTarget frame)).balance.toNat - view.env.maxCost)) with
      | error e => trivial
      | ok n1 =>
        -- Both consume the domain alike, then debit the payer alike.
        have rel := consumeNonceSet_agrees (fork := fork) h hsender hnm
        rw [hm1] at rel
        cases hm2 : consumeNonceSet fork s2 view.env.tx with
        | error e =>
          rw [hm2] at rel
          exact rel.elim
        | ok m2 =>
          rw [hm2] at rel
          have relb := rel.setAccountBalance fork (.inr htarget) (BitVec.ofNat 256
            ((s1.getAccount (view.env.tx.resolveTarget frame)).balance.toNat - view.env.maxCost))
          rw [hb1] at relb
          cases hb2 : m2.setAccountBalance fork (view.env.tx.resolveTarget frame) (BitVec.ofNat 256
              ((s1.getAccount (view.env.tx.resolveTarget frame)).balance.toNat -
                view.env.maxCost)) with
          | error e =>
            rw [hb2] at relb
            exact relb.elim
          | ok n2 =>
            rw [hb2] at relb
            refine ⟨n2, ?_, relb⟩
            simp only [hb2]
            rfl
  · exact ⟨s2, rfl, h⟩

end Approval

end EthLib.Execution.Evm
