module

public import EthLib.Execution.Proofs.Transactions.Unfold
public import EthLib.Execution.Proofs.Evm.Call.CreatedRead
public import EthLib.Execution.Proofs.Evm.Call.ToDelete
public import EthLib.Execution.Proofs.Evm.Call.Touched
public import EthLib.Execution.Proofs.State.CodeAvailability
public import EthLib.Execution.Proofs.Transactions.Noninterference

/-!
# Proofs: a transaction depends only on what it records

Run the same transaction on two block states that agree on three sets.

The sets name accounts, slots and code hashes.

When the first run ends with its reads in the sets, the second gives the same gas, logs and error.

The theorems hold from Paris, from which a message touches no account.

The sets play the part of a block access list in [EIP-7928, Scope and Inclusion][bal].

[bal]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-7928.md#scope-and-inclusion
-/

@[expose] public section

namespace EthLib.Execution.Transactions

open EthLib.Base
open EthLib.Execution.Evm
open EthLib.Execution.State
open EthLib.Execution.State.TransactionState (AgreesOn accessedAccount accessedCode accessedSlot)

variable {fork : Fork}

/-! ## Reads that only grow -/

section Reads

/-- A wipe of the storage of an account keeps every read. -/
theorem readsLe_destroyStorage (tx : TransactionState) (address : Address) :
    tx.ReadsLe (tx.destroyStorage address) :=
  ⟨fun _ h => h, fun _ _ h => TransactionState.mem_storageReads_destroyStorage_of_mem h⟩

/-- A deletion of an account keeps every read. -/
theorem readsLe_destroyAccount (tx : TransactionState) (address : Address) :
    tx.ReadsLe (tx.destroyAccount address) :=
  ⟨fun _ h => h, fun _ _ h => TransactionState.mem_storageReads_destroyStorage_of_mem h⟩

/-- A credit of ether keeps every read. -/
theorem readsLe_creditEther {tx tx' : TransactionState} {address : Address}
    {amount : Nat} (h : creditEther fork tx address amount = .ok tx') : tx.ReadsLe tx' := by
  exact readsLe_modifyState (creditEther_eq_ok h).2

/-- A payment of the beneficiary keeps every read, at every fork.

From Spurious Dragon until Paris, a fee of 0 wei to a beneficiary with balance 0 credits nothing.

That payment deletes the beneficiary if its account exists and is empty, or else changes nothing. -/
theorem readsLe_payBeneficiary {tx tx' : TransactionState} {coinbase : Address} {fee : Nat}
    (h : payBeneficiary fork tx coinbase fee = .ok tx') : tx.ReadsLe tx' := by
  rcases payBeneficiary_eq_ok_iff.mp h with ⟨-, -, -, rfl⟩ | ⟨-, hcredit⟩
  · split
    · exact readsLe_destroyAccount tx coinbase
    · exact .refl tx
  · exact readsLe_creditEther hcredit

/-- The settlement of gas keeps every read. -/
theorem readsLe_settleGas {env : BlockEnvironment fork} {state settled : TransactionState}
    {sender : Address} {tx : Transaction} {gasLeft refundCounter gasUsed : Nat}
    {lifted : LiftedRules}
    (h : settleGas env state sender tx gasLeft refundCounter lifted = .ok (settled, gasUsed)) :
    state.ReadsLe settled := by
  obtain ⟨mid, h1, h2, rfl⟩ := settleGas_eq_ok_iff.mp h
  exact (readsLe_creditEther h1).trans (readsLe_payBeneficiary h2)

/-- A credit of ether reads the account it credits. -/
private theorem mem_creditEther {tx tx' : TransactionState} {address : Address}
    {amount : Nat} (h : creditEther fork tx address amount = .ok tx') :
    address ∈ tx'.accountReads := by
  exact TransactionState.mem_accountReads_modifyState (creditEther_eq_ok h).2

/-- The settlement of gas keeps every read, and reads the sender.

Before Spurious Dragon and from Paris it also reads the beneficiary. -/
private theorem reads_settleGas {env : BlockEnvironment fork}
    {tx tx' : TransactionState} {sender : Address} {t : Transaction} {gasLeft refund used : Nat}
    (h : settleGas env tx sender t gasLeft refund = .ok (tx', used)) :
    tx.ReadsLe tx' ∧ sender ∈ tx'.accountReads ∧
      (fork < .spuriousDragon ∨ .paris ≤ fork → env.coinbase ∈ tx'.accountReads) := by
  obtain ⟨refunded, hrefund, hpay, rfl⟩ := settleGas_eq_ok_iff.mp h
  refine ⟨readsLe_settleGas h,
    (readsLe_payBeneficiary hpay).accountReads _ (mem_creditEther hrefund), fun hFork => ?_⟩
  -- Before Spurious Dragon and from Paris, the payment is a credit of the fee.
  rcases payBeneficiary_eq_ok_iff.mp hpay with ⟨hSpurious, hBefore, -⟩ | ⟨-, hcredit⟩
  · exact hFork.elim (fun hEarly => absurd hSpurious (Nat.not_le.mpr hEarly))
      (fun hParis => absurd hBefore (Nat.not_lt.mpr hParis))
  · -- A credit of the fee reads the beneficiary.
    exact mem_creditEther hcredit

/-- A deletion of the touched empty accounts keeps every read. -/
theorem readsLe_destroyTouchedEmptyAccounts (tx : TransactionState)
    (touched : List Address) : tx.ReadsLe (tx.destroyTouchedEmptyAccounts fork touched) :=
  TransactionState.destroyTouchedEmptyAccounts_invariant tx.ReadsLe (.refl tx)
    fun s hs address _ _ => hs.trans (readsLe_destroyAccount s address)

/-- The deletion of the marked accounts keeps every read. -/
theorem readsLe_deleteMarkedAccounts {tx tx' : TransactionState}
    {marked : Std.ExtTreeSet Address} (h : deleteMarkedAccounts fork tx marked = .ok tx') :
    tx.ReadsLe tx' :=
  deleteMarkedAccounts_rel (R := fun a b => a.ReadsLe b) (fun _ => .refl _)
    (fun hab hbc => hab.trans hbc)
    (fun address _ _ hmid => by
      unfold TransactionState.clearAccountPreservingBalance at hmid
      exact TransactionState.ReadsLe.trans (readsLe_destroyStorage _ address)
        (readsLe_modifyState hmid))
    (fun _ _ _ _ => readsLe_destroyAccount _ _) h

/-- From Glamsterdam, the deletion of the marked accounts reads each one. -/
theorem mem_accountReads_deleteMarkedAccounts (hfork : .glamsterdam ≤ fork)
    {tx tx' : TransactionState} {marked : Std.ExtTreeSet Address}
    (h : deleteMarkedAccounts fork tx marked = .ok tx') {address : Address}
    (mem : address ∈ marked) : address ∈ tx'.accountReads := by
  have fold : ∀ (l : List Address) (init final : TransactionState),
      l.foldlM (fun state address =>
        if fork ≥ .glamsterdam then state.clearAccountPreservingBalance fork address
        else pure (state.destroyAccount address)) init = .ok final →
      address ∈ l ∨ address ∈ init.accountReads → address ∈ final.accountReads := by
    intro l
    induction l with
    | nil =>
      intro init final h hin
      cases h
      exact hin.resolve_left List.not_mem_nil
    | cons first rest ih =>
      intro init final h hin
      obtain ⟨mid, hmid, h⟩ := bind_ok_iff.mp h
      split at hmid
      rotate_left
      · exact absurd hfork ‹_›
      refine ih mid final h ?_
      have grows : init.ReadsLe mid := by
        unfold TransactionState.clearAccountPreservingBalance at hmid
        exact TransactionState.ReadsLe.trans (readsLe_destroyStorage _ first)
          (readsLe_modifyState hmid)
      by_cases heq : address = first
      · subst heq
        right
        rw [(TransactionState.reads_clearAccountPreservingBalance hmid).1]
        exact Std.ExtTreeSet.mem_insert_self
      · rcases hin with hl | hr
        · exact .inl ((List.mem_cons.mp hl).resolve_left heq)
        · exact .inr (grows.accountReads _ hr)
  unfold deleteMarkedAccounts at h
  rw [Std.ExtTreeSet.foldlM_eq_foldlM_toList] at h
  exact fold _ _ _ h (.inl (Std.ExtTreeSet.mem_toList.mpr mem))

/-- The deletions at the end of a transaction keep every read. -/
theorem readsLe_deleteAccounts {tx tx' : TransactionState} {output : CallOutput}
    (h : deleteAccounts fork tx output = .ok tx') : tx.ReadsLe tx' := by
  unfold deleteAccounts at h
  obtain ⟨deleted, hdeleted, h⟩ := bind_ok_iff.mp h
  cases h
  exact (readsLe_deleteMarkedAccounts hdeleted).trans (readsLe_destroyTouchedEmptyAccounts _ _)

end Reads

/-! ## Agreement of each step -/

section Steps

variable {account : Address → Prop} {slot : Address → Bytes32 → Prop}
  {code : Hash32 → Prop}

/-- A success related to a result makes that result a success, with a related value. -/
private theorem exists_ok_of_exceptRel {ε α β : Type} {r : α → β → Prop} {x : Except ε α}
    {y : Except ε β} {a : α} (h : ExceptRel r x y) (hx : x = .ok a) :
    ∃ b, y = .ok b ∧ r a b := by
  subst hx
  cases y with
  | error e => exact (ExceptRel.ok_error h).elim
  | ok b => exact ⟨b, rfl, h⟩

/-- Buying gas for an agreed sender succeeds alike on an agreeing state. -/
private theorem buyGas_agrees {env : BlockEnvironment fork} {tx other bought : TransactionState}
    {sender : Address} {t : Transaction} (hagree : AgreesOn account slot code tx other)
    (hs : account sender) (h : buyGas env tx sender t = .ok bought) :
    ∃ bought', buyGas env other sender t = .ok bought' ∧
      AgreesOn account slot code bought bought' := by
  unfold buyGas at h ⊢
  rw [paidBaseFee_empty] at h ⊢
  obtain ⟨mid, hmid, h⟩ := bind_ok_iff.mp h
  obtain ⟨mid', hmid', hagree'⟩ := exists_ok_of_exceptRel (hagree.incrementNonce fork (.inr hs))
    hmid
  obtain ⟨bought', hb', hagreeB⟩ := exists_ok_of_exceptRel
    (hagree'.modifyState fork (.inr hs) _) h
  exact ⟨bought', by rw [hmid']; exact hb', hagreeB⟩

/-- A credit of ether to an agreed account succeeds alike on an agreeing state. -/
private theorem creditEther_agrees {tx other tx' : TransactionState} {address : Address}
    {amount : Nat} (hagree : AgreesOn account slot code tx other)
    (ha : account address) (h : creditEther fork tx address amount = .ok tx') :
    ∃ other', creditEther fork other address amount = .ok other' ∧
      AgreesOn account slot code tx' other' := by
  obtain ⟨hlt, h⟩ := creditEther_eq_ok h
  rw [creditEther_of_lt hlt]
  exact exists_ok_of_exceptRel (hagree.createEther fork (.inr ha) _) h

/-- From Paris, the settlement of gas succeeds alike on an agreeing state.

The sender and the beneficiary must be agreed. -/
private theorem settleGas_agrees (hfork : .paris ≤ fork) {env : BlockEnvironment fork}
    {tx other tx' : TransactionState} {sender : Address} {t : Transaction}
    {gasLeft refund used : Nat} (hagree : AgreesOn account slot code tx other)
    (hs : account sender) (hc : account env.coinbase)
    (h : settleGas env tx sender t gasLeft refund = .ok (tx', used)) :
    ∃ other', settleGas env other sender t gasLeft refund = .ok (other', used) ∧
      AgreesOn account slot code tx' other' := by
  obtain ⟨refunded, hrefund, hpay, rfl⟩ := settleGas_eq_ok_iff.mp h
  rw [payBeneficiary_of_paris hfork] at hpay
  obtain ⟨refunded', hrefund', hagreeR⟩ := creditEther_agrees hagree hs hrefund
  obtain ⟨paid', hpay', hagreeP⟩ := creditEther_agrees hagreeR hc hpay
  refine ⟨paid', settleGas_eq_ok_iff.mpr ⟨refunded', hrefund', ?_, rfl⟩, hagreeP⟩
  rw [payBeneficiary_of_paris hfork]
  exact hpay'

/-- The deletion of the marked accounts succeeds alike on an agreeing state.

From Glamsterdam, each marked account must be agreed. -/
theorem deleteMarkedAccounts_agrees {tx other tx' : TransactionState}
    {marked : Std.ExtTreeSet Address}
    (hagree : AgreesOn account slot code tx other)
    (hdel : fork ≥ .glamsterdam → ∀ address ∈ marked, account address)
    (h : deleteMarkedAccounts fork tx marked = .ok tx') :
    ∃ other', deleteMarkedAccounts fork other marked = .ok other' ∧
      AgreesOn account slot code tx' other' := by
  have step : ∀ (init init' mid : TransactionState) (address : Address),
      (fork ≥ .glamsterdam → account address) →
      AgreesOn account slot code init init' →
      (if fork ≥ .glamsterdam then init.clearAccountPreservingBalance fork address
        else pure (init.destroyAccount address)) = .ok mid →
      ∃ mid', (if fork ≥ .glamsterdam then init'.clearAccountPreservingBalance fork address
        else pure (init'.destroyAccount address)) = .ok mid' ∧
        AgreesOn account slot code mid mid' := by
    intro init init' mid address ha hinit hmid
    split at hmid
    · rename_i hglam
      rw [ite_eq_left_of_eq_true _ _ (eq_true hglam)]
      exact exists_ok_of_exceptRel (hinit.clearAccountPreservingBalance fork (.inr (ha hglam))) hmid
    · rename_i hglam
      rw [ite_eq_right_of_eq_false _ _ (eq_false hglam)]
      cases hmid
      exact ⟨_, rfl, hinit.destroyAccount address⟩
  have fold : ∀ (l : List Address) (init init' final : TransactionState),
      (fork ≥ .glamsterdam → ∀ address ∈ l, account address) →
      AgreesOn account slot code init init' →
      l.foldlM (fun state address =>
        if fork ≥ .glamsterdam then state.clearAccountPreservingBalance fork address
        else pure (state.destroyAccount address)) init = .ok final →
      ∃ final', l.foldlM (fun state address =>
        if fork ≥ .glamsterdam then state.clearAccountPreservingBalance fork address
        else pure (state.destroyAccount address)) init' = .ok final' ∧
        AgreesOn account slot code final final' := by
    intro l
    induction l with
    | nil =>
      intro init init' final _ hinit h
      cases h
      exact ⟨init', rfl, hinit⟩
    | cons address rest ih =>
      intro init init' final hl hinit h
      obtain ⟨mid, hmid, h⟩ := bind_ok_iff.mp h
      obtain ⟨mid', hmid', hagreeM⟩ := step init init' mid address
        (fun hg => hl hg address List.mem_cons_self) hinit hmid
      obtain ⟨final', hfinal', hagreeF⟩ := ih mid mid' final
        (fun hg x hx => hl hg x (List.mem_cons_of_mem _ hx)) hagreeM h
      exact ⟨final', bind_ok_iff.mpr ⟨mid', hmid', hfinal'⟩, hagreeF⟩
  unfold deleteMarkedAccounts at h ⊢
  rw [Std.ExtTreeSet.foldlM_eq_foldlM_toList] at h ⊢
  exact fold _ _ _ _ (fun hg x hx => hdel hg x (Std.ExtTreeSet.mem_toList.mp hx)) hagree h

/-- The deletions at the end of a transaction succeed alike on an agreeing state.

Each account to delete and each touched account must be agreed. -/
private theorem deleteAccounts_agrees {tx other tx' : TransactionState} {output : CallOutput}
    (hagree : AgreesOn account slot code tx other)
    (hdel : fork ≥ .glamsterdam → ∀ address ∈ output.accountsToDelete, account address)
    (htouched : ∀ address ∈ output.touchedAccounts, account address)
    (h : deleteAccounts fork tx output = .ok tx') :
    ∃ other', deleteAccounts fork other output = .ok other' ∧
      AgreesOn account slot code tx' other' := by
  unfold deleteAccounts at h ⊢
  obtain ⟨deleted, hdeleted, h⟩ := bind_ok_iff.mp h
  cases h
  obtain ⟨deleted', hdeleted', hagreeD⟩ := deleteMarkedAccounts_agrees hagree hdel hdeleted
  refine ⟨_, by rw [hdeleted']; rfl, hagreeD.destroyTouchedEmptyAccounts fork fun x hx =>
    .inr (htouched x (Std.ExtTreeSet.mem_toList.mp hx))⟩

end Steps

/-! ## The message of the transaction -/

section Message

variable {Meter : Type} [GasMeter Meter]

/-- The write of the pending code hashes keeps every created account among the reads. -/
private theorem createdRead_writePendingCode {tx : TransactionState} (h : CreatedRead tx) :
    CreatedRead (tx.writePendingCode fork) := by
  obtain ⟨-, -, -, hcreated, -, -, hreads, -⟩ := TransactionState.writePendingCode_fields fork tx
  intro address hmem
  rw [hreads]
  exact h address (hcreated ▸ hmem)

/-- The message of a transaction keeps every created account among the reads. -/
private theorem createdRead_processMessageCall [LawfulGasMeter Meter] {chainId : Nat}
    -- The message, the state and the substate.
    {message : Message fork} {state : TransactionState} {substate : Substate}
    -- The authorizations, the addresses whose writes are already paid, and an output.
    {auths : List Authorization} {paid : Std.ExtTreeSet Address} {output : CallOutput}
    -- The state has created no account.
    (hnone : ∀ address, address ∉ state.createdAccounts)
    -- A call runs at its recipient: a target of the message is its current target.
    (recipient : ∀ target, message.target = some target → target = message.currentTarget)
    -- The message call succeeds with `output`.
    (h : processMessageCall (Meter := Meter) chainId message state substate auths paid =
      .ok output) :
    -- Every account that the state of `output` created is among its account reads.
    CreatedRead output.state := by
  rcases processMessageCall_ok_cases h with
    ⟨_, _, _, _, hs⟩ | ⟨first, hfirst, hcase⟩
  · rw [hs]
    exact fun address hmem => absurd hmem (hnone address)
  have hstart : CreatedRead first.state := fun address hmem =>
    absurd (createdAccounts_prepareFirstFrame hfirst ▸ hmem) (hnone address)
  rcases hcase with ⟨_, evm, _, hrun, hs⟩ | ⟨_, _, evm, _, hrun, hs⟩
  · have hrun := createdRead_processCreateMessage hstart (by
      rw [(substate_prepareFirstFrame hfirst).2.2.2]
      exact currentRead_prepareFirstFrame recipient hfirst) hrun
    rw [hs, state_ofFrame]
    split
    · exact hrun
    · exact createdRead_writePendingCode hrun
  · have hrun := createdRead_processMessage hstart hrun
    rw [hs, state_ofFrame]
    split
    · exact hrun
    · exact createdRead_writePendingCode hrun

end Message

/-! ## The purchase of gas -/

/-- Buying gas makes no created account. -/
private theorem createdAccounts_buyGas {env : BlockEnvironment fork} {tx tx' : TransactionState}
    {sender : Address} {t : Transaction} (h : buyGas env tx sender t = .ok tx') :
    tx'.createdAccounts = tx.createdAccounts := by
  unfold buyGas at h
  obtain ⟨mid, hmid, h⟩ := bind_ok_iff.mp h
  exact (TransactionState.createdAccounts_modifyState h).trans
    (TransactionState.createdAccounts_modifyState hmid)

/-- Up to the end of its message, a transaction gives the same output on an agreeing block.

The sender must be in the account set, and every read of the message in the sets. -/
theorem transactionMessage_agrees {Meter : Type} [GasMeter Meter] [LawfulGasMeter Meter]
    {env : BlockEnvironment fork} {block other : BlockState} {included : Included}
    {tx : Transaction} {target : Address} {bought : TransactionState} {message : Message fork}
    {output : CallOutput}
    {account : Address → Prop} {slot : Address → Bytes32 → Prop} {code : Hash32 → Prop}
    -- The code set holds the code hash in `block` of each account in the account set.
    (covers : CoversBlock block account code)
    -- The two block states agree on the three sets.
    (hagree : BlockState.AgreesOn account slot code block other)
    -- On `block`, the message goes to `target`.
    (htarget : messageTarget included.sender
      ((TransactionState.ofBlock block).getAccount included.sender).nonce.toNat tx = .ok target)
    -- The sender buys the gas, which gives the state `bought`.
    (hbought : buyGas env (.ofBlock block) included.sender tx = .ok bought)
    -- The message of the transaction is `message`.
    (hmessage : transactionMessage env
      { origin := included.sender, gasPrice := included.gasPrice,
        blobVersionedHashes := fun _ => tx.blobHashes }
      included.sender target (allocateGas fork tx included.intrinsicGas).execution tx =
        .ok message)
    -- The message call gives `output`.
    (hout : processMessageCall (Meter := Meter) env.chainId.toNat
      { message with reservoir := (allocateGas fork tx included.intrinsicGas).reservoir } bought
      (startSubstate fork env.coinbase included.sender target tx) tx.authorizations
      (paidWrites included.sender target tx) = .ok output)
    -- The sender is in the account set.
    (hs : account included.sender)
    -- Every read of the message is in the sets.
    (hreads : ReadsIn account slot output.state) :
    -- The target is the same on `other`.
    messageTarget included.sender
        ((TransactionState.ofBlock other).getAccount included.sender).nonce.toNat tx = .ok target ∧
      -- The purchase of gas succeeds on `other`.
      ∃ bought' state', buyGas env (.ofBlock other) included.sender tx = .ok bought' ∧
        -- The message gives the same output there, apart from its state.
        processMessageCall (Meter := Meter) env.chainId.toNat
          { message with reservoir := (allocateGas fork tx included.intrinsicGas).reservoir }
          bought' (startSubstate fork env.coinbase included.sender target tx) tx.authorizations
          (paidWrites included.sender target tx) = .ok { output with state := state' } ∧
        -- The two states agree on the sets.
        AgreesOn account slot code output.state state' := by
  have hfresh := AgreesOn.ofBlock hagree
  refine ⟨by rw [hfresh.getAccount_eq (.inr hs)]; exact htarget, ?_⟩
  obtain ⟨bought', hbought', hagreeB⟩ := buyGas_agrees hfresh hs hbought
  -- The message reads no state, so both runs build the same one.
  let msg := { message with reservoir := (allocateGas fork tx included.intrinsicGas).reservoir }
  have hrecipient : ∀ t, msg.target = some t → t = msg.currentTarget :=
    recipient_of_transactionMessage (message := message) htarget hmessage
  have hblockState := blockState_buyGas hbought
  have hnone : message.txEnv.frame = none := by rw [txEnv_transactionMessage hmessage]
  obtain ⟨out', hout', hsame, hagreeO⟩ := processMessageCall_agrees covers hagreeB
    (by rw [hblockState]; rfl) ((CodeOrigin.ofBlock block).of_keepsCodeOrigin
      (keepsCodeOrigin_buyGas hbought))
    (fun _ a ha => by
      rw [pendingCode_buyGas hbought] at ha
      simp [TransactionState.ofBlock] at ha)
    hrecipient (.of_none hnone) hout hreads
  refine ⟨bought', out'.state, hbought', ?_, hagreeO⟩
  rw [← hsame]
  exact hout'

/-- A transaction whose reads end in the sets gives the same output on an agreeing block. -/
theorem runTransaction_agrees {Meter : Type} [GasMeter Meter]
    -- The gas meter is any lawful one.
    [LawfulGasMeter Meter]
    -- The fork is Paris or later.
    (hfork : .paris ≤ fork)
    -- The block environment and two block states `block` and `other`.
    {env : BlockEnvironment fork} {block other : BlockState}
    -- What the checks give, the transaction and the set of accounts.
    {included : Included} {tx : Transaction} {account : Address → Prop}
    -- The sets of slots and code hashes.
    {slot : Address → Bytes32 → Prop} {code : Hash32 → Prop}
    -- The code set holds the code hash in `block` of each account in the account set.
    (covers : CoversBlock block account code)
    -- The block states `block` and `other` agree on the three sets.
    (hagree : BlockState.AgreesOn account slot code block other)
    -- An output of the transaction.
    {output : TransactionOutput}
    -- The run on `block` succeeds with `output`.
    (h : runTransaction Meter env block included tx = .ok output)
    -- Every read that the state of `output` records is in the sets.
    (hreads : ReadsIn account slot output.state) :
    -- The run on `other` succeeds with an output `output'`.
    ∃ output', runTransaction Meter env other included tx = .ok output' ∧
      -- The output `output'` is `output` with the state of `output'`.
      output' = { output with state := output'.state } ∧
      -- The states of the two outputs agree on the sets.
      AgreesOn account slot code output.state output'.state := by
  rw [runTransaction_unfold] at h
  obtain ⟨target, htarget, h⟩ := bind_ok_iff.mp h
  obtain ⟨bought, hbought, h⟩ := bind_ok_iff.mp h
  obtain ⟨message, hmessage, h⟩ := bind_ok_iff.mp h
  obtain ⟨out, hout, h⟩ := bind_ok_iff.mp h
  obtain ⟨⟨settled, used⟩, hsettle, h⟩ := bind_ok_iff.mp h
  obtain ⟨final, hfinal, h⟩ := bind_ok_iff.mp h
  cases h
  have hbought := mapError_ok_iff.mp hbought
  have hsettle := mapError_ok_iff.mp hsettle
  have hfinal := mapError_ok_iff.mp hfinal
  -- The reads of the settled state and of the message are in the sets.
  have hreadsSettled := ReadsIn.of_readsLe (readsLe_deleteAccounts hfinal) hreads
  obtain ⟨hleSettle, hsender, hcoinbase⟩ := reads_settleGas hsettle
  have hreadsOut := ReadsIn.of_readsLe hleSettle hreadsSettled
  have hs := hreadsSettled.account _ hsender
  have hc := hreadsSettled.account _ (hcoinbase (.inr hfork))
  -- The message reads no state, so both runs build the same one.
  let msg := { message with reservoir := (allocateGas fork tx included.intrinsicGas).reservoir }
  have hrecipient : ∀ t, msg.target = some t → t = msg.currentTarget :=
    recipient_of_transactionMessage (message := message) htarget hmessage
  have hcreated := createdAccounts_buyGas hbought
  obtain ⟨htarget', bought', s', hbought', hout', hagreeO⟩ :=
    transactionMessage_agrees covers hagree htarget hbought hmessage hout hs hreadsOut
  -- The settlement and the deletions.
  obtain ⟨settled', hsettle', hagreeS⟩ := settleGas_agrees hfork hagreeO hs hc hsettle
  have hcr := createdRead_processMessageCall (fun a ha => by
    rw [hcreated] at ha
    simp [TransactionState.ofBlock] at ha) hrecipient hout
  have hdel : fork ≥ .glamsterdam → ∀ a ∈ out.accountsToDelete, account a := fun hg a ha =>
    hreadsOut.account _ (hcr a (accountsToDelete_processMessageCall
      (Nat.le_trans (by decide) hg) hout (by simp) a ha))
  have htouched : ∀ a ∈ out.touchedAccounts, account a := fun a ha => by
    have := touchedAccounts_processMessageCall hfork hout a ha
    simp at this
  obtain ⟨final', hfinal', hagreeF⟩ := deleteAccounts_agrees hagreeS hdel htouched hfinal
  refine ⟨⟨final', used, transactionBlockGas fork included.sender tx (out.gasLeft + out.reservoir)
    out.refund out.stateGasUsed, out.logs, out.simulatedLogs, out.error, out.output,
    gasUsed fork included.sender tx (out.gasLeft + out.reservoir) 0,
    refundOf fork (tx.gas.toNat - (out.gasLeft + out.reservoir)) out.refund⟩, ?_, rfl, hagreeF⟩
  rw [runTransaction_unfold]
  dsimp only
  rw [htarget']
  dsimp only [bind, Except.bind]
  rw [hbought']
  dsimp only [Except.mapError]
  rw [hmessage]
  dsimp only
  rw [hout']
  dsimp only
  rw [hsettle']
  dsimp only [Except.mapError]
  rw [show deleteAccounts fork settled' { out with state := s' } = .ok final' from hfinal']
  rfl

/-- A transaction whose reads end in the sets gives the same output on an agreeing block. -/
theorem processTransaction_agrees
    -- The fork is Paris or later.
    (hfork : .paris ≤ fork)
    -- The block environment and two block states `block` and `other`.
    {env : BlockEnvironment fork}
    {block other : BlockState}
    -- What the checks give, the transaction and the set of accounts.
    {included : Included} {tx : Transaction}
    {account : Address → Prop}
    -- The sets of slots and code hashes.
    {slot : Address → Bytes32 → Prop}
    {code : Hash32 → Prop}
    -- The code set holds the code hash in `block` of each account in the account set.
    (covers : CoversBlock block account code)
    -- The block states `block` and `other` agree on the three sets.
    (hagree : BlockState.AgreesOn account slot code block other)
    -- An output of the transaction.
    {output : TransactionOutput}
    -- The transaction on `block`, with the gas meter of its fork, succeeds with `output`.
    (h : processTransaction env block included tx = .ok output)
    -- Every read that the state of `output` records is in the sets.
    (hreads : ReadsIn account slot output.state) :
    -- The transaction on `other` succeeds with an output `output'`.
    ∃ output', processTransaction env other included tx = .ok output' ∧
      -- The output `output'` is `output` with the state of `output'`.
      output' = { output with state := output'.state } ∧
      -- The states of the two outputs agree on the sets.
      AgreesOn account slot code output.state output'.state := by
  rw [processTransaction_unfold] at h ⊢
  split at h
  · rename_i hglam
    rw [ite_eq_left_of_eq_true _ _ (eq_true hglam)]
    exact runTransaction_agrees hfork covers hagree h hreads
  · rename_i hglam
    rw [ite_eq_right_of_eq_false _ _ (eq_false hglam)]
    exact runTransaction_agrees hfork covers hagree h hreads

/-- A transaction that succeeds settles its gas, and the deletions after that keep every read. -/
private theorem settleGas_of_processTransaction {env : BlockEnvironment fork}
    {block : BlockState} {included : Included} {tx : Transaction} {output : TransactionOutput}
    (h : processTransaction env block included tx = .ok output) :
    ∃ state gasLeft refund settled used,
      settleGas env state included.sender tx gasLeft refund = .ok (settled, used) ∧
      settled.ReadsLe output.state := by
  -- With either meter, the run settles the gas and then deletes accounts.
  have run : ∀ {Meter : Type} [GasMeter Meter] [LawfulGasMeter Meter] {output : TransactionOutput},
      runTransaction Meter env block included tx = .ok output →
        ∃ state gasLeft refund settled used,
          settleGas env state included.sender tx gasLeft refund = .ok (settled, used) ∧
          settled.ReadsLe output.state := by
    intro Meter _ _ output h
    obtain ⟨_, _, _, _, _, -, -, -, -, -, hsettle, hfinal⟩ := runTransaction_eq_ok h
    exact ⟨_, _, _, _, _, hsettle, readsLe_deleteAccounts hfinal⟩
  rw [processTransaction_unfold] at h
  split at h
  · exact run h
  · exact run h

/-- A transaction that succeeds has read its sender, at every fork. -/
theorem sender_mem_processTransaction {env : BlockEnvironment fork}
    {block : BlockState} {included : Included} {tx : Transaction} {output : TransactionOutput}
    (h : processTransaction env block included tx = .ok output) :
    included.sender ∈ output.state.accountReads := by
  obtain ⟨_, _, _, _, _, hsettle, hle⟩ := settleGas_of_processTransaction h
  exact hle.accountReads _ (reads_settleGas hsettle).2.1

/-- A transaction that succeeds has read the beneficiary of its block.

It holds before Spurious Dragon and from Paris, where each payment of the fee is a credit.

The beneficiary receives the priority fee, so a fee of 0 wei reads it too. -/
theorem coinbase_mem_processTransaction (hFork : fork < .spuriousDragon ∨ .paris ≤ fork)
    {env : BlockEnvironment fork} {block : BlockState} {included : Included} {tx : Transaction}
    {output : TransactionOutput} (h : processTransaction env block included tx = .ok output) :
    env.coinbase ∈ output.state.accountReads := by
  obtain ⟨_, _, _, _, _, hsettle, hle⟩ := settleGas_of_processTransaction h
  exact hle.accountReads _ ((reads_settleGas hsettle).2.2 hFork)

/-- A transaction that succeeds gives the same output on a block that agrees on what it recorded. -/
theorem processTransaction_agrees_of_tracker
    -- The fork is Paris or later.
    (hfork : .paris ≤ fork)
    -- The block environment, two block states `block` and `other`, and what the checks give.
    {env : BlockEnvironment fork} {block other : BlockState} {included : Included}
    -- The transaction and an output.
    {tx : Transaction} {output : TransactionOutput}
    -- The transaction on `block` succeeds with `output`.
    (h : processTransaction env block included tx = .ok output)
    -- The block states agree on what the run read or wrote, and on the code of those accounts.
    (hagree : BlockState.AgreesOnTracker output.state block other) :
    -- The transaction on `other` succeeds with an output `output'`.
    ∃ output', processTransaction env other included tx = .ok output' ∧
      -- The output `output'` is `output` with the state of `output'`.
      output' = { output with state := output'.state } ∧
      -- The states of the two outputs agree on what the first run read or wrote, and on its code.
      AgreesOn (accessedAccount output.state) (accessedSlot output.state)
        (accessedCode block output.state)
        output.state output'.state :=
  -- The tracker sets of the first run cover the first block.
  processTransaction_agrees hfork (CoversBlock.ofTracker block output.state) hagree h
    ⟨fun _ h => .inl h, fun _ _ h => .inl h⟩

end EthLib.Execution.Transactions
