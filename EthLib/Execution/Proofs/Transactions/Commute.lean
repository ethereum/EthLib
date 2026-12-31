module

public import EthLib.Execution.Proofs.Transactions.Codes
public import EthLib.Execution.Proofs.Transactions.NoninterferenceRun
public import EthLib.Execution.Proofs.Transactions.Process
public import EthLib.Execution.Proofs.State.Agreement
import EthLib.Execution.Proofs.Evm.Call.StepRules
import EthLib.Execution.Proofs.Evm.Call.CreatedRead
import EthLib.Execution.Proofs.Transactions.Inclusion
import EthLib.Execution.Proofs.Transactions.Unfold

/-!
# Proofs: permutation invariance of independent transactions

From Dencun on, pairwise-disjoint transactions give the same result in every order.
-/

@[expose] public section

namespace EthLib.Execution.Transactions


open EthLib.Base EthLib.Execution EthLib.Execution.Evm EthLib.Execution.State
open EthLib.Execution.Transactions
open EthLib.Execution.State.TransactionState (AgreesOn accessedAccount accessedCode accessedSlot)

section
variable {fork : Fork}

section Steps

variable {account : Address → Prop} {slot : Address → Bytes32 → Prop} {code : Hash32 → Prop}

private theorem mem_creditEther {tx tx' : TransactionState} {address : Address}
    {amount : Nat} (h : creditEther fork tx address amount = .ok tx') :
    address ∈ tx'.accountReads := by
  exact TransactionState.mem_accountReads_modifyState (creditEther_eq_ok h).2

private theorem reads_settleGas {env : BlockEnvironment fork}
    {tx tx' : TransactionState} {sender : Address} {t : Transaction} {gasLeft refund used : Nat}
    (h : settleGas env tx sender t gasLeft refund = .ok (tx', used)) :
    tx.ReadsLe tx' ∧ sender ∈ tx'.accountReads ∧
      (fork < .spuriousDragon ∨ .paris ≤ fork → env.coinbase ∈ tx'.accountReads) := by
  obtain ⟨refunded, hrefund, hpay, rfl⟩ := settleGas_eq_ok_iff.mp h
  refine ⟨readsLe_settleGas h,
    (readsLe_payBeneficiary hpay).accountReads _ (mem_creditEther hrefund), fun hFork => ?_⟩
  rcases payBeneficiary_eq_ok_iff.mp hpay with ⟨hSpurious, hBefore, -⟩ | ⟨-, hcredit⟩
  · exact hFork.elim (fun hEarly => absurd hSpurious (Nat.not_le.mpr hEarly))
      (fun hParis => absurd hBefore (Nat.not_lt.mpr hParis))
  · -- A credit of the fee reads the beneficiary.
    exact mem_creditEther hcredit

private theorem exists_ok_of_exceptRel {ε α β : Type} {r : α → β → Prop} {x : Except ε α}
    {y : Except ε β} {a : α} (h : ExceptRel r x y) (hx : x = .ok a) :
    ∃ b, y = .ok b ∧ r a b := by
  subst hx
  cases y with
  | error e => exact (ExceptRel.ok_error h).elim
  | ok b => exact ⟨b, rfl, h⟩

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

private theorem creditEther_agrees {tx other tx' : TransactionState} {address : Address}
    {amount : Nat} (hagree : AgreesOn account slot code tx other)
    (ha : account address) (h : creditEther fork tx address amount = .ok tx') :
    ∃ other', creditEther fork other address amount = .ok other' ∧
      AgreesOn account slot code tx' other' := by
  obtain ⟨hlt, h⟩ := creditEther_eq_ok h
  rw [creditEther_of_lt hlt]
  exact exists_ok_of_exceptRel (hagree.createEther fork (.inr ha) _) h

end Steps

section Message

variable {Meter : Type} [GasMeter Meter]

private theorem createdRead_processMessageCall [LawfulGasMeter Meter] {chainId : Nat}
    {message : Message fork} {state : TransactionState} {substate : Substate}
    {auths : List Authorization} {paid : Std.ExtTreeSet Address} {output : CallOutput}
    -- Hypothesis of the step.
    (hnone : ∀ address, address ∉ state.createdAccounts)
    -- Required premise.
    (recipient : ∀ target, message.target = some target → target = message.currentTarget)
    (h : processMessageCall (Meter := Meter) chainId message state substate auths paid =
      .ok output) :
    -- Resulting guarantee.
    CreatedRead output.state := by
  rw [processMessageCall_unfold] at h
  generalize hfirst : prepareFirstFrame (Meter := Meter) _ _ _ _ _ _ = prepared at h
  rcases prepared with ⟨e, read⟩ | first
  · by_cases ha : e.aborts
    · simp only [ha, ite_true] at h; cases h
    · simp only [ha] at h; cases h
      exact fun address hmem => absurd hmem (hnone address)
  dsimp only at h
  have hstart : CreatedRead first.state := fun address hmem =>
    absurd (createdAccounts_prepareFirstFrame hfirst ▸ hmem) (hnone address)
  generalize ht : message.target = place at h
  cases place with
  | none =>
    obtain ⟨⟨evm, used⟩, hrun, h⟩ := bind_ok_iff.mp h
    cases h
    have hrun := createdRead_processCreateMessage hstart (by
      rw [(substate_prepareFirstFrame hfirst).2.2.2]
      exact currentRead_prepareFirstFrame recipient hfirst) hrun
    rw [state_ofFrame]
    exact hrun
  | some _ =>
    obtain ⟨⟨evm, used⟩, hrun, h⟩ := bind_ok_iff.mp h
    cases h
    have hrun := createdRead_processMessage hstart hrun
    rw [state_ofFrame]
    exact hrun

end Message

/-- The steps of a run up to the end of its message give the same output on a block state t... -/
private theorem message_agrees {Meter : Type} [GasMeter Meter] [LawfulGasMeter Meter]
    {env : BlockEnvironment fork} {block other : BlockState} {included : Included}
    {tx : Transaction} {out : TransactionOutput} {target : Address} {bought : TransactionState}
    {message : Message fork} {output : CallOutput} {settled : TransactionState}
    {account : Address → Prop} {slot : Address → Bytes32 → Prop} {code : Hash32 → Prop}
    -- Hypothesis of the step.
    (covers : CoversBlock block account code)
    (hagree : BlockState.AgreesOn account slot code block other)
    (run : TransactionRun Meter env block included tx out target bought message output settled)
    (hs : account included.sender) (hreads : ReadsIn account slot output.state) :
    -- Resulting guarantee.
    messageTarget included.sender
        ((TransactionState.ofBlock other).getAccount included.sender).nonce.toNat tx = .ok target ∧
      -- Resulting guarantee.
      ∃ bought' state', buyGas env (.ofBlock other) included.sender tx = .ok bought' ∧
        -- Resulting guarantee.
        processMessageCall (Meter := Meter) env.chainId.toNat
          { message with reservoir := (allocateGas fork tx included.intrinsicGas).reservoir }
          bought' (startSubstate fork env.coinbase included.sender target tx) tx.authorizations
          (paidWrites included.sender target tx) = .ok { output with state := state' } ∧
        -- Resulting guarantee.
        AgreesOn account slot code output.state state' := by
  obtain ⟨htarget, hbought, hmessage, hout, -, -, -⟩ := run
  have hfresh := AgreesOn.ofBlock hagree
  refine ⟨by rw [hfresh.getAccount_eq (.inr hs)]; exact htarget, ?_⟩
  obtain ⟨bought', hbought', hagreeB⟩ := buyGas_agrees hfresh hs hbought
  have hblockState := blockState_buyGas hbought
  obtain ⟨out', hout', hsame, hagreeO⟩ := processMessageCall_agrees
    (message := { message with
      reservoir := (allocateGas fork tx included.intrinsicGas).reservoir }) covers hagreeB
    (by rw [hblockState]; rfl) ((CodeOrigin.ofBlock block).of_keepsCodeOrigin
      (keepsCodeOrigin_buyGas hbought))
    (recipient_of_transactionMessage (message := message) htarget hmessage)
    hout hreads
  refine ⟨bought', out'.state, hbought', ?_, hagreeO⟩
  rw [← hsame]
  exact hout'

/-! ## Agreement away from one address -/

/-- Two states hold the same writes at every address but `c`, over blocks that agree on the sets. -/
private structure Off (c : Address) (account : Address → Prop) (slot : Address → Bytes32 → Prop)
    (code : Hash32 → Prop) (tx other : TransactionState) : Prop where
  block : BlockState.AgreesOn account slot code tx.blockState other.blockState
  acc : ∀ a, a ≠ c → other.accountWrites[a]? = tx.accountWrites[a]?
  sto : ∀ a, a ≠ c → other.storageWrites[a]? = tx.storageWrites[a]?
  clr : ∀ a, a ≠ c → (a ∈ other.storageClears ↔ a ∈ tx.storageClears)
  cod : other.codeWrites = tx.codeWrites

section Off

variable {c : Address} {account : Address → Prop} {slot : Address → Bytes32 → Prop}
  {code : Hash32 → Prop} {tx other : TransactionState}

private theorem Off.of_agrees (h : AgreesOn account slot code tx other) :
    Off c account slot code tx other :=
  ⟨h.blockState, fun _ _ => by rw [h.tracker.accountWrites],
    fun _ _ => by rw [h.tracker.storageWrites], fun _ _ => by rw [h.tracker.storageClears],
    h.tracker.codeWrites⟩

private theorem Off.optional (h : Off c account slot code tx other) {a : Address} (ne : a ≠ c)
    (ha : account a ∨ a ∈ tx.accountWrites) :
    other.getAccountOptional a = tx.getAccountOptional a := by
  unfold TransactionState.getAccountOptional
  rw [h.acc a ne]
  cases hw : tx.accountWrites[a]? with
  | some x => rfl
  | none =>
    rcases ha with ha | ha
    · exact h.block.account a ha
    · exact absurd ha (by simpa using hw)

private theorem Off.setAccount (h : Off c account slot code tx other) (a : Address)
    (x : Option Account) : Off c account slot code (tx.setAccount a x) (other.setAccount a x) := by
  refine ⟨h.block, fun b hb => ?_, h.sto, h.clr, h.cod⟩
  simp only [TransactionState.setAccount, Std.ExtTreeMap.getElem?_insert]
  rw [h.acc b hb]

private theorem Off.destroyStorage (h : Off c account slot code tx other) (a : Address) :
    Off c account slot code (tx.destroyStorage a) (other.destroyStorage a) := by
  refine ⟨h.block, h.acc, fun b hb => ?_, fun b hb => ?_, h.cod⟩
  · simp only [TransactionState.destroyStorage, Std.ExtTreeMap.getElem?_erase]
    rw [h.sto b hb]
  · simp only [TransactionState.destroyStorage, Std.ExtTreeSet.mem_insert, h.clr b hb]

private theorem Off.destroyAccount (h : Off c account slot code tx other) (a : Address) :
    Off c account slot code (tx.destroyAccount a) (other.destroyAccount a) :=
  (h.destroyStorage a).setAccount a none

private theorem exists_isEmpty_setAccount (t : TransactionState) (a : Address) (x : Account) :
    (t.setAccount a (some x)).accountExistsAndIsEmpty a =
      ((TransactionState.ofBlock ⟨tx.blockState.preState, ∅, ∅, ∅, ∅⟩).setAccount a
        (some x)).accountExistsAndIsEmpty a := by
  unfold TransactionState.accountExistsAndIsEmpty
  rw [TransactionState.getAccountOptional_setAccount_self,
    TransactionState.getAccountOptional_setAccount_self]

/-- A change at an agreed address other than `c` succeeds alike. -/
private theorem Off.modify (h : Off c account slot code tx other) {a : Address} (ne : a ≠ c)
    (ha : account a ∨ a ∈ tx.accountWrites) {f : Account → Except StateError Account}
    {tx' : TransactionState} (run : tx.modifyState fork a f = .ok tx') :
    ∃ other', other.modifyState fork a f = .ok other' ∧ Off c account slot code tx' other' := by
  obtain ⟨x, hf, rfl⟩ := TransactionState.modifyState_eq_ok_iff.mp run
  have hx : f (other.getAccount a) = .ok x := by
    unfold TransactionState.getAccount at hf ⊢
    rw [h.optional ne ha]; exact hf
  refine ⟨_, TransactionState.modifyState_eq_ok_iff.mpr ⟨x, hx, rfl⟩, ?_⟩
  have base : Off c account slot code ((tx.recordAccountRead a).setAccount a (some x))
      ((other.recordAccountRead a).setAccount a (some x)) :=
    Off.setAccount (tx := tx.recordAccountRead a) (other := other.recordAccountRead a)
      ⟨h.block, h.acc, h.sto, h.clr, h.cod⟩ a (some x)
  rw [exists_isEmpty_setAccount (tx := tx) (other.recordAccountRead a),
    exists_isEmpty_setAccount (tx := tx) (tx.recordAccountRead a)]
  split
  · exact base.destroyAccount a
  · exact base

/-- A change at `c` itself, whatever it is on each side, keeps the agreement away from `c`. -/
private theorem away_modify {a : Address} {f : Account → Except StateError Account}
    {tx' : TransactionState} (run : tx.modifyState fork a f = .ok tx') :
    tx'.blockState = tx.blockState ∧ tx'.codeWrites = tx.codeWrites ∧ ∀ b, b ≠ a →
      tx'.accountWrites[b]? = tx.accountWrites[b]? ∧
      tx'.storageWrites[b]? = tx.storageWrites[b]? ∧
      (b ∈ tx'.storageClears ↔ b ∈ tx.storageClears) := by
  obtain ⟨x, -, rfl⟩ := TransactionState.modifyState_eq_ok_iff.mp run
  split
  · refine ⟨rfl, rfl, fun b hb => ?_⟩
    simp [TransactionState.destroyAccount, TransactionState.destroyStorage,
      TransactionState.setAccount, TransactionState.recordAccountRead,
      Std.ExtTreeMap.getElem?_insert, Std.ExtTreeMap.getElem?_erase, Ne.symm hb]
  · refine ⟨rfl, rfl, fun b hb => ?_⟩
    simp [TransactionState.setAccount, TransactionState.recordAccountRead,
      Std.ExtTreeMap.getElem?_insert, Ne.symm hb]

private theorem Off.modify_self (h : Off c account slot code tx other)
    {f g : Account → Except StateError Account} {tx' other' : TransactionState}
    (run : tx.modifyState fork c f = .ok tx') (run' : other.modifyState fork c g = .ok other') :
    Off c account slot code tx' other' := by
  obtain ⟨b, k, w⟩ := away_modify run
  obtain ⟨b', k', w'⟩ := away_modify run'
  exact ⟨by rw [b, b']; exact h.block, fun a ha => by rw [(w a ha).1, (w' a ha).1, h.acc a ha],
    fun a ha => by rw [(w a ha).2.1, (w' a ha).2.1, h.sto a ha],
    fun a ha => by rw [(w a ha).2.2, (w' a ha).2.2, h.clr a ha], by rw [k, k', h.cod]⟩

private def deleteMarkedAccounts (fork : Fork) (state : TransactionState)
    (marked : Std.ExtTreeSet Address) : Except StateError TransactionState :=
  marked.foldlM (init := state) fun state address =>
    if fork ≥ .glamsterdam then state.clearAccountPreservingBalance fork address
    else pure (state.destroyAccount address)

/-- The deletions of marked accounts, none of them `c`, succeed alike. -/
private theorem Off.deleteMarked {marked : Std.ExtTreeSet Address} {tx' : TransactionState}
    -- Hypothesis of the step.
    (h : Off c account slot code tx other)
    -- Required premise.
    (hm : ∀ a ∈ marked, a ≠ c ∧ account a)
    (run : marked.foldlM (init := tx) (fun state address =>
      if fork ≥ .glamsterdam then state.clearAccountPreservingBalance fork address
      else pure (state.destroyAccount address)) = .ok tx') :
    -- Resulting guarantee.
    ∃ other', marked.foldlM (init := other) (fun state address =>
      if fork ≥ .glamsterdam then state.clearAccountPreservingBalance fork address
      else pure (state.destroyAccount address)) = .ok other' ∧
      -- Resulting guarantee.
      Off c account slot code tx' other' := by
  rw [Std.ExtTreeSet.foldlM_eq_foldlM_toList] at run ⊢
  have hm' : ∀ a ∈ marked.toList, a ≠ c ∧ account a := fun a ha =>
    hm a (Std.ExtTreeSet.mem_toList.mp ha)
  generalize marked.toList = l at run hm' ⊢
  induction l generalizing tx other with
  | nil => cases run; exact ⟨other, rfl, h⟩
  | cons a l ih =>
    rw [List.foldlM_cons] at run ⊢
    obtain ⟨mid, hmid, run⟩ := bind_ok_iff.mp run
    have ⟨ne, ha⟩ := hm' a (by simp)
    have step : ∃ mid', (if fork ≥ .glamsterdam then other.clearAccountPreservingBalance fork a
        else pure (other.destroyAccount a)) = .ok mid' ∧ Off c account slot code mid mid' := by
      by_cases g : fork ≥ .glamsterdam
      · simp only [g, ↓reduceIte] at hmid ⊢
        exact (h.destroyStorage a).modify ne (.inl ha) hmid
      · simp only [g, ↓reduceIte] at hmid ⊢
        cases hmid
        exact ⟨_, rfl, h.destroyAccount a⟩
    obtain ⟨mid', hmid', h'⟩ := step
    obtain ⟨o, ho, hoff⟩ := ih h' run fun b hb => hm' b (by simp [hb])
    exact ⟨o, by rw [hmid']; exact ho, hoff⟩

end Off

end

section
variable {fork : Fork}

/-- Whether an account is empty in the sense of EIP-161. -/
private def dead (x : Account) : Bool :=
  x.nonce = 0 && x.codeHash = EMPTY_CODE_HASH && x.balance = 0

/-- The account `x` with `fee` more wei. -/
private def paid (x : Account) (fee : Nat) : Account :=
  { x with balance := x.balance + BitVec.ofNat 256 fee }

/-- What a run does to the beneficiary `c` whose account its code never touches. -/
private structure Tip (c : Address) (fee : Nat) (block : BlockState) (t : TransactionState) :
    Prop where
  fits : ((TransactionState.ofBlock block).getAccount c).balance.toNat + fee < 2 ^ 256
  acct : t.getAccountOptional c =
    if dead (paid ((TransactionState.ofBlock block).getAccount c) fee) then none
    else some (paid ((TransactionState.ofBlock block).getAccount c) fee)
  sto : ∀ k, t.getStorage c k =
    if dead (paid ((TransactionState.ofBlock block).getAccount c) fee) then 0
    else (TransactionState.ofBlock block).getStorage c k

/-- Two states with the same writes at `a`, over the same block. -/
private def Same (a : Address) (t t' : TransactionState) : Prop :=
  t'.getAccountOptional a = t.getAccountOptional a ∧ ∀ k, t'.getStorage a k = t.getStorage a k

private theorem Same.trans {a : Address} {t u v : TransactionState} (h : Same a t u)
    (k : Same a u v) :
    Same a t v := ⟨k.1.trans h.1, fun i => (k.2 i).trans (h.2 i)⟩

private theorem same_of_fields {a : Address} {t t' : TransactionState}
    (b : t'.blockState = t.blockState)
    (h : t'.accountWrites[a]? = t.accountWrites[a]? ∧ t'.storageWrites[a]? = t.storageWrites[a]? ∧
      (a ∈ t'.storageClears ↔ a ∈ t.storageClears)) : Same a t t' := by
  refine ⟨?_, fun k => ?_⟩
  · unfold TransactionState.getAccountOptional; rw [h.1, b]
  · unfold TransactionState.getStorage StorageMap.slot; rw [h.2.1, b]; simp only [h.2.2]

private theorem same_modify {a c : Address} (ne : c ≠ a) {t t' : TransactionState}
    {f : Account → Except StateError Account} (run : t.modifyState fork a f = .ok t') :
    Same c t t' := by
  obtain ⟨b, -, w⟩ := away_modify run
  exact same_of_fields b (w c ne)

private theorem same_destroyStorage {a c : Address} (ne : c ≠ a) (t : TransactionState) :
    Same c t (t.destroyStorage a) :=
  ⟨rfl, fun k => TransactionState.getStorage_destroyStorage_of_ne t ne k⟩

private theorem same_destroyAccount {a c : Address} (ne : c ≠ a) (t : TransactionState) :
    Same c t (t.destroyAccount a) :=
  ⟨by rw [TransactionState.getAccountOptional_destroyAccount]; simp [ne],
    fun k => by rw [TransactionState.getStorage_destroyAccount]; simp [ne]⟩

private theorem same_deleteMarked {c : Address} {marked : Std.ExtTreeSet Address} (hc : c ∉ marked)
    {t t' : TransactionState}
    (run : marked.foldlM (init := t) (fun state address =>
      if fork ≥ .glamsterdam then state.clearAccountPreservingBalance fork address
      else pure (state.destroyAccount address)) = .ok t') :
    Same c t t' := by
  rw [Std.ExtTreeSet.foldlM_eq_foldlM_toList] at run
  have hm : ∀ a ∈ marked.toList, c ≠ a := fun a ha e =>
    hc (e ▸ Std.ExtTreeSet.mem_toList.mp ha)
  generalize marked.toList = l at run hm
  induction l generalizing t with
  | nil => cases run; exact ⟨rfl, fun _ => rfl⟩
  | cons a l ih =>
    rw [List.foldlM_cons] at run
    obtain ⟨mid, hmid, run⟩ := bind_ok_iff.mp run
    have ne := hm a (by simp)
    refine Same.trans ?_ (ih run fun b hb => hm b (by simp [hb]))
    by_cases g : fork ≥ .glamsterdam
    · simp only [g, ↓reduceIte] at hmid
      exact (same_destroyStorage ne t).trans (same_modify ne hmid)
    · simp only [g, ↓reduceIte] at hmid
      cases hmid
      exact same_destroyAccount ne t

private theorem getAccount_of_optional {a b : TransactionState} {x : Address}
    (h : a.getAccountOptional x = b.getAccountOptional x) : a.getAccount x = b.getAccount x := by
  unfold TransactionState.getAccount; rw [h]

/-- From Paris, a credit of ether leaves the credited account, or none when it stays empty. -/
private theorem credit_self (hfork : .paris ≤ fork) {t t' : TransactionState} {c : Address}
    {fee : Nat}
    (h : creditEther fork t c fee = .ok t') :
    (t.getAccount c).balance.toNat + fee < 2 ^ 256 ∧
    t'.getAccountOptional c =
      (if dead (paid (t.getAccount c) fee) then none else some (paid (t.getAccount c) fee)) ∧
    ∀ k, t'.getStorage c k = if dead (paid (t.getAccount c) fee) then 0 else t.getStorage c k := by
  obtain ⟨lt, h⟩ := creditEther_eq_ok h
  obtain ⟨x, hx, rfl⟩ := TransactionState.modifyState_eq_ok_iff.mp h
  have hb : (BitVec.ofNat 256 fee).toNat = fee := by simp [Nat.mod_eq_of_lt lt]
  by_cases fit : (t.getAccount c).balance.toNat + (BitVec.ofNat 256 fee).toNat < 2 ^ 256
  · simp only [Account.credit, fit, ↓reduceIte, Except.ok.injEq] at hx
    subst hx
    rw [hb] at fit
    have e : ((t.recordAccountRead c).setAccount c (some (paid (t.getAccount c) fee))
        ).accountExistsAndIsEmpty c = dead (paid (t.getAccount c) fee) := by
      unfold TransactionState.accountExistsAndIsEmpty
      rw [TransactionState.getAccountOptional_setAccount_self]
      rfl
    refine ⟨fit, ?_⟩
    have g : decide (fork ≥ .paris) = true := decide_eq_true hfork
    change TransactionState.getAccountOptional (if (decide (fork ≥ .paris) &&
      ((t.recordAccountRead c).setAccount c (some (paid (t.getAccount c) fee))
        ).accountExistsAndIsEmpty c) = true then _ else _) c = _ ∧ ∀ k,
      TransactionState.getStorage (if (decide (fork ≥ .paris) &&
      ((t.recordAccountRead c).setAccount c (some (paid (t.getAccount c) fee))
        ).accountExistsAndIsEmpty c) = true then _ else _) c k = _
    rw [e, g, Bool.true_and]
    by_cases d : dead (paid (t.getAccount c) fee) = true
    · simp only [d, ↓reduceIte]
      exact ⟨by rw [TransactionState.getAccountOptional_destroyAccount]; simp,
        fun k => by rw [TransactionState.getStorage_destroyAccount]; simp⟩
    · simp only [d, Bool.false_eq_true, ↓reduceIte]
      exact ⟨TransactionState.getAccountOptional_setAccount_self _ _ _, fun k => rfl⟩
  · simp only [Account.credit, fit, ↓reduceIte] at hx
    cases hx

/-- A credit that fits succeeds. -/
private theorem credit_ok {t : TransactionState} {c : Address} {fee : Nat}
    (h : (t.getAccount c).balance.toNat + fee < 2 ^ 256) :
    ∃ t', creditEther fork t c fee = .ok t' := by
  have lt : fee < 2 ^ 256 := by omega
  have hb : (BitVec.ofNat 256 fee).toNat = fee := by simp [Nat.mod_eq_of_lt lt]
  rw [creditEther_of_lt lt]
  exact TransactionState.modifyState_isOk (account := paid (t.getAccount c) fee)
    (by simp only [Account.credit, hb, h, ↓reduceIte]; rfl)

/-- The code of a transaction never touches the address `c`: at the end of its message, `c`... -/
private def Quiet (c : Address) (t : TransactionState) : Prop :=
  ¬ accessedAccount t c ∧ c ∉ t.storageWrites ∧ c ∉ t.storageClears

private theorem quiet_same {c : Address} {t : TransactionState} {block : BlockState}
    (q : Quiet c t) (b : t.blockState = block) : Same c (.ofBlock block) t := by
  refine same_of_fields b ⟨?_, ?_, ?_⟩
  · have := fun h => q.1 (.inr h)
    simpa [TransactionState.ofBlock] using this
  · simpa [TransactionState.ofBlock] using q.2.1
  · simpa [TransactionState.ofBlock] using q.2.2

end

section
variable {fork : Fork}

/-- The settlement and the deletions pay the beneficiary its fee, and do nothing else to it. -/
private theorem tail_tip (hfork : .paris ≤ fork) {env : BlockEnvironment fork} {block : BlockState}
    {s settled final : TransactionState} {sender : Address} {tx : Transaction}
    {gasLeft refund used : Nat} {marked : Std.ExtTreeSet Address}
    -- Hypothesis of the step.
    (same : Same env.coinbase (.ofBlock block) s) (ne : env.coinbase ≠ sender)
    -- Required premise.
    (hm : env.coinbase ∉ marked)
    -- Required premise.
    (settle : settleGas env s sender tx gasLeft refund = .ok (settled, used))
    -- Required premise.
    (del : deleteMarkedAccounts fork settled marked = .ok final) :
    -- Resulting guarantee.
    Tip env.coinbase (priorityFeeOf (baseFeeOf env) used tx) block final := by
  obtain ⟨r, hr, hp, rfl⟩ := settleGas_eq_ok_iff.mp settle
  rw [payBeneficiary_of_paris hfork] at hp
  have s1 := same.trans (same_modify ne (creditEther_eq_ok hr).2)
  obtain ⟨fit, a, b⟩ := credit_self hfork hp
  have s2 := same_deleteMarked hm del
  have ga : r.getAccount env.coinbase = (TransactionState.ofBlock block).getAccount env.coinbase :=
    getAccount_of_optional s1.1
  rw [ga] at fit a b
  refine ⟨fit, s2.1.trans a, fun k => ?_⟩
  rw [s2.2 k, b k, s1.2 k]
  rfl

/-- The settlement and the deletions succeed alike on a state that agrees away from the ben... -/
private theorem tail_off (hfork : .paris ≤ fork) {env : BlockEnvironment fork} {other : BlockState}
    {account : Address → Prop} {slot : Address → Bytes32 → Prop} {code : Hash32 → Prop}
    {s s' settled final : TransactionState} {sender : Address} {tx : Transaction}
    {gasLeft refund used : Nat} {marked : Std.ExtTreeSet Address}
    -- Hypothesis of the step.
    (off : Off env.coinbase account slot code s s')
    -- Required premise.
    (same : Same env.coinbase (.ofBlock other) s') (ne : env.coinbase ≠ sender)
    -- Required premise.
    (hs : account sender) (hm : ∀ a ∈ marked, a ≠ env.coinbase ∧ account a)
    -- Required premise.
    (settle : settleGas env s sender tx gasLeft refund = .ok (settled, used))
    -- Required premise.
    (del : deleteMarkedAccounts fork settled marked = .ok final)
    -- Required premise.
    (fit : ((TransactionState.ofBlock other).getAccount env.coinbase).balance.toNat +
      priorityFeeOf (baseFeeOf env) used tx < 2 ^ 256) :
    -- Resulting guarantee.
    ∃ settled' final', settleGas env s' sender tx gasLeft refund = .ok (settled', used) ∧
      -- Resulting guarantee.
      deleteMarkedAccounts fork settled' marked = .ok final' ∧
      -- Resulting guarantee.
      Off env.coinbase account slot code final final' := by
  obtain ⟨r, hr, hp, rfl⟩ := settleGas_eq_ok_iff.mp settle
  rw [payBeneficiary_of_paris hfork] at hp
  obtain ⟨lt, hr⟩ := creditEther_eq_ok hr
  obtain ⟨r', hr', offR⟩ := off.modify (Ne.symm ne) (.inl hs) hr
  have s1 := same.trans (same_modify ne hr')
  rw [← getAccount_of_optional s1.1] at fit
  obtain ⟨p', hp'⟩ := credit_ok (fork := fork) fit
  have offP := offR.modify_self (creditEther_eq_ok hp).2 (creditEther_eq_ok hp').2
  obtain ⟨f', hf', offF⟩ := offP.deleteMarked hm del
  refine ⟨p', f', settleGas_eq_ok_iff.mpr ⟨r', ?_, ?_, rfl⟩, hf', offF⟩
  · rw [creditEther_of_lt lt]; exact hr'
  · rw [payBeneficiary_of_paris hfork]; exact hp'

/-- From Paris, no account is deleted for being touched, so only the marked ones go. -/
private theorem deleteAccounts_marked {Meter : Type} [GasMeter Meter] [LawfulGasMeter Meter]
    -- Hypothesis of the step.
    (hfork : .paris ≤ fork) {chainId : Nat} {message : Message fork} {state : TransactionState}
    {env : BlockEnvironment fork} {sender target : Address} {tx : Transaction}
    {auths : List Authorization} {paid : Std.ExtTreeSet Address} {output : CallOutput}
    (h : processMessageCall (Meter := Meter) chainId message state
      (startSubstate fork env.coinbase sender target tx) auths paid = .ok output)
    (s : TransactionState) (x : TransactionState) :
    -- Resulting guarantee.
    deleteAccounts fork s { output with state := x } =
      deleteMarkedAccounts fork s output.accountsToDelete := by
  have none : output.touchedAccounts.toList = [] := by
    refine List.eq_nil_iff_forall_not_mem.mpr fun a ha => ?_
    have := touchedAccounts_processMessageCall hfork h a (Std.ExtTreeSet.mem_toList.mp ha)
    simp at this
  unfold deleteAccounts
  dsimp only
  rw [none]
  unfold TransactionState.destroyTouchedEmptyAccounts deleteMarkedAccounts
  simp only [List.foldl_nil, ite_self, bind_pure]

end

section
variable {fork : Fork} {Meter : Type} [GasMeter Meter]

/-! ## Every account whose data a run writes is an account it reads -/

/-- Each address with a written account, a written slot or a wiped storage is read. -/
private def Touch (t : TransactionState) : Prop :=
  ∀ a, a ∈ t.accountWrites ∨ a ∈ t.storageWrites ∨ a ∈ t.storageClears → a ∈ t.accountReads

private theorem Touch.of_away {t t' : TransactionState} {c : Address}
    (w : ∀ a, a ≠ c → a ∈ t.accountWrites ∨ a ∈ t.storageWrites ∨ a ∈ t.storageClears →
      a ∈ t'.accountReads)
    (hc : c ∈ t'.accountReads)
    (h : ∀ b, b ≠ c → t'.accountWrites[b]? = t.accountWrites[b]? ∧
      t'.storageWrites[b]? = t.storageWrites[b]? ∧
      (b ∈ t'.storageClears ↔ b ∈ t.storageClears)) : Touch t' := by
  intro a ha
  by_cases e : a = c
  · exact e ▸ hc
  · obtain ⟨h1, h2, h3⟩ := h a e
    refine w a e ?_
    rw [Std.ExtTreeMap.mem_iff_isSome_getElem?, Std.ExtTreeMap.mem_iff_isSome_getElem?] at ha ⊢
    rwa [h1, h2, h3] at ha

private theorem Touch.modify {t t' : TransactionState} (w : Touch t) {c : Address}
    {f : Account → Except StateError Account} (h : t.modifyState fork c f = .ok t') : Touch t' :=
  .of_away (fun a _ ha => (readsLe_modifyState h).accountReads a (w a ha))
    (TransactionState.mem_accountReads_modifyState h) (away_modify h).2.2

private theorem Touch.congr {t t' : TransactionState} (w : Touch t)
    (h1 : t'.accountWrites = t.accountWrites)
    (h2 : t'.storageWrites = t.storageWrites) (h3 : t'.storageClears = t.storageClears)
    (h4 : ∀ a, a ∈ t.accountReads → a ∈ t'.accountReads) : Touch t' := fun a ha =>
  h4 a (w a (by rwa [h1, h2, h3] at ha))

private theorem Touch.setStorage {t t' : TransactionState} (w : Touch t) {c : Address}
    {key : Bytes32}
    {value : U256} (h : t.setStorage c key value = .ok t') : Touch t' := by
  unfold TransactionState.setStorage at h
  split at h
  · cases h
  cases h
  refine .of_away (t := t) (c := c) (fun a _ ha =>
    (TransactionState.mem_accountReads_recordAccountRead _ _ _).mpr (.inr (w a ha)))
    ((TransactionState.mem_accountReads_recordAccountRead _ _ _).mpr (.inl rfl))
    fun b hb => ⟨rfl, ?_, Iff.rfl⟩
  simp [TransactionState.recordAccountRead, Std.ExtTreeMap.getElem?_insert, Ne.symm hb]

private theorem Touch.setCode {t t' : TransactionState} (w : Touch t) {c : Address}
    {code : ByteArray}
    (h : t.setCode fork c code = .ok t') : Touch t' := by
  unfold TransactionState.setCode at h
  dsimp only at h
  split at h
  · exact w.modify h
  · exact (show Touch { t with codeWrites := t.codeWrites.insert _ code } from w).modify h

private theorem Touch.moveEther {t t' : TransactionState} (w : Touch t) {a b : Address} {v : U256}
    (h : t.moveEther fork a b v = .ok t') : Touch t' := by
  obtain ⟨mid, h1, h2⟩ := bind_ok_iff.mp h
  exact (w.modify h1).modify h2

private theorem Touch.selfdestruct {t t' : TransactionState} (w : Touch t) {a b : Address}
    (h : selfdestructTransfer fork t a b = .ok t') : Touch t' := by
  unfold selfdestructTransfer at h
  split at h
  · obtain ⟨mid, h1, h⟩ := bind_ok_iff.mp h
    split at h
    · exact (w.moveEther h1).modify h
    · cases h
      exact w.moveEther h1
  · obtain ⟨mid, h1, h⟩ := bind_ok_iff.mp h
    exact (w.modify h1).modify h

private theorem Touch.restore {t snapshot : TransactionState} (w : Touch snapshot)
    (h : snapshot.ReadsLe t) : Touch (t.restoreTxState snapshot) :=
  fun a ha => h.accountReads a (w a ha)

private theorem stepRules_touch :
    StepRules fork (fun a b : Evm fork Meter => Touch a.state → Touch b.state) where
  trans hab hbc w := hbc (hab w)
  static h w := w.congr (by rw [h.tracker.rest]; rfl) (by rw [h.tracker.rest]; rfl)
    (by rw [h.tracker.rest]; rfl) h.tracker.accountReads
  sstore _ _ _ _ h w := w.setStorage h
  tstore _ _ _ _ w := w
  log _ hs _ _ _ w := hs ▸ w
  selfdestruct _ _ h w := by
    obtain ⟨⟨-, st, hst⟩, rfl⟩ := finishSelfdestruct_steps h
    exact w.selfdestruct hst
  incrementNonce _ _ _ h w := w.modify h
  incorporate h w := by
    rw [state_incorporateChild]
    exact h w

private theorem touch_entered (hp : .paris ≤ fork) {message : Message fork}
    {state entry : TransactionState} {substate entrySubstate : Substate}
    (h : Entered fork message state substate entry entrySubstate) (w : Touch state) :
    Touch entry := by
  have hstart : startState fork message state = state := by
    unfold startState
    exact ite_eq_right_of_eq_false _ _
      (eq_false fun hlt => absurd (Nat.lt_of_lt_of_le hlt hp) (Nat.lt_irrefl _))
  rcases h with ⟨-, rfl, -⟩ | ⟨-, hm, -⟩
  · rw [hstart]; exact w
  · rw [hstart] at hm; exact w.moveEther hm

private theorem touch_prepareCreation (hp : .paris ≤ fork) {state prepared : TransactionState}
    {c : Address} (h : prepareCreation fork state c = .ok prepared) (w : Touch state) :
    Touch prepared := by
  have le := readsLe_prepareCreation h
  unfold prepareCreation at h
  have hsd : Fork.spuriousDragon ≤ fork := Nat.le_trans (by decide) hp
  simp only [ge_iff_le, hsd, ite_true] at h
  have hm := mapError_ok_iff.mp h
  have hc := TransactionState.mem_accountReads_modifyState hm
  have k := (away_modify hm).2.2
  refine .of_away (t := state) (c := c) (fun a _ ha => le.accountReads a (w a ha)) hc fun b hb => ?_
  obtain ⟨k1, k2, k3⟩ := k b hb
  refine ⟨k1.trans rfl, k2.trans ?_, k3.trans ?_⟩
  · simp [TransactionState.markAccountCreated, TransactionState.destroyStorage,
      Std.ExtTreeMap.getElem?_erase, Ne.symm hb]
  · simp [TransactionState.markAccountCreated, TransactionState.destroyStorage, Ne.symm hb]

private theorem touch_induction [LawfulGasMeter Meter] (hp : .paris ≤ fork) (n : Nat) :
    -- Resulting guarantee.
    (∀ (message : Message fork) (state : TransactionState) (substate : Substate) (meter : Meter)
      -- Hypothesis of the step.
      (held : GasMeter.gasHeld meter ≤ message.gas), message.gas = n →
      ∀ ended, processMessage fork message state substate meter held = .ok ended →
        state.ReadsLe ended.val.state ∧ (Touch state → Touch ended.val.state)) ∧
    (∀ (message : Message fork) (state : TransactionState) (substate : Substate) (meter : Meter)
      (held : GasMeter.gasHeld meter ≤ message.gas), message.gas = n →
      ∀ ended, processCreateMessage fork message state substate meter held = .ok ended →
        state.ReadsLe ended.val.state ∧ (Touch state → Touch ended.val.state)) :=
  have rules := stepRules_readsLe (fork := fork) (Meter := Meter) |>.and stepRules_touch
  have h := rules.processMessage
    (M := fun _ state _ _ ended => state.ReadsLe ended.state ∧ (Touch state → Touch ended.state))
    (fun hentry hrun => by
      have hle := (readsLe_entered hentry).trans hrun.1
      refine ⟨hle.trans (readsLe_rollbackOnError _ _), fun w => ?_⟩
      have wend := hrun.2 (touch_entered hp hentry w)
      unfold rollbackOnError
      split
      · exact w.restore hle
      · exact wend)
    (fun hprep hm hd => by
      have hle := readsLe_prepareCreation hprep
      refine ⟨(hle.trans hm.1).trans (readsLe_depositCode hd), fun w => ?_⟩
      have wend := hm.2 (touch_prepareCreation hp hprep w)
      rcases (depositCode_cases hd).2.2 with hs | hs | hs
      · rw [hs]
        exact w.restore (hle.trans hm.1)
      · rw [hs]
        exact wend
      · exact wend.setCode hs)
    (fun {_ _ _} h => h) n
  h

/-! ## The whole message of a transaction -/

/-- What a message keeps: the block state, the recorded reads, and that every write is read. -/
private def Grows (a b : TransactionState) : Prop :=
  b.blockState = a.blockState ∧ a.ReadsLe b ∧ (Touch a → Touch b)

private theorem Grows.refl (a : TransactionState) : Grows a a := ⟨rfl, .refl a, id⟩

private theorem Grows.trans {a b c : TransactionState} (h : Grows a b) (k : Grows b c) :
    Grows a c := ⟨k.1.trans h.1, h.2.1.trans k.2.1, k.2.2 ∘ h.2.2⟩

private theorem grows_modify {t t' : TransactionState} {c : Address}
    {f : Account → Except StateError Account} (h : t.modifyState fork c f = .ok t') : Grows t t' :=
  ⟨TransactionState.blockState_modifyState h, readsLe_modifyState h, fun w => w.modify h⟩

private theorem grows_buyGas {env : BlockEnvironment fork} {t t' : TransactionState}
    {sender : Address}
    {tx : Transaction} (h : buyGas env t sender tx = .ok t') : Grows t t' := by
  unfold buyGas at h
  obtain ⟨mid, h1, h2⟩ := bind_ok_iff.mp h
  exact (grows_modify h1).trans (grows_modify h2)

private theorem grows_recordAccountRead (s : TransactionState) (a : Address) :
    Grows s (s.recordAccountRead a) :=
  ⟨rfl, ⟨fun x hx => by simp [TransactionState.recordAccountRead, hx], fun _ _ hk => hk⟩,
    fun w => w.congr rfl rfl rfl fun x hx => by simp [TransactionState.recordAccountRead, hx]⟩

private theorem grows_delegate {state state' : TransactionState} {authority : Address}
    {auth : Authorization} {refund : Nat}
    (h : delegate fork state authority auth = .ok (state', refund)) : Grows state state' := by
  unfold delegate at h
  dsimp only at h
  obtain ⟨s1, hs1, h⟩ := bind_ok_iff.mp h
  obtain ⟨s2, hs2, h⟩ := bind_ok_iff.mp h
  cases h
  have h1 : Grows state s1 :=
    ⟨TransactionState.blockState_setCode hs1, readsLe_setCode hs1, fun w => w.setCode hs1⟩
  exact h1.trans (grows_modify hs2)

private theorem grows_payAuthorization {acc paid : Delegations Meter} {authority : Address}
    {auth : Authorization}
    (h : payAuthorization fork acc authority auth = .ok paid) : paid.state = acc.state := by
  unfold payAuthorization at h
  split at h
  · obtain ⟨_, -, h⟩ := bind_ok_iff.mp h
    cases h
    rfl
  · cases h
    rfl

private theorem grows_applyAuthorization {chainId : Nat} {acc mid : Delegations Meter}
    {auth : Authorization}
    (h : applyAuthorization fork chainId acc auth = .ok mid) : Grows acc.state mid.state := by
  unfold applyAuthorization at h
  split at h
  · split at h
    · dsimp only at h
      obtain ⟨ok, -, h⟩ := bind_ok_iff.mp h
      split at h
      · obtain ⟨paid', hpaid, h⟩ := bind_ok_iff.mp h
        obtain ⟨⟨st, r⟩, hdel, h⟩ := bind_ok_iff.mp h
        cases h
        have hp := grows_payAuthorization (mapError_ok_iff.mp hpaid)
        exact (grows_recordAccountRead _ _).trans
          (hp ▸ grows_delegate (mapError_ok_iff.mp hdel))
      · cases h
        exact grows_recordAccountRead _ _
    · cases h
      exact .refl _
  · cases h
    exact .refl _

private theorem grows_applyAuthorizations {chainId : Nat} {state : TransactionState}
    {accessed : Std.ExtTreeSet Address} {meter : Meter} {paid : Std.ExtTreeSet Address}
    {auths : List Authorization} {done : Delegations Meter}
    (h : applyAuthorizations fork chainId state accessed meter paid auths = .ok done) :
    Grows state done.state := by
  unfold applyAuthorizations at h
  have go : ∀ (xs : List Authorization) (acc : Delegations Meter),
      Grows state acc.state → xs.foldlM (applyAuthorization fork chainId) acc = .ok done →
      Grows state done.state := by
    intro xs
    induction xs with
    | nil => intro acc h0 h; cases h; exact h0
    | cons auth rest ih =>
      intro acc h0 h
      rw [List.foldlM_cons] at h
      obtain ⟨mid, hmid, hrest⟩ := bind_ok_iff.mp h
      exact ih mid (h0.trans (grows_applyAuthorization hmid)) hrest
  exact go auths { state, accessed, refund := 0, meter, paidWrites := paid, delegated := ∅ }
    (.refl state) h

private theorem grows_prepareFirstFrame {chainId : Nat} {message : Message fork}
    {state : TransactionState} {substate : Substate} {auths : List Authorization}
    {paid : Std.ExtTreeSet Address} {first : FirstFrame fork Meter}
    (h : prepareFirstFrame (Meter := Meter) chainId message state substate auths paid =
      .ok first) : Grows state first.state :=
  prepareFirstFrame_state_of (P := Grows state) (.refl state)
    (fun _ hdone => grows_applyAuthorizations hdone)
    (fun s a hs => hs.trans (grows_recordAccountRead s a)) h

private theorem grows_processMessageCall [LawfulGasMeter Meter] (hp : .paris ≤ fork)
    {chainId : Nat} {message : Message fork}
    {state : TransactionState} {substate : Substate} {auths : List Authorization}
    {paid : Std.ExtTreeSet Address} {output : CallOutput}
    (h : processMessageCall (Meter := Meter) chainId message state substate auths paid =
      .ok output) : Grows state output.state := by
  rw [processMessageCall_unfold] at h
  generalize hfirst : prepareFirstFrame (Meter := Meter) _ _ _ _ _ _ = prepared at h
  rcases prepared with ⟨e, read⟩ | first
  · by_cases ha : e.aborts
    · simp only [ha, ite_true] at h; cases h
    · simp only [ha] at h; cases h
      have le := readsLe_prepareFirstFrame_error hfirst
      exact ⟨rfl, ⟨le.accountReads, le.storageReads⟩, fun w => w.congr rfl rfl rfl le.accountReads⟩
  dsimp only at h
  refine (grows_prepareFirstFrame hfirst).trans ?_
  generalize ht : message.target = place at h
  cases place with
  | none =>
    obtain ⟨⟨evm, used⟩, hrun, h⟩ := bind_ok_iff.mp h
    cases h
    rw [state_ofFrame]
    exact ⟨blockState_processCreateMessage hrun, readsLe_processCreateMessage hrun,
      ((touch_induction hp _).2 _ _ _ _ _ rfl _ hrun).2⟩
  | some _ =>
    obtain ⟨⟨evm, used⟩, hrun, h⟩ := bind_ok_iff.mp h
    cases h
    rw [state_ofFrame]
    exact ⟨blockState_processMessage hrun, readsLe_processMessage hrun,
      ((touch_induction hp _).1 _ _ _ _ _ rfl _ hrun).2⟩

private theorem touch_ofBlock (block : BlockState) : Touch (.ofBlock block) := by
  intro a ha
  simp [TransactionState.ofBlock] at ha

end

section
variable {fork : Fork} {Meter : Type} [GasMeter Meter] [LawfulGasMeter Meter]

/-- The code of the transaction does not read the account `env.coinbase`: at the end of its... -/
private def Calm (Meter : Type) [GasMeter Meter] [LawfulGasMeter Meter]
    (env : BlockEnvironment fork)
    (block : BlockState) (included : Included) (tx : Transaction) (out : TransactionOutput) :
    Prop :=
  ∀ target bought message output settled,
    TransactionRun Meter env block included tx out target bought message output settled →
      env.coinbase ∉ output.state.accountReads

/-- What holds at the end of the message of a transaction. -/
private theorem message_facts (hd : .dencun ≤ fork) {env : BlockEnvironment fork}
    {block : BlockState} {included : Included} {tx : Transaction} {out : TransactionOutput}
    {target : Address} {bought : TransactionState} {message : Message fork} {output : CallOutput}
    {settled : TransactionState}
    -- Hypothesis of the step.
    (run : TransactionRun Meter env block included tx out target bought message output settled) :
    -- Resulting guarantee.
    included.sender ∈ output.state.accountReads ∧ output.state.blockState = block ∧
      -- Resulting guarantee.
      Touch output.state ∧ (∀ a ∈ output.accountsToDelete, a ∈ output.state.accountReads) ∧
      -- Resulting guarantee.
      ∀ s x, deleteAccounts fork s { output with state := x } =
        deleteMarkedAccounts fork s output.accountsToDelete := by
  have hp : Fork.paris ≤ fork := Nat.le_trans (by decide) hd
  obtain ⟨htarget, hbought, hmessage, hout, -, -, -⟩ := run
  have g := (grows_buyGas hbought).trans (grows_processMessageCall hp hout)
  have hsender : included.sender ∈ bought.accountReads := by
    unfold buyGas at hbought
    obtain ⟨mid, h1, h2⟩ := bind_ok_iff.mp hbought
    exact TransactionState.mem_accountReads_modifyState h2
  have hcreated : bought.createdAccounts = ∅ := by
    unfold buyGas at hbought
    obtain ⟨mid, hmid, hfee⟩ := bind_ok_iff.mp hbought
    rw [TransactionState.createdAccounts_modifyState hfee,
      TransactionState.createdAccounts_modifyState hmid]
    rfl
  have hcr := createdRead_processMessageCall (message := { message with
      reservoir := (allocateGas fork tx included.intrinsicGas).reservoir }) (fun a ha => by
    rw [hcreated] at ha
    simp at ha)
    (recipient_of_transactionMessage (message := message) htarget hmessage) hout
  exact ⟨(grows_processMessageCall hp hout).2.1.accountReads _ hsender, g.1,
    g.2.2 (touch_ofBlock block), fun a ha => hcr a
      (accountsToDelete_processMessageCall hd hout (by simp) a ha),
    fun s x => deleteAccounts_marked hp hout s x⟩

private theorem same_of_unread {c : Address} {t : TransactionState} {block : BlockState}
    (b : t.blockState = block) (w : Touch t) (q : c ∉ t.accountReads) :
    Same c (.ofBlock block) t := by
  refine same_of_fields b ⟨?_, ?_, ?_⟩
  · have := fun h => q (w c (.inl h))
    simpa [TransactionState.ofBlock] using this
  · have := fun h => q (w c (.inr (.inl h)))
    simpa [TransactionState.ofBlock] using this
  · have := fun h => q (w c (.inr (.inr h)))
    simpa [TransactionState.ofBlock] using this

/-- A run whose code does not read the beneficiary pays it the fee, and does nothing else to it. -/
private theorem run_tip (hd : .dencun ≤ fork) {env : BlockEnvironment fork}
    {block : BlockState} {included : Included} {tx : Transaction} {out : TransactionOutput}
    (h : runTransaction Meter env block included tx = .ok out)
    (calm : Calm Meter env block included tx out) :
    Tip env.coinbase (priorityFeeOf (baseFeeOf env) out.gasUsed tx) block out.state := by
  have hp : Fork.paris ≤ fork := Nat.le_trans (by decide) hd
  obtain ⟨target, bought, message, output, settled, run⟩ := runTransaction_eq_ok h
  have q := calm _ _ _ _ _ run
  obtain ⟨hs, hb, ht, hm, del⟩ := message_facts hd run
  obtain ⟨-, -, -, -, -, hsettle, hdel⟩ := run
  exact tail_tip hp (same_of_unread hb ht q) (fun e => q (e ▸ hs)) (fun e => q (hm _ e)) hsettle
    ((del settled output.state).symm.trans hdel)

/-- A transaction whose code does not read the beneficiary runs alike on a block state that... -/
private theorem run_on_other (hd : .dencun ≤ fork) {env : BlockEnvironment fork}
    {block other : BlockState} {included : Included} {tx : Transaction} {out : TransactionOutput}
    {account : Address → Prop} {slot : Address → Bytes32 → Prop} {code : Hash32 → Prop}
    -- Hypothesis of the step.
    (covers : CoversBlock block account code)
    (hagree : BlockState.AgreesOn account slot code block other)
    -- Required premise.
    (h : runTransaction Meter env block included tx = .ok out)
    (calm : Calm Meter env block included tx out)
    (hreads : ∀ target bought message output settled,
      TransactionRun Meter env block included tx out target bought message output settled →
        ReadsIn account slot output.state)
    -- Required premise.
    (fit : ((TransactionState.ofBlock other).getAccount env.coinbase).balance.toNat +
      priorityFeeOf (baseFeeOf env) out.gasUsed tx < 2 ^ 256) :
    -- Resulting guarantee.
    ∃ out', runTransaction Meter env other included tx = .ok out' ∧
      -- Resulting guarantee.
      out' = { out with state := out'.state } ∧
      -- Resulting guarantee.
      Calm Meter env other included tx out' ∧
      -- Resulting guarantee.
      Off env.coinbase account slot code out.state out'.state := by
  have hp : Fork.paris ≤ fork := Nat.le_trans (by decide) hd
  rw [runTransaction_unfold] at h
  obtain ⟨target, htarget, h⟩ := bind_ok_iff.mp h
  obtain ⟨bought, hbought, h⟩ := bind_ok_iff.mp h
  obtain ⟨message, hmessage, h⟩ := bind_ok_iff.mp h
  obtain ⟨output, hout, h⟩ := bind_ok_iff.mp h
  obtain ⟨⟨settled, used⟩, hsettle, h⟩ := bind_ok_iff.mp h
  obtain ⟨final, hfinal, h⟩ := bind_ok_iff.mp h
  cases h
  have hbought := mapError_ok_iff.mp hbought
  have hsettle := mapError_ok_iff.mp hsettle
  have hfinal := mapError_ok_iff.mp hfinal
  have run : TransactionRun Meter env block included tx ⟨final, used,
      transactionBlockGas fork included.sender tx (output.gasLeft + output.reservoir)
        output.refund output.stateGasUsed, output.logs, output.simulatedLogs, output.error,
      output.output, gasUsed fork included.sender tx (output.gasLeft + output.reservoir) 0,
      refundOf fork (tx.gas.toNat - (output.gasLeft + output.reservoir)) output.refund⟩
      target bought message output settled :=
    ⟨htarget, hbought, hmessage, hout, rfl, hsettle, hfinal⟩
  have q := calm _ _ _ _ _ run
  have hr := hreads _ _ _ _ _ run
  obtain ⟨hs, hb, ht, hm, del⟩ := message_facts hd run
  have ne : env.coinbase ≠ included.sender := fun e => q (e ▸ hs)
  obtain ⟨htarget', bought', s', hbought', hout', agree⟩ :=
    message_agrees covers hagree run (hr.account _ hs) hr
  have q' : env.coinbase ∉ s'.accountReads := by rw [agree.tracker.accountReads]; exact q
  have g' := (grows_buyGas hbought').trans (grows_processMessageCall hp hout')
  have same' : Same env.coinbase (.ofBlock other) s' :=
    same_of_unread g'.1 (g'.2.2 (touch_ofBlock other)) q'
  obtain ⟨settled', final', hsettle', hfinal', off⟩ := tail_off hp (.of_agrees agree) same' ne
    (hr.account _ hs) (fun a ha => ⟨fun e => q (e ▸ hm a ha), hr.account _ (hm a ha)⟩) hsettle
    ((del settled output.state).symm.trans hfinal) fit
  have hfinal' := (del settled' s').trans hfinal'
  let out' : TransactionOutput := ⟨final', used,
    transactionBlockGas fork included.sender tx (output.gasLeft + output.reservoir)
      output.refund output.stateGasUsed, output.logs, output.simulatedLogs, output.error,
    output.output, gasUsed fork included.sender tx (output.gasLeft + output.reservoir) 0,
    refundOf fork (tx.gas.toNat - (output.gasLeft + output.reservoir)) output.refund⟩
  refine ⟨out', ?_, rfl, ?_, off⟩
  · rw [runTransaction_unfold]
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
    rw [hfinal']
    rfl
  · intro t2 b2 m2 o2 st2 run2
    have run' : TransactionRun Meter env other included tx out' target bought' message
        { output with state := s' } settled' :=
      ⟨htarget', hbought', hmessage, hout', rfl, hsettle', hfinal'⟩
    obtain ⟨-, -, -, rfl, -⟩ := run'.unique run2
    exact q'

end

section
variable {fork : Fork} {Meter : Type} [GasMeter Meter] [LawfulGasMeter Meter]

/-- The block state after a transaction whose run ends in `t`. -/
abbrev next (t : TransactionState) : BlockState := t.incorporateTxIntoBlock.blockState

private theorem next_account (t : TransactionState) (x : Address) :
    (TransactionState.ofBlock (next t)).getAccountOptional x = t.getAccountOptional x :=
  TransactionState.getAccountOptional_incorporateTxIntoBlock t x

private theorem next_storage (t : TransactionState) (x : Address) (k : Bytes32) :
    (TransactionState.ofBlock (next t)).getStorage x k = t.getStorage x k :=
  TransactionState.getStorage_incorporateTxIntoBlock t x k

private theorem next_code (t : TransactionState) (h : Hash32) :
    (TransactionState.ofBlock (next t)).getCode h = t.getCode h :=
  TransactionState.getCode_incorporateTxIntoBlock t h

private theorem next_getAccount (t : TransactionState) (x : Address) :
    (TransactionState.ofBlock (next t)).getAccount x = t.getAccount x :=
  getAccount_of_optional (next_account t x)

/-! ### A look-up through the writes of a run -/

private theorem account_unwritten {t : TransactionState} {block : BlockState}
    (b : t.blockState = block)
    {x : Address} (h : x ∉ t.accountWrites) :
    t.getAccountOptional x = (TransactionState.ofBlock block).getAccountOptional x := by
  subst b
  have : t.accountWrites[x]? = none := by simpa using h
  unfold TransactionState.getAccountOptional
  rw [this]
  simp [TransactionState.ofBlock]

private theorem storage_unwritten {t : TransactionState} {block : BlockState}
    (b : t.blockState = block)
    {x : Address} {k : Bytes32} (h : ¬ (t.storageWrites.slot x k).isSome)
    (h' : x ∉ t.storageClears) :
    t.getStorage x k = (TransactionState.ofBlock block).getStorage x k := by
  subst b
  have : t.storageWrites.slot x k = none := by simpa using h
  unfold TransactionState.getStorage
  rw [this]
  simp [TransactionState.ofBlock, StorageMap.slot, h']
  rfl

private theorem storage_cleared {t : TransactionState}
    {x : Address} {k : Bytes32} (h : ¬ (t.storageWrites.slot x k).isSome)
    (h' : x ∈ t.storageClears) : t.getStorage x k = 0 := by
  have : t.storageWrites.slot x k = none := by simpa using h
  unfold TransactionState.getStorage
  rw [this]
  simp [h']

private theorem code_cases (t : TransactionState) {block : BlockState} (b : t.blockState = block)
    (h : Hash32) : t.getCode h = if h = EMPTY_CODE_HASH then .ok .empty else
      match t.codeWrites[h]? with
      | some c => .ok c
      | none => (TransactionState.ofBlock block).getCode h := by
  subst b
  unfold TransactionState.getCode
  by_cases e : h = EMPTY_CODE_HASH
  · simp [e]
  · simp only [e, ↓reduceIte]
    cases t.codeWrites[h]? <;> simp [TransactionState.ofBlock]

/-! ### The block state under a run -/

private theorem run_block (hd : .dencun ≤ fork) {env : BlockEnvironment fork}
    {block : BlockState} {included : Included} {tx : Transaction} {out : TransactionOutput}
    (h : runTransaction Meter env block included tx = .ok out) : out.state.blockState = block := by
  have hp : Fork.paris ≤ fork := Nat.le_trans (by decide) hd
  obtain ⟨target, bought, message, output, settled, run⟩ := runTransaction_eq_ok h
  obtain ⟨-, hb, -, -, -⟩ := message_facts hd run
  obtain ⟨-, -, -, -, -, hs, hdel⟩ := run
  obtain ⟨r, hr, hpay, -⟩ := settleGas_eq_ok_iff.mp hs
  rw [payBeneficiary_of_paris hp] at hpay
  rw [blockState_deleteAccounts hdel,
    TransactionState.blockState_modifyState (creditEther_eq_ok hpay).2,
    TransactionState.blockState_modifyState (creditEther_eq_ok hr).2, hb]

/-! ### The beneficiary -/

private theorem dead_eq {x : Account} (h : dead x = true) : x = EMPTY_ACCOUNT := by
  obtain ⟨n, b, c⟩ := x
  simp only [dead, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
  rfl

private theorem Tip.getAccount {c : Address} {fee : Nat} {block : BlockState} {t : TransactionState}
    (h : Tip c fee block t) :
    t.getAccount c = paid ((TransactionState.ofBlock block).getAccount c) fee := by
  unfold TransactionState.getAccount
  rw [h.acct]
  split
  · rename_i d
    exact (dead_eq d).symm
  · rfl

private theorem paid_balance {x : Account} {fee : Nat} (h : x.balance.toNat + fee < 2 ^ 256) :
    (paid x fee).balance.toNat = x.balance.toNat + fee := by
  have : (BitVec.ofNat 256 fee).toNat = fee := by simp; omega
  simp only [paid, BitVec.toNat_add, this]
  exact Nat.mod_eq_of_lt h

private theorem paid_comm (x : Account) (p q : Nat) : paid (paid x p) q = paid (paid x q) p := by
  simp only [paid, BitVec.add_assoc, BitVec.add_comm (BitVec.ofNat 256 p)]

private theorem dead_of_paid {x : Account} {fee : Nat} (h : x.balance.toNat + fee < 2 ^ 256)
    (d : dead (paid x fee) = true) : dead x = true := by
  have e := dead_eq d
  have hb := paid_balance h
  rw [e] at hb
  have z : (EMPTY_ACCOUNT : Account).balance.toNat = 0 := rfl
  have hz : x.balance = 0 := BitVec.eq_of_toNat_eq (by rw [z] at hb; simp; omega)
  simp only [dead, paid, Bool.and_eq_true, decide_eq_true_eq] at d ⊢
  exact ⟨⟨of_decide_eq_true d.1.1, of_decide_eq_true d.1.2⟩, hz⟩

/-- An empty account has no storage. -/
private def Clean (c : Address) (block : BlockState) : Prop :=
  dead ((TransactionState.ofBlock block).getAccount c) = true →
    ∀ k, (TransactionState.ofBlock block).getStorage c k = 0

private theorem Tip.storage {c : Address} {fee : Nat} {block : BlockState} {t : TransactionState}
    (h : Tip c fee block t) (clean : Clean c block) (k : Bytes32) :
    t.getStorage c k = (TransactionState.ofBlock block).getStorage c k := by
  rw [h.sto k]
  split
  · rename_i d
    exact (clean (dead_of_paid h.fits d) k).symm
  · rfl

private theorem Tip.clean {c : Address} {fee : Nat} {block : BlockState} {t : TransactionState}
    (h : Tip c fee block t) (clean : Clean c block) : Clean c (next t) := by
  intro d k
  rw [next_getAccount, h.getAccount] at d
  rw [next_storage, h.storage clean k]
  exact clean (dead_of_paid h.fits d) k

end

section
variable {fork : Fork} {Meter : Type} [GasMeter Meter] [LawfulGasMeter Meter]

/-- Nothing that the run ending in `s` writes, the beneficiary `c` apart, is read or writte... -/
private def Free (c : Address) (s t : TransactionState) : Prop :=
  (∀ x, x ≠ c → x ∈ s.accountWrites → ¬ accessedAccount t x) ∧
  ∀ x k, (s.storageWrites.slot x k).isSome ∨ x ∈ s.storageClears → ¬ accessedSlot t x k

/-- The block state `B` is `B0` with the writes of the runs `o i`, for `i` in `l`, and with... -/
private structure Merged (c : Address) (o : Nat → TransactionState) (f : Nat → Nat)
    (B0 : BlockState)
    (l : List Nat) (B : BlockState) : Prop where
  accW : ∀ x, x ≠ c → ∀ i ∈ l, x ∈ (o i).accountWrites →
    (TransactionState.ofBlock B).getAccountOptional x = (o i).getAccountOptional x
  accN : ∀ x, x ≠ c → (∀ i ∈ l, x ∉ (o i).accountWrites) →
    (TransactionState.ofBlock B).getAccountOptional x =
      (TransactionState.ofBlock B0).getAccountOptional x
  stoW : ∀ x k, x ≠ c → ∀ i ∈ l, ((o i).storageWrites.slot x k).isSome →
    (TransactionState.ofBlock B).getStorage x k = (o i).getStorage x k
  stoC : ∀ x k, x ≠ c → (∀ i ∈ l, ¬ ((o i).storageWrites.slot x k).isSome) →
    (∃ i ∈ l, x ∈ (o i).storageClears) → (TransactionState.ofBlock B).getStorage x k = 0
  stoN : ∀ x k, (x ≠ c → ∀ i ∈ l, ¬ ((o i).storageWrites.slot x k).isSome) →
    (x ≠ c → ∀ i ∈ l, x ∉ (o i).storageClears) →
    (TransactionState.ofBlock B).getStorage x k = (TransactionState.ofBlock B0).getStorage x k
  codW : ∀ h, h ≠ EMPTY_CODE_HASH → ∀ i ∈ l, ∀ d, (o i).codeWrites[h]? = some d →
    (TransactionState.ofBlock B).getCode h = .ok d
  codN : ∀ h, (∀ i ∈ l, (o i).codeWrites[h]? = none) →
    (TransactionState.ofBlock B).getCode h = (TransactionState.ofBlock B0).getCode h
  tip : (TransactionState.ofBlock B).getAccount c =
    paid ((TransactionState.ofBlock B0).getAccount c) (l.map f).sum
  tipO : l ≠ [] → (TransactionState.ofBlock B).getAccountOptional c =
    if dead ((TransactionState.ofBlock B).getAccount c) then none
    else some ((TransactionState.ofBlock B).getAccount c)
  tipN : l = [] → B = B0
  fits : ((TransactionState.ofBlock B0).getAccount c).balance.toNat + (l.map f).sum < 2 ^ 256

private theorem paid_zero (x : Account) : paid x 0 = x := by
  simp [paid]

private theorem paid_add (x : Account) (p q : Nat) : paid (paid x p) q = paid x (p + q) := by
  simp only [paid, BitVec.add_assoc, BitVec.ofNat_add]

private theorem Merged.nil (c : Address) (o : Nat → TransactionState) (f : Nat → Nat)
    (B0 : BlockState) :
    Merged c o f B0 [] B0 where
  accW := by simp
  accN _ _ _ := rfl
  stoW := by simp
  stoC := by simp
  stoN _ _ _ _ := rfl
  codW := by simp
  codN _ _ := rfl
  tip := by simp [paid_zero]
  tipO := by simp
  tipN _ := rfl
  fits := by
    have := ((TransactionState.ofBlock B0).getAccount c).balance.isLt
    simpa using this

private theorem getStorage_of_slot {s s' : TransactionState} {x : Address} {k : Bytes32}
    (e : s'.storageWrites.slot x k = s.storageWrites.slot x k)
    (hs : (s.storageWrites.slot x k).isSome) : s'.getStorage x k = s.getStorage x k := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hs
  unfold TransactionState.getStorage
  rw [e, hv]

variable {c : Address} {o : Nat → TransactionState} {f : Nat → Nat} {B0 B : BlockState}
  {l : List Nat}

private theorem Merged.clean (m : Merged c o f B0 l B) (clean : Clean c B0) : Clean c B := by
  intro d k
  rw [m.stoN c k (fun h => absurd rfl h) fun h => absurd rfl h]
  rw [m.tip] at d
  exact clean (dead_of_paid m.fits d) k

/-- On what the run `i` uses, a merged state agrees with the first state. -/
private theorem Merged.agrees (m : Merged c o f B0 l B) {t : TransactionState}
    (free : ∀ j ∈ l, Free c (o j) t) (codes : HasCodes (.ofBlock B0))
    (one : ∀ j ∈ l, ∀ h d d', (o j).codeWrites[h]? = some d →
      (TransactionState.ofBlock B0).getCode h = .ok d' → d = d') :
    BlockState.AgreesOn (fun x => accessedAccount t x ∧ x ≠ c) (accessedSlot t)
      (fun h => ∃ x, (accessedAccount t x ∧ x ≠ c) ∧
        ((TransactionState.ofBlock B0).getAccount x).codeHash = h) B0 B := by
  refine ⟨fun x hx => m.accN x hx.2 fun j hj w => (free j hj).1 x hx.2 w hx.1,
    fun x k hk => m.stoN x k (fun _ j hj w => (free j hj).2 x k (.inl w) hk)
      fun _ j hj w => (free j hj).2 x k (.inr w) hk, ?_⟩
  rintro h ⟨x, hx, rfl⟩
  obtain ⟨d', hd'⟩ := codes x
  by_cases e : ((TransactionState.ofBlock B0).getAccount x).codeHash = EMPTY_CODE_HASH
  · rw [e]; simp [TransactionState.getCode]
  by_cases w : ∀ i ∈ l,
      (o i).codeWrites[((TransactionState.ofBlock B0).getAccount x).codeHash]? = none
  · exact m.codN _ w
  · simp only [Classical.not_forall] at w
    obtain ⟨i, hi, w⟩ := w
    obtain ⟨d, hw⟩ := Option.ne_none_iff_exists'.mp w
    rw [m.codW _ e i hi d hw, hd', one i hi _ d d' hw hd']

/-- One more run on a merged state gives a merged state. -/
private theorem Merged.step (m : Merged c o f B0 l B) {i : Nat} {t : TransactionState}
    -- Hypothesis of the step.
    (b : t.blockState = B) (tip : Tip c (f i) B t) (clean : Clean c B0)
    -- Required premise.
    (off : ∀ x, x ≠ c → t.accountWrites[x]? = (o i).accountWrites[x]? ∧
      t.storageWrites[x]? = (o i).storageWrites[x]? ∧
      (x ∈ t.storageClears ↔ x ∈ (o i).storageClears))
    -- Required premise.
    (cod : t.codeWrites = (o i).codeWrites)
    -- Required premise.
    (free : ∀ j ∈ l, Free c (o j) (o i)) (free' : ∀ j ∈ l, Free c (o i) (o j))
    -- Required premise.
    (one : ∀ j ∈ l, ∀ (h : Hash32) (d d' : ByteArray),
      (o j).codeWrites[h]? = some d → (o i).codeWrites[h]? = some d' →
      d = d') :
    -- Resulting guarantee.
    Merged c o f B0 (l ++ [i]) (next t) := by
  have mem : ∀ x, x ≠ c → (x ∈ t.accountWrites ↔ x ∈ (o i).accountWrites) := fun x hx => by
    rw [Std.ExtTreeMap.mem_iff_isSome_getElem?, Std.ExtTreeMap.mem_iff_isSome_getElem?,
      (off x hx).1]
  have slot : ∀ x k, x ≠ c → t.storageWrites.slot x k = (o i).storageWrites.slot x k :=
    fun x k hx => by unfold StorageMap.slot; rw [(off x hx).2.1]
  have sum : ((l ++ [i]).map f).sum = (l.map f).sum + f i := by simp
  have tb : (TransactionState.ofBlock (next t)).getAccount c =
      paid ((TransactionState.ofBlock B0).getAccount c) ((l ++ [i]).map f).sum := by
    rw [next_getAccount, tip.getAccount, m.tip, paid_add, sum]
  constructor
  · intro x hx j hj w
    rw [next_account]
    rcases List.mem_append.mp hj with hj | hj
    · have n : x ∉ (o i).accountWrites := fun w' => (free j hj).1 x hx w (.inr w')
      rw [account_unwritten b fun w' => n ((mem x hx).mp w'), m.accW x hx j hj w]
    · obtain rfl := List.mem_singleton.mp hj
      have := (off x hx).1
      rw [Std.ExtTreeMap.mem_iff_isSome_getElem?] at w
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp w
      unfold TransactionState.getAccountOptional
      rw [this, hv]
  · intro x hx w
    rw [next_account, account_unwritten b fun w' => w i (by simp) ((mem x hx).mp w')]
    exact m.accN x hx fun j hj => w j (by simp [hj])
  · intro x k hx j hj w
    rw [next_storage]
    rcases List.mem_append.mp hj with hj | hj
    · have n : ¬ ((o i).storageWrites.slot x k).isSome := fun w' =>
        (free j hj).2 x k (.inl w) (.inr w')
      have n' : x ∉ (o i).storageClears := fun w' => (free' j hj).2 x k (.inr w') (.inr w)
      rw [storage_unwritten b (by rwa [slot x k hx]) fun w' => n' ((off x hx).2.2.mp w'),
        m.stoW x k hx j hj w]
    · obtain rfl := List.mem_singleton.mp hj
      exact getStorage_of_slot (slot x k hx) w
  · rintro x k hx w ⟨j, hj, cl⟩
    rw [next_storage]
    have n : ¬ (t.storageWrites.slot x k).isSome := by
      rw [slot x k hx]; exact w i (by simp)
    by_cases ci : x ∈ t.storageClears
    · exact storage_cleared n ci
    · rw [storage_unwritten b n ci]
      rcases List.mem_append.mp hj with hj | hj
      · exact m.stoC x k hx (fun j hj => w j (by simp [hj])) ⟨j, hj, cl⟩
      · obtain rfl := List.mem_singleton.mp hj
        exact absurd ((off x hx).2.2.mpr cl) ci
  · intro x k w cl
    rw [next_storage]
    have old := m.stoN x k (fun hx j hj => w hx j (by simp [hj]))
      fun hx j hj => cl hx j (by simp [hj])
    by_cases hx : x = c
    · subst hx
      rw [tip.storage (m.clean clean), old]
    · rw [storage_unwritten b (by rw [slot x k hx]; exact w hx i (by simp))
        fun w' => cl hx i (by simp) ((off x hx).2.2.mp w'), old]
  · intro h e j hj d w
    rw [next_code, code_cases t b, cod]
    simp only [e, ↓reduceIte]
    rcases List.mem_append.mp hj with hj | hj
    · cases hw : (o i).codeWrites[h]? with
      | none => exact m.codW h e j hj d w
      | some d' => simp only [one j hj h d d' w hw]
    · obtain rfl := List.mem_singleton.mp hj
      rw [w]
  · intro h w
    rw [next_code, code_cases t b, cod, w i (by simp)]
    by_cases e : h = EMPTY_CODE_HASH
    · simp [e, TransactionState.getCode]
    · simp only [e, ↓reduceIte]
      exact m.codN h fun j hj => w j (by simp [hj])
  · exact tb
  · intro _
    rw [next_account, next_getAccount, tip.acct, tip.getAccount]
  · simp
  · have := tip.fits
    rw [m.tip, paid_balance m.fits] at this
    rw [sum]; omega

/-- Two states merged from the same runs, in any order, hold the same data. -/
private theorem Merged.same {l' : List Nat} {B' : BlockState} (m : Merged c o f B0 l B)
    (m' : Merged c o f B0 l' B') (p : l'.Perm l) :
    (∀ x, (TransactionState.ofBlock B').getAccountOptional x =
      (TransactionState.ofBlock B).getAccountOptional x) ∧
    (∀ x k, (TransactionState.ofBlock B').getStorage x k =
      (TransactionState.ofBlock B).getStorage x k) ∧
    ∀ h, (TransactionState.ofBlock B').getCode h = (TransactionState.ofBlock B).getCode h := by
  have mem : ∀ i, i ∈ l' ↔ i ∈ l := fun i => p.mem_iff
  have all : ∀ {P : Nat → Prop}, (∀ i ∈ l, P i) → ∀ i ∈ l', P i := fun h i hi =>
    h i ((mem i).mp hi)
  refine ⟨fun x => ?_, fun x k => ?_, fun h => ?_⟩
  · by_cases hx : x = c
    · subst hx
      by_cases e : l = []
      · subst e
        rw [m.tipN rfl, m'.tipN p.eq_nil]
      · have e' : l' ≠ [] := fun h => e (by subst h; exact p.symm.eq_nil)
        rw [m.tipO e, m'.tipO e', m.tip, m'.tip, (p.map f).sum_nat]
    · by_cases w : ∀ i ∈ l, x ∉ (o i).accountWrites
      · rw [m.accN x hx w, m'.accN x hx (all w)]
      · simp only [Classical.not_forall, Classical.not_not] at w
        obtain ⟨i, hi, w⟩ := w
        rw [m.accW x hx i hi w, m'.accW x hx i ((mem i).mpr hi) w]
  · by_cases hx : x = c
    · subst hx
      rw [m.stoN x k (fun h => absurd rfl h) fun h => absurd rfl h,
        m'.stoN x k (fun h => absurd rfl h) fun h => absurd rfl h]
    · by_cases w : ∀ i ∈ l, ¬ ((o i).storageWrites.slot x k).isSome
      · by_cases cl : ∃ i ∈ l, x ∈ (o i).storageClears
        · obtain ⟨i, hi, cl'⟩ := cl
          rw [m.stoC x k hx w ⟨i, hi, cl'⟩, m'.stoC x k hx (all w) ⟨i, (mem i).mpr hi, cl'⟩]
        · have cl : ∀ i ∈ l, x ∉ (o i).storageClears := fun i hi h => cl ⟨i, hi, h⟩
          rw [m.stoN x k (fun _ => w) fun _ => cl, m'.stoN x k (fun _ => all w) fun _ => all cl]
      · simp only [Classical.not_forall, Classical.not_not] at w
        obtain ⟨i, hi, w⟩ := w
        rw [m.stoW x k hx i hi w, m'.stoW x k hx i ((mem i).mpr hi) w]
  · by_cases w : ∀ i ∈ l, (o i).codeWrites[h]? = none
    · rw [m.codN h w, m'.codN h (all w)]
    · simp only [Classical.not_forall] at w
      obtain ⟨i, hi, w⟩ := w
      obtain ⟨d, hw⟩ := Option.ne_none_iff_exists'.mp w
      by_cases e : h = EMPTY_CODE_HASH
      · simp [e, TransactionState.getCode]
      · rw [m.codW h e i hi d hw, m'.codW h e i ((mem i).mpr hi) d hw]

end

section
variable {fork : Fork} {Meter : Type} [GasMeter Meter] [LawfulGasMeter Meter]

/-- What a run reads in its message, it reads in the whole transaction. -/
private theorem calm_reads {env : BlockEnvironment fork} {bl : BlockState} {i : Included}
    {t : Transaction} {o : TransactionOutput} (calm : Calm Meter env bl i t o)
    (target : Address) (bought : TransactionState) (message : Message fork) (output : CallOutput)
    (settled : TransactionState)
    (run : TransactionRun Meter env bl i t o target bought message output settled) :
    ReadsIn (fun x => accessedAccount o.state x ∧ x ≠ env.coinbase) (accessedSlot o.state)
      output.state := by
  have q := calm _ _ _ _ _ run
  obtain ⟨-, -, -, -, -, hs, hdel⟩ := run
  have le := (readsLe_settleGas hs).trans (readsLe_deleteAccounts hdel)
  exact ⟨fun x hx => ⟨.inl (le.accountReads x hx), fun e => q (e ▸ hx)⟩,
    fun x k hk => .inl (le.storageReads x k hk)⟩

/-- The sender of a run whose code does not read the beneficiary is another account, and read. -/
private theorem sender_used (hd : .dencun ≤ fork) {env : BlockEnvironment fork}
    {bl : BlockState} {i : Included} {t : Transaction} {o : TransactionOutput}
    (run : runTransaction Meter env bl i t = .ok o) (calm : Calm Meter env bl i t o) :
    accessedAccount o.state i.sender ∧ i.sender ≠ env.coinbase := by
  obtain ⟨target, bought, message, output, settled, r⟩ := runTransaction_eq_ok run
  exact (calm_reads calm _ _ _ _ _ r).account _ (message_facts hd r).1

private theorem checkInclusion_of_sender {fork : Fork} {chainId : UInt64}
    {env : BlockEnvironment fork} {used : BlockGas} {state other : TransactionState}
    {tx : Transaction} {included : Included}
    -- Hypothesis of the step.
    (h : checkInclusion chainId env used state tx = .ok included)
    -- Required premise.
    (hAccount : other.getAccount included.sender = state.getAccount included.sender)
    -- Required premise.
    (hCode : other.getCode (state.getAccount included.sender).codeHash =
      state.getCode (state.getAccount included.sender).codeHash) :
    -- Resulting guarantee.
    checkInclusion chainId env used other tx = .ok included := by
  obtain ⟨run, rfl⟩ := checkInclusion_steps h
  have hAccount' : other.getAccount run.sender = state.getAccount run.sender := hAccount
  have hCode' : other.getCode (state.getAccount run.sender).codeHash =
      state.getCode (state.getAccount run.sender).codeHash := hCode
  exact checkInclusion_eq_result { run with
    nonceOk := hAccount' ▸ run.nonceOk
    balanceOk := hAccount' ▸ run.balanceOk
    codeOk := by rw [hAccount', hCode']; exact run.codeOk
    eoaOk := hAccount' ▸ run.eoaOk }

variable {env : BlockEnvironment fork} {o : Nat → TransactionOutput} {B0 : BlockState}

/-- A run moves from one merged state to another, and merges there too. -/
private theorem place (hd : .dencun ≤ fork) {l0 l : List Nat} {S B : BlockState}
    {i : Nat} {I : Included} {T : Transaction} {f : Nat → Nat}
    -- Hypothesis of the step.
    (m0 : Merged env.coinbase (fun j => (o j).state) f B0 l0 S)
    (m : Merged env.coinbase (fun j => (o j).state) f B0 l B)
    -- Required premise.
    (hf : f i = priorityFeeOf (baseFeeOf env) (o i).gasUsed T)
    -- Required premise.
    (run : runTransaction Meter env S I T = .ok (o i)) (calm : Calm Meter env S I T (o i))
    -- Required premise.
    (free0 : ∀ j ∈ l0, Free env.coinbase (o j).state (o i).state)
    -- Required premise.
    (free : ∀ j ∈ l, Free env.coinbase (o j).state (o i).state)
    -- Required premise.
    (free' : ∀ j ∈ l, Free env.coinbase (o i).state (o j).state)
    (codes : HasCodes (.ofBlock B0)) (clean : Clean env.coinbase B0)
    -- Required premise.
    (one : ∀ j, j ∈ l0 ∨ j ∈ l → ∀ (h : Hash32) (d d' : ByteArray),
      (o j).state.codeWrites[h]? = some d →
      (TransactionState.ofBlock B0).getCode h = .ok d' → d = d')
    -- Required premise.
    (one' : ∀ j ∈ l, ∀ (h : Hash32) (d d' : ByteArray), (o j).state.codeWrites[h]? = some d →
      (o i).state.codeWrites[h]? = some d' → d = d')
    -- Required premise.
    (fit : ((TransactionState.ofBlock B0).getAccount env.coinbase).balance.toNat +
      (l.map f).sum + f i < 2 ^ 256) :
    -- Resulting guarantee.
    (∀ used, checkInclusion env.chainId env used (.ofBlock S) T = .ok I →
      checkInclusion env.chainId env used (.ofBlock B) T = .ok I) ∧
    -- Resulting guarantee.
    ∃ out, runTransaction Meter env B I T = .ok out ∧ out = { o i with state := out.state } ∧
      -- Resulting guarantee.
      Merged env.coinbase (fun j => (o j).state) f B0 (l ++ [i]) (next out.state) := by
  have a0 := m0.agrees free0 codes fun j hj => one j (.inl hj)
  have a := m.agrees free codes fun j hj => one j (.inr hj)
  have ag := a0.symm.trans a
  have hsend := sender_used hd run calm
  have hacc := getAccount_of_optional (ag.account _ hsend)
  have hcode := ag.code ((TransactionState.ofBlock S).getAccount I.sender).codeHash
    ⟨I.sender, hsend, by rw [getAccount_of_optional (a0.account _ hsend)]⟩
  refine ⟨fun used h => checkInclusion_of_sender h hacc hcode, ?_⟩
  obtain ⟨out, hout, e, calm', off⟩ := run_on_other hd
    ⟨fun x hx => ⟨x, hx, by rw [getAccount_of_optional (a0.account x hx)]⟩⟩
    (a0.symm.trans a) run calm (calm_reads calm)
    (by rw [m.tip, paid_balance m.fits, ← hf]; exact fit)
  have u : out.gasUsed = (o i).gasUsed := by rw [e]
  have tip := run_tip hd hout calm'
  rw [u, ← hf] at tip
  exact ⟨out, hout, e, m.step (run_block hd hout) tip clean
    (fun x hx => ⟨off.acc x hx, off.sto x hx, off.clr x hx⟩) off.cod free free' one'⟩

/-- The rest of an order runs from a merged state. -/
private theorem order (hd : .dencun ≤ fork) {n : Nat} {S : Nat → BlockState}
    {I : Nat → Included} {T : Nat → Transaction} {f : Nat → Nat}
    -- Hypothesis of the step.
    (m0 : ∀ i, i ≤ n → Merged env.coinbase (fun j => (o j).state) f B0 (List.range i) (S i))
    -- Required premise.
    (hf : ∀ i, f i = priorityFeeOf (baseFeeOf env) (o i).gasUsed (T i))
    -- Required premise.
    (run : ∀ i, i < n → runTransaction Meter env (S i) (I i) (T i) = .ok (o i))
    -- Required premise.
    (calm : ∀ i, i < n → Calm Meter env (S i) (I i) (T i) (o i))
    -- Required premise.
    (free : ∀ i j, i < n → j < n → i ≠ j → Free env.coinbase (o i).state (o j).state)
    (codes : HasCodes (.ofBlock B0)) (clean : Clean env.coinbase B0)
    -- Required premise.
    (one : ∀ j, j < n → ∀ (h : Hash32) (d d' : ByteArray), (o j).state.codeWrites[h]? = some d →
      (TransactionState.ofBlock B0).getCode h = .ok d' → d = d')
    -- Required premise.
    (one' : ∀ i j, i < n → j < n → ∀ (h : Hash32) (d d' : ByteArray),
      (o j).state.codeWrites[h]? = some d → (o i).state.codeWrites[h]? = some d' → d = d') :
    -- Resulting guarantee.
    ∀ (l l1 : List Nat) (B : BlockState), (l1 ++ l).Perm (List.range n) →
      Merged env.coinbase (fun j => (o j).state) f B0 l1 B →
      ∃ (S' : Nat → BlockState) (o' : Nat → TransactionOutput), S' 0 = B ∧
        -- Resulting guarantee.
        (∀ k (hk : k < l.length),
          (∀ used, checkInclusion env.chainId env used (.ofBlock (S l[k])) (T l[k]) =
              .ok (I l[k]) →
            checkInclusion env.chainId env used (.ofBlock (S' k)) (T l[k]) = .ok (I l[k])) ∧
          runTransaction Meter env (S' k) (I l[k]) (T l[k]) = .ok (o' k) ∧
          S' (k + 1) = next (o' k).state ∧ o' k = { o l[k] with state := (o' k).state }) ∧
        -- Resulting guarantee.
        Merged env.coinbase (fun j => (o j).state) f B0 (l1 ++ l) (S' l.length)
  | [], l1, B, _, m => ⟨fun _ => B, o, rfl, by simp, by simpa using m⟩
  | i :: l, l1, B, p, m => by
    have lt : ∀ j ∈ l1 ++ i :: l, j < n := fun j hj => List.mem_range.mp (p.mem_iff.mp hj)
    have nd : (l1 ++ i :: l).Nodup := p.nodup_iff.mpr List.nodup_range
    have hi : i < n := lt i (by simp)
    have ne : ∀ j ∈ l1, j ≠ i := fun j hj e => by
      subst e
      exact (List.nodup_append.mp nd).2.2 j hj j (by simp) rfl
    have total := (m0 n (Nat.le_refl n)).fits
    rw [← (p.map f).sum_nat] at total
    simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons] at total
    obtain ⟨inc, out, hout, e, m'⟩ := place hd (m0 i (Nat.le_of_lt hi)) m (hf i) (run i hi)
      (calm i hi)
      (fun j hj => have := List.mem_range.mp hj; free j i (by omega) hi (by omega))
      (fun j hj => free j i (lt j (by simp [hj])) hi (ne j hj))
      (fun j hj => free i j hi (lt j (by simp [hj])) (ne j hj).symm) codes clean
      (fun j hj => one j (hj.elim (fun h => by have := List.mem_range.mp h; omega)
        fun h => lt j (by simp [h])))
      (fun j hj => one' i j hi (lt j (by simp [hj]))) (by omega)
    obtain ⟨S', o', h0, h, last⟩ := order hd m0 hf run calm free codes clean one one' l
      (l1 ++ [i]) (next out.state) (by simpa using p) m'
    refine ⟨fun k => k.casesOn B S', fun k => k.casesOn out o', rfl, fun k hk => ?_, ?_⟩
    · cases k with
      | zero => exact ⟨inc, hout, h0, e⟩
      | succ k => exact h k (by simpa using hk)
    · simpa using last

/-- Runs that do not touch each other's data give the same outputs and the same state in ev... -/
private theorem any_order (hd : .dencun ≤ fork) {n : Nat} {S : Nat → BlockState}
    {I : Nat → Included} {T : Nat → Transaction}
    -- Hypothesis of the step.
    (run : ∀ i, i < n → runTransaction Meter env (S i) (I i) (T i) = .ok (o i) ∧
      S (i + 1) = next (o i).state)
    -- Required premise.
    (calm : ∀ i, i < n → Calm Meter env (S i) (I i) (T i) (o i))
    -- Required premise.
    (free : ∀ i j, i < n → j < n → i ≠ j → Free env.coinbase (o i).state (o j).state)
    (codes : HasCodes (.ofBlock (S 0))) (clean : Clean env.coinbase (S 0))
    -- Required premise.
    (one : ∀ j, j < n → ∀ (h : Hash32) (d d' : ByteArray), (o j).state.codeWrites[h]? = some d →
      (TransactionState.ofBlock (S 0)).getCode h = .ok d' → d = d')
    -- Required premise.
    (one' : ∀ i j, i < n → j < n → ∀ (h : Hash32) (d d' : ByteArray),
      (o j).state.codeWrites[h]? = some d → (o i).state.codeWrites[h]? = some d' → d = d')
    (l : List Nat) (p : l.Perm (List.range n)) :
    -- Resulting guarantee.
    ∃ (S' : Nat → BlockState) (o' : Nat → TransactionOutput), S' 0 = S 0 ∧
      -- Resulting guarantee.
      (∀ k (hk : k < l.length),
          (∀ used, checkInclusion env.chainId env used (.ofBlock (S l[k])) (T l[k]) =
              .ok (I l[k]) →
            checkInclusion env.chainId env used (.ofBlock (S' k)) (T l[k]) = .ok (I l[k])) ∧
          runTransaction Meter env (S' k) (I l[k]) (T l[k]) = .ok (o' k) ∧
        S' (k + 1) = next (o' k).state ∧ o' k = { o l[k] with state := (o' k).state }) ∧
      -- Resulting guarantee.
      (∀ x, (TransactionState.ofBlock (S' n)).getAccountOptional x =
        (TransactionState.ofBlock (S n)).getAccountOptional x) ∧
      -- Resulting guarantee.
      (∀ x k, (TransactionState.ofBlock (S' n)).getStorage x k =
        (TransactionState.ofBlock (S n)).getStorage x k) ∧
      -- Resulting guarantee.
      ∀ h, (TransactionState.ofBlock (S' n)).getCode h =
        (TransactionState.ofBlock (S n)).getCode h := by
  let f : Nat → Nat := fun i => priorityFeeOf (baseFeeOf env) (o i).gasUsed (T i)
  have m0 : ∀ i, i ≤ n →
      Merged env.coinbase (fun j => (o j).state) f (S 0) (List.range i) (S i) := by
    intro i
    induction i with
    | zero => exact fun _ => .nil _ _ _ _
    | succ i ih =>
      intro hi
      have lt : ∀ j ∈ List.range i, j < i := fun j hj => List.mem_range.mp hj
      rw [(run i hi).2, List.range_succ]
      exact (ih (by omega)).step (run_block hd (run i hi).1)
        (run_tip hd (run i hi).1 (calm i hi)) clean (fun _ _ => ⟨rfl, rfl, Iff.rfl⟩) rfl
        (fun j hj => free j i (by have := lt j hj; omega) hi (by have := lt j hj; omega))
        (fun j hj => free i j hi (by have := lt j hj; omega) (by have := lt j hj; omega))
        (fun j hj => one' i j hi (by have := lt j hj; omega))
  obtain ⟨S', o', h0, h, last⟩ := order hd m0 (fun _ => rfl) (fun i hi => (run i hi).1) calm
    free codes clean one one' l [] (S 0) (by simpa using p) (.nil _ _ _ _)
  have len : l.length = n := by rw [p.length_eq, List.length_range]
  rw [len, List.nil_append] at last
  exact ⟨S', o', h0, h, (m0 n (Nat.le_refl n)).same last p⟩

end

/-- Independent transactions give the same outputs and final block state in every order. -/
theorem processTransactions_perm_eq {fork : Fork} (dencun : .dencun ≤ fork) 
    (env : BlockEnvironment fork) (n : Nat) (S : Nat → BlockState) (I : Nat → Included)
    (T : Nat → Transaction) (o : Nat → TransactionOutput)
    -- The transactions run one after the other.
    (run : ∀ i, i < n → processTransaction env (S i) (I i) (T i) = .ok (o i) ∧
      S (i + 1) = (o i).state.incorporateTxIntoBlock.blockState)
    -- At the end of its message, before it pays the fee, no transaction has read the beneficiary.
    (calm : ∀ i, i < n →
      (.glamsterdam ≤ fork → ∀ target bought message output settled,
        TransactionRun StateGasMeter env (S i) (I i) (T i) (o i) target bought message output
          settled → env.coinbase ∉ output.state.accountReads) ∧
      (fork < .glamsterdam → ∀ target bought message output settled,
        TransactionRun Nat env (S i) (I i) (T i) (o i) target bought message output settled →
          env.coinbase ∉ output.state.accountReads))
    -- No transaction writes an account that another one reads or writes, the beneficiary apart.
    (accounts : ∀ i j, i < n → j < n → i ≠ j → ∀ x, x ≠ env.coinbase →
      x ∈ (o i).state.accountWrites → ¬ accessedAccount (o j).state x)
    -- No transaction writes or wipes a slot that another one reads or writes.
    (slots : ∀ i j, i < n → j < n → i ≠ j → ∀ x k,
      ((o i).state.storageWrites.slot x k).isSome ∨ x ∈ (o i).state.storageClears →
        ¬ accessedSlot (o j).state x k)
    -- The first state holds the code of every account.
    (codes : HasCodes (.ofBlock (S 0)))
    -- An empty beneficiary has zero storage in the first state.
    (clean : (TransactionState.ofBlock (S 0)).getAccount env.coinbase = EMPTY_ACCOUNT →
      ∀ k, (TransactionState.ofBlock (S 0)).getStorage env.coinbase k = 0)
    -- Two codes met under one hash are one code.
    (oneCode : ∀ i, i < n → ∀ h c c', (o i).state.codeWrites[h]? = some c →
      (TransactionState.ofBlock (S 0)).getCode h = .ok c' ∨
        (∃ j, j < n ∧ (o j).state.codeWrites[h]? = some c') → c = c')
    -- Take any order of the same transactions.
    (l : List Nat) (order : l.Perm (List.range n)) :
    -- Resulting guarantee.
    ∃ (S' : Nat → BlockState) (o' : Nat → TransactionOutput), S' 0 = S 0 ∧
      -- Resulting guarantee.
      (∀ k (hk : k < l.length),
        -- The transaction enters the block there too, at every gas count that let it enter.
        (∀ used, checkInclusion env.chainId env used (.ofBlock (S l[k])) (T l[k]) = .ok (I l[k]) →
          checkInclusion env.chainId env used (.ofBlock (S' k)) (T l[k]) = .ok (I l[k])) ∧
        -- It runs, and its output is the same but for the state that it is part of.
        processTransaction env (S' k) (I l[k]) (T l[k]) = .ok (o' k) ∧
        S' (k + 1) = (o' k).state.incorporateTxIntoBlock.blockState ∧
        o' k = { o l[k] with state := (o' k).state }) ∧
      -- The last states hold the same accounts.
      (∀ x, (TransactionState.ofBlock (S' n)).getAccountOptional x =
        (TransactionState.ofBlock (S n)).getAccountOptional x) ∧
      -- The last states hold the same storage.
      (∀ x k, (TransactionState.ofBlock (S' n)).getStorage x k =
        (TransactionState.ofBlock (S n)).getStorage x k) ∧
      -- The last states hold the same codes.
      ∀ h, (TransactionState.ofBlock (S' n)).getCode h =
        (TransactionState.ofBlock (S n)).getCode h := by
  have free : ∀ i j, i < n → j < n → i ≠ j → Free env.coinbase (o i).state (o j).state :=
    fun i j hi hj e => ⟨accounts i j hi hj e, slots i j hi hj e⟩
  have clean' : Clean env.coinbase (S 0) := fun d => clean (dead_eq d)
  have one : ∀ j, j < n → ∀ (h : Hash32) (d d' : ByteArray),
      (o j).state.codeWrites[h]? = some d →
      (TransactionState.ofBlock (S 0)).getCode h = .ok d' → d = d' :=
    fun j hj h d d' w w' => oneCode j hj h d d' w (.inl w')
  have one' : ∀ i j, i < n → j < n → ∀ (h : Hash32) (d d' : ByteArray),
      (o j).state.codeWrites[h]? = some d → (o i).state.codeWrites[h]? = some d' → d = d' :=
    fun i j hi hj h d d' w w' => oneCode j hj h d d' w (.inr ⟨i, hi, w'⟩)
  by_cases g : .glamsterdam ≤ fork
  · simp only [processTransaction_of_glamsterdam g] at run ⊢
    exact any_order dencun run (fun i hi => (calm i hi).1 g) free codes clean' one one' l
      order
  · have g := Nat.lt_of_not_le g
    simp only [processTransaction_of_lt_glamsterdam g] at run ⊢
    exact any_order dencun run (fun i hi => (calm i hi).2 g) free codes clean' one one' l
      order


end EthLib.Execution.Transactions
