module

public import EthLib.Execution.Proofs.Blocks.AccessListAgrees
public import EthLib.Execution.Proofs.Evm.Call.Rebuild
public import EthLib.Execution.Proofs.State.CodeAvailability
public import EthLib.Execution.Proofs.Transactions.Refund
import EthLib.Execution.Proofs.Evm.Call.CreatedRead
import EthLib.Execution.Proofs.Evm.Call.StepRules
import EthLib.Execution.Proofs.Transactions.CodeOrigin
import EthLib.Execution.Proofs.Transactions.Inclusion
import EthLib.Execution.Proofs.Transactions.NoninterferenceRun
import EthLib.Execution.Proofs.Transactions.Process
import EthLib.Execution.Proofs.Transactions.Rebuild
import EthLib.Execution.Proofs.Transactions.Unfold

/-!
# Proofs: independent transactions in any order

From Dencun, transactions where none writes what another reads or writes give the same results.

That holds in any order, if no transaction reads the fee recipient before it pays its fee.

The other cases are Keccak-256 collisions of two codes, or of a code and a delegation indicator.
-/

@[expose] public section

namespace EthLib.Execution.Blocks

open EthLib.Base EthLib.Execution EthLib.Execution.Evm EthLib.Execution.State
open EthLib.Execution.Transactions
open EthLib.Cryptography.Hash (IsCollision)
open EthLib.Cryptography.Hash.Keccak (keccak256)
open EthLib.Execution.State.TransactionState (AgreesOn accessedAccount accessedCode accessedSlot)

section
variable {fork : Fork}

/-! ## Agreement away from one address -/

/-- Two states hold the same writes at every address but `c`, over blocks that agree on the sets. -/
private structure AgreesOff (c : Address) (account : Address → Prop) (slot : Address → Bytes32 →
    Prop)
    (code : Hash32 → Prop) (tx other : TransactionState) : Prop where
  block : BlockState.AgreesOn account slot code tx.blockState other.blockState
  acc : ∀ a, a ≠ c → other.accountWrites[a]? = tx.accountWrites[a]?
  sto : ∀ a, a ≠ c → other.storageWrites[a]? = tx.storageWrites[a]?
  clr : ∀ a, a ≠ c → (a ∈ other.storageClears ↔ a ∈ tx.storageClears)
  cod : other.codeWrites = tx.codeWrites

section AgreesOff

variable {c : Address} {account : Address → Prop} {slot : Address → Bytes32 → Prop}
  {code : Hash32 → Prop} {tx other : TransactionState}

private theorem AgreesOff.of_agrees (h : AgreesOn account slot code tx other) :
    AgreesOff c account slot code tx other :=
  ⟨h.blockState, fun _ _ => by rw [h.tracker.accountWrites],
    fun _ _ => by rw [h.tracker.storageWrites], fun _ _ => by rw [h.tracker.storageClears],
    h.tracker.codeWrites⟩

private theorem AgreesOff.optional (h : AgreesOff c account slot code tx other) {a : Address} (ne :
    a ≠ c)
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

private theorem AgreesOff.setAccount (h : AgreesOff c account slot code tx other) (a : Address)
    (x : Option Account) : AgreesOff c account slot code (tx.setAccount a x) (other.setAccount a
        x) := by
  refine ⟨h.block, fun b hb => ?_, h.sto, h.clr, h.cod⟩
  simp only [TransactionState.setAccount, Std.ExtTreeMap.getElem?_insert]
  rw [h.acc b hb]

private theorem AgreesOff.destroyStorage (h : AgreesOff c account slot code tx other)
    (a : Address) :
    AgreesOff c account slot code (tx.destroyStorage a) (other.destroyStorage a) := by
  refine ⟨h.block, h.acc, fun b hb => ?_, fun b hb => ?_, h.cod⟩
  · simp only [TransactionState.destroyStorage, Std.ExtTreeMap.getElem?_erase]
    rw [h.sto b hb]
  · simp only [TransactionState.destroyStorage, Std.ExtTreeSet.mem_insert, h.clr b hb]

private theorem AgreesOff.destroyAccount (h : AgreesOff c account slot code tx other)
    (a : Address) :
    AgreesOff c account slot code (tx.destroyAccount a) (other.destroyAccount a) :=
  (h.destroyStorage a).setAccount a none

/-- A change at an agreed address other than `c` succeeds alike. -/
private theorem AgreesOff.modify (h : AgreesOff c account slot code tx other) {a : Address}
    (ne : a ≠ c)
    (ha : account a ∨ a ∈ tx.accountWrites) {f : Account → Except StateError Account}
    {tx' : TransactionState} (run : tx.modifyState fork a f = .ok tx') :
    ∃ other', other.modifyState fork a f = .ok other' ∧
      AgreesOff c account slot code tx' other' := by
  obtain ⟨x, hf, rfl⟩ := TransactionState.modifyState_eq_ok_iff.mp run
  have hx : f (other.getAccount a) = .ok x := by
    unfold TransactionState.getAccount at hf ⊢
    rw [h.optional ne ha]; exact hf
  refine ⟨_, TransactionState.modifyState_eq_ok_iff.mpr ⟨x, hx, rfl⟩, ?_⟩
  have base : AgreesOff c account slot code ((tx.recordAccountRead a).setAccount a (some x))
      ((other.recordAccountRead a).setAccount a (some x)) :=
    AgreesOff.setAccount (tx := tx.recordAccountRead a) (other := other.recordAccountRead a)
      ⟨h.block, h.acc, h.sto, h.clr, h.cod⟩ a (some x)
  rw [TransactionState.accountExistsAndIsEmpty_setAccount_self,
    TransactionState.accountExistsAndIsEmpty_setAccount_self]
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

private theorem AgreesOff.modify_self (h : AgreesOff c account slot code tx other)
    {f g : Account → Except StateError Account} {tx' other' : TransactionState}
    (run : tx.modifyState fork c f = .ok tx') (run' : other.modifyState fork c g = .ok other') :
    AgreesOff c account slot code tx' other' := by
  obtain ⟨b, k, w⟩ := away_modify run
  obtain ⟨b', k', w'⟩ := away_modify run'
  exact ⟨by rw [b, b']; exact h.block, fun a ha => by rw [(w a ha).1, (w' a ha).1, h.acc a ha],
    fun a ha => by rw [(w a ha).2.1, (w' a ha).2.1, h.sto a ha],
    fun a ha => by rw [(w a ha).2.2, (w' a ha).2.2, h.clr a ha], by rw [k, k', h.cod]⟩

/-- The clearing loop of the deletions, over accounts none of them `c`, succeeds alike. -/
private theorem AgreesOff.foldlM_clear {accounts : List Address} {tx' : TransactionState}
    -- The two states agree off `c`.
    (h : AgreesOff c account slot code tx other)
    -- Each account of the list is not `c`, and is in the account set.
    (hm : ∀ a ∈ accounts, a ≠ c ∧ account a)
    -- The loop succeeds on `tx`.
    (run : accounts.foldlM (fun state address =>
      if fork ≥ .glamsterdam then state.clearAccountPreservingBalance fork address
      else pure (state.destroyAccount address)) tx = .ok tx') :
    -- It succeeds on `other`, and the results agree off `c`.
    ∃ other', accounts.foldlM (fun state address =>
      if fork ≥ .glamsterdam then state.clearAccountPreservingBalance fork address
      else pure (state.destroyAccount address)) other = .ok other' ∧
      AgreesOff c account slot code tx' other' := by
  induction accounts generalizing tx other with
  | nil => cases run; exact ⟨other, rfl, h⟩
  | cons a accounts ih =>
    rw [List.foldlM_cons] at run ⊢
    obtain ⟨mid, hmid, run⟩ := bind_ok_iff.mp run
    have ⟨ne, ha⟩ := hm a (by simp)
    have step : ∃ mid', (if fork ≥ .glamsterdam then other.clearAccountPreservingBalance fork a
        else pure (other.destroyAccount a)) = .ok mid' ∧
          AgreesOff c account slot code mid mid' := by
      by_cases g : fork ≥ .glamsterdam
      · simp only [g, ↓reduceIte] at hmid ⊢
        exact (h.destroyStorage a).modify ne (.inl ha) hmid
      · simp only [g, ↓reduceIte] at hmid ⊢
        cases hmid
        exact ⟨_, rfl, h.destroyAccount a⟩
    obtain ⟨mid', hmid', h'⟩ := step
    obtain ⟨o, ho, hoff⟩ := ih h' (fun b hb => hm b (by simp [hb])) run
    exact ⟨o, by rw [hmid']; exact ho, hoff⟩

end AgreesOff

end

section
variable {fork : Fork}

/-- What a run does to the beneficiary `c` whose account its code never touches. -/
private structure FeeOnly (c : Address) (fee : Nat) (block : BlockState) (t : TransactionState) :
    Prop where
  fits : ((TransactionState.ofBlock block).getAccount c).balance.toNat + fee < 2 ^ 256
  acct : t.getAccountOptional c =
    if { (TransactionState.ofBlock block).getAccount c with
        balance := ((TransactionState.ofBlock block).getAccount c).balance +
          BitVec.ofNat 256 fee } =
      EMPTY_ACCOUNT then none
    else some { (TransactionState.ofBlock block).getAccount c with
      balance := ((TransactionState.ofBlock block).getAccount c).balance + BitVec.ofNat 256 fee }
  sto : ∀ k, t.getStorage c k =
    if { (TransactionState.ofBlock block).getAccount c with
        balance := ((TransactionState.ofBlock block).getAccount c).balance +
          BitVec.ofNat 256 fee } =
      EMPTY_ACCOUNT then 0
    else (TransactionState.ofBlock block).getStorage c k

private theorem getAccount_of_optional {a b : TransactionState} {x : Address}
    (h : a.getAccountOptional x = b.getAccountOptional x) : a.getAccount x = b.getAccount x := by
  unfold TransactionState.getAccount; rw [h]

/-- From Paris, a credit of ether leaves the credited account, or none when it stays empty. -/
private theorem credit_self (hfork : .paris ≤ fork) {t t' : TransactionState} {c : Address}
    {fee : Nat}
    -- The credit of `fee` to `c` succeeds.
    (h : creditEther fork t c fee = .ok t') :
    -- The new balance fits in 256 bits.
    (t.getAccount c).balance.toNat + fee < 2 ^ 256 ∧
    -- The account is the credited one, or none when it stays empty.
    t'.getAccountOptional c =
      (if { t.getAccount c with balance := (t.getAccount c).balance + BitVec.ofNat 256 fee } =
          EMPTY_ACCOUNT then none
        else some { t.getAccount c with
          balance := (t.getAccount c).balance + BitVec.ofNat 256 fee }) ∧
    -- Its storage stays, or is wiped when the account stays empty.
    ∀ k, t'.getStorage c k =
      if { t.getAccount c with balance := (t.getAccount c).balance + BitVec.ofNat 256 fee } =
        EMPTY_ACCOUNT then 0 else t.getStorage c k := by
  obtain ⟨lt, h⟩ := creditEther_eq_ok h
  obtain ⟨x, hx, rfl⟩ := TransactionState.modifyState_eq_ok_iff.mp h
  obtain ⟨fit, hx⟩ := Account.credit_eq_ok_iff.mp hx
  have hb : (BitVec.ofNat 256 fee).toNat = fee := by simp [Nat.mod_eq_of_lt lt]
  rw [hb] at fit
  refine ⟨fit, ?_⟩
  rw [← hx, TransactionState.accountExistsAndIsEmpty_setAccount_self]
  by_cases d : x = EMPTY_ACCOUNT
  · simp only [d, hfork, decide_true, Bool.and_self, ↓reduceIte,
      TransactionState.getAccountOptional_destroyAccount,
      TransactionState.getStorage_destroyAccount]
    simp
  · simp only [d, decide_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    exact ⟨TransactionState.getAccountOptional_setAccount_self _ _ _, fun k => rfl⟩

/-- A credit that fits succeeds. -/
private theorem credit_ok {t : TransactionState} {c : Address} {fee : Nat}
    (h : (t.getAccount c).balance.toNat + fee < 2 ^ 256) :
    ∃ t', creditEther fork t c fee = .ok t' := by
  have lt : fee < 2 ^ 256 := by omega
  have hb : (BitVec.ofNat 256 fee).toNat = fee := by simp [Nat.mod_eq_of_lt lt]
  rw [creditEther_of_lt lt]
  exact TransactionState.modifyState_isOk (Account.credit_eq_ok_iff.mpr ⟨by rw [hb]; exact h, rfl⟩)


end

section
variable {fork : Fork}

/-- The settlement and the deletions pay the beneficiary its fee, and do nothing else to it. -/
private theorem tail_feeOnly (hfork : .paris ≤ fork) {env : BlockEnvironment fork}
    {block : BlockState}
    {s settled final : TransactionState} {sender : Address} {tx : Transaction}
    {gasLeft refund used : Nat} {output : CallOutput}
    -- The state `s` holds the account of the beneficiary as the block does.
    (sameAccount : s.getAccountOptional env.coinbase =
      (TransactionState.ofBlock block).getAccountOptional env.coinbase)
    -- The state `s` holds the storage of the beneficiary as the block does.
    (sameStorage : ∀ k, s.getStorage env.coinbase k =
      (TransactionState.ofBlock block).getStorage env.coinbase k)
    -- The beneficiary is not the sender.
    (ne : env.coinbase ≠ sender)
    -- The beneficiary is not marked for deletion.
    (hm : env.coinbase ∉ output.accountsToDelete)
    -- No account is touched, as from Paris.
    (untouched : output.touchedAccounts.toList = [])
    -- The settlement succeeds.
    (settle : settleGas env s sender tx gasLeft refund = .ok (settled, used))
    -- The deletions succeed.
    (del : deleteAccounts fork settled output = .ok final) :
    -- The beneficiary gets the fee and nothing else.
    FeeOnly env.coinbase (priorityFeeOf (baseFeeOf env) used tx) block final := by
  obtain ⟨r, hr, hp, rfl⟩ := settleGas_eq_ok_iff.mp settle
  rw [payBeneficiary_of_paris hfork] at hp
  have s1 := TransactionState.sameOutside_modifyState (creditEther_eq_ok hr).2 env.coinbase
    (by simpa using ne)
  obtain ⟨fit, a, b⟩ := credit_self hfork hp
  have s2 := sameOutside_deleteAccounts del env.coinbase (by
    rw [untouched, List.append_nil]
    exact fun h => hm (Std.ExtTreeSet.mem_toList.mp h))
  have ga : r.getAccount env.coinbase = (TransactionState.ofBlock block).getAccount env.coinbase :=
    getAccount_of_optional (s1.1.trans sameAccount)
  rw [ga] at fit a b
  refine ⟨fit, s2.1.trans a, fun k => ?_⟩
  rw [s2.2.1 k, b k, s1.2.1 k, sameStorage k]
  rfl

/-- From Paris, the settlement and the deletions succeed alike on a state that agrees off `c`.

Here `c` is the beneficiary, which the run must not read before the fee. -/
private theorem tail_off (hfork : .paris ≤ fork) {env : BlockEnvironment fork} {other : BlockState}
    {account : Address → Prop} {slot : Address → Bytes32 → Prop} {code : Hash32 → Prop}
    {s s' settled final : TransactionState} {sender : Address} {tx : Transaction}
    {gasLeft refund used : Nat} {output : CallOutput}
    -- The states `s` and `s'` agree off the beneficiary.
    (off : AgreesOff env.coinbase account slot code s s')
    -- The state `s'` holds the account of the beneficiary as `other` does.
    (sameAccount : s'.getAccountOptional env.coinbase =
      (TransactionState.ofBlock other).getAccountOptional env.coinbase)
    -- The beneficiary is not the sender.
    (ne : env.coinbase ≠ sender)
    -- The sender and each marked account are in the account set, and not the beneficiary.
    (hs : account sender) (hm : ∀ a ∈ output.accountsToDelete, a ≠ env.coinbase ∧ account a)
    -- No account is touched, as from Paris.
    (untouched : output.touchedAccounts.toList = [])
    -- The settlement succeeds on `s`.
    (settle : settleGas env s sender tx gasLeft refund = .ok (settled, used))
    -- The deletions succeed on `s`.
    (del : deleteAccounts fork settled output = .ok final)
    -- The fee fits the balance of the beneficiary in `other`.
    (fit : ((TransactionState.ofBlock other).getAccount env.coinbase).balance.toNat +
      priorityFeeOf (baseFeeOf env) used tx < 2 ^ 256) :
    -- The settlement succeeds on `s'`, with the same gas used.
    ∃ settled' final', settleGas env s' sender tx gasLeft refund = .ok (settled', used) ∧
      -- The deletions succeed there too.
      deleteAccounts fork settled' output = .ok final' ∧
      -- The results agree off the beneficiary.
      AgreesOff env.coinbase account slot code final final' := by
  obtain ⟨r, hr, hp, rfl⟩ := settleGas_eq_ok_iff.mp settle
  rw [payBeneficiary_of_paris hfork] at hp
  obtain ⟨lt, hr⟩ := creditEther_eq_ok hr
  obtain ⟨r', hr', offR⟩ := off.modify (Ne.symm ne) (.inl hs) hr
  have s1 := TransactionState.sameOutside_modifyState hr' env.coinbase (by simpa using ne)
  rw [← getAccount_of_optional (s1.1.trans sameAccount)] at fit
  obtain ⟨p', hp'⟩ := credit_ok (fork := fork) fit
  have offP := offR.modify_self (creditEther_eq_ok hp).2 (creditEther_eq_ok hp').2
  obtain ⟨cleared, hcleared, rfl⟩ := deleteAccounts_steps del
  obtain ⟨cleared', hcleared', offC⟩ := offP.foldlM_clear
    (fun a ha => hm a (Std.ExtTreeSet.mem_toList.mp ha)) hcleared
  refine ⟨p', cleared'.destroyTouchedEmptyAccounts fork output.touchedAccounts.toList,
    settleGas_eq_ok_iff.mpr ⟨r', ?_, ?_, rfl⟩, ?_, ?_⟩
  · rw [creditEther_of_lt lt]; exact hr'
  · rw [payBeneficiary_of_paris hfork]; exact hp'
  · unfold deleteAccounts
    rw [Std.ExtTreeSet.foldlM_eq_foldlM_toList, hcleared']
    rfl
  · rw [untouched]
    unfold TransactionState.destroyTouchedEmptyAccounts
    simpa only [List.foldl_nil, ite_self] using offC

end

section
variable {fork : Fork} {Meter : Type} [GasMeter Meter]

/-! ## Every account whose data a run writes is an account it reads -/

/-- Each address with a written account, a written slot or a wiped storage is read. -/
private def WritesRead (t : TransactionState) : Prop :=
  ∀ a, a ∈ t.accountWrites ∨ a ∈ t.storageWrites ∨ a ∈ t.storageClears → a ∈ t.accountReads

private theorem WritesRead.of_away {t t' : TransactionState} {c : Address}
    (w : ∀ a, a ≠ c → a ∈ t.accountWrites ∨ a ∈ t.storageWrites ∨ a ∈ t.storageClears →
      a ∈ t'.accountReads)
    (hc : c ∈ t'.accountReads)
    (h : ∀ b, b ≠ c → t'.accountWrites[b]? = t.accountWrites[b]? ∧
      t'.storageWrites[b]? = t.storageWrites[b]? ∧
      (b ∈ t'.storageClears ↔ b ∈ t.storageClears)) : WritesRead t' := by
  intro a ha
  by_cases e : a = c
  · exact e ▸ hc
  · obtain ⟨h1, h2, h3⟩ := h a e
    refine w a e ?_
    rw [Std.ExtTreeMap.mem_iff_isSome_getElem?, Std.ExtTreeMap.mem_iff_isSome_getElem?] at ha ⊢
    rwa [h1, h2, h3] at ha

private theorem WritesRead.modify {t t' : TransactionState} (w : WritesRead t) {c : Address}
    {f : Account → Except StateError Account} (h : t.modifyState fork c f = .ok t') : WritesRead
        t' :=
  .of_away (fun a _ ha => (readsLe_modifyState h).accountReads a (w a ha))
    (TransactionState.mem_accountReads_modifyState h) (away_modify h).2.2

private theorem WritesRead.congr {t t' : TransactionState} (w : WritesRead t)
    (h1 : t'.accountWrites = t.accountWrites)
    (h2 : t'.storageWrites = t.storageWrites) (h3 : t'.storageClears = t.storageClears)
    (h4 : ∀ a, a ∈ t.accountReads → a ∈ t'.accountReads) : WritesRead t' := fun a ha =>
  h4 a (w a (by rwa [h1, h2, h3] at ha))

private theorem WritesRead.setStorage {t t' : TransactionState} (w : WritesRead t) {c : Address}
    {key : Bytes32}
    {value : U256} (h : t.setStorage c key value = .ok t') : WritesRead t' := by
  unfold TransactionState.setStorage at h
  split at h
  · cases h
  cases h
  refine .of_away (t := t) (c := c) (fun a _ ha =>
    (TransactionState.mem_accountReads_recordAccountRead _ _ _).mpr (.inr (w a ha)))
    ((TransactionState.mem_accountReads_recordAccountRead _ _ _).mpr (.inl rfl))
    fun b hb => ⟨rfl, ?_, Iff.rfl⟩
  simp [TransactionState.recordAccountRead, Std.ExtTreeMap.getElem?_insert, Ne.symm hb]

private theorem WritesRead.setCode {t t' : TransactionState} (w : WritesRead t) {c : Address}
    {code : ByteArray}
    (h : t.setCode fork c code = .ok t') : WritesRead t' := by
  unfold TransactionState.setCode at h
  dsimp only at h
  split at h
  · exact w.modify h
  · exact (show WritesRead { t with codeWrites := t.codeWrites.insert _ code } from w).modify h

private theorem WritesRead.moveEther {t t' : TransactionState} (w : WritesRead t) {a b : Address}
    {v : U256}
    (h : t.moveEther fork a b v = .ok t') : WritesRead t' := by
  obtain ⟨mid, h1, h2⟩ := bind_ok_iff.mp h
  exact (w.modify h1).modify h2

private theorem WritesRead.selfdestruct {t t' : TransactionState} (w : WritesRead t) {a b : Address}
    (h : selfdestructTransfer fork t a b = .ok t') : WritesRead t' := by
  unfold selfdestructTransfer at h
  split at h
  · obtain ⟨mid, h1, h⟩ := bind_ok_iff.mp h
    split at h
    · exact (w.moveEther h1).modify h
    · cases h
      exact w.moveEther h1
  · obtain ⟨mid, h1, h⟩ := bind_ok_iff.mp h
    exact (w.modify h1).modify h

private theorem WritesRead.restore {t snapshot : TransactionState} (w : WritesRead snapshot)
    (h : snapshot.ReadsLe t) : WritesRead (t.restoreTxState snapshot) :=
  fun a ha => h.accountReads a (w a ha)

private theorem stepRules_writesRead :
    StepRules fork (fun a b : Evm fork Meter => WritesRead a.state → WritesRead b.state) where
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

private theorem writesRead_entered (hp : .paris ≤ fork) {message : Message fork}
    {state entry : TransactionState} {substate entrySubstate : Substate}
    (h : Entered fork message state substate entry entrySubstate) (w : WritesRead state) :
    WritesRead entry := by
  have hstart : startState fork message state = state := by
    unfold startState
    exact ite_eq_right_of_eq_false _ _
      (eq_false fun hlt => absurd (Nat.lt_of_lt_of_le hlt hp) (Nat.lt_irrefl _))
  rcases h with ⟨-, rfl, -⟩ | ⟨-, hm, -⟩
  · rw [hstart]; exact w
  · rw [hstart] at hm; exact w.moveEther hm

private theorem writesRead_prepareCreation (hp : .paris ≤ fork) {state prepared : TransactionState}
    {c : Address} (h : prepareCreation fork state c = .ok prepared) (w : WritesRead state) :
    WritesRead prepared := by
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

/-- From Paris, a call or a creation keeps the reads, and that every write is read. -/
private theorem writesRead_induction [LawfulGasMeter Meter] (hp : .paris ≤ fork) (n : Nat) :
    -- A call with gas `n` keeps them.
    (∀ (message : Message fork) (state : TransactionState) (substate : Substate) (meter : Meter)
      (held : GasMeter.gasHeld meter ≤ message.gas), message.gas = n →
      ∀ ended, processMessage fork message state substate meter held = .ok ended →
        state.ReadsLe ended.val.state ∧ (WritesRead state → WritesRead ended.val.state)) ∧
    -- So does a creation with gas `n`.
    (∀ (message : Message fork) (state : TransactionState) (substate : Substate) (meter : Meter)
      (held : GasMeter.gasHeld meter ≤ message.gas), message.gas = n →
      ∀ ended, processCreateMessage fork message state substate meter held = .ok ended →
        state.ReadsLe ended.val.state ∧ (WritesRead state → WritesRead ended.val.state)) :=
  have rules := stepRules_readsLe (fork := fork) (Meter := Meter) |>.and stepRules_writesRead
  have h := rules.processMessage
    (M := fun _ state _ _ ended =>
      state.ReadsLe ended.state ∧ (WritesRead state → WritesRead ended.state))
    (fun hentry hrun => by
      have hle := (readsLe_entered hentry).trans hrun.1
      refine ⟨hle.trans (readsLe_rollbackOnError _ _), fun w => ?_⟩
      have wend := hrun.2 (writesRead_entered hp hentry w)
      unfold rollbackOnError
      split
      · exact w.restore hle
      · exact wend)
    (fun hprep hm hd => by
      have hle := readsLe_prepareCreation hprep
      refine ⟨(hle.trans hm.1).trans (readsLe_depositCode hd), fun w => ?_⟩
      have wend := hm.2 (writesRead_prepareCreation hp hprep w)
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
private def KeepsReads (a b : TransactionState) : Prop :=
  b.blockState = a.blockState ∧ a.ReadsLe b ∧ (WritesRead a → WritesRead b)

private theorem KeepsReads.refl (a : TransactionState) : KeepsReads a a := ⟨rfl, .refl a, id⟩

private theorem KeepsReads.trans {a b c : TransactionState} (h : KeepsReads a b)
    (k : KeepsReads b c) :
    KeepsReads a c := ⟨k.1.trans h.1, h.2.1.trans k.2.1, k.2.2 ∘ h.2.2⟩

private theorem keepsReads_modify {t t' : TransactionState} {c : Address}
    {f : Account → Except StateError Account} (h : t.modifyState fork c f = .ok t') : KeepsReads t
        t' :=
  ⟨TransactionState.blockState_modifyState h, readsLe_modifyState h, fun w => w.modify h⟩

private theorem keepsReads_buyGas {env : BlockEnvironment fork} {t t' : TransactionState}
    {sender : Address}
    {tx : Transaction} (h : buyGas env t sender tx = .ok t') : KeepsReads t t' := by
  unfold buyGas at h
  obtain ⟨mid, h1, h2⟩ := bind_ok_iff.mp h
  exact (keepsReads_modify h1).trans (keepsReads_modify h2)

private theorem keepsReads_recordAccountRead (s : TransactionState) (a : Address) :
    KeepsReads s (s.recordAccountRead a) :=
  ⟨rfl, ⟨fun x hx => by simp [TransactionState.recordAccountRead, hx], fun _ _ hk => hk⟩,
    fun w => w.congr rfl rfl rfl fun x hx => by simp [TransactionState.recordAccountRead, hx]⟩

private theorem keepsReads_delegate {state state' : TransactionState} {authority : Address}
    {auth : Authorization} {refund : Nat}
    (h : delegate fork state authority auth = .ok (state', refund)) : KeepsReads state state' := by
  unfold delegate at h
  dsimp only at h
  obtain ⟨s1, hs1, h⟩ := bind_ok_iff.mp h
  obtain ⟨s2, hs2, h⟩ := bind_ok_iff.mp h
  cases h
  have h1 : KeepsReads state s1 :=
    ⟨TransactionState.blockState_setCode hs1, readsLe_setCode hs1, fun w => w.setCode hs1⟩
  exact h1.trans (keepsReads_modify hs2)

private theorem keepsReads_payAuthorization {acc paid : Delegations Meter} {authority : Address}
    {auth : Authorization}
    (h : payAuthorization fork acc authority auth = .ok paid) : paid.state = acc.state := by
  unfold payAuthorization at h
  split at h
  · obtain ⟨_, -, h⟩ := bind_ok_iff.mp h
    cases h
    rfl
  · cases h
    rfl

private theorem keepsReads_applyAuthorization {chainId : Nat} {acc mid : Delegations Meter}
    {auth : Authorization}
    (h : applyAuthorization fork chainId acc auth = .ok mid) : KeepsReads acc.state mid.state := by
  unfold applyAuthorization at h
  split at h
  · split at h
    · dsimp only at h
      obtain ⟨ok, -, h⟩ := bind_ok_iff.mp h
      split at h
      · obtain ⟨paid', hpaid, h⟩ := bind_ok_iff.mp h
        obtain ⟨⟨st, r⟩, hdel, h⟩ := bind_ok_iff.mp h
        cases h
        have hp := keepsReads_payAuthorization (mapError_ok_iff.mp hpaid)
        exact (keepsReads_recordAccountRead _ _).trans
          (hp ▸ keepsReads_delegate (mapError_ok_iff.mp hdel))
      · cases h
        exact keepsReads_recordAccountRead _ _
    · cases h
      exact .refl _
  · cases h
    exact .refl _

private theorem keepsReads_applyAuthorizations {chainId : Nat} {state : TransactionState}
    {accessed : Std.ExtTreeSet Address} {meter : Meter} {paid : Std.ExtTreeSet Address}
    {auths : List Authorization} {done : Delegations Meter}
    (h : applyAuthorizations fork chainId state accessed meter paid auths = .ok done) :
    KeepsReads state done.state := by
  unfold applyAuthorizations at h
  have go : ∀ (xs : List Authorization) (acc : Delegations Meter),
      KeepsReads state acc.state → xs.foldlM (applyAuthorization fork chainId) acc = .ok done →
      KeepsReads state done.state := by
    intro xs
    induction xs with
    | nil => intro acc h0 h; cases h; exact h0
    | cons auth rest ih =>
      intro acc h0 h
      rw [List.foldlM_cons] at h
      obtain ⟨mid, hmid, hrest⟩ := bind_ok_iff.mp h
      exact ih mid (h0.trans (keepsReads_applyAuthorization hmid)) hrest
  exact go auths { state, accessed, refund := 0, meter, paidWrites := paid, delegated := ∅ }
    (.refl state) h

private theorem keepsReads_prepareFirstFrame {chainId : Nat} {message : Message fork}
    {state : TransactionState} {substate : Substate} {auths : List Authorization}
    {paid : Std.ExtTreeSet Address} {first : FirstFrame fork Meter}
    (h : prepareFirstFrame (Meter := Meter) chainId message state substate auths paid =
      .ok first) : KeepsReads state first.state :=
  prepareFirstFrame_state_of (P := KeepsReads state) (.refl state)
    (fun _ hdone => keepsReads_applyAuthorizations hdone)
    (fun s a hs => hs.trans (keepsReads_recordAccountRead s a)) h

private theorem keepsReads_processMessageCall [LawfulGasMeter Meter] (hp : .paris ≤ fork)
    {chainId : Nat} {message : Message fork}
    {state : TransactionState} {substate : Substate} {auths : List Authorization}
    {paid : Std.ExtTreeSet Address} {output : CallOutput}
    (h : processMessageCall (Meter := Meter) chainId message state substate auths paid =
      .ok output) : KeepsReads state output.state := by
  rw [processMessageCall_unfold] at h
  generalize hfirst : prepareFirstFrame (Meter := Meter) _ _ _ _ _ _ = prepared at h
  rcases prepared with ⟨e, read⟩ | first
  · by_cases ha : e.aborts
    · simp only [ha, ite_true] at h; cases h
    · simp only [ha] at h; cases h
      have le := readsLe_prepareFirstFrame_error hfirst
      exact ⟨rfl, ⟨le.accountReads, le.storageReads⟩, fun w => w.congr rfl rfl rfl le.accountReads⟩
  dsimp only at h
  refine (keepsReads_prepareFirstFrame hfirst).trans ?_
  generalize ht : message.target = place at h
  cases place with
  | none =>
    obtain ⟨⟨evm, used⟩, hrun, h⟩ := bind_ok_iff.mp h
    cases h
    rw [state_ofFrame]
    exact ⟨blockState_processCreateMessage hrun, readsLe_processCreateMessage hrun,
      ((writesRead_induction hp _).2 _ _ _ _ _ rfl _ hrun).2⟩
  | some _ =>
    obtain ⟨⟨evm, used⟩, hrun, h⟩ := bind_ok_iff.mp h
    cases h
    rw [state_ofFrame]
    exact ⟨blockState_processMessage hrun, readsLe_processMessage hrun,
      ((writesRead_induction hp _).1 _ _ _ _ _ rfl _ hrun).2⟩

private theorem writesRead_ofBlock (block : BlockState) : WritesRead (.ofBlock block) := by
  intro a ha
  simp [TransactionState.ofBlock] at ha

end

section
variable {fork : Fork} {Meter : Type} [GasMeter Meter] [LawfulGasMeter Meter]

/-- At the end of the message of each run, the beneficiary is not among the account reads. -/
private def BeneficiaryUnread (Meter : Type) [GasMeter Meter] [LawfulGasMeter Meter]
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
    -- The run takes these steps.
    (run : TransactionRun Meter env block included tx out target bought message output settled) :
    -- The message reads the sender, and runs on `block`.
    included.sender ∈ output.state.accountReads ∧ output.state.blockState = block ∧
      -- Every write is read, and so is every account marked for deletion.
      WritesRead output.state ∧ (∀ a ∈ output.accountsToDelete, a ∈ output.state.accountReads) ∧
      -- No account is touched, as from Paris.
      output.touchedAccounts.toList = [] := by
  have hp : Fork.paris ≤ fork := Nat.le_trans (by decide) hd
  obtain ⟨htarget, hbought, hmessage, hout, -, -, -⟩ := run
  have g := (keepsReads_buyGas hbought).trans (keepsReads_processMessageCall hp hout)
  have hsender : included.sender ∈ bought.accountReads := by
    unfold buyGas at hbought
    obtain ⟨mid, h1, h2⟩ := bind_ok_iff.mp hbought
    exact TransactionState.mem_accountReads_modifyState h2
  have hcr := createdRead_processMessageCall (message := { message with
      reservoir := (allocateGas fork tx included.intrinsicGas).reservoir }) (fun a ha => by
    rw [createdAccounts_buyGas hbought] at ha
    simp [TransactionState.ofBlock] at ha)
    (recipient_of_transactionMessage (message := message) htarget hmessage) hout
  exact ⟨(keepsReads_processMessageCall hp hout).2.1.accountReads _ hsender, g.1,
    g.2.2 (writesRead_ofBlock block), fun a ha => hcr a
      (accountsToDelete_processMessageCall hd hout (by simp) a ha),
    List.eq_nil_iff_forall_not_mem.mpr fun a ha => by
      simpa using touchedAccounts_processMessageCall hp hout a (Std.ExtTreeSet.mem_toList.mp ha)⟩

/-- A state over `block` that never read `c` holds the account and storage of `c` as the block. -/
private theorem same_of_unread {c : Address} {t : TransactionState} {block : BlockState}
    -- The state runs over `block`.
    (b : t.blockState = block)
    -- Every address that it writes, it read.
    (w : WritesRead t)
    -- It never read `c`.
    (q : c ∉ t.accountReads) :
    -- The account of `c` is the one of the block.
    t.getAccountOptional c = (TransactionState.ofBlock block).getAccountOptional c ∧
      -- So is each storage slot of `c`.
      ∀ k, t.getStorage c k = (TransactionState.ofBlock block).getStorage c k := by
  have h1 : t.accountWrites[c]? = (TransactionState.ofBlock block).accountWrites[c]? := by
    have := fun h => q (w c (.inl h))
    simpa [TransactionState.ofBlock] using this
  have h2 : t.storageWrites[c]? = (TransactionState.ofBlock block).storageWrites[c]? := by
    have := fun h => q (w c (.inr (.inl h)))
    simpa [TransactionState.ofBlock] using this
  have h3 : c ∈ t.storageClears ↔ c ∈ (TransactionState.ofBlock block).storageClears := by
    have := fun h => q (w c (.inr (.inr h)))
    simpa [TransactionState.ofBlock] using this
  refine ⟨?_, fun k => ?_⟩
  · unfold TransactionState.getAccountOptional; rw [h1, b]; rfl
  · unfold TransactionState.getStorage StorageMap.slot; rw [h2, b]; simp only [h3]; rfl

/-- A run whose code does not read the beneficiary pays it the fee, and does nothing else to it. -/
private theorem run_feeOnly (hd : .dencun ≤ fork) {env : BlockEnvironment fork}
    {block : BlockState} {included : Included} {tx : Transaction} {out : TransactionOutput}
    (h : runTransaction Meter env block included tx = .ok out)
    (calm : BeneficiaryUnread Meter env block included tx out) :
    FeeOnly env.coinbase (priorityFeeOf (baseFeeOf env) out.gasUsed tx) block out.state := by
  have hp : Fork.paris ≤ fork := Nat.le_trans (by decide) hd
  obtain ⟨target, bought, message, output, settled, run⟩ := runTransaction_eq_ok h
  have q := calm _ _ _ _ _ run
  obtain ⟨hs, hb, ht, hm, untouched⟩ := message_facts hd run
  obtain ⟨-, -, -, -, -, hsettle, hdel⟩ := run
  obtain ⟨sameAccount, sameStorage⟩ := same_of_unread hb ht q
  exact tail_feeOnly hp sameAccount sameStorage (fun e => q (e ▸ hs)) (fun e => q (hm _ e))
    untouched hsettle hdel

/-- A run that does not read the beneficiary before its fee runs alike on an agreeing state.

The states agree on the reads of the run, and the fee fits the balance of the beneficiary. -/
private theorem run_on_other (hd : .dencun ≤ fork) {env : BlockEnvironment fork}
    {block other : BlockState} {included : Included} {tx : Transaction} {out : TransactionOutput}
    {account : Address → Prop} {slot : Address → Bytes32 → Prop} {code : Hash32 → Prop}
    -- The code set holds the code hash in `block` of each account in the account set.
    (covers : CoversBlock block account code)
    -- The two block states agree on the three sets.
    (hagree : BlockState.AgreesOn account slot code block other)
    -- The run on `block` gives `out`, and does not read the beneficiary before its fee.
    (h : runTransaction Meter env block included tx = .ok out)
    (calm : BeneficiaryUnread Meter env block included tx out)
    -- Every read of its message is in the sets.
    (hreads : ∀ target bought message output settled,
      TransactionRun Meter env block included tx out target bought message output settled →
        ReadsIn account slot output.state)
    -- The fee fits the balance of the beneficiary in `other`.
    (fit : ((TransactionState.ofBlock other).getAccount env.coinbase).balance.toNat +
      priorityFeeOf (baseFeeOf env) out.gasUsed tx < 2 ^ 256) :
    -- The run on `other` succeeds.
    ∃ out', runTransaction Meter env other included tx = .ok out' ∧
      -- Its output is `out` but for its state.
      out' = { out with state := out'.state } ∧
      -- It does not read the beneficiary before its fee either.
      BeneficiaryUnread Meter env other included tx out' ∧
      -- The two final states agree off the beneficiary.
      AgreesOff env.coinbase account slot code out.state out'.state := by
  have hp : Fork.paris ≤ fork := Nat.le_trans (by decide) hd
  obtain ⟨target, bought, message, output, settled, used, final, htarget, hbought, hmessage, hout,
    hsettle, hfinal, hout_eq⟩ := runTransaction_eq_ok_iff.mp h
  have run : TransactionRun Meter env block included tx out target bought message output settled :=
    ⟨htarget, hbought, hmessage, hout, by rw [hout_eq], by rw [hout_eq]; exact hsettle,
      by rw [hout_eq]; exact hfinal⟩
  subst hout_eq
  have q := calm _ _ _ _ _ run
  have hr := hreads _ _ _ _ _ run
  obtain ⟨hs, hb, ht, hm, untouched⟩ := message_facts hd run
  have ne : env.coinbase ≠ included.sender := fun e => q (e ▸ hs)
  obtain ⟨htarget', bought', s', hbought', hout', agree⟩ :=
    transactionMessage_agrees covers hagree htarget hbought hmessage hout (hr.account _ hs) hr
  have q' : env.coinbase ∉ s'.accountReads := by rw [agree.tracker.accountReads]; exact q
  have g' := (keepsReads_buyGas hbought').trans (keepsReads_processMessageCall hp hout')
  have sameAccount' := (same_of_unread g'.1 (g'.2.2 (writesRead_ofBlock other)) q').1
  obtain ⟨settled', final', hsettle', hfinal', off⟩ :=
    tail_off hp (.of_agrees agree) sameAccount' ne (hr.account _ hs)
      (fun a ha => ⟨fun e => q (e ▸ hm a ha), hr.account _ (hm a ha)⟩) untouched
      hsettle hfinal fit
  refine ⟨_, runTransaction_eq_ok_iff.mpr ⟨target, bought', message, { output with state := s' },
    settled', used, final', htarget', hbought', hmessage, hout', hsettle', hfinal', rfl⟩, rfl, ?_,
    off⟩
  · intro t2 b2 m2 o2 st2 run2
    obtain ⟨-, -, -, rfl, -⟩ := TransactionRun.unique (h' := run2)
      ⟨htarget', hbought', hmessage, hout', rfl, hsettle', hfinal'⟩
    exact q'

end

section
variable {fork : Fork} {Meter : Type} [GasMeter Meter] [LawfulGasMeter Meter]

/-- The block state after a transaction whose run ends in `t`. -/
private abbrev blockAfter (t : TransactionState) : BlockState := t.incorporateTxIntoBlock.blockState

/-- The block after a run reads each slot as the run left it. -/
private theorem blockAfter_storage (t : TransactionState) (x : Address) (k : Bytes32) :
    (TransactionState.ofBlock (blockAfter t)).getStorage x k = t.getStorage x k :=
  TransactionState.getStorage_incorporateTxIntoBlock t x k

/-- The block after a run reads each code as the run left it. -/
private theorem blockAfter_code (t : TransactionState) (h : Hash32) :
    (TransactionState.ofBlock (blockAfter t)).getCode h = t.getCode h :=
  TransactionState.getCode_incorporateTxIntoBlock t h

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

/-! ### The beneficiary -/

private theorem FeeOnly.getAccount {c : Address} {fee : Nat} {block : BlockState}
    {t : TransactionState}
    (h : FeeOnly c fee block t) :
    t.getAccount c = { (TransactionState.ofBlock block).getAccount c with
      balance := ((TransactionState.ofBlock block).getAccount c).balance +
        BitVec.ofNat 256 fee } := by
  unfold TransactionState.getAccount
  rw [h.acct]
  split
  · rename_i d
    exact d.symm
  · rfl

/-- An amount that fits adds to the balance without wrapping. -/
private theorem toNat_balance_add {x : Account} {fee : Nat}
    -- The new balance fits in 256 bits.
    (h : x.balance.toNat + fee < 2 ^ 256) :
    -- The sum does not wrap.
    (x.balance + BitVec.ofNat 256 fee).toNat = x.balance.toNat + fee := by
  have hb : (BitVec.ofNat 256 fee).toNat = fee := by simp; omega
  simp only [BitVec.toNat_add, hb]
  exact Nat.mod_eq_of_lt h

/-- An account that a fitting credit makes empty was empty before it. -/
private theorem eq_empty_of_credit {x : Account} {fee : Nat}
    -- The new balance fits in 256 bits.
    (h : x.balance.toNat + fee < 2 ^ 256)
    -- The credited account is empty.
    (d : { x with balance := x.balance + BitVec.ofNat 256 fee } = EMPTY_ACCOUNT) :
    -- The account was empty before.
    x = EMPTY_ACCOUNT := by
  have hb := toNat_balance_add h
  obtain ⟨n, b, code⟩ := x
  simp only [EMPTY_ACCOUNT, Account.mk.injEq] at d ⊢
  rw [d.2.1] at hb
  exact ⟨d.1, BitVec.eq_of_toNat_eq (by simp at hb ⊢; omega), d.2.2⟩

private theorem FeeOnly.storage {c : Address} {fee : Nat} {block : BlockState}
    {t : TransactionState}
    (h : FeeOnly c fee block t)
    (clean : (TransactionState.ofBlock block).getAccount c = EMPTY_ACCOUNT →
      ∀ k, (TransactionState.ofBlock block).getStorage c k = 0) (k : Bytes32) :
    t.getStorage c k = (TransactionState.ofBlock block).getStorage c k := by
  rw [h.sto k]
  split
  · rename_i d
    exact (clean (eq_empty_of_credit h.fits d) k).symm
  · rfl

end

section
variable {fork : Fork} {Meter : Type} [GasMeter Meter] [LawfulGasMeter Meter]

/-- No account or slot that the run ending in `s` writes, `c` apart, is accessed in `t`. -/
private def WritesApart (c : Address) (s t : TransactionState) : Prop :=
  (∀ x, x ≠ c → x ∈ s.accountWrites → ¬ accessedAccount t x) ∧
  ∀ x k, (s.storageWrites.slot x k).isSome ∨ x ∈ s.storageClears → ¬ accessedSlot t x k

/-- The block state `B` is `B0` with the writes of the runs `o i` for `i` in `l`.

The beneficiary `c` holds its account in `B0` plus the fees `f i` of those runs. -/
private structure MergedRuns (c : Address) (o : Nat → TransactionState) (f : Nat → Nat)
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
    { (TransactionState.ofBlock B0).getAccount c with
      balance := ((TransactionState.ofBlock B0).getAccount c).balance +
        BitVec.ofNat 256 (l.map f).sum }
  tipO : l ≠ [] → (TransactionState.ofBlock B).getAccountOptional c =
    if (TransactionState.ofBlock B).getAccount c = EMPTY_ACCOUNT then none
    else some ((TransactionState.ofBlock B).getAccount c)
  tipN : l = [] → B = B0
  fits : ((TransactionState.ofBlock B0).getAccount c).balance.toNat + (l.map f).sum < 2 ^ 256

private theorem MergedRuns.nil (c : Address) (o : Nat → TransactionState) (f : Nat → Nat)
    (B0 : BlockState) :
    MergedRuns c o f B0 [] B0 where
  accW := by simp
  accN _ _ _ := rfl
  stoW := by simp
  stoC := by simp
  stoN _ _ _ _ := rfl
  codW := by simp
  codN _ _ := rfl
  tip := by simp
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

/-- An empty beneficiary of a merged state has no storage, as no empty account of the first one. -/
private theorem MergedRuns.emptyNoStorage (m : MergedRuns c o f B0 l B)
    (clean : EmptyAccountsHoldNoStorage B0) :
    (TransactionState.ofBlock B).getAccount c = EMPTY_ACCOUNT →
      ∀ k, (TransactionState.ofBlock B).getStorage c k = 0 := by
  intro d k
  rw [m.stoN c k (fun h => absurd rfl h) fun h => absurd rfl h]
  rw [m.tip] at d
  have e := eq_empty_of_credit m.fits d
  refine clean c ?_ k
  unfold TransactionState.EmptyAt
  rw [e]
  exact ⟨rfl, rfl, rfl⟩

/-- On what the run `i` uses, a merged state agrees with the first state. -/
private theorem MergedRuns.agrees (m : MergedRuns c o f B0 l B) {t : TransactionState}
    (free : ∀ j ∈ l, WritesApart c (o j) t) (codes : HasCodes (.ofBlock B0))
    (one : ∀ j ∈ l, ∀ h, h ≠ EMPTY_CODE_HASH → ∀ d d', (o j).codeWrites[h]? = some d →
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
    rw [m.codW _ e i hi d hw, hd', one i hi _ e d d' hw hd']

/-- One more run on a merged state gives a merged state. -/
private theorem MergedRuns.step (m : MergedRuns c o f B0 l B) {i : Nat} {t : TransactionState}
    -- The run ends in `t` on `B`, pays `c` the fee `f i` only, and `c` empty has no storage.
    (b : t.blockState = B) (tip : FeeOnly c (f i) B t) (clean : EmptyAccountsHoldNoStorage B0)
    -- Off `c`, the writes of `t` are those of the run `i`.
    (off : ∀ x, x ≠ c → t.accountWrites[x]? = (o i).accountWrites[x]? ∧
      t.storageWrites[x]? = (o i).storageWrites[x]? ∧
      (x ∈ t.storageClears ↔ x ∈ (o i).storageClears))
    -- So are its written codes.
    (cod : t.codeWrites = (o i).codeWrites)
    -- The run `i` and the merged runs write nothing that the other accesses.
    (free : ∀ j ∈ l, WritesApart c (o j) (o i)) (free' : ∀ j ∈ l, WritesApart c (o i) (o j))
    -- They write one code under each hash.
    (one : ∀ j ∈ l, ∀ (h : Hash32), h ≠ EMPTY_CODE_HASH → ∀ (d d' : ByteArray),
      (o j).codeWrites[h]? = some d → (o i).codeWrites[h]? = some d' → d = d') :
    -- The block after `t` merges the runs and `i`.
    MergedRuns c o f B0 (l ++ [i]) (blockAfter t) := by
  have mem : ∀ x, x ≠ c → (x ∈ t.accountWrites ↔ x ∈ (o i).accountWrites) := fun x hx => by
    rw [Std.ExtTreeMap.mem_iff_isSome_getElem?, Std.ExtTreeMap.mem_iff_isSome_getElem?,
      (off x hx).1]
  have slot : ∀ x k, x ≠ c → t.storageWrites.slot x k = (o i).storageWrites.slot x k :=
    fun x k hx => by unfold StorageMap.slot; rw [(off x hx).2.1]
  have sum : ((l ++ [i]).map f).sum = (l.map f).sum + f i := by simp
  have tb : (TransactionState.ofBlock (blockAfter t)).getAccount c =
      { (TransactionState.ofBlock B0).getAccount c with
        balance := ((TransactionState.ofBlock B0).getAccount c).balance +
          BitVec.ofNat 256 ((l ++ [i]).map f).sum } := by
    rw [TransactionState.getAccount_ofBlock_incorporateTxIntoBlock, tip.getAccount, m.tip, sum,
      BitVec.ofNat_add, BitVec.add_assoc]
  constructor
  · intro x hx j hj w
    rw [TransactionState.getAccountOptional_ofBlock_incorporateTxIntoBlock]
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
    rw [TransactionState.getAccountOptional_ofBlock_incorporateTxIntoBlock,
      account_unwritten b fun w' => w i (by simp) ((mem x hx).mp w')]
    exact m.accN x hx fun j hj => w j (by simp [hj])
  · intro x k hx j hj w
    rw [blockAfter_storage]
    rcases List.mem_append.mp hj with hj | hj
    · have n : ¬ ((o i).storageWrites.slot x k).isSome := fun w' =>
        (free j hj).2 x k (.inl w) (.inr w')
      have n' : x ∉ (o i).storageClears := fun w' => (free' j hj).2 x k (.inr w') (.inr w)
      rw [storage_unwritten b (by rwa [slot x k hx]) fun w' => n' ((off x hx).2.2.mp w'),
        m.stoW x k hx j hj w]
    · obtain rfl := List.mem_singleton.mp hj
      exact getStorage_of_slot (slot x k hx) w
  · rintro x k hx w ⟨j, hj, cl⟩
    rw [blockAfter_storage]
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
    rw [blockAfter_storage]
    have old := m.stoN x k (fun hx j hj => w hx j (by simp [hj]))
      fun hx j hj => cl hx j (by simp [hj])
    by_cases hx : x = c
    · subst hx
      rw [tip.storage (m.emptyNoStorage clean), old]
    · rw [storage_unwritten b (by rw [slot x k hx]; exact w hx i (by simp))
        fun w' => cl hx i (by simp) ((off x hx).2.2.mp w'), old]
  · intro h e j hj d w
    rw [blockAfter_code, code_cases t b, cod]
    simp only [e, ↓reduceIte]
    rcases List.mem_append.mp hj with hj | hj
    · cases hw : (o i).codeWrites[h]? with
      | none => exact m.codW h e j hj d w
      | some d' => simp only [one j hj h e d d' w hw]
    · obtain rfl := List.mem_singleton.mp hj
      rw [w]
  · intro h w
    rw [blockAfter_code, code_cases t b, cod, w i (by simp)]
    by_cases e : h = EMPTY_CODE_HASH
    · simp [e, TransactionState.getCode]
    · simp only [e, ↓reduceIte]
      exact m.codN h fun j hj => w j (by simp [hj])
  · exact tb
  · intro _
    rw [TransactionState.getAccountOptional_ofBlock_incorporateTxIntoBlock,
      TransactionState.getAccount_ofBlock_incorporateTxIntoBlock, tip.acct, tip.getAccount]
  · simp
  · have := tip.fits
    rw [m.tip, toNat_balance_add m.fits] at this
    rw [sum]; omega

/-- Two states merged from the same runs, in any order, hold the same data. -/
private theorem MergedRuns.same {l' : List Nat} {B' : BlockState} (m : MergedRuns c o f B0 l B)
    (m' : MergedRuns c o f B0 l' B') (p : l'.Perm l) :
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
private theorem beneficiaryUnread_reads {env : BlockEnvironment fork} {bl : BlockState}
    {i : Included} {t : Transaction} {o : TransactionOutput}
    -- The run does not read the beneficiary before its fee.
    (calm : BeneficiaryUnread Meter env bl i t o)
    (target : Address) (bought : TransactionState) (message : Message fork) (output : CallOutput)
    (settled : TransactionState)
    -- The run takes these steps.
    (run : TransactionRun Meter env bl i t o target bought message output settled) :
    -- Each read of the message is accessed by the run, and not the beneficiary.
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
    (run : runTransaction Meter env bl i t = .ok o) (calm : BeneficiaryUnread Meter env bl i t o) :
    accessedAccount o.state i.sender ∧ i.sender ≠ env.coinbase := by
  obtain ⟨target, bought, message, output, settled, r⟩ := runTransaction_eq_ok run
  exact (beneficiaryUnread_reads calm _ _ _ _ _ r).account _ (message_facts hd r).1

variable {env : BlockEnvironment fork} {o : Nat → TransactionOutput} {B0 : BlockState}

/-- A run moves from one merged state to another, and merges there too. -/
private theorem runOnMerged (hd : .dencun ≤ fork) {l0 l : List Nat} {S B : BlockState}
    {i : Nat} {I : Included} {T : Transaction} {f : Nat → Nat}
    -- The run `i` starts on `S`, which merges the runs `l0`; `B` merges the runs `l`.
    (m0 : MergedRuns env.coinbase (fun j => (o j).state) f B0 l0 S)
    (m : MergedRuns env.coinbase (fun j => (o j).state) f B0 l B)
    -- The fee of the run `i` is `f i`.
    (hf : f i = priorityFeeOf (baseFeeOf env) (o i).gasUsed T)
    -- The run `i` gives `o i` on `S`, and does not read the beneficiary before its fee.
    (run : runTransaction Meter env S I T = .ok (o i))
    (calm : BeneficiaryUnread Meter env S I T (o i))
    -- The runs of `l0` write nothing that the run `i` accesses.
    (free0 : ∀ j ∈ l0, WritesApart env.coinbase (o j).state (o i).state)
    -- Nor do the runs of `l`.
    (free : ∀ j ∈ l, WritesApart env.coinbase (o j).state (o i).state)
    -- The run `i` writes nothing that the runs of `l` access.
    (free' : ∀ j ∈ l, WritesApart env.coinbase (o i).state (o j).state)
    -- The first state holds every code, and no empty account has storage there.
    (codes : HasCodes (.ofBlock B0)) (clean : EmptyAccountsHoldNoStorage B0)
    -- Each code written by those runs is the one of the first state under its hash.
    (one : ∀ j, j ∈ l0 ∨ j ∈ l → ∀ (h : Hash32), h ≠ EMPTY_CODE_HASH → ∀ (d d' : ByteArray),
      (o j).state.codeWrites[h]? = some d →
      (TransactionState.ofBlock B0).getCode h = .ok d' → d = d')
    -- And the one that the run `i` writes under it.
    (one' : ∀ j ∈ l, ∀ (h : Hash32), h ≠ EMPTY_CODE_HASH → ∀ (d d' : ByteArray),
      (o j).state.codeWrites[h]? = some d → (o i).state.codeWrites[h]? = some d' → d = d')
    -- The fees so far fit the balance of the beneficiary.
    (fit : ((TransactionState.ofBlock B0).getAccount env.coinbase).balance.toNat +
      (l.map f).sum + f i < 2 ^ 256) :
    -- The run `i` passes on `B` each inclusion check that it passed on `S`.
    (∀ used, checkInclusion env.chainId env used (.ofBlock S) T = .ok I →
      checkInclusion env.chainId env used (.ofBlock B) T = .ok I) ∧
    -- It runs on `B` with the same output but for its state, and merges with the runs of `l`.
    ∃ out, runTransaction Meter env B I T = .ok out ∧ out = { o i with state := out.state } ∧
      MergedRuns env.coinbase (fun j => (o j).state) f B0 (l ++ [i]) (blockAfter out.state) := by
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
    (a0.symm.trans a) run calm (beneficiaryUnread_reads calm)
    (by rw [m.tip, toNat_balance_add m.fits, ← hf]; exact fit)
  have u : out.gasUsed = (o i).gasUsed := by rw [e]
  have tip := run_feeOnly hd hout calm'
  rw [u, ← hf] at tip
  exact ⟨out, hout, e, m.step (keepsCodeOrigin_runTransaction hout).1 tip clean
    (fun x hx => ⟨off.acc x hx, off.sto x hx, off.clr x hx⟩) off.cod free free' one'⟩

/-- The rest of an order runs from a merged state. -/
private theorem runsInOrder (hd : .dencun ≤ fork) {n : Nat} {S : Nat → BlockState}
    {I : Nat → Included} {T : Nat → Transaction} {f : Nat → Nat}
    -- In the first order, each state merges the runs before it.
    (m0 : ∀ i, i ≤ n → MergedRuns env.coinbase (fun j => (o j).state) f B0 (List.range i) (S i))
    -- The fee of each run is `f i`.
    (hf : ∀ i, f i = priorityFeeOf (baseFeeOf env) (o i).gasUsed (T i))
    -- Each run gives `o i`.
    (run : ∀ i, i < n → runTransaction Meter env (S i) (I i) (T i) = .ok (o i))
    -- No run reads the beneficiary before its fee.
    (calm : ∀ i, i < n → BeneficiaryUnread Meter env (S i) (I i) (T i) (o i))
    -- No run writes what another one accesses, the beneficiary apart.
    (free : ∀ i j, i < n → j < n → i ≠ j → WritesApart env.coinbase (o i).state (o j).state)
    -- The first state holds every code, and no empty account has storage there.
    (codes : HasCodes (.ofBlock B0)) (clean : EmptyAccountsHoldNoStorage B0)
    -- Each written code is the one of the first state under its hash.
    (one : ∀ j, j < n → ∀ (h : Hash32), h ≠ EMPTY_CODE_HASH → ∀ (d d' : ByteArray),
      (o j).state.codeWrites[h]? = some d →
      (TransactionState.ofBlock B0).getCode h = .ok d' → d = d')
    -- And the one that any other run writes under it.
    (one' : ∀ i j, i < n → j < n → ∀ (h : Hash32), h ≠ EMPTY_CODE_HASH → ∀ (d d' : ByteArray),
      (o j).state.codeWrites[h]? = some d → (o i).state.codeWrites[h]? = some d' → d = d') :
    -- From a state `B` that merges the runs `l1`, the runs `l` that remain run in their order.
    ∀ (l l1 : List Nat) (B : BlockState), (l1 ++ l).Perm (List.range n) →
      MergedRuns env.coinbase (fun j => (o j).state) f B0 l1 B →
      ∃ (S' : Nat → BlockState) (o' : Nat → TransactionOutput), S' 0 = B ∧
        -- Each passes its inclusion checks and runs, with its output but for its state.
        (∀ k (hk : k < l.length),
          (∀ used, checkInclusion env.chainId env used (.ofBlock (S l[k])) (T l[k]) =
              .ok (I l[k]) →
            checkInclusion env.chainId env used (.ofBlock (S' k)) (T l[k]) = .ok (I l[k])) ∧
          runTransaction Meter env (S' k) (I l[k]) (T l[k]) = .ok (o' k) ∧
          S' (k + 1) = blockAfter (o' k).state ∧ o' k = { o l[k] with state := (o' k).state }) ∧
        -- The last state merges all the runs.
        MergedRuns env.coinbase (fun j => (o j).state) f B0 (l1 ++ l) (S' l.length)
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
    obtain ⟨inc, out, hout, e, m'⟩ := runOnMerged hd (m0 i (Nat.le_of_lt hi)) m (hf i) (run i hi)
      (calm i hi)
      (fun j hj => have := List.mem_range.mp hj; free j i (by omega) hi (by omega))
      (fun j hj => free j i (lt j (by simp [hj])) hi (ne j hj))
      (fun j hj => free i j hi (lt j (by simp [hj])) (ne j hj).symm) codes clean
      (fun j hj => one j (hj.elim (fun h => by have := List.mem_range.mp h; omega)
        fun h => lt j (by simp [h])))
      (fun j hj => one' i j hi (lt j (by simp [hj]))) (by omega)
    obtain ⟨S', o', h0, h, last⟩ := runsInOrder hd m0 hf run calm free codes clean one one' l
      (l1 ++ [i]) (blockAfter out.state) (by simpa using p) m'
    refine ⟨fun k => k.casesOn B S', fun k => k.casesOn out o', rfl, fun k hk => ?_, ?_⟩
    · cases k with
      | zero => exact ⟨inc, hout, h0, e⟩
      | succ k => exact h k (by simpa using hk)
    · simpa using last

/-- Runs that do not touch each other's data give the same outputs and state in any order. -/
private theorem runsAnyOrder (hd : .dencun ≤ fork) {n : Nat} {S : Nat → BlockState}
    {I : Nat → Included} {T : Nat → Transaction}
    -- The runs follow one another.
    (run : ∀ i, i < n → runTransaction Meter env (S i) (I i) (T i) = .ok (o i) ∧
      S (i + 1) = blockAfter (o i).state)
    -- No run reads the beneficiary before its fee.
    (calm : ∀ i, i < n → BeneficiaryUnread Meter env (S i) (I i) (T i) (o i))
    -- No run writes what another one accesses, the beneficiary apart.
    (free : ∀ i j, i < n → j < n → i ≠ j → WritesApart env.coinbase (o i).state (o j).state)
    -- The first state holds every code, and no empty account has storage there.
    (codes : HasCodes (.ofBlock (S 0))) (clean : EmptyAccountsHoldNoStorage (S 0))
    -- Each written code is the one of the first state under its hash.
    (one : ∀ j, j < n → ∀ (h : Hash32), h ≠ EMPTY_CODE_HASH → ∀ (d d' : ByteArray),
      (o j).state.codeWrites[h]? = some d →
      (TransactionState.ofBlock (S 0)).getCode h = .ok d' → d = d')
    -- And the one that any other run writes under it.
    (one' : ∀ i j, i < n → j < n → ∀ (h : Hash32), h ≠ EMPTY_CODE_HASH → ∀ (d d' : ByteArray),
      (o j).state.codeWrites[h]? = some d → (o i).state.codeWrites[h]? = some d' → d = d')
    -- Any order of the runs.
    (l : List Nat) (p : l.Perm (List.range n)) :
    -- The runs in that order start from the same state.
    ∃ (S' : Nat → BlockState) (o' : Nat → TransactionOutput), S' 0 = S 0 ∧
      -- Each passes its inclusion checks and runs, with its output but for its state.
      (∀ k (hk : k < l.length),
          (∀ used, checkInclusion env.chainId env used (.ofBlock (S l[k])) (T l[k]) =
              .ok (I l[k]) →
            checkInclusion env.chainId env used (.ofBlock (S' k)) (T l[k]) = .ok (I l[k])) ∧
          runTransaction Meter env (S' k) (I l[k]) (T l[k]) = .ok (o' k) ∧
        S' (k + 1) = blockAfter (o' k).state ∧ o' k = { o l[k] with state := (o' k).state }) ∧
      -- The last states hold the same accounts.
      (∀ x, (TransactionState.ofBlock (S' n)).getAccountOptional x =
        (TransactionState.ofBlock (S n)).getAccountOptional x) ∧
      -- The last states hold the same storage.
      (∀ x k, (TransactionState.ofBlock (S' n)).getStorage x k =
        (TransactionState.ofBlock (S n)).getStorage x k) ∧
      -- The last states hold the same codes.
      ∀ h, (TransactionState.ofBlock (S' n)).getCode h =
        (TransactionState.ofBlock (S n)).getCode h := by
  let f : Nat → Nat := fun i => priorityFeeOf (baseFeeOf env) (o i).gasUsed (T i)
  have m0 : ∀ i, i ≤ n →
      MergedRuns env.coinbase (fun j => (o j).state) f (S 0) (List.range i) (S i) := by
    intro i
    induction i with
    | zero => exact fun _ => .nil _ _ _ _
    | succ i ih =>
      intro hi
      have lt : ∀ j ∈ List.range i, j < i := fun j hj => List.mem_range.mp hj
      rw [(run i hi).2, List.range_succ]
      exact (ih (by omega)).step (keepsCodeOrigin_runTransaction (run i hi).1).1
        (run_feeOnly hd (run i hi).1 (calm i hi)) clean (fun _ _ => ⟨rfl, rfl, Iff.rfl⟩) rfl
        (fun j hj => free j i (by have := lt j hj; omega) hi (by have := lt j hj; omega))
        (fun j hj => free i j hi (by have := lt j hj; omega) (by have := lt j hj; omega))
        (fun j hj => one' i j hi (by have := lt j hj; omega))
  obtain ⟨S', o', h0, h, last⟩ := runsInOrder hd m0 (fun _ => rfl) (fun i hi => (run i hi).1) calm
    free codes clean one one' l [] (S 0) (by simpa using p) (.nil _ _ _ _)
  have len : l.length = n := by rw [p.length_eq, List.length_range]
  rw [len, List.nil_append] at last
  exact ⟨S', o', h0, h, (m0 n (Nat.le_refl n)).same last p⟩

end

/-- A run of a chain writes a code that collides under Keccak-256 with a code of the chain.

The other code is in the first state of the chain, or another run writes it. -/
def RunCodesCollide (start : BlockState) (count : Nat) (finalStates : Nat → TransactionState) :
    Prop :=
  ∃ index codeHash first second, index < count ∧
    -- The run `index` writes `first` under the code hash.
    (finalStates index).codeWrites[codeHash]? = some first ∧
    -- The first state holds `second` under it, or a run writes `second` under it.
    ((TransactionState.ofBlock start).getCode codeHash = .ok second ∨
      ∃ other, other < count ∧ (finalStates other).codeWrites[codeHash]? = some second) ∧
    -- The two codes differ, and Keccak-256 gives them the same hash.
    IsCollision keccak256 (first, second)

/-- A delegation indicator collides under Keccak-256 with the code of an account with nonce 0. -/
def IndicatorCollides (start : BlockState) : Prop :=
  ∃ address indicator code,
    -- The account has nonce 0.
    ((TransactionState.ofBlock start).getAccount address).nonce = 0 ∧
    -- The state holds `code` under the code hash of the account.
    (TransactionState.ofBlock start).getCode
      ((TransactionState.ofBlock start).getAccount address).codeHash = .ok code ∧
    -- The other code is a delegation indicator.
    isValidDelegation indicator = true ∧
    -- The two codes differ, and Keccak-256 gives them the same hash.
    IsCollision keccak256 (indicator, code)

/-- From Dencun, independent transactions give the same outputs in any order.

Each output is the same but for its state, or Keccak-256 has a collision.

The last states hold the same accounts, storage and codes. -/
theorem processTransaction_perm {fork : Fork} (dencun : .dencun ≤ fork)
    (env : BlockEnvironment fork) (count : Nat) (states : Nat → BlockState)
    (checks : Nat → Included) (txs : Nat → Transaction) (outputs : Nat → TransactionOutput)
    -- The transactions run one after the other.
    (run : ∀ i, i < count → processTransaction env (states i) (checks i) (txs i) = .ok (outputs i) ∧
      states (i + 1) = (outputs i).state.incorporateTxIntoBlock.blockState)
    -- Each transaction passes the inclusion check on its state, at some gas count.
    (included : ∀ i, i < count → ∃ used,
      checkInclusion env.chainId env used (.ofBlock (states i)) (txs i) = .ok (checks i))
    -- No message has read the beneficiary before the fee, so no transaction is sent by or to it.
    (beneficiaryUnread : ∀ i, i < count →
      (.glamsterdam ≤ fork → ∀ target bought message output settled,
        TransactionRun StateGasMeter env (states i) (checks i) (txs i) (outputs i) target bought
          message output settled → env.coinbase ∉ output.state.accountReads) ∧
      (fork < .glamsterdam → ∀ target bought message output settled,
        TransactionRun Nat env (states i) (checks i) (txs i) (outputs i) target bought message
          output settled → env.coinbase ∉ output.state.accountReads))
    -- No transaction writes an account that another one reads or writes, the beneficiary apart.
    (accountsApart : ∀ i j, i < count → j < count → i ≠ j → ∀ x, x ≠ env.coinbase →
      x ∈ (outputs i).state.accountWrites → ¬ accessedAccount (outputs j).state x)
    -- No transaction writes or wipes a slot that another one reads or writes.
    (slotsApart : ∀ i j, i < count → j < count → i ≠ j → ∀ x k,
      ((outputs i).state.storageWrites.slot x k).isSome ∨ x ∈ (outputs i).state.storageClears →
        ¬ accessedSlot (outputs j).state x k)
    -- The first state holds the code of every account.
    (codes : HasCodes (.ofBlock (states 0)))
    -- Each code that the first state holds has the hash that it is read under.
    (hashed : ∀ codeHash code,
      (TransactionState.ofBlock (states 0)).getCode codeHash = .ok code →
        keccak256 code = codeHash)
    -- No account with nonce 0 in the first state holds a delegation indicator as its code.
    (indicators : ∀ address code,
      ((TransactionState.ofBlock (states 0)).getAccount address).nonce = 0 →
      (TransactionState.ofBlock (states 0)).getCode
        ((TransactionState.ofBlock (states 0)).getAccount address).codeHash = .ok code →
      isValidDelegation code = false)
    -- No empty or absent account holds a word of storage other than 0 in the first state.
    (emptyNoStorage : EmptyAccountsHoldNoStorage (states 0))
    -- Take any order of the same transactions.
    (reordered : List Nat) (perm : reordered.Perm (List.range count)) :
    -- Case 1: the runs in the new order, from the same first state, are `outputs'` on `states'`.
    (∃ (states' : Nat → BlockState) (outputs' : Nat → TransactionOutput),
      states' 0 = states 0 ∧
      (∀ k (hk : k < reordered.length),
        -- The transaction passes each inclusion check there that it passed in the first order.
        (∀ used, checkInclusion env.chainId env used (.ofBlock (states reordered[k]))
            (txs reordered[k]) = .ok (checks reordered[k]) →
          checkInclusion env.chainId env used (.ofBlock (states' k)) (txs reordered[k]) =
            .ok (checks reordered[k])) ∧
        -- It runs, and its output is the same but for the state that it is part of.
        processTransaction env (states' k) (checks reordered[k]) (txs reordered[k]) =
          .ok (outputs' k) ∧
        states' (k + 1) = (outputs' k).state.incorporateTxIntoBlock.blockState ∧
        outputs' k = { outputs reordered[k] with state := (outputs' k).state }) ∧
      -- The last states hold the same accounts.
      (∀ x, (TransactionState.ofBlock (states' count)).getAccountOptional x =
        (TransactionState.ofBlock (states count)).getAccountOptional x) ∧
      -- The last states hold the same storage.
      (∀ x k, (TransactionState.ofBlock (states' count)).getStorage x k =
        (TransactionState.ofBlock (states count)).getStorage x k) ∧
      -- The last states hold the same codes.
      ∀ h, (TransactionState.ofBlock (states' count)).getCode h =
        (TransactionState.ofBlock (states count)).getCode h) ∨
    -- Case 2: two codes of the chain are a Keccak-256 collision.
    RunCodesCollide (states 0) count (fun i => (outputs i).state) ∨
    -- Case 3: a delegation indicator collides with the code of an account with nonce 0.
    IndicatorCollides (states 0) := by
  by_cases collideIndicator : IndicatorCollides (states 0)
  · exact .inr (.inr collideIndicator)
  -- With no such collision, no account with nonce 0 has the code hash of an indicator.
  have delegations : DelegationsHaveNonce (.ofBlock (states 0)) := by
    intro address code zero _ valid same
    obtain ⟨stored, read⟩ := codes address
    refine collideIndicator ⟨address, code, stored, zero, read, valid, fun e => ?_,
      same.trans (hashed _ _ read).symm⟩
    have equal : code = stored := e
    rw [equal, indicators address stored zero read] at valid
    cases valid
  -- Each state of the chain reads each code under its hash, and keeps the delegation property.
  have fit : ∀ i, i ≤ count →
      (∀ codeHash code, (TransactionState.ofBlock (states i)).getCode codeHash = .ok code →
        keccak256 code = codeHash) ∧ DelegationsHaveNonce (.ofBlock (states i)) := by
    intro i
    induction i with
    | zero => exact fun _ => ⟨hashed, delegations⟩
    | succ i ih =>
      intro hi
      obtain ⟨hcode, hdelegations⟩ := ih (by omega)
      obtain ⟨_, hin⟩ := included i (by omega)
      have ended := processTransaction_rebuildEnd dencun hcode hdelegations (run i (by omega)).1
        (checkInclusion_sender_nonce_ne hin)
      rw [(run i (by omega)).2]
      exact ⟨fun codeHash code read => ended.code codeHash code (by rwa [blockAfter_code] at read),
        ended.delegations.ofBlock_incorporateTxIntoBlock⟩
  -- So each code that a run writes is keyed by its Keccak-256 hash.
  have keyed : ∀ i, i < count → ∀ codeHash, codeHash ≠ EMPTY_CODE_HASH → ∀ code,
      (outputs i).state.codeWrites[codeHash]? = some code → keccak256 code = codeHash := by
    intro i hi codeHash empty code written
    obtain ⟨hcode, hdelegations⟩ := fit i (by omega)
    obtain ⟨_, hin⟩ := included i hi
    refine (processTransaction_rebuildEnd dencun hcode hdelegations (run i hi).1
      (checkInclusion_sender_nonce_ne hin)).code codeHash code ?_
    unfold TransactionState.getCode
    simp [empty, written]
  by_cases collide : RunCodesCollide (states 0) count fun i => (outputs i).state
  · exact .inr (.inl collide)
  refine .inl ?_
  have free : ∀ i j, i < count → j < count → i ≠ j →
      WritesApart env.coinbase (outputs i).state (outputs j).state :=
    fun i j hi hj e => ⟨accountsApart i j hi hj e, slotsApart i j hi hj e⟩
  -- With no collision, two codes under one hash are one code.
  have one : ∀ j, j < count → ∀ (h : Hash32), h ≠ EMPTY_CODE_HASH → ∀ (d d' : ByteArray),
      (outputs j).state.codeWrites[h]? = some d →
      (TransactionState.ofBlock (states 0)).getCode h = .ok d' → d = d' :=
    fun j hj h e d d' w w' => Classical.byContradiction fun ne =>
      collide ⟨j, h, d, d', hj, w, .inl w', ne, (keyed j hj h e d w).trans (hashed h d' w').symm⟩
  have one' : ∀ i j, i < count → j < count → ∀ (h : Hash32), h ≠ EMPTY_CODE_HASH →
      ∀ (d d' : ByteArray), (outputs j).state.codeWrites[h]? = some d →
        (outputs i).state.codeWrites[h]? = some d' → d = d' :=
    fun i j hi hj h e d d' w w' => Classical.byContradiction fun ne =>
      collide ⟨j, h, d, d', hj, w, .inr ⟨i, hi, w'⟩, ne,
        (keyed j hj h e d w).trans (keyed i hi h e d' w').symm⟩
  by_cases g : .glamsterdam ≤ fork
  · simp only [processTransaction_of_glamsterdam g] at run ⊢
    exact runsAnyOrder dencun run (fun i hi => (beneficiaryUnread i hi).1 g) free codes
      emptyNoStorage one one' reordered perm
  · have g := Nat.lt_of_not_le g
    simp only [processTransaction_of_lt_glamsterdam g] at run ⊢
    exact runsAnyOrder dencun run (fun i hi => (beneficiaryUnread i hi).2 g) free codes
      emptyNoStorage one one' reordered perm

end EthLib.Execution.Blocks
