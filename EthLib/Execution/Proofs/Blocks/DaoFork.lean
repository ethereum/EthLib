module

public import EthLib.Base.ChainConfig.Networks
public import EthLib.Base.Proofs.MapM
public import EthLib.Execution.Blocks.DaoFork
public import EthLib.Execution.Proofs.State.Tracker

/-!
# Proofs: the DAO Fork

The list holds 116 distinct accounts, and the recovery contract is not among them.

After the fork every listed account holds no ether, and the recovery contract holds their ether.

Every other account is unchanged, so the fork creates and destroys no ether.

The fork succeeds exactly when the listed accounts and the contract hold under 2^256 wei in total.

On mainnet, blocks 1,920,000 to 1,920,009 must carry the fork's extra data.
-/

@[expose] public section

namespace EthLib.Execution.Blocks

open EthLib.Base
open EthLib.Execution.State
open EthLib.Execution.State.TransactionState

/-- The list holds 116 accounts. -/
theorem length_daoAccounts : DAO_ACCOUNTS.length = 116 := rfl

/-- No account appears twice in the list. -/
theorem daoAccounts_nodup : DAO_ACCOUNTS.Nodup := by
  -- Read each address as a number, so the kernel compares naturals instead of byte vectors.
  have hnodup : (DAO_ACCOUNTS.map Address.toNat).Nodup := by decide +kernel
  exact List.Pairwise.of_map _ (fun _ _ hne heq => hne (heq ▸ rfl)) hnodup

/-- The recovery contract is not in the list, so no account sends ether to itself. -/
theorem daoRecovery_not_mem : DAO_RECOVERY ∉ DAO_ACCOUNTS := by decide

/-- The ether that some accounts hold, in wei. -/
def balanceSum (tx : TransactionState) (addresses : List Address) : Nat :=
  (addresses.map fun a => (tx.getAccount a).balance.toNat).sum

/-- Moving a whole balance empties the sender and credits the recipient with it. -/
theorem moveEther_whole
    -- The fork, the states before and after, the sender and the recipient.
    {fork : Fork} {tx tx' : TransactionState} {sender recipient : Address}
    -- The sender and the recipient are different accounts.
    (hne : sender ≠ recipient)
    -- Moving the whole balance of the sender to the recipient gives `tx'`.
    (h : tx.moveEther fork sender recipient (tx.getAccount sender).balance = .ok tx') :
    -- The sender then holds no ether.
    (tx'.getAccount sender).balance = 0 ∧
      -- The recipient holds its balance before plus the balance of the sender before.
      (tx'.getAccount recipient).balance.toNat =
        (tx.getAccount recipient).balance.toNat + (tx.getAccount sender).balance.toNat ∧
      -- Every other account is unchanged.
      ∀ other, other ≠ sender → other ≠ recipient →
        tx'.getAccount other = tx.getAccount other := by
  obtain ⟨-, hfit, hsender, hrecipient, hrest⟩ := moveEther_eq_ok hne h
  -- The sender's balance minus itself is zero, and the credit stays below 2^256.
  refine ⟨by rw [hsender]; exact BitVec.sub_self _, ?_, hrest⟩
  rw [hrecipient, BitVec.toNat_add, Nat.mod_eq_of_lt hfit]

/-- A whole-balance move to an outside recipient leaves the other listed balances as they were. -/
private theorem balanceSum_moveEther_whole {fork : Fork} {tx mid : TransactionState}
    {a recipient : Address} {l : List Address} (ha : a ∉ l) (hr : recipient ∉ l)
    (hne : a ≠ recipient)
    (h : tx.moveEther fork a recipient (tx.getAccount a).balance = .ok mid) :
    balanceSum mid l = balanceSum tx l := by
  obtain ⟨-, -, hrest⟩ := moveEther_whole hne h
  unfold balanceSum
  congr 1
  apply List.map_congr_left
  intro b hb
  rw [hrest b (fun he => ha (he ▸ hb)) (fun he => hr (he ▸ hb))]

/-- Moving each listed balance to an outside recipient empties the list and credits the recipient.

The listed accounts are distinct.

Every other account is left alone. -/
theorem foldlM_moveEther {fork : Fork} (recipient : Address) :
    ∀ (l : List Address) (tx tx' : TransactionState), l.Nodup → recipient ∉ l →
      l.foldlM (fun tx a => tx.moveEther fork a recipient (tx.getAccount a).balance) tx = .ok tx' →
      (∀ a ∈ l, (tx'.getAccount a).balance = 0) ∧
        (tx'.getAccount recipient).balance.toNat =
          (tx.getAccount recipient).balance.toNat + balanceSum tx l ∧
        ∀ other, other ∉ l → other ≠ recipient → tx'.getAccount other = tx.getAccount other := by
  intro l
  induction l with
  | nil =>
    intro tx tx' _ _ h
    simp only [List.foldlM, pure, Except.pure, Except.ok.injEq] at h
    subst h
    simp [balanceSum]
  | cons a l ih =>
    intro tx tx' hnd hr h
    simp only [List.foldlM, bind, Except.bind] at h
    have hne : a ≠ recipient := fun he => hr (he ▸ List.mem_cons_self)
    cases hstep : tx.moveEther fork a recipient (tx.getAccount a).balance with
    | error e => simp [hstep] at h
    | ok mid =>
      rw [hstep] at h
      obtain ⟨hzero, hcredit, hrest⟩ := moveEther_whole hne hstep
      have hnd' := (List.nodup_cons.mp hnd)
      obtain ⟨hall, hrec, hother⟩ :=
        ih mid tx' hnd'.2 (fun hm => hr (List.mem_cons_of_mem _ hm)) h
      have hsame :=
        balanceSum_moveEther_whole hnd'.1 (fun hm => hr (List.mem_cons_of_mem _ hm)) hne hstep
      refine ⟨fun b hb => ?_, ?_, fun other hno hrc => ?_⟩
      · rcases List.mem_cons.mp hb with rfl | hb
        · rw [hother b hnd'.1 hne, hzero]
        · exact hall b hb
      · rw [hrec, hcredit, hsame]
        simp only [balanceSum, List.map_cons, List.sum_cons]
        omega
      · rw [hother other (fun hm => hno (List.mem_cons_of_mem _ hm)) hrc,
          hrest other (fun he => hno (he ▸ List.mem_cons_self)) hrc]

/-- After the DAO Fork the listed accounts hold no ether, and the recovery contract holds it.

Every other account is unchanged. -/
theorem applyDaoFork_spec {fork : Fork} {tx tx' : TransactionState}
    (h : applyDaoFork fork tx = .ok tx') :
    (∀ a ∈ DAO_ACCOUNTS, (tx'.getAccount a).balance = 0) ∧
      (tx'.getAccount DAO_RECOVERY).balance.toNat =
        (tx.getAccount DAO_RECOVERY).balance.toNat + balanceSum tx DAO_ACCOUNTS ∧
      ∀ other, other ∉ DAO_ACCOUNTS → other ≠ DAO_RECOVERY →
        tx'.getAccount other = tx.getAccount other :=
  foldlM_moveEther DAO_RECOVERY DAO_ACCOUNTS tx tx' daoAccounts_nodup daoRecovery_not_mem h

/-- The DAO Fork keeps every nonce and every code hash. -/
theorem applyDaoFork_nonce_codeHash {fork : Fork} {tx tx' : TransactionState}
    (h : applyDaoFork fork tx = .ok tx') (address : Address) :
    (tx'.getAccount address).nonce = (tx.getAccount address).nonce ∧
      (tx'.getAccount address).codeHash = (tx.getAccount address).codeHash :=
  foldlM_ok_rel (fun a b : TransactionState =>
      (b.getAccount address).nonce = (a.getAccount address).nonce ∧
        (b.getAccount address).codeHash = (a.getAccount address).codeHash)
    (fun _ => ⟨rfl, rfl⟩) (fun one two => ⟨two.1.trans one.1, two.2.trans one.2⟩)
    (fun _ _ _ ok => moveEther_nonce_codeHash ok address) h

/-- Before Paris, a change leaves its account present and every other account as it was. -/
private theorem modifyState_present {fork : Fork} (hFork : fork < .paris)
    {tx tx' : TransactionState} {address : Address} {f : Account → Except StateError Account}
    (h : tx.modifyState fork address f = .ok tx') :
    (tx'.getAccountOptional address).isSome ∧
      ∀ other, other ≠ address → tx'.getAccountOptional other = tx.getAccountOptional other := by
  obtain ⟨account, hf, -⟩ := modifyState_eq_ok_iff.mp h
  refine ⟨?_, fun other hne => getAccountOptional_modifyState_of_ne h hne⟩
  rw [getAccountOptional_modifyState hFork hf h]
  rfl

/-- Before Paris, a move leaves both accounts present and every other account as it was. -/
private theorem moveEther_present {fork : Fork}
    -- The fork comes before Paris.
    (hFork : fork < .paris)
    -- The states before and after, the two accounts and the amount.
    {tx tx' : TransactionState} {sender recipient : Address} {amount : U256}
    -- The move succeeds with the state `tx'`.
    (h : tx.moveEther fork sender recipient amount = .ok tx') :
    -- The sender is present.
    (tx'.getAccountOptional sender).isSome ∧
      -- The recipient is present.
      (tx'.getAccountOptional recipient).isSome ∧
      -- Every other account, or its absence, is unchanged.
      ∀ other, other ≠ sender → other ≠ recipient →
        tx'.getAccountOptional other = tx.getAccountOptional other := by
  unfold moveEther at h
  cases hDebit : tx.modifyState fork sender (Account.debit sender amount) with
  | error e => simp [hDebit, bind, Except.bind] at h
  | ok mid =>
    simp only [hDebit, bind, Except.bind] at h
    obtain ⟨hSender, hMid⟩ := modifyState_present hFork hDebit
    obtain ⟨hRecipient, hRest⟩ := modifyState_present hFork h
    refine ⟨?_, hRecipient, fun other hs hr => by rw [hRest other hr, hMid other hs]⟩
    -- The credit keeps the sender present, or is the sender itself.
    by_cases hSame : sender = recipient
    · exact hSame ▸ hRecipient
    · rw [hRest sender hSame]
      exact hSender

/-- Before Paris, moving each listed balance to one recipient leaves the listed accounts present.

An account present before stays present, and so is the recipient when the list is not empty.

Every other account is unchanged. -/
private theorem foldlM_moveEther_present {fork : Fork}
    -- The fork comes before Paris.
    (hFork : fork < .paris)
    -- The account that receives every balance.
    (recipient : Address) :
    -- The list and the states before and after.
    ∀ (l : List Address) (tx tx' : TransactionState),
      -- Moving each listed balance to the recipient succeeds with the state `tx'`.
      l.foldlM (fun tx a => tx.moveEther fork a recipient (tx.getAccount a).balance) tx = .ok tx' →
      -- An account present before the moves is present after them.
      (∀ a, (tx.getAccountOptional a).isSome → (tx'.getAccountOptional a).isSome) ∧
        -- Each listed account is present.
        (∀ a ∈ l, (tx'.getAccountOptional a).isSome) ∧
        -- The recipient is present when the list is not empty.
        (l ≠ [] → (tx'.getAccountOptional recipient).isSome) ∧
        -- Every other account, or its absence, is unchanged.
        ∀ other, other ∉ l → other ≠ recipient →
          tx'.getAccountOptional other = tx.getAccountOptional other := by
  intro l
  induction l with
  | nil =>
    intro tx tx' h
    simp only [List.foldlM, pure, Except.pure, Except.ok.injEq] at h
    subst h
    simp
  | cons a l ih =>
    intro tx tx' h
    simp only [List.foldlM, bind, Except.bind] at h
    cases hStep : tx.moveEther fork a recipient (tx.getAccount a).balance with
    | error e => simp [hStep] at h
    | ok mid =>
      rw [hStep] at h
      obtain ⟨hSender, hRecipient, hRest⟩ := moveEther_present hFork hStep
      obtain ⟨hKeep, hListed, -, hOther⟩ := ih mid tx' h
      refine ⟨fun b hb => hKeep b ?_, fun b hb => ?_, fun _ => hKeep _ hRecipient,
        fun b hb hbr => ?_⟩
      · -- An account present before the move is present after it.
        by_cases h1 : b = a
        · exact h1 ▸ hSender
        · by_cases h2 : b = recipient
          · exact h2 ▸ hRecipient
          · rw [hRest b h1 h2]
            exact hb
      · rcases List.mem_cons.mp hb with rfl | hb
        · exact hKeep _ hSender
        · exact hListed b hb
      · simp only [List.mem_cons, not_or] at hb
        rw [hOther b hb.2 hbr, hRest b hb.1 hbr]

/-- Before Paris, the DAO Fork leaves each listed account and the recovery contract present.

Before Paris a change keeps an empty account, and the transfer runs no end-of-transaction deletion.

Every other account, or its absence, is unchanged. -/
theorem applyDaoFork_present {fork : Fork} {tx tx' : TransactionState}
    -- The fork comes before Paris.
    (hFork : fork < .paris)
    -- The DAO Fork succeeds with the state `tx'`.
    (h : applyDaoFork fork tx = .ok tx') :
    -- Each listed account is present.
    (∀ a ∈ DAO_ACCOUNTS, (tx'.getAccountOptional a).isSome) ∧
      -- The recovery contract is present.
      (tx'.getAccountOptional DAO_RECOVERY).isSome ∧
      -- Every other account, or its absence, is unchanged.
      ∀ other, other ∉ DAO_ACCOUNTS → other ≠ DAO_RECOVERY →
        tx'.getAccountOptional other = tx.getAccountOptional other := by
  obtain ⟨-, hListed, hRecovery, hOther⟩ :=
    foldlM_moveEther_present hFork DAO_RECOVERY DAO_ACCOUNTS tx tx' h
  exact ⟨hListed, hRecovery (by simp [DAO_ACCOUNTS]), hOther⟩

/-- Moving each listed balance to an outside recipient succeeds when a sum stays below 2^256.

The listed accounts are distinct.

The sum is the balance of the recipient plus the balances of the listed accounts. -/
theorem foldlM_moveEther_isOk {fork : Fork} (recipient : Address) :
    ∀ (l : List Address) (tx : TransactionState), l.Nodup → recipient ∉ l →
      (tx.getAccount recipient).balance.toNat + balanceSum tx l < 2 ^ 256 →
      ∃ tx', l.foldlM (fun tx a => tx.moveEther fork a recipient (tx.getAccount a).balance) tx =
        .ok tx' := by
  intro l
  induction l with
  | nil => intro tx _ _ _; exact ⟨tx, rfl⟩
  | cons a l ih =>
    intro tx hnd hr hfit
    have hne : a ≠ recipient := fun he => hr (he ▸ List.mem_cons_self)
    have hnd' := List.nodup_cons.mp hnd
    have hr' : recipient ∉ l := fun hm => hr (List.mem_cons_of_mem _ hm)
    simp only [balanceSum, List.map_cons, List.sum_cons] at hfit
    -- The first move succeeds: the sender gives what it holds, and the credit fits.
    obtain ⟨mid, hstep⟩ := (moveEther_isOk_iff (fork := fork) (tx := tx)
      (amount := (tx.getAccount a).balance) hne).mpr ⟨BitVec.lt_irrefl _, by omega⟩
    obtain ⟨-, hcredit, -⟩ := moveEther_whole hne hstep
    have hsame := balanceSum_moveEther_whole hnd'.1 hr' hne hstep
    obtain ⟨tx', h⟩ := ih mid hnd'.2 hr' (by rw [hcredit, hsame]; unfold balanceSum; omega)
    exact ⟨tx', by simp only [List.foldlM, bind, Except.bind, hstep]; exact h⟩

/-- The DAO Fork succeeds exactly when a sum stays below 2^256.

The sum is the balance of the recovery contract plus the balances of the listed accounts. -/
theorem applyDaoFork_isOk_iff {fork : Fork} {tx : TransactionState} :
    (∃ tx', applyDaoFork fork tx = .ok tx') ↔
      (tx.getAccount DAO_RECOVERY).balance.toNat + balanceSum tx DAO_ACCOUNTS < 2 ^ 256 := by
  constructor
  · rintro ⟨tx', h⟩
    rw [← (applyDaoFork_spec h).2.1]
    exact (tx'.getAccount DAO_RECOVERY).balance.isLt
  · exact foldlM_moveEther_isOk DAO_RECOVERY DAO_ACCOUNTS tx daoAccounts_nodup daoRecovery_not_mem

/-- Mainnet activates the DAO Fork at block 1,920,000. -/
theorem daoForkBlock_mainnet : daoForkBlock ChainConfig.mainnet = some 1920000 := rfl

/-- Before Paris on mainnet, blocks 1,920,000 to 1,920,009 pass exactly with the DAO extra data.

Every other header passes. -/
theorem daoExtraDataValid_mainnet {fork : Fork} (hFork : fork < .paris) (header : Header fork) :
    daoExtraDataValid ChainConfig.mainnet header = true ↔
      (1920000 ≤ header.number ∧ header.number < 1920010 → header.extraData = DAO_EXTRA_DATA) := by
  simp only [daoExtraDataValid, hFork, ↓reduceIte, daoForkBlock_mainnet, DAO_EXTRA_DATA_BLOCKS,
    Nat.reduceAdd]
  by_cases h : 1920000 ≤ header.number ∧ header.number < 1920010 <;> simp [h]

/-- From Paris every header passes the extra data rule of the DAO Fork, on every chain. -/
theorem daoExtraDataValid_of_paris_le {config : ChainConfig} {fork : Fork} (hFork : .paris ≤ fork)
    (header : Header fork) : daoExtraDataValid config header = true := by
  have hNot : ¬fork < .paris := Nat.not_lt.mpr hFork
  simp only [daoExtraDataValid, hNot, ↓reduceIte]

end EthLib.Execution.Blocks
