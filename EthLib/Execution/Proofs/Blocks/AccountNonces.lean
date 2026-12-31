module

public import EthLib.Execution.Proofs.Blocks.Credited

/-!
# Proofs: an account's transactions carry consecutive nonces along a chain

Take an account with a nonce of at least 1 and no code, which signs no EIP-7702 authorization.

Along a run of blocks, the transactions that it sends carry consecutive nonces from its nonce.

Its nonce at the end is its nonce at the start plus the number of those transactions.

These facts hold at every fork.
-/

@[expose] public section

namespace EthLib.Execution.Blocks

open EthLib.Base
open EthLib.Execution.Evm
open EthLib.Execution.State (Account BlockState EMPTY_CODE_HASH State TransactionState)
open EthLib.Execution.Transactions

variable {fork : Fork} {address : Address}

/-! ## The transactions of a block -/

/-- Whether the signature of a transaction at a fork names the address as its sender. -/
def sentBy (fork : Fork) (address : Address) (tx : Transaction) : Bool :=
  (recoverSender fork tx).toOption == some address

/-- The account has no code, and its nonce is `n`, which is at least 1. -/
private def CodelessWithNonce (n : Nat) (account : Account) : Prop :=
  1 ≤ n ∧ account.codeHash = EMPTY_CODE_HASH ∧ account.nonce.toNat = n

/-- Such an account has a nonce of at least 1. -/
private theorem CodelessWithNonce.one_le {n : Nat} {account : Account}
    (h : CodelessWithNonce n account) : 1 ≤ account.nonce := by
  rw [UInt64.le_iff_toNat_le, h.2.2]
  exact h.1

/-- An account with the same nonce and code hash is also such an account. -/
private theorem CodelessWithNonce.of_eq {n : Nat} {before after : Account}
    (h : CodelessWithNonce n before) (nonce : after.nonce = before.nonce)
    (codeHash : after.codeHash = before.codeHash) : CodelessWithNonce n after :=
  ⟨h.1, codeHash.trans h.2.1, nonce ▸ h.2.2⟩

/-- A change that only credits the account keeps it such an account. -/
private theorem CodelessWithNonce.onlyCredited {n : Nat} {before after : Account}
    (h : CodelessWithNonce n before) (credited : before.OnlyCredited after) :
    CodelessWithNonce n after :=
  h.of_eq credited.nonce credited.codeHash

/-- The transactions of a body that the account sends carry consecutive nonces from its nonce. -/
private theorem foldlM_applyTransaction_nonces {env : BlockEnvironment fork} :
    -- Take transactions with their indices, a nonce, and the outputs before and after them.
    ∀ {items : List (Transaction × Nat)} {n : Nat} {start after : BodyOutput fork},
      -- The transactions run from `start` to `after`.
      items.foldlM (fun before (tx, index) => applyTransaction env index before tx) start =
        .ok after →
      -- The account signs no authorization in them.
      (∀ item ∈ items, ∀ auth ∈ item.1.authorizations, recoverAuthority auth ≠ some address) →
      -- The account has no code and the nonce `n` at the start.
      CodelessWithNonce n ((TransactionState.ofBlock start.block).getAccount address) →
      -- The nonces of the transactions that it sends run from `n`.
      ((items.map Prod.fst).filter (sentBy fork address)).map (·.nonce.toNat) =
          List.range' n ((items.map Prod.fst).filter (sentBy fork address)).length ∧
        -- At the end, its nonce has gone up by their number, and it still has no code.
        CodelessWithNonce (n + ((items.map Prod.fst).filter (sentBy fork address)).length)
          ((TransactionState.ofBlock after.block).getAccount address)
  | [], _, _, _, h, _, codeless => by
    cases h
    exact ⟨rfl, codeless⟩
  | (tx, index) :: rest, n, start, _, h, unsigned, codeless => by
    rw [List.foldlM_cons] at h
    obtain ⟨mid, first, tail⟩ := bind_ok_iff.mp h
    obtain ⟨run, rfl⟩ := applyTransaction_steps first
    obtain ⟨checked, same⟩ := checkInclusion_steps run.includedOk
    have sender : run.included.sender = checked.sender := by rw [same]
    have guard := checkInclusion_sender_nonce_ne run.includedOk
    -- The account accepts no authorization of the transaction, whatever its nonce.
    have refuses : ∀ nonce, acceptedBy env.chainId.toNat address nonce tx.authorizations = [] :=
      fun _ => acceptedBy_eq_nil_iff.mpr fun auth mem _ signed =>
        absurd signed (unsigned _ List.mem_cons_self auth mem)
    by_cases mine : checked.sender = address
    -- The account sends the transaction, whose nonce is its nonce, which goes up by one.
    · have sentByAccount : run.included.sender = address := sender.trans mine
      have raised := processTransaction_sender_nonce run.outOk guard
        (by rw [sentByAccount]; exact codeless.2.1) (by rw [sentByAccount]; exact refuses _)
      rw [sentByAccount] at raised guard
      have next : CodelessWithNonce (n + 1)
          ((TransactionState.ofBlock run.body.blockState).getAccount address) := by
        rw [BodyState.getAccount_joinCall run.bodyOk]
        refine ⟨by omega, raised.2, ?_⟩
        rw [raised.1, State.nonce_add_one_toNat guard, codeless.2.2]
      obtain ⟨counts, last⟩ := foldlM_applyTransaction_nonces tail
        (fun item mem => unsigned item (List.mem_cons_of_mem _ mem)) next
      have sent : (((tx, index) :: rest).map Prod.fst).filter (sentBy fork address) =
          tx :: (rest.map Prod.fst).filter (sentBy fork address) := by
        simp [sentBy, checked.senderOk, Except.toOption, mine]
      rw [sent, List.map_cons, counts, List.length_cons, List.range'_succ, checked.nonceOk, mine,
        codeless.2.2]
      refine ⟨rfl, ?_⟩
      rw [← Nat.add_assoc, ← Nat.add_right_comm]
      exact last
    -- Another account sends the transaction, which only credits the account.
    · have next : CodelessWithNonce n
          ((TransactionState.ofBlock run.body.blockState).getAccount address) := by
        rw [BodyState.getAccount_joinCall run.bodyOk]
        exact codeless.onlyCredited (onlyCredited_processTransaction run.outOk
          (.inl codeless.one_le) codeless.2.1 (fun e => mine (sender.symm.trans e)) (refuses _))
      have sent : (((tx, index) :: rest).map Prod.fst).filter (sentBy fork address) =
          (rest.map Prod.fst).filter (sentBy fork address) := by
        simp [sentBy, checked.senderOk, Except.toOption, mine]
      rw [sent]
      exact foldlM_applyTransaction_nonces tail
        (fun item mem => unsigned item (List.mem_cons_of_mem _ mem)) next

/-! ## A block -/

/-- A body raises the nonce of the account by the number of transactions that it sends.

Those transactions carry consecutive nonces from its nonce at the start. -/
private theorem applyBody_nonces {config : ChainConfig} {env : BlockEnvironment fork}
    {block : Block fork Transaction} {start : BlockState} {output : BlockOutput fork} {n : Nat}
    -- The body runs from the block state `start` to `output`.
    (h : applyBody config env block start = .ok output)
    -- The account signs no authorization in the block.
    (unsigned : ∀ tx ∈ block.transactions, ∀ auth ∈ tx.authorizations,
      recoverAuthority auth ≠ some address)
    -- The account has no code and the nonce `n` at the start.
    (codeless : CodelessWithNonce n ((TransactionState.ofBlock start).getAccount address)) :
    -- The nonces of the transactions that it sends run from `n`.
    (block.transactions.filter (sentBy fork address)).map (·.nonce.toNat) =
        List.range' n (block.transactions.filter (sentBy fork address)).length ∧
      -- At the end, its nonce has gone up by their number, and it still has no code.
      CodelessWithNonce (n + (block.transactions.filter (sentBy fork address)).length)
        ((TransactionState.ofBlock output.block).getAccount address) := by
  obtain ⟨run, rfl⟩ := applyBody_steps h
  -- The DAO transfer keeps every nonce and code hash.
  have transferred : CodelessWithNonce n
      ((TransactionState.ofBlock run.transferred).getAccount address) := by
    have hdao := run.transferredOk
    unfold daoTransfer at hdao
    split at hdao
    · obtain ⟨tx, moved, hblock⟩ := runAsTransaction_eq_ok hdao
      rw [hblock, TransactionState.getAccount_ofBlock_incorporateTxIntoBlock]
      exact codeless.of_eq (applyDaoFork_nonce_codeHash moved address).1
        (applyDaoFork_nonce_codeHash moved address).2
    · rw [← (Except.ok.inj hdao : start = run.transferred)]
      exact codeless
  -- The system calls at the start of the block only credit the account.
  have started := transferred.onlyCredited (run.onlyCredited_started (.inl transferred.one_le)
    transferred.2.1)
  -- The transactions carry consecutive nonces and raise the nonce by their number.
  have htxs := run.txsOk
  rw [applyTransactions_unfold] at htxs
  obtain ⟨counts, processed⟩ := foldlM_applyTransaction_nonces htxs
    (fun item mem => unsigned item.1 (List.fst_mem_of_mem_zipIdx mem)) started
  rw [List.zipIdx_map_fst 0] at counts processed
  -- The withdrawals, the requests and the rewards only credit the account.
  exact ⟨counts, processed.onlyCredited (run.onlyCredited_rewarded (.inl processed.one_le)
    processed.2.1)⟩

/-! ## A run of blocks -/

/-- The transactions that an address sends along a list of blocks, in chain order. -/
def transactionsSentBy (address : Address)
    (blocks : List ((fork : Fork) × Block fork Transaction)) : List Transaction :=
  blocks.flatMap fun entry => entry.2.transactions.filter (sentBy entry.1 address)

/-- Along a run of blocks, the transactions that an account sends carry consecutive nonces.

Its nonce at the end is its nonce at the start plus their number, and it still has no code.

That holds at every fork, for an account with a nonce of at least 1 and no code at the start.

The account must sign no EIP-7702 authorization in the blocks, whatever its chain ID or nonce. -/
theorem ChainRunTo.transactionsSentBy_nonces {chain last : BlockChain}
    {blocks : List ((fork : Fork) × Block fork Transaction)}
    -- The blocks run from `chain` to `last`.
    (run : ChainRunTo chain blocks last)
    -- The account has a nonce of at least 1.
    (nonce : 1 ≤ (chain.account address).nonce)
    -- The account has no code.
    (code : (chain.account address).codeHash = EMPTY_CODE_HASH)
    -- The account signs no authorization in any of the blocks.
    (unsigned : ∀ entry ∈ blocks, ∀ tx ∈ entry.2.transactions, ∀ auth ∈ tx.authorizations,
      recoverAuthority auth ≠ some address) :
    -- The nonces of the transactions that it sends run from its nonce, one after the other.
    (transactionsSentBy address blocks).map (·.nonce.toNat) =
        List.range' (chain.account address).nonce.toNat
          (transactionsSentBy address blocks).length ∧
      -- Its nonce at the end is its nonce at the start plus their number.
      (last.account address).nonce.toNat =
        (chain.account address).nonce.toNat + (transactionsSentBy address blocks).length ∧
      -- It still has no code.
      (last.account address).codeHash = EMPTY_CODE_HASH := by
  suffices ∀ n, CodelessWithNonce n (chain.account address) →
      (transactionsSentBy address blocks).map (·.nonce.toNat) =
          List.range' n (transactionsSentBy address blocks).length ∧
        CodelessWithNonce (n + (transactionsSentBy address blocks).length)
          (last.account address) by
    obtain ⟨counts, final⟩ := this _ ⟨by simpa [UInt64.le_iff_toNat_le] using nonce, code, rfl⟩
    exact ⟨counts, final.2.2, final.2.1⟩
  clear nonce code
  induction run with
  | nil => exact fun _ codeless => ⟨rfl, codeless⟩
  | cons checkSeal transition _ ih =>
    intro n codeless
    -- The block raises the nonce by the number of transactions that the account sends there.
    obtain ⟨env, output, hbody, after⟩ := stateTransition_body transition
    obtain ⟨here, next⟩ := applyBody_nonces hbody (unsigned _ List.mem_cons_self) codeless
    obtain ⟨later, final⟩ := ih (fun entry mem => unsigned entry (List.mem_cons_of_mem _ mem)) _
      (by unfold BlockChain.account; rw [BlockChain.addBlock_state, after]; exact next)
    unfold transactionsSentBy at later final ⊢
    rw [List.flatMap_cons, List.length_append, ← Nat.add_assoc]
    refine ⟨?_, final⟩
    rw [List.map_append, here, later, List.range'_append_1]

end EthLib.Execution.Blocks
