module

public import EthLib.Execution.Proofs.Blocks.AccessListReplay
import EthLib.Execution.Proofs.Blocks.CodeRules
import EthLib.Execution.Proofs.Transactions.Inclusion
import EthLib.Execution.Proofs.Transactions.FrameSupply
import EthLib.Execution.Proofs.Transactions.FrameFees

/-!
# Proofs: replaying a mixed transaction batch after a new prefix

From Paris, a batch of ordinary and EIP-8141 frame transactions is replayed after a new prefix.

It fails at the first reservation that does not fit, or gives the prefix totals, then the batch's.

If only tips reach the beneficiary, replay can start at another balance with room for those tips.

Sources:

- [EIP-7928, Balance][bal]: the list records the beneficiary even with a zero tip
- [EIP-1559, Specification][ordinary]: the ordinary priority fee
- [EIP-8141, Transaction settlement][payment]: the frame tip after the base fees burn
- [EIP-8037, Transaction validation][state-gas]: the gas checks of an ordinary transaction
- [EIP-8141, Block-level gas accounting][frames]: the reservations of a frame transaction

[bal]: https://github.com/ethereum/EIPs/blob/255a0b123e449404e1fa8c732cd14a5afda3ca2b/EIPS/eip-7928.md#recording-semantics-by-change-type
[ordinary]: https://eips.ethereum.org/EIPS/eip-1559#specification
[payment]: https://github.com/ethereum/EIPs/blob/255a0b123e449404e1fa8c732cd14a5afda3ca2b/EIPS/eip-8141.md#transaction-settlement
[state-gas]: https://github.com/ethereum/EIPs/blob/255a0b123e449404e1fa8c732cd14a5afda3ca2b/EIPS/eip-8037.md#transaction-validation
[frames]: https://github.com/ethereum/EIPs/blob/255a0b123e449404e1fa8c732cd14a5afda3ca2b/EIPS/eip-8141.md#block-level-gas-accounting
-/

@[expose] public section

namespace EthLib.Execution.Blocks

open EthLib.Base EthLib.Execution.Evm EthLib.Execution.State
open EthLib.Execution.Transactions EthLib.Execution.FrameTransactions

/-- The gas counters, results and logs of a block body run, without its state and receipts.

Each receipt holds the cumulative gas, which a prefix shifts. -/
structure BodyTotals where
  /-- Accumulated execution, state and blob gas counters. -/
  gas : BlockGas
  /-- Cumulative gas used for receipt accounting. -/
  cumulativeGasUsed : Nat
  /-- Per-transaction execution results in block order. -/
  transactionResults : List TransactionResult
  /-- Emitted logs in block order. -/
  logs : List Log

/-- The settled totals of a block body output. -/
def BodyOutput.totals {fork : Fork} (output : BodyOutput fork) : BodyTotals :=
  { gas := output.gas
    cumulativeGasUsed := output.cumulativeGasUsed
    transactionResults := output.transactionResults
    logs := output.logs }

/-- Check that a transaction reserves gas that fits the block, after the gas `used` before it.

A frame transaction first passes its static rules, which give the intrinsic gas of its reservations.

It skips the fork check of the type, so it predicts only transactions already accepted at `fork`. -/
def checkBodyGasReservation {fork : Fork} (env : BlockEnvironment fork)
    (used : BlockGas) (tx : Transaction) : Except InclusionError Unit :=
  match tx with
  | .frame frameTx => do
    -- EIP-8141, Block-level gas accounting: the static rules give the intrinsic gas of both.
    let validation ← (checkFrameTransaction fork env.chainId frameTx).mapError .transaction
    checkGasCapacity env used (frameReservations validation frameTx).1
      (frameReservations validation frameTx).2 (calculateTotalBlobGas tx)
  | _ => checkBlockGas env used tx

variable {fork : Fork} {env : BlockEnvironment fork} {bal : BlockAccessList}

/-! ## The beneficiary during the standalone run -/

/-- The balance of the fee recipient after the transactions so far, in wei. -/
def BodyOutput.beneficiaryBalance (o : BodyOutput fork) (env : BlockEnvironment fork) : Nat :=
  ((TransactionState.ofBlock o.block).getAccount env.coinbase).balance.toNat

/-- The priority fee in wei on the gas that a transaction adds to the cumulative gas used. -/
def bodyTransactionTip (env : BlockEnvironment fork) (tx : Transaction) (used : Nat) : Nat :=
  match tx with
  | .frame f =>
    -- For an admitted frame transaction the maximum fee and the escrow give the same tip.
    (frameDisbursement f f.fees.maxFee used (baseFeeOf env) (blobGasPriceOf env)).priorityFee
  | _ => priorityFeeOf (baseFeeOf env) used tx

/-- Sum the tips of a batch from consecutive outputs of its standalone scan, including the last. -/
def batchTips (env : BlockEnvironment fork) (batch : List Transaction)
    (outputs : List (BodyOutput fork)) : Nat :=
  (List.zipWith (fun tx pair => bodyTransactionTip env tx
    (pair.2.cumulativeGasUsed - pair.1.cumulativeGasUsed)) batch (outputs.zip outputs.tail)).sum

/-- Neither the account nor its storage was read, even in a reverted call. -/
def BeneficiaryUnread (c : Address) (s : TransactionState) : Prop :=
  c ∉ s.accountReads ∧ ∀ k, k ∉ s.storageReads.getD c ∅

/-- Only the tip may touch the beneficiary in this standalone transaction.

Check the reads before settlement, since even a zero tip records the beneficiary. -/
def BeneficiaryFeeOnly (env : BlockEnvironment fork) (before : BodyOutput fork)
    (tx : Transaction) : Prop :=
  match tx with
  | .frame f =>
    -- Include the sender read at admission and all the frames, up to the payer refund.
    ∀ inc run, checkFrameInclusion env.chainId env before.gas (.ofBlock before.block) f = .ok inc →
      runFrames fork env (inc.env f) inc.fees.gasPrice some f.frames 0 (.start f inc.state) =
        .ok run →
      BeneficiaryUnread env.coinbase run.state ∧ run.st.payer ≠ some env.coinbase
  | _ =>
    -- Check the message with the actual meter, including authorizations and deletion marks.
    ∀ inc, checkInclusion env.chainId env before.gas (.ofBlock before.block) tx = .ok inc →
      inc.sender ≠ env.coinbase ∧ withForkMeter fork fun Meter =>
        ∀ out target bought msg call settled,
          TransactionRun Meter env before.block inc tx out target bought msg call settled →
          BeneficiaryUnread env.coinbase call.state ∧
            env.coinbase ∉ call.state.accountWrites ∧ env.coinbase ∉ call.accountsToDelete

private def away (c : Address) (bal : BlockAccessList) : BlockAccessList :=
  bal.filter fun entry => entry.address != c

private theorem named_away {c a : Address} (h : bal.NamesAccount a) (ne : a ≠ c) :
    (away c bal).NamesAccount a := by
  obtain ⟨e, he, rfl⟩ := h
  exact ⟨e, List.mem_filter.mpr ⟨he, by simpa using ne⟩, rfl⟩

private theorem reads_away {c : Address} {s : TransactionState}
    (reads : ReadsIn bal.NamesAccount bal.NamesKey s) (h : BeneficiaryUnread c s) :
    ReadsIn (away c bal).NamesAccount (away c bal).NamesKey s := by
  refine ⟨fun a ha => named_away (reads.account _ ha) (fun eq => h.1 (eq ▸ ha)), ?_⟩
  intro a k hk
  have ne : a ≠ c := fun eq => h.2 k (eq ▸ hk)
  obtain ⟨e, he, rfl, key⟩ := reads.slot a k hk
  exact ⟨e, List.mem_filter.mpr ⟨he, by simpa using ne⟩, rfl, key⟩

/-- After the tip the trackers can differ, but the next transaction reads the same data. -/
private structure ReadsAlike (bal : BlockAccessList) (block : BlockState)
    (s t : TransactionState) : Prop where
  account : ∀ a, bal.NamesAccount a → t.getAccountOptional a = s.getAccountOptional a
  slot : ∀ a k, bal.NamesKey a k → t.getStorage a k = s.getStorage a k
  code : ∀ h, h = EMPTY_CODE_HASH ∨ h ∈ s.codeWrites ∨ bal.NamesCode block h →
    t.getCode h = s.getCode h

private theorem readsAlike_of_agrees {block : BlockState} {s t : TransactionState}
    (h : TransactionState.AgreesOnList bal block s t) : ReadsAlike bal block s t :=
  ⟨fun _ ha => h.getAccountOptional_eq (.inr ha), fun _ _ hk => h.getStorage_eq (.inr (.inr hk)),
    fun _ hc => h.getCode_eq hc⟩

/-- Refund the same payer on each side, then add the tip to the replay balance. -/
private theorem replay_credits {block other : BlockState} {s t r u : TransactionState}
    {c payer : Address} {refund : U256} {tip : Nat}
    -- The states agree before settlement, away from the beneficiary.
    (same : TransactionState.AgreesOnList (away c bal) block s t)
    -- The beneficiary has no write yet and the replay runs over the new block.
    (fresh : c ∉ s.accountWrites) (base : t.blockState = other)
    -- The refund goes to a named account other than the beneficiary.
    (hp : (away c bal).NamesAccount payer) (ne : payer ≠ c)
    -- The refund succeeded in the standalone run.
    (hr : s.createEther fork payer refund = .ok r)
    -- The beneficiary then received the tip.
    (hu : r.createEther fork c (BitVec.ofNat 256 tip) = .ok u)
    -- The new balance fits in a word.
    (fit : ((TransactionState.ofBlock other).getAccount c).balance.toNat + tip < 2 ^ 256) :
    -- The same two credits succeed on replay.
    ∃ r' u', t.createEther fork payer refund = .ok r' ∧
      r'.createEther fork c (BitVec.ofNat 256 tip) = .ok u' ∧
      -- The data away from the beneficiary still agree.
      ReadsAlike (away c bal) block u u' ∧
      -- The beneficiary receives exactly the tip.
      (u'.getAccount c).balance.toNat =
        ((TransactionState.ofBlock other).getAccount c).balance.toNat + tip := by
  have rel := same.createEther fork (.inr hp) refund
  rw [hr] at rel
  cases hr' : t.createEther fork payer refund with
  | error e => rw [hr'] at rel; exact (ExceptRel.ok_error rel).elim
  | ok r' =>
    rw [hr'] at rel
    have agreed : TransactionState.AgreesOnList (away c bal) block r r' := rel
    -- Neither execution nor the refund has changed the replay balance.
    have initial : r'.getAccount c = (TransactionState.ofBlock other).getAccount c := by
      have unwritten : c ∉ t.accountWrites := by rwa [same.tracker.accountWrites]
      unfold TransactionState.getAccount
      rw [(TransactionState.sameOutside_createEther hr' c (by simpa using ne.symm)).1]
      simp [TransactionState.getAccountOptional, Std.ExtTreeMap.getElem?_eq_none unwritten,
        base, TransactionState.ofBlock]
    have small : tip < 2 ^ 256 := by omega
    have amount : (BitVec.ofNat 256 tip).toNat = tip := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]
    obtain ⟨u', hu'⟩ : ∃ u', r'.createEther fork c (BitVec.ofNat 256 tip) = .ok u' := by
      refine ⟨_, TransactionState.modifyState_eq_ok_iff.mpr
        ⟨_, Account.credit_eq_ok_iff.mpr ⟨?_, rfl⟩, rfl⟩⟩
      rwa [initial, amount]
    refine ⟨r', u', rfl, hu', ⟨?_, ?_, ?_⟩, ?_⟩
    · rintro a ⟨e, he, rfl⟩
      have ha : e.address ∉ [c] := by simpa using (List.mem_filter.mp he).2
      rw [(TransactionState.sameOutside_createEther hu' _ ha).1,
        (TransactionState.sameOutside_createEther hu _ ha).1]
      exact agreed.getAccountOptional_eq (.inr ⟨e, he, rfl⟩)
    · rintro a k ⟨e, he, rfl, hk⟩
      have ha : e.address ∉ [c] := by simpa using (List.mem_filter.mp he).2
      rw [(TransactionState.sameOutside_createEther hu' _ ha).2.1,
        (TransactionState.sameOutside_createEther hu _ ha).2.1]
      exact agreed.getStorage_eq (.inr (.inr ⟨e, he, rfl, hk⟩))
    · intro hash hc
      rw [codeWrites_modifyState hu] at hc
      rw [TransactionState.getCode_modifyState hu', TransactionState.getCode_modifyState hu]
      exact agreed.getCode_eq hc
    · rw [(TransactionState.getAccount_createEther hu' c).1, initial, ite_eq_left rfl, amount]

/-- Replay the ordinary message, then settle its gas and perform the same deletions. -/
private theorem replay_ordinary {a b : BodyOutput fork} {tx : Transaction}
    {inc : Included} {out : TransactionOutput}
    -- The standalone transaction is ordinary and runs from Paris.
    (hp : .paris ≤ fork) (ordinary : tx.isFrame = false)
    -- The inclusion check accepted the sender.
    (hi : checkInclusion env.chainId env a.gas (.ofBlock a.block) tx = .ok inc)
    -- The standalone transaction succeeded.
    (ho : processTransaction env a.block inc tx = .ok out)
    -- The list covers the run.
    (reads : ReadsIn bal.NamesAccount bal.NamesKey out.state)
    -- The blocks agree away from the beneficiary.
    (same : BlockState.AgreesOnList (away env.coinbase bal) a.block b.block)
    -- Only the fee reaches the beneficiary.
    (quiet : BeneficiaryFeeOnly env a tx)
    -- The tip fits the new balance.
    (fit : b.beneficiaryBalance env + priorityFeeOf (baseFeeOf env) out.gasUsed tx < 2 ^ 256) :
    -- The replay gives the same output up to the state.
    ∃ t, processTransaction env b.block inc tx = .ok { out with state := t } ∧
      -- The other reads agree, and the beneficiary receives the fee.
      ReadsAlike (away env.coinbase bal) a.block out.state t ∧
      (t.getAccount env.coinbase).balance.toNat =
        b.beneficiaryBalance env + priorityFeeOf (baseFeeOf env) out.gasUsed tx := by
  have ⟨ne, clean⟩ : inc.sender ≠ env.coinbase ∧ withForkMeter fork fun Meter =>
      ∀ result target bought msg call settled,
        TransactionRun Meter env a.block inc tx result target bought msg call settled →
        BeneficiaryUnread env.coinbase call.state ∧
          env.coinbase ∉ call.state.accountWrites ∧ env.coinbase ∉ call.accountsToDelete := by
    cases tx <;> first | exact quiet inc hi | cases ordinary
  have hs := named_away (reads.account _ (sender_mem_processTransaction ho)) ne
  have cov : CoversBlock a.block (away env.coinbase bal).NamesAccount
      ((away env.coinbase bal).NamesCode a.block) := ⟨fun x hx => ⟨x, hx, rfl⟩⟩
  rw [processTransaction_unfold] at ho ⊢
  unfold withForkMeter at clean
  -- Use the same gas meter for the standalone message and its replay.
  split at ho <;> rename_i gas <;> simp only [gas, ↓reduceIte] at clean ⊢
  all_goals
    obtain ⟨target, bought, msg, call, settled, used, final, ht, hb, hm, hc, hset, hd, result⟩ :=
      runTransaction_eq_ok_iff.mp ho
    obtain ⟨unread, fresh, unmarked⟩ :=
      clean out target bought msg call settled (by
        rw [result]
        exact ⟨ht, hb, hm, hc, rfl, hset, hd⟩)
    subst out
    have pre := reads_away (ReadsIn.of_readsLe
      ((readsLe_settleGas hset).trans (readsLe_deleteAccounts hd)) reads) unread
    obtain ⟨ht', bought', state', hb', hc', agree⟩ :=
      transactionMessage_agrees cov same ht hb hm hc hs pre
    have base : state'.blockState = b.block :=
      (blockState_processMessageCall hc').trans (blockState_buyGas hb')
    obtain ⟨r, hr, hu, rfl⟩ := settleGas_eq_ok_iff.mp hset
    rw [payBeneficiary_of_paris hp] at hu
    obtain ⟨r', u', hr', hu', paid, credit⟩ :=
      replay_credits agree fresh base hs ne (creditEther_eq_ok hr).2 (creditEther_eq_ok hu).2 fit
    -- Deletion is total and leaves the unmarked beneficiary alone.
    have untouched : ∀ x, x ∉ call.touchedAccounts := fun x hx => by
      have := touchedAccounts_processMessageCall hp hc x hx
      simp at this
    cases hd' : deleteAccounts fork u' call with
    | error e => exact (deleteAccounts_ne_error _ _ e hd').elim
    | ok t =>
      refine ⟨t, runTransaction_eq_ok_iff.mpr
        ⟨target, bought', msg, { call with state := state' }, u', _, t, ht', hb', hm, hc',
          settleGas_eq_ok_iff.mpr ⟨r', ?_, ?_, rfl⟩, hd', rfl⟩, ⟨?_, ?_, ?_⟩, ?_⟩
      · rw [creditEther_of_lt (creditEther_eq_ok hr).1]
        exact hr'
      · rw [payBeneficiary_of_paris hp, creditEther_of_lt (creditEther_eq_ok hu).1]
        exact hu'
      · intro x hx
        rw [getAccountOptional_deleteAccounts hd', getAccountOptional_deleteAccounts hd]
        simp only [untouched x, false_and, and_false, ↓reduceIte, TransactionState.getAccount,
          paid.account x hx]
        rfl
      · intro x k hk
        rw [getStorage_deleteAccounts hd', getStorage_deleteAccounts hd]
        simp only [untouched x, false_and, and_false, paid.slot x k hk]
      · intro hash code
        rw [codeWrites_deleteAccounts hd] at code
        unfold TransactionState.getCode
        rw [codeWrites_deleteAccounts hd, codeWrites_deleteAccounts hd',
          blockState_deleteAccounts hd, blockState_deleteAccounts hd']
        exact paid.code hash code
      · have clear := sameOutside_deleteAccounts hd' env.coinbase
          (by simp [unmarked, untouched])
        change (t.getAccount env.coinbase).balance.toNat = _
        unfold TransactionState.getAccount
        rw [clear.1]
        exact credit

/-- Replay admission and every frame before paying the refund and the tip. -/
private theorem replay_frame {a b : BodyOutput fork} {f : FrameTransaction}
    {inc : FrameIncluded fork} {out : FrameTxOutput}
    -- The frame transaction passes inclusion.
    (hi : checkFrameInclusion env.chainId env a.gas (.ofBlock a.block) f = .ok inc)
    -- The frames run and settle.
    (ho : processFrameTransaction fork env inc.validation (inc.env f) inc.fees
      (baseFeeOf env) (blobGasPriceOf env) inc.state = .ok out)
    -- The list covers the run.
    (reads : ReadsIn bal.NamesAccount bal.NamesKey out.state)
    -- The blocks agree away from the beneficiary.
    (same : BlockState.AgreesOnList (away env.coinbase bal) a.block b.block)
    -- Only the fee reaches the beneficiary.
    (quiet : BeneficiaryFeeOnly env a (.frame f))
    -- The tip fits the new balance.
    (fit : b.beneficiaryBalance env + bodyTransactionTip env (.frame f) out.settlement.gasUsed <
      2 ^ 256) :
    -- The replay passes the checks at the standalone gas counts.
    ∃ s t, checkFrameInclusion env.chainId env a.gas (.ofBlock b.block) f =
        .ok { inc with state := s } ∧
      -- The replay gives the same output up to the state.
      processFrameTransaction fork env inc.validation (inc.env f) inc.fees
        (baseFeeOf env) (blobGasPriceOf env) s = .ok { out with state := t } ∧
      -- The other reads agree, and the beneficiary receives the fee.
      ReadsAlike (away env.coinbase bal) a.block out.state t ∧
      (t.getAccount env.coinbase).balance.toNat =
        b.beneficiaryBalance env + bodyTransactionTip env (.frame f) out.settlement.gasUsed := by
  -- The gas bound lets the builder compute the tip without reconstructing the escrow.
  have tip := frameDisbursement_priorityFee_maxFee (checkFrameInclusion_frameFees hi)
    (processFrameTransaction_gasUsed_le_of_inclusion hi ho)
  simp only [bodyTransactionTip, ← tip] at fit ⊢
  unfold processFrameTransaction at ho ⊢
  obtain ⟨run, hrun, ho⟩ := bind_ok_iff.mp ho
  split at ho
  · rename_i payer hpayer
    obtain ⟨r, hr, ho⟩ := bind_ok_iff.mp ho
    obtain ⟨u, hu, ho⟩ := bind_ok_iff.mp ho
    cases ho
    have hr := mapError_ok_iff.mp hr
    have hu := mapError_ok_iff.mp hu
    obtain ⟨unread, np⟩ := quiet inc run hi hrun
    have ne : payer ≠ env.coinbase := fun e => np (by rw [hpayer, e])
    have pre := reads_away (ReadsIn.of_readsLe
      ((readsLe_modifyState hr).trans (readsLe_modifyState hu)) reads) unread
    have check := ReadsIn.of_readsLe (runFrames_readsLe _ _ _ _ hrun) pre
    have sender := check.account _ (reads_checkFrameInclusion hi)
    have named := named_away (reads.account _ ((readsLe_modifyState hu).accountReads _
      (TransactionState.mem_accountReads_modifyState hr))) ne
    obtain ⟨inc', hi', eq, agree⟩ :=
      checkFrameInclusion_agrees (TransactionState.AgreesOn.ofBlock same) hi check
    have start (block : BlockState) (s : TransactionState)
        (h : s = (TransactionState.ofBlock block).recordAccountRead f.sender) :
        FrameKeeps fork block s := by
      subst s
      exact ⟨.of_readsMore (.recordAccountRead _ _),
        (WritesRead.ofBlock _).of_readsMore (.recordAccountRead _ _), fun _ _ h => by
          simp [TransactionState.recordAccountRead, TransactionState.ofBlock] at h⟩
    have valid := FrameSteps.loopHas_start (tx := f) (start _ _ (checkFrameInclusion_state hi))
    have cov : CoversBlock a.block (away env.coinbase bal).NamesAccount
        ((away env.coinbase bal).NamesCode a.block) := ⟨fun x hx => ⟨x, hx, rfl⟩⟩
    obtain ⟨run', hrun', eqr, agreeR⟩ := runFrames_agrees (env := inc.env f) cov sender f.frames 0
      (.start f inc.state) (.start f inc'.state) run List.drop_zero valid
      ⟨inc'.state, inc'.state, rfl, agree, fun _ hp => nomatch hp⟩ hrun pre
    -- Every written account was read, including on paths that passed a rollback.
    have kept := (frameSteps_frameKeeps a.block).runFrames _ _ _ _ hrun valid
    have kept' := (frameSteps_frameKeeps b.block).runFrames _ _ _ _ hrun'
      (FrameSteps.loopHas_start (start _ _ (checkFrameInclusion_state hi')))
    have fresh := mt (kept.2.1.account (Nat.le_trans (by decide) inc.since) env.coinbase) unread.1
    obtain ⟨r', u', hr', hu', paid, credit⟩ :=
      replay_credits agreeR fresh kept'.1.blockState named ne hr hu fit
    refine ⟨inc'.state, u', hi'.trans (congrArg _ eq), ?_, paid, credit⟩
    dsimp only
    refine bind_ok_iff.mpr ⟨_, hrun', ?_⟩
    generalize run'.state = st at eqr hr'
    subst run'
    simp only [bind, Except.bind, hpayer, hr', hu', Except.mapError, pure, Except.pure]
  · cases ho

/-! ## Replay after a prefix -/

/-- Joining a call that preserves code origin into a body state always succeeds. -/
private theorem joinCall_exists_ok (b : BodyState) (j : Nat) {t : TransactionState}
    (k : KeepsCodeOrigin fork (.ofBlock b.blockState) t) :
    ∃ d, (b.beginBlockAccessIndex (UInt32.ofNat (j + 1))).joinCall t = .ok d := by
  have finish {α β : Type} (x : Except StateError α) (f : α → β) :
      (∃ z, (x >>= fun y => pure (f y)) = .ok z) ↔ ∃ y, x = .ok y := by
    cases x <;> simp [bind, Except.bind, pure, Except.pure]
  simp only [BodyState.joinCall, AccessListBuilder.recordCall, finish,
    Std.ExtTreeMap.foldlM_eq_foldlM_toList]
  let P := fun c : AccessListBuilder => c.positionStartState = b.blockState
  refine foldlM_exists_ok_of_invariant P ?_ _ ?_
  · rintro c ⟨a, w⟩ hw pos
    have hw := Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mp hw
    suffices ∃ d, c.recordAccountWrite t a w = .ok d from
      this.imp fun _ hd => ⟨hd, (AccessListBuilder.recordAccountWrite_position hd).2.trans pos⟩
    have h := (k.codeHash a).ofBlock
    rw [show t.getAccount a = w.getD EMPTY_ACCOUNT by
      simp [TransactionState.getAccount, TransactionState.getAccountOptional, hw], ← pos] at h
    unfold AccessListBuilder.recordAccountWrite
    dsimp only
    split
    · rename_i changed
      rcases h with he | hw | eq
      · simp [TransactionState.getCode, he, bind, Except.bind, pure, Except.pure]
      · simp only [TransactionState.getCode, Std.ExtTreeMap.getElem?_eq_some_getElem hw]
        split <;> exact ⟨_, rfl⟩
      · exact (changed eq.symm).elim
    · exact ⟨_, rfl⟩
  · rw [Std.ExtTreeMap.foldl_eq_foldl_toList, Std.ExtTreeSet.foldl_eq_foldl_toList]
    refine List.foldlRecOn (motive := P) _ _ ?_ fun _ h _ _ => h
    exact List.foldlRecOn (motive := P) _ _ rfl fun _ h _ _ => h

/-- Joining agreeing calls into agreeing body states preserves block access list agreement. -/
private theorem agreesOnList_joinCall {a b c d : BodyState} {s t : TransactionState}
    (hs : a.joinCall s = .ok c) (ht : b.joinCall t = .ok d)
    (h : ReadsAlike bal a.blockState s t)
    (k : KeepsCodeOrigin fork (.ofBlock a.blockState) s) :
    BlockState.AgreesOnList bal c.blockState d.blockState := by
  obtain ⟨_, _, rfl⟩ := BodyState.joinCall_eq_ok hs
  obtain ⟨_, _, rfl⟩ := BodyState.joinCall_eq_ok ht
  -- Joining keeps each lookup, even when the beneficiary writes differ.
  refine ⟨fun x hx => ?_, fun x key hk => ?_, ?_⟩
  · exact (TransactionState.getAccountOptional_incorporateTxIntoBlock t x).trans
      ((h.account x hx).trans (TransactionState.getAccountOptional_incorporateTxIntoBlock s x).symm)
  · exact (TransactionState.getStorage_incorporateTxIntoBlock t x key).trans
      ((h.slot x key hk).trans (TransactionState.getStorage_incorporateTxIntoBlock s x key).symm)
  -- Each named code hash is empty, newly written or already covered before the call.
  · rintro _ ⟨x, hx, rfl⟩
    rw [TransactionState.getAccount_ofBlock_incorporateTxIntoBlock]
    refine (TransactionState.getCode_incorporateTxIntoBlock t _).trans
      ((h.code _ ?_).trans (TransactionState.getCode_incorporateTxIntoBlock s _).symm)
    exact ((k.codeHash x).ofBlock).imp_right fun hc => hc.imp_right fun eq => ⟨x, hx, eq.symm⟩

/-- The fee-only case needs agreement away from the beneficiary. -/
private def replayList (fees : Bool) (env : BlockEnvironment fork) (bal : BlockAccessList) :=
  if fees then away env.coinbase bal else bal

/-- Link between a standalone batch output and the replayed output after a prefix `p`. -/
private structure PrefixLinked (bal : BlockAccessList) (p a b : BodyOutput fork) : Prop where
  /-- The two block states agree on the list. -/
  same : BlockState.AgreesOnList bal a.block b.block
  /-- The replayed gas counters are those of the prefix plus those of the standalone run. -/
  gas : b.gas = p.gas.add a.gas
  /-- The replayed cumulative gas is that of the prefix plus that of the standalone run. -/
  paid : b.cumulativeGasUsed = p.cumulativeGasUsed + a.cumulativeGasUsed
  /-- The replayed results follow those of the prefix. -/
  results : b.transactionResults = p.transactionResults ++ a.transactionResults
  /-- The replayed logs follow those of the prefix. -/
  logs : b.logs = p.logs ++ a.logs

/-- Inclusion checks for an ordinary transaction on an agreeing state reduce to block gas checks. -/
private theorem checkInclusion_of_agreesOnList {g g' : BlockGas} {a b : BlockState}
    {tx : Transaction} {inc : Included}
    (h : checkInclusion env.chainId env g (.ofBlock a) tx = .ok inc)
    (same : BlockState.AgreesOnList bal a b) (hs : bal.NamesAccount inc.sender) :
    checkInclusion env.chainId env g' (.ofBlock b) tx =
      (checkBlockGas env g' tx).map fun _ => inc := by
  obtain ⟨run, rfl⟩ := checkInclusion_steps h
  cases hx : checkBlockGas env g' tx with
  | error e =>
    by_cases hg : .glamsterdam ≤ fork
    · simp [checkInclusion, hg, run.chainOk, run.senderOk, run.intrinsicGasOk, hx,
        Except.mapError, Except.map, bind, Except.bind]
    · simp [checkInclusion, hg, run.validateTransaction_of_lt_glamsterdam (Nat.lt_of_not_le hg),
        hx, Except.mapError, Except.map, bind, Except.bind]
  | ok u =>
    obtain ⟨h1, h2, h3⟩ := checkBlockGas_ok_iff.mp hx
    have fresh := TransactionState.AgreesOn.ofBlock same
    have eq := fresh.getAccount_eq (address := run.sender) (.inr hs)
    exact checkInclusion_eq_result { run with
      gasOk := h1, stateGasOk := h2, blobGasOk := h3
      nonceOk := eq ▸ run.nonceOk, balanceOk := eq ▸ run.balanceOk, eoaOk := eq ▸ run.eoaOk
      codeOk := by rw [eq, fresh.getCode_eq (.inr (.inr ⟨_, hs, rfl⟩))]; exact run.codeOk }

/-- Replaying one covered transaction either hits the predicted gas error or preserves the link. -/
private theorem replay_bodyTransaction (hParis : .paris ≤ fork) {i : Nat}
    {p a b c : BodyOutput fork} {tx : Transaction}
    -- The standalone step succeeded.
    (h : applyBodyTransaction env i a tx = .ok c)
    -- The replay output `b` is linked to `a` by the prefix output `p`.
    (fees : Bool) (lk : PrefixLinked (replayList fees env bal) p a b)
    -- With separate balances, the transaction only pays the beneficiary a tip.
    (quiet : fees = true → BeneficiaryFeeOnly env a tx)
    -- The next tip fits the new balance.
    (fit : fees = true → b.beneficiaryBalance env +
      bodyTransactionTip env tx (c.cumulativeGasUsed - a.cumulativeGasUsed) < 2 ^ 256)
    -- The final block access list covers this call.
    (he : ∀ s, (a.body.beginBlockAccessIndex (UInt32.ofNat (i + 1))).joinCall s = .ok c.body →
      bal.Covers s) (j : Nat) :
    -- At index `j`, the reservation fails as the replay does, or the replay keeps the link.
    (∃ e, checkBodyGasReservation env b.gas tx = .error e ∧
      applyBodyTransaction env j b tx = .error (.invalidTransaction j e)) ∨
    checkBodyGasReservation env b.gas tx = .ok () ∧
      ∃ d, applyBodyTransaction env j b tx = .ok d ∧
        PrefixLinked (replayList fees env bal) p c d ∧
        (fees = true → d.beneficiaryBalance env = b.beneficiaryBalance env +
          bodyTransactionTip env tx (c.cumulativeGasUsed - a.cumulativeGasUsed)) := by
  have cov : CoversBlock a.block bal.NamesAccount (bal.NamesCode a.block) :=
    ⟨fun x hx => ⟨x, hx, rfl⟩⟩
  rcases applyBodyTransaction_cases h with ⟨hr, h⟩ | ⟨f, rfl, hf, h⟩
  · have eq : checkBodyGasReservation env b.gas tx = checkBlockGas env b.gas tx := by
      cases tx <;> first | rfl | cases hr
    rw [eq, applyBodyTransaction_of_not_frame _ _ _ _ hr]
    obtain ⟨run, rfl⟩ := applyTransaction_steps h
    have reads := (he _ run.bodyOk).readsIn
    have sender := reads.account _ (sender_mem_processTransaction run.outOk)
    have named : (replayList fees env bal).NamesAccount run.included.sender := by
      cases fees
      · exact sender
      · refine named_away sender ?_
        have only := quiet rfl
        cases tx <;> first | exact (only _ run.includedOk).1 | cases hr
    have hi := checkInclusion_of_agreesOnList (g' := b.gas) run.includedOk lk.same named
    cases hx : checkBlockGas env b.gas tx <;> rw [hx] at hi
    · exact .inl ⟨_, rfl, applyTransaction_of_checkInclusion hi⟩
    have cost : bodyTransactionTip env tx
        (run.result.cumulativeGasUsed - a.cumulativeGasUsed) =
        priorityFeeOf (baseFeeOf env) run.out.gasUsed tx := by
      change bodyTransactionTip env tx (a.cumulativeGasUsed + run.out.gasUsed -
        a.cumulativeGasUsed) = _
      rw [Nat.add_sub_cancel_left]
      cases tx <;> first | rfl | cases hr
    rw [cost] at fit ⊢
    obtain ⟨state, ho, same, credit⟩ : ∃ t,
        processTransaction env b.block run.included tx = .ok { run.out with state := t } ∧
        ReadsAlike (replayList fees env bal) a.block run.out.state t ∧
        (fees = true → (t.getAccount env.coinbase).balance.toNat =
          b.beneficiaryBalance env + priorityFeeOf (baseFeeOf env) run.out.gasUsed tx) := by
      cases fees
      · obtain ⟨out, ho, eqo, same⟩ := processTransaction_agrees hParis cov lk.same run.outOk reads
        exact ⟨_, ho.trans (congrArg _ eqo), readsAlike_of_agrees same, by simp⟩
      · obtain ⟨t, ho, same, fee⟩ := replay_ordinary (a := a) (b := b) hParis hr run.includedOk
          run.outOk reads lk.same (quiet rfl) (fit rfl)
        exact ⟨t, ho, same, fun _ => fee⟩
    have k := keepsCodeOrigin_processTransaction ho
    obtain ⟨d, hd⟩ := joinCall_exists_ok b.body j k
    have hb : .byzantium ≤ fork := Nat.le_trans (by decide) hParis
    refine .inr ⟨rfl, ?_⟩
    simp only [applyTransaction_unfold, bind_ok_iff, mapError_ok_iff, hb, ↓reduceDIte,
      pure, Except.pure, Except.ok.injEq]
    refine ⟨_, ⟨_, hi, _, ho, _, hd, _, rfl, rfl⟩,
      ⟨agreesOnList_joinCall run.bodyOk hd same (keepsCodeOrigin_processTransaction run.outOk),
        ?_, ?_, ?_, ?_⟩, fun hfee => ?_⟩
    · simp [lk.gas, BlockGas.add, Nat.add_assoc]
    · simp [lk.paid, Nat.add_assoc]
    · simp [lk.results]
    · simp [lk.logs]
    · exact (congrArg (fun account => account.balance.toNat)
        (BodyState.getAccount_joinCall hd env.coinbase)).trans (credit hfee)
  · obtain ⟨inc, out, hi, ho, hj, hgas, hpaid, -, hlogs, hres⟩ := applyFrameTransaction_eq_ok h
    have hv := (checkFrameInclusion_ok hi).1
    simp only [checkBodyGasReservation, hv, Except.mapError, bind, Except.bind,
      applyBodyTransaction_unfold]
    cases hx : checkGasCapacity env b.gas (frameReservations inc.validation f).1
        (frameReservations inc.validation f).2 (calculateTotalBlobGas (.frame f)) with
    | error e =>
      refine .inl ⟨e, rfl, ?_⟩
      simp only [applyFrameTransaction_unfold, checkFrameInclusion, hf, ↓reduceDIte, hv, hx,
        Except.mapError, bind, Except.bind]
    | ok u =>
      rw [hpaid, Nat.add_sub_cancel_left] at fit ⊢
      obtain ⟨s, t, hs, hop, same, credit⟩ : ∃ s t,
          checkFrameInclusion env.chainId env a.gas (.ofBlock b.block) f =
            .ok { inc with state := s } ∧
          processFrameTransaction fork env inc.validation (inc.env f) inc.fees
            (baseFeeOf env) (blobGasPriceOf env) s = .ok { out with state := t } ∧
          ReadsAlike (replayList fees env bal) a.block out.state t ∧
          (fees = true → (t.getAccount env.coinbase).balance.toNat =
            b.beneficiaryBalance env +
              bodyTransactionTip env (.frame f) out.settlement.gasUsed) := by
        cases fees
        · obtain ⟨s, hs, -, o, hop, eqo, same⟩ := frameTransaction_agrees cov lk.same hi ho
            (he _ hj).readsIn
          exact ⟨s, _, hs, hop.trans (congrArg _ eqo), readsAlike_of_agrees same, by simp⟩
        · obtain ⟨s, t, hs, hop, same, fee⟩ := replay_frame (a := a) (b := b) hi ho
            (he _ hj).readsIn lk.same (quiet rfl) (fit rfl)
          exact ⟨s, t, hs, hop, same, fun _ => fee⟩
      have hi' := checkFrameInclusion_of_checkGasCapacity hs hx
      have k := keepsCodeOrigin_frame hs hop
      obtain ⟨d, hd⟩ := joinCall_exists_ok b.body j k
      refine .inr ⟨rfl, ?_⟩
      simp only [applyFrameTransaction_unfold, bind_ok_iff, mapError_ok_iff, pure, Except.pure,
        Except.ok.injEq]
      refine ⟨_, ⟨_, hi', _, hop, _, hd, rfl⟩,
        ⟨agreesOnList_joinCall hj hd same (keepsCodeOrigin_frame hi ho), ?_, ?_, ?_, ?_⟩,
        fun hfee => ?_⟩
      · simp [hgas, lk.gas, BlockGas.add, Nat.add_assoc]
      · simp [hpaid, lk.paid, Nat.add_assoc]
      · simp [hres, lk.results]
      · simp [hlogs, lk.logs]
      · exact (congrArg (fun account => account.balance.toNat)
          (BodyState.getAccount_joinCall hd env.coinbase)).trans (credit hfee)

/-- Replay a standalone scan, with or without a separate balance for the beneficiary. -/
private theorem replay_scanlM (hParis : .paris ≤ fork) (xs : List Transaction) {i : Nat}
    {a z : BodyOutput fork} {trace : List (BodyOutput fork)}
    -- The standalone trace pairs each transaction with its input and ends at `z`.
    (h : (xs.zipIdx i).scanlM (fun o t => applyBodyTransaction env t.2 o t.1) a =
      .ok (trace ++ [z])) (fees : Bool) {α : Type} (observe : BodyTotals → Nat → α) :
    -- The final builder keeps what the builder of the input records.
    a.body.accessListBuilder.Extends z.body.accessListBuilder ∧
      -- A replay starts from linked outputs.
      ∀ (j : Nat) (p b : BodyOutput fork),
        PrefixLinked (replayList fees env z.body.accessListBuilder.build) p a b →
        -- With separate balances, the standalone runs only pay tips and the sum fits.
        (fees = true → ∀ t ∈ trace.zip xs, BeneficiaryFeeOnly env t.1 t.2) →
        (fees = true → b.beneficiaryBalance env + batchTips env xs (trace ++ [z]) < 2 ^ 256) →
        -- The first gas error stops the replay.
        ((xs.zipIdx j).foldlM (fun o t => applyBodyTransaction env t.2 o t.1) b).map
          (fun d => observe d.totals (if fees then d.beneficiaryBalance env else 0)) =
          ((trace.zip (xs.zipIdx j)).foldlM (fun _ t =>
            (checkBodyGasReservation env (p.gas.add t.1.gas) t.2.1).mapError
              (.invalidTransaction t.2.2)) ()).map fun _ =>
            -- On success the totals concatenate, and the tips add to the new balance.
            observe
              { gas := p.gas.add z.gas
                cumulativeGasUsed := p.cumulativeGasUsed + z.cumulativeGasUsed
                transactionResults := p.transactionResults ++ z.transactionResults
                logs := p.logs ++ z.logs }
              (if fees then b.beneficiaryBalance env + batchTips env xs (trace ++ [z]) else 0) := by
  induction xs generalizing i a trace with
  | nil =>
    cases trace <;> simp [pure, Except.pure] at h
    subst a
    refine ⟨.refl _, fun j p b lk _ _ => ?_⟩
    simp [BodyOutput.totals, lk.gas, lk.paid, lk.results, lk.logs, Except.map, pure, Except.pure,
      batchTips]
  | cons x xs ih =>
    cases trace with
    | nil =>
      cases xs <;> simp [List.zipIdx_cons, List.scanlM_cons, bind_ok_iff, pure, Except.pure] at h
    | cons o os =>
      simp only [List.zipIdx_cons, List.scanlM_cons, bind_ok_iff, pure, Except.pure,
        Except.ok.injEq, List.cons_append, List.cons.injEq] at h
      obtain ⟨mid, hs, tail, ht, rfl, rfl⟩ := h
      obtain ⟨he, next⟩ := ih ht
      -- The next input is the output of this transaction, even for the last transaction.
      obtain ⟨rest, eq⟩ : ∃ rest, os ++ [z] = mid :: rest := by
        cases xs <;> simp [List.zipIdx_cons, List.scanlM_cons, bind_ok_iff, pure, Except.pure] at ht
        · exact ⟨[], ht.symm⟩
        · obtain ⟨_, _, l, _, hl⟩ := ht
          exact ⟨l, hl.symm⟩
      have tips : batchTips env (x :: xs) (a :: os ++ [z]) =
          bodyTransactionTip env x (mid.cumulativeGasUsed - a.cumulativeGasUsed) +
            batchTips env xs (os ++ [z]) := by
        rw [List.cons_append, eq]
        simp [batchTips]
      refine ⟨(applyBodyTransaction_extends hs).trans he, fun j p b lk quiet fit => ?_⟩
      rw [tips, ← Nat.add_assoc] at fit
      rw [List.zip_cons_cons] at quiet
      have step := replay_bodyTransaction hParis hs fees lk (fun h => quiet h _ List.mem_cons_self)
        (fun h => Nat.lt_of_le_of_lt (Nat.le_add_right _ _) (fit h))
        (fun _ hj => ((BodyState.joinCall_covers hj).2.mono he).build) j
      rw [List.zipIdx_cons, List.foldlM_cons, List.zip_cons_cons, List.foldlM_cons, ← lk.gas]
      rcases step with ⟨e, check, hb⟩ | ⟨check, d, hb, hl, credit⟩ <;> rw [hb, check]
      · rfl
      · have replay := next (j + 1) p d hl (fun h _ ht => quiet h _ (List.mem_cons_of_mem _ ht))
          (fun h => by rw [credit h]; exact fit h)
        rw [tips, ← Nat.add_assoc]
        cases fees
        · exact replay
        · rw [← credit rfl]
          exact replay

/-- Shifted gas reservations determine the first error or the settled totals after a new prefix. -/
theorem applyTransactions_append_totals
    -- The fork is Paris or later.
    (hParis : .paris ≤ fork) (env : BlockEnvironment fork)
    -- The body states before the batch run on its own and before the prefix.
    (batchStart prefixStart : BodyState)
    -- The batch and the prefix, each of ordinary and frame transactions.
    (batch prefixTxs : List Transaction)
    -- The outputs before each batch transaction, the last batch output and the prefix output.
    (trace : List (BodyOutput fork)) (batchOutput prefixOutput : BodyOutput fork)
    -- The batch runs on its own from `batchStart` with zero counters, through `trace`.
    (hBatch : batch.zipIdx.scanlM (fun output tx => applyBodyTransaction env tx.2 output tx.1)
      { body := batchStart, gas := .zero, cumulativeGasUsed := 0, receipts := [], logs := []
        transactionResults := [] } = .ok (trace ++ [batchOutput]))
    -- The prefix runs from `prefixStart` and gives `prefixOutput`.
    (hPrefix : applyTransactions env prefixStart prefixTxs = .ok prefixOutput)
    -- The state after the prefix agrees with the start of the batch on the final standalone list.
    (hAgree : BlockState.AgreesOnList batchOutput.body.accessListBuilder.build
      batchStart.blockState prefixOutput.block) :
    -- It fails at the first reservation that does not fit after the prefix gas, indexed after it.
    (applyTransactions env prefixStart (prefixTxs ++ batch)).map BodyOutput.totals =
      ((trace.zip (batch.zipIdx prefixTxs.length)).foldlM (fun _ step =>
        (checkBodyGasReservation env (prefixOutput.gas.add step.1.gas) step.2.1).mapError
          (.invalidTransaction step.2.2)) ()).map fun _ =>
        -- Otherwise the totals are those of the prefix followed by those of the batch.
        { gas := prefixOutput.gas.add batchOutput.gas
          cumulativeGasUsed := prefixOutput.cumulativeGasUsed + batchOutput.cumulativeGasUsed
          transactionResults := prefixOutput.transactionResults ++ batchOutput.transactionResults
          logs := prefixOutput.logs ++ batchOutput.logs } := by
  rw [applyTransactions_unfold, List.zipIdx_append, Nat.zero_add, List.foldlM_append]
  rw [applyTransactions_unfold] at hPrefix
  rw [hPrefix]
  exact (replay_scanlM hParis batch hBatch false (fun totals _ => totals)).2
    prefixTxs.length prefixOutput prefixOutput
    { same := hAgree, gas := rfl, paid := rfl, results := (List.append_nil _).symm
      logs := (List.append_nil _).symm } (by simp) (by simp)

/-- A batch that only pays the beneficiary replays after a prefix with a different balance. -/
theorem applyTransactions_append_totals_and_balance
    -- The fork is Paris or later.
    (hParis : .paris ≤ fork) (env : BlockEnvironment fork)
    -- The body states before the standalone batch and before the prefix.
    (batchStart prefixStart : BodyState)
    -- Each list can contain ordinary and frame transactions.
    (batch prefixTxs : List Transaction)
    -- The inputs to each standalone transaction and the two final outputs.
    (trace : List (BodyOutput fork)) (batchOutput prefixOutput : BodyOutput fork)
    -- The batch runs on its own with zero counters.
    (hBatch : batch.zipIdx.scanlM (fun output tx => applyBodyTransaction env tx.2 output tx.1)
      { body := batchStart, gas := .zero, cumulativeGasUsed := 0, receipts := [], logs := []
        transactionResults := [] } = .ok (trace ++ [batchOutput]))
    -- The prefix runs from its own start.
    (hPrefix : applyTransactions env prefixStart prefixTxs = .ok prefixOutput)
    -- The states agree on the standalone list apart from the beneficiary.
    (hAgree : BlockState.AgreesOnList
      (batchOutput.body.accessListBuilder.build.filter fun entry => entry.address != env.coinbase)
      batchStart.blockState prefixOutput.block)
    -- No standalone transaction accesses the beneficiary except to pay its tip.
    (hOnly : ∀ t ∈ trace.zip batch, BeneficiaryFeeOnly env t.1 t.2)
    -- The balance after the prefix has room for all the tips.
    (hFit : prefixOutput.beneficiaryBalance env +
      batchTips env batch (trace ++ [batchOutput]) < 2 ^ 256) :
    -- The first reservation that fails after the prefix gives the error at its new index.
    (applyTransactions env prefixStart (prefixTxs ++ batch)).map
        (fun d => (d.totals, d.beneficiaryBalance env)) =
      ((trace.zip (batch.zipIdx prefixTxs.length)).foldlM (fun _ step =>
        (checkBodyGasReservation env (prefixOutput.gas.add step.1.gas) step.2.1).mapError
          (.invalidTransaction step.2.2)) ()).map fun _ =>
        -- Otherwise the totals are those of the prefix followed by those of the batch.
        ({ gas := prefixOutput.gas.add batchOutput.gas
           cumulativeGasUsed := prefixOutput.cumulativeGasUsed + batchOutput.cumulativeGasUsed
           transactionResults := prefixOutput.transactionResults ++ batchOutput.transactionResults
           logs := prefixOutput.logs ++ batchOutput.logs },
         -- The beneficiary keeps the prefix balance and gets each settled tip.
         prefixOutput.beneficiaryBalance env + batchTips env batch (trace ++ [batchOutput])) := by
  rw [applyTransactions_unfold, List.zipIdx_append, Nat.zero_add, List.foldlM_append]
  rw [applyTransactions_unfold] at hPrefix
  rw [hPrefix]
  exact (replay_scanlM hParis batch hBatch true Prod.mk).2
    prefixTxs.length prefixOutput prefixOutput
    { same := hAgree, gas := rfl, paid := rfl, results := (List.append_nil _).symm
      logs := (List.append_nil _).symm } (fun _ => hOnly) (fun _ => hFit)

end EthLib.Execution.Blocks
