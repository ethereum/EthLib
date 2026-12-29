module

public import EthLib.Execution.Proofs.Transactions.CodeOrigin
public import EthLib.Execution.Proofs.Transactions.Failed
import EthLib.Execution.Proofs.Transactions.Inclusion

/-!
# Proofs: the authorization refund of a failed set-code transaction

Up to BPO5, a failed set-code transaction keeps each accepted authorization ([EIP-7702][eip7702]).

Its final writes then give their refund, with no assumption on the code of the authorities.

The refund fixes the gas used, with the cap of [EIP-3529][eip3529] and the floor of [EIP-7623][eip7623].

[eip7702]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-7702.md#behavior
[eip3529]: https://eips.ethereum.org/EIPS/eip-3529#specification
[eip7623]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-7623.md#specification
-/

namespace EthLib.Execution.Transactions

open EthLib.Base EthLib.Execution.Evm
open EthLib.Execution.State (BlockState TransactionState)
open EthLib.Execution.State.TransactionState (accountExists getAccount ofBlock)

@[expose] public section

/-- The authorization refund read from the nonce rises in the writes of a transaction output.

It is the refund of the authorizations only when the call fails, before Glamsterdam. -/
def failedSetCodeRefund (block : BlockState) (sender : Address) (out : TransactionOutput) : Nat :=
  (out.state.accountWrites.keys.map fun address =>
    -- EIP-7702 step 7 credits `PER_EMPTY_ACCOUNT_COST - PER_AUTH_BASE_COST`, 25000 - 12500 gas.
    12500 * ((out.state.getAccount address).nonce.toNat -
      (getAccount (.ofBlock block) address).nonce.toNat -
      -- The purchase of gas raises the nonce of the sender; a tuple that creates an account earns 0.
      --
      -- Step 7 credits an authority that is not empty; like the specs, EthLib tests existence.
      if address = sender ∨ accountExists (.ofBlock block) address = false then 1 else 0)).sum

end

variable {fork : Fork} {env : BlockEnvironment fork} {block : BlockState} {used : BlockGas}
  {tx : SetCodeTransaction} {included : Included} {out : TransactionOutput}

/-- The list of a failed set-code transaction credits the refund that its final writes give. -/
private theorem refund_eq_failedSetCodeRefund {bought : TransactionState} {done : Delegations Nat}
    {accessed paid : Std.ExtTreeSet Address} {meter : Nat}
    -- The nonce of the sender is not the greatest nonce of EIP-2681.
    (guard : ((ofBlock block).getAccount included.sender).nonce ≠ State.MAX_NONCE)
    -- The sender buys the gas.
    (hbought : buyGas env (ofBlock block) included.sender (.setCode tx) = .ok bought)
    -- The fork credits authorizations.
    (hf : fork < .glamsterdam)
    -- The list runs from the state after the purchase.
    (hdone : applyAuthorizations fork env.chainId.toNat bought accessed meter paid
      tx.authorizations = .ok done)
    -- The output reads unwritten accounts from the block.
    (hblock : out.state.blockState = block)
    -- Each nonce of the output is the one that the list leaves.
    (hnonce : ∀ address,
      (out.state.getAccount address).nonce = (done.state.getAccount address).nonce) :
    -- The list credits the refund that the writes give.
    done.refund = failedSetCodeRefund block included.sender out := by
  have bump : (bought.getAccount included.sender).nonce.toNat =
      ((ofBlock block).getAccount included.sender).nonce.toNat + 1 := by
    rw [(buyGas_sender rfl hbought).2.2]
    exact State.nonce_add_one_toNat guard
  have away := sameOutside_buyGas hbought
  -- Every raised nonce sits at a written account, since unwritten ones read as in the block.
  have covers : ∀ address, (bought.getAccount address).nonce <
      (done.state.getAccount address).nonce → address ∈ out.state.accountWrites.keys := by
    intro address raised
    apply Classical.byContradiction
    intro missing
    have none := Std.ExtTreeMap.getElem?_eq_none (mt Std.ExtTreeMap.mem_keys.mpr missing)
    have read : out.state.getAccount address = getAccount (.ofBlock block) address := by
      simp only [getAccount, State.TransactionState.getAccountOptional, none, hblock, ofBlock,
        Std.ExtTreeMap.getElem?_empty]
    rw [← hnonce, read] at raised
    by_cases e : address = included.sender
    · subst address
      have := UInt64.lt_iff_toNat_lt.mp raised
      omega
    · rw [away.getAccount_eq (by simpa using e)] at raised
      exact UInt64.lt_irrefl _ raised
  have total := refund_foldlM_applyAuthorization hf Std.ExtTreeMap.nodup_keys covers hdone
  change done.refund = 0 + _ at total
  rw [total, Nat.zero_add]
  refine congrArg List.sum (List.map_congr_left fun address _ => ?_)
  unfold refundFromNonces
  rw [← hnonce]
  by_cases e : address = included.sender
  · subst address
    have live : bought.accountExists included.sender = true := by
      cases h : bought.getAccountOptional included.sender with
      | none => simp [getAccount, h, State.EMPTY_ACCOUNT] at bump
      | some => simp [accountExists, h]
    simp only [live, bump, ↓reduceIte, true_or]
    omega
  · have same := (away address (by simpa using e)).1
    simp only [getAccount, accountExists, same, e, false_or]
    split <;> split <;> simp_all

/-- Up to BPO5, a failed set-code transaction starts its frame and ends its call with the refund. -/
private theorem failedSetCode_run
    -- Before Glamsterdam, authorizations earn a refund for existing accounts.
    (hf : fork < .glamsterdam)
    -- The transaction passes inclusion with its recovered sender.
    (hi : checkInclusion env.chainId env used (.ofBlock block) (.setCode tx) = .ok included)
    -- Processing returns an output rather than aborting.
    (hr : processTransaction env block included (.setCode tx) = .ok out)
    -- The output reports a failed call.
    (he : out.error.isSome = true) :
    -- The run takes a target, buys the gas, builds its message and runs the call.
    ∃ target bought message output first,
      messageTarget included.sender
          ((ofBlock block).getAccount included.sender).nonce.toNat (.setCode tx) = .ok target ∧
      buyGas env (ofBlock block) included.sender (.setCode tx) = .ok bought ∧
      transactionMessage env
          { origin := included.sender, gasPrice := included.gasPrice,
            blobVersionedHashes := fun _ => (Transaction.setCode tx).blobHashes }
          included.sender target
          (allocateGas fork (.setCode tx) included.intrinsicGas).execution (.setCode tx) =
        .ok message ∧
      processMessageCall (Meter := Nat) env.chainId.toNat
          { message with
            reservoir := (allocateGas fork (.setCode tx) included.intrinsicGas).reservoir }
          bought (startSubstate fork env.coinbase included.sender target (.setCode tx))
          tx.authorizations (paidWrites included.sender target (.setCode tx)) = .ok output ∧
      -- It prepares a first frame.
      transactionFirstFrame Nat (.setCode tx) env included bought target message = .ok first ∧
      -- The frame and the call hold the refund that the writes give.
      first.refund = failedSetCodeRefund block included.sender out ∧
      output.refund = failedSetCodeRefund block included.sender out := by
  have guard := checkInclusion_sender_nonce_ne hi
  obtain ⟨-, hrun⟩ := (processTransaction_values_of_error hr guard he).resolve_right
    fun ⟨hg, _⟩ => Nat.not_lt_of_le hg hf
  obtain ⟨target, bought, message, output, base, gasLeft, refund, htarget, hbought, hmessage,
    houtput, rfl, -, rfl, -, -, hsettled, -, hcases⟩ := hrun
  have hto : ({ message with
      reservoir := (allocateGas fork (.setCode tx) included.intrinsicGas).reservoir }).target =
      some tx.to := (target_transactionMessage hmessage).1
  rcases hcases with ⟨hhalt, -⟩ | ⟨first, done, -, hfirst, hdone, hsame, -, hrefund⟩
  · -- Up to BPO5, the first frame of a call fails only with an error that aborts the run.
    exfalso
    rcases hhalt with hnone | ⟨e, read, hprep⟩
    · cases hnone
    have habort := aborts_of_prepareFirstFrame_of_lt_glamsterdam hf hto hprep
    simp only [processMessageCall_unfold, transactionFirstFrame] at houtput hprep
    rw [hprep] at houtput
    simp [habort] at houtput
  have value := refund_eq_failedSetCodeRefund guard hbought hf hdone
    (keepsCodeOrigin_processTransaction hr).1
    fun address => (hsettled address).1.trans
      (congrArg State.Account.nonce (hsame.getAccount_eq List.not_mem_nil))
  -- The first frame takes the refund of the same run of the list.
  have reads := prepareFirstFrame_reads hfirst
  rw [hto] at reads
  obtain ⟨done', hdone', hfirstRefund, -⟩ := reads
  have hgas : ({ message with
      reservoir := (allocateGas fork (.setCode tx) included.intrinsicGas).reservoir }).gas =
      (allocateGas fork (.setCode tx) included.intrinsicGas).execution := by
    cases transactionMessage_eq.symm.trans hmessage
    rfl
  rw [hgas] at hdone'
  have same : done' = done := Except.ok.inj (hdone'.symm.trans hdone)
  subst same
  exact ⟨target, bought, message, output, first, htarget, hbought, hmessage, houtput, hfirst,
    hfirstRefund.trans value, hrefund.trans value⟩

-- Combine the one-fifth cap of EIP-3529 with the call data floor of EIP-7623.
private theorem gasUsed_eq_max {f : Fork} (hp : .pectra ≤ f) (sender : Address)
    (tx : Transaction) (left refund : Nat) :
    gasUsed f sender tx left refund = max (calldataFloor f sender tx)
      (gasUsed f sender tx left 0 - min (gasUsed f sender tx left 0 / 5) refund) := by
  have hl : .london ≤ f := Nat.le_trans (show Fork.london ≤ .pectra by decide) hp
  have q : maxRefundQuotient f = 5 := by
    cases f <;> simp_all [maxRefundQuotient]
  simp only [gasUsed, hp, ↓reduceIte, gasRefund_eq_min, q, Nat.min_zero, Nat.sub_zero]
  by_cases le : calldataFloor f sender tx ≤ tx.gas.toNat - left
  · rw [Nat.max_eq_left le, Nat.max_comm]
  · have lt := Nat.le_of_not_ge le
    rw [Nat.max_eq_right lt, Nat.max_eq_right (Nat.le_trans (Nat.sub_le _ _) lt),
      Nat.max_eq_left (Nat.sub_le _ _)]

public section

/-- Up to BPO5, the first frame of a failed set-code transaction holds the refund of its writes. -/
theorem refund_transactionFirstFrame_of_failed_setCode
    -- Before Glamsterdam, authorizations earn a refund for existing accounts.
    (hf : fork < .glamsterdam)
    -- The transaction passes inclusion with its recovered sender.
    (hi : checkInclusion env.chainId env used (.ofBlock block) (.setCode tx) = .ok included)
    -- Processing returns an output rather than aborting.
    (hr : processTransaction env block included (.setCode tx) = .ok out)
    -- The output reports a failed call.
    (he : out.error.isSome = true) :
    -- The run takes a target, buys the gas, builds its message and prepares a first frame.
    ∃ target bought message first,
      messageTarget included.sender
          ((ofBlock block).getAccount included.sender).nonce.toNat (.setCode tx) = .ok target ∧
      buyGas env (ofBlock block) included.sender (.setCode tx) = .ok bought ∧
      transactionMessage env
          { origin := included.sender, gasPrice := included.gasPrice,
            blobVersionedHashes := fun _ => (Transaction.setCode tx).blobHashes }
          included.sender target
          (allocateGas fork (.setCode tx) included.intrinsicGas).execution (.setCode tx) =
        .ok message ∧
      transactionFirstFrame Nat (.setCode tx) env included bought target message = .ok first ∧
      -- The refund of that frame is read from the nonce rises in the writes of the output.
      first.refund = failedSetCodeRefund block included.sender out := by
  obtain ⟨target, bought, message, -, first, htarget, hbought, hmessage, -, hfirst, hrefund, -⟩ :=
    failedSetCode_run hf hi hr he
  exact ⟨target, bought, message, first, htarget, hbought, hmessage, hfirst, hrefund⟩

/-- Up to BPO5, the refund that the writes give fixes the gas used of a failed set-code transaction.

It caps the refund at a fifth of the gas used before it, which already holds the call data floor. -/
theorem processTransaction_gasUsed_of_failed_setCode
    -- Before Glamsterdam, authorizations earn a refund for existing accounts.
    (hf : fork < .glamsterdam)
    -- The transaction passes inclusion with its recovered sender.
    (hi : checkInclusion env.chainId env used (.ofBlock block) (.setCode tx) = .ok included)
    -- Processing returns an output rather than aborting.
    (hr : processTransaction env block included (.setCode tx) = .ok out)
    -- The output reports a failed call.
    (he : out.error.isSome = true) :
    -- EIP-3529 caps the refund at a fifth of the gas used, and EIP-7623 sets the floor.
    out.gasUsed = max (calldataFloor fork included.sender (.setCode tx))
      (out.gasBeforeRefund - min (out.gasBeforeRefund / 5)
        (failedSetCodeRefund block included.sender out)) := by
  obtain ⟨target, bought, message, output, -, htarget, hbought, hmessage, houtput, -, -,
    hrefund⟩ := failedSetCode_run hf hi hr he
  have run := hr
  rw [processTransaction_of_lt_glamsterdam hf] at run
  obtain ⟨target', bought', message', output', settled, used', final, htarget', hbought',
    hmessage', houtput', hsettle, -, rfl⟩ := runTransaction_eq_ok_iff.mp run
  cases Except.ok.inj (htarget'.symm.trans htarget)
  cases Except.ok.inj (hbought'.symm.trans hbought)
  cases Except.ok.inj (hmessage'.symm.trans hmessage)
  cases Except.ok.inj (houtput'.symm.trans houtput)
  dsimp only
  rw [settleGas_gasUsed hsettle, hrefund]
  exact gasUsed_eq_max (checkInclusion_type_since_le hi) _ _ _ _

end

end EthLib.Execution.Transactions
