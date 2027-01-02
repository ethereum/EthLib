module

public import EthLib.Consensus.Proofs.Transition.BlockStep
public import EthLib.Consensus.Proofs.Transition.ChainRoots
public import EthLib.Consensus.Proofs.Transition.WithdrawalRun
public import EthLib.Consensus.Transition.Upgrade
import EthLib.Consensus.Proofs.Transition.BuilderDebtBid
import EthLib.Consensus.Proofs.Transition.BuilderDebtBlock
import EthLib.Consensus.Proofs.Transition.BuilderDebtOperations
import EthLib.Consensus.Proofs.Transition.BuilderDebtWithdrawals
import EthLib.Consensus.Proofs.Transition.BuilderRequests
import EthLib.Consensus.Proofs.Transition.ParentPayload
import EthLib.Consensus.Proofs.Transition.PayloadInputs
import EthLib.Consensus.Proofs.Transition.PaymentFactsRun
import EthLib.Consensus.Proofs.Transition.WithdrawalAmounts

/-!
# Custody of builder ether from Gloas

From Gloas, every builder's execution address comes from a signed registering deposit.

Its balance falls by no more than its charged withdrawals, each paying that address or a signed bid.
-/

@[expose] public section

namespace EthLib.Consensus


section
open EthLib EthLib.Base EthLib.Consensus Uint64
variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}

/-- The builder `b` has the address and the key of `old`, and at least its balance. -/
private def Kept (old b : Builder) : Prop :=
  b.executionAddress = old.executionAddress ∧ b.pubkey = old.pubkey ∧
    old.balance.toNat ≤ b.balance.toNat

/-- Each entry of `B` keeps its `A` address and key, or `N` named it at an empty or zero slot. -/
private def Moves (N : ExecutionAddress → Cryptography.Bls.BLSPubkey → Prop)
    (A B : Array Builder) : Prop :=
  A.size ≤ B.size ∧ ∀ (n : Nat) (b : Builder), B[n]? = some b →
    (∃ old, A[n]? = some old ∧ Kept old b) ∨
      (N b.executionAddress b.pubkey ∧ ∀ old, A[n]? = some old → old.balance = 0)

variable {N : ExecutionAddress → Cryptography.Bls.BLSPubkey → Prop} {A B C : Array Builder}

private theorem Moves.refl (A : Array Builder) : Moves N A A :=
  ⟨Nat.le_refl _, fun _ b read => .inl ⟨b, read, rfl, rfl, Nat.le_refl _⟩⟩

private theorem Moves.trans (one : Moves N A B) (two : Moves N B C) : Moves N A C := by
  refine ⟨Nat.le_trans one.1 two.1, fun n c read => ?_⟩
  rcases two.2 n c read with ⟨b, readB, k⟩ | ⟨named, spent⟩
  · rcases one.2 n b readB with ⟨a, readA, j⟩ | ⟨named, spent⟩
    · exact .inl ⟨a, readA, k.1.trans j.1, k.2.1.trans j.2.1, Nat.le_trans j.2.2 k.2.2⟩
    · exact .inr ⟨by rw [k.1, k.2.1]; exact named, spent⟩
  · refine .inr ⟨named, fun a readA => ?_⟩
    have inside : n < B.size :=
      Nat.lt_of_lt_of_le (Array.getElem?_eq_some_iff.mp readA).1 one.1
    have readB := Array.getElem?_eq_getElem inside
    have empty := spent _ readB
    rcases one.2 n _ readB with ⟨a', readA', j⟩ | ⟨-, spent'⟩
    · cases readA.symm.trans readA'
      have := j.2.2
      rw [empty] at this
      exact UInt64.toNat_inj.mp (Nat.eq_zero_of_le_zero this)
    · exact spent' a readA

/-- Writing one position. -/
private theorem Moves.set {i : Nat} {b : Builder} (inside : i < A.size)
    (law : Kept A[i] b ∨ (N b.executionAddress b.pubkey ∧ A[i].balance = 0)) :
    Moves N A (A.set i b) := by
  refine ⟨by simp, fun n c read => ?_⟩
  rw [Array.getElem?_set inside] at read
  split at read
  · rename_i here
    subst here
    cases read
    rcases law with k | ⟨named, empty⟩
    · exact .inl ⟨_, Array.getElem?_eq_getElem inside, k⟩
    · refine .inr ⟨named, fun old readOld => ?_⟩
      rw [Array.getElem?_eq_getElem inside] at readOld
      cases readOld
      exact empty
  · exact .inl ⟨c, read, rfl, rfl, Nat.le_refl _⟩

/-- A new builder at the end. -/
private theorem Moves.push {b : Builder} (named : N b.executionAddress b.pubkey) :
    Moves N A (A.push b) := by
  refine ⟨by simp, fun n c read => ?_⟩
  rw [Array.getElem?_push] at read
  split at read
  · rename_i atEnd
    cases read
    refine .inr ⟨named, fun old readOld => ?_⟩
    have := (Array.getElem?_eq_some_iff.mp readOld).1
    omega
  · exact .inl ⟨c, read, rfl, rfl, Nat.le_refl _⟩

/-- A registration. -/
private theorem Moves.register {state added : BeaconState preset fork} {gloas : .glamsterdam ≤ fork}
    {key version address amount slot}
    (ok : addBuilderToRegistry state gloas key version address amount slot = .ok added)
    (named : N address key) :
    Moves N (state.builders gloas).data (added.builders gloas).data := by
  unfold addBuilderToRegistry at ok
  simp only [bind_ok_iff] at ok
  obtain ⟨_, -, ok⟩ := ok
  split at ok
  · rename_i inside
    have spent := isReusableBuilder_of_getIndexForNewBuilder_lt inside
    simp only [isReusableBuilder, Bool.and_eq_true, beq_iff_eq] at spent
    cases ok
    exact .set inside (.inr ⟨named, spent.2⟩)
  · cases ok
    exact .push named

/-- Starting the exit of a builder. -/
private theorem Moves.exit {state after : BeaconState preset fork} {gloas : .glamsterdam ≤ fork}
    {index : BuilderIndex} (ok : initiateBuilderExit config state gloas index = .ok after) :
    Moves N (state.builders gloas).data (after.builders gloas).data := by
  obtain ⟨inside, -, rfl⟩ := initiateBuilderExit_eq_ok_iff.mp ok
  exact .set inside (.inl ⟨rfl, rfl, Nat.le_refl _⟩)

private theorem sum_le {old amount balance : Gwei}
    (sum : balance.toNat = old.toNat + amount.toNat) :
    old.toNat ≤ balance.toNat := by omega

/-- The deposit request `r` names the address `a` and the key `k`, with a valid signature. -/
private def Request (config : Config) (checks : SignatureChecks) (r : BuilderDepositRequest)
    (a : ExecutionAddress) (k : Cryptography.Bls.BLSPubkey) : Prop :=
  isBuilderWithdrawalCredential r.withdrawalCredentials = true ∧
    a = credentialAddress r.withdrawalCredentials ∧ k = r.pubkey ∧
    isValidBuilderDepositSignature config checks r = .ok true

private theorem Moves.request {state after : BeaconState preset fork} {gloas : .glamsterdam ≤ fork}
    {request : BuilderDepositRequest}
    (computed : processBuilderDepositRequest config checks state gloas request = .ok after)
    (named : ∀ a k, Request config checks request a k → N a k) :
    Moves N (state.builders gloas).data (after.builders gloas).data := by
  unfold processBuilderDepositRequest at computed
  split at computed
  · cases computed; exact .refl _
  rename_i prefixed
  have prefixed : isBuilderWithdrawalCredential request.withdrawalCredentials = true := by
    simpa using prefixed
  cases look : findBuilderByPubkey state gloas request.pubkey with
  | none =>
    simp only [look] at computed
    obtain ⟨accepted, acceptedOk, computed⟩ := bind_ok_iff.mp computed
    split at computed
    · rename_i yes
      subst yes
      have name : N (credentialAddress request.withdrawalCredentials) request.pubkey :=
        named _ _ ⟨prefixed, rfl, rfl, acceptedOk⟩
      exact .register computed name
    · cases computed; exact .refl _
  | some index =>
    simp only [look] at computed
    obtain ⟨_, -, computed⟩ := bind_ok_iff.mp computed
    split at computed <;>
    · obtain ⟨e, -, computed⟩ := bind_ok_iff.mp computed
      obtain ⟨v, sum, computed⟩ := bind_ok_iff.mp computed
      rw [liftAccessor_ok, liftArith, mapError_ok_iff, addChecked_ok_iff] at sum
      cases computed
      exact .set index.isLt (.inl ⟨rfl, rfl, sum_le sum.2⟩)

/-- A list of requests, each of which names what `N` allows. -/
private theorem Moves.requests {gloas : .glamsterdam ≤ fork} : ∀ {l : List BuilderDepositRequest}
    {state after : BeaconState preset fork},
    l.foldlM (processBuilderDepositRequest config checks · gloas ·) state = .ok after →
    (∀ r ∈ l, ∀ a k, Request config checks r a k → N a k) →
    Moves N (state.builders gloas).data (after.builders gloas).data
  | [], _, _, ok, _ => by cases ok; exact .refl _
  | r :: l, _, _, ok, named => by
    rw [List.foldlM_cons, bind_ok_iff] at ok
    obtain ⟨_, first, rest⟩ := ok
    exact (Moves.request first (named r List.mem_cons_self)).trans
      (Moves.requests rest fun q mem => named q (List.mem_cons_of_mem _ mem))

/-- The requests of a block body that name the address `a` and the key `k`. -/
private def Named (config : Config) (checks : SignatureChecks) (gloas : .glamsterdam ≤ fork)
    (body : BeaconBlockBody preset fork) (a : ExecutionAddress)
    (k : Cryptography.Bls.BLSPubkey) : Prop :=
  ∃ r ∈ ((body.parentExecutionRequests gloas).builderDeposits gloas).data.toList,
    Request config checks r a k

/-- The parent payload of a block. -/
private theorem parent {state after : BeaconState preset fork} {gloas : .glamsterdam ≤ fork}
    {body : BeaconBlockBody preset fork}
    (computed : processParentExecutionPayload config checks state gloas body = .ok after) :
    Moves (Named config checks gloas body) (state.builders gloas).data
      (after.builders gloas).data := by
  rcases processParentExecutionPayload_ok computed with ⟨-, -, rfl⟩ |
    ⟨_, _, _, _, consolidated, deposited, exited, _, settledOk, depositsOk,
      withdrawalsOk, consolidationsOk, buildersOk, exitsOk, -, rfl⟩
  · exact .refl _
  have frame := builderFrame_validatorRequests depositsOk withdrawalsOk consolidationsOk
  have start : consolidated.builders = state.builders := by
    rw [frame.builders, settleParentPayment_eq settledOk]
  have deposits := Moves.requests (N := Named config checks gloas body) buildersOk
    fun r member _ _ named => ⟨r, member, named⟩
  have exits := foldlM_ok_invariant (fun s => Moves (Named config checks gloas body)
      (deposited.builders gloas).data (s.builders gloas).data)
    (fun _ _ _ held ok => by
      rcases processBuilderExitRequest_cases ok with rfl | ⟨_, _, _, _, _, exited⟩
      · exact held
      · exact held.trans (.exit exited)) (.refl _) exitsOk
  rw [start] at deposits
  exact deposits.trans exits

/-- The pending deposit `d` names the address `a` and the key `k`, and it is signed. -/
private def Pending (config : Config) (checks : SignatureChecks) (d : PendingDeposit)
    (a : ExecutionAddress) (k : Cryptography.Bls.BLSPubkey) : Prop :=
  isBuilderWithdrawalCredential d.withdrawalCredentials = true ∧
    a = credentialAddress d.withdrawalCredentials ∧ k = d.pubkey ∧
    isValidDepositSignature config checks d.pubkey d.withdrawalCredentials d.amount d.signature =
      .ok true

private theorem Moves.onboard {keys : List Cryptography.Bls.BLSPubkey}
    {pair after : BeaconState preset .glamsterdam × Array PendingDeposit} {deposit : PendingDeposit}
    (computed : onboardDeposit config checks keys pair deposit = .ok after)
    (named : ∀ a k, Pending config checks deposit a k → N a k) :
    Moves N (pair.1.builders (by decide)).data (after.1.builders (by decide)).data := by
  obtain ⟨state, kept⟩ := pair
  dsimp only [Consensus.onboardDeposit] at computed
  split at computed
  · cases computed; exact .refl _
  rename_i prefixed
  have prefixed : isBuilderWithdrawalCredential deposit.withdrawalCredentials = true := by
    simpa using prefixed
  cases look : findBuilderByPubkey state (by decide) deposit.pubkey with
  | some index =>
    simp only [look] at computed
    obtain ⟨_, -, computed⟩ := bind_ok_iff.mp computed
    obtain ⟨_, sum, computed⟩ := bind_ok_iff.mp computed
    rw [liftAccessor_ok, liftArith, mapError_ok_iff, addChecked_ok_iff] at sum
    cases computed
    exact .set index.isLt (.inl ⟨rfl, rfl, sum_le sum.2⟩)
  | none =>
    simp only [look] at computed
    obtain ⟨accepted, acceptedOk, computed⟩ := bind_ok_iff.mp computed
    split at computed
    · rename_i yes
      subst yes
      obtain ⟨added, addedOk, computed⟩ := bind_ok_iff.mp computed
      cases computed
      exact .register addedOk (named _ _ ⟨prefixed, rfl, rfl, acceptedOk⟩)
    · split at computed
      · cases computed; exact .refl _
      obtain ⟨_, -, computed⟩ := bind_ok_iff.mp computed
      split at computed <;> cases computed <;> exact .refl _

private theorem Moves.onboards {keys : List Cryptography.Bls.BLSPubkey} :
    ∀ {l : List PendingDeposit}
      {pair after : BeaconState preset .glamsterdam × Array PendingDeposit},
    l.foldlM (onboardDeposit config checks keys) pair = .ok after →
    (∀ d ∈ l, ∀ a k, Pending config checks d a k → N a k) →
    Moves N (pair.1.builders (by decide)).data (after.1.builders (by decide)).data
  | [], _, _, ok, _ => by cases ok; exact .refl _
  | d :: l, _, _, ok, named => by
    rw [List.foldlM_cons, bind_ok_iff] at ok
    obtain ⟨_, first, rest⟩ := ok
    exact (Moves.onboard first (named d List.mem_cons_self)).trans
      (Moves.onboards rest fun q mem => named q (List.mem_cons_of_mem _ mem))
end

section
open EthLib EthLib.Base EthLib.Consensus Uint64
variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}
  {Q : BuilderPendingWithdrawal → Prop} {s t : BeaconState preset fork} {g : .glamsterdam ≤ fork}

/-- The withdrawal that a bid asks for. -/
private def due (bid : ExecutionPayloadBid preset fork) : BuilderPendingWithdrawal :=
  { feeRecipient := bid.feeRecipient, amount := bid.value, builderIndex := bid.builderIndex }

/-- Every amount that the state still owes for a bid meets `Q`. -/
private structure Owes (Q : BuilderPendingWithdrawal → Prop) (s : BeaconState preset fork)
    (g : .glamsterdam ≤ fork) : Prop where
  queue : ∀ w ∈ (s.builderPendingWithdrawals g).data.toList, w.amount ≠ 0 → Q w
  payments : ∀ k, (paymentAt s g k).withdrawal.amount ≠ 0 → Q (paymentAt s g k).withdrawal
  bid : (s.latestExecutionPayloadBid g).value ≠ 0 → Q (due (s.latestExecutionPayloadBid g))

private theorem Owes.mono {Q' : BuilderPendingWithdrawal → Prop} (h : Owes Q s g)
    (more : ∀ w, Q w → Q' w) : Owes Q' s g :=
  ⟨fun w m z => more _ (h.queue w m z), fun k z => more _ (h.payments k z),
    fun z => more _ (h.bid z)⟩

private theorem Owes.of_eq (h : Owes Q s g)
    (p : t.builderPendingPayments = s.builderPendingPayments)
    (w : t.builderPendingWithdrawals = s.builderPendingWithdrawals)
    (b : t.latestExecutionPayloadBid = s.latestExecutionPayloadBid) : Owes Q t g :=
  ⟨by rw [w]; exact h.queue, by unfold paymentAt; rw [p]; exact h.payments, by rw [b]; exact h.bid⟩

private theorem Owes.frame (h : Owes Q s g) (f : BuilderFrame s t) : Owes Q t g :=
  h.of_eq f.payments f.withdrawals f.bid

private theorem empty_amount : (BuilderPendingPayment.empty).withdrawal.amount = 0 := rfl

private theorem payment_mem (h : Owes Q s g) :
    ∀ p ∈ (s.builderPendingPayments g).elements.toList, p.withdrawal.amount ≠ 0 →
      Q p.withdrawal := by
  intro p mem z
  obtain ⟨k, inside, rfl⟩ := List.getElem_of_mem mem
  have := h.payments k
  simp only [Vector.length_toList] at inside
  simp only [paymentAt, Vector.getElem?_eq_getElem inside, Option.getD_some] at this
  simpa using this (by simpa using z)

private theorem Owes.settle (h : Owes Q s g) (ok : settleParentPayment s g = .ok t) :
    Owes Q t g := by
  have pay : ∀ k, (paymentAt t g k).withdrawal.amount ≠ 0 → Q (paymentAt t g k).withdrawal := by
    intro k
    rcases paymentAt_settleParentPayment ok k with e | e <;> rw [e]
    · exact h.payments k
    · exact fun z => absurd empty_amount z
  have b : t.latestExecutionPayloadBid = s.latestExecutionPayloadBid := by
    rw [settleParentPayment_eq ok]
  refine ⟨?_, pay, by rw [b]; exact h.bid⟩
  unfold settleParentPayment at ok
  cases look : parentPaymentPosition s with
  | some position =>
    simp only [look] at ok
    obtain ⟨inside, -, queue⟩ := settleBuilderPayment_spec (liftAccessor_ok.mp ok)
    intro w mem z
    rw [queue, List.mem_append] at mem
    rcases mem with mem | mem
    · exact h.queue w mem z
    · dsimp only at mem
      split at mem
      · obtain rfl := List.mem_singleton.mp mem
        exact payment_mem h _ (Vector.mem_toList_iff.mpr (Vector.getElem_mem _)) z
      · simp at mem
  | none =>
    simp only [look] at ok
    split at ok <;> cases ok
    · intro w mem z
      simp only [Array.toList_push, List.mem_append, List.mem_singleton] at mem
      rcases mem with mem | rfl
      · exact h.queue w mem z
      · exact h.bid z
    · exact h.queue

private theorem Owes.parent {body : BeaconBlockBody preset fork} (h : Owes Q s g)
    (ok : processParentExecutionPayload config checks s g body = .ok t) : Owes Q t g := by
  rcases processParentExecutionPayload_ok ok with ⟨-, -, rfl⟩ |
    ⟨_, _, _, _, consolidated, deposited, exited, _, settledOk, depositsOk,
      withdrawalsOk, consolidationsOk, buildersOk, exitsOk, -, rfl⟩
  · exact h
  have one := (h.settle settledOk).frame
    (builderFrame_validatorRequests depositsOk withdrawalsOk consolidationsOk)
  obtain ⟨-, p, w, b⟩ := builderRequests_paymentFields buildersOk exitsOk
  have two := one.of_eq p w b
  exact two.of_eq rfl rfl rfl

private theorem Owes.withdraw {capella : .shapella ≤ fork}
    {payload : Until .glamsterdam fork (ExecutionPayload preset fork)} (h : Owes Q s g)
    (ok : processWithdrawals s capella payload = .ok t) : Owes Q t g := by
  have b := (payloadInputs_processWithdrawals ok).latestExecutionPayloadBid
  have wo := ok
  unfold processWithdrawals at wo
  rw [dite_eq_left g] at wo
  split at wo
  · obtain ⟨e, -, ap⟩ := bind_ok_iff.mp wo
    obtain ⟨p, q⟩ := applyExpectedWithdrawals_builderQueues g (liftAccessor_ok.mp ap)
    refine ⟨fun w mem => ?_, by unfold paymentAt; rw [p]; exact h.payments, by rw [b]; exact h.bid⟩
    rw [q] at mem
    exact h.queue w (List.mem_of_mem_drop mem)
  · cases wo
    exact h

/-- A bid with a value passed the check of its signature. -/
private theorem signed {b : SignedExecutionPayloadBid preset fork}
    (ok : processExecutionPayloadBid config checks s g b = .ok t) (cost : b.message.value ≠ 0) :
    verifyExecutionPayloadBidSignature config checks s g b = .ok true := by
  obtain ⟨ck, -⟩ := processExecutionPayloadBid_ok ok
  have h := (checkExecutionPayloadBid_ok_iff.mp ck).1
  unfold checkBidBuilder at h
  by_cases self : b.message.builderIndex = BUILDER_INDEX_SELF_BUILD
  · simp only [self, ite_true, ensure_ok_iff] at h
    exact absurd h.1 cost
  · simp only [self, ite_false, bind_ok_iff, ensure_ok_iff] at h
    clear ck cost ok
    grind

private theorem Owes.record {b : SignedExecutionPayloadBid preset fork} (h : Owes Q s g)
    (ok : processExecutionPayloadBid config checks s g b = .ok t)
    (own : b.message.value ≠ 0 → Q (due b.message)) : Owes Q t g := by
  obtain ⟨-, recorded, recordOk, rfl⟩ := processExecutionPayloadBid_ok ok
  by_cases paid : 0 < b.message.value
  · obtain ⟨p, k, -, -, rfl⟩ := recordBidPayment_of_pos paid recordOk
    refine ⟨h.queue, fun n => ?_, own⟩
    rw [paymentAt_set (state := s) (k := k) (inside := k.isLt)
      (entry := bidPayment b.message p) rfl]
    split
    · exact own
    · exact h.payments n
  · simp only [recordBidPayment, paid, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at recordOk
    subst recordOk
    exact ⟨h.queue, h.payments, own⟩

private theorem Owes.operate {body : BeaconBlockBody preset fork} {parentSlot : Slot}
    (h : Owes Q s g)
    (ok : processOperations config checks s body parentSlot = .ok t) : Owes Q t g := by
  refine processOperations_of_steps (gloas := g) (fun a b => Owes Q a g → Owes Q b g)
    (fun one two => two ∘ one) (fun f h => h.frame f) (fun slashed h => ?_)
    (fun _ _ weighed h => ?_) ok h
  · refine ⟨?_, fun k => ?_, ?_⟩
    · obtain ⟨_, _, f, rfl⟩ := slashValidator_eq_cancelProposerPayments (gloas := g) slashed
      exact (h.frame f).queue
    · rcases paymentAt_slashValidator (gloas := g) slashed k with e | e <;> rw [e]
      · exact h.payments k
      · exact fun z => absurd empty_amount z
    · obtain ⟨_, _, f, rfl⟩ := slashValidator_eq_cancelProposerPayments (gloas := g) slashed
      exact (h.frame f).bid
  · refine ⟨?_, fun k => ?_, ?_⟩
    · rw [recordPaymentWeight_eq weighed]; exact h.queue
    · rw [paymentAt_recordPaymentWeight_withdrawal weighed]; exact h.payments k
    · rw [recordPaymentWeight_eq weighed]; exact h.bid

/-- One slot at one fork. -/
private theorem Owes.slot (h : Owes Q s g) (ok : advanceSlot config checks s = .ok t) :
    Owes Q t g := by
  obtain ⟨next, cached, -, -, cachedFrame,
    ⟨-, rfl⟩ | ⟨-, pending, paid, -, before, paidOk, tail⟩⟩ :=
    advanceSlot_builderSplit (gloas := g) ok
  · exact (h.frame cachedFrame).of_eq rfl rfl rfl
  have k := (h.frame cachedFrame).frame before
  refine Owes.frame (s := { paid with slot := next }) ?_ tail
  refine Owes.of_eq (s := paid) ?_ rfl rfl rfl
  obtain ⟨quorum, -, queue, shifted⟩ := processBuilderPendingPayments_spec paidOk
  refine ⟨fun w mem z => ?_, fun n => ?_, ?_⟩
  · rw [queue, List.mem_append] at mem
    rcases mem with mem | mem
    · exact k.queue w mem z
    · unfold releasedPayments at mem
      obtain ⟨p, mp, rfl⟩ := List.mem_map.mp mem
      exact payment_mem k p (List.mem_of_mem_take (List.mem_filter.mp mp).1) z
  · unfold paymentAt
    rw [shifted]
    by_cases inside : n < 2 * preset.SLOTS_PER_EPOCH.toNat
    · rw [Vector.getElem?_eq_getElem inside, Option.getD_some]
      by_cases early : n < preset.SLOTS_PER_EPOCH.toNat
      · have e := getElem_shiftPayments_early (pending.builderPendingPayments g) early
        change (shiftPayments _).elements[n] = _ at e
        rw [e]
        exact payment_mem k _ (Vector.mem_toList_iff.mpr (Vector.getElem_mem _))
      · have e := getElem_shiftPayments_late (pending.builderPendingPayments g)
          (Nat.le_of_not_lt early) inside
        change (shiftPayments _).elements[n] = _ at e
        rw [e]
        exact fun z => absurd empty_amount z
    · rw [Vector.getElem?_eq_none (Nat.le_of_not_lt inside)]
      exact fun z => absurd empty_amount z
  · rw [processBuilderPendingPayments_eq paidOk]
    exact k.bid

end

section
open EthLib EthLib.Base EthLib.Consensus Uint64
variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}
  {Q : BuilderPendingWithdrawal → Prop} {s t : BeaconState preset fork} {g : .glamsterdam ≤ fork}
  {engine : ExecutionEngine preset fork}

/-- The builders of the two states have the same addresses and keys. -/
private def Alike (g : .glamsterdam ≤ fork) (s t : BeaconState preset fork) : Prop :=
  (t.builders g).data.map (fun b => { b with balance := 0 }) =
    (s.builders g).data.map (fun b => { b with balance := 0 })

private theorem Alike.at (h : Alike g s t) {n : Nat} {b : Builder}
    (read : (t.builders g).data[n]? = some b) : ∃ b', (s.builders g).data[n]? = some b' ∧
      b'.executionAddress = b.executionAddress ∧ b'.pubkey = b.pubkey := by
  have same := congrArg (·[n]?) h
  simp only [Array.getElem?_map, read, Option.map_some] at same
  obtain ⟨b', readB, e⟩ := Option.map_eq_some_iff.mp same.symm
  exact ⟨b', readB, (congrArg Builder.executionAddress e :), (congrArg Builder.pubkey e :)⟩

/-- The check of a bid reads the keys of its builder and the signing domain only. -/
private theorem verify_congr {m : SignedExecutionPayloadBid preset fork} {b b' : Builder}
    -- State `s` holds builder `b` at the bid's index.
    (e : getBuilder s g m.message.builderIndex = .ok b)
    -- State `t` holds builder `b'` with the same pubkey at the bid's index.
    (e' : getBuilder t g m.message.builderIndex = .ok b') (h1 : b'.pubkey = b.pubkey)
    -- The slots and fork versions match.
    (sl : t.slot = s.slot) (fv : t.forkVersions = s.forkVersions)
    -- The genesis validators roots match.
    (gr : t.genesisValidatorsRoot = s.genesisValidatorsRoot) :
    -- Both states give the same bid signature verification result.
    verifyExecutionPayloadBidSignature config checks s g m =
      verifyExecutionPayloadBidSignature config checks t g m := by
  have d : getDomain config t DOMAIN_BEACON_BUILDER = getDomain config s DOMAIN_BEACON_BUILDER := by
    unfold getDomain getCurrentEpoch
    rw [sl, fv, gr]
  unfold verifyExecutionPayloadBidSignature builderSigningRoot
  rw [e, e', d]
  obtain ⟨_, _, _, _, _, _, _⟩ := b
  obtain ⟨_, _, _, _, _, _, _⟩ := b'
  cases h1
  rfl

/-- The operations of a block keep the latest bid. -/
private theorem operate_bid (g : .glamsterdam ≤ fork) {body : BeaconBlockBody preset fork}
    {parentSlot : Slot}
    (ok : processOperations config checks s body parentSlot = .ok t) :
    t.latestExecutionPayloadBid = s.latestExecutionPayloadBid := by
  refine processOperations_of_steps (gloas := g)
    (fun a b => b.latestExecutionPayloadBid = a.latestExecutionPayloadBid)
    (fun one two => two.trans one) (fun f => f.bid) (fun slashed => ?_)
    (fun _ _ weighed => ?_) ok
  · obtain ⟨_, _, f, rfl⟩ := slashValidator_eq_cancelProposerPayments (gloas := g) slashed
    exact f.bid
  · rw [recordPaymentWeight_eq weighed]

/-- A bid with a value names a builder with a balance. -/
private theorem funds {b : SignedExecutionPayloadBid preset fork}
    (ok : processExecutionPayloadBid config checks s g b = .ok t) (cost : b.message.value ≠ 0) :
    ∃ b2, (s.builders g).data[b.message.builderIndex.toNat]? = some b2 ∧ b2.balance ≠ 0 := by
  obtain ⟨ck, -⟩ := processExecutionPayloadBid_ok ok
  have h := (checkExecutionPayloadBid_ok_iff.mp ck).1
  unfold checkBidBuilder at h
  by_cases self : b.message.builderIndex = BUILDER_INDEX_SELF_BUILD
  · simp only [self, ite_true, ensure_ok_iff] at h
    exact absurd h.1 cost
  simp only [self, ite_false, bind_ok_iff, ensure_ok_iff, liftAccessor_ok] at h
  obtain ⟨_, -, _, -, _, -, _, -, c, covers, _, yes, -⟩ := h
  subst yes
  unfold canBuilderCoverBid at covers
  simp only [bind_ok_iff] at covers
  obtain ⟨b2, found, _, -, m, -, rest⟩ := covers
  refine ⟨b2, getBuilder_eq_ok_iff.mp found, fun none => ?_⟩
  split at rest
  · simp [pure, Except.pure] at rest
  · simp only [pure, Except.pure, Except.ok.injEq, decide_eq_true_eq] at rest
    rw [none] at rest
    apply cost
    rename_i low
    rw [none] at low
    have e : m = 0 := UInt64.le_antisymm (UInt64.not_lt.mp low) (UInt64.zero_le)
    rw [e] at rest
    exact UInt64.le_antisymm (by simpa using rest) UInt64.zero_le

/-- One block: the parent payload moves the registry, and the rest writes only balances.

What the state owes stays, but for the bid of the block, which passed the check. -/
private theorem block {b : BeaconBlock preset fork}
    -- The fork is Gloas or later.
    (g : .glamsterdam ≤ fork)
    -- Every nonzero owed withdrawal satisfies `Q` before the block.
    (h : Owes Q s g)
    -- Processing the block succeeds.
    (ok : processBlock config checks engine s b = .ok t) :
    -- There is an intermediate state `u` after the parent payload step,
    ∃ u, processParentExecutionPayload config checks s g b.body = .ok u ∧
      -- keeping `Owes Q`,
      Owes Q u g ∧
      -- keeping builder addresses and keys across the rest of the block,
      Alike g u t ∧
      -- extending `Owes` with the block's signed bid when nonzero,
      (∀ Q' : BuilderPendingWithdrawal → Prop, (∀ w, Q w → Q' w) →
        ((b.body.signedExecutionPayloadBid g).message.value ≠ 0 →
          verifyExecutionPayloadBidSignature config checks u g
            (b.body.signedExecutionPayloadBid g) = .ok true →
          Q' (due (b.body.signedExecutionPayloadBid g).message)) → Owes Q' t g) ∧
      -- and recording a nonzero latest bid only for a funded builder.
      ((t.latestExecutionPayloadBid g).value ≠ 0 → ∃ b2,
        (t.builders g).data[(t.latestExecutionPayloadBid g).builderIndex.toNat]? = some b2 ∧
          b2.balance ≠ 0) := by
  obtain ⟨u, v, w, x, y, z, _, uo, vo, wo, xo, yf, zo, tf, -, -⟩ := processBlock_gloas_steps g ok
  have hu := h.parent uo
  have hv : v.builders = u.builders := by obtain ⟨_, _, rfl⟩ := processBlockHeader_eq vo; rfl
  have paid := processWithdrawals_builders_balanceOnly (gloas := g) wo
  have wu : Alike g u w := by unfold Alike; rw [paid, hv]
  have tw : t.builders = w.builders := by
    rw [tf.builders, processOperations_builders g zo, yf.builders,
      processExecutionPayloadBid_builders g xo]
  refine ⟨u, uo, hu, by unfold Alike; rw [tw]; exact wu, fun Q' more own => ?_, ?_⟩
  rotate_left
  · have latest : t.latestExecutionPayloadBid = x.latestExecutionPayloadBid := by
      rw [tf.bid, operate_bid g zo, yf.bid]
    obtain ⟨_, recorded, -, rfl⟩ := processExecutionPayloadBid_ok xo
    rw [latest, tw]
    exact funds xo
  have ov : Owes Q v g := by
    obtain ⟨_, _, rfl⟩ := processBlockHeader_eq vo; exact hu.of_eq rfl rfl rfl
  refine (Owes.operate (Owes.frame (Owes.record ((ov.withdraw wo).mono more) xo fun cost =>
    own cost ?_) yf) zo).frame tf
  have sg := signed xo cost
  rw [← sg]
  have found : ∃ b2, getBuilder w g (b.body.signedExecutionPayloadBid g).message.builderIndex =
      .ok b2 := by
    unfold verifyExecutionPayloadBidSignature at sg
    obtain ⟨b2, e, -⟩ := bind_ok_iff.mp sg
    exact ⟨b2, liftAccessor_ok.mp e⟩
  obtain ⟨b2, e2⟩ := found
  obtain ⟨b1, e1, -, k⟩ := wu.at (getBuilder_eq_ok_iff.mp e2)
  have fr := (frame_processBlockHeader vo).trans (frame_processWithdrawals wo)
  exact verify_congr (getBuilder_eq_ok_iff.mpr e1) e2 k.symm fr.slot fr.forkVersions
    fr.genesisValidatorsRoot

private theorem sweepLoop {prior : Array Withdrawal} {epoch : Epoch} {count limit : Nat} :
    -- Every withdrawal emitted by the validator sweep loop names a validator index.
    ∀ (visits : Nat) (withdrawals : Array Withdrawal) (next : WithdrawalIndex)
      (index : ValidatorIndex) (processed : Nat) {result : WithdrawalsPart},
    (∀ withdrawal ∈ withdrawals.toList, withdrawal.validatorIndex.toNat < s.validators.data.size) →
    getValidatorsSweepWithdrawals.loop s prior epoch count limit visits withdrawals next index
      processed = .ok result →
    ∀ withdrawal ∈ result.withdrawals.toList,
      withdrawal.validatorIndex.toNat < s.validators.data.size
  | 0, _, _, _, _, _, inside, computed => by
    simp only [getValidatorsSweepWithdrawals.loop, pure, Except.pure, Except.ok.injEq] at computed
    subst computed
    exact inside
  | visits + 1, withdrawals, next, index, _, _, inside, computed => by
    simp only [getValidatorsSweepWithdrawals.loop] at computed
    split at computed
    · simp only [pure, Except.pure, Except.ok.injEq] at computed
      subst computed
      exact inside
    simp only [bind_ok_iff, liftAccessor_ok] at computed
    obtain ⟨validator, validatorOk, _, _, computed⟩ := computed
    have member : index.toNat < s.validators.data.size :=
      (Array.getElem?_eq_some_iff.mp (getValidator_eq_ok_iff.mp validatorOk)).1
    have append : ∀ {appended : Array Withdrawal} {following : WithdrawalIndex}
        {address : ExecutionAddress} {amount : Gwei},
        appendWithdrawal withdrawals next index address amount = .ok (appended, following) →
        ∀ withdrawal ∈ appended.toList,
          withdrawal.validatorIndex.toNat < s.validators.data.size := by
      intro appended following address amount appendedOk withdrawal listed
      simp only [appendWithdrawal, bind_ok_iff, pure, Except.pure, Except.ok.injEq,
        Prod.mk.injEq] at appendedOk
      obtain ⟨_, _, rfl, rfl⟩ := appendedOk
      simp only [Array.toList_push, List.mem_append, List.mem_singleton] at listed
      rcases listed with listed | rfl
      · exact inside _ listed
      · exact member
    split at computed
    · simp only [bind_ok_iff, liftAccessor_ok] at computed
      obtain ⟨⟨appended, following⟩, appendedOk, _, _, rest⟩ := computed
      exact sweepLoop visits _ _ _ _ (append appendedOk) rest
    · split at computed
      · simp only [bind_ok_iff, liftAccessor_ok] at computed
        obtain ⟨⟨appended, following⟩, appendedOk, _, _, rest⟩ := computed
        exact sweepLoop visits _ _ _ _ (append appendedOk) rest
      · simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq, exists_eq_left']
          at computed
        obtain ⟨_, _, rest⟩ := computed
        exact sweepLoop visits _ _ _ _ inside rest

private theorem sweepRegistry {capella : .shapella ≤ fork} {start : WithdrawalIndex}
    {prior : Array Withdrawal} {part : WithdrawalsPart}
    (ok : getValidatorsSweepWithdrawals s capella start prior = .ok part) :
    ∀ w ∈ part.withdrawals.toList, w.validatorIndex.toNat < s.validators.data.size := by
  unfold getValidatorsSweepWithdrawals at ok
  simp only [bind_ok_iff, ensure_ok_iff] at ok
  obtain ⟨_, _, loopOk⟩ := ok
  exact sweepLoop _ _ _ _ _ (fun _ absent => absurd absent (by simp)) loopOk

/-- Each expected withdrawal settles a queued amount, pays a builder, or names a validator. -/
private theorem expected {capella : .shapella ≤ fork} {e : ExpectedWithdrawals}
    -- Expected withdrawals succeed.
    (ok : getExpectedWithdrawals s capella = .ok e) {w : Withdrawal}
    -- `w` is one of the expected withdrawals.
    (mem : w ∈ e.withdrawals.toList) :
    -- Either `w` settles a queued builder pending withdrawal,
    (∃ p ∈ (s.builderPendingWithdrawals g).data.toList,
      w.validatorIndex = convertBuilderIndexToValidatorIndex p.builderIndex ∧
      w.address = p.feeRecipient ∧ w.amount = p.amount) ∨
    -- or `w` sweeps a builder to its execution address,
    (∃ i b, getBuilder s g i = .ok b ∧
      w.validatorIndex = convertBuilderIndexToValidatorIndex i ∧ w.address = b.executionAddress) ∨
    -- or `w` names a validator in the registry.
    w.validatorIndex.toNat < s.validators.data.size := by
  have electra : .pectra ≤ fork := Nat.le_trans (by decide) g
  obtain ⟨builders, partials, swept, sweep, _, _, _, _, _, _, _, _,
    whole, -, buildersOk, -, partialsOk, -, sweptOk, -, sweepOk⟩ := getExpectedWithdrawals_parts ok
  rw [whole] at mem
  simp only [Array.toList_append, List.mem_append] at mem
  rcases mem with ((mem | mem) | mem) | mem
  · exact .inl (getBuilderWithdrawals_pays (buildersOk g) w mem)
  · refine .inr (.inr ?_)
    obtain ⟨k, inside, rfl⟩ := Array.getElem_of_mem (Array.mem_toList_iff.mp mem)
    obtain ⟨_, -, _, _, -, same, found, -⟩ :=
      getPendingPartialWithdrawals_pays (partialsOk electra) k inside
    rw [same]
    exact (Array.getElem?_eq_some_iff.mp (getValidator_eq_ok_iff.mp found)).1
  · obtain ⟨i, b, named, found, pays⟩ :=
      getBuildersSweepWithdrawals_address (sweptOk g) w (Array.mem_toList_iff.mp mem)
    exact .inr (.inl ⟨i, b, found, named, pays⟩)
  · exact .inr (.inr (sweepRegistry sweepOk w mem))
end

section
open EthLib EthLib.Base EthLib.Consensus Uint64
variable {preset : Preset} {config : Config} {checks : SignatureChecks}
  {Q : BuilderPendingWithdrawal → Prop}

/-- One fork upgrade. -/
private def Up (config : Config) (checks : SignatureChecks)
    (a b : ForkedBeaconState preset) : Prop :=
  ∃ later : a.fork < b.fork, upgradeNext config checks a = .ok ⟨b, later⟩

/-- A pending deposit that the upgrades from `m` turn into a builder at the Gloas upgrade. -/
private def Onboarded (config : Config) (checks : SignatureChecks) (m : ForkedBeaconState preset)
    (d : PendingDeposit) : Prop :=
  ∃ p : BeaconState preset .fusaka, Relation.ReflTransGen (Up config checks) m ⟨.fusaka, p⟩ ∧
    d ∈ (p.pendingDeposits (by decide)).data.toList

/-- Every builder of `y` comes from the same position of `m`, or from a pending deposit. -/
private def Carried (config : Config) (checks : SignatureChecks)
    (m y : ForkedBeaconState preset) : Prop :=
  ∀ (g : .glamsterdam ≤ y.fork) (n : Nat) (b : Builder), (y.state.builders g).data[n]? = some b →
    (∃ (h : .glamsterdam ≤ m.fork) (old : Builder), (m.state.builders h).data[n]? = some old ∧
      b.executionAddress = old.executionAddress ∧ b.balance = old.balance ∧
      b.pubkey = old.pubkey) ∨
    (m.fork < .glamsterdam ∧ ∃ d k, Onboarded config checks m d ∧
      Pending config checks d b.executionAddress k ∧ b.pubkey = k)

private theorem gloas {pre : BeaconState preset .fusaka} {post : BeaconState preset .glamsterdam}
    (ok : upgradeToGloas config checks pre = .ok post) {n : Nat} {b : Builder}
    (read : (post.builders (by decide)).data[n]? = some b) :
    ∃ d ∈ (pre.pendingDeposits (by decide)).data.toList,
      Pending config checks d b.executionAddress b.pubkey := by
  unfold upgradeToGloas at ok
  simp only [bind_ok_iff, liftAccessor_ok] at ok
  obtain ⟨root, -, window, -, onboarded⟩ := ok
  unfold onboardBuildersFromPendingDeposits at onboarded
  obtain ⟨⟨folded, kept⟩, foldedOk, rest⟩ := bind_ok_iff.mp onboarded
  cases rest
  rw [← Array.foldlM_toList] at foldedOk
  have moved := Moves.onboards (N := fun a k => ∃ d ∈ (pre.pendingDeposits (by decide)).data.toList,
    Pending config checks d a k) foldedOk (fun d mem a k h => ⟨d, mem, h⟩)
  rcases moved.2 n b read with ⟨old, none, -⟩ | ⟨named, -⟩
  · simp [upgradeGloasFields] at none
  · exact named

private theorem fork_le {a b : ForkedBeaconState preset}
    (h : Relation.ReflTransGen (Up config checks) a b) : a.fork ≤ b.fork := by
  induction h with
  | refl => exact Nat.le_refl _
  | tail _ s ih => exact Nat.le_trans ih (Nat.le_of_lt s.1)

/-- The upgrades of a slot. -/
private theorem upgrades {m y : ForkedBeaconState preset}
    (ok : processUpgrades config checks m = .ok y)
    (owes : ∀ h : .glamsterdam ≤ m.fork, Owes Q m.state h) :
    Carried config checks m y ∧ ∀ h : .glamsterdam ≤ y.fork, Owes Q y.state h := by
  refine (processUpgrades_induction (config := config) (checks := checks) (property := fun z =>
    Relation.ReflTransGen (Up config checks) m z ∧ Carried config checks m z ∧
      ∀ h : .glamsterdam ≤ z.fork, Owes Q z.state h) (fun {u v} hyp nx => ?_)
    ⟨.refl, fun g n b read => .inl ⟨g, b, read, rfl, rfl, rfl⟩, owes⟩ ok).2
  obtain ⟨path, carried, owed⟩ := hyp
  have path' := path.tail ⟨v.property, nx⟩
  refine ⟨path', ?_⟩
  have le := fork_le path
  obtain ⟨f, u⟩ := u
  cases f <;>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq, throw,
      throwThe, MonadExceptOf.throw, reduceCtorEq] at nx
  case fusaka =>
    obtain ⟨w, wo, rfl⟩ := nx
    refine ⟨fun g n b read => ?_, fun _ => ?_⟩
    · obtain ⟨d, mem, named⟩ := gloas wo read
      exact .inr ⟨Nat.lt_of_le_of_lt le (by dsimp only; decide), d, _, ⟨u, path, mem⟩, named, rfl⟩
    · obtain ⟨p, q, v⟩ := upgradeToGloas_builderFields wo
      refine ⟨by simp [q], fun k z => ?_, fun z => absurd v z⟩
      rw [paymentAt_of_replicate p] at z
      exact absurd empty_amount z
  all_goals
    obtain ⟨w, wo, rfl⟩ := nx
    exact ⟨fun g => absurd g (by dsimp only; decide), fun g => absurd g (by dsimp only; decide)⟩

/-- One slot, with the upgrades at its end. -/
private theorem slot {x y : ForkedBeaconState preset}
    -- Advancing a slot and any scheduled upgrades succeeds.
    (ok : advanceSlotAcross config checks x = .ok y)
    -- Every nonzero owed withdrawal satisfies `Q` before the slot.
    (owes : ∀ h : .glamsterdam ≤ x.fork, Owes Q x.state h) :
    -- `Owes Q` is preserved after the slot and upgrades,
    (∀ h : .glamsterdam ≤ y.fork, Owes Q y.state h) ∧
    -- and every builder after the step either came from `x` unchanged or was onboarded at Gloas.
    ∃ m, advanceSlot config checks x.state = .ok m ∧
      ∀ (g : .glamsterdam ≤ y.fork) (n : Nat) (b : Builder),
        (y.state.builders g).data[n]? = some b →
        (∃ (h : .glamsterdam ≤ x.fork) (old : Builder), (x.state.builders h).data[n]? = some old ∧
          b.executionAddress = old.executionAddress ∧ b.balance = old.balance ∧
          b.pubkey = old.pubkey) ∨
        (x.fork < .glamsterdam ∧ ∃ d k, Onboarded config checks ⟨x.fork, m⟩ d ∧
          Pending config checks d b.executionAddress k ∧ b.pubkey = k) := by
  obtain ⟨m, mo, up⟩ := bind_ok_iff.mp ok
  obtain ⟨carried, owed⟩ := upgrades (Q := Q) up fun h => (owes h).slot mo
  refine ⟨owed, m, mo, fun g n b read => ?_⟩
  rcases carried g n b read with ⟨h, old, r, rest⟩ | rest
  · refine .inl ⟨h, old, ?_, rest⟩
    rw [← advanceSlot_builders h mo]; exact r
  · exact .inr rest
end

section
open EthLib EthLib.Base EthLib.Consensus Uint64
variable {preset : Preset} {config : Config} {checks : SignatureChecks}
  {g x y : ForkedBeaconState preset}

/-- The step `s` gave position `i` the address `a` and the key `k`, and no later step changed it. -/
private def Set (run : Run config checks g y) (i : BuilderIndex) (a : ExecutionAddress)
    (k : Cryptography.Bls.BLSPubkey) (f : Fork) {u v : ForkedBeaconState preset}
    (s : Step config checks u v) : Prop :=
  f ≤ y.fork ∧ ∃ (first : Run config checks g u) (rest : Run config checks v y),
    run = (first.snoc s).append rest ∧
    (∀ (h : .glamsterdam ≤ u.fork) (b : Builder), getBuilder u.state h i = .ok b → b.balance = 0) ∧
    ∀ z ∈ rest.states, ∃ (h : .glamsterdam ≤ z.fork) (b : Builder), getBuilder z.state h i = .ok b ∧
      b.executionAddress = a ∧ b.pubkey = k

/-- A deposit of the run named the address `a` of position `i`. -/
private def Home (run : Run config checks g y) (i : BuilderIndex) (a : ExecutionAddress) : Prop :=
  (∃ (f : Fork) (h : .glamsterdam ≤ f) (s t : BeaconState preset f)
      (engine : ExecutionEngine preset f) (signed : SignedBeaconBlock preset f)
      (current : upgradeDue config ⟨f, s⟩ = false)
      (ok : applySignedBlock config checks engine s signed true = .ok t),
    ∃ r ∈ ((signed.message.body.parentExecutionRequests h).builderDeposits h).data.toList,
      Set run i a (r.pubkey) f (.block engine signed current ok) ∧
      Request config checks r a (r.pubkey)) ∨
  ∃ (u v : ForkedBeaconState preset) (ok : advanceSlotAcross config checks u = .ok v)
      (m : BeaconState preset u.fork) (d : PendingDeposit),
    Set run i a d.pubkey .glamsterdam (.slot ok) ∧ advanceSlot config checks u.state = .ok m ∧
      Onboarded config checks ⟨u.fork, m⟩ d ∧ Pending config checks d a d.pubkey

/-- Coverage conditions up to `y`: positive quorum, two-slot epochs, and bounded registries. -/
private def Safe (y : ForkedBeaconState preset) : Prop :=
  preset.PaymentQuorumPositive ∧ 2 ≤ preset.SLOTS_PER_EPOCH.toNat ∧
    ∀ h : .glamsterdam ≤ y.fork, y.state.validators.data.size ≤ 2 ^ 40 ∧
      (y.state.builders h).data.size ≤ 2 ^ 40

/-- Position `i` of `z` holds a builder with the address of `p`, and its key until PQ. -/
private def Holds (_f : Fork) (p : Builder) (i : BuilderIndex)
    (z : ForkedBeaconState preset) : Prop :=
  ∃ (h : .glamsterdam ≤ z.fork) (b : Builder), getBuilder z.state h i = .ok b ∧
    b.executionAddress = p.executionAddress ∧ b.pubkey = p.pubkey

/-- Position `i` holds a builder with a balance. -/
private def Alive (z : ForkedBeaconState preset) (i : BuilderIndex) : Prop :=
  ∃ (h : .glamsterdam ≤ z.fork) (b : Builder), getBuilder z.state h i = .ok b ∧ b.balance ≠ 0

/-- A block of the run carries a bid, signed by its builder, that asks for the withdrawal `w`.

That builder holds its position from then on. -/
private def Bid (run : Run config checks g y) (w : BuilderPendingWithdrawal) : Prop :=
  ∃ (f : Fork) (h : .glamsterdam ≤ f) (s t : BeaconState preset f)
      (engine : ExecutionEngine preset f) (signed : SignedBeaconBlock preset f)
      (current : upgradeDue config ⟨f, s⟩ = false)
      (ok : applySignedBlock config checks engine s signed true = .ok t)
      (u : BeaconState preset f) (first : Run config checks g ⟨f, s⟩)
      (rest : Run config checks ⟨f, t⟩ y),
    run = (first.snoc (.block engine signed current ok)).append rest ∧ f ≤ y.fork ∧
      processParentExecutionPayload config checks s h signed.message.body = .ok u ∧
      verifyExecutionPayloadBidSignature config checks u h
        (signed.message.body.signedExecutionPayloadBid h) = .ok true ∧
      due (signed.message.body.signedExecutionPayloadBid h).message = w ∧
      (Safe y → ∃ payer, getBuilder u h w.builderIndex = .ok payer ∧
        ∀ z ∈ rest.states, Holds f payer w.builderIndex z)

private theorem Safe.back (step : Step config checks x y) (h : Safe y) : Safe x :=
  ⟨h.1, h.2.1, fun gx =>
    have gy := Nat.le_trans gx step.chainStep.fork_le
    ⟨Nat.le_trans step.chainStep.registryGrows (h.2.2 gy).1,
      Nat.le_trans (step.chainStep.buildersGrowAcross gx gy) (h.2.2 gy).2⟩⟩

/-- A run from before Gloas keeps the facts on the payments. -/
private theorem facts (early : g.fork < .glamsterdam) : ∀ {y : ForkedBeaconState preset}
    (_ : Run config checks g y), Safe y → ForkedPaymentFacts y
  | _, .nil, _ => fun h => absurd h (Nat.not_le_of_lt early)
  | _, .snoc run step, safe => (facts early run (safe.back step)).chainStep safe.1 safe.2.1
      step.chainStep (fun h => (safe.2.2 h).1) fun h => (safe.2.2 h).2

private theorem alive_of_owed (h : .glamsterdam ≤ x.fork) (f : ForkedPaymentFacts x)
    {i : BuilderIndex}
    (owed : pendingBuilderTotal x.state h i ≠ 0) : Alive x i := by
  have c := (f h).covered.covered i
  have pos : builderBalance x.state h i ≠ 0 := by omega
  unfold builderBalance at pos
  cases read : (x.state.builders h).data[i.toNat]? with
  | none => simp [read] at pos
  | some b =>
    simp only [read] at pos
    exact ⟨h, b, getBuilder_eq_ok_iff.mpr read, fun z => pos (by rw [z]; rfl)⟩

/-- What a state owes is owed by builders that have a balance. -/
private theorem Owes.alive {Q : BuilderPendingWithdrawal → Prop} {h : .glamsterdam ≤ x.fork}
    (o : Owes Q x.state h) (f : Safe x → ForkedPaymentFacts x)
    (live : (x.state.latestExecutionPayloadBid h).value ≠ 0 → Safe x →
      Alive x (x.state.latestExecutionPayloadBid h).builderIndex) :
    Owes (fun w => Q w ∧ (Safe x → Alive x w.builderIndex)) x.state h := by
  have pos : ∀ {n : Gwei}, n ≠ 0 → n.toNat ≠ 0 := fun z e => z (UInt64.toNat_inj.mp e)
  refine ⟨fun w mem z => ⟨o.queue w mem z, fun safe => alive_of_owed h (f safe) ?_⟩,
    fun k z => ⟨o.payments k z, fun safe => alive_of_owed h (f safe) ?_⟩,
    fun z => ⟨o.bid z, live z⟩⟩
  · have := amount_le_owedBy mem
    have := pos z
    unfold pendingBuilderTotal
    omega
  · have mem : (paymentAt x.state h k).withdrawal ∈
        (x.state.builderPendingPayments h).elements.toList.map (·.withdrawal) := by
      by_cases inside : k < 2 * preset.SLOTS_PER_EPOCH.toNat
      · unfold paymentAt
        rw [Vector.getElem?_eq_getElem inside, Option.getD_some]
        exact List.mem_map_of_mem (Vector.mem_toList_iff.mpr (Vector.getElem_mem _))
      · unfold paymentAt at z
        rw [Vector.getElem?_eq_none (Nat.le_of_not_lt inside)] at z
        exact absurd empty_amount z
    have := amount_le_owedBy mem
    have := pos z
    unfold pendingBuilderTotal
    omega

/-- One step keeps a builder that has a balance. -/
private theorem Holds.step {f : Fork} {p : Builder} {i : BuilderIndex} (h : Holds f p i x)
    (le : f ≤ x.fork) (a : Alive x i) (step : Step config checks x y) : Holds f p i y := by
  obtain ⟨gx, old, r, ad, k⟩ := h
  obtain ⟨_, old', r', rich⟩ := a
  cases r.symm.trans r'
  have up := step.chainStep.fork_le
  have gy := Nat.le_trans gx up
  have small := Nat.lt_of_lt_of_le
    (Array.getElem?_eq_some_iff.mp (getBuilder_eq_ok_iff.mp r)).1
    (step.chainStep.buildersGrowAcross gx gy)
  have readB := Array.getElem?_eq_getElem small
  generalize (y.state.builders gy).data[i.toNat] = b at readB
  suffices s : b.executionAddress = old.executionAddress ∧
      b.pubkey = old.pubkey from
    ⟨gy, b, getBuilder_eq_ok_iff.mpr readB, s.1.trans ad, s.2.trans k⟩
  have ro := getBuilder_eq_ok_iff.mp r
  cases step with
  | slot ok =>
    obtain ⟨-, m, -, from_⟩ := slot (Q := fun _ => True) ok
      fun _ => ⟨fun _ _ _ => trivial, fun _ _ => trivial, fun _ => trivial⟩
    rcases from_ gy _ b readB with ⟨_, o, q, e, -, k⟩ | ⟨lt, -⟩
    · cases ro.symm.trans q
      exact ⟨e, k⟩
    · exact absurd gx (Nat.not_le_of_lt lt)
  | block engine signed due ok =>
    obtain ⟨blockRun, same⟩ := applySignedBlock_steps ok
    have processed := blockRun.processedOk
    change _ = Except.ok blockRun.result at processed
    rw [← same] at processed
    obtain ⟨u, uo, -, alike, -⟩ := block (Q := fun _ => True) gx
      ⟨fun _ _ _ => trivial, fun _ _ => trivial, fun _ => trivial⟩ processed
    obtain ⟨b', readU, e, k⟩ := alike.at readB
    rcases (parent uo).2 _ b' readU with ⟨o, q, kept⟩ | ⟨-, spent⟩
    · cases ro.symm.trans q
      exact ⟨e.symm.trans kept.1, k.symm.trans kept.2.1⟩
    · exact absurd (spent _ ro) rich

private theorem Set.extend {run : Run config checks g x} {i a k f} {u v : ForkedBeaconState preset}
    {s : Step config checks u v} (h : Set run i a k f s) (step : Step config checks x y)
    {gy : .glamsterdam ≤ y.fork} {b : Builder} (found : getBuilder y.state gy i = .ok b)
    {gx : .glamsterdam ≤ x.fork} {old : Builder} (before : getBuilder x.state gx i = .ok old)
    (same : b.executionAddress = old.executionAddress)
    (key : b.pubkey = old.pubkey) : Set (run.snoc step) i a k f s := by
  obtain ⟨le, first, rest, rfl, spent, held⟩ := h
  have up := step.chainStep.fork_le
  refine ⟨Nat.le_trans le up, first, rest.snoc step, rfl, spent, fun z mem => ?_⟩
  rcases List.mem_append.mp mem with mem | mem
  · exact held z mem
  obtain rfl := List.mem_singleton.mp mem
  have last : x ∈ rest.states := by cases rest <;> simp [Run.states]
  obtain ⟨_, old', e, ad, ke⟩ := held x last
  cases before.symm.trans e
  exact ⟨gy, b, found, same.trans ad, key.trans ke⟩

private theorem Home.extend {run : Run config checks g x} {i a} (h : Home run i a)
    (step : Step config checks x y)
    {gy : .glamsterdam ≤ y.fork} {b : Builder} (found : getBuilder y.state gy i = .ok b)
    {gx : .glamsterdam ≤ x.fork} {old : Builder} (before : getBuilder x.state gx i = .ok old)
    (same : b.executionAddress = old.executionAddress)
    (key : b.pubkey = old.pubkey) : Home (run.snoc step) i a := by
  rcases h with ⟨f, h, s, t, e, sg, c, ok, r, mem, set, q⟩ | ⟨u, v, ok, m, d, set, q⟩
  · exact .inl ⟨f, h, s, t, e, sg, c, ok, r, mem, set.extend step found before same key, q⟩
  · exact .inr ⟨u, v, ok, m, d, set.extend step found before same key, q⟩

private theorem Set.new {run : Run config checks g x} {i a k f} (step : Step config checks x y)
    (le : f ≤ y.fork) {gy : .glamsterdam ≤ y.fork} {b : Builder}
    (found : getBuilder y.state gy i = .ok b) (same : b.executionAddress = a)
    (key : b.pubkey = k)
    (spent : ∀ (h : .glamsterdam ≤ x.fork) (b : Builder), getBuilder x.state h i = .ok b →
      b.balance = 0) : Set (run.snoc step) i a k f step := by
  refine ⟨le, run, .nil, rfl, spent, fun z mem => ?_⟩
  obtain rfl := List.mem_singleton.mp mem
  exact ⟨gy, b, found, same, key⟩

private theorem Bid.extend {run : Run config checks g x} (step : Step config checks x y)
    (w : BuilderPendingWithdrawal) (h : Bid run w ∧ (Safe x → Alive x w.builderIndex)) :
    Bid (run.snoc step) w := by
  obtain ⟨⟨f, h, s, t, e, sg, c, ok, u, first, rest, rfl, le, uo, sig, same, stay⟩, alive⟩ := h
  refine ⟨f, h, s, t, e, sg, c, ok, u, first, rest.snoc step, rfl,
    Nat.le_trans le step.chainStep.fork_le, uo, sig, same, fun safe => ?_⟩
  obtain ⟨payer, found, held⟩ := stay (safe.back step)
  refine ⟨payer, found, fun z mem => ?_⟩
  rcases List.mem_append.mp mem with mem | mem
  · exact held z mem
  obtain rfl := List.mem_singleton.mp mem
  have last : x ∈ rest.states := by cases rest <;> simp [Run.states]
  exact (held x last).step le (alive (safe.back step)) step

/-- What a run keeps: each builder has a home, and each amount owed has a signed bid. -/
private theorem walk (early : g.fork < .glamsterdam) : ∀ {y : ForkedBeaconState preset}
    (run : Run config checks g y),
    (∀ h : .glamsterdam ≤ y.fork,
      Owes (fun w => Bid run w ∧ (Safe y → Alive y w.builderIndex)) y.state h) ∧
    ∀ (h : .glamsterdam ≤ y.fork) (i : BuilderIndex) (b : Builder),
      getBuilder y.state h i = .ok b → Home run i b.executionAddress
  | _, .nil => ⟨fun h => absurd h (Nat.not_le_of_lt early),
      fun h => absurd h (Nat.not_le_of_lt early)⟩
  | _, .snoc run step => by
    obtain ⟨owes, homes⟩ := walk early run
    cases step with
    | slot ok =>
      obtain ⟨owed, m, mo, from_⟩ := slot ok owes
      refine ⟨fun h => ((owed h).mono (Bid.extend _)).alive
          (facts early (run.snoc (.slot ok))) fun z safe => ?_,
        fun h i b found => ?_⟩
      · obtain ⟨gx, old, r, rich⟩ := ((owed h).bid z).2 (safe.back (.slot ok))
        have readX := getBuilder_eq_ok_iff.mp r
        have small := Nat.lt_of_lt_of_le (Array.getElem?_eq_some_iff.mp readX).1
          ((Step.slot (config := config) (checks := checks) ok).chainStep.buildersGrowAcross gx h)
        have readY := Array.getElem?_eq_getElem small
        rcases from_ h _ _ readY with ⟨_, o, q, -, v, -⟩ | ⟨lt, -⟩
        · cases readX.symm.trans q
          exact ⟨h, _, getBuilder_eq_ok_iff.mpr readY, by rw [v]; exact rich⟩
        · exact absurd gx (Nat.not_le_of_lt lt)
      rcases from_ h i.toNat b (getBuilder_eq_ok_iff.mp found) with
        ⟨hx, old, r, a, -, k⟩ | ⟨lt, d, k, onb, named, key⟩
      · have r := getBuilder_eq_ok_iff.mpr r
        rw [a]
        exact (homes hx i old r).extend _ found r a k
      · obtain rfl : k = d.pubkey := named.2.2.1
        exact .inr ⟨_, _, ok, m, d, Set.new _ h found rfl key
          (fun h => absurd h (Nat.not_le_of_lt lt)), mo, onb, named⟩
    | @block f s t engine signed due ok =>
      obtain ⟨blockRun, same⟩ := applySignedBlock_steps ok
      have processed := blockRun.processedOk
      change _ = Except.ok blockRun.result at processed
      rw [← same] at processed
      refine ⟨fun h => ?_, fun h i b found => ?_⟩
      · obtain ⟨u, uo, -, alike, after, live⟩ := block h (owes h) processed
        refine Owes.alive (after _ (Bid.extend _) fun _ sg => ?_)
          (facts early (run.snoc (.block engine signed due ok))) fun z _ => ?_
        · refine ⟨f, h, s, t, engine, signed, due, ok, u, run, .nil, rfl, Nat.le_refl _, uo, sg,
            rfl, fun _ => ?_⟩
          have sg' := sg
          unfold verifyExecutionPayloadBidSignature at sg'
          obtain ⟨b2, e, -⟩ := bind_ok_iff.mp sg'
          have found := liftAccessor_ok.mp e
          refine ⟨b2, found, fun z mem => ?_⟩
          obtain rfl := List.mem_singleton.mp mem
          have flip : Alike h t u := alike.symm
          obtain ⟨b3, r3, a3, k3⟩ := flip.at (getBuilder_eq_ok_iff.mp found)
          exact ⟨h, b3, getBuilder_eq_ok_iff.mpr r3, a3, k3⟩
        · obtain ⟨b2, r2, rich⟩ := live z
          exact ⟨h, b2, getBuilder_eq_ok_iff.mpr r2, rich⟩
      · obtain ⟨u, uo, -, alike, -⟩ := block h (owes h) processed
        obtain ⟨b', readB, a, k⟩ := alike.at (getBuilder_eq_ok_iff.mp found)
        rcases (parent uo).2 _ b' readB with ⟨old, r, kept⟩ | ⟨⟨r, mem, named⟩, spent⟩
        · have r := getBuilder_eq_ok_iff.mpr r
          have a' := a.symm.trans kept.1
          rw [a']
          exact (homes h i old r).extend _ found r a' (k.symm.trans kept.2.1)
        · have e := named.2.2.1
          rw [a, e] at named
          exact .inl ⟨f, h, s, t, engine, signed, due, ok, r, mem,
            Set.new _ (Nat.le_refl _) found rfl (k.symm.trans e)
            (fun _ o read => spent o (getBuilder_eq_ok_iff.mp read)), named⟩

/-- The withdrawals that a step charges under an index that names no validator. -/
private theorem chargedWithdrawals_block {fork : Fork} {engine : ExecutionEngine preset fork}
    {state after : BeaconState preset fork}
    {signed : SignedBeaconBlock preset fork}
    -- No upgrade is due at `state`.
    {due : upgradeDue config ⟨fork, state⟩ = false}
    -- Applying the signed block succeeds.
    {ok : applySignedBlock config checks engine state signed true = .ok after}
    -- The fork is Capella or later.
    (capella : .shapella ≤ fork)
    -- The pre-operations run of the block.
    (input : StateBeforeOperationsRun config checks engine state signed.message) :
    -- Either Gloas sees an empty parent and charges no withdrawals,
    (∃ gloas : .glamsterdam ≤ fork, isParentBlockFull input.headed gloas = false ∧
        (Step.block (config := config) (checks := checks) engine signed due ok
          ).chargedWithdrawals = []) ∨
      -- or the charged withdrawals equal the expected withdrawals of the headed state.
      ∃ expected : ExpectedWithdrawals,
        -- Expected withdrawals succeed on the headed state.
        getExpectedWithdrawals input.headed capella = .ok expected ∧
        -- The block charges those withdrawals.
        (Step.block (config := config) (checks := checks) engine signed due ok
          ).chargedWithdrawals = expected.withdrawals.toList := by
  obtain ⟨blockRun, rfl⟩ := applySignedBlock_steps ok
  by_cases gloas : .glamsterdam ≤ fork
  · obtain ⟨parented, headed, withdrawn, payload, parentOk, headerOk, withdrawalsOk, -, -,
        recorded⟩ := payloadExpectedWithdrawals_processBlock gloas blockRun.processedOk
    obtain rfl := Except.ok.inj ((input.parentedOk gloas).symm.trans parentOk)
    obtain rfl := Except.ok.inj (input.headedOk.symm.trans headerOk)
    have fullIff := isParentBlockFull_iff_of_processBlock (gloas := gloas) blockRun.processedOk
      parentOk headerOk
    by_cases full : isParentBlockFull input.headed gloas = true
    · obtain ⟨expected, found, -, recW⟩ := processWithdrawals_recorded gloas full withdrawalsOk
      refine .inr ⟨expected, found, ?_⟩
      simp only [Step.chargedWithdrawals, capella, gloas, ↓reduceDIte, fullIff.mp full, ↓reduceIte]
      have recEq :
          (blockRun.result.payloadExpectedWithdrawals gloas).data = expected.withdrawals := by
        change (blockRun.processed.payloadExpectedWithdrawals gloas).data = expected.withdrawals
        rw [recorded, recW]
      rw [recEq]
    · refine .inl ⟨gloas, Bool.eq_false_iff.mpr full, ?_⟩
      simp only [Step.chargedWithdrawals, capella, gloas, ↓reduceDIte,
        show ¬((signed.message.body.signedExecutionPayloadBid gloas).message.parentBlockHash =
          (state.latestExecutionPayloadBid gloas).blockHash) from fun h => full (fullIff.mpr h),
        ↓reduceIte]
  · have lt := Nat.lt_of_not_le gloas
    obtain ⟨exec, -⟩ :=
      processBlockExecution_ok (input.executedOk (Nat.le_trans (by decide) capella))
    obtain ⟨expected, found, same, -⟩ := processWithdrawals_expected lt (exec.withdrawnOk capella)
    refine .inr ⟨expected, found, ?_⟩
    simp only [Step.chargedWithdrawals, capella, gloas, ↓reduceDIte]
    exact congrArg Array.toList same

private theorem money
    -- The run starts before Gloas.
    (early : g.fork < .glamsterdam)
    -- The run reaches `x` from `g`.
    (run : Run config checks g x)
    -- One step from `x` to `y`.
    (step : Step config checks x y)
    -- The final state is at Gloas or later.
    (gloas : .glamsterdam ≤ y.fork) {w : Withdrawal}
    -- `w` is a charged withdrawal of `step`.
    (mem : w ∈ step.chargedWithdrawals)
    -- `w` lies outside the validator registry.
    (none : y.state.validators.data.size ≤ w.validatorIndex.toNat)
    -- `w` has nonzero amount.
    (paid : w.amount ≠ 0) :
    -- `w` names a builder index and pays either its deposit-named address or an earlier signed bid.
    ∃ i, w.validatorIndex = convertBuilderIndexToValidatorIndex i ∧
      (Home (run.snoc step) i w.address ∨
        Bid run ⟨w.address, w.amount, i⟩ ∧ (Safe x → Alive x i)) := by
  have homes := (walk early (run.snoc step)).2 gloas
  have owes := (walk early run).1
  cases step with
  | slot ok => simp [Step.chargedWithdrawals] at mem
  | @block f s t engine signed due ok =>
    have g' : .glamsterdam ≤ f := gloas
    obtain ⟨blockRun, same⟩ := applySignedBlock_steps ok
    have processed := blockRun.processedOk
    change _ = Except.ok blockRun.result at processed
    rw [← same] at processed
    obtain ⟨u, uo, hu, alike, -⟩ := block g' (owes g') processed
    obtain ⟨r, -⟩ := processBlock_ok processed
    have pu : r.input.parented = u := Except.ok.inj ((r.input.parentedOk g').symm.trans uo)
    have head := r.input.headedOk
    rw [pu] at head
    obtain ⟨_, _, he⟩ := processBlockHeader_eq head
    rcases chargedWithdrawals_block (due := due) (ok := ok)
      (Nat.le_trans (by decide) g') r.input with ⟨_, -, e⟩ | ⟨e, eo, el⟩
    · rw [e] at mem; simp at mem
    rw [el] at mem
    rcases expected (g := g') eo mem with ⟨p, mp, n, a, v⟩ | ⟨i, b, found, n, a⟩ | lt
    · refine ⟨_, n, .inr ?_⟩
      rw [he] at mp
      have := hu.queue p mp (by rw [← v]; exact paid)
      rw [a, v]
      exact this
    · refine ⟨i, n, .inl ?_⟩
      rw [he] at found
      have readB := getBuilder_eq_ok_iff.mp found
      have flip : Alike g' t u := alike.symm
      obtain ⟨b', readT, a', -⟩ := flip.at readB
      rw [a, ← a']
      exact homes i b' (getBuilder_eq_ok_iff.mpr readT)
    · exfalso
      obtain ⟨u', v', _, _, _, _, _, uo', vo', -, -, -, -, -, grow, -⟩ :=
        processBlock_gloas_steps g' processed
      cases uo.symm.trans uo'
      cases head.symm.trans vo'
      exact absurd (Nat.lt_of_lt_of_le lt grow) (Nat.not_lt_of_le none)
end

section
open EthLib EthLib.Base EthLib.Consensus Uint64
variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}

/-- What some withdrawals take under the index of builder `i`. -/
private def taken (i : BuilderIndex) (l : List Withdrawal) : Nat :=
  (l.map fun w => if w.validatorIndex = convertBuilderIndexToValidatorIndex i then w.amount.toNat
    else 0).sum

private theorem drain_list {g : .glamsterdam ≤ fork} (i : BuilderIndex) : ∀ {l : List Withdrawal}
    {s t : BeaconState preset fork}, l.foldlM applyWithdrawal s = .ok t →
    ∀ b, getBuilder s g i = .ok b → ∃ b', getBuilder t g i = .ok b' ∧
      b.balance.toNat ≤ b'.balance.toNat + taken i l
  | [], _, _, ok, b, found => by cases ok; exact ⟨b, found, Nat.le_add_right _ _⟩
  | w :: l, s, _, ok, b, found => by
    rw [List.foldlM_cons, bind_ok_iff] at ok
    obtain ⟨m, first, rest⟩ := ok
    have one : ∃ b', getBuilder m g i = .ok b' ∧ b.balance.toNat ≤ b'.balance.toNat +
        if w.validatorIndex = convertBuilderIndexToValidatorIndex i then w.amount.toNat else 0 := by
      unfold applyWithdrawal at first
      split at first
      · rename_i flagged
        obtain ⟨c, co, set⟩ := bind_ok_iff.mp first
        obtain ⟨inside, rfl⟩ := setBuilder_ok set
        by_cases q : convertValidatorIndexToBuilderIndex w.validatorIndex = i
        · subst q
          cases co.symm.trans found
          refine ⟨_, getBuilder_eq_ok_iff.mpr (Array.getElem?_set_self inside), ?_⟩
          rw [convertBuilderIndexToValidatorIndex_convertValidatorIndexToBuilderIndex flagged.2]
          simp only [toNat_saturatingSub, ite_true]
          omega
        · refine ⟨b, getBuilder_eq_ok_iff.mpr ?_, Nat.le_add_right _ _⟩
          simp only [BeaconState.putBuilder]
          rw [Array.getElem?_set_ne _ fun e => q (UInt64.toNat_inj.mp e)]
          exact getBuilder_eq_ok_iff.mp found
      · obtain ⟨_, set⟩ := decreaseBalance_ok first
        unfold BeaconState.setBalance at set
        split at set <;> cases set
        exact ⟨b, found, Nat.le_add_right _ _⟩
    obtain ⟨b1, f1, l1⟩ := one
    obtain ⟨b2, f2, l2⟩ := drain_list i rest b1 f1
    refine ⟨b2, f2, ?_⟩
    simp only [taken, List.map_cons, List.sum_cons] at l2 ⊢
    omega

/-- The withdrawals of a block lower a builder by no more than what they take under its index. -/
private theorem drain {g : .glamsterdam ≤ fork} {s t : BeaconState preset fork}
    {capella : .shapella ≤ fork}
    {payload : Until .glamsterdam fork (ExecutionPayload preset fork)}
    (ok : processWithdrawals s capella payload = .ok t) {i : BuilderIndex} {b : Builder}
    (found : getBuilder s g i = .ok b) : ∃ b', getBuilder t g i = .ok b' ∧
      ((isParentBlockFull s g = false ∧ b' = b) ∨ ∃ e, getExpectedWithdrawals s capella = .ok e ∧
        b.balance.toNat ≤ b'.balance.toNat + taken i e.withdrawals.toList) := by
  unfold processWithdrawals at ok
  rw [dite_eq_left g] at ok
  split at ok
  · obtain ⟨e, eo, ap⟩ := bind_ok_iff.mp ok
    obtain ⟨a, ao, -, bs⟩ := applyExpectedWithdrawals_balances (liftAccessor_ok.mp ap)
    unfold applyWithdrawals at ao
    rw [← Array.foldlM_toList] at ao
    obtain ⟨b', f, l⟩ := drain_list i ao b found
    refine ⟨b', ?_, .inr ⟨e, eo, l⟩⟩
    rw [getBuilder_eq_ok_iff] at f ⊢
    rw [bs]; exact f
  · rename_i empty
    cases ok
    exact ⟨b, found, .inl ⟨by simpa using empty, rfl⟩⟩

/-- A step lowers the balance at a position by no more than the withdrawals that it charges. -/
private theorem outflow {x y : ForkedBeaconState preset} (step : Step config checks x y)
    (h : .glamsterdam ≤ x.fork) (h' : .glamsterdam ≤ y.fork) {i : BuilderIndex} {old b : Builder}
    (before : getBuilder x.state h i = .ok old) (after : getBuilder y.state h' i = .ok b) :
    old.balance.toNat ≤ b.balance.toNat + taken i step.chargedWithdrawals := by
  cases step with
  | slot ok =>
    obtain ⟨-, m, -, from_⟩ := slot (Q := fun _ => True) ok
      fun _ => ⟨fun _ _ _ => trivial, fun _ _ => trivial, fun _ => trivial⟩
    rcases from_ h' _ b (getBuilder_eq_ok_iff.mp after) with ⟨_, old', r, -, v, -⟩ | ⟨lt, -⟩
    · cases (getBuilder_eq_ok_iff.mp before).symm.trans r
      rw [v]; exact Nat.le_add_right _ _
    · exact absurd h (Nat.not_le_of_lt lt)
  | @block f s t engine signed due ok =>
    obtain ⟨blockRun, same⟩ := applySignedBlock_steps ok
    have processed := blockRun.processedOk
    change _ = Except.ok blockRun.result at processed
    rw [← same] at processed
    obtain ⟨u, v, w, _, _, _, _, uo, vo, wo, xo, yf, zo, tf, -, -⟩ :=
      processBlock_gloas_steps h processed
    have tw : t.builders = w.builders := by
      rw [tf.builders, processOperations_builders h zo, yf.builders,
        processExecutionPayloadBid_builders h xo]
    obtain ⟨r, -⟩ := processBlock_ok processed
    have pu : r.input.parented = u := Except.ok.inj ((r.input.parentedOk h).symm.trans uo)
    have hv : r.input.headed = v := by
      have head := r.input.headedOk
      rw [pu] at head
      exact Except.ok.inj (head.symm.trans vo)
    have vu : v.builders = u.builders := by obtain ⟨_, _, rfl⟩ := processBlockHeader_eq vo; rfl
    have moved := parent uo
    have inside : i.toNat < (u.builders h).data.size := Nat.lt_of_lt_of_le
      (Array.getElem?_eq_some_iff.mp (getBuilder_eq_ok_iff.mp before)).1 moved.1
    have readU := Array.getElem?_eq_getElem inside
    have low : old.balance.toNat ≤ (u.builders h).data[i.toNat].balance.toNat := by
      rcases moved.2 _ _ readU with ⟨o, ro, k⟩ | ⟨-, spent⟩
      · cases (getBuilder_eq_ok_iff.mp before).symm.trans ro
        exact k.2.2
      · rw [spent old (getBuilder_eq_ok_iff.mp before)]; exact Nat.zero_le _
    have foundV : getBuilder v h i = .ok (u.builders h).data[i.toNat] := by
      rw [getBuilder_eq_ok_iff, vu]; exact readU
    obtain ⟨b', fw, how⟩ := drain (g := h) wo foundV
    have eb : b' = b := by
      rw [getBuilder_eq_ok_iff] at fw
      have after := getBuilder_eq_ok_iff.mp after
      change (t.builders h).data[i.toNat]? = some b at after
      rw [tw, fw] at after
      exact Option.some.inj after
    subst eb
    rcases how with ⟨-, rfl⟩ | ⟨e, eo, l⟩
    · exact Nat.le_trans low (Nat.le_add_right _ _)
    rcases chargedWithdrawals_block (due := due) (ok := ok)
      (Nat.le_trans (by decide) h) r.input with ⟨_, empty, -⟩ | ⟨e', eo', el⟩
    · -- An empty parent: the withdrawal step changes nothing.
      rw [hv] at empty
      unfold processWithdrawals at wo
      rw [dite_eq_left h, empty] at wo
      cases wo
      cases foundV.symm.trans fw
      exact Nat.le_trans low (Nat.le_add_right _ _)
    · rw [hv] at eo'
      cases eo.symm.trans eo'
      rw [el]
      omega
end

section
open EthLib EthLib.Base EthLib.Consensus

/-- A step placed an address and key at an empty or zero-balance builder position for good. -/
def BuilderPlaced {preset : Preset} {config : Config} {checks : SignatureChecks}
    {g y : ForkedBeaconState preset} (run : Run config checks g y)
    (i : BuilderIndex) (address : ExecutionAddress) (key : Cryptography.Bls.BLSPubkey)
    {u v : ForkedBeaconState preset} (s : Step config checks u v) : Prop :=
  -- The run splits at step `s`.
  ∃ (first : Run config checks g u) (rest : Run config checks v y),
    run = (first.snoc s).append rest ∧
    -- Before `s`, any builder at `i` had balance zero.
    (∀ (h : .glamsterdam ≤ u.fork) (b : Builder),
      getBuilder u.state h i = .ok b → b.balance = 0) ∧
    -- Every state after `s` keeps a builder at `i` with `address` and `key`.
    ∀ z ∈ rest.states, ∃ (h : .glamsterdam ≤ z.fork) (b : Builder),
      getBuilder z.state h i = .ok b ∧ b.executionAddress = address ∧ b.pubkey = key

/-- A signed deposit request or Gloas-upgrade pending deposit named an address for a builder. -/
def BuilderNamed {preset : Preset} {config : Config} {checks : SignatureChecks}
    {g y : ForkedBeaconState preset} (run : Run config checks g y)
    (i : BuilderIndex) (address : ExecutionAddress) : Prop :=
  -- Either a block carries a signed builder deposit request placing `address` at `i`,
  (∃ (f : Fork) (h : .glamsterdam ≤ f) (s t : BeaconState preset f)
      (engine : ExecutionEngine preset f) (signed : SignedBeaconBlock preset f)
      (current : upgradeDue config ⟨f, s⟩ = false)
      (ok : applySignedBlock config checks engine s signed true = .ok t),
    ∃ r ∈ ((signed.message.body.parentExecutionRequests h).builderDeposits h).data.toList,
      BuilderPlaced run i address r.pubkey (.block engine signed current ok) ∧
      isBuilderWithdrawalCredential r.withdrawalCredentials = true ∧
      address = credentialAddress r.withdrawalCredentials ∧
      isValidBuilderDepositSignature config checks r = .ok true) ∨
  -- or the slot upgrading to Gloas onboarded a signed pending deposit placing `address` at `i`.
  ∃ (u v : ForkedBeaconState preset) (ok : advanceSlotAcross config checks u = .ok v)
      (m : BeaconState preset u.fork) (p : BeaconState preset .fusaka),
    ∃ d ∈ (p.pendingDeposits (by decide)).data.toList,
      BuilderPlaced run i address d.pubkey (.slot ok) ∧
      advanceSlot config checks u.state = .ok m ∧
      Relation.ReflTransGen (fun a b : ForkedBeaconState preset =>
        ∃ later : a.fork < b.fork, upgradeNext config checks a = .ok ⟨b, later⟩)
        ⟨u.fork, m⟩ ⟨.fusaka, p⟩ ∧
      isBuilderWithdrawalCredential d.withdrawalCredentials = true ∧
      address = credentialAddress d.withdrawalCredentials ∧
      isValidDepositSignature config checks d.pubkey d.withdrawalCredentials d.amount
        d.signature = .ok true

/-- Coverage conditions: positive quorum, at least two slots per epoch, and bounded registries. -/
def BuilderSafe {preset : Preset} (y : ForkedBeaconState preset) (gloas : .glamsterdam ≤ y.fork) :
    Prop :=
  preset.PaymentQuorumPositive ∧ 2 ≤ preset.SLOTS_PER_EPOCH.toNat ∧
    y.state.validators.data.size ≤ 2 ^ 40 ∧ (y.state.builders gloas).data.size ≤ 2 ^ 40

private theorem home_to_builderNamed {preset : Preset} {config : Config} {checks : SignatureChecks}
    {g y : ForkedBeaconState preset} {run : Run config checks g y}
    {i : BuilderIndex} {a : ExecutionAddress} (h : Home run i a) : BuilderNamed run i a := by
  rcases h with
    ⟨f, h, s, t, e, sg, c, ok, r, mem, ⟨-, set⟩, p, q, -, v⟩ |
    ⟨u, v, ok, m, d, ⟨-, set⟩, mo, ⟨p, path, mem⟩, c, q, -, sg⟩
  · exact .inl ⟨f, h, s, t, e, sg, c, ok, r, mem, set, p, q, v⟩
  · exact .inr ⟨u, v, ok, m, p, d, mem, set, mo, path, c, q, sg⟩

/-- Every builder present from Gloas got its execution address from a signed registering deposit. -/
theorem Run.builder_named_of_getBuilder {preset : Preset} {config : Config}
    {checks : SignatureChecks} {g y : ForkedBeaconState preset}
    -- The run starts before Gloas.
    (start : g.fork < .glamsterdam)
    -- The run reaches `y`.
    (run : Run config checks g y)
    -- The final state is at Gloas or later.
    (gloas : .glamsterdam ≤ y.fork)
    -- The builder position and entry at `y`.
    (i : BuilderIndex) (b : Builder)
    -- Position `i` holds builder `b` at `y`.
    (found : getBuilder y.state gloas i = .ok b) :
    -- A signed registering deposit of `run` named `b.executionAddress` for position `i`.
    BuilderNamed run i b.executionAddress :=
  home_to_builderNamed ((walk start run).2 gloas i b found)

/-- In every step, a builder's balance falls by at most the withdrawals charged under its index. -/
theorem Step.builder_balance_le_add_chargedWithdrawals {preset : Preset} {config : Config}
    {checks : SignatureChecks} {x y : ForkedBeaconState preset}
    -- One step from `x` to `y`.
    (step : Step config checks x y)
    -- Both states are at Gloas or later.
    (hx : .glamsterdam ≤ x.fork) (hy : .glamsterdam ≤ y.fork)
    -- The builder position and its entries before and after the step.
    (i : BuilderIndex) (old b : Builder)
    -- Position `i` held `old` before the step.
    (before : getBuilder x.state hx i = .ok old)
    -- Position `i` holds `b` after the step.
    (after : getBuilder y.state hy i = .ok b) :
    -- The balance falls by at most the withdrawals charged under builder index `i`.
    old.balance.toNat ≤ b.balance.toNat + (step.chargedWithdrawals.map fun w =>
      if w.validatorIndex = convertBuilderIndexToValidatorIndex i then w.amount.toNat
      else 0).sum :=
  outflow step hx hy before after

/-- Every nonzero builder withdrawal pays its deposit-named address or an earlier signed bid. -/
theorem Step.builder_withdrawal_origin {preset : Preset} {config : Config}
    {checks : SignatureChecks} {g x y : ForkedBeaconState preset}
    -- The run starts before Gloas.
    (start : g.fork < .glamsterdam)
    -- The run reaches `x` from `g`.
    (before : Run config checks g x)
    -- One step from `x` to `y`.
    (step : Step config checks x y)
    -- The final state is at Gloas or later.
    (gloas : .glamsterdam ≤ y.fork)
    -- A nonzero withdrawal charged by `step` above the validator registry.
    {w : Withdrawal} (mem : w ∈ step.chargedWithdrawals) (paid : w.amount ≠ 0)
    -- The withdrawal index lies outside the validator registry.
    (notValidator : y.state.validators.data.size ≤ w.validatorIndex.toNat) :
    -- The withdrawal names a builder position `i`,
    ∃ i, w.validatorIndex = convertBuilderIndexToValidatorIndex i ∧
      -- and pays either a deposit-named address for `i`,
      (BuilderNamed (before.snoc step) i w.address ∨
        -- or what a signed bid of an earlier block promised.
        ∃ (f : Fork) (h : .glamsterdam ≤ f) (s t : BeaconState preset f)
          (engine : ExecutionEngine preset f) (signed : SignedBeaconBlock preset f)
          (current : upgradeDue config ⟨f, s⟩ = false)
          (ok : applySignedBlock config checks engine s signed true = .ok t)
          (u : BeaconState preset f) (first : Run config checks g ⟨f, s⟩)
          (rest : Run config checks ⟨f, t⟩ x),
          before = (first.snoc (.block engine signed current ok)).append rest ∧
          processParentExecutionPayload config checks s h signed.message.body = .ok u ∧
          let bid := signed.message.body.signedExecutionPayloadBid h
          verifyExecutionPayloadBidSignature config checks u h bid = .ok true ∧
            bid.message.builderIndex = i ∧ bid.message.feeRecipient = w.address ∧
            bid.message.value = w.amount ∧
            -- Under the coverage conditions, the signing builder kept position `i` throughout.
            (BuilderSafe y gloas → ∃ payer : Builder, getBuilder u h i = .ok payer ∧
              ∀ z ∈ (rest.snoc step).states, ∃ (h : .glamsterdam ≤ z.fork) (b : Builder),
                getBuilder z.state h i = .ok b ∧
                  b.executionAddress = payer.executionAddress ∧ b.pubkey = payer.pubkey)) := by
  obtain ⟨i, e, how⟩ := money start before step gloas mem notValidator paid
  refine ⟨i, e, how.imp home_to_builderNamed ?_⟩
  rintro ⟨⟨f, h, s, t, en, sg, c, ok, u, first, rest, split, le, uo, sig, same, stay⟩, alive⟩
  refine ⟨f, h, s, t, en, sg, c, ok, u, first, rest, split, uo, sig,
    congrArg BuilderPendingWithdrawal.builderIndex same,
    congrArg BuilderPendingWithdrawal.feeRecipient same,
    congrArg BuilderPendingWithdrawal.amount same, fun us => ?_⟩
  have safe : Safe x := Safe.back step ⟨us.1, us.2.1, fun _ => us.2.2⟩
  obtain ⟨payer, found, held⟩ := stay safe
  refine ⟨payer, found, fun z mem => ?_⟩
  rcases List.mem_append.mp mem with mem | mem
  · exact held z mem
  obtain rfl := List.mem_singleton.mp mem
  have last : x ∈ rest.states := by cases rest <;> simp [Run.states]
  exact (held x last).step le (alive safe) step
end

end EthLib.Consensus

