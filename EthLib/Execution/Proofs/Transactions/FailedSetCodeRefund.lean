module

public import EthLib.Execution.Proofs.Rpc.Trace
public import EthLib.Execution.Proofs.Transactions.Failed
import EthLib.Execution.Proofs.Transactions.FirstFrameRel

/-!
# Authorization refund of a failed set-code transaction

Before Glamsterdam, final account writes determine a failed set-code transaction's refund.

This follows EIP-7702 steps 7 and 9 and pins the tracer, call refund, and final gas charge.
-/

set_option autoImplicit false

namespace EthLib.Execution.Transactions

open EthLib.Base EthLib.Execution.Evm EthLib.Execution.Rpc
open EthLib.Execution.State EthLib.Execution.State.TransactionState

@[expose] public section

/-- Uncapped EIP-7702 authorization refund recovered from a failed set-code transaction's writes. -/
def failedSetCodeRefund (block : BlockState) (sender : Address) (out : TransactionOutput) : Nat :=
  12500 * (out.state.accountWrites.keys.map fun a =>
    (out.state.getAccount a).nonce.toNat - ((getAccount (.ofBlock block) a).nonce.toNat +
      if a = sender ∨ accountExists (.ofBlock block) a = false then 1 else 0)).sum

end

-- The first acceptance for an absent account creates it without a refund.
private def remaining (last cur : TransactionState) (a : Address) : Nat :=
  (last.getAccount a).nonce.toNat - ((cur.getAccount a).nonce.toNat +
    if cur.accountExists a = false then 1 else 0)

private theorem accountExists_of_nonce_pos {s : TransactionState} {a : Address}
    (hp : 0 < (s.getAccount a).nonce.toNat) : s.accountExists a = true := by
  unfold getAccount at hp
  unfold accountExists
  cases h : s.getAccountOptional a with
  | none => simp [h, EMPTY_ACCOUNT] at hp
  | some => rfl

private theorem sum_map_change_one {w : List Address} {a : Address} (nd : w.Nodup) (ha : a ∈ w)
    (u v : Address → Nat) (d : Nat) (self : u a = v a + d)
    (other : ∀ b, b ≠ a → u b = v b) : (w.map u).sum = (w.map v).sum + d := by
  induction w with
  | nil => cases ha
  | cons b w ih =>
    obtain ⟨notin, nd⟩ := List.nodup_cons.mp nd
    rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons]
    rcases List.mem_cons.mp ha with rfl | ha
    · have same : w.map u = w.map v := List.map_congr_left fun x hx =>
        other x (fun e => notin (e ▸ hx))
      rw [same, self, Nat.add_right_comm]
    · rw [other b (fun e => notin (e.symm ▸ ha)), ih nd ha, Nat.add_assoc]

private theorem step_refund {f : Fork} (hf : f < .glamsterdam) {c : Nat}
    {d n : Delegations Nat} {auth : Authorization} {last : TransactionState}
    {w : List Address} (nd : w.Nodup)
    (cover : ∀ a, (d.state.getAccount a).nonce < (last.getAccount a).nonce → a ∈ w)
    (step : applyAuthorization f c d auth = .ok n) (le : NonceLe n.state last) :
    d.refund + 12500 * (w.map (remaining last d.state)).sum =
      n.refund + 12500 * (w.map (remaining last n.state)).sum := by
  -- A skip or refusal preserves both terms, even when it records a new access.
  rcases applyAuthorization_cases step with rfl | ⟨a, hscope, -, ⟨-, rfl⟩ |
    ⟨haccept, paid, state, refund, hp, hd, rfl⟩⟩
  · rfl
  · rfl
  obtain ⟨hs, -, hr⟩ := state_payAuthorization hp
  rw [hs] at hd
  obtain ⟨amount, bump, away⟩ := delegate_eq_ok hd
  have hnonce : (d.state.getAccount a).nonce = auth.nonce := nonce_of_authorityAccepts haccept
  have guard : auth.nonce ≠ State.MAX_NONCE :=
    UInt64.ne_of_lt (nonce_lt_of_authorizationInScope hscope)
  have inc : (state.getAccount a).nonce.toNat = (d.state.getAccount a).nonce.toNat + 1 := by
    rw [bump]
    simp only [getAccount_recordAccountRead, hnonce, State.nonce_add_one_toNat guard]
  have bound : (state.getAccount a).nonce.toNat ≤ (last.getAccount a).nonce.toNat :=
    UInt64.le_iff_toNat_le.mp (le a)
  have mem := cover a (UInt64.lt_iff_toNat_lt.mpr (by omega))
  have live : state.accountExists a = true := accountExists_of_nonce_pos (by omega)
  -- On the first write to an absent authority, the increment cancels the absence adjustment.
  have diff : remaining last d.state a = remaining last state a +
      (if d.state.accountExists a then 1 else 0) := by
    unfold remaining
    cases h : d.state.accountExists a <;> simp only [live, Bool.false_eq_true,
      Bool.true_eq_false, ↓reduceIte] <;> omega
  have same : ∀ b, b ≠ a → remaining last d.state b = remaining last state b := by
    intro b hn
    unfold remaining getAccount accountExists
    rw [away b hn]
    rfl
  have eq := sum_map_change_one nd mem _ _ _ diff same
  have price : refund = (if d.state.accountExists a then 12500 else 0) := by
    simp only [amount, hf, true_and]
    rfl
  change paid.refund = d.refund at hr
  change _ = paid.refund + refund + 12500 * (w.map (remaining last state)).sum
  rw [eq, hr, price, Nat.mul_add]
  split <;> omega

-- The same list covers every suffix because the nonces never decrease.
private theorem fold_refund {f : Fork} (hf : f < .glamsterdam) {c : Nat}
    {w : List Address} (nd : w.Nodup) {xs : List Authorization} {d last : Delegations Nat}
    (run : xs.foldlM (applyAuthorization f c) d = .ok last)
    (cover : ∀ a, (d.state.getAccount a).nonce < (last.state.getAccount a).nonce → a ∈ w) :
    last.refund = d.refund + 12500 * (w.map (remaining last.state d.state)).sum := by
  induction xs generalizing d with
  | nil =>
    cases run
    suffices ∀ l : List Address, (l.map (remaining last.state last.state)).sum = 0 by
      rw [this, Nat.mul_zero, Nat.add_zero]
    intro l
    induction l with
    | nil => rfl
    | cons a l ih =>
      rw [List.map_cons, List.sum_cons, ih, Nat.add_zero]
      exact Nat.sub_eq_zero_of_le (Nat.le_add_right _ _)
  | cons x xs ih =>
    obtain ⟨n, hn, tail⟩ := bind_ok_iff.mp run
    rw [step_refund hf nd cover hn (nonceLe_foldlM_applyAuthorization tail)]
    exact ih tail fun a ha =>
      cover a (UInt64.lt_of_le_of_lt (nonceLe_applyAuthorization hn a) ha)

private theorem recover_refund {f : Fork}
    -- The fork refunds authorizations for accounts that exist.
    (hf : f < .glamsterdam) {env : BlockEnvironment f}
    -- The purchase state, the output state, and the authorization list result.
    {B : BlockState} {sender : Address} {tx : Transaction} {b out : TransactionState}
    {c : Nat} {warm paid : Std.ExtTreeSet Address} {m : Nat} {xs : List Authorization}
    {last : Delegations Nat}
    -- The sender's nonce does not overflow when buying gas.
    (hguard : ((ofBlock B).getAccount sender).nonce ≠ State.MAX_NONCE)
    -- The sender buys gas against the block state.
    (hb : buyGas env (.ofBlock B) sender tx = .ok b)
    -- The authorizations run from that purchase state.
    (run : applyAuthorizations f c b warm m paid xs = .ok last)
    -- The output reads unwritten accounts from the same block.
    (block : out.blockState = B)
    -- Every nonce in the output matches the state after authorizations.
    (same : ∀ a, (out.getAccount a).nonce = (last.state.getAccount a).nonce) :
    -- Each increment beyond purchase or account creation earns 12,500 gas.
    last.refund = 12500 * (out.accountWrites.keys.map fun a =>
      (out.getAccount a).nonce.toNat - ((getAccount (.ofBlock B) a).nonce.toNat +
        if a = sender ∨ accountExists (.ofBlock B) a = false then 1 else 0)).sum := by
  have incNat :
      (b.getAccount sender).nonce.toNat = ((ofBlock B).getAccount sender).nonce.toNat + 1 := by
    rw [(buyGas_sender rfl hb).2.2]
    exact State.nonce_add_one_toNat hguard
  have away := sameOutside_buyGas hb
  have cover : ∀ a, (b.getAccount a).nonce < (last.state.getAccount a).nonce →
      a ∈ out.accountWrites.keys := by
    intro a ha
    apply Classical.byContradiction
    intro miss
    have no := Std.ExtTreeMap.getElem?_eq_none (mt Std.ExtTreeMap.mem_keys.mpr miss)
    have eq : out.getAccount a = getAccount (.ofBlock B) a := by
      simp only [getAccount, getAccountOptional, no, block, ofBlock, Std.ExtTreeMap.getElem?_empty]
    rw [← same, eq] at ha
    by_cases e : a = sender
    · subst a
      have := UInt64.lt_iff_toNat_lt.mp ha
      omega
    · rw [away.getAccount_eq (by simpa using e)] at ha
      exact UInt64.lt_irrefl _ ha
  unfold applyAuthorizations at run
  have eq := fold_refund hf Std.ExtTreeMap.nodup_keys run cover
  change last.refund = 0 + 12500 * (out.accountWrites.keys.map (remaining last.state b)).sum at eq
  rw [Nat.zero_add] at eq
  refine eq.trans (congrArg (fun l : List Nat => 12500 * l.sum) (List.map_congr_left ?_))
  intro a _
  unfold remaining
  rw [same]
  by_cases e : a = sender
  · subst a
    have live : b.accountExists sender = true := accountExists_of_nonce_pos (by omega)
    simp [live, incNat]
  · have hopt := (away a (by simpa using e)).1
    simp only [getAccount, accountExists, hopt, e, false_or]

-- Combine the one-fifth cap of EIP-3529 with the call data floor of EIP-7623.
private theorem net_gas {f : Fork} (hp : .pectra ≤ f) (s : Address) (tx : Transaction)
    (left R : Nat) :
    gasUsed f s tx left R = max (calldataFloor f s tx)
      (gasUsed f s tx left 0 - min (gasUsed f s tx left 0 / 5) R) := by
  have hl : .london ≤ f := Nat.le_trans (show Fork.london ≤ .pectra by decide) hp
  have q : maxRefundQuotient f = 5 := by
    cases f <;> simp_all [maxRefundQuotient]
  simp only [gasUsed, hp, ↓reduceIte, gasRefund_eq_min, q, Nat.min_zero, Nat.sub_zero]
  by_cases le : calldataFloor f s tx ≤ tx.gas.toNat - left
  · rw [Nat.max_eq_left le, Nat.max_comm]
  · have lt := Nat.le_of_not_ge le
    rw [Nat.max_eq_right lt, Nat.max_eq_right (Nat.le_trans (Nat.sub_le _ _) lt),
      Nat.max_eq_left (Nat.sub_le _ _)]

private theorem failed_call {f : Fork}
    -- A preparation error at this fork would abort the transaction.
    (hf : f < .glamsterdam) {c : Nat} {m : Message f}
    -- The initial state, call inputs, and output.
    {b : TransactionState} {sub : Substate} {paid : Std.ExtTreeSet Address}
    {xs : List Authorization} {call : CallOutput} {to : Address}
    -- The message calls an address rather than creating a contract.
    (ht : m.target = some to)
    -- Processing the message returns a call output.
    (hc : processMessageCall (Meter := Nat) c m b sub xs paid = .ok call)
    -- The call reports an error.
    (he : call.error.isSome = true) :
    -- The run reached a first frame after applying the authorizations.
    ∃ first : FirstFrame f Nat, ∃ done : Delegations Nat,
      -- Preparation produced this frame and applied the authorization list.
      prepareFirstFrame c m b sub xs paid = .ok first ∧
      applyAuthorizations f c b sub.accessedAddresses (GasMeter.start m.gas m.reservoir)
        paid xs = .ok done ∧
      -- The failed call keeps the authorization refund and clears deletion sets.
      first.refund = done.refund ∧
      call.refund = first.refund ∧
      call.accountsToDelete = ∅ ∧
      call.touchedAccounts = ∅ ∧
      -- The writes keep the initial block and agree with the post-authorization state.
      call.state.blockState = b.blockState ∧
      SameOutside [] done.state call.state := by
  rw [processMessageCall_unfold] at hc
  rcases hp : prepareFirstFrame (Meter := Nat) c m b sub xs paid with ⟨e, read⟩ | first
  · have aborts := aborts_of_prepareFirstFrame_of_lt_glamsterdam hf ht hp
    simp only [hp, aborts, ↓reduceIte] at hc
    cases hc
  rw [hp, ht] at hc
  obtain ⟨⟨evm, _⟩, run, hc⟩ := bind_ok_iff.mp hc
  cases hc
  rw [error_ofFrame] at he
  rw [ofFrame_of_error he]
  have reads := prepareFirstFrame_reads hp
  rw [ht] at reads
  obtain ⟨done, ha, eq, same, -⟩ := reads
  have block : first.state.blockState = b.blockState :=
    rel_prepareFirstFrame (R := fun x y => y.blockState = x.blockState) (fun _ => rfl)
      (fun h k => k.trans h) (fun _ _ => rfl) (fun h => blockState_modifyState h)
      (fun h => blockState_setCode h) hp
  exact ⟨first, done, rfl, ha, eq, rfl, rfl, rfl, (blockState_processMessage run).trans block,
    same.trans (processMessage_sameOutside_of_error run he)⟩

private theorem plain_steps {f : Fork} {env : BlockEnvironment f} {B : BlockState}
    {i : Included} {tx : Transaction} {out : TransactionOutput}
    -- The run with the natural number meter produces an output.
    (hr : runTransaction Nat env B i tx = .ok out) :
    -- Intermediate values witness the run, error, gross gas, and refund tag.
    ∃ target bought msg call settled,
      TransactionRun Nat env B i tx out target bought msg call settled ∧
      out.error = call.error ∧
      out.gasBeforeRefund = gasUsed f i.sender tx (call.gasLeft + call.reservoir) 0 ∧
      out.refund = refundOf f (tx.gas.toNat - (call.gasLeft + call.reservoir)) call.refund := by
  rw [runTransaction_unfold] at hr
  obtain ⟨target, ht, hr⟩ := bind_ok_iff.mp hr
  obtain ⟨bought, hb, hr⟩ := bind_ok_iff.mp hr
  obtain ⟨msg, hm, hr⟩ := bind_ok_iff.mp hr
  obtain ⟨call, hc, hr⟩ := bind_ok_iff.mp hr
  obtain ⟨⟨settled, used⟩, hs, hr⟩ := bind_ok_iff.mp hr
  obtain ⟨deleted, hd, hr⟩ := bind_ok_iff.mp hr
  cases hr
  exact ⟨target, bought, msg, call, settled, ⟨ht, mapError_ok_iff.mp hb, hm, hc, rfl,
    mapError_ok_iff.mp hs, mapError_ok_iff.mp hd⟩, rfl, rfl, rfl⟩

private theorem final_state {f : Fork}
    -- Pectra and later forks pay the beneficiary by crediting ether.
    (hp : .pectra ≤ f) {env : BlockEnvironment f}
    {B : BlockState} {i : Included} {tx : Transaction} {out : TransactionOutput}
    {target : Address} {b settled : TransactionState} {msg : Message f} {call : CallOutput}
    -- The transaction settles the call and processes deletion lists.
    (run : TransactionRun Nat env B i tx out target b msg call settled)
    -- No account is marked for deletion.
    (noDel : call.accountsToDelete = ∅)
    -- No account is left touched.
    (noTouch : call.touchedAccounts = ∅)
    -- The call preserves the block behind the writes.
    (block : call.state.blockState = b.blockState) :
    -- The output keeps the initial block and every nonce from the call.
    out.state.blockState = B ∧
      ∀ a, (out.state.getAccount a).nonce = (call.state.getAccount a).nonce := by
  obtain ⟨-, hb, -, -, -, hs, hd⟩ := run
  have hnil : (∅ : Std.ExtTreeSet Address).toList = [] :=
    Std.ExtTreeSet.toList_eq_nil_iff.mpr rfl
  have hkeep : settled.destroyTouchedEmptyAccounts f [] = settled := by
    unfold destroyTouchedEmptyAccounts
    split <;> rfl
  have keep : out.state = settled := by
    simpa [deleteAccounts, deleteMarkedAccounts, noDel, noTouch,
      Std.ExtTreeSet.foldlM_eq_foldlM_toList, hnil, hkeep, eq_comm, pure, Except.pure,
      bind, Except.bind] using hd
  rw [keep]
  refine ⟨?_, fun a => (settleGas_accounts hs a).2.1⟩
  obtain ⟨mid, hnonce, hbuy⟩ := bind_ok_iff.mp hb
  obtain ⟨refund, hcredit, hpay, -⟩ := settleGas_eq_ok_iff.mp hs
  have hparis : .paris ≤ f := Nat.le_trans (show Fork.paris ≤ .pectra by decide) hp
  rw [payBeneficiary_of_paris hparis] at hpay
  rw [blockState_createEther (creditEther_eq_ok hpay).2,
    blockState_createEther (creditEther_eq_ok hcredit).2, block, blockState_modifyState hbuy,
    blockState_incrementNonce hnonce]
  rfl

private theorem trace_call {f : Fork} (cfg : TraceConfig) {c : Nat} {m : Message f}
    {b : TransactionState} {sub : Substate} {paid : Std.ExtTreeSet Address}
    {xs : List Authorization} {first : FirstFrame f Nat} {to : Address}
    -- The message is a call.
    (ht : m.target = some to)
    -- Preparation produces the first frame.
    (hp : prepareFirstFrame c m b sub xs paid = .ok first)
    {tr : Tracer} {r : CallOutput × Tracer}
    -- The traced call succeeds.
    (h : processMessageCallWith (Meter := Nat) (M := StateT Tracer (Except EvmError))
      (fun event => modify (Tracer.observe cfg event)) c m b sub xs paid
      (fun refund => modify (Tracer.authorize refund)) tr = .ok r) :
    -- The tracer keeps the first frame's authorization refund.
    r.2.authorizationRefund = first.refund := by
  rw [processMessageCallWith, hp] at h
  dsimp only at h
  obtain ⟨⟨_, s⟩, hs, h⟩ := stateT_bind_eq_ok h
  cases hs
  simp only [ht] at h
  obtain ⟨⟨evm, t⟩, run, rest⟩ := stateT_bind_eq_ok h
  cases rest
  exact processMessageWith_inv_of (fun _ => True)
    (fun t : Tracer => t.authorizationRefund = first.refund) (Tracer.observe cfg)
    (fun e r s _ _ h => (record_authorizationRefund cfg e r s).trans h)
    (fun _ _ h => h) (fun _ _ _ _ _ _ _ _ => trivial) trivial _ _ _ _ rfl run

private theorem skip_lift {α β : Type} {x : Except EvmError α}
    {g : α → StateT Tracer (Except EvmError) β} {s : Tracer} {r : β × Tracer}
    {a : α} (hx : x = .ok a) (h : (liftExcept x >>= g) s = .ok r) : g a s = .ok r := by
  rw [hx] at h
  exact h

private theorem traced {f : Fork}
    -- Before Glamsterdam the tracer uses the natural number meter.
    (hf : f < .glamsterdam) {env : BlockEnvironment f}
    {B : BlockState} {i : Included} {tx : Transaction} {out : TransactionOutput}
    {target : Address} {b settled : TransactionState} {msg : Message f} {call : CallOutput}
    {first : FirstFrame f Nat} {to : Address}
    -- Plain execution returns `out`.
    (hr : processTransaction env B i tx = .ok out)
    -- The intermediate run matches the transaction.
    (run : TransactionRun Nat env B i tx out target b msg call settled)
    -- The message calls an address.
    (ht : msg.target = some to)
    -- Preparation produces the first frame.
    (hp : transactionFirstFrame Nat tx env i b target msg = .ok first) (cfg : TraceConfig) :
    -- The trace returns `out` with the first frame's authorization refund.
    ∃ t, traceRun cfg env B i tx = .ok (out, t) ∧
      t.authorizationRefund = first.refund := by
  have h := traceRun_output cfg env B i tx some {}
  rw [hr] at h
  obtain ⟨⟨o, t⟩, htr, eq⟩ := map_ok_iff.mp h
  change o = out at eq
  subst o
  refine ⟨t, htr, ?_⟩
  obtain ⟨htarget, hb, hm, -, -, _, _⟩ := run
  have hnot : ¬f ≥ .glamsterdam := Nat.not_le_of_lt hf
  simp only [traceRun, StateT.run, processTransactionWith, withForkMeter, hnot, ↓reduceIte,
    runTransactionWith] at htr
  have h1 := skip_lift htarget htr
  have h2 := skip_lift (mapError_ok_iff.mpr hb) h1
  have h3 := skip_lift hm h2
  obtain ⟨⟨output, post⟩, hcall, h4⟩ := stateT_bind_eq_ok h3
  have saved := trace_call cfg (to := to)
    (m := {msg with reservoir := (allocateGas f tx i.intrinsicGas).reservoir}) ht hp hcall
  obtain ⟨⟨_, st⟩, hs, h5⟩ := stateT_bind_eq_ok h4
  obtain ⟨⟨_, final⟩, hd, h6⟩ := stateT_bind_eq_ok h5
  have lift : ∀ {α : Type} {x : Except EvmError α} {v : α} {s t : Tracer},
      (liftExcept x : StateT Tracer (Except EvmError) α) s = .ok (v, t) → t = s := by
    intro α x v s t h
    cases x <;> cases h
    rfl
  have same : t = final := (congrArg Prod.snd (Except.ok.inj h6)).symm
  rw [same, lift hd, lift hs]
  exact saved

private theorem failedSetCode_facts {f : Fork}
    -- Before Glamsterdam, authorizations earn a refund for existing accounts.
    (hf : f < .glamsterdam) {env : BlockEnvironment f}
    {block : BlockState} {used : BlockGas} {tx : SetCodeTransaction} {included : Included}
    {out : TransactionOutput}
    -- The transaction passes inclusion.
    (hi : checkInclusion env.chainId env used (.ofBlock block) (.setCode tx) = .ok included)
    -- Processing returns an output.
    (hr : processTransaction env block included (.setCode tx) = .ok out)
    -- The output reports a failed call.
    (he : out.error.isSome = true) :
    -- The recovered refund pins the tracer, call refund, refund tag, and final gas charge.
    let refund := failedSetCodeRefund block included.sender out
    (∀ cfg : TraceConfig, ∃ t, traceRun cfg env block included (.setCode tx) = .ok (out, t) ∧
      t.authorizationRefund = refund) ∧
    (∃ target bought msg call settled,
      TransactionRun Nat env block included (.setCode tx) out target bought msg call settled ∧
      call.refund = refund ∧
      out.refund = refundOf f (tx.gas.toNat - (call.gasLeft + call.reservoir)) refund) ∧
    out.gasUsed = max (calldataFloor f included.sender (.setCode tx))
      (out.gasBeforeRefund - min (out.gasBeforeRefund / 5) refund) := by
  have hp : .pectra ≤ f := checkInclusion_type_since_le hi
  have hn := hr
  rw [processTransaction_of_lt_glamsterdam hf] at hn
  obtain ⟨target, bought, msg, call, settled, run, err, before, tag⟩ := plain_steps hn
  rw [err] at he
  have ht : msg.target = some tx.to := (target_transactionMessage run.2.2.1).1
  have hc := run.2.2.2.1
  obtain ⟨first, done, prep, auth, eq, counter, del, touch, hblock, same⟩ :=
    failed_call hf (to := tx.to) (m := {msg with reservoir :=
      (allocateGas f (.setCode tx) included.intrinsicGas).reservoir}) ht hc he
  obtain ⟨base, nonce⟩ := final_state hp run del touch hblock
  have value : done.refund = failedSetCodeRefund block included.sender out := by
    unfold failedSetCodeRefund
    refine recover_refund hf (checkInclusion_sender_nonce_ne hi) run.2.1 auth base ?_
    intro a
    rw [nonce, same.getAccount_eq List.not_mem_nil]
  have ref := eq.trans value
  have cnt := counter.trans ref
  refine ⟨?_, ⟨target, bought, msg, call, settled, run, cnt, ?_⟩, ?_⟩
  · rw [← ref]
    exact traced hf hr run ht prep
  · rw [cnt] at tag
    exact tag
  · rw [before, settleGas_gasUsed run.2.2.2.2.2.1, cnt]
    exact net_gas hp _ _ _ _

public section

/-- Every trace of a failed set-code transaction before Glamsterdam records the recovered refund. -/
theorem traceRun_authorizationRefund_of_failed_setCode {f : Fork}
    -- Before Glamsterdam, authorizations earn a refund for existing accounts.
    (hf : f < .glamsterdam) {env : BlockEnvironment f}
    -- The block state, gas used so far, set-code transaction, inclusion record, and output.
    {block : BlockState} {used : BlockGas} {tx : SetCodeTransaction} {included : Included}
    {out : TransactionOutput}
    -- The transaction passes inclusion with its recovered sender.
    (hi : checkInclusion env.chainId env used (.ofBlock block) (.setCode tx) = .ok included)
    -- Processing returns an output rather than aborting.
    (hr : processTransaction env block included (.setCode tx) = .ok out)
    -- The output reports a failed call.
    (he : out.error.isSome = true)
    -- Any trace configuration.
    (cfg : TraceConfig) :
    -- The tracer returns the same output with its authorization refund equal to the recovered sum.
    ∃ t, traceRun cfg env block included (.setCode tx) = .ok (out, t) ∧
      t.authorizationRefund = failedSetCodeRefund block included.sender out :=
  (failedSetCode_facts hf hi hr he).1 cfg

/-- A failed set-code transaction before Glamsterdam has call refund equal to the recovered sum. -/
theorem processTransaction_failed_setCode_refund {f : Fork}
    -- Before Glamsterdam, authorizations earn a refund for existing accounts.
    (hf : f < .glamsterdam) {env : BlockEnvironment f}
    -- The block state, gas used so far, set-code transaction, inclusion record, and output.
    {block : BlockState} {used : BlockGas} {tx : SetCodeTransaction} {included : Included}
    {out : TransactionOutput}
    -- The transaction passes inclusion with its recovered sender.
    (hi : checkInclusion env.chainId env used (.ofBlock block) (.setCode tx) = .ok included)
    -- Processing returns an output rather than aborting.
    (hr : processTransaction env block included (.setCode tx) = .ok out)
    -- The output reports a failed call.
    (he : out.error.isSome = true) :
    -- One run witnesses both the call refund and the capped refund tag before the calldata floor.
    ∃ target bought msg call settled,
      TransactionRun Nat env block included (.setCode tx) out target bought msg call settled ∧
      call.refund = failedSetCodeRefund block included.sender out ∧
      out.refund = refundOf f (tx.gas.toNat - (call.gasLeft + call.reservoir))
        (failedSetCodeRefund block included.sender out) :=
  (failedSetCode_facts hf hi hr he).2.1

/-- The final gas charge of a failed set-code transaction respects the cap and calldata floor. -/
theorem gasUsed_of_failed_setCode {f : Fork}
    -- Before Glamsterdam, authorizations earn a refund for existing accounts.
    (hf : f < .glamsterdam) {env : BlockEnvironment f}
    -- The block state, gas used so far, set-code transaction, inclusion record, and output.
    {block : BlockState} {used : BlockGas} {tx : SetCodeTransaction} {included : Included}
    {out : TransactionOutput}
    -- The transaction passes inclusion with its recovered sender.
    (hi : checkInclusion env.chainId env used (.ofBlock block) (.setCode tx) = .ok included)
    -- Processing returns an output rather than aborting.
    (hr : processTransaction env block included (.setCode tx) = .ok out)
    -- The output reports a failed call.
    (he : out.error.isSome = true) :
    -- Final gas used equals the maximum of the calldata floor and gross gas minus capped refund.
    out.gasUsed = max (calldataFloor f included.sender (.setCode tx))
      (out.gasBeforeRefund - min (out.gasBeforeRefund / 5)
        (failedSetCodeRefund block included.sender out)) :=
  (failedSetCode_facts hf hi hr he).2.2

end

end EthLib.Execution.Transactions
