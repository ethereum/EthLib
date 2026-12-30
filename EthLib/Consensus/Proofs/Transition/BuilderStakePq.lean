module

public import EthLib.Consensus.Proofs.Transition.PaymentFactsPq
public import EthLib.Consensus.Proofs.Transition.PaymentFactsRun
public import EthLib.Consensus.Proofs.Transition.BuilderDebtGrowth

/-!
# Proofs: the net stake of a builder from Gloas through PQ

From Gloas through PQ, the net stake of a non-exiting builder falls by at most its bids.

Its net stake is its balance less what it owes and the value held back for its latest bid.

Each bid that costs it something passed the check of its signature.

The two exceptions are an exit request from its address, or no usable PQ key at the upgrade to PQ.

[EIP-7732] adds the builders, their bids and their payments; [EIP-8530] migrates their keys at PQ.

[EIP-7732]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-7732.md#builder-payments
[EIP-8530]: https://github.com/ethereum/EIPs/blob/94433ac718cc93de3a0cc1ce674c019ccd4d1d5f/EIPS/eip-8530.md#key-migration
-/

@[expose] public section

namespace EthLib.Consensus

open EthLib EthLib.Base EthLib.Base.Uint64 EthLib.Consensus.DirectSafety

section
variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks} {s t u :
    BeaconState preset fork}
  {gloas : .glamsterdam ≤ fork} {i : BuilderIndex}

/-- The builder `b'` is `b` with no less balance: its keys, address, version and epochs stay. -/
structure BuilderKeptWithBalance (b b' : Builder) : Prop where
  /-- The BLS key stays. -/
  pubkey : b'.pubkey = b.pubkey
  /-- The leanXMSS key stays. -/
  xmssPubkey : b'.xmssPubkey = b.xmssPubkey
  /-- The execution address stays. -/
  executionAddress : b'.executionAddress = b.executionAddress
  /-- The withdrawable epoch stays. -/
  withdrawableEpoch : b'.withdrawableEpoch = b.withdrawableEpoch
  /-- The version stays. -/
  version : b'.version = b.version
  /-- The deposit epoch stays. -/
  depositEpoch : b'.depositEpoch = b.depositEpoch
  /-- The balance does not fall. -/
  balance : b.balance.toNat ≤ b'.balance.toNat

/-- A builder keeps itself. -/
theorem BuilderKeptWithBalance.refl (b : Builder) : BuilderKeptWithBalance b b :=
  { pubkey := rfl, xmssPubkey := rfl, executionAddress := rfl, withdrawableEpoch := rfl,
    version := rfl, depositEpoch := rfl, balance := le_rfl }

/-- A builder kept twice is kept. -/
theorem BuilderKeptWithBalance.trans {a b d : Builder} (h : BuilderKeptWithBalance a b)
    (k : BuilderKeptWithBalance b d) :
    BuilderKeptWithBalance a d :=
  { pubkey := k.pubkey.trans h.pubkey, xmssPubkey := k.xmssPubkey.trans h.xmssPubkey
    executionAddress := k.executionAddress.trans h.executionAddress
    withdrawableEpoch := k.withdrawableEpoch.trans h.withdrawableEpoch
    version := k.version.trans h.version, depositEpoch := k.depositEpoch.trans h.depositEpoch
    balance := h.balance.trans k.balance }

/-- The entry `n` of the registry, if it has not begun to exit, stays and loses nothing. -/
private def KeepsNonExiting (gloas : .glamsterdam ≤ fork) (n : ℕ) (s t : BeaconState preset fork)
    : Prop :=
  t.slot = s.slot ∧ ∀ b : Builder, (s.builders gloas).data[n]? = some b →
    b.withdrawableEpoch = FAR_FUTURE_EPOCH →
    ∃ b', (t.builders gloas).data[n]? = some b' ∧ BuilderKeptWithBalance b b'

private theorem KeepsNonExiting.refl (n : ℕ) (s : BeaconState preset fork) : KeepsNonExiting gloas
    n s s :=
  ⟨rfl, fun b h _ => ⟨b, h, .refl b⟩⟩

private theorem KeepsNonExiting.trans {n : ℕ} (h : KeepsNonExiting gloas n s t) (k :
    KeepsNonExiting gloas n t u) : KeepsNonExiting gloas n s u :=
  ⟨k.1.trans h.1, fun b e far => by
    obtain ⟨b1, e1, s1⟩ := h.2 b e far
    obtain ⟨b2, e2, s2⟩ := k.2 b1 e1 (s1.withdrawableEpoch.trans far)
    exact ⟨b2, e2, s1.trans s2⟩⟩

private theorem KeepsNonExiting.of_eq {n : ℕ} (a : t.slot = s.slot) (h : t.builders = s.builders) :
    KeepsNonExiting gloas n s t := ⟨a, fun b e _ => ⟨b, by rw [h]; exact e, .refl b⟩⟩

/-- Starting the exit of one builder leaves the others. -/
private theorem initiateBuilderExit_keepsOther {j : BuilderIndex} {n : ℕ} (ne : j.toNat ≠ n)
    (ok : initiateBuilderExit config s gloas j = .ok t) : KeepsNonExiting gloas n s t := by
  simp only [initiateBuilderExit, bind_ok_iff] at ok
  obtain ⟨_, _, _, _, set⟩ := ok
  obtain ⟨h, rfl⟩ := setBuilder_ok set
  refine ⟨by simp [BeaconState.putBuilder],
    fun b e _ => ⟨b, ?_, .refl b⟩⟩
  simp only [BeaconState.putBuilder]
  rw [Array.getElem?_set_ne _ ne]
  exact e

/-- A builder deposit takes nothing from a builder that has not begun to exit. -/
private theorem processBuilderDepositRequest_keepsNonExiting (two : 2 ≤
    preset.SLOTS_PER_EPOCH.toNat) {n : ℕ} {r : BuilderDepositRequest}
    (ok : processBuilderDepositRequest config checks s gloas r = .ok t) : KeepsNonExiting gloas n
        s t := by
  rcases processBuilderDepositRequest_cases ok with rfl | ok
  · exact .refl _ _
  have fresh : ∀ b : Builder, (s.builders gloas).data[n]? = some b →
      b.withdrawableEpoch = FAR_FUTURE_EPOCH → getIndexForNewBuilder s gloas ≠ n := by
    intro b e far h
    have lt := (Array.getElem?_eq_some_iff.mp e).1
    unfold getIndexForNewBuilder at h
    simp only at h
    cases q : (s.builders gloas).data.findIdx? (isReusableBuilder (getCurrentEpoch s)) with
    | none => rw [q] at h; simp at h; omega
    | some k =>
      rw [q] at h
      simp only [Option.getD_some] at h
      subst h
      obtain ⟨lt', re, -⟩ := Array.findIdx?_eq_some_iff_getElem.mp q
      rw [(Array.getElem?_eq_some_iff.mp e).2] at re
      simp only [isReusableBuilder, Bool.and_eq_true, decide_eq_true_eq, far] at re
      exact getCurrentEpoch_ne_farFuture two s (Uint64.eq_of_le_max re.1)
  unfold applyBuilderDeposit at ok
  generalize findBuilderByPubkey s gloas (depositRegistryKey fork r.pubkey) = found at ok
  rcases found with _ | k
  · obtain ⟨_, -, ok⟩ := bind_ok_iff.mp ok
    split at ok
    · obtain ⟨a, ao, ok⟩ := bind_ok_iff.mp ok
      have add : KeepsNonExiting gloas n s a := by
        simp only [addBuilderToRegistry, bind_ok_iff] at ao
        obtain ⟨_, _, ao⟩ := ao
        split at ao
        · cases ao
          refine ⟨rfl, fun b e far => ⟨b, ?_, .refl b⟩⟩
          simp only [BeaconState.putBuilder]
          rw [Array.getElem?_set_ne _ (fresh b e far)]
          exact e
        · cases ao
          refine ⟨rfl, fun b e far => ⟨b, ?_, .refl b⟩⟩
          have lt := (Array.getElem?_eq_some_iff.mp e).1
          simp only [Array.getElem?_push]
          rw [ite_eq_right (by omega)]
          exact e
      split at ok
      · obtain ⟨j, jo, ok⟩ := bind_ok_iff.mp ok
        have ex := liftAccessor_ok.mp ok
        rw [liftAccessor_ok, liftArith, mapError_ok_iff] at jo
        have jn := (Uint64.ofNatChecked_ok_iff.mp jo).2
        refine ⟨?_, fun b e far => ?_⟩
        · have := (initiateBuilderExit_keepsOther (n := j.toNat + 1) (by omega) ex).1
          exact this.trans add.1
        · exact (add.trans (initiateBuilderExit_keepsOther (by rw [jn]; exact fresh b e far)
            ex)).2 b e far
      · cases ok; exact add
    · cases ok; exact .refl _ _
  · obtain ⟨_, -, ok⟩ := bind_ok_iff.mp ok
    dsimp only at ok
    refine ⟨?_, fun b e far => ?_⟩
    · split at ok <;>
      · obtain ⟨_, -, ok⟩ := bind_ok_iff.mp ok
        obtain ⟨_, -, ok⟩ := bind_ok_iff.mp ok
        cases ok; rfl
    · by_cases h : k.val = n
      · subst h
        have eb : (s.builders gloas).data[k] = b := (Array.getElem?_eq_some_iff.mp e).2
        rw [eb, far, ite_eq_right (by simp)] at ok
        obtain ⟨w, wo, ok⟩ := bind_ok_iff.mp ok
        obtain ⟨v, vo, ok⟩ := bind_ok_iff.mp ok
        cases wo; cases ok
        rw [liftAccessor_ok, liftArith, mapError_ok_iff] at vo
        have vn := Uint64.addChecked_ok_iff.mp vo
        exact ⟨_, Array.getElem?_set_self k.isLt,
          { pubkey := rfl, xmssPubkey := rfl, executionAddress := rfl,
            withdrawableEpoch := far.symm, version := rfl, depositEpoch := rfl,
            balance := by change b.balance.toNat ≤ v.toNat; omega }⟩
      · refine ⟨b, ?_, .refl b⟩
        split at ok <;>
        · obtain ⟨_, -, ok⟩ := bind_ok_iff.mp ok
          obtain ⟨_, -, ok⟩ := bind_ok_iff.mp ok
          cases ok
          simp only [BeaconState.putBuilder]
          rw [Array.getElem?_set_ne _ h]
          exact e

/-- A request for an exit takes nothing from a builder, unless its own address sent it. -/
private theorem processBuilderExitRequest_keepsUnlessAsked {n : ℕ} {r : BuilderExitRequest}
    (ok : processBuilderExitRequest config s gloas r = .ok t) :
    t.slot = s.slot ∧ ∀ b : Builder, (s.builders gloas).data[n]? = some b →
      b.withdrawableEpoch = FAR_FUTURE_EPOCH →
      (r.sourceAddress = b.executionAddress ∧
        builderExitRegistryKey fork r.pubkey = b.pubkey) ∨
      ∃ b', (t.builders gloas).data[n]? = some b' ∧ BuilderKeptWithBalance b b' := by
  rcases processBuilderExitRequest_cases ok with rfl | ⟨k, fo, -, ad, -, ex⟩
  · exact ⟨rfl, fun b e _ => .inr ⟨b, e, .refl b⟩⟩
  have small : k.val.toUInt64.toNat = k.val := by
    refine Uint64.toNat_toUInt64 (Nat.lt_of_not_le fun le => ?_)
    rw [processBuilderExitRequest_error_of_le (config := config) fo le] at ok; cases ok
  refine ⟨(initiateBuilderExit_keepsOther (n := k.val.toUInt64.toNat + 1) (by omega) ex).1, fun b
      e far => ?_⟩
  by_cases h : k.val = n
  · subst h
    have eb : (s.builders gloas).data[k] = b := (Array.getElem?_eq_some_iff.mp e).2
    refine .inl ⟨by rw [← eb]; exact ad.symm, ?_⟩
    have := Array.findFinIdx?_eq_some_iff.mp fo
    rw [← eb]; exact (beq_iff_eq.mp this.1).symm
  · exact .inr ((initiateBuilderExit_keepsOther (by omega) ex).2 b e far)

/-- The body holds a request for the exit of the builder `b`, sent from its own address. -/
def BuilderExitRequested (gloas : .glamsterdam ≤ fork) (body : BeaconBlockBody preset fork) (b :
    Builder) : Prop :=
  ∃ r ∈ ((body.parentExecutionRequests gloas).builderExits gloas).data.toList,
    r.sourceAddress = b.executionAddress ∧ builderExitRegistryKey fork r.pubkey = b.pubkey

private theorem builderExitRequests_keepUnlessAsked {n : ℕ} : ∀ {l : List BuilderExitRequest} {s t
    : BeaconState preset fork},
    l.foldlM (processBuilderExitRequest config · gloas ·) s = .ok t → ∀ b : Builder,
    (s.builders gloas).data[n]? = some b → b.withdrawableEpoch = FAR_FUTURE_EPOCH →
    (∃ r ∈ l, r.sourceAddress = b.executionAddress ∧
      builderExitRegistryKey fork r.pubkey = b.pubkey) ∨
    ∃ b', (t.builders gloas).data[n]? = some b' ∧ BuilderKeptWithBalance b b'
  | [], s, t, ok, b, e, _ => by
    simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at ok
    subst ok; exact .inr ⟨b, e, .refl b⟩
  | r :: l, s, t, ok, b, e, far => by
    rw [List.foldlM_cons] at ok
    obtain ⟨m, mo, ok⟩ := bind_ok_iff.mp ok
    rcases (processBuilderExitRequest_keepsUnlessAsked mo).2 b e far with h | ⟨b1, e1, s1⟩
    · exact .inl ⟨r, List.mem_cons_self, h⟩
    rcases builderExitRequests_keepUnlessAsked ok b1 e1 (s1.withdrawableEpoch.trans far) with
        ⟨r', m', h⟩ | ⟨b2, e2, s2⟩
    · exact .inl ⟨r', List.mem_cons_of_mem _ m', h.1.trans s1.executionAddress,
        h.2.trans s1.pubkey⟩
    · exact .inr ⟨b2, e2, s1.trans s2⟩

/-- A parent payload keeps a non-exiting builder, unless a request from its address asks its exit.

The builder kept has the same keys, address, version and epochs, and no less balance. -/
theorem processParentExecutionPayload_keepsUnlessAsked
    -- Each epoch has at least two slots.
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat) {body : BeaconBlockBody preset fork} {n : ℕ}
    -- The parent payload takes `s` to `t`.
    (paid : processParentExecutionPayload config checks s gloas body = .ok t) (b : Builder)
    -- The builder at position `n` is `b`.
    (read : (s.builders gloas).data[n]? = some b)
    -- It has not begun to exit.
    (notExiting : b.withdrawableEpoch = FAR_FUTURE_EPOCH) :
    -- Its address asked its exit, or it stays kept at position `n`.
    BuilderExitRequested gloas body b ∨
      ∃ b', (t.builders gloas).data[n]? = some b' ∧ BuilderKeptWithBalance b b' := by
  rcases processParentExecutionPayload_ok paid with ⟨-, -, rfl⟩ |
    ⟨-, s1, _, _, s2, s3, s4, _, _, s5, _, o1, od, ow, oc, ob, ox, -, ov, -, rfl⟩
  · exact .inr ⟨b, read, .refl b⟩
  have h1 : s1.builders = s.builders := settleParentPayment_builders o1
  have h2 : s2.builders = s1.builders := (builderFrame_validatorRequests od ow oc).builders
  have h5 := (processParentVoluntaryExits_rel BuilderFrame BuilderFrame.refl
    (fun one two => one.trans two) builderFrame_processVoluntaryExitRequest ov).builders
  have h3 : KeepsNonExiting gloas n s2 s3 := foldlM_ok_rel (KeepsNonExiting gloas n)
      (KeepsNonExiting.refl n) KeepsNonExiting.trans
    (fun _ _ _ ok => processBuilderDepositRequest_keepsNonExiting twoSlots ok) ob
  obtain ⟨b1, e1, k1⟩ := h3.2 b (by rw [h2, h1]; exact read) notExiting
  rcases builderExitRequests_keepUnlessAsked ox b1 e1 (k1.withdrawableEpoch.trans notExiting) with
      ⟨r, m, h⟩ | ⟨b2, e2, k2⟩
  · exact .inl ⟨r, m, h.1.trans k1.executionAddress, h.2.trans k1.pubkey⟩
  · exact .inr ⟨b2, by change (s5.builders gloas).data[n]? = _; rw [h5]; exact e2, k1.trans k2⟩
end

section
variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks} {s t :
    BeaconState preset fork}
  {gloas : .glamsterdam ≤ fork} {i : BuilderIndex}

/-- A bid that costs a builder something passed the check of its signature. -/
private theorem verifyExecutionPayloadBidSignature_of_bidValue_ne_zero {b :
    SignedExecutionPayloadBid preset fork}
    (ok : processExecutionPayloadBid config checks s gloas b = .ok t)
    (cost : builderPaymentBidValue i b.message ≠ 0) : b.message.builderIndex = i ∧
      verifyExecutionPayloadBidSignature config checks s gloas b = .ok true := by
  have named : b.message.builderIndex = i := by
    by_contra other
    exact cost (by simp only [builderPaymentBidValue]; exact ite_eq_right other)
  refine ⟨named, ?_⟩
  obtain ⟨checked, -⟩ := processExecutionPayloadBid_ok ok
  by_cases self : b.message.builderIndex = BUILDER_INDEX_SELF_BUILD
  · -- A self-built bid has no value, so it costs nothing.
    refine absurd ?_ cost
    simp [builderPaymentBidValue, value_eq_zero_of_selfBuild checked self]
  · obtain ⟨_, _, _, _, _, verified⟩ := (checkBidBuilder_external_ok_iff self).mp
      (checkExecutionPayloadBid_ok_iff.mp checked).1
    exact verified

/-- What builder `i` owes and what is held back for its latest bid. -/
private abbrev owedAndReserved (s : BeaconState preset fork) (gloas : .glamsterdam ≤ fork) (i :
    BuilderIndex) : ℕ :=
  pendingBuilderTotal s gloas i + lateBidValue s gloas i

private theorem builderBalance_of_getBuilder {b : Builder} (e : getBuilder s gloas i = .ok b) :
    builderBalance s gloas i = b.balance.toNat := by
  unfold builderBalance
  rw [getBuilder_eq_ok_iff.mp e]

/-- The check of a bid reads the keys of its builder and the signing domain only. -/
private theorem verifyExecutionPayloadBidSignature_congr {m : SignedExecutionPayloadBid preset
    fork} {b b' : Builder}
    -- The builder is present in `s`.
    (e : getBuilder s gloas m.message.builderIndex = .ok b)
    -- The builder is present in `t` with the same BLS key.
    (e' : getBuilder t gloas m.message.builderIndex = .ok b') (h1 : b'.pubkey = b.pubkey)
    -- The XMSS key and slot agree.
    (h2 : b'.xmssPubkey = b.xmssPubkey) (sl : t.slot = s.slot)
    -- The fork versions agree.
    (fv : t.forkVersions = s.forkVersions)
    -- The genesis validators root agrees.
    (gr : t.genesisValidatorsRoot = s.genesisValidatorsRoot) :
    -- Bid signature verification returns the same result in both states.
    verifyExecutionPayloadBidSignature config checks s gloas m =
      verifyExecutionPayloadBidSignature config checks t gloas m := by
  have d : getDomain config t DOMAIN_BEACON_BUILDER = getDomain config s DOMAIN_BEACON_BUILDER := by
    unfold getDomain getCurrentEpoch
    rw [sl, fv, gr]
  unfold verifyExecutionPayloadBidSignature builderSigningRoot
  rw [e, e', d]
  obtain ⟨_, _, _, _, _, _, _⟩ := b
  obtain ⟨_, _, _, _, _, _, _⟩ := b'
  cases h1
  cases h2
  rfl

/-- In one block, a builder exits only by request, or its net stake falls by at most its bid.

A bid that costs the builder something passed the check of its signature. -/
private theorem processBlock_builderStake
    -- The payment quorum is positive.
    (positive : preset.PaymentQuorumPositive)
    -- Each epoch has at least two slots.
    (two : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    -- The debt of each builder is covered before the block.
    {engine : ExecutionEngine preset fork} {block : BeaconBlock preset fork} (h :
        BuilderDebtCovered s gloas)
    -- The registry of validators holds at most 2^40 entries after the block.
    (vf : t.validators.data.size ≤ 2 ^ 40)
    -- The registry of builders holds at most 2^40 entries after the block.
    (bf : (t.builders gloas).data.size ≤ 2 ^ 40)
    -- The block takes `s` to `t`.
    (ok : processBlock config checks engine s block = .ok t) {b : Builder}
    -- The builder is present and has not started to exit.
    (e : getBuilder s gloas i = .ok b) (far : b.withdrawableEpoch = FAR_FUTURE_EPOCH) :
    -- Either the builder's address requested exit,
    BuilderExitRequested gloas block.body b ∨
    -- or the builder stays and its net stake falls by at most its bid,
    ((∃ b', getBuilder t gloas i = .ok b' ∧ b'.pubkey = b.pubkey ∧
      b'.executionAddress = b.executionAddress ∧ b'.withdrawableEpoch = FAR_FUTURE_EPOCH) ∧
    builderBalance s gloas i + owedAndReserved t gloas i ≤ builderBalance t gloas i +
        owedAndReserved s gloas i +
      builderPaymentBidValue i (block.body.signedExecutionPayloadBid gloas).message ∧
    -- whose signature check passes when it costs something.
    (builderPaymentBidValue i (block.body.signedExecutionPayloadBid gloas).message ≠ 0 →
      verifyExecutionPayloadBidSignature config checks s gloas
          (block.body.signedExecutionPayloadBid gloas) =
        .ok true)) := by
  obtain ⟨u, v, w, d, o, q, y, uo, vo, wo, bo, f1, oo, f2, gr, sz⟩ := processBlock_gloas_steps
      gloas ok
  rcases processParentExecutionPayload_keepsUnlessAsked two uo b (getBuilder_eq_ok_iff.mp e) far
    with a | ⟨b1, e1, k1⟩
  · exact .inl a
  refine .inr ?_
  have hv : v.builders = u.builders := by
    obtain ⟨_, _, e⟩ := processBlockHeader_eq vo
    rw [e]
  have ht : t.builders = w.builders := by
    rw [f2.builders, processOperations_builders gloas oo, f1.builders,
      processExecutionPayloadBid_builders gloas bo]
  have ev : getBuilder v gloas i = .ok b1 := getBuilder_eq_ok_iff.mpr (by rw [hv]; exact e1)
  have far1 := k1.withdrawableEpoch.trans far
  -- The withdrawals take from the builder what it owes in the queued withdrawals they read.
  obtain ⟨n, qn, bal⟩ := (h.headed uo vo).1.processWithdrawals_builderBalance_of_notExiting
    (Nat.le_trans gr vf) (by omega) (getCurrentEpoch_ne_farFuture two v) wo ev far1
  have key := pendingBuilderTotal_add_lateBidValue_add_paid_processBlock_le positive
    h.parentFresh h.laterEmpty ok uo vo wo qn i
  have ew : builderBalance t gloas i = builderBalance w gloas i := by unfold builderBalance; rw [ht]
  -- The withdrawals change no builder but in its balance.
  obtain ⟨b2, e2, k2⟩ : ∃ b2, getBuilder w gloas i = .ok b2 ∧ b2.pubkey = b1.pubkey ∧
      b2.xmssPubkey = b1.xmssPubkey ∧
      b2.executionAddress = b1.executionAddress ∧ b2.withdrawableEpoch = b1.withdrawableEpoch := by
    obtain ⟨b2, e2, same⟩ := getBuilder_processWithdrawals wo ev
    have field := fun {α : Type} (read : Builder → α) => congrArg read same
    exact ⟨b2, e2, field (·.pubkey), field (·.xmssPubkey), field (·.executionAddress),
      field (·.withdrawableEpoch)⟩
  refine ⟨⟨b2, getBuilder_eq_ok_iff.mpr (by rw [ht]; exact getBuilder_eq_ok_iff.mp e2),
    k2.1.trans k1.pubkey, k2.2.2.1.trans k1.executionAddress, k2.2.2.2.trans far1⟩, ?_,
    fun cost => ?_⟩
  · have := k1.balance
    rw [builderBalance_of_getBuilder e, ew]
    rw [builderBalance_of_getBuilder ev] at bal
    simp only [owedAndReserved] at key ⊢
    omega
  · obtain ⟨ix, sg⟩ := verifyExecutionPayloadBidSignature_of_bidValue_ne_zero bo cost
    rw [← sg]
    have fr := (frame_processParentExecutionPayload uo).trans
      ((frame_processBlockHeader vo).trans (frame_processWithdrawals wo))
    have ex : getBuilder s gloas (block.body.signedExecutionPayloadBid gloas).message.builderIndex
        = .ok b := by
      rw [ix]; exact e
    have ex' : getBuilder w gloas (block.body.signedExecutionPayloadBid
        gloas).message.builderIndex =
      .ok b2 := by rw [ix]; exact e2
    exact verifyExecutionPayloadBidSignature_congr ex ex' (k2.1.trans k1.pubkey)
      (k2.2.1.trans k1.xmssPubkey) fr.slot fr.forkVersions fr.genesisValidatorsRoot
end

section
variable {preset : Preset} {config : Config} {checks : SignatureChecks} {i : BuilderIndex}

/-- One slot keeps the registry, and what a builder owes plus its reserve does not grow. -/
private theorem advanceSlot_builderStake {fork : Fork} {gloas : .glamsterdam ≤ fork} {s t :
    BeaconState preset fork}
    (positive : preset.PaymentQuorumPositive) (h : ParentPaymentFresh s gloas)
    (ok : advanceSlot config checks s = .ok t) :
    t.builders gloas = s.builders gloas ∧ owedAndReserved t gloas i ≤ owedAndReserved s gloas i :=
        by
  refine ⟨advanceSlot_builders gloas ok, ?_⟩
  obtain ⟨next, cached, nextNat, -, cache, branch⟩ := advanceSlot_builderSplit (gloas := gloas) ok
  have e : t.slot = next := by
    rcases branch with ⟨-, rfl⟩ | ⟨-, _, _, -, _, _, tail⟩
    · rfl
    · exact tail.slot
  refine pendingBuilderTotal_add_lateBidValue_processSlots_le (slot := t.slot) (config := config)
    (checks := checks) positive h ?_ i
  have n : t.slot.toNat = s.slot.toNat + 1 := by rw [e]; exact nextNat
  unfold processSlots
  refine bind_ok_iff.mpr ⟨(), ensure_ok_iff.mpr (UInt64.lt_iff_toNat_lt.mpr (by omega)), ?_⟩
  rw [n, Nat.add_sub_cancel_left]
  simp [advanceSlots, ok, bind, Except.bind, pure, Except.pure]

/-- Entry `i` of `y` keeps the address of `b` and is not exiting.

Its net stake is `m - d` or more. -/
private def StakeTracked (i : BuilderIndex) (b : Builder) (m d : ℕ) (y : ForkedBeaconState preset)
    : Prop :=
  ∀ gloas : .glamsterdam ≤ y.fork, ∃ b', getBuilder y.state gloas i = .ok b' ∧
    b'.executionAddress = b.executionAddress ∧ b'.withdrawableEpoch = FAR_FUTURE_EPOCH ∧
    (y.fork < .pq → b'.pubkey = b.pubkey) ∧
    m + owedAndReserved y.state gloas i ≤ builderBalance y.state gloas i + d

/-- State `y` comes from a PQ upgrade where builder `b` at `i` had no usable PQ registration. -/
private def UnregisteredAtPq (config : Config) (i : BuilderIndex) (b : Builder)
    (y : ForkedBeaconState preset) : Prop :=
  ∃ (pre : BeaconState preset .hegota) (post : BeaconState preset .pq) (b' : Builder),
    upgradeToPq config pre = .ok post ∧ y = ⟨.pq, post⟩ ∧
    getBuilder pre (by decide) i = .ok b' ∧ b'.pubkey = b.pubkey ∧
    b'.executionAddress = b.executionAddress ∧
    ∀ r ∈ (pre.builderPqRegistrations (by decide)).data, r.builderPubkey = b.pubkey →
      ∃ d ∈ (pre.builders (by decide)).data,
        (computeLegacyXmssPubkey d.pubkey.bytes).bytes = pqKey r.pqData

private theorem StakeTracked.upgradeToHeze {b : Builder} {m d : ℕ} {pre : BeaconState preset
    .glamsterdam}
    {post : BeaconState preset .hegota}
    (h : StakeTracked i b m d ⟨.glamsterdam, pre⟩) (ok : upgradeToHeze config pre = .ok post) :
    StakeTracked i b m d ⟨.hegota, post⟩ := by
  obtain rfl := upgradeToHeze_ok_iff.mp ok
  intro gloas
  obtain ⟨b', e, a, w, k, n⟩ := h (by dsimp only; decide)
  refine ⟨b', e, a, w, fun _ => k (by dsimp only; decide), ?_⟩
  have position : parentPaymentPosition (upgradeHezeFields config pre) = parentPaymentPosition pre
      := rfl
  have late : lateBidValue (upgradeHezeFields config pre) (by decide) i =
      lateBidValue pre (by decide) i := by
    unfold lateBidValue latePaymentOpen
    rw [position]
    rfl
  have total : pendingBuilderTotal (upgradeHezeFields config pre) (by decide) i =
      pendingBuilderTotal pre (by decide) i := rfl
  have bal : builderBalance (upgradeHezeFields config pre) (by decide) i =
      builderBalance pre (by decide) i := rfl
  change m + (pendingBuilderTotal (upgradeHezeFields config pre) (by decide) i +
    lateBidValue (upgradeHezeFields config pre) (by decide) i) ≤
      builderBalance (upgradeHezeFields config pre) (by decide) i + d
  rw [late, total, bal]
  exact n

private theorem StakeTracked.upgradeToPq {b : Builder} {m d : ℕ} {pre : BeaconState preset
    .hegota} {post : BeaconState preset .pq}
    (positive : preset.PaymentQuorumPositive) (fresh : ParentPaymentFresh pre (by decide))
    (h : StakeTracked i b m d ⟨.hegota, pre⟩) (ok : upgradeToPq config pre = .ok post) :
    UnregisteredAtPq config i b (⟨.pq, post⟩ : ForkedBeaconState preset) ∨ StakeTracked i b m d
        ⟨.pq, post⟩ := by
  obtain ⟨b', e, a, w, k, n⟩ := h (by dsimp only; decide)
  have kb : b'.pubkey = b.pubkey := k (by dsimp only; decide)
  obtain ⟨sz, each⟩ := upgradeToPq_builders ok
  obtain ⟨lt, eb⟩ := Array.getElem?_eq_some_iff.mp (getBuilder_eq_ok_iff.mp e)
  have en := each ⟨i.toNat, lt⟩
  dsimp only [Fin.getElem_fin] at en eb
  rw [eb] at en
  generalize hs : Array.findRev? _ _ = sel at en
  cases sel with
  | some r =>
    dsimp only at en
    right
    intro gloas
    refine ⟨_, getBuilder_eq_ok_iff.mpr en, a, w, fun l => absurd l (by dsimp only; decide), ?_⟩
    have := pendingBuilderTotal_add_lateBidValue_upgradeToPq_le positive fresh ok i
    have bb : builderBalance post (by decide) i = builderBalance pre (by decide) i := by
      unfold builderBalance
      rw [en, getBuilder_eq_ok_iff.mp e]
    change m + owedAndReserved post (by decide) i ≤ builderBalance post (by decide) i + d
    rw [bb]
    exact (Nat.add_le_add_left this m).trans n
  | none =>
    refine .inl ⟨pre, post, b', ok, rfl, e, kb, a, fun r mr hr => ?_⟩
    rw [Array.findRev?_eq_find?_reverse] at hs
    have := Array.find?_eq_none.mp hs r (Array.mem_reverse.mpr mr)
    simp only [hr, kb, beq_self_eq_true, Bool.true_and, Bool.not_eq_true, Bool.not_eq_false',
      Array.any_eq_true'] at this
    obtain ⟨d, md, hd⟩ := this
    exact ⟨d, md, beq_iff_eq.mp hd⟩

/-- The upgrades due at a slot keep the track of a builder, or it had no usable PQ key at PQ. -/
private theorem StakeTracked.processUpgrades {b : Builder} {m d : ℕ} {x y : ForkedBeaconState
    preset}
    (positive : preset.PaymentQuorumPositive) (gx : .glamsterdam ≤ x.fork) (facts :
        ForkedPaymentFacts x)
    (h : StakeTracked i b m d x) (ok : processUpgrades config checks x = .ok y) :
    (x.fork < .pq ∧ UnregisteredAtPq config i b y) ∨ StakeTracked i b m d y := by
  refine (processUpgrades_induction (config := config) (checks := checks) (property := fun z =>
    x.fork ≤ z.fork ∧ ForkedPaymentFacts z ∧
      ((x.fork < .pq ∧ UnregisteredAtPq config i b z) ∨ StakeTracked i b m d z))
    (fun {u v} hyp nx => ?_) ⟨Nat.le_refl _, facts, .inr h⟩ ok).2.2
  obtain ⟨le, fu, hu⟩ := hyp
  refine ⟨Nat.le_trans le (Nat.le_of_lt v.property), upgradeNext_paymentFacts positive fu nx, ?_⟩
  obtain ⟨fork, u⟩ := u
  have gu := Nat.le_trans gx le
  cases fork
  case glamsterdam =>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at nx
    obtain ⟨w, wo, rfl⟩ := nx
    rcases hu with ⟨-, _, _, _, -, q, -⟩ | hu
    · cases q
    · exact .inr (hu.upgradeToHeze wo)
  case hegota =>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at nx
    obtain ⟨w, wo, rfl⟩ := nx
    rcases hu with ⟨-, _, _, _, -, q, -⟩ | hu
    · cases q
    · rcases hu.upgradeToPq positive (fu (by dsimp only; decide)).covered.parentFresh wo with q | q
      · exact .inl ⟨Nat.lt_of_le_of_lt le (by dsimp only; decide), q⟩
      · exact .inr q
  case provisional => simp [upgradeNext, throw, throwThe, MonadExceptOf.throw] at nx
  case pq => simp [upgradeNext, throw, throwThe, MonadExceptOf.throw] at nx
  all_goals exact absurd gu (by dsimp only; decide)
end

section
variable {preset : Preset} {config : Config} {checks : SignatureChecks} {i : BuilderIndex}

/-- The values of the bids of builder `i` in the blocks of a run from Gloas on. -/
private abbrev bidValues (i : BuilderIndex) {x y : ForkedBeaconState preset} (run : Run config
    checks x y) : List ℕ :=
  run.stepList fun st => st.casesOn (fun _ => []) fun {fork _ _} _ signed _ _ =>
    if h : .glamsterdam ≤ fork then
      [builderPaymentBidValue i (signed.message.body.signedExecutionPayloadBid h).message] else []

/-- Along a run: an exit request, no usable PQ key at PQ, or the bound by checked bids. -/
private def StakeOutcome (i : BuilderIndex) (b : Builder) (m d : ℕ) {x y : ForkedBeaconState preset}
    (run : Run config checks x y) : Prop :=
  (∃ (fork : Fork) (h : .glamsterdam ≤ fork) (s t : BeaconState preset fork) (engine :
      ExecutionEngine preset fork)
    (signed : SignedBeaconBlock preset fork) (due : upgradeDue config ⟨fork, s⟩ = false)
    (ok : applySignedBlock config checks engine s signed true = .ok t) (b' : Builder),
    run.Contains (.block engine signed due ok) ∧ getBuilder s h i = .ok b' ∧
    b'.executionAddress = b.executionAddress ∧ (fork < .pq → b'.pubkey = b.pubkey) ∧
    BuilderExitRequested h signed.message.body b') ∨
  (∃ (u v : ForkedBeaconState preset) (ok : advanceSlotAcross config checks u = .ok v),
    run.Contains (.slot ok) ∧ u.fork < .pq ∧ UnregisteredAtPq config i b v) ∨
  (StakeTracked i b m (d + (bidValues i run).sum) y ∧
    ∀ (fork : Fork) (h : .glamsterdam ≤ fork) (s t : BeaconState preset fork) (engine :
        ExecutionEngine preset fork)
      (signed : SignedBeaconBlock preset fork) (due : upgradeDue config ⟨fork, s⟩ = false)
      (ok : applySignedBlock config checks engine s signed true = .ok t),
      run.Contains (.block engine signed due ok) →
      builderPaymentBidValue i (signed.message.body.signedExecutionPayloadBid h).message ≠ 0 →
      ∃ b', getBuilder s h i = .ok b' ∧ b'.executionAddress = b.executionAddress ∧
        (fork < .pq → b'.pubkey = b.pubkey) ∧
        verifyExecutionPayloadBidSignature config checks s h
            (signed.message.body.signedExecutionPayloadBid h) =
          .ok true)

private theorem stakeOutcome_of_run (positive : preset.PaymentQuorumPositive) (two : 2 ≤
    preset.SLOTS_PER_EPOCH.toNat)
    {x y : ForkedBeaconState preset} (run : Run config checks x y) (gx : .glamsterdam ≤ x.fork)
    (fx : ForkedPaymentFacts x) {b : Builder} {m d : ℕ} (h : StakeTracked i b m d x)
    (vf : y.state.validators.data.size ≤ 2 ^ 40)
    (bf : ∀ gloas : .glamsterdam ≤ y.fork, (y.state.builders gloas).data.size ≤ 2 ^ 40) :
    ForkedPaymentFacts y ∧ StakeOutcome i b m d run := by
  induction run with
  | nil =>
    exact ⟨fx, .inr (.inr ⟨by simpa [bidValues, Run.stepList] using h,
      fun _ _ _ _ _ _ _ _ q => nomatch q⟩)⟩
  | @snoc z y pre st ih =>
    have cs := st.chainStep
    have gz : .glamsterdam ≤ z.fork := Nat.le_trans gx (fork_le_of_chainSteps pre.chainSteps)
    have gy : .glamsterdam ≤ y.fork := Nat.le_trans gz cs.fork_le
    obtain ⟨fz, G⟩ := ih (Nat.le_trans cs.registryGrows vf)
      fun gloas => Nat.le_trans (cs.buildersGrowAcross gloas _) (bf gy)
    have fy := fz.chainStep positive two cs (fun _ => vf) bf
    refine ⟨fy, ?_⟩
    rcases G with ⟨fork, h, s, t, engine, signed, due, ok, b', q, r⟩ | ⟨u, v, ok, q, r⟩ | ⟨tr, sg⟩
    · exact .inl ⟨fork, h, s, t, engine, signed, due, ok, b', .earlier q st, r⟩
    · exact .inr (.inl ⟨u, v, ok, .earlier q st, r⟩)
    cases st with
    | slot ok =>
      obtain ⟨a, ao, up⟩ := bind_ok_iff.mp ok
      have ta : StakeTracked i b m (d + (bidValues i pre).sum) ⟨z.fork, a⟩ := fun gloas => by
        obtain ⟨b', e, h1, h2, h3, n⟩ := tr gloas
        obtain ⟨r1, r2⟩ := advanceSlot_builderStake (i := i) positive (fz
            gloas).covered.parentFresh ao
        refine ⟨b', getBuilder_eq_ok_iff.mpr (by rw [r1]; exact getBuilder_eq_ok_iff.mp e), h1, h2,
          h3, ?_⟩
        have : builderBalance a gloas i = builderBalance z.state gloas i := by
          unfold builderBalance; rw [r1]
        change m + owedAndReserved a gloas i ≤ builderBalance a gloas i + _
        omega
      rcases StakeTracked.processUpgrades (x := ⟨z.fork, a⟩) positive gz
        (fun gloas => (fz gloas).advanceSlot positive ao) ta up with ⟨l, q⟩ | q
      · exact .inr (.inl ⟨_, _, ok, .last pre _, l, q⟩)
      · refine .inr (.inr ⟨by simpa [bidValues, Run.stepList] using q, fun fork h s t engine
          signed due ok q => ?_⟩)
        cases q with
        | earlier q _ => exact sg fork h s t engine signed due ok q
    | @block fork s t engine signed due ok =>
      obtain ⟨b1, e, h1, h2, h3, n⟩ := tr gz
      have po : processBlock config checks engine s signed.message = .ok t := by
        obtain ⟨r, rfl⟩ := applySignedBlock_steps ok
        exact r.processedOk
      rcases processBlock_builderStake (i := i) positive two (fz gz).covered vf (bf gy) po e h2 with
        a | ⟨⟨b2, e2, k1, k2, k3⟩, le, sig⟩
      · exact .inl ⟨fork, gz, s, t, engine, signed, due, ok, b1, .last pre _, e, h1, h3, a⟩
      refine .inr (.inr ⟨fun gloas => ⟨b2, e2, k2.trans h1, k3, fun l => k1.trans (h3 l), ?_⟩,
        fun f' h s' t' E' B' due' ok' q cost => ?_⟩)
      · have : (bidValues i (.snoc pre (.block engine signed due ok))).sum = (bidValues i pre).sum +
            builderPaymentBidValue i (signed.message.body.signedExecutionPayloadBid gz).message :=
                by
          have g' : Fork.glamsterdam ≤ fork := gz
          simp [bidValues, Run.stepList, g']
        rw [this]
        change m + owedAndReserved s gz i ≤ builderBalance s gz i + _ at n
        have le' : builderBalance s gz i + owedAndReserved t gz i ≤ builderBalance t gz i +
            owedAndReserved s gz i +
          builderPaymentBidValue i (signed.message.body.signedExecutionPayloadBid gz).message := le
        change m + owedAndReserved t gz i ≤ builderBalance t gz i + _
        clear le vf bf
        omega
      · cases q with
        | last => exact ⟨b1, e, h1, h3, sig cost⟩
        | earlier q _ => exact sg f' h s' t' E' B' due' ok' q cost
end

/-- From Gloas through PQ, the net stake of a non-exiting builder falls by at most its bids.

Its net stake is its balance less what it owes and the value held back for its latest bid.

Each bid that costs it something passed the check of its signature.

The exceptions are an exit request from its address, even a rejected one, or no usable PQ key. -/
theorem Run.builderStake_lowerBound_through_pq {preset : Preset} {config : Config}
    {checks : SignatureChecks}
    -- The payment quorum is positive.
    (positive : preset.PaymentQuorumPositive)
    -- Each epoch has at least two slots.
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    {g x y : ForkedBeaconState preset}
    -- The chain starts from a valid genesis state.
    (genesis : Genesis config checks g)
    -- The prefix run reaches `x` from genesis.
    (before : Run config checks g x)
    -- The observed run advances from `x` to `y`.
    (run : Run config checks x y)
    -- The starting state `x` is at or after Gloas.
    (gloas : .glamsterdam ≤ x.fork)
    -- The ending state `y` is at or after Gloas, which follows from the run.
    (gloas' : .glamsterdam ≤ y.fork)
    -- The registry of validators holds at most 2^40 entries at `y`.
    (validatorsFit : y.state.validators.data.size ≤ 2 ^ 40)
    -- The registry of builders holds at most 2^40 entries at `y`.
    (buildersFit : (y.state.builders gloas').data.size ≤ 2 ^ 40)
    {i : BuilderIndex} {b : Builder}
    -- The builder is present at index `i` in `x`.
    (found : getBuilder x.state gloas i = .ok b)
    -- The builder has not started to exit at `x`.
    (staying : b.withdrawableEpoch = FAR_FUTURE_EPOCH) :
    -- A block of the run holds an exit request from the builder's address, even a rejected one.
    (∃ (f : Fork) (h : .glamsterdam ≤ f) (s t : BeaconState preset f)
      (engine : ExecutionEngine preset f) (signed : SignedBeaconBlock preset f)
      (current : upgradeDue config ⟨f, s⟩ = false)
      (ok : applySignedBlock config checks engine s signed true = .ok t) (b' : Builder),
      run.Contains (.block engine signed current ok) ∧ getBuilder s h i = .ok b' ∧
      b'.executionAddress = b.executionAddress ∧ (f < .pq → b'.pubkey = b.pubkey) ∧
      ∃ r ∈ ((signed.message.body.parentExecutionRequests h).builderExits h).data.toList,
        r.sourceAddress = b.executionAddress ∧
        builderExitRegistryKey f r.pubkey = b'.pubkey) ∨
    -- The upgrade to PQ found no registration of a PQ key that counts for the builder.
    (∃ (u v : ForkedBeaconState preset) (ok : advanceSlotAcross config checks u = .ok v),
      run.Contains (.slot ok) ∧ u.fork < .pq ∧
      ∃ (pre : BeaconState preset .hegota) (post : BeaconState preset .pq) (b' : Builder),
        upgradeToPq config pre = .ok post ∧ v = ⟨.pq, post⟩ ∧
        getBuilder pre (by decide) i = .ok b' ∧ b'.pubkey = b.pubkey ∧
        b'.executionAddress = b.executionAddress ∧
        ∀ r ∈ (pre.builderPqRegistrations (by decide)).data, r.builderPubkey = b.pubkey →
          ∃ d ∈ (pre.builders (by decide)).data,
            (computeLegacyXmssPubkey d.pubkey.bytes).bytes = pqKey r.pqData) ∨
    -- Or the builder stays, and its net stake falls by at most its bids, each checked.
    ((∃ b', getBuilder y.state gloas' i = .ok b' ∧
        b'.executionAddress = b.executionAddress ∧ b'.withdrawableEpoch = FAR_FUTURE_EPOCH ∧
        (y.fork < .pq → b'.pubkey = b.pubkey) ∧
        b.balance.toNat +
            (pendingBuilderTotal y.state gloas' i + lateBidValue y.state gloas' i) ≤
          b'.balance.toNat +
            (pendingBuilderTotal x.state gloas i + lateBidValue x.state gloas i) +
            (run.stepList fun step => step.casesOn (fun _ => []) fun {f _ _} _ signed _ _ =>
              if h : .glamsterdam ≤ f then
                [builderPaymentBidValue i (signed.message.body.signedExecutionPayloadBid h).message]
              else []).sum) ∧
      -- Each bid of the builder in the run that costs something passed its signature check.
      ∀ (f : Fork) (h : .glamsterdam ≤ f) (s t : BeaconState preset f)
        (engine : ExecutionEngine preset f) (signed : SignedBeaconBlock preset f)
        (current : upgradeDue config ⟨f, s⟩ = false)
        (ok : applySignedBlock config checks engine s signed true = .ok t),
        run.Contains (.block engine signed current ok) →
        builderPaymentBidValue i (signed.message.body.signedExecutionPayloadBid h).message ≠ 0 →
        ∃ b', getBuilder s h i = .ok b' ∧ b'.executionAddress = b.executionAddress ∧
          (f < .pq → b'.pubkey = b.pubkey) ∧
          verifyExecutionPayloadBidSignature config checks s h
            (signed.message.body.signedExecutionPayloadBid h) = .ok true) := by
  have cs := run.chainSteps
  have fx := before.paymentFacts positive twoSlots genesis
    (fun _ => Nat.le_trans (registryGrows_of_chainSteps cs) validatorsFit)
    (fun g => Nat.le_trans (buildersGrowAcross_of_chainSteps cs g gloas') buildersFit)
  have start : StakeTracked i b b.balance.toNat
      (pendingBuilderTotal x.state gloas i + lateBidValue x.state gloas i) x :=
    fun _ => ⟨b, found, rfl, staying, fun _ => rfl, by rw [builderBalance_of_getBuilder found]⟩
  rcases (stakeOutcome_of_run positive twoSlots run gloas fx start validatorsFit fun _ =>
      buildersFit).2 with
    ⟨f, h, s, t, E, B, due, ok, b', q, e, a, k, r, m, r1, r2⟩ | q | ⟨tr, sg⟩
  · exact .inl ⟨f, h, s, t, E, B, due, ok, b', q, e, a, k, r, m, r1.trans a, r2⟩
  · exact .inr (.inl q)
  · obtain ⟨b', e, a, w, k, n⟩ := tr gloas'
    rw [builderBalance_of_getBuilder e] at n
    exact .inr (.inr ⟨⟨b', e, a, w, k, by rw [Nat.add_assoc b'.balance.toNat]; exact n⟩, sg⟩)

end EthLib.Consensus
