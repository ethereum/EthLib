module

public import EthLib.Execution.Proofs.Evm.Call.Refund
public import EthLib.Execution.Proofs.Transactions.NoAccount
public import EthLib.Execution.Proofs.Transactions.Rebuild
public import EthLib.Execution.Proofs.Transactions.StorageAt
public import EthLib.Execution.Proofs.State.EmptyStorage

/-!
# Proofs: the refund counter that a transaction settles is never negative

The message of a transaction starts with no cleared slot, so its counter ends at least at zero.

That needs that each wipe of storage before its first frame runs hid only zero words.

It also needs every delegation indicator to come with a nonce.

For a run of a transaction, the wipes hide zeros when no empty account holds storage.

Source: [EIP-2200][eip2200], the refunds of net gas metering, and [EIP-7523][eip7523].

[eip2200]: https://eips.ethereum.org/EIPS/eip-2200#specification
[eip7523]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-7523.md#specification
-/

@[expose] public section

namespace EthLib.Execution.Transactions

open EthLib.Base
open EthLib.Execution.Evm
open EthLib.Execution.State
open EthLib.Cryptography.Hash.Keccak (keccak256)

variable {fork : Fork} {Meter : Type} [GasMeter Meter]

/-! ## States with no write of storage -/

/-- The transaction has written no word of storage yet. -/
def NoStorageWrite (tx : TransactionState) : Prop :=
  ∀ address key, tx.storageWrites.slot address key = none

/-- A transaction with no write has written no word of storage. -/
theorem noStorageWrite_ofBlock (block : BlockState) : NoStorageWrite (.ofBlock block) :=
  fun _ _ => by simp [TransactionState.ofBlock, StorageMap.slot]

/-- A change of an account writes no word of storage: it keeps the writes, or drops some. -/
theorem NoStorageWrite.modifyState {tx tx' : TransactionState} {address : Address}
    {f : Account → Except StateError Account} (hw : NoStorageWrite tx)
    (h : tx.modifyState fork address f = .ok tx') : NoStorageWrite tx' := by
  intro other key
  rcases storage_modifyState h with ⟨hs, -⟩ | ⟨-, hs, -⟩
  · rw [hs]
    exact hw other key
  · have := hw other key
    simp only [StorageMap.slot, hs, Std.ExtTreeMap.getElem?_erase] at this ⊢
    split <;> simp_all

/-- New code writes no word of storage. -/
theorem NoStorageWrite.setCode {tx tx' : TransactionState} {address : Address}
    {code : ByteArray} (hw : NoStorageWrite tx) (h : tx.setCode fork address code = .ok tx') :
    NoStorageWrite tx' := by
  dsimp only [TransactionState.setCode, TransactionState.storeCode] at h
  split at h <;>
  · refine NoStorageWrite.modifyState ?_ h
    exact fun a k => hw a k

/-- The purchase of gas writes no word of storage. -/
theorem NoStorageWrite.buyGas {env : BlockEnvironment fork} {state bought : TransactionState}
    {sender : Address} {tx : Transaction} {lifted : LiftedRules} (hw : NoStorageWrite state)
    (h : Transactions.buyGas env state sender tx lifted = .ok bought) : NoStorageWrite bought := by
  unfold Transactions.buyGas at h
  obtain ⟨mid, h1, h2⟩ := bind_ok_iff.mp h
  exact (hw.modifyState h1).modifyState h2

/-- The first frame of a message writes no word of storage. -/
theorem NoStorageWrite.prepareFirstFrame {chainId : Nat} {message : Message fork}
    {state : TransactionState} {substate : Substate} {auths : List Authorization}
    {paid : Std.ExtTreeSet Address} {first : FirstFrame fork Meter} (hw : NoStorageWrite state)
    (h : prepareFirstFrame (Meter := Meter) chainId message state substate auths paid =
      .ok first) :
    NoStorageWrite first.state :=
  rel_prepareFirstFrame (R := fun s s' => NoStorageWrite s → NoStorageWrite s') (fun _ => id)
    (fun hab hbc hw => hbc (hab hw)) (fun _ _ hw => hw) (fun h hw => hw.modifyState h)
    (fun h hw => hw.setCode h) h hw

/-! ## No cleared slot at the start -/

/-- Each storage that the transaction wiped held only zero words in the block state. -/
def WipesHideZeros (block : BlockState) (tx : TransactionState) : Prop :=
  ∀ address ∈ tx.storageClears, ∀ key, (TransactionState.ofBlock block).getStorage address key = 0

/-- On a rebuildable block state, each wipe of a state with the rebuild property hid zeros. -/
theorem _root_.EthLib.Execution.Evm.RebuildEnd.wipesHideZeros {block : BlockState}
    {tx : TransactionState} (valid : RebuildEnd fork block tx) (empty : Rebuildable block) :
    WipesHideZeros block tx :=
  -- A wipe is at an account with no nonce or code in the block, which holds no storage there.
  fun other hmem => empty.storage other (not_hasNonceOrCode_iff.mp (valid.clears other hmem)).1
    (not_hasNonceOrCode_iff.mp (valid.clears other hmem)).2

/-- A word before the transaction at an account it did not create is the word of the block state.
-/
theorem _root_.EthLib.Execution.Evm.RebuildState.getStorageOriginal_eq_ofBlock
    {block : BlockState} {tx : TransactionState} (valid : RebuildState fork block tx)
    {address : Address}
    (hcreated : address ∉ tx.createdAccounts) (key : Bytes32) :
    tx.getStorageOriginal address key =
      (TransactionState.ofBlock block).getStorage address key := by
  rw [← valid.blockState]
  simp only [TransactionState.getStorageOriginal, hcreated, ite_false]
  simp [TransactionState.getStorage, TransactionState.ofBlock, StorageMap.slot]
  rfl

/-- Under the rebuild property, a state with no write of storage has no cleared slot.

Each of its wipes must have hidden only zero words of the block state.

A word that was not zero before the transaction comes from the block, and no wipe hid it. -/
theorem clearedSlots_eq_empty {block : BlockState} {tx : TransactionState}
    (valid : RebuildState fork block tx) (hwipe : WipesHideZeros block tx)
    (hw : NoStorageWrite tx) :
    tx.clearedSlots = ∅ := by
  ext ⟨address, key⟩
  simp only [TransactionState.mem_clearedSlots, Finset.notMem_empty, iff_false, not_and]
  intro horig hzero
  -- The word before the transaction is the word of the block, at an account not created.
  have hcreated : address ∉ tx.createdAccounts := by
    intro hc
    simp [TransactionState.getStorageOriginal, hc] at horig
  have hblock := valid.getStorageOriginal_eq_ofBlock hcreated key
  -- With no write, the word now is the word of the block too.
  have hnow := valid.getStorage_of_slot_eq_none hwipe (hw address key)
  rw [hnow, ← hblock] at hzero
  exact horig hzero

/-- Under the rebuild property, a state with no write of storage counts no cleared slot.

Each of its wipes must have hidden only zero words of the block state. -/
theorem nonceOrCodeClearedSlots_eq_empty {block : BlockState} {tx : TransactionState}
    (valid : RebuildState fork block tx) (hwipe : WipesHideZeros block tx)
    (hw : NoStorageWrite tx) :
    nonceOrCodeClearedSlots tx = ∅ := by
  unfold nonceOrCodeClearedSlots nonceOrCodeSlots
  rw [clearedSlots_eq_empty valid hwipe hw]
  rfl

/-! ## The message -/

/-- A frame that ends the message of a transaction with no error has a counter of at least 0. -/
theorem prepareFirstFrame_refundCounter_nonneg_of_wipesHideZeros [LawfulGasMeter Meter]
    {block : BlockState} {chainId : Nat} {message : Message fork} {state : TransactionState}
    {substate : Substate} {auths : List Authorization} {paid : Std.ExtTreeSet Address}
    {first : FirstFrame fork Meter}
    (apart : .hegota ≤ fork → IndicatorsApart auths state)
    -- The state that the message starts from has the rebuild property on the block state.
    (valid : RebuildState fork block state)
    -- That state has written no word of storage.
    (hw : NoStorageWrite state)
    -- The caller has a positive nonce or holds code.
    (hcaller : HasNonceOrCode state message.caller)
    -- A call runs at its recipient.
    (htarget : ∀ target, message.target = some target → message.currentTarget = target)
    -- The substate starts with a counter of at least zero.
    (hsub : 0 ≤ substate.refundCounter)
    -- The preparation of the first frame succeeds with `first`.
    (hfirst : prepareFirstFrame (Meter := Meter) chainId message state substate auths paid =
      .ok first)
    -- Each wipe in the state of the first frame hid only zero words of the block state.
    (hwipe : WipesHideZeros block first.state) :
    -- For a call, a frame run from `first` that ends with no error has a counter of at least 0.
    (∀ ended, message.target ≠ none →
      processMessage fork first.message first.state first.substate first.meter first.held =
        .ok ended →
      ended.val.error = none → 0 ≤ ended.val.substate.refundCounter) ∧
    -- The same holds for a creation, whose frame runs its init code from `first`.
    (∀ ended, message.target = none →
      processCreateMessage fork first.message first.state first.substate first.meter
        first.held = .ok ended →
      ended.val.error = none → 0 ≤ ended.val.substate.refundCounter) := by
  have hsub' : 0 ≤ first.substate.refundCounter := by
    rw [refundCounter_prepareFirstFrame hfirst]
    exact hsub
  by_cases hfork : fork < .istanbul
  · -- Before Istanbul, no write lowers the counter.
    exact ⟨fun _ _ h hok =>
        hsub'.trans (processMessage_refundCounter_le_of_lt_istanbul hfork h hok),
      fun _ _ h hok =>
        hsub'.trans (processCreateMessage_refundCounter_le_of_lt_istanbul hfork h hok)⟩
  -- From Istanbul, the first frame has no cleared slot, and the counter pays for those it adds.
  have hsd : .spuriousDragon ≤ fork := Nat.le_trans (by decide) (Nat.not_lt.mp hfork)
  obtain ⟨vfirst, -, hdep, hcode⟩ :=
    prepareFirstFrame_rebuildState apart valid hcaller htarget hfirst
  -- The first frame has no cleared slot, so no refund that a write can fill.
  have hzero : fillableRefund fork first.message.txEnv first.state = 0 :=
    fillableRefund_eq_zero
      (nonceOrCodeClearedSlots_eq_empty vfirst hwipe (hw.prepareFirstFrame hfirst))
  refine ⟨fun ended hne h hok => ?_, fun ended hnone h hok => ?_⟩
  · -- A call runs the code of its target, which holds that code.
    have home : .hegota ≤ fork → first.message.code.size ≠ 0 →
        CodeOrCreated first.state first.message.currentTarget := by
      obtain ⟨t, ht⟩ := Option.ne_none_iff_exists'.mp hne
      exact fun _ hs => .inl (codeHash_prepareFirstFrame (by rw [ht, htarget t ht]) hfirst hs)
    have := processMessage_clearedRefund_le hsd (hcode hne) home h hok
    have := fillableRefund_nonneg first.message.txEnv ended.val.state
    omega
  · -- A creation goes to an address with no nonce or code.
    have hnc : ¬HasNonceOrCode first.state first.message.currentTarget := by
      obtain ⟨hn, hc⟩ := TransactionState.accountDeployable_eq_true_iff.mp (hdep hnone)
      exact fun h => h.elim (fun h1 => absurd (hn ▸ h1) (by decide)) (fun h2 => h2 hc)
    have := processCreateMessage_clearedRefund_le hsd hnc h hok
    have := fillableRefund_nonneg first.message.txEnv ended.val.state
    omega

/-- A frame that ends the message of a transaction with no error has a counter of at least 0. -/
theorem prepareFirstFrame_refundCounter_nonneg [LawfulGasMeter Meter] {block : BlockState}
    {chainId : Nat} {message : Message fork} {state : TransactionState} {substate : Substate}
    {auths : List Authorization} {paid : Std.ExtTreeSet Address} {first : FirstFrame fork Meter}
    (apart : .hegota ≤ fork → IndicatorsApart auths state)
    -- The state that the message starts from has the rebuild property on the block state.
    (valid : RebuildState fork block state)
    -- The block state can be rebuilt, which 28 mainnet accounts break.
    (empty : Rebuildable block)
    -- The state that the message starts from has written no word of storage.
    (hw : NoStorageWrite state)
    -- The caller has a positive nonce or holds code.
    (hcaller : HasNonceOrCode state message.caller)
    -- A call runs at its recipient.
    (htarget : ∀ target, message.target = some target → message.currentTarget = target)
    -- The substate starts with a counter of at least zero.
    (hsub : 0 ≤ substate.refundCounter)
    -- The preparation of the first frame succeeds with `first`.
    (hfirst : prepareFirstFrame (Meter := Meter) chainId message state substate auths paid =
      .ok first) :
    -- For a call, a frame run from `first` that ends with no error has a counter of at least 0.
    (∀ ended, message.target ≠ none →
      processMessage fork first.message first.state first.substate first.meter first.held =
        .ok ended →
      ended.val.error = none → 0 ≤ ended.val.substate.refundCounter) ∧
    -- The same holds for a creation, whose frame runs its init code from `first`.
    (∀ ended, message.target = none →
      processCreateMessage fork first.message first.state first.substate first.meter
        first.held = .ok ended →
      ended.val.error = none → 0 ≤ ended.val.substate.refundCounter) :=
  have vfirst := (prepareFirstFrame_rebuildState apart valid hcaller htarget hfirst).1
  prepareFirstFrame_refundCounter_nonneg_of_wipesHideZeros apart valid hw hcaller htarget hsub
    hfirst (vfirst.wipesHideZeros empty)

/-- The message of a transaction that succeeds settles the refund of its frame, with no clamp. -/
theorem processMessageCall_refundCounter_nonneg_of_wipesHideZeros [LawfulGasMeter Meter]
    {block : BlockState} {chainId : Nat} {message : Message fork} {state : TransactionState}
    {substate : Substate} {auths : List Authorization} {paid : Std.ExtTreeSet Address}
    {output : CallOutput}
    (apart : .hegota ≤ fork → IndicatorsApart auths state)
    -- The state that the message starts from has the rebuild property on the block state.
    (valid : RebuildState fork block state)
    -- That state has written no word of storage.
    (hw : NoStorageWrite state)
    -- The caller has a positive nonce or holds code.
    (hcaller : HasNonceOrCode state message.caller)
    -- A call runs at its recipient.
    (htarget : ∀ target, message.target = some target → message.currentTarget = target)
    -- The substate starts with a counter of at least zero.
    (hsub : 0 ≤ substate.refundCounter)
    -- Each wipe in the state of the first frame hid only zero words of the block state.
    (hwipe : ∀ first, prepareFirstFrame (Meter := Meter) chainId message state substate auths
      paid = .ok first → WipesHideZeros block first.state)
    -- The message call gives `output`.
    (h : processMessageCall (Meter := Meter) chainId message state substate auths paid =
      .ok output)
    -- That output carries no error.
    (hok : output.error = none) :
    -- There is a first frame, and a final frame that holds at most the gas of the first message.
    ∃ (first : FirstFrame fork Meter) (ended : {evm : Evm fork Meter //
        GasMeter.gasHeld evm.gas ≤ first.message.gas}),
      -- The preparation of the first frame succeeds with `first`.
      prepareFirstFrame (Meter := Meter) chainId message state substate auths paid =
        .ok first ∧
      -- A creation runs its init code from `first` to `ended`, and a call runs its code.
      (if message.target = none then
        processCreateMessage fork first.message first.state first.substate first.meter
          first.held = .ok ended
      else
        processMessage fork first.message first.state first.substate first.meter first.held =
          .ok ended) ∧
      -- The refund is the counter of `ended`, plus the refund of the authorizations for a call.
      (output.refund : Int) =
        (if message.target = none then 0 else first.refund) + ended.val.substate.refundCounter ∧
      -- That counter is at least zero.
      0 ≤ ended.val.substate.refundCounter := by
  rw [processMessageCall_unfold] at h
  rcases hfirst : prepareFirstFrame (Meter := Meter) chainId message state substate auths paid
    with ⟨e, read⟩ | first
  · -- A halt before the first frame ends with an error.
    rw [hfirst] at h
    dsimp only at h
    split at h
    · cases h
    · cases h
      simp [CallOutput.ofHalt] at hok
  rw [hfirst] at h
  dsimp only at h
  obtain ⟨hcall, hcreate⟩ :=
    prepareFirstFrame_refundCounter_nonneg_of_wipesHideZeros apart valid hw hcaller htarget hsub
      hfirst (hwipe first hfirst)
  -- A frame that succeeds passes on its counter, which is not negative.
  have hframe : ∀ (evm : Evm fork Meter) (refund : Nat) (touched : Std.ExtTreeSet Address),
      (CallOutput.ofFrame evm refund touched).error = none →
        evm.error = none ∧ ((CallOutput.ofFrame evm refund touched).refund : Int) =
          refund + evm.substate.refundCounter.toNat := by
    intro evm refund touched hok
    have he : evm.error = none := by rwa [error_ofFrame] at hok
    refine ⟨he, ?_⟩
    simp [ofFrame_of_ok he]
  split at h
  · rename_i hnone
    obtain ⟨ended, hrun, h⟩ := bind_ok_iff.mp h
    cases h
    obtain ⟨herr, hrefund⟩ := hframe _ _ _ hok
    have hpos := hcreate ended hnone hrun herr
    refine ⟨first, ended, rfl, by simpa [hnone] using hrun, ?_, hpos⟩
    rw [hrefund, Int.toNat_of_nonneg hpos]
    simp [hnone]
  · rename_i target hsome
    obtain ⟨ended, hrun, h⟩ := bind_ok_iff.mp h
    cases h
    obtain ⟨herr, hrefund⟩ := hframe _ _ _ hok
    have hne : message.target ≠ none := by simp [hsome]
    have hpos := hcall ended hne hrun herr
    refine ⟨first, ended, rfl, by simpa [hsome] using hrun, ?_, hpos⟩
    rw [hrefund, Int.toNat_of_nonneg hpos]
    simp [hsome]

/-- The message of a transaction that succeeds settles the refund of its frame, with no clamp. -/
theorem processMessageCall_refundCounter_nonneg [LawfulGasMeter Meter] {block : BlockState}
    {chainId : Nat} {message : Message fork} {state : TransactionState} {substate : Substate}
    {auths : List Authorization} {paid : Std.ExtTreeSet Address} {output : CallOutput}
    (apart : .hegota ≤ fork → IndicatorsApart auths state)
    -- The state that the message starts from has the rebuild property on the block state.
    (valid : RebuildState fork block state)
    -- The block state can be rebuilt, which 28 mainnet accounts break.
    (empty : Rebuildable block)
    -- The state that the message starts from has written no word of storage.
    (hw : NoStorageWrite state)
    -- The caller has a positive nonce or holds code.
    (hcaller : HasNonceOrCode state message.caller)
    -- A call runs at its recipient.
    (htarget : ∀ target, message.target = some target → message.currentTarget = target)
    -- The substate starts with a counter of at least zero.
    (hsub : 0 ≤ substate.refundCounter)
    -- The message call gives `output`.
    (h : processMessageCall (Meter := Meter) chainId message state substate auths paid =
      .ok output)
    -- That output carries no error.
    (hok : output.error = none) :
    -- There is a first frame, and a final frame that holds at most the gas of the first message.
    ∃ (first : FirstFrame fork Meter) (ended : {evm : Evm fork Meter //
        GasMeter.gasHeld evm.gas ≤ first.message.gas}),
      -- The preparation of the first frame succeeds with `first`.
      prepareFirstFrame (Meter := Meter) chainId message state substate auths paid =
        .ok first ∧
      -- A creation runs its init code from `first` to `ended`, and a call runs its code.
      (if message.target = none then
        processCreateMessage fork first.message first.state first.substate first.meter
          first.held = .ok ended
      else
        processMessage fork first.message first.state first.substate first.meter first.held =
          .ok ended) ∧
      -- The refund is the counter of `ended`, plus the refund of the authorizations for a call.
      (output.refund : Int) =
        (if message.target = none then 0 else first.refund) + ended.val.substate.refundCounter ∧
      -- That counter is at least zero.
      0 ≤ ended.val.substate.refundCounter :=
  processMessageCall_refundCounter_nonneg_of_wipesHideZeros apart valid hw hcaller htarget hsub
    (fun _ hfirst =>
      (prepareFirstFrame_rebuildState apart valid hcaller htarget hfirst).1.wipesHideZeros empty)
    h hok

/-- The state of a transaction after it buys its gas is ready for its message. -/
theorem buyGas_refundReady {env : BlockEnvironment fork} {block : BlockState}
    {sender : Address} {tx : Transaction} {bought : TransactionState}
    -- Each code read in the block state before it has its hash.
    (code : ∀ hash code, (TransactionState.ofBlock block).getCode hash = .ok code →
      keccak256 code = hash)
    -- That state holds no delegation indicator at an account with nonce 0.
    (delegations : DelegationsHaveNonce fork (.ofBlock block))
    -- The nonce of the sender is not the greatest nonce of EIP-2681.
    (guard : ((TransactionState.ofBlock block).getAccount sender).nonce ≠ MAX_NONCE)
    -- The sender buys the gas on the block state, which gives the state `bought`.
    (h : buyGas env (.ofBlock block) sender tx = .ok bought) :
    RebuildState fork block bought ∧ NoStorageWrite bought ∧ HasNonceOrCode bought sender := by
  obtain ⟨vb, -, hnonce⟩ := buyGas_rebuildState (RebuildState.ofBlock code delegations) guard h
  exact ⟨vb, (noStorageWrite_ofBlock block).buyGas h, .inl hnonce⟩

/-- A run of a transaction meets the hypotheses on the start of its message. -/
theorem TransactionRun.refundReady [LawfulGasMeter Meter] {env : BlockEnvironment fork}
    {block : BlockState} {included : Included} {tx : Transaction} {out : TransactionOutput}
    {target : Address} {bought : TransactionState} {message : Message fork}
    {output : CallOutput} {settled : TransactionState}
    -- Each code read in its block state has its hash.
    (code : ∀ hash code, (TransactionState.ofBlock block).getCode hash = .ok code →
      keccak256 code = hash)
    -- That state holds no delegation indicator at an account with nonce 0.
    (delegations : DelegationsHaveNonce fork (.ofBlock block))
    -- The nonce of the sender is not the greatest nonce of EIP-2681.
    (guard : ((TransactionState.ofBlock block).getAccount included.sender).nonce ≠ MAX_NONCE)
    -- The transaction runs on the block state, with the target, states, message and output named.
    (h : TransactionRun Meter env block included tx out target bought message output settled) :
    RebuildState fork block bought ∧ NoStorageWrite bought ∧ HasNonceOrCode bought message.caller ∧
      -- A call runs at its recipient.
      (∀ t, message.target = some t → message.currentTarget = t) ∧
      -- The substate that the message starts with has a counter of 0.
      (startSubstate fork env.coinbase included.sender target tx).refundCounter = 0 := by
  obtain ⟨vb, hcaller, htarget⟩ := h.messageReady code delegations guard
  exact ⟨vb, (noStorageWrite_ofBlock block).buyGas h.2.1, hcaller, htarget, rfl⟩

/-! ## The wipes of a transaction -/

/-- No account that is empty in the block state holds a nonzero word of storage.

An empty account has nonce 0, no code and balance 0. -/
def EmptyAccountsHoldNoStorage (block : BlockState) : Prop :=
  (TransactionState.ofBlock block).EmptyAccountsHoldNoStorage

/-- A rebuildable block state holds no storage at an empty account. -/
theorem _root_.EthLib.Execution.State.Rebuildable.emptyAccountsHoldNoStorage {block : BlockState}
    (empty : Rebuildable block) : EmptyAccountsHoldNoStorage block :=
  fun address hempty => empty.storage address hempty.1 hempty.2.1

/-- Each storage that a first frame of a run wipes held only zeros, or is at an empty account. -/
theorem TransactionRun.wipes [LawfulGasMeter Meter] {env : BlockEnvironment fork}
    {block : BlockState} {included : Included} {tx : Transaction} {out : TransactionOutput}
    {target : Address} {bought : TransactionState} {message : Message fork}
    {output : CallOutput} {settled : TransactionState} {chainId reservoir : Nat}
    {substate : Substate} {auths : List Authorization} {paid : Std.ExtTreeSet Address}
    {first : FirstFrame fork Meter}
    -- Each code read in its block state has its hash.
    (code : ∀ hash code, (TransactionState.ofBlock block).getCode hash = .ok code →
      keccak256 code = hash)
    -- That state holds no delegation indicator at an account with nonce 0.
    (delegations : DelegationsHaveNonce fork (.ofBlock block))
    -- From Hegotá, no code there collides with an indicator of the list.
    (apart : .hegota ≤ fork → IndicatorsApart auths (.ofBlock block))
    -- The nonce of the sender is not the greatest nonce of EIP-2681.
    (guard : ((TransactionState.ofBlock block).getAccount included.sender).nonce ≠ MAX_NONCE)
    -- The transaction runs on the block state, with the target, states, message and output named.
    (h : TransactionRun Meter env block included tx out target bought message output settled)
    -- `first` is a first frame of the message from `bought`, whatever its other arguments.
    (hfirst : prepareFirstFrame (Meter := Meter) chainId { message with reservoir } bought
      substate auths paid = .ok first)
    -- The state of that frame wipes the storage at `address`.
    {address : Address} (hmem : address ∈ first.state.storageClears) :
    -- Every word of that storage is 0 in the block state.
    (∀ key, (TransactionState.ofBlock block).getStorage address key = 0) ∨
      -- Or the account is empty in the block state: nonce 0, no code and balance 0.
      TransactionState.EmptyAt address (.ofBlock block) := by
  obtain ⟨vb, hcaller, htarget⟩ := h.messageReady code delegations guard
  -- The account has no code in the block state, since the state of the frame wipes it.
  have hnc := (prepareFirstFrame_rebuildState (message := { message with reservoir })
    (fun hf => (apart hf).buyGas h.2.1) vb hcaller htarget hfirst).1.clears address hmem
  obtain ⟨kb, -, hcode⟩ := keptOrWipedEmpty_buyGas (address := address) guard h.2.1
  have codeless : CodelessAtZero address bought auths := fun _ _ _ _ =>
    hcode.trans (not_hasNonceOrCode_iff.mp hnc).2
  obtain ⟨hkept | ⟨-, hempty⟩, -⟩ :=
    kb.trans (keptOrWipedEmpty_prepareFirstFrame hfirst codeless).1
  · -- The storage is as in the block state, and the frame reads 0 there, with no write.
    refine .inl fun key => ?_
    have hw := ((noStorageWrite_ofBlock block).buyGas h.2.1).prepareFirstFrame hfirst
      address key
    rw [← congrFun hkept key]
    simp [TransactionState.getStorage, hw, hmem]
  · exact .inr hempty

/-- The first frame of a run wipes only storages of zeros when no empty account holds storage. -/
theorem TransactionRun.wipesHideZeros [LawfulGasMeter Meter] {env : BlockEnvironment fork}
    {block : BlockState} {included : Included} {tx : Transaction} {out : TransactionOutput}
    {target : Address} {bought : TransactionState} {message : Message fork}
    {output : CallOutput} {settled : TransactionState} {chainId reservoir : Nat}
    {substate : Substate} {auths : List Authorization} {paid : Std.ExtTreeSet Address}
    {first : FirstFrame fork Meter}
    -- Each code read in its block state has its hash.
    (code : ∀ hash code, (TransactionState.ofBlock block).getCode hash = .ok code →
      keccak256 code = hash)
    -- That state holds no delegation indicator at an account with nonce 0.
    (delegations : DelegationsHaveNonce fork (.ofBlock block))
    -- From Hegotá, no code there collides with an indicator of the list.
    (apart : .hegota ≤ fork → IndicatorsApart auths (.ofBlock block))
    -- No account with nonce 0, no code and balance 0 holds storage there.
    (empty : EmptyAccountsHoldNoStorage block)
    -- The nonce of the sender is not the greatest nonce of EIP-2681.
    (guard : ((TransactionState.ofBlock block).getAccount included.sender).nonce ≠ MAX_NONCE)
    -- The transaction runs on the block state, with the target, states, message and output named.
    (h : TransactionRun Meter env block included tx out target bought message output settled)
    -- `first` is a first frame of the message from `bought`, whatever its other arguments.
    (hfirst : prepareFirstFrame (Meter := Meter) chainId { message with reservoir } bought
      substate auths paid = .ok first) :
    -- Each storage that the state of that frame wipes held only zero words in the block state.
    WipesHideZeros block first.state :=
  fun _ hmem => (h.wipes code delegations apart guard hfirst hmem).elim id (empty _)

/-- The message of a run that succeeds settles the counter of the frame that ends it, at least 0. -/
theorem TransactionRun.refundCounter_nonneg [LawfulGasMeter Meter] {env : BlockEnvironment fork}
    {block : BlockState} {included : Included} {tx : Transaction} {out : TransactionOutput}
    {target : Address} {bought : TransactionState} {message : Message fork}
    {output : CallOutput} {settled : TransactionState}
    -- Each code read in its block state has its hash.
    (code : ∀ hash code, (TransactionState.ofBlock block).getCode hash = .ok code →
      keccak256 code = hash)
    -- That state holds no delegation indicator at an account with nonce 0.
    (delegations : DelegationsHaveNonce fork (.ofBlock block))
    -- From Hegotá, no code there collides with an indicator of the transaction.
    (apart : .hegota ≤ fork → IndicatorsApart tx.authorizations (.ofBlock block))
    -- No account with nonce 0, no code and balance 0 holds storage there, which mainnet meets.
    (empty : EmptyAccountsHoldNoStorage block)
    -- The nonce of the sender is not the greatest nonce of EIP-2681.
    (guard : ((TransactionState.ofBlock block).getAccount included.sender).nonce ≠ MAX_NONCE)
    -- The transaction runs on the block state, with the target, states, message and output named.
    (h : TransactionRun Meter env block included tx out target bought message output settled)
    -- The output of the message call carries no error.
    (hok : output.error = none) :
    -- There is a first frame, and a final frame that holds at most the gas of the first message.
    ∃ (first : FirstFrame fork Meter) (ended : {evm : Evm fork Meter //
        GasMeter.gasHeld evm.gas ≤ first.message.gas}),
      -- The first frame from `bought`, with the start substate and the authorizations, is `first`.
      prepareFirstFrame (Meter := Meter) env.chainId.toNat
          { message with reservoir := (allocateGas fork tx included.intrinsicGas).reservoir }
          bought (startSubstate fork env.coinbase included.sender target tx) tx.authorizations
          (paidWrites included.sender target tx) = .ok first ∧
      -- A creation runs its init code from `first` to `ended`, and a call runs its code.
      (if message.target = none then
        processCreateMessage fork first.message first.state first.substate first.meter
          first.held = .ok ended
      else
        processMessage fork first.message first.state first.substate first.meter first.held =
          .ok ended) ∧
      -- The refund is the counter of `ended`, plus the refund of the authorizations for a call.
      (output.refund : Int) =
        (if message.target = none then 0 else first.refund) + ended.val.substate.refundCounter ∧
      -- That counter is at least zero.
      0 ≤ ended.val.substate.refundCounter := by
  obtain ⟨vb, hw, hcaller, htarget, hsub⟩ := h.refundReady code delegations guard
  exact processMessageCall_refundCounter_nonneg_of_wipesHideZeros
    (fun hf => (apart hf).buyGas h.2.1) vb hw
    hcaller htarget (Int.le_of_eq hsub.symm)
    (fun _ hfirst => h.wipesHideZeros code delegations apart empty guard hfirst) h.2.2.2.1 hok

end EthLib.Execution.Transactions
