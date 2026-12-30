module

public import EthLib.Execution.Proofs.Rpc.Estimate
import EthLib.Execution.Proofs.Rpc.Call
import EthLib.Execution.Proofs.Evm.Call.MessageCall
import EthLib.Execution.Proofs.Evm.Precompiles.Table
import EthLib.Execution.Proofs.Transactions.Process
import EthLib.Execution.Proofs.Transactions.Settlement
import EthLib.Execution.Proofs.Transactions.Validity

/-!
# Proofs: the least gas limit for a direct call to a precompile

EthLib's search finds the minimum when the call at its upper limit succeeds.

The [cap][cap] limits the search and the [calldata floor][floor] sets a lower bound on the answer.

[cap]: https://github.com/ethereum/execution-apis/blob/074c220c6a19b89f5c75642c23a44e036c35a60c/src/eth/execute.yaml#L81-L86
[floor]: https://eips.ethereum.org/EIPS/eip-7623#specification
-/

public section

namespace EthLib.Execution.Rpc.ChainView

open EthLib.Base
open EthLib.Execution.Evm
open EthLib.Execution.Evm.GasCosts (TX_MAX_GAS_LIMIT)
open EthLib.Execution.State (TransactionState)
open EthLib.Execution.Transactions

variable {fork : Fork} {a : Address}

/-- The precompile runs before the observer can see any opcode. -/
private theorem frame_ok_iff
    -- The message at frame entry and its initial state and substate.
    {m : Message fork} {st : TransactionState} {sub : Substate} {addr : Nat}
    -- The message moves no ether.
    (hz : m.value = 0)
    -- The fork has a precompile at this address.
    (ha : Precompiles.isPrecompile fork addr = true)
    -- The message selects that address.
    (haddr : precompileAddress fork m = some addr)
    -- The message enables precompiles.
    (hon : m.disablePrecompiles = false) :
    -- The frame ends without error exactly when the table returns data.
    (processMessageWith (M := Except EvmError) fork hashGuard m st sub m.gas (Nat.le_refl _)).map
        (fun endFrame => endFrame.val.error) = .ok none ↔
      ∃ out, Precompiles.run fork addr m.calldata m.gas = some (.ok out) := by
  rw [processMessageWith.eq_def]
  simp only [haddr, hz, ne_eq, not_true_eq_false, and_false, ↓reduceIte, hon,
    Bool.false_eq_true, pure_bind]
  obtain ⟨result, hr⟩ := Option.isSome_iff_exists.mp
    ((Precompiles.run_isSome_iff fork _ m.calldata m.gas).mpr ha)
  -- An active precompile always runs, but the table can reject its input.
  split <;> rename_i hrun
  all_goals
    cases result with
    | error e =>
      simp [runPrecompile, startFrame, GasMeter.gasLeft, hr] at hrun <;>
        cases hrun <;>
        simp [hr, pure, Except.pure, Except.map, Functor.map, rollbackOnError, exceptionalHalt]
    | ok out =>
      -- Table success also guarantees that the meter can pay the price.
      obtain ⟨cost, hp, hle⟩ := Precompiles.run_ok_price hr
      simp [runPrecompile, startFrame, GasMeter.gasLeft, GasMeter.charge, hr, hp,
        Nat.not_lt.mpr hle] at hrun <;>
        cases hrun <;>
        simp [hr, pure, Except.pure, Except.map, Functor.map, rollbackOnError]

/-- A direct call with no value or authorizations runs the precompile on the message gas. -/
private theorem precompile_run_iff
    -- The message, its initial state and substate, and the accounts with a paid write.
    {m : Message fork} {st : TransactionState} {sub : Substate} {paid : Std.ExtTreeSet Address}
    -- The chain identifier.
    {chain : Nat}
    -- The message is a call to the recipient.
    (hto : m.target = some a)
    -- The message moves no ether.
    (hz : m.value = 0)
    -- The recipient has an active precompile.
    (ha : Precompiles.isPrecompile fork a.toU256.toNat = true)
    -- The message selects that address.
    (haddr : precompileAddress fork m = some a.toU256.toNat)
    -- The message enables precompiles.
    (hon : m.disablePrecompiles = false)
    -- The recipient does not delegate.
    (hd : ∀ code, st.getCode (st.getAccount a).codeHash = .ok code →
      delegatedAddress code = none) :
    -- The observed message succeeds exactly when both conditions hold.
    (∃ o, processMessageCallWith (Meter := Nat) (M := Except EvmError) hashGuard chain m st sub
      [] paid = .ok o ∧ o.error = none) ↔
      -- The first frame can read the code.
      (∃ code, st.getCode (st.getAccount a).codeHash = .ok code) ∧
      -- The table returns data on the message input.
      ∃ out, Precompiles.run fork a.toU256.toNat m.calldata m.gas = some (.ok out) := by
  unfold processMessageCallWith
  cases hc : st.getCode (st.getAccount a).codeHash with
  | error e =>
    have fail : prepareFirstFrame (Meter := Nat) chain m st sub [] paid =
        .error (.state e, st.recordAccountRead a) := by
      simp [prepareFirstFrame, hto, hz, applyAuthorizations, TransactionState.getAccountCode,
        hc, bind, Except.bind, pure, Except.pure, Except.mapError]
    simp [fail, EvmError.aborts, throw, throwThe, MonadExceptOf.throw]
  | ok code =>
    rw [prepareFirstFrame_of_value_eq_zero hto hz hc (fun _ => hd code hc)]
    have hpre : precompileAddress fork { m with code } = some a.toU256.toNat := haddr
    simp only [hto, FirstFrame.ofMeter, GasMeter.gasHeld, GasMeter.commit, GasMeter.start,
      pure_bind]
    have he := frame_ok_iff (st := st.recordAccountRead a) (sub := sub) (m := { m with code })
      hz ha hpre hon
    dsimp only at he
    rw [← he]
    cases processMessageWith (M := Except EvmError) fork hashGuard { m with code }
      (st.recordAccountRead a) sub m.gas (Nat.le_refl _) <;>
      simp [bind, Except.bind, pure, Except.pure, Except.map, error_ofFrame]

variable {v : ChainView} {tx : GenericTransaction} {p : BlockParam} {c : CallChoices}
  {r : BlockRecord} {g : Nat}

/-- Raising the sender's nonce preserves the code, even for a call to the sender. -/
private theorem code_after_nonce {st st' : TransactionState} {sender : Address}
    (hi : st.incrementNonce fork sender = .ok st') (a : Address) :
    st'.getCode (st'.getAccount a).codeHash = st.getCode (st.getAccount a).codeHash := by
  have ha := TransactionState.getAccount_incrementNonce hi
  unfold TransactionState.incrementNonce at hi
  rw [TransactionState.getCode_modifyState hi]
  by_cases he : a = sender
  · rw [he, ha.1]
  · simp only [TransactionState.getAccount, ha.2 a he]

/-- The state of a call starts with the code of the resolved block. -/
private theorem initial_code (r : BlockRecord) (a : Address) (code : ByteArray) :
    let st := TransactionState.ofBlock
      { preState := r.postState, accountWrites := ∅,
        storageWrites := ∅, codeWrites := ∅, storageClears := ∅ }
    st.getCode (st.getAccount a).codeHash = .ok code ↔ r.code a = .ok code := by
  simp [TransactionState.getAccount, TransactionState.getAccountOptional,
    TransactionState.ofBlock, TransactionState.getCode, State.State.getCode, BlockRecord.account,
    BlockRecord.code, mapError_ok_iff]
  split <;> simp_all

/-- Conversion at the upper limit supplies every check for conversion at a smaller limit. -/
private theorem convert_le {chain : UInt64} {nonce upper : Nat} {t : Transaction}
    (ht : tx.toTransaction chain nonce upper 0 = .ok t) (hg : g ≤ upper) :
    ∃ t', tx.toTransaction chain nonce g 0 = .ok t' := by
  obtain ⟨k, hk, h1, h2, h3, h4, h5, hc, hto, hn, hu, rest⟩ :=
    exists_toTransaction_eq_ok_iff.mp ⟨t, ht⟩
  exact exists_toTransaction_eq_ok_iff.mpr
    ⟨k, hk, h1, h2, h3, h4, h5, hc, hto, hn, Nat.lt_of_le_of_lt hg hu, rest⟩

/-- Lowering the limit can change the gas check and the gas sent to the precompile. -/
private theorem completes_precompile_iff {t : Transaction}
    -- The block parameter resolves.
    (hr : v.resolve p = .ok (some r))
    -- The call uses the block header.
    (henv : c.environment v r = v.headerEnvironment r)
    -- The estimate cap applies.
    (hf : .fusaka ≤ r.fork ∧ r.fork < .glamsterdam)
    -- The request names a recipient.
    (hto : tx.to = some a)
    -- The precompile is active.
    (ha : Precompiles.isPrecompile r.fork a.toU256.toNat = true)
    -- The recipient does not delegate.
    (hd : ∀ code, r.code a = .ok code → delegatedAddress code = none)
    -- The request moves no value.
    (hz : tx.value.getD 0 = 0)
    -- No gas fee is specified.
    (hfee : tx.namesFee = false)
    -- The request has no blob hashes.
    (hb : tx.blobVersionedHashes = none)
    -- The request has no blob fee cap.
    (hbf : tx.maxFeePerBlobGas = none)
    -- The request has no authorization list.
    (hau : tx.authorizationList = none)
    -- The nonce can rise.
    (hn : (r.account (tx.sender.getD c.sender)).nonce < State.MAX_NONCE)
    -- The request converts at this limit.
    (ht : { tx with type := none }.toTransaction (v.headerEnvironment r).blockEnv.chainId
      (r.account (tx.sender.getD c.sender)).nonce.toNat g 0 = .ok t) :
    -- Preparation needs the minimum gas.
    v.Completes tx p c g ↔
      minimumGas r.fork (tx.sender.getD c.sender) t ≤ g ∧
      -- The first frame needs the recipient's code.
      (∃ code, r.code a = .ok code) ∧
      -- The precompile gets the gas past the intrinsic charge.
      ∃ out, Precompiles.run r.fork a.toU256.toNat (tx.input.getD .empty)
        (g - intrinsicGas r.fork (tx.sender.getD c.sender) t) = some (.ok out) := by
  let sender := tx.sender.getD c.sender
  let st := TransactionState.ofBlock
    { preState := r.postState, accountWrites := ∅, storageWrites := ∅,
      codeWrites := ∅, storageClears := ∅ }
  have acc : st.getAccount sender = r.account sender := by
    simp [st, TransactionState.getAccount, TransactionState.getAccountOptional,
      TransactionState.ofBlock, BlockRecord.account]
  obtain ⟨st', hi⟩ := TransactionState.incrementNonce_isOk r.fork st sender
  have hread (code) : st'.getCode (st'.getAccount a).codeHash = .ok code ↔
      r.code a = .ok code := by
    rw [code_after_nonce hi]
    exact initial_code r a code
  -- By Fusaka every transaction type that the conversion can produce is active.
  have active : t.type.since ≤ r.fork :=
    (type_since_le_iff_of_toTransaction_eq_ok (tx := tx) ht).mpr
      ⟨fun _ => Nat.le_trans (by decide : Fork.berlin ≤ .fusaka) hf.1,
       fun _ => Nat.le_trans (by decide : Fork.london ≤ .fusaka) hf.1,
       fun _ => Nat.le_trans (by decide : Fork.dencun ≤ .fusaka) hf.1,
       fun _ => Nat.le_trans (by decide : Fork.pectra ≤ .fusaka) hf.1⟩
  have to := (to_of_toTransaction_eq_ok ht).trans hto
  have val : t.value = 0 := BitVec.eq_of_toNat_eq ((value_of_toTransaction_eq_ok ht).trans hz)
  have auth : t.authorizations = [] := by
    simpa [hau] using authorizations_of_toTransaction_eq_ok ht
  have fee : { tx with type := none, gas := some g }.namesFee = false := hfee
  have conv : { tx with type := none, gas := some g }.toTransaction
      (v.headerEnvironment r).blockEnv.chainId (r.account sender).nonce.toNat g 0 = .ok t := ht
  dsimp only [st, sender] at acc hi conv
  have he : (v.headerEnvironment r).fork = r.fork := rfl
  -- With no fee and zero value, only the gas check remains after conversion.
  simp only [Completes, runCall_eq_ok, prepareCall, ofBlock, hr, ok_bind, henv]
  simp only [prepareCallIn, fee, Bool.false_eq_true, ↓reduceIte, Option.getD_some, acc, conv]
  simp [hb, hbf, ensure, he, active, hn, val, messageTarget, to, hi, bind, Except.bind,
    Except.mapError, pure, Except.pure]
  by_cases hg : minimumGas r.fork (tx.sender.getD c.sender) t ≤ g
  · -- Before Glamsterdam all the gas past the intrinsic charge goes to the message.
    have hfork : ¬r.fork ≥ .glamsterdam := Nat.not_le_of_lt hf.2
    simp [hg, headerEnvironment, transactionStart, transactionMessage_eq, allocateGas_of_lt hf.2,
      gas_of_toTransaction_eq_ok ht, data_of_toTransaction_eq_ok ht, to, val,
      bind, Except.bind, pure, Except.pure, and_assoc, exists_and_left]
    simp only [CallSetup.run, CallSetup.runWith, withForkMeter, hfork, ↓reduceIte, auth]
    rw [precompile_run_iff (a := a) rfl rfl ha
      (precompileAddress_of_precompiles rfl rfl ha) rfl (fun code hc => hd code ((hread _).mp hc))]
    simp only [hread]
  · simp [hg]

/-- A prepared call without fees uses the sender's nonce and a fee cap of zero. -/
private theorem conversion_of_prepare {s : CallSetup}
    -- The parameter names the block.
    (hr : v.resolve p = .ok (some r))
    -- The call uses its header.
    (henv : c.environment v r = v.headerEnvironment r)
    -- The request names no fee.
    (hfee : tx.namesFee = false)
    -- The call prepares with an explicit gas limit.
    (hs : v.prepareCall { tx with gas := some g } p c = .ok s) :
    -- Conversion gives the very transaction that the call prepares.
    { tx with type := none }.toTransaction (v.headerEnvironment r).blockEnv.chainId
      (r.account (tx.sender.getD c.sender)).nonce.toNat g 0 = .ok s.transaction := by
  have fee : { tx with type := none, gas := some g }.namesFee = false := hfee
  simp only [prepareCall, ofBlock, hr, ok_bind, henv] at hs
  simp only [prepareCallIn, fee, Bool.false_eq_true, ↓reduceIte, Option.getD_some,
    bind, Except.bind] at hs
  -- Only the successful branches can produce the prepared transaction.
  repeat' split at hs
  all_goals cases hs
  all_goals
    have ht := ‹GenericTransaction.toTransaction .. = .ok _›
    simp only [TransactionState.getAccount, TransactionState.getAccountOptional,
      TransactionState.ofBlock, BlockRecord.account, Std.ExtTreeMap.getElem?_empty] at ht ⊢
    exact ht

/-- Once the precompile succeeds, every gas budget that covers the price suffices. -/
private theorem runs_iff_price_le {addr cost : Nat} {data out : ByteArray}
    (hp : Precompiles.price fork addr data = some cost)
    (hu : Precompiles.run fork addr data cost = some (.ok out)) (gas : Nat) :
    (∃ result, Precompiles.run fork addr data gas = some (.ok result)) ↔ cost ≤ gas := by
  constructor
  · rintro ⟨_, h⟩
    obtain ⟨_, hp', hle⟩ := Precompiles.run_ok_price h
    cases hp.symm.trans hp'
    exact hle
  · intro enough
    rw [Precompiles.run_of_price_le hp enough]
    exact ⟨out, hu⟩

/-- The search returns the start of a positive interval that reaches its upper limit. -/
private theorem estimate_of_interval {upper least : Nat} {out : ByteArray}
    -- The estimator supplies an explicit upper limit.
    (hgas : v.estimateRequestGas tx.gas p = .ok (some upper))
    -- The call at that limit succeeds.
    (hu : v.ethCall { tx with gas := some upper } p c = .ok out)
    -- The threshold is positive.
    (hpos : 0 < least)
    -- Up to that limit the call completes exactly from the threshold on.
    (hinterval : ∀ g ≤ upper, v.Completes tx p c g ↔ least ≤ g) :
    -- The estimate equals the threshold.
    v.estimateGas tx p c = .ok least := by
  cases h : v.estimateGas tx p c with
  | error e =>
    have he := (estimateGas_eq_error_iff hgas).mp h
    rw [hu] at he
    contradiction
  | ok ans =>
    obtain ⟨hc, gas, s, hg, hs, hle⟩ := estimateGas_completes h
    cases hg.symm.trans hgas
    rw [prepareCall_gas_of_some hs rfl] at hle
    have lower := (hinterval ans hle).mp hc
    -- A larger answer would also complete with one gas less.
    have eq : ans = least := by
      rcases estimateGas_pred_not_completes h with small | short
      · omega
      · have := mt (hinterval (ans - 1) (by omega)).mpr short
        omega
    rw [eq]

/-- A direct precompile call that succeeds at the capped limit has an exact gas estimate. -/
theorem estimateGas_eq_of_precompile {out : ByteArray}
    -- The block parameter resolves to this block.
    (hr : v.resolve p = .ok (some r))
    -- The call uses its header environment.
    (henv : c.environment v r = v.headerEnvironment r)
    -- The estimate cap applies from Fusaka until Glamsterdam.
    (hf : .fusaka ≤ r.fork ∧ r.fork < .glamsterdam)
    -- The request calls the recipient directly.
    (hto : tx.to = some a)
    -- The fork has a precompile there.
    (ha : Precompiles.isPrecompile r.fork a.toU256.toNat = true)
    -- The recipient does not delegate.
    (hd : ∀ code, r.code a = .ok code → delegatedAddress code = none)
    -- No ether moves.
    (hz : tx.value.getD 0 = 0)
    -- The request omits the gas price, fee cap and priority fee.
    (hfee : tx.namesFee = false)
    -- It has no blob hashes.
    (hb : tx.blobVersionedHashes = none)
    -- It has no blob fee cap.
    (hbf : tx.maxFeePerBlobGas = none)
    -- It has no authorization list.
    (hau : tx.authorizationList = none)
    -- The call succeeds at the request or block limit capped at 2^24.
    (hu : v.ethCall
      { tx with gas := some (min TX_MAX_GAS_LIMIT (tx.gas.getD r.block.header.gasLimit)) } p c =
      .ok out) :
    -- The search uses that same upper limit.
    let upper := min TX_MAX_GAS_LIMIT (tx.gas.getD r.block.header.gasLimit)
    -- The call prepares at that limit.
    ∃ s cost, v.prepareCall { tx with gas := some upper } p c = .ok s ∧
      -- Conversion identifies the transaction whose data and access list set the charges.
      { tx with type := none }.toTransaction (v.headerEnvironment r).blockEnv.chainId
        (r.account (tx.sender.getD c.sender)).nonce.toNat upper 0 = .ok s.transaction ∧
      -- The precompile has this price for the input of the request.
      Precompiles.price r.fork a.toU256.toNat (tx.input.getD .empty) = some cost ∧
      -- The limit must cover the floor and leave the price after the intrinsic charge.
      let least := max (calldataFloor r.fork s.sender s.transaction)
        (intrinsicGas r.fork s.sender s.transaction + cost)
      -- Exactly the limits from that minimum through the upper limit complete.
      (∀ g ≤ upper, v.Completes tx p c g ↔ least ≤ g) ∧
      -- EthLib returns that minimum.
      v.estimateGas tx p c = .ok least := by
  let upper := min TX_MAX_GAS_LIMIT (tx.gas.getD r.block.header.gasLimit)
  obtain ⟨s, _, hs, -⟩ := ethCall_eq_ok_iff.mp hu
  have hn := prepareCall_nonce_lt hr hs
  have ht := conversion_of_prepare (tx := tx) hr henv hfee hs
  have atLimit {g : Nat} {t : Transaction} :=
    completes_precompile_iff (g := g) (t := t) hr henv hf hto ha hd hz hfee hb hbf hau hn
  -- The upper call supplies both a successful code read and a successful table run.
  have hc : v.Completes tx p c upper := completes_iff.mpr ⟨out, hu⟩
  obtain ⟨-, read, result, run⟩ := (atLimit ht).mp hc
  obtain ⟨cost, hp, enough⟩ := Precompiles.run_ok_price run
  rw [Precompiles.run_of_price_le hp enough] at run
  refine ⟨s, cost, hs, ht, hp, ?_⟩
  have sender := (prepareCall_message hr hs).2.1
  rw [sender]
  let who := tx.sender.getD c.sender
  let least := max (calldataFloor r.fork who s.transaction)
    (intrinsicGas r.fork who s.transaction + cost)
  have interval : ∀ g ≤ upper, v.Completes tx p c g ↔ least ≤ g := by
    intro g hg
    obtain ⟨t, ht'⟩ := convert_le ht hg
    rw [atLimit ht', and_iff_right read, runs_iff_price_le hp run]
    -- Changing the limit preserves every field that enters the two gas charges.
    have hpct : r.fork ≥ .pectra := Nat.le_trans (by decide : Fork.pectra ≤ .fusaka) hf.1
    simp only [minimumGas, hpct, ↓reduceIte, least, who, intrinsicGas_eq, calldataFloor,
      baseCost_of_lt_glamsterdam hf.2, data_of_toTransaction_eq_ok ht,
      data_of_toTransaction_eq_ok ht', to_of_toTransaction_eq_ok ht,
      to_of_toTransaction_eq_ok ht', authorizations_of_toTransaction_eq_ok ht,
      authorizations_of_toTransaction_eq_ok ht', accesses_of_toTransaction_eq_ok ht,
      accesses_of_toTransaction_eq_ok ht']
    omega
  refine ⟨interval, estimate_of_interval ?_ hu ?_ interval⟩
  · simp [estimateRequestGas, ofBlock, hr, hf, bind, Except.bind]
  · have h := TX_BASE_le_intrinsicGas hf.2 who s.transaction
    unfold GasCosts.TX_BASE at h
    change 0 < least
    unfold least
    omega

end EthLib.Execution.Rpc.ChainView
