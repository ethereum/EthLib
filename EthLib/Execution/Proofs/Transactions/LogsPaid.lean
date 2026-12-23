module

public import EthLib.Execution.Blocks.Receipt
public import EthLib.Execution.Proofs.Transactions.Unfold
public import EthLib.Execution.Proofs.Evm.Call.LogsPaid
public import EthLib.Execution.Proofs.Transactions.Replay
import EthLib.Execution.Proofs.Transactions.StateGasUsed

/-!
# Proofs: the logs of a transaction are paid for, so its receipt encodes

The logs of a transaction weigh at most a quarter of its gas, plus one transfer log of EIP-7708.

From Glamsterdam, the gas that its block counts for it pays for its logs and its intrinsic gas.

Both bounds hold at any price of logs that every LOG instruction pays, up to one transfer log.

With its gas limit and the gas it records below `2^64`, its receipt has an RLP encoding.

That removes one cause of failure of a receipt: a payload too long to encode.
-/

@[expose] public section

namespace EthLib.Execution.Transactions

open EthLib.Base
open EthLib.Execution.Evm
open EthLib.Execution.Blocks (Log Outcome Receipt encodeReceipt makeReceipt)
open EthLib.Serialization.Rlp (Codec)

variable {fork : Fork} {tx : Transaction}

/-- The first frame of a message holds at most its gas, when a commit raises no gas held. -/
private theorem gasHeld_prepareFirstFrame {Meter : Type} [GasMeter Meter] [LawfulGasMeter Meter]
    (hcommit : ∀ meter : Meter, GasMeter.gasHeld (GasMeter.commit meter) ≤ GasMeter.gasHeld meter)
    {chainId : Nat} {message : Message fork} {state : State.TransactionState}
    {substate : Substate} {auths : List Authorization} {paid : Std.ExtTreeSet Address}
    {first : FirstFrame fork Meter}
    (h : prepareFirstFrame chainId message state substate auths paid = .ok first) :
    GasMeter.gasHeld first.meter ≤ message.gas := by
  have := meter_prepareFirstFrame (Q := fun a b => GasMeter.gasHeld b ≤ GasMeter.gasHeld a)
    (fun _ => Nat.le_refl _) (fun h₁ h₂ => Nat.le_trans h₂ h₁)
    (fun h => by have := LawfulGasMeter.gasHeld_charge h; omega)
    (fun h => LawfulGasMeter.gasHeld_chargeState h) hcommit h
  rwa [LawfulGasMeter.gasHeld_start] at this

/-- The logs of a frame that ends keep the bound of the frame, and an error keeps no log. -/
private theorem weightOf_ofFrame (p : LogPrice) {Meter : Type} [GasMeter Meter]
    {evm : Evm fork Meter} {refund : Nat} {touched : Std.ExtTreeSet Address} :
    p.weightOf (CallOutput.ofFrame evm refund touched).logs.toList ≤
      p.weightOf evm.substate.logs.toList := by
  unfold CallOutput.ofFrame
  split
  · simp [LogPrice.weightOf]
  · exact Nat.le_refl _

/-- A message call halts with no log, or its first frame pays for its logs.

The gas that the first frame holds pays, at a price, for the logs and for the gas still held.

One transfer log may count beyond that gas. -/
private theorem processMessageCall_logs_cases (p : LogPrice) {Meter : Type} [GasMeter Meter]
    -- The meter obeys the laws of a gas meter.
    [LawfulGasMeter Meter]
    -- The inputs of the message call and its output.
    {chainId : Nat} {message : Message fork} {state : State.TransactionState}
    {substate : Substate} {auths : List Authorization} {paid : Std.ExtTreeSet Address}
    {output : CallOutput}
    -- The message starts with no logs.
    (hempty : substate.logs = #[])
    -- The message call succeeds with `output`.
    (h : processMessageCall (Meter := Meter) chainId message state substate auths paid =
      .ok output) :
    -- Either the call halts before its first frame, and keeps its reservoir.
    (∃ read e, output = .ofHalt read message.reservoir e) ∨
    -- Or its first frame `first` runs to a frame `evm`, which gives the output.
    ∃ first, ∃ evm : Evm fork Meter, ∃ refund touched,
      prepareFirstFrame (Meter := Meter) chainId message state substate auths paid = .ok first ∧
      output = .ofFrame evm refund touched ∧
      -- Each relation that the operations of the meter keep holds from `first` to `evm`.
      (∀ {Q : Meter → Meter → Prop}, MeterRules Q → Q first.meter evm.gas) ∧
      -- The gas that `first` holds pays for the logs and for the gas that `evm` holds.
      p.factor * p.weightOf output.logs.toList + GasMeter.gasHeld evm.gas ≤
        GasMeter.gasHeld first.meter + p.allowance fork := by
  rcases processMessageCall_ok_cases h with ⟨e, _, -, -, rfl⟩ | ⟨first, hfirst, hrun⟩
  · exact .inl ⟨_, e, rfl⟩
  -- The first frame starts with the logs of the message, which are none.
  have hlogs : p.weightOf first.substate.logs.toList = 0 := by
    obtain ⟨-, ⟨_, hs⟩, -⟩ := prepareFirstFrame_fields hfirst
    rw [hs]
    show p.weightOf substate.logs.toList = 0
    rw [hempty]
    rfl
  have finish : ∀ (evm : Evm fork Meter) refund touched,
      p.factor * p.weightOf evm.substate.logs.toList + GasMeter.gasHeld evm.gas ≤
        p.factor * p.weightOf first.substate.logs.toList + GasMeter.gasHeld first.meter +
          p.allowance fork →
      p.factor * p.weightOf (CallOutput.ofFrame evm refund touched).logs.toList +
          GasMeter.gasHeld evm.gas ≤ GasMeter.gasHeld first.meter + p.allowance fork := by
    intro evm refund touched hbound
    have := Nat.mul_le_mul_left p.factor (weightOf_ofFrame p (evm := evm) (refund := refund)
      (touched := touched))
    rw [hlogs, Nat.mul_zero] at hbound
    omega
  rcases hrun with ⟨-, evm, _, hrun, rfl⟩ | ⟨_, -, evm, _, hrun, rfl⟩
  · exact .inr ⟨first, evm, _, _, hfirst, rfl, fun rules => rules.processCreateMessage hrun,
      finish evm _ _ (p.processCreateMessage_logs hrun)⟩
  · exact .inr ⟨first, evm, _, _, hfirst, rfl, fun rules => rules.processMessage hrun,
      finish evm _ _ (p.processMessage_logs hrun)⟩

/-- A message writes logs of at most its gas, at a price, plus one transfer log. -/
private theorem processMessageCall_weightOf (p : LogPrice) {Meter : Type} [GasMeter Meter]
    -- The meter obeys the laws of a gas meter.
    [LawfulGasMeter Meter]
    -- The meter holds no more gas after a commit, as both meters of the forks do.
    (hcommit : ∀ meter : Meter, GasMeter.gasHeld (GasMeter.commit meter) ≤ GasMeter.gasHeld meter)
    -- The inputs of the message call and its output.
    {chainId : Nat} {message : Message fork} {state : State.TransactionState}
    {substate : Substate} {auths : List Authorization} {paid : Std.ExtTreeSet Address}
    {output : CallOutput}
    -- The message starts with no logs.
    (hempty : substate.logs = #[])
    -- The message call succeeds with `output`.
    (h : processMessageCall (Meter := Meter) chainId message state substate auths paid =
      .ok output) :
    -- The factor of the price times the weight of the logs is at most the gas plus the allowance.
    p.factor * p.weightOf output.logs.toList ≤ message.gas + p.allowance fork := by
  rcases processMessageCall_logs_cases p hempty h with
    ⟨_, _, rfl⟩ | ⟨first, evm, _, _, hfirst, -, -, hpaid⟩
  -- A message that halts before its first frame keeps no log.
  · simp [CallOutput.ofHalt, LogPrice.weightOf]
  · have := gasHeld_prepareFirstFrame hcommit hfirst
    omega

/-- The gas and the reservoir of a message pay for its logs, at a price, and for what it leaves.

They also pay for the net state gas that it uses, and one transfer log may count beyond them. -/
private theorem processMessageCall_weightOf_add_le (p : LogPrice)
    -- The inputs of the message call and its output.
    {chainId : Nat} {message : Message fork} {state : State.TransactionState}
    {substate : Substate} {auths : List Authorization} {paid : Std.ExtTreeSet Address}
    {output : CallOutput}
    -- The message starts with no logs.
    (hempty : substate.logs = #[])
    -- The message call succeeds with `output`.
    (h : processMessageCall (Meter := StateGasMeter) chainId message state substate auths paid =
      .ok output) :
    -- The logs, the gas left, the reservoir left and the net state gas used add up.
    (p.factor * p.weightOf output.logs.toList + output.gasLeft + output.reservoir : Int) +
        output.stateGasUsed ≤
      -- They take at most the gas and the reservoir of the message, plus the allowance.
      message.gas + message.reservoir + p.allowance fork := by
  rcases processMessageCall_logs_cases p hempty h with
    ⟨_, _, rfl⟩ | ⟨first, evm, _, _, hfirst, rfl, kept, hpaid⟩
  · simp only [CallOutput.ofHalt, LogPrice.weightOf, List.map_nil, List.sum_nil]
    omega
  -- The run keeps the starting reservoir and the committed spill of its first frame.
  obtain ⟨hgrant, hcommitted⟩ := kept StateGasMeter.meterRules
  obtain ⟨hreservoir, hspent⟩ := stateGasMeter_prepareFirstFrame hfirst
  rw [gasLeft_ofFrame, reservoir_ofFrame, stateGasUsed_ofFrame]
  simp only [GasMeter.gasHeld, GasMeter.gasLeft, GasMeter.reservoir, GasMeter.stateGasUsed,
    StateGasMeter.gasHeld, StateGasMeter.stateGasUsed] at hpaid ⊢
  omega

/-- A message writes logs of at most a quarter of its gas, plus one transfer log. -/
theorem processMessageCall_logsWeight {Meter : Type} [GasMeter Meter]
    -- The meter obeys the laws of a gas meter.
    [LawfulGasMeter Meter]
    -- The meter holds no more gas after a commit, as both meters of the forks do.
    (hcommit : ∀ meter : Meter, GasMeter.gasHeld (GasMeter.commit meter) ≤ GasMeter.gasHeld meter)
    -- The inputs of the message call and its output.
    {chainId : Nat} {message : Message fork} {state : State.TransactionState}
    {substate : Substate} {auths : List Authorization} {paid : Std.ExtTreeSet Address}
    {output : CallOutput}
    -- The message starts with no logs.
    (hempty : substate.logs = #[])
    -- The message call succeeds with `output`.
    (h : processMessageCall (Meter := Meter) chainId message state substate auths paid =
      .ok output) :
    -- Four times the weight of the logs is at most the gas of the message plus the allowance.
    4 * logsWeight output.logs.toList ≤ message.gas + transferAllowance fork :=
  -- A message that fails keeps no log.
  processMessageCall_weightOf LogPrice.four hcommit hempty h

/-- A transaction that runs writes logs of at most its gas beyond its intrinsic gas, at a price.

They may also hold one transfer log, and the meter must not raise its gas held at a commit. -/
private theorem runTransaction_logs (p : LogPrice) {Meter : Type} [GasMeter Meter]
    [LawfulGasMeter Meter]
    (hcommit : ∀ meter : Meter, GasMeter.gasHeld (GasMeter.commit meter) ≤ GasMeter.gasHeld meter)
    {env : BlockEnvironment fork} {block : State.BlockState} {included : Included}
    {out : TransactionOutput} (h : runTransaction Meter env block included tx = .ok out) :
    p.factor * p.weightOf out.logs.toList ≤
      tx.gas.toNat - included.intrinsicGas + p.allowance fork := by
  rw [runTransaction_unfold] at h
  obtain ⟨target, htarget, h⟩ := bind_ok_iff.mp h
  obtain ⟨bought, hbought, h⟩ := bind_ok_iff.mp h
  obtain ⟨message, hmessage, h⟩ := bind_ok_iff.mp h
  obtain ⟨output, houtput, h⟩ := bind_ok_iff.mp h
  obtain ⟨⟨settled, gasUsed⟩, hsettle, h⟩ := bind_ok_iff.mp h
  obtain ⟨deleted, hdeleted, h⟩ := bind_ok_iff.mp h
  cases h
  have hbound := processMessageCall_weightOf p hcommit rfl houtput
  have hgas := gas_transactionMessage hmessage
  have hadd := allocateGas_add fork tx included.intrinsicGas
  dsimp only at hbound ⊢
  omega

/-- A transaction that runs writes logs of at most its gas beyond its intrinsic gas, at a price.

The bound adds one transfer allowance, and holds whether or not its message ends with an error.

Nested transfers pay for their own logs out of that gas. -/
theorem processTransaction_weightOf (p : LogPrice) {env : BlockEnvironment fork}
    {block : State.BlockState} {included : Included} {out : TransactionOutput}
    (h : processTransaction env block included tx = .ok out) :
    p.factor * p.weightOf out.logs.toList ≤
      tx.gas.toNat - included.intrinsicGas + p.allowance fork := by
  rw [processTransaction_unfold] at h
  split at h
  · refine runTransaction_logs p (fun meter => ?_) h
    show meter.gasLeft + 0 ≤ meter.gasLeft + meter.spill
    omega
  · exact runTransaction_logs p (fun _ => Nat.le_refl _) h

/-- From Glamsterdam, the execution gas that a block counts for a transaction pays for its logs.

It pays for them at a price, and for the intrinsic gas too.

One transfer log may count beyond that gas.

The gas limit must cover the intrinsic gas. -/
theorem processTransaction_weightOf_le_blockGas_of_glamsterdam (p : LogPrice)
    -- Take the block, the transaction as included, and its output.
    {env : BlockEnvironment fork} {block : State.BlockState} {included : Included}
    {out : TransactionOutput}
    -- The fork is Glamsterdam or later.
    (hGlam : .glamsterdam ≤ fork)
    -- The gas limit covers the intrinsic gas, as the checks of a transaction ask.
    (hGas : included.intrinsicGas ≤ tx.gas.toNat)
    -- The transaction runs to the output `out`.
    (h : processTransaction env block included tx = .ok out) :
    -- The logs at the price, plus the intrinsic gas, take at most that gas and the allowance.
    p.factor * p.weightOf out.logs.toList + included.intrinsicGas ≤
      out.blockGas.execution + p.allowance fork := by
  rw [processTransaction_of_glamsterdam hGlam] at h
  obtain ⟨target, bought, message, output, _, _, _, hTarget, hBought, hMessage, hOutput, -, -,
    rfl⟩ := runTransaction_eq_ok_iff.mp h
  have hpaid := processMessageCall_weightOf_add_le p rfl hOutput
  -- The net state gas is not negative, so the block takes exactly that amount off.
  have hstate := stateGasUsed_nonneg_of_buyGas hGlam hTarget hBought hMessage hOutput
  have hsum := allocateGas_add fork tx included.intrinsicGas
  have hgas := gas_transactionMessage hMessage
  simp only [transactionBlockGas, hGlam, ↓reduceIte, GE.ge] at hpaid ⊢
  omega

/-- A transaction that runs writes logs of at most a quarter of its gas limit, and one transfer log.

That holds whether or not its message ends with an error. -/
theorem processTransaction_logsWeight {env : BlockEnvironment fork} {block : State.BlockState}
    {included : Included} {out : TransactionOutput}
    (h : processTransaction env block included tx = .ok out) :
    4 * logsWeight out.logs.toList ≤ tx.gas.toNat + transferAllowance fork := by
  have : 4 * logsWeight out.logs.toList ≤
      tx.gas.toNat - included.intrinsicGas + transferAllowance fork :=
    processTransaction_weightOf LogPrice.four h
  omega

open EthLib.Serialization in
/-- Logs whose weight is below `2^64` join their encodings into at most their weight in bytes. -/
private theorem joinEncodings_logs (logs : List Log) (h : logsWeight logs < 2 ^ 64) :
    ∃ p, Rlp.joinEncodings (logs.map Codec.toItem) = .ok p ∧ p.size ≤ logsWeight logs := by
  induction logs with
  | nil => exact ⟨.empty, rfl, by simp [ByteArray.size]⟩
  | cons l ls ih =>
    have hw : logsWeight (l :: ls) = logWeight l + logsWeight ls := by simp [logsWeight]
    obtain ⟨e, he, hes⟩ := encode_log_size_le l (by omega)
    obtain ⟨p, hp, hps⟩ := ih (by omega)
    refine ⟨e ++ p, ?_, ?_⟩
    · rw [List.map_cons, Rlp.joinEncodings_cons]
      simp only [Codec.encode] at he
      simp [he, hp, bind, Except.bind, pure, Except.pure]
    · simp only [ByteArray.size_append]
      omega

open EthLib.Serialization in
/-- A byte string of at most `n` bytes, with `n` below 56, encodes to at most `n + 1` bytes. -/
private theorem encode_bytes_short (d : ByteArray) (n : Nat) (hd : d.size ≤ n) (hn : n < 56) :
    ∃ e, Rlp.encode (.bytes d) = .ok e ∧ e.size ≤ n + 1 := by
  obtain ⟨e, he⟩ := (Rlp.encode_bytes_succeeds_iff d).mpr (by omega)
  have := (Rlp.encode_bytes_size_le d e he).2 (by omega)
  exact ⟨e, he, by omega⟩

open EthLib.Serialization EthLib.Execution.Blocks in
/-- A receipt encodes when its cumulative gas is below `2^64` and its logs weigh at most `2^63`. -/
theorem encode_makeReceipt (outcome : Outcome fork) (cumulativeGasUsed : Nat) (logs : List Log)
    (hgas : cumulativeGasUsed < 2 ^ 64) (hlogs : logsWeight logs ≤ 2 ^ 63) (type : TxType) :
    ∃ e, encodeReceipt type (makeReceipt outcome cumulativeGasUsed logs) = .ok e := by
  -- The logs.
  obtain ⟨pl, hpl, hpls⟩ := joinEncodings_logs logs (by omega)
  obtain ⟨el, hel⟩ := (Rlp.encode_list_succeeds_iff _ pl hpl).mpr (by omega)
  have hels := Rlp.encode_list_size_le _ pl el hpl hel
  -- The outcome: a hash of 32 bytes, or a status of at most 1 byte.
  obtain ⟨eo, heo, heos⟩ : ∃ e, Rlp.encode (Codec.toItem outcome) = .ok e ∧ e.size ≤ 33 := by
    cases outcome with
    | postState _ root =>
      exact encode_bytes_short ⟨root.toArray⟩ 32 (by simp [ByteArray.size]) (by omega)
    | status _ b =>
      have := Rlp.bigEndian_size_le b.toNat 1 (by cases b <;> decide)
      obtain ⟨e, he, hs⟩ := encode_bytes_short (Rlp.bigEndian b.toNat) 1 this (by omega)
      exact ⟨e, he, by omega⟩
  -- The gas, of at most 8 bytes.
  obtain ⟨eg, heg, hegs⟩ := encode_bytes_short (Rlp.bigEndian cumulativeGasUsed) 8
    (Rlp.bigEndian_size_le _ 8 (by simpa using hgas)) (by omega)
  -- The bloom, of 256 bytes.
  obtain ⟨eb, heb⟩ := (Rlp.encode_bytes_succeeds_iff ⟨(logsBloom logs).toArray⟩).mpr
    (by simp [ByteArray.size])
  have hebs := (Rlp.encode_bytes_size_le _ eb heb).1
  have hbs : (ByteArray.mk (logsBloom logs).toArray).size = 256 := by
    simp [ByteArray.size]
  -- The payload of the receipt, then the receipt.
  have hJoin : Rlp.joinEncodings [Codec.toItem outcome, Codec.toItem cumulativeGasUsed,
      Codec.toItem (logsBloom logs), Codec.toItem logs] =
      .ok (eo ++ (eg ++ (eb ++ (el ++ .empty)))) := by
    have hg : Codec.toItem cumulativeGasUsed = Rlp.Item.bytes (Rlp.bigEndian cumulativeGasUsed) :=
      rfl
    have hb : Codec.toItem (logsBloom logs) =
        Rlp.Item.bytes ⟨(logsBloom logs).toArray⟩ := rfl
    have hl : Codec.toItem logs = Rlp.Item.list (logs.map Codec.toItem) := rfl
    rw [hg, hb, hl]
    simp only [Rlp.joinEncodings_cons, heo, heg, heb, hel, bind, Except.bind, pure, Except.pure]
    rfl
  obtain ⟨e, he⟩ := (Rlp.encode_list_succeeds_iff _ _ hJoin).mpr (by
    simp only [ByteArray.size_append]
    have : (ByteArray.empty).size = 0 := rfl
    omega)
  have hr : Codec.encode (makeReceipt outcome cumulativeGasUsed logs) = .ok e := he
  cases type
  · exact ⟨e, hr⟩
  all_goals exact ⟨_, by simp only [encodeReceipt, hr]; rfl⟩

/-- The receipt of a transaction that runs encodes.

Its gas limit and the cumulative gas that the receipt records must be below `2^64`.

So this receipt never fails to encode for a payload too long.

From Hegotá no transaction runs yet, so the claim is empty there. -/
theorem encode_makeReceipt_processTransaction {env : BlockEnvironment fork}
    {block : State.BlockState} {included : Included} {out : TransactionOutput}
    (h : processTransaction env block included tx = .ok out) (hgas : tx.gas.toNat < 2 ^ 64)
    (outcome : Outcome fork) (cumulativeGasUsed : Nat) (hcum : cumulativeGasUsed < 2 ^ 64)
    (type : TxType) :
    ∃ e, encodeReceipt type (makeReceipt outcome cumulativeGasUsed out.logs.toList) = .ok e :=
  encode_makeReceipt outcome cumulativeGasUsed out.logs.toList hcum
    (by
      have := processTransaction_logsWeight h
      have : transferAllowance fork ≤ 716 := by unfold transferAllowance; split <;> omega
      omega)
    type

end EthLib.Execution.Transactions
