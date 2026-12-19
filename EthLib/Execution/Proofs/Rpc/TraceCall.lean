module

public import EthLib.Execution.Rpc.TraceCall
public import EthLib.Execution.Proofs.Rpc.Call

/-!
# `Execution.Proofs.Rpc.TraceCall`

Properties of `debug_traceCall` preparation and its block overrides.
-/

@[expose] public section

namespace EthLib.Execution.Rpc

open EthLib.Base
open EthLib.Execution.Evm
open EthLib.Execution.Transactions

/-- Preparation keeps the base fee of `ce` when `keepBaseFee` is true. -/
private theorem prepareCallIn_baseFee_of_keepBaseFee {tx : GenericTransaction}
    {ce : CallEnvironment} {state : State.State} {choices : CallChoices}
    {precompiles : Address → Option Address} {s : CallSetup}
    (h : prepareCallIn tx ce state choices precompiles true = .ok s) :
    s.fork = ce.fork ∧ baseFeeOf s.blockEnv = baseFeeOf ce.blockEnv := by
  unfold prepareCallIn at h
  simp only [Bool.true_or, ↓reduceIte, bind, Except.bind] at h
  repeat' (split at h)
  all_goals simp only [pure, Except.pure, reduceCtorEq, Except.ok.injEq] at h
  all_goals subst h
  all_goals exact ⟨rfl, rfl⟩

/-- Preparation zeroes the base fee when `keepBaseFee` is false and the request names no fee. -/
private theorem prepareCallIn_baseFee_of_noFee {tx : GenericTransaction} {ce : CallEnvironment}
    {state : State.State} {choices : CallChoices} {precompiles : Address → Option Address}
    {s : CallSetup} (hfee : tx.namesFee = false)
    (h : prepareCallIn tx ce state choices precompiles false = .ok s) :
    baseFeeOf s.blockEnv = 0 := by
  unfold prepareCallIn at h
  have hfee' : ({ tx with type := none } : GenericTransaction).namesFee = false := hfee
  simp only [Bool.false_or, hfee', Bool.false_eq_true, ↓reduceIte, bind, Except.bind] at h
  repeat' (split at h)
  all_goals simp only [pure, Except.pure, reduceCtorEq, Except.ok.injEq] at h
  all_goals subst h
  all_goals simp [baseFeeOf]

namespace ChainView

/-- An explicit `blockOverrides.baseFeePerGas` survives `debug_traceCall` preparation from London.

This holds even when the request names no fee. -/
theorem prepareTraceCall_baseFee_of_override {v : ChainView} {tx : GenericTransaction}
    {p : BlockParam} {config : TraceCallConfig} {choices : CallChoices} {bf : U256}
    {s : CallSetup} (hbf : config.blockOverrides.baseFeePerGas = some bf)
    (h : v.prepareTraceCall tx p config choices = .ok s) (hLondon : Fork.london ≤ s.fork) :
    s.blockEnv.baseFeePerGas hLondon = bf.toNat := by
  unfold prepareTraceCall at h
  simp only [bind, Except.bind] at h
  split at h
  · cases h
  · split at h
    · cases h
    · rename_i r _
      split at h
      · cases h
      · rw [hbf] at h
        obtain ⟨hfork, hbase⟩ := prepareCallIn_baseFee_of_keepBaseFee h
        have hLondon' : Fork.london ≤ (choices.environment v r).fork := hfork ▸ hLondon
        have hlhs : baseFeeOf s.blockEnv = s.blockEnv.baseFeePerGas hLondon := by
          simp [baseFeeOf, hLondon]
        have hrhs :
            baseFeeOf (config.blockOverrides.apply (choices.environment v r).blockEnv) =
              bf.toNat := by
          simp [baseFeeOf, BlockOverrides.apply, hLondon', hbf]
        rw [← hlhs, hbase, hrhs]

/-- Without a `baseFeePerGas` override, a fee-free `debug_traceCall` zeroes the base fee. -/
theorem prepareTraceCall_baseFee_of_none {v : ChainView} {tx : GenericTransaction}
    {p : BlockParam} {config : TraceCallConfig} {choices : CallChoices} {s : CallSetup}
    (hbf : config.blockOverrides.baseFeePerGas = none) (hfee : tx.namesFee = false)
    (h : v.prepareTraceCall tx p config choices = .ok s) :
    baseFeeOf s.blockEnv = 0 := by
  unfold prepareTraceCall at h
  simp only [bind, Except.bind] at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · cases h
      · rw [hbf] at h
        exact prepareCallIn_baseFee_of_noFee hfee h

end ChainView

end EthLib.Execution.Rpc
