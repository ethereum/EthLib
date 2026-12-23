module

public import EthLib.Execution.Proofs.Evm.ViewMap
public import EthLib.Execution.Transactions.Process

/-!
# Proofs: changing the frame view at message entry

A change of view keeps the entry charges, code resolution and any error of a message's EVM frame.

The view matters there because it selects the [default code][default] at a keyed account.

[default]: https://github.com/ethereum/EIPs/blob/255a0b123e449404e1fa8c732cd14a5afda3ca2b/EIPS/eip-8141.md#delegation-to-the-default-code
-/

@[expose] public section

namespace EthLib.Execution.Evm.ViewMap

open EthLib.Base (Address Fork)
open EthLib.Execution.State (TransactionState)
open EthLib.Execution.Transactions

variable {fork : Fork} {Meter : Type} [GasMeter Meter]

/-- Changing the view leaves the entry charges, code resolution and any error unchanged. -/
theorem prepareFirstFrame_message (v : ViewMap) (chainId : Nat) (m : Message fork)
    (state : TransactionState) (substate : Substate) (auths : List Authorization)
    (paid : Std.ExtTreeSet Address) :
    prepareFirstFrame (Meter := Meter) chainId (v.message m) state substate auths paid =
      (fun first => { first with message := v.message first.message, held := first.held }) <$>
        prepareFirstFrame (Meter := Meter) chainId m state substate auths paid := by
  -- The only test of the view asks whether it exists.
  simp only [prepareFirstFrame, message, Option.isSome_map]
  -- Follow the same charges and reads through creation, direct calls and delegation.
  repeat' (first
    | rfl
    | simp only [apply_ite (Functor.map _), map_bind, map_pure]
    | refine congrArg (fun k => _ >>= k) (funext fun _ => ?_)
    | refine ite_congr rfl (fun _ => ?_) (fun _ => ?_)
    | split)

end EthLib.Execution.Evm.ViewMap
