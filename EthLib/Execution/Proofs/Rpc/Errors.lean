module

public import EthLib.Execution.Rpc.Errors

/-!
# Proofs: the error groups

Every code of a group that declares a range lies in that range.

No code appears twice, in one group or in two.

The code of pruned history is in no group.

An error of a code, and an error of invalid parameters or of an invalid request, has no data.
-/

public section

namespace EthLib.Execution.Rpc

/-- Every code of a group that declares a range lies in that range. -/
theorem code_mem_range : ∀ g ∈ errorGroups, ∀ r, g.range = some r →
    ∀ e ∈ g.errors, r.1 ≤ e.code ∧ e.code ≤ r.2 := by
  decide

/-- No code appears twice among the groups. -/
theorem codes_nodup : (errorGroups.flatMap fun g => g.errors.map (·.code)).Nodup := by
  decide

/-- The code of pruned history is in no group. -/
theorem prunedHistoryUnavailable_not_mem :
    prunedHistoryUnavailable.code ∉ errorGroups.flatMap fun g => g.errors.map (·.code) := by
  decide

/-- The error of a code has no data, whatever its detail. -/
theorem ErrorCode.toRpcError_data (e : ErrorCode) (detail : Option String) :
    (e.toRpcError detail).data = none :=
  rfl

/-- The error of invalid parameters has no data. -/
theorem invalidParams_data (reason : String) :
    (Serialization.JsonRpc.RpcError.invalidParams reason).data = none :=
  rfl

/-- The error of an invalid request has no data. -/
theorem invalidRequest_data (reason : String) :
    (Serialization.JsonRpc.RpcError.invalidRequest reason).data = none :=
  rfl

end EthLib.Execution.Rpc
