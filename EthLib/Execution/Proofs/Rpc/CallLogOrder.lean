module

public import EthLib.Execution.Rpc.CallTracer

/-!
# Proofs: interleave logs with child calls in execution order

Each log's [position][schema] counts the child calls made before the log.

[schema]: https://github.com/ethereum/execution-apis/blob/074c220c6a19b89f5c75642c23a44e036c35a60c/src/schemas/call-tracer.yaml#L123-L186
-/

@[expose] public section

namespace EthLib.Execution.Rpc

/-- Interleave the logs of one frame with the ordered logs of its children.

Only positions from zero through the number of children contribute logs. -/
def interleaveLogs (logs : List CallLog) (children : List (List CallLog)) : List CallLog :=
  -- Before child i, take the logs at position i in the order that the frame wrote them.
  (children.zipIdx.flatMap fun (child, i) => logs.filter (·.position == i) ++ child) ++
    -- The final position follows the last child.
    logs.filter (·.position == children.length)

/-- Recover the order of a frame's logs and its descendants' logs from their positions. -/
def CallFrame.orderedLogs (frame : CallFrame) : List CallLog :=
  interleaveLogs frame.logs (frame.calls.attach.map fun ⟨child, _⟩ => child.orderedLogs)
termination_by sizeOf frame
decreasing_by
  have := List.sizeOf_lt_of_mem ‹child ∈ frame.calls›
  cases frame
  simp_all only [CallFrame.mk.sizeOf_spec]
  omega

/-- The log positions of each frame are nondecreasing and at most its number of children. -/
def CallFrame.LogPositionsOrdered (frame : CallFrame) : Prop :=
  frame.logs.Pairwise (fun a b => a.position ≤ b.position) ∧
  (∀ log ∈ frame.logs, log.position ≤ frame.calls.length) ∧
  ∀ child ∈ frame.calls, child.LogPositionsOrdered
termination_by sizeOf frame
decreasing_by
  have := List.sizeOf_lt_of_mem ‹child ∈ frame.calls›
  cases frame
  simp_all only [CallFrame.mk.sizeOf_spec]
  omega

/-- The ordered logs of a frame given its own logs and its children, both oldest first. -/
def orderedLogsOf (logs : List CallLog) (calls : List CallFrame) : List CallLog :=
  interleaveLogs logs (calls.map CallFrame.orderedLogs)

/-- The position invariant for the logs and children collected so far, both oldest first. -/
def LogPositionsOrderedOf (logs : List CallLog) (calls : List CallFrame) : Prop :=
  logs.Pairwise (fun a b => a.position ≤ b.position) ∧
  (∀ log ∈ logs, log.position ≤ calls.length) ∧
  ∀ child ∈ calls, child.LogPositionsOrdered

/-- The logs and children determine the order. -/
theorem CallFrame.orderedLogs_eq (frame : CallFrame) :
    frame.orderedLogs = orderedLogsOf frame.logs frame.calls := by
  rw [CallFrame.orderedLogs, List.attach_map_val]
  rfl

/-- The invariant on a frame is the invariant on its logs and children. -/
theorem CallFrame.logPositionsOrdered_iff (frame : CallFrame) :
    frame.LogPositionsOrdered ↔ LogPositionsOrderedOf frame.logs frame.calls := by
  rw [CallFrame.LogPositionsOrdered]
  rfl

/-- A new frame has no logs. -/
theorem orderedLogsOf_nil : orderedLogsOf [] [] = [] := rfl

/-- A new frame satisfies the position invariant. -/
theorem logPositionsOrderedOf_nil : LogPositionsOrderedOf [] [] := by simp [LogPositionsOrderedOf]

variable {logs : List CallLog} {calls : List CallFrame} {log : CallLog}

/-- A log at the current position follows every earlier log of the frame. -/
theorem LogPositionsOrderedOf.addLog (h : LogPositionsOrderedOf logs calls)
    (hp : log.position = calls.length) :
    LogPositionsOrderedOf (logs ++ [log]) calls := by
  refine ⟨?_, ?_, h.2.2⟩
  · simpa [List.pairwise_append, hp, h.1] using h.2.1
  · intro l hl
    rcases List.mem_append.mp hl with hl | hl
    · exact h.2.1 l hl
    · simp [List.mem_singleton.mp hl, hp]

/-- Adding a child increases the bound on the positions of the frame's own logs. -/
theorem LogPositionsOrderedOf.addCall {child : CallFrame} (h : LogPositionsOrderedOf logs calls)
    (hc : child.LogPositionsOrdered) : LogPositionsOrderedOf logs (calls ++ [child]) := by
  refine ⟨h.1, fun l hl => ?_, ?_⟩
  · simpa using Nat.le_succ_of_le (h.2.1 l hl)
  · intro c hmem
    rcases List.mem_append.mp hmem with hmem | hmem
    · exact h.2.2 c hmem
    · rwa [List.mem_singleton.mp hmem]

/-- A new log at the current position comes after the logs of all children so far. -/
theorem orderedLogsOf_addLog (hp : log.position = calls.length) :
    orderedLogsOf (logs ++ [log]) calls = orderedLogsOf logs calls ++ [log] := by
  -- Only the final position receives the new log.
  simp only [orderedLogsOf, interleaveLogs, List.length_map, List.filter_append,
    List.filter_cons, hp, beq_self_eq_true, ↓reduceIte, List.filter_nil, List.append_assoc]
  congr 1
  rw [List.flatMap_def, List.flatMap_def]
  refine congrArg List.flatten (List.map_congr_left ?_)
  rintro ⟨child, i⟩ hi
  have lt : i < calls.length := by simpa using List.snd_lt_of_mem_zipIdx hi
  simp [Nat.ne_of_gt lt]

/-- A new child follows the logs at the last position, and no log has the next position yet. -/
theorem orderedLogsOf_addCall (h : LogPositionsOrderedOf logs calls) (child : CallFrame) :
    orderedLogsOf logs (calls ++ [child]) = orderedLogsOf logs calls ++ child.orderedLogs := by
  have empty : logs.filter (·.position == calls.length + 1) = [] := by
    refine List.filter_eq_nil_iff.mpr fun l hl => ?_
    exact fun eq => Nat.ne_of_lt (Nat.lt_succ_of_le (h.2.1 l hl)) (eq_of_beq eq)
  simp [orderedLogsOf, interleaveLogs, List.zipIdx_append, List.append_assoc, empty]

/-- Dropping the logs of a failed frame leaves no log at any position in its subtree. -/
theorem CallFrame.orderedLogs_dropLogs (frame : CallFrame) : frame.dropLogs.orderedLogs = [] := by
  rw [CallFrame.orderedLogs_eq, CallFrame.dropLogs]
  simp only [orderedLogsOf, interleaveLogs, List.filter_nil, List.nil_append, List.append_nil,
    List.flatMap_eq_nil_iff]
  intro p hp
  obtain ⟨child, hc, eq⟩ := List.mem_map.mp (List.fst_mem_of_mem_zipIdx hp)
  simp only [List.mem_map, List.mem_attach, true_and, Subtype.exists] at hc
  obtain ⟨c, hc, rfl⟩ := hc
  exact eq ▸ CallFrame.orderedLogs_dropLogs c
termination_by sizeOf frame
decreasing_by
  have := List.sizeOf_lt_of_mem ‹c ∈ frame.calls›
  cases frame
  simp_all only [CallFrame.mk.sizeOf_spec]
  omega

/-- The position invariant holds throughout a subtree whose logs were dropped. -/
theorem CallFrame.logPositionsOrdered_dropLogs (frame : CallFrame) :
    frame.dropLogs.LogPositionsOrdered := by
  rw [CallFrame.logPositionsOrdered_iff, CallFrame.dropLogs]
  simp only [LogPositionsOrderedOf, List.Pairwise.nil, List.not_mem_nil, List.map_subtype,
    List.unattach_attach, List.length_map, false_implies, implies_true, List.mem_map,
    forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, true_and]
  intro c hc
  exact CallFrame.logPositionsOrdered_dropLogs c
termination_by sizeOf frame
decreasing_by
  have := List.sizeOf_lt_of_mem ‹c ∈ frame.calls›
  cases frame
  simp_all only [CallFrame.mk.sizeOf_spec]
  omega

end EthLib.Execution.Rpc
