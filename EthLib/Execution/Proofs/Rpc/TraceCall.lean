module

public import EthLib.Base.Except
public import EthLib.Base.Proofs.MapM
public import EthLib.Execution.Rpc.TraceCall

/-!
# Proofs: BLOCKHASH under a block override of `debug_traceCall`

An override of the block number moves the window of BLOCKHASH.

Each number still reads the hash of its own block.
-/

@[expose] public section

namespace EthLib.Execution.Rpc

open EthLib.Base
open EthLib.Execution.Evm
open EthLib.Execution.Transactions

/-- A block before both numbers, in the window of both, reads the same hash under either. -/
theorem ancestorHash_renumberedHashes_of_lt {before : List Hash32} {hash : Hash32}
    {number current n : Nat} (lt : n < number) (ltCurrent : n < current)
    (window : number ≤ n + 256) (windowCurrent : current ≤ n + 256) :
    ancestorHash (renumberedHashes before hash number current) current n =
      ancestorHash before number n := by
  have same : (renumberedHashes before hash number current).reverse[current - n - 1]? =
      before.reverse[number - n - 1]? := by
    unfold renumberedHashes
    split
    · rw [List.reverse_take, List.getElem?_drop]
      by_cases short : number - current ≤ before.length
      · congr 1
        omega
      · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]
    · rw [List.reverse_append, List.reverse_cons, List.reverse_replicate, List.append_assoc,
        List.getElem?_append_right (by simp; omega), List.length_replicate, List.singleton_append,
        show current - n - 1 - min 256 (current - number - 1) = (number - n - 1) + 1 by omega,
        List.getElem?_cons_succ]
  unfold ancestorHash InAncestorWindow recentHash?
  rw [same, ite_eq_left (show n < current ∧ current ≤ n + 256 from ⟨ltCurrent, windowCurrent⟩),
    ite_eq_left (show n < number ∧ number ≤ n + 256 from ⟨lt, window⟩)]

/-- Under a lower number, a block of its window reads the hash that the list holds for it. -/
theorem ancestorHash_renumberedHashes_of_le {before : List Hash32} {hash : Hash32}
    {number current n : Nat} (le : current ≤ number) (inside : n < current ∧ current ≤ n + 256) :
    ancestorHash (renumberedHashes before hash number current) current n =
      (before.reverse[number - n - 1]?).elim 0 U256.fromBeBytes := by
  have same : (renumberedHashes before hash number current).reverse[current - n - 1]? =
      before.reverse[number - n - 1]? := by
    unfold renumberedHashes
    rw [ite_eq_left le, List.reverse_take, List.getElem?_drop]
    by_cases short : number - current ≤ before.length
    · congr 1
      omega
    · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]
  unfold ancestorHash InAncestorWindow recentHash?
  rw [ite_eq_left inside, same]
  cases before.reverse[number - n - 1]? <;> rfl

/-- Under a lower number, a read of its window fails exactly when the list lacks the hash. -/
theorem ancestorHashKnown_renumberedHashes_of_le {before : List Hash32} {hash : Hash32}
    {number current n : Nat} (le : current ≤ number) (inside : n < current ∧ current ≤ n + 256) :
    ancestorHashKnown (renumberedHashes before hash number current) current n =
      (before.reverse[number - n - 1]?).isSome := by
  unfold ancestorHashKnown InAncestorWindow recentHash? renumberedHashes
  rw [ite_eq_left le, List.reverse_take, List.getElem?_drop]
  simp only [inside, and_self, decide_true, Bool.not_true, Bool.false_or]
  by_cases short : number - current ≤ before.length
  · congr 2
    omega
  · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]

/-- Under a later number, the named block reads its own hash. -/
theorem ancestorHash_renumberedHashes_self {before : List Hash32} {hash : Hash32}
    {number current : Nat} (lt : number < current) (window : current ≤ number + 256) :
    ancestorHash (renumberedHashes before hash number current) current number =
      U256.fromBeBytes hash := by
  unfold ancestorHash InAncestorWindow recentHash? renumberedHashes
  rw [ite_eq_left ⟨lt, window⟩,
    ite_eq_right (Nat.not_le_of_lt lt), List.reverse_append, List.reverse_cons,
    List.reverse_replicate, List.append_assoc, List.getElem?_append_right (by simp; omega),
    List.length_replicate, List.singleton_append,
    show current - number - 1 - min 256 (current - number - 1) = 0 by omega]
  rfl

/-- A block after the named one does not exist and reads 0. -/
theorem ancestorHash_renumberedHashes_of_gt {before : List Hash32} {hash : Hash32}
    {number current n : Nat} (gt : number < n) :
    ancestorHash (renumberedHashes before hash number current) current n = 0 := by
  unfold ancestorHash InAncestorWindow recentHash?
  split
  · next inside =>
    unfold renumberedHashes
    rw [ite_eq_right (by omega), List.reverse_append, List.reverse_cons, List.reverse_replicate,
      List.append_assoc, List.getElem?_append_left (by simp; omega),
      List.getElem?_replicate_of_lt (by omega)]
    decide
  · rfl

/-- A block after the named one needs no hash that the list lacks, so the read never fails. -/
theorem ancestorHashKnown_renumberedHashes_of_gt {before : List Hash32} {hash : Hash32}
    {number current n : Nat} (gt : number < n) :
    ancestorHashKnown (renumberedHashes before hash number current) current n = true := by
  unfold ancestorHashKnown InAncestorWindow recentHash?
  by_cases inside : n < current ∧ current ≤ n + 256
  · unfold renumberedHashes
    rw [ite_eq_right (by omega), List.reverse_append, List.reverse_cons, List.reverse_replicate,
      List.append_assoc, List.getElem?_append_left (by simp; omega),
      List.getElem?_replicate_of_lt (by omega)]
    simp
  · rw [Bool.or_eq_true]
    left
    simp only [Bool.not_eq_true', decide_eq_false_iff_not]
    omega

private theorem transactionStart_blockEnv {fork : Fork} {env : BlockEnvironment fork}
    {sender target : Address} {price intrinsic : Nat} {tx : Transaction}
    {precompiles : Address → Option Address} {start : Message fork × Substate}
    (ok : transactionStart env sender target price intrinsic tx precompiles = .ok start) :
    start.1.blockEnv = env := by
  obtain ⟨_, made, ok⟩ := bind_ok_iff.mp ok
  cases ok
  delta transactionMessage at made
  cases to : tx.to <;> rw [to] at made <;> cases made <;> rfl

/-- The message of a prepared call reads the block number and the hashes of its environment. -/
theorem prepareCallIn_blockHashes {tx : GenericTransaction} {ce : CallEnvironment}
    {state : State.State} {choices : CallChoices} {precompiles : Address → Option Address}
    {setup : CallSetup} (prepared : prepareCallIn tx ce state choices precompiles = .ok setup) :
    setup.message.blockEnv.number = ce.blockEnv.number ∧
      setup.message.blockEnv.blockHashes = ce.blockEnv.blockHashes := by
  unfold prepareCallIn at prepared
  simp only [bind, Except.bind] at prepared
  repeat' (split at prepared)
  all_goals simp only [pure, Except.pure, reduceCtorEq, Except.ok.injEq] at prepared
  all_goals
    subst prepared
    have env := transactionStart_blockEnv (mapError_ok_iff.mp (by assumption))
    simp only [env]
    split <;> exact ⟨rfl, rfl⟩

namespace ChainView

/-- A traced call with a block number set reads the hashes that the new number moves. -/
theorem prepareTraceCall_blockHashes {v : ChainView} {tx : GenericTransaction} {p : BlockParam}
    {config : TraceCallConfig} {choices : CallChoices} {r : BlockRecord} {setup : CallSetup}
    {current : Nat}
    -- The trace reads the block `r`.
    (found : v.traceCallBlock p = .ok r)
    -- The overrides set the block number `current`.
    (set : config.blockOverrides.number = some current)
    -- The call prepares.
    (prepared : v.prepareTraceCall tx p config choices = .ok setup) :
    -- Its code sees the number `current`.
    setup.message.blockEnv.number = current ∧
      -- The hashes that it reads are those before that number.
      setup.message.blockEnv.blockHashes =
        renumberedHashes
          (v.ancestorHashes r
            (min r.block.header.number (256 + (r.block.header.number - current))))
          r.hash r.block.header.number current := by
  unfold prepareTraceCall at prepared
  simp only [found, set, bind, Except.bind] at prepared
  repeat' (split at prepared)
  all_goals first
    | cases prepared; done
    | exact (prepareCallIn_blockHashes prepared).imp
        (·.trans (by simp [BlockOverrides.apply, set])) (·.trans rfl)

/-- With a later number in its window, BLOCKHASH of the named block reads its own hash. -/
theorem prepareTraceCall_ancestorHash_self {v : ChainView} {tx : GenericTransaction}
    {p : BlockParam} {config : TraceCallConfig} {choices : CallChoices} {r : BlockRecord}
    {setup : CallSetup} {current : Nat}
    -- The trace reads the block `r`.
    (found : v.traceCallBlock p = .ok r)
    -- The overrides set the number `current`.
    (set : config.blockOverrides.number = some current)
    -- That number comes after the number of `r`.
    (lt : r.block.header.number < current)
    -- It is at most 256 blocks later, so `r` stays in the window of BLOCKHASH.
    (window : current ≤ r.block.header.number + 256)
    -- The call prepares.
    (prepared : v.prepareTraceCall tx p config choices = .ok setup) :
    -- BLOCKHASH of the number of `r` reads the hash of `r`.
    ancestorHash setup.message.blockEnv.blockHashes setup.message.blockEnv.number
      r.block.header.number = U256.fromBeBytes r.hash := by
  obtain ⟨number, hashes⟩ := prepareTraceCall_blockHashes found set prepared
  rw [number, hashes]
  exact ancestorHash_renumberedHashes_self lt window

end ChainView

end EthLib.Execution.Rpc
