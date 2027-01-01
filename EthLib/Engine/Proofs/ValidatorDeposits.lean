module

public import EthLib.Engine.Proofs.DepositContract
public import Mathlib.Data.List.Defs
import EthLib.Consensus.Proofs.Transition.ValidatorKeys
import Mathlib.Data.List.Dedup
import Mathlib.Data.List.Nodup

/-!
# Validator counts along a run from genesis

Each distinct validator key costs at least one successful call to the deposit contract.

[EIP-6110] supplies the requests, which [EIP-7732] moves to the child of the payload's block.

[EIP-6110]: https://eips.ethereum.org/EIPS/eip-6110#block-validity
[EIP-7732]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-7732.md#state-transition
-/

@[expose] public section

namespace EthLib.Engine

open Base Consensus Execution.Blocks Serialization.Ssz

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}
variable {g x y last : ForkedBeaconState preset} {deposits : Array Deposit}
variable {calls : List DepositCall} {contract : DepositContract}

/-- Each legacy deposit matches the call at its index in the history so far. -/
def LegacyDeposits (calls : List DepositCall) (start : Nat) (deposits : Array Deposit) : Prop :=
  ∀ i deposit, deposits[i]? = some deposit →
    ∃ call, calls[start + i]? = some call ∧ call.Carries deposit.data

/-- Some logs hold the events of the batch in order and decode to these requests. -/
def DepositLogs (addr : Address) (prior contract : DepositContract) (batch : List DepositCall)
    (requests : DepositRequests preset fork) : Prop :=
  ∃ events logs bytes,
    batch.foldlM depositStepWithEvent (prior, []) = .ok (contract, events) ∧
    (logs.filter (isDepositLog addr)).map (·.data) = events.map depositEventBytes ∧
    depositRequests addr logs = .ok bytes ∧
    SszType.deserialize (DepositRequests preset fork) bytes = .ok requests

/-- A block reads legacy deposits by index and requests decoded from the events of its batch. -/
def StepDeposits (calls batch : List DepositCall) (prior contract : DepositContract) :
    {x y : ForkedBeaconState preset} → Step config checks x y → Prop
  -- A slot can process queued deposits without any new calls.
  | _, _, .slot _ => batch = []
  | x, _, .block _ signed _ _ =>
    let body := signed.message.body
    -- Before Heze, the block takes legacy deposits by index.
    (∀ before, LegacyDeposits calls (x.state.eth1DepositIndex before).toNat
      (body.deposits before).data) ∧
    -- Electra and Fulu take the deposits of this block's payload.
    (∀ electra, DepositLogs config.DEPOSIT_CONTRACT_ADDRESS prior contract batch
      (body.executionRequests electra).deposits) ∧
    -- Gloas takes the parent's requests, empty if the child skips the parent's payload.
    (∀ gloas, DepositLogs config.DEPOSIT_CONTRACT_ADDRESS prior contract batch
      (body.parentExecutionRequests gloas).deposits)

/-- One continuous history of successful deposit calls backs genesis and the steps of a run. -/
def DepositHistory (deposits : Array Deposit) :
    {last : ForkedBeaconState preset} → Run config checks g last →
      List DepositCall → DepositContract → Prop
  | _, .nil, calls, contract =>
    calls.foldlM (fun s a => Prod.fst <$> s.deposit a) DepositContract.empty = .ok contract ∧
      LegacyDeposits calls 0 deposits
  | _, .snoc pre step, calls, contract =>
    ∃ earlier prior batch,
      calls = earlier ++ batch ∧ DepositHistory deposits pre earlier prior ∧
      -- The batch starts with the contract left by the preceding steps.
      batch.foldlM (fun s a => Prod.fst <$> s.deposit a) prior = .ok contract ∧
      StepDeposits calls batch prior contract step

private theorem LegacyDeposits.carried {start : Nat} {deposit : Deposit}
    (legacy : LegacyDeposits calls start deposits) (member : deposit ∈ deposits) :
    ∃ call ∈ calls, call.Carries deposit.data := by
  obtain ⟨i, found⟩ := Array.mem_iff_getElem?.mp member
  obtain ⟨call, atIndex, fields⟩ := legacy i deposit found
  exact ⟨call, List.mem_of_getElem? atIndex, fields⟩

private theorem DepositLogs.carried
    -- The contract address and the state before the batch.
    {addr : Address} {prior : DepositContract}
    -- This batch succeeds from that state.
    (success : calls.foldlM (fun s a => Prod.fst <$> s.deposit a) prior = .ok contract)
    -- The list decodes from logs that hold the events of that batch.
    {requests : DepositRequests preset fork}
    (source : DepositLogs addr prior contract calls requests)
    -- The request occurs in that list.
    {request : DepositRequest} (member : request ∈ requests.data) :
    -- A call in this batch carries all its deposit fields.
    ∃ call ∈ calls, call.Carries request.depositData := by
  obtain ⟨events, logs, bytes, replay, filtered, parsed, decoded⟩ := source
  obtain ⟨_, reqs, emitted, matchesCalls, read⟩ :=
    exists_depositRequests_of_foldlM_deposit success
  -- Determinism identifies both the events and the extracted bytes.
  rw [replay] at emitted
  cases emitted
  obtain ⟨_, parsed', result⟩ := read addr logs filtered
  rw [parsed] at parsed'
  cases parsed'
  have inside := Array.mem_toList_iff.mpr member
  rw [(result preset fork).2 requests decoded] at inside
  -- Read the matching call at the same position, even if the key occurs several times.
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp inside
  have fits : i < (calls.zipIdx prior.depositCount).length := by
    rw [matchesCalls.length_eq]
    exact hi
  exact ⟨_, List.fst_mem_of_mem_zipIdx (List.getElem_mem fits), (matchesCalls.get fits hi).1⟩

private theorem StepDeposits.carried {earlier batch : List DepositCall} {prior : DepositContract}
    {step : Step config checks x y}
    (success : batch.foldlM (fun s a => Prod.fst <$> s.deposit a) prior = .ok contract)
    (backed : StepDeposits (earlier ++ batch) batch prior contract step)
    {data : DepositData} (input : step.Deposit data) :
    ∃ call ∈ earlier ++ batch, call.Carries data := by
  cases step with
  | slot => exact False.elim input
  | block engine signed due ok =>
    obtain ⟨legacy, current, parent⟩ := backed
    -- The legacy index can point into an earlier batch.
    rcases input with ⟨before, deposit, member, rfl⟩ | ⟨electra, request, member, rfl⟩ |
      ⟨gloas, request, member, rfl⟩
    · exact (legacy before).carried member
    · obtain ⟨call, found, fields⟩ := (current electra).carried success member
      exact ⟨call, List.mem_append_right _ found, fields⟩
    · obtain ⟨call, found, fields⟩ := (parent gloas).carried success member
      exact ⟨call, List.mem_append_right _ found, fields⟩

variable {run : Run config checks g last}

/-- The calls of a history succeed in order from the empty contract. -/
theorem DepositHistory.foldlM_eq_ok (history : DepositHistory deposits run calls contract) :
    calls.foldlM (fun s a => Prod.fst <$> s.deposit a) DepositContract.empty = .ok contract := by
  induction run generalizing calls contract with
  | nil => exact history.1
  | snoc pre step ih =>
    obtain ⟨earlier, prior, batch, rfl, previous, success, _⟩ := history
    rw [List.foldlM_append, ih previous]
    exact success

/-- A call of the history carries each genesis deposit and each deposit of the run. -/
theorem DepositHistory.exists_carries (history : DepositHistory deposits run calls contract)
    {data : DepositData}
    -- The data is that of a genesis deposit or of a deposit the run takes in.
    (input : (∃ deposit ∈ deposits, deposit.data = data) ∨ run.Deposit data) :
    ∃ call ∈ calls, call.Carries data := by
  induction run generalizing calls contract with
  | nil =>
    rcases input with ⟨deposit, member, rfl⟩ | impossible
    · exact history.2.carried member
    · exact False.elim impossible
  | snoc pre step ih =>
    obtain ⟨earlier, prior, batch, rfl, previous, success, backed⟩ := history
    -- An earlier input stays available when the pending queue finally processes it.
    rw [Run.Deposit, ← or_assoc] at input
    rcases input with old | fresh
    · obtain ⟨call, found, fields⟩ := ih previous old
      exact ⟨call, List.mem_append_left _ found, fields⟩
    · exact backed.carried success fresh

/-- Cutting the run after any step cuts the same history at a prefix of its calls. -/
theorem DepositHistory.exists_prefix {pre : Run config checks g x}
    {tail : Run config checks x last}
    (history : DepositHistory deposits (pre.append tail) calls contract) :
    ∃ earlier prior, earlier <+: calls ∧ DepositHistory deposits pre earlier prior := by
  induction tail generalizing calls contract with
  | nil => exact ⟨calls, contract, List.prefix_refl _, history⟩
  | snoc tail step ih =>
    obtain ⟨earlier, prior, batch, rfl, previous, _, _⟩ := history
    obtain ⟨first, state, initial, backed⟩ := ih previous
    exact ⟨first, state, initial.trans (List.prefix_append _ _), backed⟩

variable {eth1BlockHash : Hash32} {eth1Timestamp : UInt64} {phase0 : g.fork = .phase0}

/-- The registry has at most one entry for each distinct key among the calls. -/
theorem DepositHistory.validators_size_le_distinct
    -- The run starts at the Phase 0 genesis built from these deposits.
    (initialized : initializeBeaconStateFromEth1 config checks eth1BlockHash eth1Timestamp
      deposits phase0 = .ok g.state)
    -- One contract history backs the whole run.
    (history : DepositHistory deposits run calls contract) :
    -- The registry has at most as many entries as the calls have distinct keys.
    last.state.validators.data.size ≤ (calls.map (·.pubkey)).dedup.length := by
  have distinct := (validatorKeys_prefix_and_distinct_of_genesis_chainSteps initialized
    run.chainSteps).2
  -- The bytes identify the public key, so distinct keys give distinct byte lists.
  let bytes := fun key : Cryptography.Bls.BLSPubkey => key.bytes.toList
  have inj : Function.Injective bytes := by
    rintro ⟨a⟩ ⟨b⟩ same
    exact congrArg _ (Vector.toList_inj.mp same)
  have subset : (validatorKeys last.state).map bytes ⊆ (calls.map (·.pubkey)).dedup := by
    intro key member
    obtain ⟨pubkey, registered, rfl⟩ := List.mem_map.mp member
    obtain ⟨data, input, rfl, _⟩ := (run.depositsWitnessed initialized).keys pubkey registered
    obtain ⟨call, found, fields⟩ := history.exists_carries input
    exact List.mem_dedup.mpr (List.mem_map.mpr ⟨call, found, fields.1⟩)
  simpa [validatorKeys] using (List.Nodup.map inj distinct).length_le_of_subset subset

/-- Every validator costs at least one call, so the registry fits the deposit count. -/
theorem DepositHistory.validators_size_le_depositCount
    -- The genesis uses the deposits at the start of the history.
    (initialized : initializeBeaconStateFromEth1 config checks eth1BlockHash eth1Timestamp
      deposits phase0 = .ok g.state)
    -- The calls back this run from genesis.
    (history : DepositHistory deposits run calls contract) :
    last.state.validators.data.size ≤ contract.depositCount := by
  rw [(DepositContract.depositCount_of_foldlM_deposit history.foldlM_eq_ok).1]
  exact Nat.le_trans (history.validators_size_le_distinct initialized)
    (by simpa using (List.dedup_sublist (calls.map (·.pubkey))).length_le)

/-- After each step of a backed run the registry fits the deposit limit, far below `2 ^ 40`. -/
theorem DepositHistory.validators_size_le_of_contains
    -- The genesis uses the deposits at the start of the history.
    (initialized : initializeBeaconStateFromEth1 config checks eth1BlockHash eth1Timestamp
      deposits phase0 = .ok g.state)
    -- The calls back this run from genesis.
    (history : DepositHistory deposits run calls contract)
    -- The step belongs to the run, with its own input and output states.
    {step : Step config checks x y} (member : run.Contains step) :
    -- The registry after the step holds at most `2 ^ 32 - 1` validators.
    y.state.validators.data.size ≤ MAX_DEPOSIT_COUNT := by
  obtain ⟨pre, post, rfl⟩ := run.contains_split step member
  obtain ⟨_, _, _, backed⟩ := history.exists_prefix
  exact Nat.le_trans (backed.validators_size_le_depositCount initialized)
    (DepositContract.depositCount_of_foldlM_deposit backed.foldlM_eq_ok).2

end EthLib.Engine
