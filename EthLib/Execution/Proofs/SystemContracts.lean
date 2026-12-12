module

public import EthLib.Execution.Blocks.SystemCall
public import EthLib.Execution.Evm.Precompiles.Table
public import EthLib.Execution.Evm.ProtocolVerifiers
public import EthLib.Execution.Evm.TransferLog
public import EthLib.Execution.SystemContracts
public import EthLib.Execution.Transactions.Process

/-!
# Proofs: system contracts

The theorems identify the system contracts and their request types at each fork.

They also show which address sets are disjoint.
-/

@[expose] public section

namespace EthLib.Execution.Blocks

open EthLib.Base
open EthLib.Execution.Evm

/-- An active system contract has the given address and starts no later than the fork. -/
private theorem isSystemContract_iff_exists (fork : Fork) (address : Address) :
    isSystemContract fork address = true ↔
      ∃ contract ∈ SYSTEM_CONTRACTS, contract.since ≤ fork ∧ contract.address = address := by
  simp only [isSystemContract, systemContracts, List.any_eq_true, List.mem_filter,
    decide_eq_true_eq, beq_iff_eq, and_assoc]

/-- Each system contract has a fixed address and a first fork. -/
theorem isSystemContract_iff (fork : Fork) (address : Address) :
    isSystemContract fork address = true ↔
      (Fork.dencun ≤ fork ∧ BEACON_ROOTS_ADDRESS = address) ∨
      (Fork.pectra ≤ fork ∧ HISTORY_STORAGE_ADDRESS = address) ∨
      (Fork.pectra ≤ fork ∧ WITHDRAWAL_REQUEST_PREDEPLOY_ADDRESS = address) ∨
      (Fork.pectra ≤ fork ∧ CONSOLIDATION_REQUEST_PREDEPLOY_ADDRESS = address) ∨
      (Fork.glamsterdam ≤ fork ∧ BUILDER_DEPOSIT_CONTRACT_ADDRESS = address) ∨
      (Fork.glamsterdam ≤ fork ∧ BUILDER_EXIT_CONTRACT_ADDRESS = address) ∨
      (Fork.hegota ≤ fork ∧ VALIDATOR_PQ_REGISTRATION_REQUEST_PREDEPLOY_ADDRESS = address) ∨
      (Fork.hegota ≤ fork ∧ BUILDER_PQ_REGISTRATION_REQUEST_PREDEPLOY_ADDRESS = address) := by
  simp only [isSystemContract_iff_exists, SYSTEM_CONTRACTS, List.mem_cons, List.not_mem_nil,
    or_false, exists_eq_or_imp, exists_eq_left, BEACON_ROOTS_CONTRACT, HISTORY_STORAGE_CONTRACT,
    WITHDRAWAL_REQUEST_CONTRACT, CONSOLIDATION_REQUEST_CONTRACT, BUILDER_DEPOSIT_CONTRACT,
    BUILDER_EXIT_CONTRACT, VALIDATOR_PQ_REGISTRATION_CONTRACT, BUILDER_PQ_REGISTRATION_CONTRACT]

/-- A system contract remains active at every later fork. -/
theorem isSystemContract_mono {fork later : Fork} (h : fork ≤ later) (address : Address)
    (active : isSystemContract fork address = true) : isSystemContract later address = true := by
  obtain ⟨contract, mem, since, eq⟩ := (isSystemContract_iff_exists fork address).mp active
  exact (isSystemContract_iff_exists later address).mpr ⟨contract, mem, Nat.le_trans since h, eq⟩

/-- The active system contracts appear in call order on each fork interval. -/
theorem systemContracts_exact (fork : Fork) :
    (fork < .dencun → systemContracts fork = []) ∧
    (.dencun ≤ fork → fork < .pectra → systemContracts fork = [BEACON_ROOTS_CONTRACT]) ∧
    (.pectra ≤ fork → fork < .glamsterdam →
      systemContracts fork = [BEACON_ROOTS_CONTRACT, HISTORY_STORAGE_CONTRACT,
        WITHDRAWAL_REQUEST_CONTRACT, CONSOLIDATION_REQUEST_CONTRACT]) ∧
    (.glamsterdam ≤ fork → fork < .hegota →
      systemContracts fork = [BEACON_ROOTS_CONTRACT, HISTORY_STORAGE_CONTRACT,
        WITHDRAWAL_REQUEST_CONTRACT, CONSOLIDATION_REQUEST_CONTRACT, BUILDER_DEPOSIT_CONTRACT,
        BUILDER_EXIT_CONTRACT]) ∧
    (.hegota ≤ fork → systemContracts fork = SYSTEM_CONTRACTS) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro early
    cases fork
    all_goals first | rfl | exact absurd early (by decide)
  · intro since early
    cases fork
    all_goals first | rfl | exact absurd since (by decide) | exact absurd early (by decide)
  · intro since early
    cases fork
    all_goals first | rfl | exact absurd since (by decide) | exact absurd early (by decide)
  · intro since early
    cases fork
    all_goals first | rfl | exact absurd since (by decide) | exact absurd early (by decide)
  · intro since
    cases fork
    all_goals first | rfl | exact absurd since (by decide)

/-- The system contract table contains each address at most once. -/
theorem systemContract_addresses_nodup :
    (SYSTEM_CONTRACTS.map (·.address)).Nodup := by
  decide

/-- The active system contracts have distinct addresses at every fork. -/
theorem systemContracts_addresses_nodup (fork : Fork) :
    ((systemContracts fork).map (·.address)).Nodup := by
  have sublist : (systemContracts fork).Sublist SYSTEM_CONTRACTS := List.filter_sublist
  exact (sublist.map SystemContract.address).nodup systemContract_addresses_nodup

/-- System contract addresses are disjoint from the other protocol address sets. -/
theorem systemContract_addresses_disjoint :
    ∀ contract ∈ SYSTEM_CONTRACTS,
      contract.address ∉ Precompiles.ADDRESSES.map (fun n => toAddressMasked (BitVec.ofNat 256 n)) ∧
      contract.address ∉ protocolVerifierAddresses ∧ contract.address ≠ SYSTEM_ADDRESS := by
  intro contract mem
  simp only [SYSTEM_CONTRACTS, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals decide

/-- No precompile, protocol verifier or system caller address is an active system contract. -/
theorem not_isSystemContract_of_disjoint (fork : Fork) (address : Address)
    (reserved : address ∈ Transactions.precompileAddresses fork ∨
      address ∈ protocolVerifierAddresses ∨ address = SYSTEM_ADDRESS) :
    isSystemContract fork address = false := by
  rw [← Bool.not_eq_true, isSystemContract_iff_exists]
  rintro ⟨contract, mem, -, rfl⟩
  obtain ⟨notPrecompile, notVerifier, notSystem⟩ := systemContract_addresses_disjoint contract mem
  rcases reserved with precompile | verifier | system
  · rw [Transactions.precompileAddresses] at precompile
    obtain ⟨n, hn, eq⟩ := List.mem_map.mp precompile
    exact notPrecompile (List.mem_map.mpr ⟨n, (List.mem_filter.mp hn).1, eq⟩)
  · exact notVerifier verifier
  · exact notSystem system

/-- The full table gives request types 1 to 6 in order and omits the two start calls. -/
theorem requestContracts_exact :
    SYSTEM_CONTRACTS.filterMap SystemContract.requestContract? =
      [(1, WITHDRAWAL_REQUEST_PREDEPLOY_ADDRESS),
        (2, CONSOLIDATION_REQUEST_PREDEPLOY_ADDRESS),
        (3, BUILDER_DEPOSIT_CONTRACT_ADDRESS),
        (4, BUILDER_EXIT_CONTRACT_ADDRESS),
        (5, VALIDATOR_PQ_REGISTRATION_REQUEST_PREDEPLOY_ADDRESS),
        (6, BUILDER_PQ_REGISTRATION_REQUEST_PREDEPLOY_ADDRESS)] ∧
    BEACON_ROOTS_CONTRACT.requestContract? = none ∧
    HISTORY_STORAGE_CONTRACT.requestContract? = none :=
  ⟨rfl, rfl, rfl⟩

/-- The request contracts and their type bytes appear in call order at each fork. -/
theorem requestContracts_by_fork (fork : Fork) :
    (fork < .pectra → requestContracts fork = []) ∧
    (.pectra ≤ fork → fork < .glamsterdam →
      requestContracts fork = [(1, WITHDRAWAL_REQUEST_PREDEPLOY_ADDRESS),
        (2, CONSOLIDATION_REQUEST_PREDEPLOY_ADDRESS)]) ∧
    (.glamsterdam ≤ fork → fork < .hegota →
      requestContracts fork = [(1, WITHDRAWAL_REQUEST_PREDEPLOY_ADDRESS),
        (2, CONSOLIDATION_REQUEST_PREDEPLOY_ADDRESS), (3, BUILDER_DEPOSIT_CONTRACT_ADDRESS),
        (4, BUILDER_EXIT_CONTRACT_ADDRESS)]) ∧
    (.hegota ≤ fork →
      requestContracts fork = [(1, WITHDRAWAL_REQUEST_PREDEPLOY_ADDRESS),
        (2, CONSOLIDATION_REQUEST_PREDEPLOY_ADDRESS), (3, BUILDER_DEPOSIT_CONTRACT_ADDRESS),
        (4, BUILDER_EXIT_CONTRACT_ADDRESS),
        (5, VALIDATOR_PQ_REGISTRATION_REQUEST_PREDEPLOY_ADDRESS),
        (6, BUILDER_PQ_REGISTRATION_REQUEST_PREDEPLOY_ADDRESS)]) := by
  obtain ⟨beforeDencun, fromDencun, fromPectra, fromGlamsterdam, fromHegota⟩ :=
    systemContracts_exact fork
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro early
    by_cases since : .dencun ≤ fork
    · exact congrArg (List.filterMap SystemContract.requestContract?) (fromDencun since early)
    · exact congrArg (List.filterMap SystemContract.requestContract?)
        (beforeDencun (Nat.lt_of_not_le since))
  · intro since early
    exact congrArg (List.filterMap SystemContract.requestContract?) (fromPectra since early)
  · intro since early
    exact congrArg (List.filterMap SystemContract.requestContract?) (fromGlamsterdam since early)
  · intro since
    exact (congrArg (List.filterMap SystemContract.requestContract?) (fromHegota since)).trans
      requestContracts_exact.1

end EthLib.Execution.Blocks
