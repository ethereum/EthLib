module

public import EthLib.Base.ChainConfig.Networks
public import EthLib.Base.Proofs.ChainConfig.Basic

/-!
# Proofs: mainnet, Hoodi and Sepolia

Each network is ordered, has an active fork at every block, and sets no blob schedule of its own.
-/

@[expose] public section

namespace EthLib.Base

namespace ChainConfig

variable {n t : Nat} {f : Fork}

/-! ## Mainnet -/

/-- Mainnet lists its forks in the order of the timeline, with activations in order. -/
theorem mainnet_ordered : mainnet.Ordered := by
  decide

/-- Some fork is active at every block of mainnet, since Frontier holds from block 0. -/
theorem mainnet_activeFork_isSome (n t : Nat) : ∃ f, mainnet.activeFork n t = some f := by
  cases h : mainnet.activeFork n t with
  | none =>
    have := activeFork_eq_none_iff.mp h .frontier (.block 0) (by decide)
    simp [Activation.reached] at this
  | some f => exact ⟨f, rfl⟩

/-- Constantinople is never active on mainnet, since Petersburg activates at the same block. -/
theorem mainnet_activeFork_ne_constantinople (n t : Nat) :
    mainnet.activeFork n t ≠ some .constantinople := by
  refine activeFork_ne_of_shadowed (g := .petersburg) (by decide) fun a ha => ?_
  simp [mainnet] at ha
  subst ha
  decide

/-- The active fork of mainnet is never a fork of the consensus layer alone. -/
theorem mainnet_activeFork_ne_consensus (h : mainnet.activeFork n t = some f) :
    f ≠ .phase0 ∧ f ≠ .altair ∧ f ≠ .bellatrix := by
  obtain ⟨⟨a, ha, -⟩, -⟩ := activeFork_eq_some_iff.mp h
  have hf : f ∈ mainnet.activations.map Prod.fst := List.mem_map.mpr ⟨_, ha, rfl⟩
  revert hf
  cases f <;> decide

/-- Every fork of mainnet before Paris activates by block number. -/
theorem mainnet_block_of_lt_paris :
    ∀ g a, (g, a) ∈ mainnet.activations → g < .paris → ∃ k, a = .block k := by
  intro g a hm hlt
  have hall : mainnet.activations.all
      (fun (g, a) => !decide (g < .paris) || a matches .block _) = true := by
    decide
  cases a with
  | block k => exact ⟨k, rfl⟩
  | time _ =>
    have h := List.all_eq_true.mp hall _ hm
    simp [hlt] at h

/-- Mainnet sets no blob schedule of its own, so each fork keeps the blob schedule of its EIPs. -/
theorem mainnet_blobScheduleAt (n t : Nat) : mainnet.blobScheduleAt n t = none := rfl

/-! ## Hoodi -/

/-- Hoodi lists its forks in the order of the timeline, with activations in order. -/
theorem hoodi_ordered : hoodi.Ordered := by
  decide

/-- Some fork is active at every block of Hoodi, since Frontier holds from block 0. -/
theorem hoodi_activeFork_isSome (n t : Nat) : ∃ f, hoodi.activeFork n t = some f := by
  cases h : hoodi.activeFork n t with
  | none =>
    have := activeFork_eq_none_iff.mp h .frontier (.block 0) (by decide)
    simp [Activation.reached] at this
  | some f => exact ⟨f, rfl⟩

/-- Every block of Hoodi has at least the rules of Dencun. -/
theorem hoodi_dencun_le (h : hoodi.activeFork n t = some f) : .dencun ≤ f := by
  have hDencun : (Fork.dencun, Activation.time 0) ∈ hoodi.activations := by decide
  obtain ⟨-, hmax⟩ := activeFork_eq_some_iff.mp h
  exact hmax .dencun (.time 0) hDencun (by simp [Activation.reached])

/-- Hoodi sets no blob schedule of its own, so each fork keeps the blob schedule of its EIPs. -/
theorem hoodi_blobScheduleAt (n t : Nat) : hoodi.blobScheduleAt n t = none := rfl

/-! ## Sepolia -/

/-- Sepolia lists its forks in the order of the timeline, with activations in order. -/
theorem sepolia_ordered : sepolia.Ordered := by
  decide

/-- Some fork is active at every block of Sepolia, since Frontier holds from block 0. -/
theorem sepolia_activeFork_isSome (n t : Nat) : ∃ f, sepolia.activeFork n t = some f := by
  cases h : sepolia.activeFork n t with
  | none =>
    have := activeFork_eq_none_iff.mp h .frontier (.block 0) (by decide)
    simp [Activation.reached] at this
  | some f => exact ⟨f, rfl⟩

/-- Every block of Sepolia has at least the rules of London. -/
theorem sepolia_london_le (h : sepolia.activeFork n t = some f) : .london ≤ f := by
  have hLondon : (Fork.london, Activation.block 0) ∈ sepolia.activations := by decide
  obtain ⟨-, hmax⟩ := activeFork_eq_some_iff.mp h
  exact hmax .london (.block 0) hLondon (by simp [Activation.reached])

/-- Sepolia sets no blob schedule of its own, so each fork keeps the blob schedule of its EIPs. -/
theorem sepolia_blobScheduleAt (n t : Nat) : sepolia.blobScheduleAt n t = none := rfl

end ChainConfig

end EthLib.Base
