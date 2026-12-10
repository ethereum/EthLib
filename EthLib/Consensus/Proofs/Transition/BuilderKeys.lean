module

public import EthLib.Consensus.Proofs.Transition.Trace
import EthLib.Consensus.Proofs.Builders
import EthLib.Consensus.Proofs.Transition.RegisteredDeposits
import EthLib.Consensus.Proofs.Transition.BuilderRequests
import EthLib.Consensus.Proofs.Transition.BuilderDebtBlock
import EthLib.Consensus.Proofs.Transition.BuilderDebtBid
import EthLib.Consensus.Proofs.Transition.BuilderDebtOperations
import EthLib.Consensus.Proofs.Transition.BuilderDebtSlots
import EthLib.Consensus.Proofs.Transition.BuilderDebtWithdrawals
import EthLib.Consensus.Proofs.Transition.ParentPayload
import EthLib.Consensus.Proofs.Transition.StateTransition
import EthLib.Consensus.Proofs.Transition.Upgrade

/-!
# Proofs: every builder key passes key validation

`Run.builderKeysValid`: with the BLS checks, a run keeps every key of the builder registry valid.

A key enters the registry only with a deposit whose signature verifies under it.

A builder deposit request checks it under the builder deposit domain.

The upgrade to Gloas checks it under the deposit domain, for each pending deposit that it onboards.

Every other step keeps the key at each position of the registry.

A state before Gloas has no builder registry, so a run from it keeps every builder key valid.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Cryptography.Bls

variable {preset : Preset} {fork : Fork} {config : Config}

/-- Every key of the builder registry passes key validation; a state before Gloas has none. -/
def BuilderKeysValid (state : BeaconState preset fork) : Prop :=
  ∀ gloas : .glamsterdam ≤ fork, ∀ builder ∈ (state.builders gloas).data,
    ∃ point, G1.keyValidatePoint builder.pubkey.bytes = .ok point

namespace BuilderKeysValid

/-- A state before Gloas has valid builder keys. -/
theorem of_lt (state : BeaconState preset fork) (early : fork < .glamsterdam) :
    BuilderKeysValid state :=
  fun gloas => absurd gloas (Nat.not_le_of_lt early)

/-- A state with the key of each position of the registry keeps their validity. -/
theorem of_keys {state after : BeaconState preset fork} (held : BuilderKeysValid state)
    (keys : ∀ gloas : .glamsterdam ≤ fork, ∀ i : Nat,
      ((after.builders gloas).data[i]?).map (·.pubkey) =
        ((state.builders gloas).data[i]?).map (·.pubkey)) :
    BuilderKeysValid after := by
  intro gloas builder member
  obtain ⟨i, found⟩ := Array.getElem?_of_mem member
  have same := keys gloas i
  rw [found] at same
  cases old : (state.builders gloas).data[i]? with
  | none => simp [old] at same
  | some earlier =>
    rw [old, Option.map_some, Option.map_some, Option.some.injEq] at same
    rw [same]
    exact held gloas earlier (Array.mem_of_getElem? old)

/-- A state with the same builders keeps their validity. -/
theorem of_eq {state after : BeaconState preset fork} (held : BuilderKeysValid state)
    (builders : after.builders = state.builders) : BuilderKeysValid after :=
  held.of_keys fun _ _ => by rw [builders]

/-- Writing a builder with a valid key at a position keeps the validity. -/
theorem putBuilder {state : BeaconState preset fork} (held : BuilderKeysValid state)
    {gloas : .glamsterdam ≤ fork} {index : Nat} (inside : index < (state.builders gloas).data.size)
    {builder : Builder} (valid : ∃ point, G1.keyValidatePoint builder.pubkey.bytes = .ok point) :
    BuilderKeysValid (state.putBuilder gloas index inside builder) := by
  intro gloas' member found
  rcases Array.mem_set_iff.mp found with rfl | ⟨-, old⟩
  · exact valid
  · exact held gloas' _ old

/-- Writing a builder with the key it had keeps the validity. -/
theorem putBuilder_same {state : BeaconState preset fork} (held : BuilderKeysValid state)
    {gloas : .glamsterdam ≤ fork} {index : Nat} (inside : index < (state.builders gloas).data.size)
    {builder : Builder} (same : builder.pubkey = ((state.builders gloas).data[index]).pubkey) :
    BuilderKeysValid (state.putBuilder gloas index inside builder) :=
  held.putBuilder inside (same ▸ held gloas _ (Array.getElem_mem inside))

end BuilderKeysValid

end EthLib.Consensus
