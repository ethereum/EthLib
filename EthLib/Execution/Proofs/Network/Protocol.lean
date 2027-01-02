module

public import EthLib.Execution.Network.Protocol
import EthLib.Networking.Proofs.Devp2p.P2p

/-!
# Proofs: the versions of the eth capability

A version and its number determine each other.

So the number that a node announces in Hello or in Status names at most one version.

The order of the versions is the order of their numbers.

The eth count of message IDs is nonzero exactly on the capabilities of the eth versions.

Two peers negotiate a version exactly when both list it and share no higher version of eth.
-/

@[expose] public section

namespace EthLib.Execution.Network

namespace EthVersion

/-- The number of a version reads back to that version. -/
theorem ofNumber?_number (v : EthVersion) : ofNumber? v.number = some v := by
  cases v <;> rfl

/-- A number reads to a version exactly when it is the number of that version. -/
theorem ofNumber?_eq_some_iff {n : Nat} {v : EthVersion} : ofNumber? n = some v ↔ v.number = n := by
  constructor
  · intro h
    unfold ofNumber? at h
    split at h <;> cases h <;> rfl
  · rintro rfl
    exact ofNumber?_number v

/-- Two versions with one number are one version. -/
theorem number_injective : Function.Injective number := fun a b h => by
  have := ofNumber?_number a
  rwa [h, ofNumber?_number, Option.some.injEq, eq_comm] at this

/-- A version is at or before another exactly when its number is at most the other's. -/
theorem le_iff_number_le {a b : EthVersion} : a ≤ b ↔ a.number ≤ b.number := by
  cases a <;> cases b <;> decide

/-- A version is before another exactly when its number is below the other's. -/
theorem lt_iff_number_lt {a b : EthVersion} : a < b ↔ a.number < b.number := by
  cases a <;> cases b <;> decide

/-- Every version has at least one message ID. -/
theorem messageCount_ne_zero (v : EthVersion) : v.messageCount ≠ 0 := by
  cases v <;> decide

end EthVersion

/-- The multiplexing of RLPx gives an eth capability the message count of its version. -/
theorem ethLength_capability (v : EthVersion) : ethLength v.capability = v.messageCount := by
  cases v <;> rfl

/-- The eth count of message IDs is nonzero exactly on the capability of an eth version. -/
theorem ethLength_ne_zero_iff {c : Networking.Devp2p.Capability} :
    ethLength c ≠ 0 ↔ ∃ v : EthVersion, v.capability = c := by
  constructor
  · intro h
    unfold ethLength at h
    split at h
    next hname =>
      cases hv : EthVersion.ofNumber? c.version with
      | none => simp [hv] at h
      | some v =>
        refine ⟨v, ?_⟩
        cases c
        simp only [EthVersion.capability, Networking.Devp2p.Capability.mk.injEq]
        exact ⟨hname.symm, EthVersion.ofNumber?_eq_some_iff.mp hv⟩
    · exact absurd rfl h
  · rintro ⟨v, rfl⟩
    rw [ethLength_capability]
    exact EthVersion.messageCount_ne_zero v

open Networking.Devp2p in
/-- Two peers negotiate a version of eth exactly when both list it and share no higher version. -/
theorem negotiatedVersion_eq_some_iff {ours theirs : List Capability} {v : EthVersion} :
    -- The peers negotiate the version.
    negotiatedVersion ours theirs = some v ↔
      -- Both peers list the version.
      v.capability ∈ ours ∧ v.capability ∈ theirs ∧
        -- Every version of eth that both peers list is at most this one.
        ∀ d ∈ ours, d ∈ theirs → d.name = ETH_NAME → d.version ≤ v.number := by
  unfold negotiatedVersion
  constructor
  · intro negotiated
    cases found : (sharedCapabilities ours theirs).find? (·.name = ETH_NAME) with
    | none => simp [found] at negotiated
    | some c =>
      simp only [found, Option.bind_some, EthVersion.ofNumber?_eq_some_iff] at negotiated
      have isEth : c.name = ETH_NAME := by simpa using List.find?_some found
      obtain ⟨inOurs, inTheirs, noHigher⟩ :=
        mem_sharedCapabilities_iff.mp (List.mem_of_find?_eq_some found)
      have isVersion : c = v.capability := by
        cases c
        simp_all [EthVersion.capability]
      subst isVersion
      exact ⟨inOurs, inTheirs, fun d hd hd' dIsEth => noHigher d hd hd' dIsEth⟩
  · rintro ⟨inOurs, inTheirs, noHigher⟩
    have shared : v.capability ∈ sharedCapabilities ours theirs :=
      mem_sharedCapabilities_iff.mpr ⟨inOurs, inTheirs, noHigher⟩
    obtain ⟨c, found⟩ :
        ∃ c, (sharedCapabilities ours theirs).find? (·.name = ETH_NAME) = some c :=
      Option.isSome_iff_exists.mp
        (List.find?_isSome.mpr ⟨_, shared, by simp [EthVersion.capability]⟩)
    have isEth : c.name = ETH_NAME := by simpa using List.find?_some found
    obtain ⟨cInOurs, cInTheirs, cNoHigher⟩ :=
      mem_sharedCapabilities_iff.mp (List.mem_of_find?_eq_some found)
    have atLeast : v.number ≤ c.version :=
      cNoHigher _ inOurs inTheirs (by simp [EthVersion.capability, isEth])
    have atMost : c.version ≤ v.number := noHigher c cInOurs cInTheirs isEth
    rw [found, Option.bind_some, show c.version = v.number by omega, EthVersion.ofNumber?_number]

end EthLib.Execution.Network
