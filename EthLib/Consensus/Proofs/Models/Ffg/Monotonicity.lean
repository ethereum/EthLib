module

public import EthLib.Consensus.Proofs.Models.Ffg.Model

import EthLib.Consensus.Proofs.Models.Ffg.PlausibleLiveness

/-!
# Proofs: adding votes and allowed weights preserves Casper FFG finality

So does a change of the validator sets where no checkpoint has a weight.

The definitions of justification and finalization follow Gasper §4.4 and Definition 4.9.

The paper is [arXiv 2003.03052v3](https://arxiv.org/abs/2003.03052v3).
-/

@[expose] public section

namespace EthLib.Consensus.Models.Ffg

variable {ν β : Type*} {V U : Checkpoint β → Finset ν}
  {W W' : Checkpoint β → Set (ν → ℕ)} {votes votes' : Set (Vote ν β)}

variable [Preorder β] {genesis : β}

/-- Adding votes and allowed weights keeps a slack link with the same validator sets. -/
theorem SlackLink.mono {s t : Checkpoint β}
    (linked : SlackLink V U W votes s t)
    (weights : ∀ c, W c ⊆ W' c) (more : votes ⊆ votes') : SlackLink V U W' votes' s t := by
  -- A slack link needs one allowed weight function under which its voters meet the bound.
  obtain ⟨epochs, chain, w, allowed, bound⟩ := linked
  -- Adding allowed weights keeps that witness.
  refine ⟨epochs, chain, w, weights t allowed, bound.trans ?_⟩
  -- Adding votes can only increase its voting stake.
  exact Nat.add_le_add_right
    (Nat.mul_le_mul_left 3 (stake_mono (signers_mono (U := V t) more s t))) _

/-- Adding votes and allowed weights keeps a slack-justified checkpoint. -/
theorem SlackJustified.mono {c : Checkpoint β}
    (justified : SlackJustified V U W genesis votes c)
    (weights : ∀ c, W c ⊆ W' c) (more : votes ⊆ votes') :
    SlackJustified V U W' genesis votes' c :=
  -- The links keep their justification derivation.
  justified.imp fun linked => linked.mono weights more

/-- Adding votes and allowed weights keeps a slack-finalized checkpoint. -/
theorem SlackFinalized.mono {c : Checkpoint β}
    (finalized : SlackFinalized V U W genesis votes c)
    (weights : ∀ c, W c ⊆ W' c) (more : votes ⊆ votes') :
    SlackFinalized V U W' genesis votes' c :=
  -- The links keep their finalization derivation.
  finalized.imp fun linked => linked.mono weights more

/-- Two slack-finalized checkpoints remain so under the unions of their votes and allowed weights.

The validator sets, second sets and genesis are the same in both derivations. -/
theorem SlackFinalized.union {c₁ c₂ : Checkpoint β}
    (first : SlackFinalized V U W genesis votes c₁)
    (second : SlackFinalized V U W' genesis votes' c₂) :
    SlackFinalized V U (fun c => W c ∪ W' c) genesis (votes ∪ votes') c₁ ∧
      SlackFinalized V U (fun c => W c ∪ W' c) genesis (votes ∪ votes') c₂ :=
  ⟨first.mono (fun _ => Set.subset_union_left) Set.subset_union_left,
    second.mono (fun _ => Set.subset_union_right) Set.subset_union_right⟩

/-- A slack link holds under sets that agree on its target, when the target has a weight. -/
theorem SlackLink.congr_sets {V' U' : Checkpoint β → Finset ν} {s t : Checkpoint β}
    (agree : (W t).Nonempty → V' t = V t ∧ U' t = U t)
    (linked : SlackLink V U W votes s t) : SlackLink V' U' W votes s t := by
  -- The witness weight shows that the target has a weight, so both sets agree there.
  obtain ⟨epochs, chain, w, allowed, bound⟩ := linked
  obtain ⟨sameV, sameU⟩ := agree ⟨w, allowed⟩
  exact ⟨epochs, chain, w, allowed, sameV.symm ▸ sameU.symm ▸ bound⟩

/-- A slack-finalized checkpoint stays so under sets that agree wherever a checkpoint has weight. -/
theorem SlackFinalized.congr_sets {V' U' : Checkpoint β → Finset ν} {c : Checkpoint β}
    (agree : ∀ c, (W c).Nonempty → V' c = V c ∧ U' c = U c)
    (finalized : SlackFinalized V U W genesis votes c) : SlackFinalized V' U' W genesis votes c :=
  finalized.imp fun linked => linked.congr_sets (agree _)

/-- A slack-justified checkpoint stays so under sets that agree wherever a checkpoint has weight. -/
theorem SlackJustified.congr_sets {V' U' : Checkpoint β → Finset ν} {c : Checkpoint β}
    (agree : ∀ c, (W c).Nonempty → V' c = V c ∧ U' c = U c)
    (justified : SlackJustified V U W genesis votes c) :
    SlackJustified V' U' W genesis votes c := by
  -- Each link of the derivation holds under the agreeing sets.
  exact justified.imp fun linked => linked.congr_sets (agree _)

/-- A slack-justified checkpoint is the genesis checkpoint, or has a weight. -/
theorem SlackJustified.genesis_or_weighed {c : Checkpoint β}
    (justified : SlackJustified V U W genesis votes c) :
    c = { block := genesis, epoch := 0 } ∨ (W c).Nonempty := by
  cases justified with
  -- The root is the genesis checkpoint.
  | root => exact .inl rfl
  -- The last link has a witness weight allowed for its target.
  | link _ linked =>
    obtain ⟨_, _, w, allowed, _⟩ := linked
    exact .inr ⟨w, allowed⟩

end EthLib.Consensus.Models.Ffg
