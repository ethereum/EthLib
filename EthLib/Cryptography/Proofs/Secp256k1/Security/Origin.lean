module

public import EthLib.Cryptography.Proofs.Secp256k1.Security.JointGame
public import EthLib.Cryptography.Proofs.TaggedLazyPermutation

/-!
# Proofs: where the pair of a forgery entered the cache of `Π`

In the joint game, each pair of the cache of `Π` carries its origin.

A forgery that wins has its pair in the final cache, tagged `forward` if the check asked it first.

Otherwise the pair keeps the tag it had before the check.

Source: [Fersch, Kiltz, Poettering, CCS 2016][fkp], §4.1, §4.2, Theorems 1 and 2, Figures 5 to 7.

[fkp]: https://doi.org/10.1145/2976749.2978413
-/

@[expose] public section

namespace EthLib.Cryptography.Secp256k1.Security

open OracleComp OracleSpec LazyPermutation

variable {F G A M τ : Type}

/-- How a pair of the cache of `Π` entered it. -/
inductive Origin where
  -- The proof of their Theorem 2, §4.2, splits on a forward or an inverse query.
  --
  -- That is line 12 of their Figure 7.
  --
  -- Their Definition 4 assumes that the forger asked every query its verification needs.
  --
  -- Their §4.2 reads this as a forward query at `φ(R)`, or an inverse query that returned `φ(R)`.
  --
  -- Here the check asks for `φ(R)` instead, and that query would count as one more forward query.
  /-- A new pair from a forward query of the adversary, or from the query of the final check. -/
  | forward
  /-- A new pair from an inverse query of the adversary. -/
  | inverse
  -- The proof of their Theorem 1, §4.1, splits on whether the pair is in the list `Π_S`.
  --
  -- That is line 27 of their Figure 6.
  --
  -- The tag `signing` is coarser than `Π_S`.
  --
  -- The real signer asks `Π` once per nonzero nonce it tries.
  --
  -- A failed nonce leaves a pair with no signature.
  --
  -- The simulated signer of their Game G3, Figure 5, sets only the pairs of its signatures.
  --
  -- So the step to that signer needs an argument for those other pairs.
  /-- A new pair from a query of the signing oracle, for any nonce it tries. -/
  | signing
  deriving DecidableEq

variable [DecidableEq M] [FinEnum A]

variable [Field F] [DecidableEq F] [AddCommGroup G] [Module F G] [DecidableEq G]

/-- Erase the tags of the joint run over tagged caches.

The result is the joint run over the lazy permutation.

The tags of the adversary and of the signer may differ. -/
theorem map_jointRun_taggedLazyPermOracle (scheme : Scheme F G A M)
    (adversary : Adversary F G A M) (X : G) (fA iA fS iS : τ) (init : TaggedCache A τ)
    (fresh : M → PermComp A (Option (F × F))) :
    Prod.map id TaggedCache.untag <$>
        jointRun scheme adversary X (taggedLazyPermOracle fA iA) init
          (liftFresh (taggedLazyPermOracle fS iS) fresh) =
      jointRun scheme adversary X lazyPermOracle init.untag (liftFresh lazyPermOracle fresh) :=
  map_jointRun_of_proj scheme adversary X _ _ init _ _ TaggedCache.untag
    (map_run_taggedLazyPermOracle fA iA)
    (map_run_liftFresh_of_proj _ _ TaggedCache.untag (map_run_taggedLazyPermOracle fS iS) fresh)

omit [DecidableEq M] in
/-- A check that accepts leaves the pair of the forgery in the tagged cache.

The pair is `(φ(R), β)`, where `R = (H(m) g + t X) / s` and `ψ(β) = t`.

Its tag is the one that `φ(R)` had before the check, or `fA` if the check asked it first. -/
theorem lookup_of_mem_support_verifyQ_taggedLazyPermOracle (scheme : Scheme F G A M) (fA iA : τ)
    {X : G} {m : M} {t s : F} {c c' : TaggedCache A τ}
    (h : (true, c') ∈ support ((simulateQ (unifSpec.passthrough + taggedLazyPermOracle fA iA)
      (verifyQ scheme X m t s)).run c)) :
    ∃ β, c'.lookupTagged (scheme.encode (s⁻¹ • (scheme.hash m • scheme.g + t • X))) =
      some (β, ((c.lookupTagged (scheme.encode (s⁻¹ • (scheme.hash m • scheme.g + t • X)))).map
        Prod.snd).getD fA) ∧ scheme.reduce β = t := by
  unfold verifyQ at h
  dsimp only at h
  split_ifs at h with hg
  · simp only [conversionQ, simulateQ_map, Functor.map_map, StateT.run_map,
      support_map, Set.mem_image, Prod.mk.injEq] at h
    obtain ⟨⟨b, c₁⟩, hb, hdec, rfl⟩ := h
    have ho := lookup_of_mem_support_taggedLazyPermOracle_forward fA iA
      (by
        rw [MonadAttach.mem_support]
        simpa [HasQuery.instOfMonadLift_query, simulateQ_query, add_apply_inr] using hb)
    exact ⟨b, ho, by simpa using hdec⟩
  · simp at h

/-- A forgery that wins the joint run over a tagged cache has its pair in the final cache. -/
theorem lookup_of_mem_support_jointRun_taggedLazyPermOracle
    -- The scheme, the adversary, the key `X`, the tags `fA` and `iA`, and the starting cache.
    (scheme : Scheme F G A M)
    (adversary : Adversary F G A M) {X : G} (fA iA : τ) {init : TaggedCache A τ}
    -- Any signer of new messages, a forgery `(m, t, s)` and a signing cache.
    {fresh : FreshSigner F M (TaggedCache A τ)} {m : M} {t s : F} {cache : Cache F M}
    -- The final tagged cache.
    {c : TaggedCache A τ}
    -- The joint run can end with the forgery, a passed check, the signing cache and `c`.
    (h : (((m, t, s), true, cache), c) ∈
      support (jointRun scheme adversary X (taggedLazyPermOracle fA iA) init fresh)) :
    -- Some cache `c₀` and answer `β` are as follows.
    ∃ (c₀ : TaggedCache A τ) (β : A),
      -- The adversary's run can end with the forgery, the signing cache and `c₀`.
      ((m, t, s), (cache, c₀)) ∈ support ((simulateQ (jointImpl (taggedLazyPermOracle fA iA)
        fresh) (adversary.main X)).run ([], init)) ∧
      -- It leaves `m` unsigned.
      signed cache m = false ∧
      -- The cache `c₀` is a suffix of `c`.
      c₀ <:+ c ∧
      -- In `c`, the encoding `φ(R)` of `R = (H(m) g + t X) / s` has the answer `β`.
      c.lookupTagged (scheme.encode (s⁻¹ • (scheme.hash m • scheme.g + t • X))) =
        -- Its tag is the one that `φ(R)` had in `c₀`, or `fA` if the check asked it first.
        some (β, ((c₀.lookupTagged (scheme.encode (s⁻¹ • (scheme.hash m • scheme.g + t • X)))).map
          Prod.snd).getD fA) ∧
      -- The map `ψ` takes `β` to `t`.
      scheme.reduce β = t := by
  -- No theorem yet ties that earlier tag to the call that set it.
  simp only [jointRun, support_bind, Set.mem_iUnion] at h
  obtain ⟨⟨⟨m', t', s'⟩, cache', c₁⟩, hrun, h⟩ := h
  by_cases hs : signed cache' m'
  · simp [hs] at h
  · simp only [hs, Bool.false_eq_true, ite_false, support_map, Set.mem_image,
      Prod.mk.injEq] at h
    obtain ⟨⟨b, c₂⟩, hb, ⟨⟨rfl, rfl, rfl⟩, rfl, rfl⟩, rfl⟩ := h
    obtain ⟨β, hβ⟩ := lookup_of_mem_support_verifyQ_taggedLazyPermOracle scheme fA iA hb
    exact ⟨c₁, β, hrun, by simpa using hs,
      suffix_of_mem_support_simulateQ_taggedLazyPermOracle fA iA _ c₁ _ hb, hβ⟩

variable [SampleableType F]

/-- The joint lazy game with each pair of the cache of `Π` tagged by its origin.

The adversary tags its pairs `forward` or `inverse`, and the final check `forward`.

The signer tags its pairs `signing`. -/
def taggedJointExperiment (scheme : Scheme F G A M) (fuel : ℕ) (adversary : Adversary F G A M) :
    ProbComp (((M × F × F) × Bool × Cache F M) × TaggedCache A Origin) := do
  let x ← $ᵗ F
  -- The joint game runs the adversary, the signer and the final check against one cache of `Π`.
  --
  -- The final check asks `Π` as the adversary does, so a new pair of the check is tagged `forward`.
  jointRun scheme adversary (x • scheme.g) (taggedLazyPermOracle .forward .inverse) []
    (liftFresh (taggedLazyPermOracle .signing .signing) fun m => signFreshQ scheme x m fuel)

/-- Erase the tags of the tagged joint game, and it is the joint lazy game. -/
theorem map_taggedJointExperiment (scheme : Scheme F G A M) (fuel : ℕ)
    (adversary : Adversary F G A M) :
    Prod.map id TaggedCache.untag <$> taggedJointExperiment scheme fuel adversary =
      jointExperiment scheme fuel adversary := by
  simp only [taggedJointExperiment, jointExperiment, map_bind]
  exact bind_congr fun x => map_jointRun_taggedLazyPermOracle scheme adversary _ _ _ _ _ [] _

/-- A run of the tagged joint game is a tagged joint run on the key `x g`, for a key `x`.

The signer of that run signs with the same `x`. -/
theorem mem_support_taggedJointExperiment_iff (scheme : Scheme F G A M) (fuel : ℕ)
    (adversary : Adversary F G A M) {z : ((M × F × F) × Bool × Cache F M) × TaggedCache A Origin} :
    z ∈ support (taggedJointExperiment scheme fuel adversary) ↔
      ∃ x : F, z ∈ support (jointRun scheme adversary (x • scheme.g)
        (taggedLazyPermOracle .forward .inverse) []
        (liftFresh (taggedLazyPermOracle .signing .signing)
          fun m => signFreshQ scheme x m fuel)) := by
  simp [taggedJointExperiment]

end EthLib.Cryptography.Secp256k1.Security
