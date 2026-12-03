module

public import EthLib.Cryptography.Proofs.Xmss.Security.Fresh.Deferral
import EthLib.Cryptography.Proofs.Xmss.Security.XmssSecurity.Translate
import EthLib.Cryptography.Proofs.Xmss.Security.XmssSecurity.Proof.HashInputLemmas

/-!
# Fresh leanXMSS proof: the deterministic classification of a `G2` run

Parsing facts for model hash inputs, and the steps of `G2` at a fixed table.

The run invariant of `G2` gives reveal consistency, cache provenance (L6a) and the slot lemma (L6).

Payload injectivity is EthLib's (`HashInputLemmas`).
-/

@[expose] public section

open OracleComp OracleSpec ENNReal

namespace XmssSecurity.Fresh

/-! ## Parsing model hash inputs -/

/-- Equal tweakable hash inputs under one parameter have equal domains and payloads. -/
theorem tweakableHashInput_inj {P : PublicParameter} {d d' : HashDomain} {p p' : HashInput}
    (h : tweakableHashInput P d p = tweakableHashInput P d' p') : d = d' ∧ p = p' := by
  obtain rfl := domain_eq_of_tweakableHashInput_eq P h
  exact ⟨rfl, payload_eq_of_tweakableHashInput_eq P d h⟩

/-- A parsed input is the tweakable hash input of its domain and payload. -/
theorem parse_spec {P : PublicParameter} {x : HashInput} {d : HashDomain} {p : HashInput}
    (h : parse P x = some (d, p)) : x = tweakableHashInput P d p := by
  unfold parse at h
  split at h
  · rename_i hx
    have := hx.choose_spec
    rw [Option.some.inj h] at this
    exact this.symm
  · cases h

/-- Parsing a tweakable hash input returns its domain and payload. -/
theorem parse_tweakable (P : PublicParameter) (d : HashDomain) (p : HashInput) :
    parse P (tweakableHashInput P d p) = some (d, p) := by
  rcases hp : parse P (tweakableHashInput P d p) with _ | ⟨d', p'⟩
  · unfold parse at hp
    split at hp
    · cases hp
    · rename_i hn
      exact (hn ⟨(d, p), rfl⟩).elim
  · obtain ⟨rfl, rfl⟩ := tweakableHashInput_inj (parse_spec hp).symm
    rfl

/-- The domain of a chain step determines the chain and the step. -/
theorem ChainId.domain_inj {c c' : ChainId} {μ μ' : ChainStep} (h : c.domain μ = c'.domain μ') :
    c = c' ∧ μ = μ' := by
  rcases c with ⟨e, i⟩ | ⟨b, i⟩ <;> rcases c' with ⟨e', i'⟩ | ⟨b', i'⟩ <;>
    simp_all [ChainId.domain]

/-- An input in a chain slot is the chain input of that slot's step and value. -/
theorem chainSlot_spec {P : PublicParameter} {x : HashInput} {h : HidDom} {v : Digest}
    (hx : chainSlot P x = some (h, v)) :
    x = tweakableHashInput P (h.1.domain h.2) (Concrete.digestBytes v) := by
  unfold chainSlot at hx
  split at hx
  · rename_i hh
    cases hx
    exact hh.choose_spec.choose_spec.choose_spec.symm
  · cases hx

/-- The chain input of a step and a value lies in that step's slot, with that value. -/
theorem chainSlot_tweakable (P : PublicParameter) (h : HidDom) (v : Digest) :
    chainSlot P (tweakableHashInput P (h.1.domain h.2) (Concrete.digestBytes v)) = some (h, v) := by
  rcases hcs : chainSlot P (tweakableHashInput P (h.1.domain h.2) (Concrete.digestBytes v)) with
    _ | ⟨h', v'⟩
  · unfold chainSlot at hcs
    split at hcs
    · cases hcs
    · rename_i hn
      exact (hn ⟨h.1, h.2, v, rfl⟩).elim
  · obtain ⟨hd, hp⟩ := tweakableHashInput_inj (chainSlot_spec hcs).symm
    obtain ⟨h1, h2⟩ := ChainId.domain_inj hd
    rw [Concrete.digestBytes_injective hp]
    congr 2
    exact Prod.ext h1 h2

/-- An input in the bottom-digest slot of `a` is the encoding input of its cell. -/
theorem encodingCell_spec {P : PublicParameter} {a : LeafIndex} {x : HashInput}
    {w : Message × Randomness} (h : encodingCell P a x = some w) : x = encodingInput P a w := by
  unfold encodingCell at h
  split at h
  · rename_i hh
    cases h
    exact hh.choose_spec.symm
  · cases h

/-- The encoding input of a cell lies in the bottom-digest slot of `a`, at that cell. -/
theorem encodingCell_encodingInput (P : PublicParameter) (a : LeafIndex)
    (w : Message × Randomness) : encodingCell P a (encodingInput P a w) = some w := by
  rcases hc : encodingCell P a (encodingInput P a w) with _ | w'
  · unfold encodingCell at hc
    split at hc
    · cases hc
    · rename_i hn
      exact (hn ⟨w, rfl⟩).elim
  · exact congrArg some (Concrete.encodingPayload_injective
      (tweakableHashInput_inj (encodingCell_spec hc)).2).symm

/-- When keygen answers `x` with `u`, `x` is the honest input of a keygen position with cell `u`.
-/
theorem keygenAnswer_spec {g : Table} {x : HashInput} {u : HashOutput}
    (h : Id.run (keygenAnswer (M := Id) g x) = some u) :
    ∃ pos, Id.run (honestInput (M := Id) g pos) = x ∧ Id.run (isKeygen (M := Id) g pos) = true ∧
      u = Id.run (readCell (M := Id) g pos) := by
  unfold keygenAnswer at h
  rcases hc : Id.run (candidate (M := Id) g x) with _ | pos
  · simp only [Id.run] at hc
    simp [Id.run, hc] at h
  · simp only [Id.run] at hc
    simp only [Id.run, hc, bind, pure] at h
    split at h
    · rename_i hh
      exact ⟨pos, hh.1, hh.2, (Option.some.inj h).symm⟩
    · cases h

/-- The honest input of a position lies in its slot. -/
theorem honestInput_slot (g : Table) (pos : Pos) :
    ∃ p, Id.run (honestInput (M := Id) g pos) =
      tweakableHashInput (g (.inr .parameter)) pos.slot p := by
  rcases pos with ⟨⟨e, i⟩ | ⟨b, i⟩, μ⟩ | (e | ⟨level, j⟩ | b | ⟨level, j⟩ | ⟨b, c⟩) <;>
    exact ⟨_, rfl⟩

/-- The honest input of a chain step is the chain input of the step's hidden value. -/
theorem honestInput_chain (g : Table) (c : ChainId) (μ : ChainStep) :
    Id.run (honestInput (M := Id) g (.chain c μ)) = tweakableHashInput (g (.inr .parameter))
      (c.domain μ) (Concrete.digestBytes (g (.inl (c, μ)))) := by
  rcases c with ⟨e, i⟩ | ⟨b, i⟩ <;>
    simp [honestInput, chainValue, readHid, readParameter, ChainId.domain, stepDigit, Id.run] <;>
    rfl

/-- Keygen answers no bottom-digest input. -/
theorem keygenAnswer_encodingInput (g : Table) (a : LeafIndex) (w : Message × Randomness) :
    Id.run (keygenAnswer (M := Id) g (encodingInput (g (.inr .parameter)) a w)) = none := by
  rcases hk : Id.run (keygenAnswer (M := Id) g (encodingInput (g (.inr .parameter)) a w)) with
    _ | u
  · rfl
  obtain ⟨pos, hpos, -, -⟩ := keygenAnswer_spec hk
  obtain ⟨p, hp⟩ := honestInput_slot g pos
  have := (tweakableHashInput_inj (hp.symm.trans hpos)).1
  rcases pos with ⟨⟨e, i⟩ | ⟨b, i⟩, μ⟩ | (e | ⟨level, j⟩ | b | ⟨level, j⟩ | ⟨b, c⟩) <;>
    simp [Pos.slot, ChainId.domain] at this

/-- A keygen input in a chain slot carries the slot's hidden value. -/
theorem keygenAnswer_chainSlot {g : Table} {x : HashInput} {u : HashOutput} {h : HidDom}
    {v : Digest} (hk : Id.run (keygenAnswer (M := Id) g x) = some u)
    (hx : chainSlot (g (.inr .parameter)) x = some (h, v)) : v = g (.inl h) := by
  obtain ⟨pos, hpos, -, -⟩ := keygenAnswer_spec hk
  have hxs := chainSlot_spec hx
  rcases pos with ⟨c, μ⟩ | p
  · rw [honestInput_chain] at hpos
    obtain ⟨hd, hp⟩ := tweakableHashInput_inj (hpos.trans hxs)
    obtain ⟨rfl, rfl⟩ := ChainId.domain_inj hd
    exact (Concrete.digestBytes_injective hp).symm
  · obtain ⟨p', hp'⟩ := honestInput_slot g (.off p)
    have := (tweakableHashInput_inj ((hp'.symm.trans hpos).trans hxs)).1
    rcases h with ⟨⟨e, i⟩ | ⟨b, i⟩, μ⟩ <;>
    rcases p with (e | ⟨level, j⟩ | b | ⟨level, j⟩ | ⟨b, c⟩) <;>
      simp [Pos.slot, ChainId.domain] at this

/-- In the identity monad, sequencing a family of values returns that family. -/
theorem idRun_sequenceFin {α : Type} :
    ∀ {k : Nat} (f : Fin k → Id α),
      Id.run (EthLib.Cryptography.HashSig.sequenceFin f) = fun i => Id.run (f i)
  | 0, f => funext fun i => i.elim0
  | k + 1, f => by
    unfold EthLib.Cryptography.HashSig.sequenceFin
    funext i
    simp only [Id.run, bind, pure]
    rw [show (EthLib.Cryptography.HashSig.sequenceFin fun i : Fin k => f i.succ) =
      fun i => Id.run (f i.succ) from idRun_sequenceFin (fun i : Fin k => f i.succ)]
    refine Fin.cases rfl (fun _ => rfl) i

/-! ## Pure answers to the graph's reads -/

section PureReads

variable {n : Type → Type} [Monad n] [LawfulMonad n] (g : Table) (H : QueryImpl TabSpec n)
  (hH : ∀ d, H d = pure (g d))
include hH

/-- Under answers from `g`, a table query returns its cell. -/
theorem simulateQ_tabQuery_pure (d : TabDom) : simulateQ H (tabQuery d) = pure (g d) := by
  unfold tabQuery
  rw [simulateQ_spec_query, hH]

/-- Under answers from `g`, a read of a chain value returns the table's chain value. -/
theorem simulateQ_chainValue_pure (c : ChainId) (μ : Digit) :
    simulateQ H (chainValue tabQuery c μ) = pure (Id.run (chainValue (M := Id) g c μ)) := by
  unfold chainValue readHid
  split <;> exact simulateQ_tabQuery_pure g H hH _

/-- Under answers from `g`, a read of a bottom Merkle node returns the table's node. -/
theorem simulateQ_nodeValue_pure (k : Nat) (j : MerkleNode) :
    simulateQ H (nodeValue tabQuery k j) = pure (Id.run (nodeValue (M := Id) g k j)) := by
  rcases k with _ | k
  · simp only [nodeValue, readCell, simulateQ_map, simulateQ_tabQuery_pure g H hH, map_pure]
    rfl
  · unfold nodeValue
    by_cases hk : k < treeHeight
    · simp only [hk, dite_true, readCell, simulateQ_map, simulateQ_tabQuery_pure g H hH, map_pure]
      rfl
    · simp [hk]

/-- Under answers from `g`, a read of a top Merkle node returns the table's node. -/
theorem simulateQ_topNodeValue_pure (k : Nat) (j : TopNode) :
    simulateQ H (topNodeValue tabQuery k j) = pure (Id.run (topNodeValue (M := Id) g k j)) := by
  rcases k with _ | k
  · simp only [topNodeValue, readCell, simulateQ_map, simulateQ_tabQuery_pure g H hH, map_pure]
    rfl
  · unfold topNodeValue
    by_cases hk : k < treeHeight
    · simp only [hk, dite_true, readCell, simulateQ_map, simulateQ_tabQuery_pure g H hH, map_pure]
      rfl
    · simp [hk]

omit hH in
/-- Sequencing programs that each return a pure value returns the family of those values. -/
theorem simulateQ_sequenceFin_pure {α : Type} :
    ∀ {k : Nat} (f : Fin k → OracleComp TabSpec α) (v : Fin k → α),
      (∀ i, simulateQ H (f i) = pure (v i)) →
        simulateQ H (EthLib.Cryptography.HashSig.sequenceFin f) = pure v
  | 0, f, v, _ => by
    unfold EthLib.Cryptography.HashSig.sequenceFin
    simp only [simulateQ_pure]
    congr 1
    funext i
    exact i.elim0
  | k + 1, f, v, hf => by
    unfold EthLib.Cryptography.HashSig.sequenceFin
    simp only [simulateQ_bind, simulateQ_pure, hf 0,
      simulateQ_sequenceFin_pure (fun i => f i.succ) (fun i => v i.succ) (fun i => hf i.succ),
      pure_bind]
    congr 1
    funext i
    refine Fin.cases rfl (fun _ => rfl) i

/-- Under answers from `g`, building a signature returns the table's signature. -/
theorem simulateQ_buildSig_pure (a : LeafIndex) (ρ : Randomness) (x : Encoding) (ρt : Randomness)
    (xt : Encoding) :
    simulateQ H (buildSig tabQuery a ρ x ρt xt) =
      pure (Id.run (buildSig (M := Id) g a ρ x ρt xt)) := by
  unfold buildSig
  simp only [simulateQ_bind, simulateQ_pure,
    simulateQ_sequenceFin_pure H _ _ (fun i => simulateQ_chainValue_pure g H hH _ _),
    simulateQ_sequenceFin_pure H _ _ (fun i => simulateQ_nodeValue_pure g H hH _ _),
    simulateQ_sequenceFin_pure H _ _ (fun i => simulateQ_topNodeValue_pure g H hH _ _), pure_bind]
  congr 1
  simp only [Id.run_bind, Id.run_pure, idRun_sequenceFin]

/-- Under answers from `g`, a read of a position's cell returns the table's cell. -/
theorem simulateQ_readCell_pure (pos : Pos) :
    simulateQ H (readCell tabQuery pos) = pure (Id.run (readCell (M := Id) g pos)) := by
  rcases pos with ⟨c, μ⟩ | p
  · simp only [readCell, simulateQ_bind, simulateQ_tabQuery_pure g H hH, pure_bind]
    split <;> simp only [readHid, simulateQ_bind, simulateQ_tabQuery_pure g H hH, pure_bind,
      simulateQ_pure] <;> rfl
  · exact simulateQ_tabQuery_pure g H hH _

/-- Under answers from `g`, the honest input of a position is the table's honest input. -/
theorem simulateQ_honestInput_pure (pos : Pos) :
    simulateQ H (honestInput tabQuery pos) = pure (Id.run (honestInput (M := Id) g pos)) := by
  have hc := simulateQ_chainValue_pure g H hH
  have hn := simulateQ_nodeValue_pure g H hH
  have ht := simulateQ_topNodeValue_pure g H hH
  have hq := simulateQ_tabQuery_pure g H hH
  rcases pos with ⟨⟨e, i⟩ | ⟨b, i⟩, μ⟩ | (e | ⟨level, j⟩ | b | ⟨level, j⟩ | ⟨b, c⟩) <;>
    simp only [honestInput, readParameter, chainEnds, topChainEnds, bottomRoot, readTopBase,
      simulateQ_bind, simulateQ_pure, hq, hc, hn, ht, pure_bind,
      simulateQ_sequenceFin_pure H _ _ (fun i => hc _ _), Id.run_bind, idRun_sequenceFin] <;>
    rfl

/-- Under answers from `g`, whether keygen queries a position is the table's decision. -/
theorem simulateQ_isKeygen_pure (pos : Pos) :
    simulateQ H (isKeygen tabQuery pos) = pure (Id.run (isKeygen (M := Id) g pos)) := by
  rcases pos with ⟨c, μ⟩ | (e | ⟨level, j⟩ | b | ⟨level, j⟩ | ⟨b, c⟩) <;>
    simp only [isKeygen, simulateQ_pure] <;> try rfl
  simp only [simulateQ_bind, topSearch,
    simulateQ_searchFrom_of_rest g H (fun r => hH _), pure_bind, simulateQ_pure]
  rfl

/-- Under answers from `g`, the candidate position of an input is the table's candidate. -/
theorem simulateQ_candidate_pure (x : HashInput) :
    simulateQ H (candidate tabQuery x) = pure (Id.run (candidate (M := Id) g x)) := by
  unfold candidate readParameter
  simp only [simulateQ_bind]
  rw [simulateQ_tabQuery_pure g H hH, pure_bind]
  simp only [Id.run_bind]
  rw [show (Id.run (g (Sum.inr RestCell.parameter)) : PublicParameter) = g (.inr .parameter)
    from rfl]
  rcases parse (g (.inr RestCell.parameter)) x with _ | ⟨d, payload⟩
  · simp only [simulateQ_pure]
    rfl
  rcases d with ⟨e, i, μ⟩ | e | ⟨level, j⟩ | a | ⟨b, i, μ⟩ | b | ⟨level, j⟩ | b
  rotate_left 7
  · dsimp only
    split
    · simp only [readTopBase, simulateQ_bind, simulateQ_tabQuery_pure g H hH, pure_bind,
        simulateQ_pure]
      rfl
    · simp only [simulateQ_pure]
      rfl
  all_goals simp only [simulateQ_pure]; rfl

/-- Under answers from `g`, keygen's answer to an input is the table's answer. -/
theorem simulateQ_keygenAnswer_pure (x : HashInput) :
    simulateQ H (keygenAnswer tabQuery x) = pure (Id.run (keygenAnswer (M := Id) g x)) := by
  unfold keygenAnswer
  rw [simulateQ_bind, simulateQ_candidate_pure g H hH, pure_bind]
  simp only [Id.run_bind]
  rcases Id.run (candidate (M := Id) g x) with _ | pos
  · simp only [simulateQ_pure]
    rfl
  · simp only [simulateQ_bind, simulateQ_honestInput_pure g H hH, simulateQ_isKeygen_pure g H hH,
      pure_bind]
    split
    · simp only [simulateQ_map, simulateQ_readCell_pure g H hH, map_pure]
      rename_i hh
      simp only [Id.run_bind, hh]
      rfl
    · rename_i hh
      simp only [simulateQ_pure, Id.run_bind, hh]
      rfl

end PureReads

/-! ## The signer's scan and the signing step at a table -/

/-- A cell the scan writes holds a non-codeword digest, or it is the selected cell. -/
theorem scanTrials_new (P : PublicParameter) (a : LeafIndex) (m : Message) (base : Randomness) :
    ∀ fuel t s, ∀ y ∈ support ((scanTrials P a m base fuel t).run s), ∀ x u,
      y.2.cache x = some u → s.cache x = none →
      TargetSum.decodeDigest (truncateHash u) = none ∨
        ∃ ρ c, y.1 = some (ρ, truncateHash u, c) ∧ x = encodingInput P a (m, ρ)
  | 0, t, s, y, hy, x, u, hx, hs => by
    simp only [scanTrials, StateT.run_pure, mem_support_pure_iff] at hy
    subst hy
    rw [hs] at hx
    cases hx
  | fuel + 1, t, s, y, hy, x, u, hx, hs => by
    simp only [scanTrials, StateT.run_bind, mem_support_bind_iff] at hy
    obtain ⟨z, hz, hy⟩ := hy
    set x0 := encodingInput P a (m, base + BitVec.ofNat randomnessBits t) with hx0
    have hz' : z.2 = s ∨
        (s.cache x0 = none ∧ z.2 = { s with cache := s.cache.cacheQuery x0 z.1 }) := by
      change z ∈ support (match s.cache x0 with
        | some u => pure (u, s)
        | none => do
          let u ← sampleIn HashOutput
          pure (u, { s with cache := s.cache.cacheQuery x0 u })) at hz
      split at hz
      · simp only [mem_support_pure_iff] at hz
        subst hz
        exact Or.inl rfl
      · rename_i hc
        simp only [mem_support_bind_iff, mem_support_pure_iff] at hz
        obtain ⟨w, -, rfl⟩ := hz
        exact Or.inr ⟨hc, rfl⟩
    split at hy
    · rename_i c hd
      simp only [StateT.run_pure, mem_support_pure_iff] at hy
      subst hy
      rcases hz' with h | ⟨-, h⟩
      · rw [h, hs] at hx
        cases hx
      · rw [h] at hx
        by_cases same : x = x0
        · subst same
          simp only [QueryCache.cacheQuery_self, Option.some.injEq] at hx
          subst hx
          exact Or.inr ⟨_, c, rfl, rfl⟩
        · rw [QueryCache.cacheQuery_of_ne _ _ same, hs] at hx
          cases hx
    · rename_i hd
      rcases hzx : z.2.cache x with _ | u'
      · exact scanTrials_new P a m base fuel (t + 1) z.2 y hy x u hx hzx
      · have hyx : y.2.cache x = z.2.cache x := by
          by_contra hne
          rw [(scanTrials_fields P a m base fuel (t + 1) z.2 y hy).2.1 x hne |>.1] at hzx
          cases hzx
        rcases hz' with h | ⟨-, h⟩
        · rw [h, hs] at hzx
          cases hzx
        · rw [h] at hzx
          by_cases same : x = x0
          · subst same
            simp only [QueryCache.cacheQuery_self, Option.some.injEq] at hzx
            rw [hyx, h] at hx
            simp only [QueryCache.cacheQuery_self, Option.some.injEq] at hx
            subst hx
            exact Or.inl (by simpa using hd)
          · rw [QueryCache.cacheQuery_of_ne _ _ same, hs] at hzx
            cases hzx

/-- A signing step at a table only logs `none` at a repeated leaf.

At a first request it takes the snapshot, scans and selects.

It signs exactly when the scan and the top search succeed. -/
theorem signStep_table (g : Table) (req : SignRequest) (s : RunState) :
    ∀ y ∈ support (simulateQ (tableAnswer g) ((signStep req).run s)),
      ((s.snap req.leafIndex).isSome ∧ y = (none, { s with log := s.log ++ [⟨req, none⟩] })) ∨
      (s.snap req.leafIndex = none ∧ ∃ c2 so sa tr, y.2 = { s with
          cache := c2
          snap := Function.update s.snap req.leafIndex
            (some (sliceOf (g (.inr .parameter)) req.leafIndex s.cache))
          sel := Function.update s.sel req.leafIndex so
          log := s.log ++ [⟨req, y.1⟩]
          signedAt := sa
          topRevealed := tr } ∧
        (∀ x, c2 x ≠ s.cache x →
          s.cache x = none ∧ ∃ w, x = encodingInput (g (.inr .parameter)) req.leafIndex w) ∧
        (∀ x u, c2 x = some u → s.cache x = none →
          TargetSum.decodeDigest (truncateHash u) = none ∨ ∃ ρ,
            so = some ((req.message, ρ), truncateHash u) ∧
            x = encodingInput (g (.inr .parameter)) req.leafIndex (req.message, ρ)) ∧
        (∀ sel ∈ so, (TargetSum.decodeDigest sel.2).isSome) ∧
        ((y.1 = none ∧ sa = s.signedAt ∧ tr = s.topRevealed) ∨
          ∃ ρ D x ρt xt, so = some ((req.message, ρ), D) ∧ TargetSum.decodeDigest D = some x ∧
            Id.run (topSigned (M := Id) g (topKeyOf req.leafIndex)) = some (ρt, xt) ∧
            y.1 = some (Id.run (buildSig (M := Id) g req.leafIndex ρ x ρt xt)) ∧
            sa = Function.update s.signedAt req.leafIndex (some x) ∧
            tr = Function.update s.topRevealed (topKeyOf req.leafIndex) (some xt))) := by
  intro y hy
  simp only [signStep, StateT.run, StateT.mk] at hy
  split at hy
  · simp only [simulateQ_pure, mem_support_pure_iff] at hy
    exact Or.inl ⟨by assumption, hy⟩
  · rename_i hfresh
    have hnone : s.snap req.leafIndex = none := by simpa using hfresh
    refine Or.inr ⟨hnone, ?_⟩
    simp only [simulateQ_bind, mem_support_bind_iff] at hy
    obtain ⟨P, hP, hy⟩ := hy
    rw [simulateQ_qread_inr, tableAnswer_rest, mem_support_pure_iff] at hP
    subst hP
    obtain ⟨base, -, ⟨found, s2⟩, hscan, tops, htops, hy⟩ := hy
    have hscan' := support_simulateQ_subset (tableAnswer g) _ hscan
    obtain ⟨hs2, hcache2, hdec⟩ := scanTrials_fields _ _ _ _ _ _ _ _ hscan'
    have hnew := scanTrials_new _ _ _ _ _ _ _ _ hscan'
    obtain ⟨c2, rfl⟩ : ∃ c2, s2 = { s with
        snap := Function.update s.snap req.leafIndex
          (some (sliceOf (g (Sum.inr RestCell.parameter)) req.leafIndex s.cache)),
        cache := c2 } := ⟨_, hs2⟩
    rw [← QueryImpl.simulateQ_compose,
      simulateQ_topSigned_of_rest g _ (fun r => by
        rw [QueryImpl.apply_compose, simulateQ_qread_inr, tableAnswer_rest]),
      mem_support_pure_iff] at htops
    subst htops
    clear hscan hs2 hscan'
    have hc2 : ∀ x u, c2 x = some u → s.cache x = none →
        TargetSum.decodeDigest (truncateHash u) = none ∨ ∃ ρ,
          (found.map fun f => ((req.message, f.1), f.2.1)) =
            some ((req.message, ρ), truncateHash u) ∧
          x = encodingInput (g (.inr .parameter)) req.leafIndex (req.message, ρ) := by
      intro x u hx hs
      rcases hnew x u hx hs with h | ⟨ρ, c, h1, h2⟩
      · exact Or.inl h
      · exact Or.inr ⟨ρ, by rw [show found = some (ρ, truncateHash u, c) from h1]; rfl, h2⟩
    have hsel : ∀ sel ∈ (found.map fun f => ((req.message, f.1), f.2.1)),
        (TargetSum.decodeDigest sel.2).isSome := by
      intro sel hsel
      rcases found with _ | ⟨ρ, D, x⟩
      · cases hsel
      · cases hsel
        simp [hdec ρ D x rfl]
    rcases found with _ | ⟨ρ, D, x⟩ <;>
      rcases hts : Id.run (topSigned (M := Id) g (topKeyOf req.leafIndex)) with _ | ⟨ρt, xt⟩ <;>
      simp only [hts, simulateQ_pure, simulateQ_bind, mem_support_bind_iff,
        mem_support_pure_iff] at hy
    rotate_left 3
    · obtain ⟨σ, hσ, rfl⟩ := hy
      rw [← QueryImpl.simulateQ_compose, simulateQ_buildSig_pure g _ (fun d => by
        rw [QueryImpl.apply_compose]; exact simulateQ_tableAnswer_qread g _ d),
        mem_support_pure_iff] at hσ
      subst hσ
      exact ⟨c2, _, _, _, rfl, hcache2, hc2, hsel, Or.inr ⟨ρ, D, x, ρt, xt, rfl,
        hdec ρ D x rfl, rfl, rfl, rfl, rfl⟩⟩
    all_goals
      subst hy
      exact ⟨c2, _, _, _, rfl, hcache2, hc2, hsel, Or.inl ⟨rfl, rfl, rfl⟩⟩

/-! ## A hash step at a table

At a fixed table every read is answered.

These are the warm, probe and free cases of a hash step, with keygen's answer and the coins read.
-/

/-- At a table keygen's answer to an input, read through any annotations, is keygen's cache. -/
theorem simulateQ_tableAnswer_keygenAnswer (g : Table) (s : RunState) (x : HashInput) :
    simulateQ (tableAnswer g) (simulateQ (qread s) (keygenAnswer tabQuery x)) =
      pure (keygenCache g x) := by
  rw [simulateQ_tableAnswer_qread_prog]
  exact simulateQ_keygenAnswer_pure g _ (fun _ => rfl) x

/-- A hash step at a table at a warm input returns the cached answer; a probe is noted. -/
theorem hashStep_table_warm (g : Table) (test mask : Bool) (x : HashInput) (s : RunState)
    {u : HashOutput} (hc : s.cache x = some u) :
    simulateQ (tableAnswer g) ((hashStep test mask x).run s) =
      pure (u, match (chainSlot (g (.inr .parameter)) x).filter (fun hv => s.hidden hv.1) with
        | some (h, v) => s.noteProbe test h v
        | none => s) :=
  hashStep_run_warm _ _ _ x s (simulateQ_tableAnswer_parameter g s) hc

/-- A hash step at a table at a cold probe `(h, v)` notes the probe.

A tested step sets `bad` if `v` is the hidden value.

The answer is fresh when masked or off keygen's inputs, and keygen's otherwise. -/
theorem hashStep_table_probe (g : Table) (test mask : Bool) (x : HashInput) (s : RunState)
    {h : HidDom} {v : Digest} (hc : s.cache x = none)
    (hp : (chainSlot (g (.inr .parameter)) x).filter (fun hv => s.hidden hv.1) = some (h, v)) :
    simulateQ (tableAnswer g) ((hashStep test mask x).run s) =
      if mask || (keygenCache g x).isNone then
        (fun u => (u, { s.noteProbe test h v with
          cache := s.cache.cacheQuery x u
          bad := s.bad || (test && decide (g (.inl h) = v)) })) <$> ($ᵗ HashOutput)
      else pure ((keygenCache g x).getD 0, { s.noteProbe test h v with
          bad := s.bad || (test && decide (g (.inl h) = v)) }) := by
  have hq : simulateQ (tableAnswer g) (qread s (.inl h)) = (pure (g (.inl h)) : ProbComp Digest) :=
    simulateQ_tableAnswer_qread g s (.inl h)
  rw [hashStep_run_probe _ _ _ x s (simulateQ_tableAnswer_parameter g s) hc hp]
  rcases hk : keygenCache g x with _ | w <;> cases test <;> cases mask <;>
    simp [hq, hk, simulateQ_tableAnswer_keygenAnswer, simulateQ_tableAnswer_sampleIn]

/-- A hash step at a table at a cold input off the hidden slots returns keygen's answer.

Off keygen's inputs it returns a fresh answer and writes it to `c_A`. -/
theorem hashStep_table_free (g : Table) (test mask : Bool) (x : HashInput) (s : RunState)
    (hc : s.cache x = none)
    (hp : (chainSlot (g (.inr .parameter)) x).filter (fun hv => s.hidden hv.1) = none) :
    simulateQ (tableAnswer g) ((hashStep test mask x).run s) =
      match keygenCache g x with
      | some w => pure (w, s)
      | none =>
        ((fun u => (u, { s with cache := s.cache.cacheQuery x u })) <$> ($ᵗ HashOutput)) := by
  rw [hashStep_run_free _ _ _ x s (simulateQ_tableAnswer_parameter g s) hc hp,
    simulateQ_tableAnswer_keygenAnswer, pure_bind, simulateQ_tableAnswer_sampleIn]
  rcases keygenCache g x with _ | w <;> rfl

/-- A hash step of `G2` at a table keeps `bad` once set.

It writes `c_A` only at a cold input, with the step's answer.

It writes no keygen input unless it sets `bad`. -/
theorem hashStep_table (g : Table) (x : HashInput) (s : RunState) :
    ∀ y ∈ support (simulateQ (tableAnswer g) ((hashStep true true x).run s)),
      (s.bad = true → y.2.bad = true) ∧
      (y.2.cache = s.cache ∨ (s.cache x = none ∧ y.2.cache = s.cache.cacheQuery x y.1 ∧
        (keygenCache g x = none ∨ y.2.bad = true))) := by
  intro y hy
  rcases hc : s.cache x with _ | u
  · rcases hp : (chainSlot (g (.inr .parameter)) x).filter (fun hv => s.hidden hv.1) with
      _ | ⟨h, v⟩
    · -- Cold and not a probe: keygen's answer, or a fresh write at a non-keygen input.
      rw [hashStep_table_free g true true x s hc hp] at hy
      rcases hkx : keygenCache g x with _ | w <;> simp only [hkx] at hy
      · simp only [support_map, support_uniformSample, Set.image_univ, Set.mem_range] at hy
        obtain ⟨u, rfl⟩ := hy
        exact ⟨id, Or.inr ⟨rfl, rfl, Or.inl rfl⟩⟩
      · rw [mem_support_pure_iff] at hy
        subst hy
        exact ⟨id, Or.inl rfl⟩
    · -- A cold probe: a fresh write, and `bad` if the payload is the hidden value.
      rw [hashStep_table_probe g true true x s hc hp] at hy
      simp only [Bool.true_or, ↓reduceIte, support_map, support_uniformSample, Set.image_univ,
        Set.mem_range] at hy
      obtain ⟨u, rfl⟩ := hy
      refine ⟨fun hb => by simp [hb], Or.inr ⟨rfl, rfl, ?_⟩⟩
      rcases hkx : keygenCache g x with _ | w
      · exact Or.inl rfl
      · refine Or.inr ?_
        have hslot := (Option.filter_eq_some_iff.mp hp).1
        have := keygenAnswer_chainSlot (g := g) (x := x) (u := w) hkx hslot
        simp [this]
  · rw [hashStep_table_warm g true true x s hc, mem_support_pure_iff] at hy
    subst hy
    constructor
    · intro hb; split <;> exact hb
    · left; split <;> rfl

/-! ## Codewords and reveal consistency -/

/-- A codeword determines its digest: the digits fix the low 116 bits, and the top 12 are zero. -/
theorem decodeDigest_injective {d d' : Digest} {x : Encoding}
    (h : TargetSum.decodeDigest d = some x) (h' : TargetSum.decodeDigest d' = some x) : d = d' := by
  unfold TargetSum.decodeDigest at h h'
  split at h <;> split at h' <;> simp only [reduceCtorEq, Option.some.injEq] at h h'
  rename_i hd hd'
  have he := h.trans h'.symm
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  change k < 128 at hk
  by_cases hk' : k < 116
  · have hi := congrArg BitVec.ofFin (congrFun he ⟨k / 2, by simp [numChains]; omega⟩)
    simp only [TargetSum.digestEncoding, BitVec.ofFin_toFin] at hi
    have := congrArg (fun v => v.getLsbD (k % 2)) hi
    simp only [BitVec.getLsbD_extractLsb', TargetSum.digitOffset, winternitzBits] at this
    simpa [show 2 * (k / 2) + k % 2 = k by omega, Nat.mod_lt k (by decide : 2 > 0)] using this
  · have h1 := congrArg (fun v => v.getLsbD (k - 116)) hd.1
    have h2 := congrArg (fun v => v.getLsbD (k - 116)) hd'.1
    simp only [TargetSum.digestTop, BitVec.getLsbD_extractLsb', TargetSum.zeroBits,
      winternitzBits, numChains] at h1 h2
    have e : 2 * 58 + (k - 116) = k := by omega
    rw [e] at h1 h2
    have hz : k - 116 < digestBits - 2 * 58 := by simp [digestBits]; omega
    simp only [hz, decide_true, Bool.true_and] at h1 h2
    rw [h1, h2]

/-- The reveals, the selection, the top reveal and the log agree, as a signing step sets them.

That a revealed top codeword is the table's own is `RevealMono.topRevealed_eq`. -/
def RevealConsistent (g : Table) (s : RunState) : Prop :=
  (∀ e x, s.signedAt e = some x → ∃ m ρ D ρt xt,
      s.sel e = some ((m, ρ), D) ∧ TargetSum.decodeDigest D = some x ∧
      Id.run (topSigned (M := Id) g (topKeyOf e)) = some (ρt, xt) ∧
      s.topRevealed (topKeyOf e) = some xt ∧
      (⟨⟨e, m⟩, some (Id.run (buildSig (M := Id) g e ρ x ρt xt))⟩ :
        (t : SigningSpec.Domain) × SigningSpec.Range t) ∈ s.log)

/-! ## The run invariant of `G2` -/

/-- A hash step's ghost update keeps the partner flags and keeps `Hit`.

It sets `Hit` when the step writes a cold input with an answer that matches its target. -/
theorem ghostUpdate_hash (g : Table) (x : HashInput) (s s' : RunState) (u : HashOutput)
    (gh : Ghost) :
    (ghostUpdate g (.inl (.inr x)) s u s' gh).selPartner = gh.selPartner ∧
    (gh.hit = true → (ghostUpdate g (.inl (.inr x)) s u s' gh).hit = true) ∧
    (s.cache x = none → s'.cache x = some u → ∀ v, targetAt g s x = some v →
      truncateHash u = v → (ghostUpdate g (.inl (.inr x)) s u s' gh).hit = true) := by
  simp only [ghostUpdate]
  split
  · rename_i h
    split
    · rename_i v hv
      refine ⟨rfl, fun hh => by simp [hh], fun _ _ v' hv' hu => ?_⟩
      rw [hv] at hv'
      cases hv'
      simp [hu]
    · rename_i hv
      exact ⟨rfl, id, fun _ _ v' hv' _ => by rw [hv] at hv'; cases hv'⟩
  · rename_i h
    exact ⟨rfl, id, fun h1 h2 => (h ⟨h1, h2⟩).elim⟩

/-- A signing step's ghost update keeps `Hit`.

At a first request it sets the leaf's partner flag to whether the new selection is partnered.

At a repeated request it keeps the partner flags. -/
theorem ghostUpdate_sign (g : Table) (req : SignRequest) (s s' : RunState) (σ : Option Signature)
    (gh : Ghost) :
    (ghostUpdate g (.inr req) s σ s' gh).hit = gh.hit ∧
    (s.snap req.leafIndex = none → (ghostUpdate g (.inr req) s σ s' gh).selPartner =
      Function.update gh.selPartner req.leafIndex
        (@decide (SelPartnered g s' req.leafIndex) (Classical.propDecidable _))) ∧
    ((s.snap req.leafIndex).isSome →
      (ghostUpdate g (.inr req) s σ s' gh).selPartner = gh.selPartner) := by
  simp only [ghostUpdate]
  split
  · rename_i h
    exact ⟨rfl, fun _ => rfl, fun h' => by simp_all⟩
  · rename_i h
    exact ⟨rfl, fun h' => by simp_all, fun _ => rfl⟩

/-- A cache entry's target reads the state only through the selections of some leaves.

These are the leaves whose bottom-digest slot holds the entry. -/
theorem targetAt_congr (g : Table) {s s' : RunState} (x : HashInput)
    (h : ∀ a, (encodingCell (readParameter (M := Id) g) a x).isSome → s'.sel a = s.sel a) :
    targetAt g s' x = targetAt g s x := by
  unfold targetAt
  split
  · rename_i a p hp
    split
    · rename_i hc
      rw [h a hc]
    · rfl
  · rfl
  · rfl

/-- The target of a bottom-digest input of `a` is the digest of `a`'s selection, if any. -/
theorem targetAt_encodingInput (g : Table) (s : RunState) (a : LeafIndex)
    (w : Message × Randomness) :
    targetAt g s (encodingInput (readParameter (M := Id) g) a w) = (s.sel a).map Prod.snd := by
  unfold targetAt
  rw [show encodingInput (readParameter (M := Id) g) a w = tweakableHashInput
    (readParameter (M := Id) g) (.encoding a) (Concrete.encodingPayload w.1 w.2) from rfl,
    parse_tweakable]
  simp only
  rw [← show encodingInput (readParameter (M := Id) g) a w = tweakableHashInput
    (readParameter (M := Id) g) (.encoding a) (Concrete.encodingPayload w.1 w.2) from rfl,
    encodingCell_encodingInput]
  rfl

/-- Input `x` is a cell of the bottom-digest slot of some leaf `a`.

The cell is in `a`'s snapshot, or it is `a`'s selected cell. -/
def Provenance (g : Table) (s : RunState) (x : HashInput) : Prop :=
  ∃ a cell, encodingCell (readParameter (M := Id) g) a x = some cell ∧
    (((s.snap a).bind (· cell)).isSome ∨ (s.sel a).map Prod.fst = some cell)

/-- Provenance persists while the snapshots and the selections that are set stay unchanged. -/
theorem Provenance.mono {g : Table} {s s' : RunState} {x : HashInput} (h : Provenance g s x)
    (hsnap : ∀ a, (s.snap a).isSome → s'.snap a = s.snap a)
    (hsel : ∀ a, (s.sel a).isSome → s'.sel a = s.sel a) : Provenance g s' x := by
  obtain ⟨a, cell, hc, h | h⟩ := h
  · refine ⟨a, cell, hc, Or.inl ?_⟩
    rw [hsnap a (by cases hs : s.snap a <;> simp_all)]
    exact h
  · refine ⟨a, cell, hc, Or.inr ?_⟩
    rw [hsel a (by cases hs : s.sel a <;> simp_all)]
    exact h

/-- The snapshot of a requested leaf agrees with `c_A`.

A snapshot cell other than the selection, with the selected digest, has set `Sel_a`. -/
def SnapInv (g : Table) (q : RunState × Ghost) : Prop :=
  ∀ e sl, q.1.snap e = some sl → ∀ w y, sl w = some y →
    q.1.cache (encodingInput (readParameter (M := Id) g) e w) = some y ∧
    ∀ sel ∈ q.1.sel e, w ≠ sel.1 → truncateHash y = sel.2 → q.2.selPartner e = true

/-- The invariant of a `G2` run at table `g`, on every reachable state. -/
structure ProvInv (g : Table) (q : RunState × Ghost) : Prop where
  /-- Revealed codewords and selections belong to requested leaves. -/
  revealMono : RevealMono g q.1
  /-- The reveals, the selections and the log agree. -/
  revealConsistent : RevealConsistent g q.1
  /-- An entry of `c_A` is not a keygen input, unless `bad`. -/
  noKeygen : ∀ x u, q.1.cache x = some u → keygenCache g x = none ∨ q.1.bad = true
  /-- An entry of `c_A` that matches its target set `Hit`, or has provenance. -/
  provenance : ∀ x u, q.1.cache x = some u → ∀ v, targetAt g q.1 x = some v →
    truncateHash u = v → q.2.hit = true ∨ Provenance g q.1 x
  /-- The snapshots agree with `c_A`, and their partners of a selection set `Sel_a`. -/
  snap : SnapInv g q

/-- The initial state satisfies the run invariant. -/
theorem ProvInv.init (g : Table) : ProvInv g (RunState.init, Ghost.init) := by
  refine ⟨RevealMono.init g, fun e x h => ?_, fun x u h => ?_, fun x u h => ?_,
    fun e sl h => ?_⟩ <;>
    simp [RunState.init] at h

/-- A hash step at a table keeps the run invariant. -/
theorem provInv_hash (g : Table) (x : HashInput) (q : RunState × Ghost) (hq : ProvInv g q)
    (y : HashOutput × RunState)
    (hy : y ∈ support (simulateQ (tableAnswer g) ((hashStep true true x).run q.1))) :
    ProvInv g (y.2, ghostUpdate g (.inl (.inr x)) q.1 y.1 y.2 q.2) := by
  obtain ⟨s, gh⟩ := q
  obtain ⟨hm, hrc, hnoKeygen, hprov, hsnapInv⟩ := hq
  obtain ⟨hsnap, hsel, hsig, htop, hlog⟩ :=
    hashStep_fields true true x s y (support_simulateQ_subset _ _ hy)
  obtain ⟨hbad, hcache⟩ := hashStep_table g x s y hy
  obtain ⟨gsel, ghit, gnew⟩ := ghostUpdate_hash g x s y.2 y.1 gh
  dsimp only at *
  -- `c_A` only grows, at `x`.
  have hmono : ∀ x' u', s.cache x' = some u' → y.2.cache x' = some u' := by
    intro x' u' hx'
    rcases hcache with h | ⟨hx, h, -⟩
    · rw [h]; exact hx'
    · rw [h]
      by_cases e : x' = x
      · subst e; rw [hx] at hx'; cases hx'
      · rw [QueryCache.cacheQuery_of_ne _ _ e]; exact hx'
  have hold : ∀ x' u', y.2.cache x' = some u' → s.cache x' = some u' ∨
      (x' = x ∧ s.cache x = none ∧ u' = y.1 ∧ (keygenCache g x = none ∨ y.2.bad = true)) := by
    intro x' u' hx'
    rcases hcache with h | ⟨hx, h, hk⟩
    · rw [h] at hx'; exact Or.inl hx'
    · rw [h] at hx'
      by_cases e : x' = x
      · subst e
        simp only [QueryCache.cacheQuery_self, Option.some.injEq] at hx'
        exact Or.inr ⟨rfl, hx, hx'.symm, hk⟩
      · rw [QueryCache.cacheQuery_of_ne _ _ e] at hx'; exact Or.inl hx'
  refine ⟨?_, ?_, fun x' u' hx' => ?_, fun x' u' hx' v hv hu => ?_, fun e sl he w yv hw => ?_⟩
  · obtain ⟨m1, m2, m3⟩ := hm
    exact ⟨fun e he => hsnap ▸ m1 e (hsig ▸ he), fun e he => hsnap ▸ m2 e (hsel ▸ he),
      fun b xt hb => m3 b xt (htop ▸ hb)⟩
  · intro e xv he
    obtain ⟨m, ρ, D, ρt, xt, h1, h2, h3, h4, h5⟩ := hrc e xv (hsig ▸ he)
    exact ⟨m, ρ, D, ρt, xt, hsel ▸ h1, h2, h3, htop ▸ h4, hlog ▸ h5⟩
  · rcases hold x' u' hx' with h | ⟨hxx, -, -, hk⟩
    · rcases hnoKeygen x' u' h with h | h
      · exact Or.inl h
      · exact Or.inr (hbad h)
    · rw [hxx]; exact hk
  · rw [targetAt_congr g (s := s) (s' := y.2) x' (fun a _ => by rw [hsel])] at hv
    rcases hold x' u' hx' with h | ⟨rfl, hx, rfl, -⟩
    · rcases hprov x' u' h v hv hu with h | h
      · exact Or.inl (ghit h)
      · exact Or.inr (h.mono (fun a _ => by rw [hsnap]) (fun a _ => by rw [hsel]))
    · exact Or.inl (gnew hx hx' v hv hu)
  · rw [hsnap] at he
    obtain ⟨hc, hp⟩ := hsnapInv e sl he w yv hw
    exact ⟨hmono _ _ hc, fun sel hs hne ht => gsel ▸ hp sel (hsel ▸ hs) hne ht⟩

/-- A signing step at a table keeps the run invariant. -/
theorem provInv_sign (g : Table) (req : SignRequest) (q : RunState × Ghost) (hq : ProvInv g q)
    (y : Option Signature × RunState)
    (hy : y ∈ support (simulateQ (tableAnswer g) ((signStep req).run q.1))) :
    ProvInv g (y.2, ghostUpdate g (.inr req) q.1 y.1 y.2 q.2) := by
  obtain ⟨s, gh⟩ := q
  have hm' := revealMono_step g (tableAnswer g) (tableAnswer_rest g) true true (.inr req) s
    hq.revealMono y hy
  obtain ⟨hm, hrc, hnoKeygen, hprov, hsnapInv⟩ := hq
  obtain ⟨ghit, gfirst, grep⟩ := ghostUpdate_sign g req s y.2 y.1 gh
  dsimp only at *
  rcases signStep_table g req s y hy with
      ⟨hsnap, rfl⟩ | ⟨hnone, c2, so, sa, tr, hy2, hch, hnew, hsel, hsig⟩
  · -- A repeated leaf: only the log grows.
    have grep := grep hsnap
    refine ⟨hm', fun e x he => ?_, fun x u hx => hnoKeygen x u hx, fun x u hx v hv hu => ?_,
      fun e sl he w yv hw => ?_⟩
    · obtain ⟨m, ρ, D, ρt, xt, h1, h2, h3, h4, h5⟩ := hrc e x he
      exact ⟨m, ρ, D, ρt, xt, h1, h2, h3, h4, List.mem_append_left _ h5⟩
    · rw [ghit]; exact hprov x u hx v hv hu
    · rw [grep]; exact hsnapInv e sl he w yv hw
  · obtain ⟨σ, s'⟩ := y
    dsimp only at hy2 hsig gfirst ghit ⊢
    subst hy2
    have gfirst := gfirst hnone
    have hsela : s.sel req.leafIndex = none := by
      cases h : s.sel req.leafIndex
      · rfl
      · have := hm.sel_snap req.leafIndex (by simp [h]); rw [hnone] at this; cases this
    have hsiga : s.signedAt req.leafIndex = none := by
      cases h : s.signedAt req.leafIndex
      · rfl
      · have := hm.signedAt_snap req.leafIndex (by simp [h]); rw [hnone] at this; cases this
    -- `c_A` only grows.
    have hmono : ∀ x u, s.cache x = some u → c2 x = some u := by
      intro x u hx
      by_contra hne
      have := (hch x (fun h => hne (h ▸ hx))).1
      rw [hx] at this; cases this
    refine ⟨hm', fun e x he => ?_, fun x u hx => ?_, fun x u hx v hv hu => ?_,
      fun e sl he w yv hw => ?_⟩
    · -- Reveal consistency.
      dsimp only at he ⊢
      rcases hsig with ⟨rfl, rfl, rfl⟩ | ⟨ρ, D, xs, ρt, xt, rfl, hD, hts, rfl, rfl, rfl⟩
      · have hea : e ≠ req.leafIndex := fun h => by subst h; simp [hsiga] at he
        obtain ⟨m, ρ, D, ρt, xt, h1, h2, h3, h4, h5⟩ := hrc e x he
        exact ⟨m, ρ, D, ρt, xt, by simpa [Function.update_of_ne hea] using h1, h2, h3, h4,
          List.mem_append_left _ h5⟩
      · by_cases hea : e = req.leafIndex
        · subst hea
          simp only [Function.update_self, Option.some.injEq] at he
          subst he
          exact ⟨req.message, ρ, D, ρt, xt, by simp, hD, hts, by simp,
            List.mem_append_right _ (List.mem_singleton.2 rfl)⟩
        · rw [Function.update_of_ne hea] at he
          obtain ⟨m, ρ', D', ρt', xt', h1, h2, h3, h4, h5⟩ := hrc e x he
          refine ⟨m, ρ', D', ρt', xt', by simpa [Function.update_of_ne hea] using h1, h2, h3, ?_,
            List.mem_append_left _ h5⟩
          by_cases hb : topKeyOf e = topKeyOf req.leafIndex
          · rw [hb, Function.update_self]
            rw [hb, hts] at h3
            obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj h3)
            rfl
          · rw [Function.update_of_ne hb]; exact h4
    · -- Keygen inputs are never in `c_A`.
      by_cases same : c2 x = s.cache x
      · rw [same] at hx; exact hnoKeygen x u hx
      · obtain ⟨-, w, rfl⟩ := hch x same
        exact Or.inl (keygenAnswer_encodingInput g req.leafIndex w)
    · -- Provenance.
      rcases hs : s.cache x with _ | u'
      · rcases hnew x u hx hs with hd | ⟨ρ, hso, rfl⟩
        · exfalso
          obtain ⟨-, w, rfl⟩ := hch _ (by rw [hx, hs]; simp)
          rw [← readParameter_table g, targetAt_encodingInput] at hv
          simp only [Function.update_self] at hv
          obtain ⟨sel, hsel', rfl⟩ := Option.map_eq_some_iff.mp hv
          have := hsel sel hsel'
          rw [← hu, hd] at this
          cases this
        · exact Or.inr ⟨req.leafIndex, (req.message, ρ), encodingCell_encodingInput _ _ _,
            Or.inr (by simp [hso])⟩
      · have hu' : u' = u := by
          have := hmono x u' hs; rw [hx] at this; exact (Option.some.inj this).symm
        subst hu'
        rcases hec : encodingCell (readParameter (M := Id) g) req.leafIndex x with _ | w
        · rw [targetAt_congr g (s := s) x (fun a' ha' => by
            by_cases e : a' = req.leafIndex
            · subst e; rw [hec] at ha'; cases ha'
            · simp [Function.update_of_ne e])] at hv
          rcases hprov x u' hs v hv hu with h | h
          · exact Or.inl (ghit ▸ h)
          · refine Or.inr (h.mono (fun a' ha' => ?_) (fun a' ha' => ?_))
            · by_cases e : a' = req.leafIndex
              · subst e; rw [hnone] at ha'; cases ha'
              · simp [Function.update_of_ne e]
            · by_cases e : a' = req.leafIndex
              · subst e; rw [hsela] at ha'; cases ha'
              · simp [Function.update_of_ne e]
        · obtain rfl := encodingCell_spec hec
          refine Or.inr ⟨req.leafIndex, w, hec, Or.inl ?_⟩
          show ((Function.update s.snap req.leafIndex
            (some (sliceOf (g (Sum.inr RestCell.parameter)) req.leafIndex s.cache))
              req.leafIndex).bind (· w)).isSome
          rw [Function.update_self]
          show (s.cache (encodingInput (readParameter (M := Id) g) req.leafIndex w)).isSome
          rw [hs]
          rfl
    · -- Snapshots.
      dsimp only at he ⊢
      by_cases hea : e = req.leafIndex
      · rw [hea, Function.update_self, Option.some.injEq] at he
        subst he hea
        have hc : s.cache (encodingInput (readParameter (M := Id) g) req.leafIndex w) = some yv :=
          hw
        refine ⟨hmono _ _ hc, fun sel hs hne ht => ?_⟩
        rw [gfirst, Function.update_self]
        refine @decide_eq_true _ (Classical.propDecidable _) ⟨sel, hs, w, hne, yv, hmono _ _ hc, ht⟩
      · rw [Function.update_of_ne hea] at he
        obtain ⟨hc, hp⟩ := hsnapInv e sl he w yv hw
        refine ⟨hmono _ _ hc, fun sel hs hne ht => ?_⟩
        rw [gfirst, Function.update_of_ne hea]
        exact hp sel (by simpa [Function.update_of_ne hea] using hs) hne ht

/-- Every step of `G2`'s handler at a table keeps the run invariant. -/
theorem provInv_step (g : Table) : QueryImpl.PreservesInv (impl2 g) (ProvInv g) := by
  intro t q hq z hz
  rw [impl2, QueryImpl.mem_support_extendState_run_iff] at hz
  obtain ⟨hz, hgh⟩ := hz
  obtain ⟨u, s', gh'⟩ := z
  dsimp only at hgh hz ⊢
  subst hgh
  change (u, s') ∈ support (simulateQ (tableAnswer g) ((implO true true t).run q.1)) at hz
  rcases t with (n | x) | req
  · simp [implO] at hz
    obtain ⟨_, _, rfl⟩ := hz
    exact hq
  · exact provInv_hash g x q hq (u, s') hz
  · exact provInv_sign g req q hq (u, s') hz

/-- Every final state of a `G2` run at a table satisfies the run invariant. -/
theorem provInv_run2 (A : Adversary) (g : Table) : ∀ z ∈ support (run2 A g), ProvInv g z.2 :=
  fun z hz => simulateQ_run_preservesInv (impl2 g) (ProvInv g) (provInv_step g) _ _
    (ProvInv.init g) z hz

/-- The top search from trial `t0` returns the first codeword trial at or after `t0`. -/
theorem searchFrom_spec (g : Table) (b : TopIndex) :
    ∀ fuel t0 t x, Id.run (searchFrom (M := Id) g b fuel t0) = some (t, x) →
      ∃ ht : t < signingAttemptLimit,
        TargetSum.decodeDigest (truncateHash (Id.run (readCell (M := Id) g
          (.off (.trial b ⟨t, ht⟩))))) = some x ∧
        ∀ c (hc : c < signingAttemptLimit), t0 ≤ c → c < t →
          TargetSum.decodeDigest (truncateHash (Id.run (readCell (M := Id) g
            (.off (.trial b ⟨c, hc⟩))))) = none
  | 0, t0, t, x, h => by cases h
  | fuel + 1, t0, t, x, h => by
    unfold searchFrom at h
    split at h
    · rename_i ht0
      simp only [Id.run_bind] at h
      split at h
      · rename_i x' hd
        simp only [Id.run_pure, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨ht0, hd, fun c hc h1 h2 => absurd h2 (by omega)⟩
      · rename_i hd
        obtain ⟨ht, hx, hlt⟩ := searchFrom_spec g b fuel (t0 + 1) t x h
        refine ⟨ht, hx, fun c hc h1 h2 => ?_⟩
        rcases Nat.eq_or_lt_of_le h1 with rfl | h1
        · exact hd
        · exact hlt c hc h1 h2
    · cases h

/-- Off the bottom-digest slots, the target of an input is the target of its slot. -/
theorem targetAt_of_parse (g : Table) (s : RunState) {x : HashInput} {d : HashDomain}
    {p : HashInput} (hp : parse (readParameter (M := Id) g) x = some (d, p))
    (hd : ∀ a, d ≠ .encoding a) : targetAt g s x = Id.run (slotTarget (M := Id) g d) := by
  unfold targetAt
  rw [hp]
  rcases d with ⟨⟩ | ⟨⟩ | ⟨⟩ | a | ⟨⟩ | ⟨⟩ | ⟨⟩ | ⟨⟩ <;> try rfl
  exact (hd a rfl).elim

/-! ## Reveal consistency, cache provenance (L6a) and the slot lemma (L6) -/

section Classify

variable (A : Adversary)

/-- Every reachable `G2` state is reveal-consistent. -/
theorem reveal_consistent (g : Table) :
    ∀ z ∈ support (run2 A g), RevealConsistent g z.2.1 :=
  fun z hz => (provInv_run2 A g z hz).revealConsistent

/-- The honest position of a slot: a chain step, a leaf, a node, or the selected top trial. -/
def slotPos (g : Table) : HashDomain → Option Pos
  | .chain e i step => some (.chain (.inl (e, i)) step)
  | .topChain b i step => some (.chain (.inr (b, i)) step)
  | .leaf e => some (.off (.leaf e))
  | .merkle level j => some (.off (.node level j))
  | .topLeaf b => some (.off (.topLeaf b))
  | .topMerkle level j => some (.off (.topNode level j))
  | .encoding _ => none
  | .topEncoding b => match Id.run (topSearch (M := Id) g b) with
    | some (t, _) => if ht : t < signingAttemptLimit then some (.off (.trial b ⟨t, ht⟩)) else none
    | none => none

/-- L6a: on a clean final state, `c_A` avoids keygen's inputs.

An entry of `c_A` that matches its target sets `Hit`, unless it is in `bd(a)`.

There it is in `a`'s snapshot (written before `sigma_a^-`), or it is `u*_a`.

It is read off the run invariant `ProvInv`. -/
theorem cache_provenance (g : Table) :
    ∀ z ∈ support (run2 A g), ¬Run.bad z → ∀ x u, z.2.1.cache x = some u →
      keygenCache g x = none ∧
      ∀ v, targetAt g z.2.1 x = some v → truncateHash u = v →
        Run.hit z ∨ ∃ a cell, encodingCell (readParameter (M := Id) g) a x = some cell ∧
          (((z.2.1.snap a).bind (· cell)).isSome ∨ (z.2.1.sel a).map Prod.fst = some cell) := by
  intro z hz hbad x u hx
  have hinv := provInv_run2 A g z hz
  exact ⟨(hinv.noKeygen x u hx).resolve_right hbad, hinv.provenance x u hx⟩

/-- L6: in a slot other than `bd(a)`, a cached input that matches the target is honest, or `Hit`. -/
theorem slot_honest_or_hit (g : Table) :
    ∀ z ∈ support (run2 A g), ¬Run.bad z → ∀ x u d payload,
      parse (readParameter (M := Id) g) x = some (d, payload) → (∀ a, d ≠ .encoding a) →
      fullCache g z.2.1 x = some u → Id.run (slotTarget (M := Id) g d) = some (truncateHash u) →
      Run.hit z ∨ ∃ pos, slotPos g d = some pos ∧ Id.run (honestInput (M := Id) g pos) = x := by
  intro z hz hbad x u d payload hp hd hfull htgt
  change (z.2.1.cache x).or (keygenCache g x) = some u at hfull
  rcases hc : z.2.1.cache x with _ | u'
  · rw [hc, Option.none_or] at hfull
    refine Or.inr ?_
    obtain ⟨pos, hpos, hkg, rfl⟩ := keygenAnswer_spec hfull
    obtain ⟨p', hp'⟩ := honestInput_slot g pos
    have hpd := hp
    rw [← hpos, hp', ← readParameter_table g, parse_tweakable] at hpd
    obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj hpd)
    refine ⟨pos, ?_, hpos⟩
    rcases pos with ⟨⟨e, i⟩ | ⟨b, i⟩, μ⟩ | (e | ⟨level, j⟩ | b | ⟨level, j⟩ | ⟨b, c⟩) <;> try rfl
    -- A trial: only the selected one has the codeword target.
    simp only [Pos.slot, slotTarget, Id.run_bind] at htgt
    simp only [isKeygen, Id.run_bind] at hkg
    show slotPos g (.topEncoding b) = _
    rcases hts : Id.run (topSearch (M := Id) g b) with _ | ⟨t, xt⟩
    · rw [hts] at htgt; cases htgt
    · rw [hts] at htgt hkg
      obtain ⟨ht, hx, hlt⟩ := searchFrom_spec g b _ 0 t xt hts
      simp only [ht, dite_true] at htgt
      simp only [slotPos, hts, ht, dite_true]
      simp only [Id.run_pure, decide_eq_true_eq] at hkg
      have htu := Option.some.inj htgt
      rcases Nat.eq_or_lt_of_le hkg with h | h
      · rw [show c = ⟨t, ht⟩ from Fin.ext h]
      · have := hlt c.val c.isLt (Nat.zero_le _) h
        exact absurd (hx.symm.trans ((congrArg TargetSum.decodeDigest htu).trans this)) (by simp)
  · rw [hc] at hfull
    obtain rfl := Option.some.inj hfull
    obtain ⟨-, h4⟩ := cache_provenance A g z hz hbad x u' hc
    rcases h4 _ (by rw [targetAt_of_parse g _ hp hd]; exact htgt) rfl with h | ⟨a, cell, hcell, -⟩
    · exact Or.inl h
    · rw [encodingCell_spec hcell, encodingInput, parse_tweakable] at hp
      exact (hd a (Prod.mk.inj (Option.some.inj hp)).1.symm).elim

end Classify

end XmssSecurity.Fresh
