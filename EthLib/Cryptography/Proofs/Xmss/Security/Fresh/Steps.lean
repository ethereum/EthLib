module

public import EthLib.Cryptography.Proofs.Xmss.Security.Fresh.Games

/-!
# Fresh leanXMSS proof, slice 1: what one handler step changes

The fields each step of the oracle-form handler can change, for every answer to its table reads.

The reveal monotonicity shared by L5, L8 and L16 is preserved from every state.
-/

@[expose] public section

open OracleComp OracleSpec

namespace XmssSecurity.Fresh

/-- A bottom-digest cell is never in a chain slot: its input has 80 bytes, a chain input 64. -/
theorem chainSlot_encodingInput (P : PublicParameter) (a : LeafIndex) (u : Message × Randomness) :
    chainSlot P (encodingInput P a u) = none := by
  unfold chainSlot
  split
  · next hh =>
    exfalso
    obtain ⟨c, st, v, h⟩ := hh
    have := congrArg List.length h
    rcases c with ⟨e, i⟩ | ⟨b, i⟩ <;>
      simp [encodingInput, tweakableHashInput, ChainId.domain, tweakBytes, fieldBytes,
        domainSuffix, bytesLE, Concrete.digestBytes, Concrete.encodingPayload] at this
  · rfl

/-- The revealed digit is at most 3. -/
theorem reveal_le (s : RunState) (c : ChainId) : s.reveal c ≤ chainLength - 1 := by
  rcases c with ⟨e, i⟩ | ⟨b, i⟩ <;> simp only [RunState.reveal] <;> split <;>
    first | (rename_i x _; have := (x i).isLt; omega) | exact le_rfl

/-- Revealing a codeword where none was revealed only shrinks the hidden set. -/
theorem hidden_of_hidden {s s' : RunState}
    (hsig : ∀ e, s'.signedAt e ≠ s.signedAt e → s.signedAt e = none)
    (htop : ∀ b, s'.topRevealed b ≠ s.topRevealed b → s.topRevealed b = none)
    (h : HidDom) (hid : s'.hidden h = true) : s.hidden h = true := by
  simp only [RunState.hidden, decide_eq_true_eq] at hid ⊢
  have hstep := h.2.isLt
  have hle := reveal_le s' h.1
  rcases h with ⟨⟨e, i⟩ | ⟨b, i⟩, μ⟩
  · by_cases same : s'.signedAt e = s.signedAt e
    · simpa [RunState.reveal, same] using hid
    · simp [RunState.reveal, hsig e same]
  · by_cases same : s'.topRevealed b = s.topRevealed b
    · simpa [RunState.reveal, same] using hid
    · simp [RunState.reveal, htop b same]


/-- A hash step changes only `c_A`, the flag, the probe count and the records. -/
theorem hashStep_fields (test mask : Bool) (x : HashInput) (s : RunState) :
    ∀ z ∈ support ((hashStep test mask x).run s),
      z.2.snap = s.snap ∧ z.2.sel = s.sel ∧ z.2.signedAt = s.signedAt ∧
        z.2.topRevealed = s.topRevealed ∧ z.2.log = s.log := by
  intro z hz
  simp only [hashStep, StateT.run, StateT.mk, mem_support_bind_iff] at hz
  obtain ⟨P, -, hz⟩ := hz
  rcases hc : s.cache x with _ | u <;>
    rcases hp : Option.filter (fun hv => s.hidden hv.1) (chainSlot P x) with _ | ⟨h, v⟩ <;>
    cases test <;> cases mask <;>
    simp [hc, hp] at hz <;>
    first
    | (obtain ⟨_, _, rfl⟩ := hz; simp)
    | (obtain ⟨_, _, hz⟩ := hz; split at hz <;> simp at hz <;>
        first | (subst hz; simp) | (obtain ⟨_, _, rfl⟩ := hz; simp))
    | (obtain ⟨_, _, _, _, rfl⟩ := hz; simp)
    | (obtain ⟨_, _, o, _, hz⟩ := hz; cases o <;> simp at hz <;>
        first | (subst hz; simp) | (obtain ⟨_, _, rfl⟩ := hz; simp))

/-- The signer's scan changes only `c_A`, only at empty cells of slot `bd(a)`, and a selected
digest decodes to its codeword. Every answer is allowed. -/
theorem scanTrials_fields (P : PublicParameter) (a : LeafIndex) (m : Message)
    (base : Randomness) : ∀ fuel t s, ∀ y ∈ support ((scanTrials P a m base fuel t).run s),
      y.2 = { s with cache := y.2.cache } ∧
      (∀ x, y.2.cache x ≠ s.cache x → s.cache x = none ∧ ∃ u, x = encodingInput P a u) ∧
      ∀ ρ D x, y.1 = some (ρ, D, x) → TargetSum.decodeDigest D = some x
  | 0, t, s, y, hy => by
    simp only [scanTrials, StateT.run_pure, mem_support_pure_iff] at hy
    subst hy
    exact ⟨rfl, fun x hx => (hx rfl).elim, by simp⟩
  | fuel + 1, t, s, y, hy => by
    simp only [scanTrials, StateT.run_bind, mem_support_bind_iff] at hy
    obtain ⟨z, hz, hy⟩ := hy
    have first : z.2 = { s with cache := z.2.cache } ∧
        ∀ x, z.2.cache x ≠ s.cache x → s.cache x = none ∧ ∃ u, x = encodingInput P a u := by
      set x0 := encodingInput P a (m, base + BitVec.ofNat randomnessBits t) with hx0
      change z ∈ support (match s.cache x0 with
        | some u => pure (u, s)
        | none => do
          let u ← sampleIn HashOutput
          pure (u, { s with cache := s.cache.cacheQuery x0 u })) at hz
      split at hz
      · simp only [mem_support_pure_iff] at hz
        subst hz
        exact ⟨rfl, fun x hx => (hx rfl).elim⟩
      · rename_i hc
        simp only [mem_support_bind_iff, mem_support_pure_iff] at hz
        obtain ⟨u, -, rfl⟩ := hz
        refine ⟨rfl, fun x hx => ?_⟩
        by_cases same : x = x0
        · subst same
          exact ⟨hc, _, hx0⟩
        · exact (hx (QueryCache.cacheQuery_of_ne _ _ same)).elim
    split at hy
    · rename_i x hd
      simp only [StateT.run_pure, mem_support_pure_iff] at hy
      subst hy
      exact ⟨first.1, first.2, fun ρ D x' h => by
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨-, rfl, rfl⟩ := h
        exact hd⟩
    · obtain ⟨h1, h2, h3⟩ := scanTrials_fields P a m base fuel (t + 1) z.2 y hy
      refine ⟨by rw [h1, first.1], fun x hx => ?_, h3⟩
      by_cases hzx : z.2.cache x = s.cache x
      · rw [← hzx] at hx ⊢
        exact h2 x hx
      · exact first.2 x hzx

theorem simulateQ_qread_inr {n : Type → Type} [Monad n] [LawfulMonad n] (ans : QueryImpl QSpec n)
    (s : RunState) (r : RestCell) :
    simulateQ ans (qread s (.inr r)) = ans (.inr (.inr r)) := by
  change simulateQ ans (liftM (QSpec.query (.inr (.inr r)))) = _
  rw [simulateQ_spec_query]

/-- The top search reads only remaining cells, so any handler that answers them from `g` gives
the table's top search. -/
theorem simulateQ_searchFrom_of_rest {n : Type → Type} [Monad n] [LawfulMonad n] (g : Table)
    (H : QueryImpl TabSpec n) (hH : ∀ r, H (.inr r) = pure (g (.inr r))) (b : TopIndex) :
    ∀ fuel t, simulateQ H (searchFrom tabQuery b fuel t) =
      pure (Id.run (searchFrom (M := Id) g b fuel t))
  | 0, t => by simp [searchFrom]
  | fuel + 1, t => by
    unfold searchFrom
    split
    · simp only [simulateQ_bind, readCell]
      erw [simulateQ_spec_query, hH, pure_bind]
      simp only [Id.run_bind]
      generalize g (Sum.inr (RestCell.off (OffPos.trial b ⟨t, by assumption⟩))) = u
      have hr : Id.run u = u := rfl
      cases hd : TargetSum.decodeDigest (truncateHash u) <;>
        simp [hd, hr, simulateQ_searchFrom_of_rest g H hH b fuel (t + 1)]
    · simp

theorem simulateQ_topSigned_of_rest {n : Type → Type} [Monad n] [LawfulMonad n] (g : Table)
    (H : QueryImpl TabSpec n) (hH : ∀ r, H (.inr r) = pure (g (.inr r))) (b : TopIndex) :
    simulateQ H (topSigned tabQuery b) = pure (Id.run (topSigned (M := Id) g b)) := by
  simp only [topSigned, topSearch, readTopBase, simulateQ_bind,
    simulateQ_searchFrom_of_rest g H hH, pure_bind]
  erw [simulateQ_spec_query, hH]
  simp only [pure_bind, simulateQ_pure]
  rfl

/-- A signing step, under any answers that agree with `g` on the remaining cells.

It keeps the flag and the records, only adds snapshots, changes a leaf's reveal or selection only
at the leaf's first request (L1's repeated-leaf abort), reveals the table's own top codeword (the
top search is deterministic), and writes `c_A` only at empty cells of slot `bd(a)`. -/
theorem signStep_support {ι' : Type} {spec' : OracleSpec.{0, 0} ι'} (g : Table)
    (ans : QueryImpl QSpec (OracleComp spec'))
    (hans : ∀ r, ans (.inr (.inr r)) = pure (g (.inr r))) (req : SignRequest) (s : RunState) :
    ∀ y ∈ support (simulateQ ans ((signStep req).run s)),
      y.2.bad = s.bad ∧ y.2.recorded = s.recorded ∧ y.2.probes = s.probes ∧
      (∀ e, (s.snap e).isSome → (y.2.snap e).isSome) ∧
      (∀ e, y.2.signedAt e ≠ s.signedAt e → s.snap e = none ∧ (y.2.snap e).isSome) ∧
      (∀ e, y.2.sel e ≠ s.sel e → s.snap e = none ∧ (y.2.snap e).isSome) ∧
      (∀ b, y.2.topRevealed b ≠ s.topRevealed b →
        ∃ ρ xt, Id.run (topSigned (M := Id) g b) = some (ρ, xt) ∧ y.2.topRevealed b = some xt) ∧
      (∀ x, y.2.cache x ≠ s.cache x →
        s.cache x = none ∧ ∃ u, x = encodingInput (g (.inr .parameter)) req.leafIndex u) := by
  intro y hy
  simp only [signStep, StateT.run, StateT.mk] at hy
  split at hy
  · simp only [simulateQ_pure, mem_support_pure_iff] at hy
    subst hy
    simp_all
  · rename_i hfresh
    simp only [simulateQ_bind, mem_support_bind_iff] at hy
    obtain ⟨P, hP, hy⟩ := hy
    rw [simulateQ_qread_inr, hans, mem_support_pure_iff] at hP
    subst hP
    obtain ⟨base, -, ⟨found, s2⟩, hscan, tops, htops, hy⟩ := hy
    obtain ⟨hs2, hcache2, -⟩ := scanTrials_fields _ _ _ _ _ _ _ _ (support_simulateQ_subset ans _ hscan)
    obtain ⟨c2, rfl⟩ : ∃ c2, s2 = { s with
        snap := Function.update s.snap req.leafIndex
          (some (sliceOf (g (Sum.inr RestCell.parameter)) req.leafIndex s.cache)),
        cache := c2 } := ⟨_, hs2⟩
    rw [← QueryImpl.simulateQ_compose,
      simulateQ_topSigned_of_rest g _ (fun r => by rw [QueryImpl.apply_compose, simulateQ_qread_inr, hans]),
      mem_support_pure_iff] at htops
    subst htops
    clear hscan hs2
    have hnone : s.snap req.leafIndex = none := by simpa using hfresh
    rcases found with _ | ⟨ρ, D, x⟩ <;>
      rcases hts : Id.run (topSigned (M := Id) g (topKeyOf req.leafIndex)) with _ | ⟨ρt, xt⟩ <;>
      simp only [hts, simulateQ_pure, simulateQ_bind, mem_support_bind_iff,
        mem_support_pure_iff] at hy
    rotate_left 3
    · obtain ⟨σ, -, rfl⟩ := hy
      refine ⟨rfl, rfl, rfl, fun e he => ?_, fun e he => ?_, fun e he => ?_, fun b hb => ?_,
        fun x' hx => hcache2 x' hx⟩
      · by_cases hea : e = req.leafIndex
        · subst hea; simp
        · simpa [Function.update_of_ne hea] using he
      · by_cases hea : e = req.leafIndex
        · subst hea; exact ⟨hnone, by simp⟩
        · exact (he (by simp [Function.update_of_ne hea])).elim
      · by_cases hea : e = req.leafIndex
        · subst hea; exact ⟨hnone, by simp⟩
        · exact (he (by simp [Function.update_of_ne hea])).elim
      · by_cases hb' : b = topKeyOf req.leafIndex
        · subst hb'; exact ⟨ρt, xt, hts, by simp⟩
        · exact (hb (by simp [Function.update_of_ne hb'])).elim
    all_goals
      subst hy
      refine ⟨rfl, rfl, rfl, fun e he => ?_, fun e he => (he rfl).elim, fun e he => ?_,
        fun b hb => (hb rfl).elim, fun x' hx => hcache2 x' hx⟩
      · by_cases hea : e = req.leafIndex
        · subst hea; simp
        · simpa [Function.update_of_ne hea] using he
      · by_cases hea : e = req.leafIndex
        · subst hea; exact ⟨hnone, by simp⟩
        · exact (he (by simp [Function.update_of_ne hea])).elim

/-- The cell reader that refuses the hidden cells of a state and answers the others from `g`. -/
def exposedAnswer (g : Table) (s : RunState) : QueryImpl TabSpec Option
  | .inl h => if s.hidden h then none else some (g (.inl h))
  | .inr r => some (g (.inr r))

/-- m3: deciding `KI` at an input that is not a probe reads only exposed hidden cells.

With the hidden cells of `s` refused, the decision still succeeds, with the table's answer. -/
theorem keygenAnswer_reads_exposed (g : Table) (s : RunState) (x : HashInput)
    (notProbe : (chainSlot (readParameter (M := Id) g) x).filter (fun hv => s.hidden hv.1) = none) :
    simulateQ (exposedAnswer g s) (keygenAnswer tabQuery x) =
      some (Id.run (keygenAnswer (M := Id) g x)) := by
  sorry

/-- Remaining cells answered from `gR`; hidden cells stay plain queries. -/
noncomputable def restRead (gR : RestTable) : QueryImpl TabSpec (OracleComp (HidDom →ₒ Digest))
  | .inl h => liftM ((HidDom →ₒ Digest).query h)
  | .inr r => pure (gR r)

/-- m3 in the form `G3` consumes: with the remaining cells fixed, deciding `KI` at an input that
is not a probe queries only exposed hidden cells, whatever the hidden values.

`G3` answers hidden reads lazily, so this all-paths form replaces a bridge from the table form
above. -/
theorem keygenAnswer_hidReads_exposed (gR : RestTable) (s : RunState) (x : HashInput)
    (notProbe : (chainSlot (gR .parameter) x).filter (fun hv => s.hidden hv.1) = none) :
    AllQueriesSatisfy (simulateQ (restRead gR) (keygenAnswer tabQuery x))
      (fun h => s.hidden h = false) := by
  sorry

/-! ## Reveal monotonicity -/

/-- Reveals only move forward.

- A leaf with a revealed codeword, or a selected cell, has been requested: L1's repeated-leaf abort
  runs the signer only at a leaf's first request, which also takes its snapshot.
- A revealed top codeword is the table's own: the top search is deterministic. -/
def RevealMono (g : Table) (s : RunState) : Prop :=
  (∀ e, (s.signedAt e).isSome → (s.snap e).isSome) ∧
  (∀ e, (s.sel e).isSome → (s.snap e).isSome) ∧
  ∀ b xt, s.topRevealed b = some xt → ∃ ρ, Id.run (topSigned (M := Id) g b) = some (ρ, xt)

theorem RevealMono.init (g : Table) : RevealMono g RunState.init := by
  simp [RevealMono, RunState.init]

/-- A step from a reveal-monotone state only shrinks the hidden set. -/
theorem RevealMono.hidden_of_step {g : Table} {s s' : RunState} (hs : RevealMono g s)
    (hsig : ∀ e, s'.signedAt e ≠ s.signedAt e → s.snap e = none)
    (htop : ∀ b, s'.topRevealed b ≠ s.topRevealed b →
      ∃ ρ xt, Id.run (topSigned (M := Id) g b) = some (ρ, xt) ∧ s'.topRevealed b = some xt)
    (h : HidDom) (hid : s'.hidden h = true) : s.hidden h = true := by
  refine hidden_of_hidden (fun e he => ?_) (fun b hb => ?_) h hid
  · have hsnap := hsig e he
    cases hse : s.signedAt e with
    | none => rfl
    | some x => simpa [hsnap] using hs.1 e (by simp [hse])
  · obtain ⟨ρ, xt, htab, hnew⟩ := htop b hb
    cases hst : s.topRevealed b with
    | none => rfl
    | some xt' =>
      obtain ⟨ρ', htab'⟩ := hs.2.2 b xt' hst
      rw [htab] at htab'
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj htab')
      exact (hb (hnew.trans hst.symm)).elim

/-- Every step, under any answers that agree with `g` on the remaining cells, keeps reveal
monotonicity. -/
theorem revealMono_step {ι' : Type} {spec' : OracleSpec.{0, 0} ι'} (g : Table)
    (ans : QueryImpl QSpec (OracleComp spec'))
    (hans : ∀ r, ans (.inr (.inr r)) = pure (g (.inr r))) (test mask : Bool) :
    ∀ t s, RevealMono g s → ∀ y ∈ support (simulateQ ans ((implO test mask t).run s)),
      RevealMono g y.2 := by
  intro t s hs y hy
  rcases t with (n | x) | req
  · have hy' := support_simulateQ_subset ans _ hy
    simp [implO] at hy'
    obtain ⟨_, rfl⟩ := hy'
    exact hs
  · obtain ⟨hsnap, hsel, hsig, htop, -⟩ := hashStep_fields test mask x s y
      (support_simulateQ_subset ans _ hy)
    obtain ⟨h1, h2, h3⟩ := hs
    exact ⟨fun e he => hsnap ▸ h1 e (hsig ▸ he), fun e he => hsnap ▸ h2 e (hsel ▸ he),
      fun b xt hb => h3 b xt (htop ▸ hb)⟩
  · obtain ⟨-, -, -, hsnap, hsig, hsel, htop, -⟩ := signStep_support g ans hans req s y hy
    obtain ⟨h1, h2, h3⟩ := hs
    refine ⟨fun e he => ?_, fun e he => ?_, fun b xt hb => ?_⟩
    · by_cases same : y.2.signedAt e = s.signedAt e
      · exact hsnap e (h1 e (same ▸ he))
      · exact (hsig e same).2
    · by_cases same : y.2.sel e = s.sel e
      · exact hsnap e (h2 e (same ▸ he))
      · exact (hsel e same).2
    · by_cases same : y.2.topRevealed b = s.topRevealed b
      · exact h3 b xt (same ▸ hb)
      · obtain ⟨ρ, xt', htab, hnew⟩ := htop b same
        rw [hb] at hnew
        cases hnew
        exact ⟨ρ, htab⟩

end XmssSecurity.Fresh
