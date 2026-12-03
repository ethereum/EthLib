module

public import EthLib.Cryptography.Proofs.Xmss.Security.Fresh.Games

/-!
# Fresh leanXMSS proof: what one handler step changes

The fields each step of the oracle-form handler can change.

The statements hold for every answer to its hidden reads and coins.

The remaining cells are answered from a table.

The reveal monotonicity shared by L5, L8 and L16 is preserved from every state.
-/

@[expose] public section

open OracleComp OracleSpec

namespace XmssSecurity.Fresh

/-- A handler answers a table query with its own answer at the cell. -/
theorem simulateQ_tabQuery {n : Type → Type} [Monad n] [LawfulMonad n] (H : QueryImpl TabSpec n)
    (d : TabDom) : simulateQ H (tabQuery d) = H d :=
  simulateQ_spec_query H d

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

/-- The tail of a cold hash step: a fresh answer written to `c_A`, or keygen's answer unwritten. -/
theorem support_hashTail (x : HashInput) (s : RunState) (cond : Bool)
    (k : OracleComp QSpec (Option HashOutput)) :
    ∀ z ∈ support (if cond then (do
        let u ← sampleIn HashOutput
        pure (u, { s with cache := s.cache.cacheQuery x u }) : OracleComp QSpec _)
      else do
        match ← k with
        | some u => pure (u, s)
        | none => do
          let u ← sampleIn HashOutput
          pure (u, { s with cache := s.cache.cacheQuery x u })),
      z.2 = s ∨ z.2 = { s with cache := s.cache.cacheQuery x z.1 } := by
  intro z hz
  split at hz
  · simp only [mem_support_bind_iff, mem_support_pure_iff] at hz
    obtain ⟨u, -, rfl⟩ := hz
    exact Or.inr rfl
  · simp only [mem_support_bind_iff] at hz
    obtain ⟨o, -, hz⟩ := hz
    rcases o with _ | u <;> simp only [mem_support_bind_iff, mem_support_pure_iff] at hz
    · obtain ⟨u, -, rfl⟩ := hz
      exact Or.inr rfl
    · subst hz
      exact Or.inl rfl

/-- A hash step changes only `c_A`, the probe count and the records, and can only raise the flag. -/
theorem hashStep_shape (test mask : Bool) (x : HashInput) (s : RunState) :
    ∀ z ∈ support ((hashStep test mask x).run s),
      ∃ c b n r, z.2 = { s with cache := c, bad := s.bad || b, probes := n, recorded := r } := by
  intro z hz
  simp only [hashStep, StateT.run, StateT.mk, mem_support_bind_iff] at hz
  obtain ⟨P, -, hz⟩ := hz
  rcases hp : (chainSlot P x).filter (fun hv => s.hidden hv.1) with _ | ⟨h, v⟩ <;>
    rcases hc : s.cache x with _ | u <;>
    simp only [hp, hc, mem_support_pure_iff, mem_support_bind_iff] at hz
  · -- Cold, not a probe.
    obtain ⟨flag, -, hz⟩ := hz
    rcases support_hashTail x _ _ _ z hz with h | h <;> rw [h]
    · exact ⟨s.cache, flag, s.probes, s.recorded, rfl⟩
    · exact ⟨_, flag, s.probes, s.recorded, rfl⟩
  · -- Warm, not a probe.
    subst hz
    exact ⟨_, false, _, _, by rw [Bool.or_false]⟩
  · -- A cold probe, tested or recorded.
    split at hz <;> simp only [mem_support_bind_iff] at hz <;> obtain ⟨flag, -, hz⟩ := hz <;>
      rcases support_hashTail x _ _ _ z hz with h | h <;> rw [h]
    all_goals exact ⟨_, flag, _, _, rfl⟩
  · -- A warm probe.
    subst hz
    exact ⟨_, false, _, _, by rw [Bool.or_false]⟩

/-- A hash step changes only `c_A`, the flag, the probe count and the records. -/
theorem hashStep_fields (test mask : Bool) (x : HashInput) (s : RunState) :
    ∀ z ∈ support ((hashStep test mask x).run s),
      z.2.snap = s.snap ∧ z.2.sel = s.sel ∧ z.2.signedAt = s.signedAt ∧
        z.2.topRevealed = s.topRevealed ∧ z.2.log = s.log := by
  intro z hz
  obtain ⟨c, b, n, r, h⟩ := hashStep_shape test mask x s z hz
  rw [h]
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- A hash step keeps `bad` once set. -/
theorem hashStep_bad (test mask : Bool) (x : HashInput) (s : RunState) (hs : s.bad = true) :
    ∀ z ∈ support ((hashStep test mask x).run s), z.2.bad = true := by
  intro z hz
  obtain ⟨c, b, n, r, h⟩ := hashStep_shape test mask x s z hz
  rw [h]
  simp [hs]

/-! ## A hash step under any answers

Once the parameter read is answered, a hash step is a warm input, a cold probe or a cold input.

The lemmas hold for any answers to the reads, so the games at a table and `G3` share them. -/

/-- The bookkeeping of a probe `(h, v)`: it is counted, and an untested step records its payload. -/
def RunState.noteProbe (test : Bool) (s : RunState) (h : HidDom) (v : Digest) : RunState :=
  { s with
    probes := s.probes + 1
    recorded :=
      if test then s.recorded else Function.update s.recorded h (insert v (s.recorded h)) }

/-- A tested step only counts its probe. -/
@[simp] theorem RunState.noteProbe_true (s : RunState) (h : HidDom) (v : Digest) :
    s.noteProbe true h v = { s with probes := s.probes + 1 } := rfl

section Run

variable {n : Type → Type} [Monad n] [LawfulMonad n] (ans : QueryImpl QSpec n)
  (test mask : Bool) (x : HashInput) (s : RunState) {P : PublicParameter}
  (hP : simulateQ ans (qread s (.inr .parameter) : OracleComp QSpec PublicParameter) = pure P)
include hP

/-- A hash step at a warm input returns the cached answer; a probe is noted. -/
theorem hashStep_run_warm {u : HashOutput} (hc : s.cache x = some u) :
    simulateQ ans ((hashStep test mask x).run s) =
      pure (u, match (chainSlot P x).filter (fun hv => s.hidden hv.1) with
        | some (h, v) => s.noteProbe test h v
        | none => s) := by
  simp only [hashStep, StateT.run_mk, simulateQ_bind, hP, pure_bind]
  rcases hp : (chainSlot P x).filter (fun hv => s.hidden hv.1) with _ | ⟨h, v⟩ <;>
    simp [hc, RunState.noteProbe]
  all_goals rfl

/-- A hash step at a cold input off the hidden slots.

It returns keygen's answer, or a fresh answer written to `c_A`. -/
theorem hashStep_run_free (hc : s.cache x = none)
    (hp : (chainSlot P x).filter (fun hv => s.hidden hv.1) = none) :
    simulateQ ans ((hashStep test mask x).run s) =
      simulateQ ans (simulateQ (qread s) (keygenAnswer tabQuery x)) >>= fun o => match o with
        | some w => pure (w, s)
        | none => (fun u => (u, { s with cache := s.cache.cacheQuery x u })) <$>
            simulateQ ans (sampleIn HashOutput) := by
  simp only [hashStep, StateT.run_mk, simulateQ_bind, hP, pure_bind]
  simp only [hc, hp, Option.isSome_none, Bool.and_false, Bool.false_eq_true, ite_false,
    Bool.or_false, simulateQ_bind]
  refine bind_congr fun o => ?_
  cases o <;> simp

/-- A hash step at a cold probe `(h, v)`.

The probe is noted.

A tested step reads the hidden value and sets `bad` if it is `v`.

The answer is fresh when masked, and keygen's or fresh otherwise. -/
theorem hashStep_run_probe {h : HidDom} {v : Digest} (hc : s.cache x = none)
    (hp : (chainSlot P x).filter (fun hv => s.hidden hv.1) = some (h, v)) :
    simulateQ ans ((hashStep test mask x).run s) =
      (if test then (fun w => decide (w = v)) <$> simulateQ ans (qread s (.inl h))
        else pure false) >>= fun flag =>
      if mask then (fun u => (u, { s.noteProbe test h v with
          cache := s.cache.cacheQuery x u
          bad := s.bad || flag })) <$> simulateQ ans (sampleIn HashOutput)
      else simulateQ ans (simulateQ (qread { s.noteProbe test h v with bad := s.bad || flag })
          (keygenAnswer tabQuery x)) >>= fun o => match o with
        | some w => pure (w, { s.noteProbe test h v with bad := s.bad || flag })
        | none => (fun u => (u, { s.noteProbe test h v with
            cache := s.cache.cacheQuery x u
            bad := s.bad || flag })) <$> simulateQ ans (sampleIn HashOutput) := by
  simp only [hashStep, StateT.run_mk, simulateQ_bind, hP, pure_bind]
  cases test <;> cases mask <;> simp [hc, hp, RunState.noteProbe]
  · refine bind_congr fun o => ?_
    cases o <;> simp
  · refine bind_congr fun a => bind_congr fun o => ?_
    cases o <;> simp

end Run

/-- The signer's scan changes only `c_A`, and only at empty cells of slot `bd(a)`.

A selected digest decodes to its codeword, whatever the answers. -/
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

/-- A read of a remaining cell is the plain query of that cell. -/
theorem simulateQ_qread_inr {n : Type → Type} [Monad n] [LawfulMonad n] (ans : QueryImpl QSpec n)
    (s : RunState) (r : RestCell) :
    simulateQ ans (qread s (.inr r)) = ans (.inr (.inr r)) := by
  change simulateQ ans (liftM (QSpec.query (.inr (.inr r)))) = _
  rw [simulateQ_spec_query]

/-- A handler that answers the remaining cells from `g` gives the table's top search.

The top search reads only remaining cells. -/
theorem simulateQ_searchFrom_of_rest {n : Type → Type} [Monad n] [LawfulMonad n] (g : Table)
    (H : QueryImpl TabSpec n) (hH : ∀ r, H (.inr r) = pure (g (.inr r))) (b : TopIndex) :
    ∀ fuel t, simulateQ H (searchFrom tabQuery b fuel t) =
      pure (Id.run (searchFrom (M := Id) g b fuel t))
  | 0, t => by simp [searchFrom]
  | fuel + 1, t => by
    unfold searchFrom
    split
    · simp only [simulateQ_bind, readCell]
      rw [simulateQ_tabQuery, hH, pure_bind]
      simp only [Id.run_bind]
      generalize g (Sum.inr (RestCell.off (OffPos.trial b ⟨t, by assumption⟩))) = u
      have hr : Id.run u = u := rfl
      cases hd : TargetSum.decodeDigest (truncateHash u) <;>
        simp [hd, hr, simulateQ_searchFrom_of_rest g H hH b fuel (t + 1)]
    · simp

/-- A handler that answers the remaining cells from `g` gives the table's top signature. -/
theorem simulateQ_topSigned_of_rest {n : Type → Type} [Monad n] [LawfulMonad n] (g : Table)
    (H : QueryImpl TabSpec n) (hH : ∀ r, H (.inr r) = pure (g (.inr r))) (b : TopIndex) :
    simulateQ H (topSigned tabQuery b) = pure (Id.run (topSigned (M := Id) g b)) := by
  simp only [topSigned, topSearch, readTopBase, simulateQ_bind,
    simulateQ_searchFrom_of_rest g H hH, pure_bind]
  rw [simulateQ_tabQuery, hH]
  simp only [pure_bind, simulateQ_pure]
  rfl

/-- A signing step, under any answers that agree with `g` on the remaining cells.

It keeps the flag and the records, and only adds snapshots.

It changes a leaf's reveal or selection only at the leaf's first request (L1's repeated-leaf abort).

It reveals the table's own top codeword, since the top search is deterministic.

It writes `c_A` only at empty cells of slot `bd(a)`. -/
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
    obtain ⟨hs2, hcache2, -⟩ :=
      scanTrials_fields _ _ _ _ _ _ _ _ (support_simulateQ_subset ans _ hscan)
    obtain ⟨c2, rfl⟩ : ∃ c2, s2 = { s with
        snap := Function.update s.snap req.leafIndex
          (some (sliceOf (g (Sum.inr RestCell.parameter)) req.leafIndex s.cache)),
        cache := c2 } := ⟨_, hs2⟩
    rw [← QueryImpl.simulateQ_compose,
      simulateQ_topSigned_of_rest g _
        (fun r => by rw [QueryImpl.apply_compose, simulateQ_qread_inr, hans]),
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

/-- The plain oracle of hidden cells. -/
abbrev PlainHid : OracleSpec HidDom := OracleSpec.ofFn fun _ : HidDom => Digest

/-- Remaining cells answered from `gR`; hidden cells stay plain queries. -/
noncomputable def restRead (gR : RestTable) : QueryImpl TabSpec (OracleComp PlainHid) where
  toFun
  | .inl h => liftM (PlainHid.query h)
  | .inr r => pure (gR r)

/-! ## Which cells the graph reads -/

/-- A sequence of programs whose queries all satisfy `P` makes only such queries. -/
theorem allQueriesSatisfy_sequenceFin {ι : Type} {spec : OracleSpec ι} {α : Type} {P : ι → Prop} :
    ∀ {n : Nat} (f : Fin n → OracleComp spec α), (∀ i, AllQueriesSatisfy (f i) P) →
      AllQueriesSatisfy (EthLib.Cryptography.HashSig.sequenceFin f) P
  | 0, f, _ => allQueriesSatisfy_pure _ _
  | n + 1, f, hf => by
    unfold EthLib.Cryptography.HashSig.sequenceFin
    exact allQueriesSatisfy_bind (hf 0) fun _ =>
      allQueriesSatisfy_bind (allQueriesSatisfy_sequenceFin _ fun i => hf i.succ) fun _ =>
        allQueriesSatisfy_pure _ _

/-- A table query of a cell in `P` satisfies `P`. -/
theorem allQueriesSatisfy_tabQuery (P : TabDom → Prop) (d : TabDom) (hd : P d) :
    AllQueriesSatisfy (tabQuery d) P :=
  (allQueriesSatisfy_query_iff (spec := TabSpec) d P).2 hd

/-- A bottom Merkle node of the table reads only remaining cells. -/
theorem allQueriesSatisfy_nodeValue (P : TabDom → Prop) (hP : ∀ r, P (.inr r)) (n : Nat)
    (j : MerkleNode) : AllQueriesSatisfy (nodeValue tabQuery n j) P := by
  rcases n with _ | n
  · simp only [nodeValue, readCell, map_eq_bind_pure_comp]
    exact allQueriesSatisfy_bind (allQueriesSatisfy_tabQuery P _ (hP _)) fun _ =>
      allQueriesSatisfy_pure _ _
  · simp only [nodeValue, readCell, map_eq_bind_pure_comp]
    split
    · exact allQueriesSatisfy_bind (allQueriesSatisfy_tabQuery P _ (hP _)) fun _ =>
        allQueriesSatisfy_pure _ _
    · exact allQueriesSatisfy_pure _ _

/-- A top Merkle node of the table reads only remaining cells. -/
theorem allQueriesSatisfy_topNodeValue (P : TabDom → Prop) (hP : ∀ r, P (.inr r)) (n : Nat)
    (j : TopNode) : AllQueriesSatisfy (topNodeValue tabQuery n j) P := by
  rcases n with _ | n
  · simp only [topNodeValue, readCell, map_eq_bind_pure_comp]
    exact allQueriesSatisfy_bind (allQueriesSatisfy_tabQuery P _ (hP _)) fun _ =>
      allQueriesSatisfy_pure _ _
  · simp only [topNodeValue, readCell, map_eq_bind_pure_comp]
    split
    · exact allQueriesSatisfy_bind (allQueriesSatisfy_tabQuery P _ (hP _)) fun _ =>
        allQueriesSatisfy_pure _ _
    · exact allQueriesSatisfy_pure _ _

/-- A chain value reads its own hidden cell, if it has one, and otherwise remaining cells. -/
theorem allQueriesSatisfy_chainValue (P : TabDom → Prop) (hP : ∀ r, P (.inr r)) (c : ChainId)
    (μ : Digit) (hμ : ∀ h : μ.val < chainLength - 1, P (.inl (c, ⟨μ.val, h⟩))) :
    AllQueriesSatisfy (chainValue tabQuery c μ) P := by
  unfold chainValue readHid
  split
  · exact allQueriesSatisfy_tabQuery P _ (hμ ‹_›)
  · exact allQueriesSatisfy_tabQuery P _ (hP _)

/-- The top search reads only remaining cells. -/
theorem allQueriesSatisfy_searchFrom (P : TabDom → Prop) (hP : ∀ r, P (.inr r)) (b : TopIndex) :
    ∀ fuel t, AllQueriesSatisfy (searchFrom tabQuery b fuel t) P
  | 0, t => allQueriesSatisfy_pure _ _
  | fuel + 1, t => by
    unfold searchFrom
    split
    · simp only [readCell]
      refine allQueriesSatisfy_bind (allQueriesSatisfy_tabQuery P _ (hP _)) fun u => ?_
      split
      · exact allQueriesSatisfy_pure _ _
      · exact allQueriesSatisfy_searchFrom P hP b fuel (t + 1)
    · exact allQueriesSatisfy_pure _ _

/-- The table reads allowed by a set `E` of hidden cells: those in `E`, and every remaining cell. -/
def ReadsIn (E : HidDom → Prop) : TabDom → Prop
  | .inl h => E h
  | .inr _ => True

/-- Fixing the remaining cells keeps the hidden reads, as plain queries. -/
theorem AllQueriesSatisfy.restRead {α : Type} (gR : RestTable) {E : HidDom → Prop}
    {K : OracleComp TabSpec α} (hK : AllQueriesSatisfy K (ReadsIn E)) :
    AllQueriesSatisfy (simulateQ (restRead gR) K) E :=
  hK.simulateQ fun d hd => by
    rcases d with h | r
    · exact (allQueriesSatisfy_query_iff (spec := PlainHid) h _).2 hd
    · exact allQueriesSatisfy_pure _ _

/-- A position whose chain cell, if any, is in `E`. -/
def PosIn (E : HidDom → Prop) : Pos → Prop
  | .chain c μ => E (c, μ)
  | .off _ => True

/-- `in(pos)` reads only remaining cells and, at a chain step, that step's own cell. -/
theorem allQueriesSatisfy_honestInput (E : HidDom → Prop) (pos : Pos) (hpos : PosIn E pos) :
    AllQueriesSatisfy (honestInput tabQuery pos) (ReadsIn E) := by
  have hR : ∀ r, ReadsIn E (.inr r) := fun _ => trivial
  have hparam := allQueriesSatisfy_tabQuery (ReadsIn E) (.inr .parameter) trivial
  rcases pos with ⟨⟨e, i⟩ | ⟨b, i⟩, μ⟩ | (e | ⟨level, j⟩ | b | ⟨level, j⟩ | ⟨b, c⟩) <;>
    simp only [honestInput, readParameter, chainEnds, topChainEnds, bottomRoot, readTopBase]
  all_goals refine allQueriesSatisfy_bind hparam fun _ => ?_
  · exact allQueriesSatisfy_bind (allQueriesSatisfy_chainValue _ hR _ _ fun _ => hpos) fun _ =>
      allQueriesSatisfy_pure _ _
  · exact allQueriesSatisfy_bind (allQueriesSatisfy_chainValue _ hR _ _ fun _ => hpos) fun _ =>
      allQueriesSatisfy_pure _ _
  · exact allQueriesSatisfy_bind (allQueriesSatisfy_sequenceFin _ fun _ =>
      allQueriesSatisfy_chainValue _ hR _ _ fun h => (Nat.lt_irrefl _ h).elim) fun _ =>
      allQueriesSatisfy_pure _ _
  · exact allQueriesSatisfy_bind (allQueriesSatisfy_nodeValue _ hR _ _) fun _ =>
      allQueriesSatisfy_bind (allQueriesSatisfy_nodeValue _ hR _ _) fun _ =>
      allQueriesSatisfy_pure _ _
  · exact allQueriesSatisfy_bind (allQueriesSatisfy_sequenceFin _ fun _ =>
      allQueriesSatisfy_chainValue _ hR _ _ fun h => (Nat.lt_irrefl _ h).elim) fun _ =>
      allQueriesSatisfy_pure _ _
  · exact allQueriesSatisfy_bind (allQueriesSatisfy_topNodeValue _ hR _ _) fun _ =>
      allQueriesSatisfy_bind (allQueriesSatisfy_topNodeValue _ hR _ _) fun _ =>
      allQueriesSatisfy_pure _ _
  · exact allQueriesSatisfy_bind (allQueriesSatisfy_nodeValue _ hR _ _) fun _ =>
      allQueriesSatisfy_bind (allQueriesSatisfy_tabQuery _ _ trivial) fun _ =>
      allQueriesSatisfy_pure _ _

/-- Whether keygen queries a position depends only on remaining cells. -/
theorem allQueriesSatisfy_isKeygen (P : TabDom → Prop) (hP : ∀ r, P (.inr r)) (pos : Pos) :
    AllQueriesSatisfy (isKeygen tabQuery pos) P := by
  rcases pos with ⟨c, μ⟩ | (e | ⟨level, j⟩ | b | ⟨level, j⟩ | ⟨b, c⟩) <;>
    simp only [isKeygen, allQueriesSatisfy_pure]
  exact allQueriesSatisfy_bind (allQueriesSatisfy_searchFrom P hP _ _ _) fun _ =>
    allQueriesSatisfy_pure _ _

/-- Reading the answer at an exposed chain step reads the next chain value, which is exposed. -/
theorem allQueriesSatisfy_readCell (s : RunState) (pos : Pos)
    (hpos : PosIn (fun h => s.hidden h = false) pos) :
    AllQueriesSatisfy (readCell tabQuery pos) (ReadsIn fun h => s.hidden h = false) := by
  rcases pos with ⟨c, μ⟩ | p
  · simp only [readCell]
    refine allQueriesSatisfy_bind (allQueriesSatisfy_tabQuery _ _ trivial) fun _ => ?_
    split
    · refine allQueriesSatisfy_bind (allQueriesSatisfy_tabQuery _ _ ?_) fun _ =>
        allQueriesSatisfy_pure _ _
      simp only [PosIn, ReadsIn, RunState.hidden, decide_eq_false_iff_not, not_lt] at hpos ⊢
      omega
    · exact allQueriesSatisfy_bind (allQueriesSatisfy_tabQuery _ _ trivial) fun _ =>
        allQueriesSatisfy_pure _ _
  · exact allQueriesSatisfy_tabQuery _ _ trivial

/-- With the remaining cells fixed, the candidate position is computed without hidden reads.

It is off the chains, or a chain step given by `chainSlot`. -/
theorem simulateQ_restRead_candidate (gR : RestTable) (x : HashInput) :
    ∃ c, simulateQ (restRead gR) (candidate tabQuery x) = pure c ∧
      ∀ pos, c = some pos → (∃ p, pos = .off p) ∨
        ∃ hv, chainSlot (gR .parameter) x = some hv ∧ pos = .chain hv.1.1 hv.1.2 := by
  unfold candidate readParameter
  simp only [simulateQ_bind]
  rw [simulateQ_tabQuery]
  rw [show restRead gR (.inr .parameter) = pure (gR .parameter) from rfl, pure_bind]
  rcases parse (gR RestCell.parameter) x with _ | ⟨d, payload⟩
  · exact ⟨none, simulateQ_pure _ _, fun _ h => by cases h⟩
  rcases d with ⟨e, i, μ⟩ | e | ⟨level, j⟩ | a | ⟨b, i, μ⟩ | b | ⟨level, j⟩ | b
  rotate_left 7
  · dsimp only
    split
    · simp only [readTopBase, simulateQ_bind]
      rw [simulateQ_tabQuery]
      rw [show restRead gR (.inr (.topBase b)) = pure (gR (.topBase b)) from rfl, pure_bind,
        simulateQ_pure]
      refine ⟨_, rfl, fun pos h => Or.inl ?_⟩
      split at h
      · cases h; exact ⟨_, rfl⟩
      · cases h
    · exact ⟨none, simulateQ_pure _ _, fun _ h => by cases h⟩
  all_goals dsimp only
  all_goals refine ⟨_, simulateQ_pure _ _, fun pos h => ?_⟩
  all_goals first
    | exact Or.inl ⟨_, (Option.some.inj h).symm⟩
    | cases h
    | (rcases hcs : chainSlot (gR .parameter) x with _ | hv
       · rw [hcs] at h; cases h
       · rw [hcs] at h; cases h; exact Or.inr ⟨hv, rfl, rfl⟩)

/-- With the remaining cells fixed, deciding `KI` at a non-probe input reads only exposed cells.

This holds on every path, whatever the hidden values.

A chain candidate is a well-formed input at an exposed slot `(c, μ)`.

Its honest input reads `(c, μ)`, and its answer reads `(c, μ + 1)`.

Every other candidate, and the keygen test, reads only remaining cells.

`G3_flag_eq` uses this form, because `G3` answers hidden reads lazily. -/
theorem keygenAnswer_hidReads_exposed (gR : RestTable) (s : RunState) (x : HashInput)
    (notProbe : (chainSlot (gR .parameter) x).filter (fun hv => s.hidden hv.1) = none) :
    AllQueriesSatisfy (simulateQ (restRead gR) (keygenAnswer tabQuery x))
      (fun h => s.hidden h = false) := by
  obtain ⟨c, hc, hpos⟩ := simulateQ_restRead_candidate gR x
  unfold keygenAnswer
  rw [simulateQ_bind, hc, pure_bind]
  rcases c with _ | pos
  · exact allQueriesSatisfy_pure _ _
  have hpos : PosIn (fun h => s.hidden h = false) pos := by
    rcases hpos pos rfl with ⟨p, rfl⟩ | ⟨hv, hcs, rfl⟩
    · trivial
    · rw [hcs] at notProbe
      simpa [PosIn] using notProbe
  refine AllQueriesSatisfy.restRead gR (allQueriesSatisfy_bind
    (allQueriesSatisfy_honestInput _ _ hpos) fun _ => allQueriesSatisfy_bind
    (allQueriesSatisfy_isKeygen _ (fun _ => trivial) _) fun _ => ?_)
  split
  · rw [map_eq_bind_pure_comp]
    exact allQueriesSatisfy_bind (allQueriesSatisfy_readCell s _ hpos) fun _ =>
      allQueriesSatisfy_pure _ _
  · exact allQueriesSatisfy_pure _ _

/-! ## Reveal monotonicity -/

/-- Reveals only move forward.

- A leaf with a revealed codeword or a selected cell has been requested, and has its snapshot.
- A revealed top codeword is the table's own, since the top search is deterministic.

L1's repeated-leaf abort runs the signer only at a leaf's first request, which takes the snapshot.
-/
structure RevealMono (g : Table) (s : RunState) : Prop where
  /-- A leaf with a revealed codeword has its snapshot. -/
  signedAt_snap : ∀ e, (s.signedAt e).isSome → (s.snap e).isSome
  /-- A leaf with a selected cell has its snapshot. -/
  sel_snap : ∀ e, (s.sel e).isSome → (s.snap e).isSome
  /-- A revealed top codeword is the one the table's top search signs. -/
  topRevealed_eq :
    ∀ b xt, s.topRevealed b = some xt → ∃ ρ, Id.run (topSigned (M := Id) g b) = some (ρ, xt)

/-- The initial state is reveal-monotone. -/
theorem RevealMono.init (g : Table) : RevealMono g RunState.init :=
  ⟨fun _ h => by simp [RunState.init] at h, fun _ h => by simp [RunState.init] at h,
    fun _ _ h => by simp [RunState.init] at h⟩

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
    | some x => simpa [hsnap] using hs.signedAt_snap e (by simp [hse])
  · obtain ⟨ρ, xt, htab, hnew⟩ := htop b hb
    cases hst : s.topRevealed b with
    | none => rfl
    | some xt' =>
      obtain ⟨ρ', htab'⟩ := hs.topRevealed_eq b xt' hst
      rw [htab] at htab'
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj htab')
      exact (hb (hnew.trans hst.symm)).elim

/-- Every step keeps reveal monotonicity, under any answers that agree with `g` on remaining cells.
-/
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
