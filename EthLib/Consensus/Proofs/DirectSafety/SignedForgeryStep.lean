module

public import EthLib.Consensus.Proofs.DirectSafety.SignedForgery
public import VCVio.OracleComp.QueryTracking.LoggingOracle.Core

/-!
# Proofs: a failed header check of two runs gives a forger, with the calls' hashes counted

The check rarely accepts a header call of two runs that no honest key signed.

The game reads the hash of each message from the random oracle.

The bound needs a list that holds every header call of the runs.

Hashing each listed message and the game's final hash call give `q + H + 1` hash calls.

Source: the one-key game of [Boneh, Lynn, Shacham](https://hovav.net/ucsd/dist/sigs.pdf), §3.
-/

@[expose] public section

namespace EthLib.Consensus.DirectSafety

open OracleComp OracleSpec ENNReal Base
open EthLib.Cryptography.Bls EthLib.Cryptography.Bls.Security

variable {preset : Preset} {n : ℕ}

/-- A forger that outputs two runs from one state, with the encoded honest keys and the oracles. -/
structure TwoRunsOnlyAdversary (preset : Preset) (n : ℕ) where
  /-- The forger's run. -/
  main : (Fin n → ByteArray) →
    OracleComp (MultiSpec n ByteArray ByteArray) (TwoRuns preset)

/-- The header calls of the two runs: the checks of slashed headers in either run. -/
def TwoRuns.headerCalls (r : TwoRuns preset) : Set (BLSPubkey × ByteArray × BLSSignature) :=
  verifyCalls (r.shared.append r.left) ∪ verifyCalls (r.shared.append r.right)

/-- The run of the forger in the game for the secret scalars `a`, from the empty state. -/
noncomputable def TwoRunsOnlyAdversary.runAt (adversary : TwoRunsOnlyAdversary preset n)
    (a : Fin n → Scalar) : ProbComp (TwoRuns preset × MultiState n Scalar ByteArray) :=
  (simulateQ (multiImpl g2 a) (simulateQ (multiEncodingImpl n)
    (adversary.main fun j => G1Sub.encode (a j • g1)))).run MultiState.init

/-- Every run of the forger, for any secret scalars, makes at most `q` hash calls. -/
def TwoRunsOnlyHashCallBound (adversary : TwoRunsOnlyAdversary preset n) (q : ℕ) : Prop :=
  ∀ a, ∀ z ∈ support (adversary.runAt a), z.2.calls ≤ q

/-- One hash call for the message of each listed call, in order. -/
noncomputable def hashCalls (calls : List (BLSPubkey × ByteArray × BLSSignature)) :
    OracleComp (MultiSpec n ByteArray ByteArray) (List ByteArray) :=
  calls.mapM fun call => query (spec := MultiSpec n ByteArray ByteArray) (.inr (.inl call.2.1))

/-- The oracle's hash of a message, read from the table of a state; zero for a message not in it.
-/
noncomputable def tableHash (st : MultiState n Scalar ByteArray) (message : ByteArray) : G2Sub :=
  scalarLookup message st.table • g2

/-- The game for the secret scalars `a`: the forger's runs, then the hash of each listed call.

It records whether the single check with the oracle's hash accepts an unsigned header call. -/
noncomputable def twoRunsFailExperimentAt (adversary : TwoRunsOnlyAdversary preset n)
    (calls : TwoRuns preset → List (BLSPubkey × ByteArray × BLSSignature))
    (a : Fin n → Scalar) : ProbComp (Bool × MultiState n Scalar ByteArray) := by
  classical
  exact do
    let pks := fun j => G1Sub.encode (a j • g1)
    let (r, st) ← (simulateQ (multiImpl g2 a) (simulateQ (multiEncodingImpl n) (do
      let r ← adversary.main pks
      let _ ← hashCalls (n := n) (calls r)
      return r))).run MultiState.init
    return (decide ¬(hashChecks (tableHash st)).VerifySoundOn
      (· ∈ r.headerCalls) (HonestSigned pks st.signed), st)

/-- The game draws the secret scalars uniformly, zero included. -/
noncomputable def twoRunsFailExperiment (adversary : TwoRunsOnlyAdversary preset n)
    (calls : TwoRuns preset → List (BLSPubkey × ByteArray × BLSSignature)) :
    ProbComp (Bool × MultiState n Scalar ByteArray) := do
  let a ← $ᵗ (Fin n → Scalar)
  twoRunsFailExperimentAt adversary calls a

/-- The probability that the single check fails the assumption on the header calls of the runs. -/
noncomputable def twoRunsFailProbability (adversary : TwoRunsOnlyAdversary preset n)
    (calls : TwoRuns preset → List (BLSPubkey × ByteArray × BLSSignature)) : ℝ≥0∞ :=
  Pr{let z ← twoRunsFailExperiment adversary calls}[z.1 = true]

/-! ## The forger that finds the failing call -/

/-- The signing requests of a log of the game's queries, in order. -/
def signRequests (log : QueryLog (MultiSpec n ByteArray ByteArray)) : List (Fin n × ByteArray) :=
  log.filterMap fun entry => match entry.1 with
    | .inr (.inr request) => some request
    | _ => none

/-- The forger's runs and the log of its queries, then the hashes of the listed calls. -/
noncomputable def TwoRunsOnlyAdversary.logged (adversary : TwoRunsOnlyAdversary preset n)
    (calls : TwoRuns preset → List (BLSPubkey × ByteArray × BLSSignature))
    (pks : Fin n → ByteArray) :
    OracleComp (MultiSpec n ByteArray ByteArray)
      ((TwoRuns preset × QueryLog (MultiSpec n ByteArray ByteArray)) × List ByteArray) := do
  let p ← OracleComp.withQueryLog (adversary.main pks)
  let hashes ← hashCalls (n := n) (calls p.1)
  return (p, hashes)

/-- Whether a listed call and its encoded hash win, with the runs and the signed list. -/
noncomputable def entryWins (pks : Fin n → ByteArray) (signed : List (Fin n × ByteArray))
    (r : TwoRuns preset) (entry : (BLSPubkey × ByteArray × BLSSignature) × ByteArray) : Bool := by
  classical
  exact decide (({ r with call := entry.1 } : TwoRunsForgery preset).Wins pks signed
    ((decodeSignature entry.2).getD 0))

/-- The first listed call that wins with its hash and the logged requests, or the default call.
-/
noncomputable def pickCall (pks : Fin n → ByteArray)
    (calls : TwoRuns preset → List (BLSPubkey × ByteArray × BLSSignature))
    (x : (TwoRuns preset × QueryLog (MultiSpec n ByteArray ByteArray)) × List ByteArray) :
    TwoRunsForgery preset :=
  { x.1.1 with
    call := ((((calls x.1.1).zip x.2).find? (entryWins pks (signRequests x.1.2) x.1.1)).map
      Prod.fst).getD default }

/-- The forger that hashes the message of each listed call and outputs the first that wins. -/
noncomputable def TwoRunsOnlyAdversary.withCalls (adversary : TwoRunsOnlyAdversary preset n)
    (calls : TwoRuns preset → List (BLSPubkey × ByteArray × BLSSignature)) :
    TwoRunsAdversary preset n where
  main pks := pickCall pks calls <$> adversary.logged calls pks

/-! ## What the game records -/

/-- A hash call of the game keeps the signed list. -/
private theorem signed_of_mem_support_multiHash {m : ByteArray} {st : MultiState n Scalar ByteArray}
    {w : G2Sub × MultiState n Scalar ByteArray}
    (hw : w ∈ support ((multiHash (n := n) (F := Scalar) g2 m).run st)) :
    w.2.signed = st.signed := by
  change w ∈ support ((fun z => (z.1, { st with table := z.2.table, calls := z.2.calls })) <$>
    hash g2 m ⟨st.table, [], st.calls⟩) at hw
  simp only [support_map, Set.mem_image] at hw
  obtain ⟨z, -, rfl⟩ := hw
  rfl

/-- A signing request of the game is added to the signed list. -/
private theorem signed_of_mem_support_multiSign {a : Fin n → Scalar} {request : Fin n × ByteArray}
    {st : MultiState n Scalar ByteArray} {w : G2Sub × MultiState n Scalar ByteArray}
    (hw : w ∈ support ((multiSign (n := n) g2 a request).run st)) :
    w.2.signed = st.signed ++ [request] := by
  change w ∈ support ((fun z => (a request.1 • z.1,
    { z.2 with signed := z.2.signed ++ [request] })) <$> (multiHash g2 request.2).run st) at hw
  simp only [support_map, Set.mem_image] at hw
  obtain ⟨z, hz, rfl⟩ := hw
  simp [signed_of_mem_support_multiHash hz]

/-- One query of the game adds its request to the signed list when it is a signing request. -/
private theorem signed_of_mem_support_query (a : Fin n → Scalar)
    (t : (MultiSpec n ByteArray ByteArray).Domain) (st : MultiState n Scalar ByteArray)
    {w : (MultiSpec n ByteArray ByteArray).Range t × MultiState n Scalar ByteArray}
    (hw : w ∈ support ((simulateQ (multiImpl g2 a) (simulateQ (multiEncodingImpl n)
      (query (spec := MultiSpec n ByteArray ByteArray) t))).run st)) :
    w.2.signed = st.signed ++ signRequests [⟨t, w.1⟩] := by
  rcases t with k | m | request
  · simp [multiEncodingImpl, multiImpl, StateT.run] at hw
    obtain ⟨_, rfl⟩ := hw
    simp [signRequests]
  · simp [multiEncodingImpl, multiImpl] at hw
    obtain ⟨_, b, hb, rfl⟩ := hw
    simpa [signRequests] using signed_of_mem_support_multiHash hb
  · simp [multiEncodingImpl, multiImpl] at hw
    obtain ⟨_, b, hb, rfl⟩ := hw
    simpa [signRequests] using signed_of_mem_support_multiSign hb

/-- A logged run of the game adds the logged signing requests to the signed list. -/
private theorem signed_of_mem_support_withQueryLog (a : Fin n → Scalar) {α : Type}
    (oa : OracleComp (MultiSpec n ByteArray ByteArray) α) (st : MultiState n Scalar ByteArray)
    {z : (α × QueryLog (MultiSpec n ByteArray ByteArray)) × MultiState n Scalar ByteArray}
    (hz : z ∈ support ((simulateQ (multiImpl g2 a) (simulateQ (multiEncodingImpl n)
      oa.withQueryLog)).run st)) :
    z.2.signed = st.signed ++ signRequests z.1.2 := by
  induction oa using OracleComp.inductionOn generalizing st z with
  | pure x =>
    simp at hz
    subst hz
    simp [signRequests]
  | query_bind t k ih =>
    rw [withQueryLog_bind, withQueryLog_query, bind_assoc] at hz
    simp only [pure_bind, simulateQ_bind, simulateQ_map, StateT.run_bind, StateT.run_map,
      support_bind, support_map, Set.mem_iUnion, Set.mem_image] at hz
    obtain ⟨w, hw, v, hv, rfl⟩ := hz
    have hfirst := signed_of_mem_support_query a t st hw
    rw [ih w.1 w.2 hv, hfirst, List.append_assoc]
    rw [show (Prod.map id (fun x => [⟨t, w.1⟩] ++ x) v.1).2 = [⟨t, w.1⟩] ++ v.1.2 from rfl]
    unfold signRequests
    rw [List.filterMap_append]

/-- Logging the queries leaves the game's outputs and states as they were. -/
private theorem map_run_withQueryLog (a : Fin n → Scalar) {α : Type}
    (oa : OracleComp (MultiSpec n ByteArray ByteArray) α) (st : MultiState n Scalar ByteArray) :
    (fun z => (z.1.1, z.2)) <$>
        (simulateQ (multiImpl g2 a) (simulateQ (multiEncodingImpl n) oa.withQueryLog)).run st =
      (simulateQ (multiImpl g2 a) (simulateQ (multiEncodingImpl n) oa)).run st := by
  conv_rhs => rw [← loggingOracle.fst_map_run_simulateQ oa]
  simp only [simulateQ_map, StateT.run_map]
  rfl

/-- The hash calls of a list answer the encoded hash of each item, read from the final table.

The table holds every item, the signed list is kept, and each item adds one call. -/
private theorem mem_support_hashCalls (a : Fin n → Scalar)
    (l : List (BLSPubkey × ByteArray × BLSSignature)) (st : MultiState n Scalar ByteArray)
    {p : List ByteArray × MultiState n Scalar ByteArray}
    (hp : p ∈ support ((simulateQ (multiImpl g2 a) (simulateQ (multiEncodingImpl n)
      (hashCalls (n := n) l))).run st)) :
    p.1 = l.map (fun call => G2Sub.encode (tableHash p.2 call.2.1)) ∧
      (∀ call ∈ l, ∃ i s, lookup call.2.1 p.2.table = some (i, s)) ∧
      p.2.signed = st.signed ∧ p.2.calls = st.calls + l.length := by
  have hmap : ∀ l' : List (BLSPubkey × ByteArray × BLSSignature),
      l'.mapM (fun call => G2Sub.encode <$>
        (query (spec := MultiSpec n ByteArray G2Sub) (.inr (.inl call.2.1)) :
          OracleComp (MultiSpec n ByteArray G2Sub) G2Sub)) =
        List.map G2Sub.encode <$> l'.mapM fun call =>
          (query (spec := MultiSpec n ByteArray G2Sub) (.inr (.inl call.2.1)) :
            OracleComp (MultiSpec n ByteArray G2Sub) G2Sub) := by
    intro l'
    induction l' with
    | nil => simp
    | cons call rest ih =>
      rw [List.mapM_cons, List.mapM_cons, ih]
      simp
  have hsim : simulateQ (multiEncodingImpl n) (hashCalls (n := n) l) =
      List.map G2Sub.encode <$> l.mapM fun call =>
        query (spec := MultiSpec n ByteArray G2Sub) (.inr (.inl call.2.1)) := by
    rw [hashCalls, simulateQ_list_mapM, ← hmap]
    simp [multiEncodingImpl]
  rw [hsim, simulateQ_map, StateT.run_map, support_map] at hp
  obtain ⟨p', hp', rfl⟩ := hp
  obtain ⟨h1, h2, -, h4, h5⟩ := mem_support_mapM_hash (multiImpl g2 a)
    (fun call => query (spec := MultiSpec n ByteArray G2Sub) (.inr (.inl call.2.1)))
    (fun call => call.2.1) g2 (fun st => (⟨st.table, [], st.calls⟩ : State Scalar ByteArray))
    (fun st => st.signed) (fun call st w hw => by
      simp only [simulateQ_HasQuery_query] at hw
      change w ∈ support ((fun z => (z.1, { st with table := z.2.table, calls := z.2.calls })) <$>
        hash g2 call.2.1 ⟨st.table, [], st.calls⟩) at hw
      simp only [support_map, Set.mem_image] at hw
      obtain ⟨z, hz, rfl⟩ := hw
      obtain ⟨hl, htable, -, hcalls⟩ := mem_support_hash hz
      refine ⟨hl, ?_, rfl, hcalls⟩
      rcases htable with h | ⟨e, h⟩
      · exact ⟨[], by simp [h]⟩
      · exact ⟨[e], h⟩) l st p' hp'
  refine ⟨?_, h2, h4, h5⟩
  simp [h1, tableHash]

/-- A hash call of a message in the table answers its entry and adds one call. -/
private theorem run_hash_of_lookup_some (a : Fin n → Scalar) {m : ByteArray}
    {st : MultiState n Scalar ByteArray} {i : ℕ} {s : Scalar}
    (h : lookup m st.table = some (i, s)) :
    (simulateQ (multiImpl g2 a) (query (spec := MultiSpec n ByteArray G2Sub) (.inr (.inl m)))).run
      st = pure (s • g2, { st with calls := st.calls + 1 }) := by
  simp only [simulateQ_HasQuery_query]
  change (fun z => (z.1, { st with table := z.2.table, calls := z.2.calls })) <$>
    hash g2 m ⟨st.table, [], st.calls⟩ = _
  rw [hash_of_lookup_some (st := ⟨st.table, [], st.calls⟩) h, map_pure]

/-- When a listed call wins with the table's hash, the forger's pick is a listed call that wins.
-/
private theorem pickCall_wins {pks : Fin n → ByteArray}
    {calls : TwoRuns preset → List (BLSPubkey × ByteArray × BLSSignature)} {r : TwoRuns preset}
    {log : QueryLog (MultiSpec n ByteArray ByteArray)} {st : MultiState n Scalar ByteArray}
    (hsig : signRequests log = st.signed) {call : BLSPubkey × ByteArray × BLSSignature}
    (hmem : call ∈ calls r)
    (hw : ({ r with call := call } : TwoRunsForgery preset).Wins pks st.signed
      (tableHash st call.2.1)) :
    (pickCall pks calls ((r, log), (calls r).map fun c => G2Sub.encode (tableHash st c.2.1))).call
        ∈ calls r ∧
      (pickCall pks calls ((r, log), (calls r).map fun c => G2Sub.encode (tableHash st c.2.1))).Wins
        pks st.signed (tableHash st
          (pickCall pks calls ((r, log), (calls r).map fun c =>
            G2Sub.encode (tableHash st c.2.1))).call.2.1) := by
  set f := fun c : BLSPubkey × ByteArray × BLSSignature => G2Sub.encode (tableHash st c.2.1)
  -- An entry of the listed calls zipped with their hashes is a listed call and its hash.
  have key : ∀ (l : List (BLSPubkey × ByteArray × BLSSignature)) e, e ∈ l.zip (l.map f) →
      e.2 = f e.1 ∧ e.1 ∈ l := by
    intro l
    induction l with
    | nil => simp
    | cons c l ih =>
      intro e he
      simp only [List.map_cons, List.zip_cons_cons, List.mem_cons] at he
      rcases he with rfl | he
      · simp
      · exact ⟨(ih e he).1, List.mem_cons_of_mem _ (ih e he).2⟩
  have entry : ∀ (l : List (BLSPubkey × ByteArray × BLSSignature)) c, c ∈ l →
      (c, f c) ∈ l.zip (l.map f) := by
    intro l
    induction l with
    | nil => simp
    | cons c' l ih =>
      intro c hc
      simp only [List.map_cons, List.zip_cons_cons, List.mem_cons] at hc ⊢
      rcases hc with rfl | hc
      · exact Or.inl rfl
      · exact Or.inr (ih c hc)
  -- An entry wins exactly when its call wins with the table's hash.
  have hentry : ∀ e ∈ (calls r).zip ((calls r).map f), entryWins pks (signRequests log) r e = true ↔
      ({ r with call := e.1 } : TwoRunsForgery preset).Wins pks st.signed
        (tableHash st e.1.2.1) := by
    classical
    intro e he
    unfold entryWins
    rw [decide_eq_true_iff, (key _ e he).1, decodeSignature_encode, hsig]
    rfl
  cases hf : ((calls r).zip ((calls r).map f)).find? (entryWins pks (signRequests log) r) with
  | none =>
    rw [List.find?_eq_none] at hf
    exact absurd ((hentry _ (entry _ call hmem)).2 hw) (hf _ (entry _ call hmem))
  | some e =>
    have he := List.mem_of_find?_eq_some hf
    have hwin := (hentry e he).1 (List.find?_some hf)
    simp only [pickCall, hf, Option.map_some, Option.getD_some]
    exact ⟨(key _ e he).2, hwin⟩

/-! ## The bound -/

/-- **With the random oracle, the single check rarely accepts an unsigned header call of two runs.**

Within `q` hash calls and `H` listed calls, the bound is `n * (q + H + 1)` co-CDH advantages. -/
theorem twoRunsFailProbability_le_coCdhAdvantage [NeZero n]
    (adversary : TwoRunsOnlyAdversary preset n)
    (calls : TwoRuns preset → List (BLSPubkey × ByteArray × BLSSignature))
    -- The list of each pair of runs the forger can output holds every header call of the runs.
    (hcalls : ∀ a, ∀ z ∈ support (adversary.runAt a), ∀ call ∈ z.1.headerCalls, call ∈ calls z.1)
    {q H : ℕ} (hq : TwoRunsOnlyHashCallBound adversary q)
    -- The list has at most `H` calls; each costs one hash call, and the game makes one more.
    (hH : ∀ a, ∀ z ∈ support (adversary.runAt a), (calls z.1).length ≤ H) :
    twoRunsFailProbability adversary calls ≤
      n * ((q + H + 1 : ℕ) * coCdhAdvantage Scalar g1 g2
        (reduction (F := Scalar) g2
          ((adversary.withCalls calls).toMulti.toGroup.guess Scalar g1) (q + H + 1))) := by
  classical
  refine le_trans ?_ (twoRunsForgeAdvantage_le_coCdhAdvantage (adversary.withCalls calls)
    (q := q + H + 1) (by omega) ?_)
  · unfold twoRunsFailProbability twoRunsForgeAdvantage twoRunsFailExperiment twoRunsExperiment
    rw [prEvent_bind_eq_lintegral_of_discrete, prEvent_bind_eq_lintegral_of_discrete]
    apply MeasureTheory.lintegral_mono
    intro a
    unfold twoRunsFailExperimentAt twoRunsExperimentAt TwoRunsOnlyAdversary.withCalls
    simp only [simulateQ_bind, simulateQ_map, simulateQ_pure, StateT.run_bind,
      StateT.run_pure, map_bind, bind_map_left, map_pure]
    rw [← map_run_withQueryLog a (adversary.main _) MultiState.init]
    unfold TwoRunsOnlyAdversary.logged
    simp only [simulateQ_bind, simulateQ_pure, StateT.run_bind, StateT.run_pure, bind_map_left,
      bind_assoc, pure_bind]
    apply prEvent_bind_mono_of_support
    rintro ⟨⟨r, log⟩, st1⟩ h1
    -- The logged run is a run of the forger.
    have hrun : (r, st1) ∈ support (adversary.runAt a) := by
      rw [TwoRunsOnlyAdversary.runAt, ← map_run_withQueryLog, support_map]
      exact Set.mem_image_of_mem _ h1
    apply prEvent_bind_mono_of_support
    rintro ⟨hs, st2⟩ h2
    obtain ⟨hhs, hin, hsigned2, -⟩ := mem_support_hashCalls a (calls r) st1 h2
    have hsigned1 := signed_of_mem_support_withQueryLog a _ MultiState.init h1
    dsimp only at hhs hin hsigned2 hsigned1 ⊢
    subst hhs
    have hsig : signRequests log = st2.signed := by
      rw [hsigned2, hsigned1]
      rfl
    by_cases hfail : ¬(hashChecks (tableHash st2)).VerifySoundOn (· ∈ r.headerCalls)
        (HonestSigned (fun j => G1Sub.encode (a j • g1)) st2.signed)
    · obtain ⟨call, hwin⟩ := exists_wins_of_not_verifySoundOn
        ({ r with call := default } : TwoRunsForgery preset) _ _ _ hfail
      obtain ⟨hpmem, hpwin⟩ := pickCall_wins hsig (hcalls a _ hrun call hwin.1) hwin
      obtain ⟨i, s, hl⟩ := hin _ hpmem
      rw [run_hash_of_lookup_some a hl, pure_bind]
      have hhash : tableHash st2 (pickCall (fun j => G1Sub.encode (a j • g1)) calls
          ((r, log), (calls r).map fun c => G2Sub.encode (tableHash st2 c.2.1))).call.2.1 =
            s • g2 := by
        rw [tableHash, scalarLookup, hl]
      rw [hhash] at hpwin
      simp only [decide_eq_true_eq]
      exact prEvent_pure_mono fun _ => hpwin
    · simp [hfail]
  · intro z hz
    unfold twoRunsExperiment twoRunsExperimentAt TwoRunsOnlyAdversary.withCalls
      TwoRunsOnlyAdversary.logged at hz
    simp only [simulateQ_bind, simulateQ_pure, StateT.run_bind, StateT.run_pure, map_bind,
      map_pure, bind_assoc, pure_bind, support_bind, support_pure, Set.mem_iUnion,
      Set.mem_singleton_iff] at hz
    obtain ⟨a, -, z1, h1, z2, h2, z3, h3, rfl⟩ := hz
    -- The forger's own run, logged or not, makes at most `q` hash calls.
    have hrun : (z1.1.1, z1.2) ∈ support (adversary.runAt a) := by
      rw [TwoRunsOnlyAdversary.runAt, ← map_run_withQueryLog, support_map]
      exact Set.mem_image_of_mem _ h1
    have hc1 : z1.2.calls ≤ q := hq a _ hrun
    -- The listed calls add one hash call each.
    have hc2 := (mem_support_hashCalls a _ _ h2).2.2.2
    -- The final hash call adds one.
    simp only [simulateQ_HasQuery_query] at h3
    change z3 ∈ support ((fun w => (w.1, { z2.2 with table := w.2.table, calls := w.2.calls })) <$>
      hash g2 _ ⟨z2.2.table, [], z2.2.calls⟩) at h3
    simp only [support_map, Set.mem_image] at h3
    obtain ⟨w, hw, rfl⟩ := h3
    have hc3 := (mem_support_hash hw).2.2.2
    have hlen := hH a _ hrun
    dsimp only at hc2 hc3 hlen ⊢
    omega

/-- A forger that outputs one pair of runs without a query meets the premises with `q = 0`. -/
example {n : ℕ} [NeZero n] (r : TwoRuns preset) (L : List (BLSPubkey × ByteArray × BLSSignature))
    (hL : ∀ call ∈ r.headerCalls, call ∈ L) :
    twoRunsFailProbability (⟨fun _ => pure r⟩ : TwoRunsOnlyAdversary preset n) (fun _ => L) ≤
      n * ((0 + L.length + 1 : ℕ) * coCdhAdvantage Scalar g1 g2
        (reduction (F := Scalar) g2
          ((TwoRunsOnlyAdversary.withCalls (⟨fun _ => pure r⟩ : TwoRunsOnlyAdversary preset n)
            fun _ => L).toMulti.toGroup.guess Scalar g1) (0 + L.length + 1))) := by
  refine twoRunsFailProbability_le_coCdhAdvantage _ _ ?_ ?_ fun _ _ _ => le_refl _
  · intro a z hz
    simp [TwoRunsOnlyAdversary.runAt] at hz
    subst hz
    exact hL
  · intro a z hz
    simp [TwoRunsOnlyAdversary.runAt] at hz
    subst hz
    exact le_refl _

end EthLib.Consensus.DirectSafety
