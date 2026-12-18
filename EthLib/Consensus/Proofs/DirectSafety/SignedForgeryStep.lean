module

public import EthLib.Consensus.Proofs.DirectSafety.HeaderCalls
public import EthLib.Consensus.Proofs.DirectSafety.SignedForgery
public import EthLib.Cryptography.Proofs.Bls.Security.MultiKeyLog
import EthLib.Base.Proofs.ListFind

/-!
# Proofs: a failed header check of two runs gives a forger, with the calls' hashes counted

The check rarely accepts a header call of two runs that no honest key signed.

The game reads the hash of each message from the random oracle.

The bound needs a list that holds every header call of the runs.

Hashing each listed message and the game's final hash call give `q + H + 1` hash calls.

Source: after the one-key game of [Boneh, Lynn, Shacham](https://hovav.net/ucsd/dist/sigs.pdf), §3.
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
    return (decide ¬(hashChecks (st.tableHash g2)).VerifySoundOn
      (· ∈ r.headerCalls) (HonestSigned pks st.signed), st)

/-- The game draws the secret scalars uniformly, zero included. -/
noncomputable def twoRunsFailExperiment (adversary : TwoRunsOnlyAdversary preset n)
    (calls : TwoRuns preset → List (BLSPubkey × ByteArray × BLSSignature)) :
    ProbComp (Bool × MultiState n Scalar ByteArray) := do
  let a ← $ᵗ (Fin n → Scalar)
  twoRunsFailExperimentAt adversary calls a

/-- The probability that the single check fails the assumption on the header calls of the runs.

A message left out of the list reads the zero scalar's hash. -/
noncomputable def twoRunsFailProbability (adversary : TwoRunsOnlyAdversary preset n)
    (calls : TwoRuns preset → List (BLSPubkey × ByteArray × BLSSignature)) : ℝ≥0∞ :=
  Pr{let z ← twoRunsFailExperiment adversary calls}[z.1 = true]

/-! ## The forger that finds the failing call -/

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
noncomputable def TwoRunsOnlyAdversary.entryWins (pks : Fin n → ByteArray)
    (signed : List (Fin n × ByteArray)) (r : TwoRuns preset)
    (entry : (BLSPubkey × ByteArray × BLSSignature) × ByteArray) : Bool := by
  classical
  exact decide (({ r with call := entry.1 } : TwoRunsForgery preset).Wins pks signed
    ((decodeSignature entry.2).getD 0))

/-- The first listed call that wins with its hash and the logged requests, or the default call.
-/
noncomputable def TwoRunsOnlyAdversary.pickCall (pks : Fin n → ByteArray)
    (calls : TwoRuns preset → List (BLSPubkey × ByteArray × BLSSignature))
    (x : (TwoRuns preset × QueryLog (MultiSpec n ByteArray ByteArray)) × List ByteArray) :
    TwoRunsForgery preset :=
  { x.1.1 with
    call := ((((calls x.1.1).zip x.2).find?
      (entryWins pks (MultiSpec.signRequests x.1.2) x.1.1)).map Prod.fst).getD default }

/-- The forger that hashes the message of each listed call and outputs the first that wins. -/
noncomputable def TwoRunsOnlyAdversary.withCalls (adversary : TwoRunsOnlyAdversary preset n)
    (calls : TwoRuns preset → List (BLSPubkey × ByteArray × BLSSignature)) :
    TwoRunsAdversary preset n where
  main pks := pickCall pks calls <$> adversary.logged calls pks

/-! ## What the game records -/

/-- The hash calls of a list answer the encoded hash of each item, read from the final table. -/
private theorem mem_support_hashCalls
    -- The secret scalars, a list of calls, and a starting state of the oracle.
    (a : Fin n → Scalar)
    (l : List (BLSPubkey × ByteArray × BLSSignature)) (st : MultiState n Scalar ByteArray)
    -- A list of answers and a final state of the oracle.
    {p : List ByteArray × MultiState n Scalar ByteArray}
    -- They are an outcome of the hash calls of the list in the game, from that state.
    (hp : p ∈ support ((simulateQ (multiImpl g2 a) (simulateQ (multiEncodingImpl n)
      (hashCalls (n := n) l))).run st)) :
    -- It answers the encoded hash of the message of each call, read from the final table.
    p.1 = l.map (fun call => G2Sub.encode (p.2.tableHash g2 call.2.1)) ∧
      -- The final table holds the message of every call.
      (∀ call ∈ l, ∃ i s, lookup call.2.1 p.2.table = some (i, s)) ∧
      -- The signed list is kept.
      p.2.signed = st.signed ∧
      -- Each call adds one hash call.
      p.2.calls = st.calls + l.length := by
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
      rw [run_query_hash, multiHash_run, support_map] at hw
      obtain ⟨z, hz, rfl⟩ := hw
      obtain ⟨hl, htable, -, hcalls⟩ := mem_support_hash hz
      refine ⟨hl, ?_, rfl, hcalls⟩
      rcases htable with h | ⟨e, h⟩
      · exact ⟨[], by simp [h]⟩
      · exact ⟨[e], h⟩) l st p' hp'
  refine ⟨?_, h2, h4, h5⟩
  simp [h1, MultiState.tableHash]

/-- When a listed call wins with the table's hash, the forger's pick is a listed call that wins.
-/
private theorem TwoRunsOnlyAdversary.pickCall_wins
    -- The honest keys, the listed calls of each pair of runs, and two runs.
    {pks : Fin n → ByteArray}
    {calls : TwoRuns preset → List (BLSPubkey × ByteArray × BLSSignature)} {r : TwoRuns preset}
    -- A log of queries, and a state of the oracle.
    {log : QueryLog (MultiSpec n ByteArray ByteArray)} {st : MultiState n Scalar ByteArray}
    -- The signing requests of the log are the signed list of the state.
    (hsig : MultiSpec.signRequests log = st.signed)
    -- A call: a key, a message and a signature.
    {call : BLSPubkey × ByteArray × BLSSignature}
    -- The call is listed for the runs.
    (hmem : call ∈ calls r)
    -- That call wins at the hash of its message in the table of the state.
    (hw : ({ r with call := call } : TwoRunsForgery preset).Wins pks st.signed
      (st.tableHash g2 call.2.1)) :
    -- The pick, from the log and the encoded table hash of each listed call, is a listed call.
    (pickCall pks calls ((r, log), (calls r).map fun c =>
        G2Sub.encode (st.tableHash g2 c.2.1))).call ∈ calls r ∧
      -- The pick wins at the hash of its message in the table of the state.
      (pickCall pks calls ((r, log), (calls r).map fun c =>
        G2Sub.encode (st.tableHash g2 c.2.1))).Wins pks st.signed (st.tableHash g2
          (pickCall pks calls ((r, log), (calls r).map fun c =>
            G2Sub.encode (st.tableHash g2 c.2.1))).call.2.1) := by
  classical
  obtain ⟨e, hf, he, hwin⟩ := Base.find?_zip_map_of_mem (calls r)
    (fun c => G2Sub.encode (st.tableHash g2 c.2.1)) (entryWins pks (MultiSpec.signRequests log) r)
    (fun c => ({ r with call := c } : TwoRunsForgery preset).Wins pks st.signed
      (st.tableHash g2 c.2.1))
    (fun c _ => by
      unfold entryWins
      rw [decide_eq_true_iff, decodeSignature_encode, hsig]
      rfl) hmem hw
  simp only [pickCall, hf, Option.map_some, Option.getD_some]
  exact ⟨he, hwin⟩

/-! ## The bound -/

/-- **With the random oracle, the single check rarely accepts an unsigned header call of two runs.**

Within `q` hash calls and `H` listed calls, the bound is `n * (q + H + 1)` co-CDH advantages. -/
theorem twoRunsFailProbability_le_coCdhAdvantage [NeZero n]
    (adversary : TwoRunsOnlyAdversary preset n)
    (calls : TwoRuns preset → List (BLSPubkey × ByteArray × BLSSignature))
    -- Each output's list holds every header call of its runs, as the replay of its blocks does.
    (hcalls : ∀ a, ∀ z ∈ support (adversary.runAt a), ∀ call ∈ z.1.headerCalls, call ∈ calls z.1)
    {q H : ℕ}
    -- Each run of the forger makes at most `q` hash calls.
    (hq : TwoRunsOnlyHashCallBound adversary q)
    -- The list has at most `H` calls; each costs one hash call, and the game makes one more.
    (hH : ∀ a, ∀ z ∈ support (adversary.runAt a), (calls z.1).length ≤ H) :
    -- The chance that the single check accepts an unsigned header call is at most this bound.
    twoRunsFailProbability adversary calls ≤
      -- It is `n` times `q + H + 1` times the co-CDH advantage of the reduction.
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
    have hsig : MultiSpec.signRequests log = st2.signed := by
      rw [hsigned2, hsigned1]
      rfl
    by_cases hfail : ¬(hashChecks (st2.tableHash g2)).VerifySoundOn (· ∈ r.headerCalls)
        (HonestSigned (fun j => G1Sub.encode (a j • g1)) st2.signed)
    · obtain ⟨call, hwin⟩ := exists_wins_of_not_verifySoundOn
        ({ r with call := default } : TwoRunsForgery preset) _ _ _ hfail
      obtain ⟨hpmem, hpwin⟩ :=
        TwoRunsOnlyAdversary.pickCall_wins hsig (hcalls a _ hrun call hwin.1) hwin
      obtain ⟨i, s, hl⟩ := hin _ hpmem
      rw [run_query_hash_of_lookup_some g2 a hl, pure_bind]
      have hhash : st2.tableHash g2 (TwoRunsOnlyAdversary.pickCall
          (fun j => G1Sub.encode (a j • g1)) calls
          ((r, log), (calls r).map fun c => G2Sub.encode (st2.tableHash g2 c.2.1))).call.2.1 =
            s • g2 := by
        rw [MultiState.tableHash, scalarLookup, hl]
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
    rw [run_query_hash, multiHash_run, support_map] at h3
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
    simp only [TwoRunsOnlyAdversary.runAt, simulateQ_pure, StateT.run_pure, support_pure,
      Set.mem_singleton_iff] at hz
    subst hz
    exact hL
  · intro a z hz
    simp only [TwoRunsOnlyAdversary.runAt, simulateQ_pure, StateT.run_pure, support_pure,
      Set.mem_singleton_iff] at hz
    subst hz
    exact le_refl _

/-- The header calls of the shared, left and right runs of two runs, each listed once. -/
def TwoRuns.headerCallList (r : TwoRuns preset) : List (BLSPubkey × ByteArray × BLSSignature) :=
  r.stepList Step.headerCallList

/-- Each header call of two runs is in their list. -/
theorem TwoRuns.mem_headerCallList (r : TwoRuns preset)
    {call : BLSPubkey × ByteArray × BLSSignature} (member : call ∈ r.headerCalls) :
    call ∈ r.headerCallList :=
  r.mem_stepList _ (member.imp Run.mem_headerCallList Run.mem_headerCallList)

/-- **With the random oracle, the single check rarely accepts an unsigned header call of two runs.**
-/
theorem twoRunsFailProbability_le_coCdhAdvantage_of_blockCount_le [NeZero n]
    (adversary : TwoRunsOnlyAdversary preset n)
    {q B : ℕ}
    -- Each run of the forger makes at most `q` hash calls.
    (hq : TwoRunsOnlyHashCallBound adversary q)
    -- Assume that the shared, left and right runs of each output hold at most `B` blocks in all.
    (hB : ∀ a, ∀ z ∈ support (adversary.runAt a),
      z.1.shared.blockCount + z.1.left.blockCount + z.1.right.blockCount ≤ B) :
    -- The chance that the single check accepts an unsigned header call is at most this bound.
    twoRunsFailProbability adversary (·.headerCallList) ≤
      -- It is `n * (q + B * (2 * p) + 1)` co-CDH advantages, `p` the proposer slashing cap.
      n * ((q + B * (2 * preset.MAX_PROPOSER_SLASHINGS.toNat) + 1 : ℕ) *
        coCdhAdvantage Scalar g1 g2
          (reduction (F := Scalar) g2
            ((adversary.withCalls (·.headerCallList)).toMulti.toGroup.guess Scalar g1)
            (q + B * (2 * preset.MAX_PROPOSER_SLASHINGS.toNat) + 1))) := by
  refine twoRunsFailProbability_le_coCdhAdvantage adversary _
    (fun _ z _ _ member => z.1.mem_headerCallList member) hq (fun a z hz => ?_)
  -- The list has at most two calls for each proposer slashing that a block of the runs may hold.
  exact z.1.length_stepList_le _ Run.length_headerCallList_le (hB a z hz)

end EthLib.Consensus.DirectSafety
