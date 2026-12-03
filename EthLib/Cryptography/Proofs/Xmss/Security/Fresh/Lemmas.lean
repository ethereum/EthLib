module

public import EthLib.Cryptography.Proofs.Xmss.Security.Fresh.Potentials
public import EthLib.Cryptography.Proofs.Xmss.Security.Fresh.Layers
public import EthLib.Cryptography.Proofs.Xmss.Security.Fresh.Signer
import EthLib.Cryptography.Proofs.Xmss.Security.XmssSecurity.Code
import EthLib.Cryptography.Proofs.Xmss.Security.XmssSecurity.Proof.EncodingLemmas

/-!
# Fresh leanXMSS proof: the statements of the main line

The lemmas of the blueprint's main line, stated against the games of this directory, other than
those proved in their own modules: L5 (`G2_eq_G3`) in `Fresh/Deferral.lean`, reveal consistency,
L6a and L6 in `Fresh/Classify.lean`, and L7, L8 and its link lemma `verifierReplays_of_verified`
in `Fresh/Layers.lean`.

Proved here: L0 (`forgeAdvantage_eq_G0`, and `advPrime_isQueryBoundP` from the reused
`verify_isQueryBoundP`); L1 (`G0_false_eq_G0_true`); L3 (a)'s `parse_honestInput`; L4
(`implAt_agreeUntilBad`, `implAt_preservesInv_bad`, `G1o_le_G2`); the codeword count
`codeword_card`, the rate facts `codewordRate_ne_zero` and `codewordRate_lt_one`, and
`Slice.card_S_le_V`. The other lemmas stated here are open.
-/

@[expose] public section

open OracleComp OracleSpec ENNReal

namespace XmssSecurity.Fresh

/-! ## EthLib facts that the proof reuses

They are proved in modules of the existing proof whose builds are stale at the pin. -/

/-- The verifier makes at most 172 queries of any class (`XmssSecurity/CachedSelectionBound.lean`). -/
theorem verify_isQueryBoundP (p : OracleWorld.Domain → Prop) [DecidablePred p]
    (publicKey : PublicKey) (leafIndex : LeafIndex) (message : Message) (signature : Signature) :
    IsQueryBoundP (Concrete.scheme.verify publicKey leafIndex message signature) p 172 := by
  sorry

/-- One top search queries each input at most once (prototype `fresh-coupling/TopTrials.lean`). -/
theorem topSignFrom_queryBound_one (parameter : PublicParameter) (key : TopIndex)
    (root : Digest) (base : Randomness) (target : HashInput) :
    (Concrete.topSignFrom parameter key root base signingAttemptLimit 0 :
      OracleComp HashSpec (Option (Randomness × Encoding))).IsQueryBoundP (· = target) 1 := by
  sorry

variable (A : Adversary)

/-! ## L0: one handler, verification folded into the adversary -/

/-- The logged signer's run: the signature, and its log entry. -/
theorem signingOracle_run (sk : SecretKey) (req : SignRequest) :
    (signingOracle Concrete.scheme sk req).run =
          (fun σ => (σ, [⟨req, σ⟩])) <$>
            Concrete.precomputedCappedSign sk req.leafIndex req.message := by
  rw [signingOracle, QueryImpl.withLogging_apply, WriterT.run_bind', WriterT.liftM_def',
    WriterT.run_mk, bind_map_left, map_eq_bind_pure_comp]
  refine bind_congr fun σ => ?_
  dsimp only
  simp [WriterT.run_tell]


/-- `G0`'s signing step without the repeat check: snapshot, sign under the random oracle, log. -/
theorem impl0_false_sign_run (sk : SecretKey) (req : SignRequest) (s : G0State) :
    (impl0 sk false (.inr req)).run s =
      (simulateQ XmssSecurity.romImpl
        (Concrete.precomputedCappedSign sk req.leafIndex req.message)).run s.cache >>= fun p =>
        pure (p.1, ⟨p.2, s.log ++ [⟨req, p.1⟩],
          if (s.snap req.leafIndex).isSome then s.snap
          else Function.update s.snap req.leafIndex
            (some (sliceOf sk.parameter req.leafIndex s.cache))⟩) := by
  unfold impl0
  dsimp only
  rw [StateT.run_mk]
  simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]

/-- The existing game's logged run of the adversary, then any continuation on its output, log and
cache, is `G0`'s single-handler run without the repeat check, then the same continuation. -/
theorem gameRun_eq (sk : SecretKey) {α β : Type} (oa : OracleComp (OracleWorld + SigningSpec) α) :
    ∀ (c : QueryCache HashSpec) (l : QueryLog SigningSpec) (sn : LeafIndex → Option Slice)
      (K : α → QueryLog SigningSpec → QueryCache HashSpec → ProbComp β),
    ((simulateQ XmssSecurity.romImpl ((simulateQ (forwardOracles +
        signingOracle Concrete.scheme sk) oa).run)).run c >>= fun z => K z.1.1 (l ++ z.1.2) z.2) =
      ((simulateQ (impl0 sk false) oa).run ⟨c, l, sn⟩ >>= fun z => K z.1 z.2.log z.2.cache) := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro c l sn K
    simp only [simulateQ_pure, WriterT.run_pure', StateT.run_pure, pure_bind, List.empty_eq,
      List.append_nil]
  | query_bind t k ih =>
    intro c l sn K
    rw [simulateQ_bind, simulateQ_spec_query, WriterT.run_bind', simulateQ_bind, StateT.run_bind,
      bind_assoc, simulateQ_bind, simulateQ_spec_query, StateT.run_bind, bind_assoc]
    rcases t with t | req
    · rw [QueryImpl.add_apply_inl]
      have hl : (forwardOracles t).run = (·, ∅) <$> (liftM (OracleWorld.query t) :
          OracleComp OracleWorld _) := rfl
      rw [hl, simulateQ_map, simulateQ_spec_query, StateT.run_map, bind_map_left]
      simp only [impl0, StateT.run_mk, bind_assoc, pure_bind, simulateQ_map, StateT.run_map,
        bind_map_left, Prod.map_fst, Prod.map_snd, id_eq, List.empty_eq, List.nil_append]
      refine bind_congr fun p => ?_
      exact ih p.1 p.2 l sn K
    · rw [QueryImpl.add_apply_inr, signingOracle_run, simulateQ_map, StateT.run_map,
        bind_map_left]
      rw [impl0_false_sign_run, bind_assoc]
      refine bind_congr fun p => ?_
      rw [pure_bind, simulateQ_map, StateT.run_map, bind_map_left]
      dsimp only
      refine Eq.trans ?_ (ih p.1 p.2 (l ++ [⟨req, p.1⟩]) _ K)
      simp only [Prod.map_fst, Prod.map_snd, id_eq, List.append_assoc]

/-- A hash program lifted twice into `A'`'s oracle runs under `G0`'s handler as the random oracle
runs it on the state's cache. -/
theorem simulateQ_impl0_liftComp' (sk : SecretKey) (rc : Bool) {α : Type}
    (oa : OracleComp HashSpec α) (s : G0State) :
    (simulateQ (impl0 sk rc)
        (liftComp (liftComp oa OracleWorld) (OracleWorld + SigningSpec))).run s =
      (fun z => (z.1, { s with cache := z.2 })) <$> (simulateQ randomOracle oa).run s.cache := by
  induction oa using OracleComp.inductionOn generalizing s with
  | pure a => simp
  | query_bind x k ih =>
    rw [liftComp_bind, liftComp_bind, simulateQ_bind, simulateQ_bind]
    have hq : simulateQ (impl0 sk rc)
        ((liftComp (liftM (HashSpec.query x) : OracleComp HashSpec _) OracleWorld).liftComp
        (OracleWorld + SigningSpec)) = impl0 sk rc (.inl (.inr x)) := by
      change simulateQ _ (liftM ((OracleWorld + SigningSpec).query (.inl (.inr x)))) = _
      exact simulateQ_spec_query _ _
    rw [StateT.run_bind, hq, simulateQ_spec_query, StateT.run_bind, map_bind]
    simp only [impl0, StateT.run_mk, bind_assoc, pure_bind, ih]
    rfl

/-- `simulateQ_impl0_liftComp'` for the lift that `advPrime` uses. -/
theorem simulateQ_impl0_liftM (sk : SecretKey) (rc : Bool) {α : Type}
    (oa : OracleComp HashSpec α) (s : G0State) :
    (simulateQ (impl0 sk rc)
        (liftComp (liftM oa : OracleComp OracleWorld α) (OracleWorld + SigningSpec))).run s =
      (fun z => (z.1, { s with cache := z.2 })) <$> (simulateQ randomOracle oa).run s.cache := by
  rw [← liftComp_eq_liftM]
  exact simulateQ_impl0_liftComp' sk rc oa s

/-- The existing game's run from the empty cache is `G0` without the repeat check. -/
theorem gameCore_run'_eq_G0 :
    (simulateQ XmssSecurity.romImpl (gameCore Concrete.scheme A)).run' ∅ = G0 false A := by
  unfold gameCore G0 Seeded.gameRest
  rw [simulateQ_bind, StateT.run'_eq, StateT.run_bind, map_bind]
  refine bind_congr fun x => ?_
  obtain ⟨⟨pk, sk⟩, c⟩ := x
  dsimp only
  rw [simulateQ_bind, StateT.run_bind, map_bind]
  have hW := gameRun_eq sk (A.main pk) c [] (fun _ => none) fun f w c' =>
    (fun x => x.1) <$> (simulateQ XmssSecurity.romImpl (do
      let verified ← Concrete.scheme.verify pk f.leafIndex f.message f.signature
      pure (decide (SigningTranscript.Valid w ∧ ¬SigningTranscript.Contains w f) &&
        verified))).run c'
  simp only [List.nil_append] at hW
  refine hW.trans ?_
  unfold advPrime
  rw [simulateQ_bind, StateT.run_bind, bind_assoc]
  refine bind_congr fun z => ?_
  have hv : Concrete.scheme.verify pk z.1.leafIndex z.1.message z.1.signature =
      (liftM (Concrete.verify (m := OracleComp HashSpec) pk z.1.leafIndex z.1.message
        z.1.signature) : OracleComp OracleWorld Bool) := rfl
  rw [hv, simulateQ_bind, StateT.run_bind, lift_hash_romImpl, map_bind]
  conv_rhs => rw [simulateQ_bind, StateT.run_bind, bind_assoc, simulateQ_impl0_liftM, bind_map_left]
  refine bind_congr fun y => ?_
  simp [winOf]

/-- A bound on the hash queries of a world program bounds the adversary-hash queries of its lift
into `A'`'s oracle. -/
theorem isQueryBoundP_liftComp_world {α : Type} (oa : OracleComp OracleWorld α) {n : Nat}
    (h : IsQueryBoundP oa (fun t => IsAdvHash (.inl t)) n) :
    IsQueryBoundP (liftComp oa (OracleWorld + SigningSpec)) IsAdvHash n := by
  induction oa using OracleComp.inductionOn generalizing n with
  | pure a => simp
  | query_bind t k ih =>
    rw [isQueryBoundP_query_bind_iff] at h
    rw [liftComp_bind]
    rcases t with i | x
    · change IsQueryBoundP (liftM ((OracleWorld + SigningSpec).query (.inl (.inl i))) >>= fun u =>
        liftComp (k u) (OracleWorld + SigningSpec)) IsAdvHash n
      rw [isQueryBoundP_query_bind_iff]
      exact ⟨h.1, fun u => ih u (h.2 u)⟩
    · change IsQueryBoundP (liftM ((OracleWorld + SigningSpec).query (.inl (.inr x))) >>= fun u =>
        liftComp (k u) (OracleWorld + SigningSpec)) IsAdvHash n
      rw [isQueryBoundP_query_bind_iff]
      exact ⟨h.1, fun u => ih u (h.2 u)⟩


/-- L0: the forgery advantage is the win of `G0` without the repeat check. -/
theorem forgeAdvantage_eq_G0 :
    forgeAdvantage Concrete.scheme A = Pr{let b ← G0 false A}[b = true] := by
  rw [forgeAdvantage, gameCore_run'_eq_G0]

/-- L0: `A'` makes at most `q + 172` hash queries. -/
theorem advPrime_isQueryBoundP (q : Nat)
    (hadv : ∀ pk, IsQueryBoundP (A.main pk) IsAdvHash q) (pk : PublicKey) :
    IsQueryBoundP (advPrime A pk) IsAdvHash (q + 172) := by
  unfold advPrime
  refine isQueryBoundP_bind (hadv pk) fun f _ => ?_
  have hl := isQueryBoundP_liftComp_world _
    (verify_isQueryBoundP (fun t => IsAdvHash (.inl t)) pk f.leafIndex f.message f.signature)
  have := isQueryBoundP_bind (m := 0) hl fun v _ =>
    (by simp : IsQueryBoundP (pure (f, v) : OracleComp (OracleWorld + SigningSpec) _) IsAdvHash 0)
  rw [Nat.add_zero] at this
  exact this

/-! ## L1: repeated leaves -/

/-- Every leaf with a snapshot has been requested. -/
def SnapLogged (s : G0State) : Prop :=
  ∀ a, (s.snap a).isSome → a ∈ s.log.map fun e => e.1.leafIndex

/-- A step of `G0`'s handler, with or without the repeat check, keeps `SnapLogged` and keeps an
invalid log invalid: it changes the snapshots only at a request, which it logs. -/
theorem impl0_step (sk : SecretKey) (rc : Bool) (t : (OracleWorld + SigningSpec).Domain)
    (s : G0State) :
    ∀ z ∈ support ((impl0 sk rc t).run s), (SnapLogged s → SnapLogged z.2) ∧
      (¬SigningTranscript.Valid s.log → ¬SigningTranscript.Valid z.2.log) := by
  intro z hz
  rcases t with t | req
  · simp only [impl0, StateT.run_mk, mem_support_bind_iff, mem_support_pure_iff] at hz
    obtain ⟨_, _, rfl⟩ := hz
    exact ⟨id, id⟩
  · have hinv : ∀ (l : QueryLog SigningSpec) (sn : LeafIndex → Option Slice),
        (∀ a, (sn a).isSome → (s.snap a).isSome ∨ a = req.leafIndex) →
        (∃ e, l = s.log ++ [⟨req, e⟩]) →
        (SnapLogged s → SnapLogged ⟨z.2.cache, l, sn⟩) ∧
          (¬SigningTranscript.Valid s.log → ¬SigningTranscript.Valid l) := by
      rintro l sn hsn ⟨e, rfl⟩
      refine ⟨fun h a ha => ?_, fun h hv => h ?_⟩
      · simp only [List.map_append, List.mem_append, List.map_cons, List.map_nil,
          List.mem_singleton]
        rcases hsn a ha with ha | rfl
        · exact Or.inl (h a ha)
        · exact Or.inr rfl
      · unfold SigningTranscript.Valid at hv ⊢
        rw [List.map_append] at hv
        exact hv.sublist (List.sublist_append_left _ _)
    simp only [impl0, StateT.run_mk] at hz
    split at hz
    · simp only [mem_support_pure_iff] at hz
      subst hz
      exact hinv _ _ (fun a ha => Or.inl ha) ⟨none, rfl⟩
    · simp only [mem_support_bind_iff, mem_support_pure_iff] at hz
      obtain ⟨⟨σ, c⟩, -, rfl⟩ := hz
      refine hinv _ _ (fun a ha => ?_) ⟨σ, rfl⟩
      split at ha
      · exact Or.inl ha
      · by_cases e : a = req.leafIndex
        · exact Or.inr e
        · rw [Function.update_of_ne e] at ha
          exact Or.inl ha

/-- A signing request of `G0`'s handler appends one entry for it to the log. -/
theorem impl0_sign_log (sk : SecretKey) (rc : Bool) (req : SignRequest) (s : G0State) :
    ∀ z ∈ support ((impl0 sk rc (.inr req)).run s), ∃ e, z.2.log = s.log ++ [⟨req, e⟩] := by
  intro z hz
  simp only [impl0, StateT.run_mk] at hz
  split at hz
  · simp only [mem_support_pure_iff] at hz
    subst hz
    exact ⟨none, rfl⟩
  · simp only [mem_support_bind_iff, mem_support_pure_iff] at hz
    obtain ⟨⟨σ, c⟩, -, rfl⟩ := hz
    exact ⟨σ, rfl⟩

theorem impl0_dominated (sk : SecretKey) (rc rc' : Bool) :
    QueryImpl.DominatedUntilBad (impl0 sk rc) (impl0 sk rc') id SnapLogged
      fun s => ¬SigningTranscript.Valid s.log := by
  refine QueryImpl.DominatedUntilBad.of_evalDistEq_or_bad fun t s hs hv => ?_
  rcases t with t | req
  · left; simp [impl0]
  · by_cases hsnap : (s.snap req.leafIndex).isSome
    · right
      intro z hz hval
      obtain ⟨e, he⟩ := impl0_sign_log sk rc req s z hz
      have hmem := hs _ hsnap
      unfold SigningTranscript.Valid at hval
      rw [he, List.map_append, List.nodup_append] at hval
      exact hval.2.2 _ hmem _ (by simp) rfl
    · left
      have hn : (s.snap req.leafIndex).isSome = false := by simpa using hsnap
      simp [impl0, hn]

/-- With or without the repeat check, a win of one `G0` run bounds the other's: a win has a valid
log, and until the log turns invalid the two handlers agree. -/
theorem G0_win_le (sk : SecretKey) (pk : PublicKey) (c : QueryCache HashSpec)
    (rc rc' : Bool) :
    Pr{let z ← (simulateQ (impl0 sk rc) (advPrime A pk)).run (G0State.init c)}[
        winOf z.1 z.2.log = true] ≤
      Pr{let z ← (simulateQ (impl0 sk rc') (advPrime A pk)).run (G0State.init c)}[
        winOf z.1 z.2.log = true] := by
  have h := (impl0_dominated sk rc rc').prEvent_simulateQ_run_map_and_not_bad_le
    (fun t s hs z hz => (impl0_step sk rc t s z hz).1 hs)
    (fun t s hs z hz => (impl0_step sk rc t s z hz).2 hs) (advPrime A pk) (G0State.init c)
    (fun a ha => by simp [G0State.init] at ha) fun z => winOf z.1 z.2.log = true
  refine le_trans (le_of_eq (prEvent_congr _ _ _ fun z => ⟨fun hw => ⟨hw, ?_⟩, And.left⟩)) h
  simp only [winOf, Bool.and_eq_true, decide_eq_true_eq] at hw
  exact not_not.mpr hw.1.1

/-- L1: logging a repeated leaf with `none`, without signing, keeps the win. -/
theorem G0_false_eq_G0_true :
    Pr{let b ← G0 false A}[b = true] = Pr{let b ← G0 true A}[b = true] := by
  unfold G0
  rw [prEvent_bind_eq_tsum, prEvent_bind_eq_tsum]
  refine tsum_congr fun x => congrArg _ ?_
  obtain ⟨⟨pk, sk⟩, c⟩ := x
  simp only [prEvent_norm]
  exact le_antisymm (G0_win_le A sk pk c false true) (G0_win_le A sk pk c true false)

/-! ## L3: keygen is the eager honest table -/

/-- The relabelling of keygen's byte inputs to positions. -/
noncomputable def relabel (κ : Coins) : QueryImpl HashSpec (OracleComp (Pos →ₒ HashOutput)) :=
  fun x => liftM ((Pos →ₒ HashOutput).query (posOf κ x))

/-- The answers of keygen under a table of answers, through the relabelling. -/
noncomputable def eagerAnswer (κ : Coins) (T : Pos → HashOutput) : QueryImpl HashSpec Id :=
  fun x => T (posOf κ x)

/-- L3 (a): the honest input of a position lies in its slot. -/
theorem parse_honestInput (g : Table) (pos : Pos) :
    (parse (readParameter (M := Id) g) (honestInput (M := Id) g pos)).map Prod.fst =
      some pos.slot := by
  obtain ⟨p, hp⟩ := honestInput_slot g pos
  have : (honestInput (M := Id) g pos) = Id.run (honestInput (M := Id) g pos) := rfl
  rw [this, hp]
  show (parse (g (.inr .parameter)) _).map Prod.fst = _
  rw [parse_tweakable]
  rfl

/-- L3 (a): the trial inputs of one top search are distinct. -/
theorem trialInput_injective (g : Table) (b : TopIndex) :
    Function.Injective fun c : Fin signingAttemptLimit =>
      honestInput (M := Id) g (.off (.trial b c)) := by
  sorry

/-- L3 (b): logged keygen queries each byte input at most once. -/
theorem keygen_freshKeyQueries (κ : Coins) :
    FreshKeyQueries some Set.univ (keygenProgram κ).withQueryLog := by
  sorry

/-- L3 (c): the relabelled keygen queries each position at most once. -/
theorem relabel_freshKeyQueries (κ : Coins) :
    FreshKeyQueries some Set.univ (simulateQ (relabel κ) (keygenProgram κ).withQueryLog) := by
  sorry

/-- L3 (c): on fresh keys the relabelling keeps the law of keygen's output and log. -/
theorem keygen_run_eq_relabel (κ : Coins) :
    ∀ y, Pr{let u ← (simulateQ randomOracle (keygenProgram κ).withQueryLog).run' ∅}[u = y] =
      Pr{let u ← (simulateQ randomOracle
        (simulateQ (relabel κ) (keygenProgram κ).withQueryLog)).run' ∅}[u = y] := by
  sorry

/-- L3 (d): the relabelled run from the empty cache reads one eager table of answers. -/
theorem relabel_run_eq_eager (κ : Coins) :
    ∀ y, Pr{let u ← (simulateQ randomOracle
        (simulateQ (relabel κ) (keygenProgram κ).withQueryLog)).run' ∅}[u = y] =
      Pr{let u ← $ᵗ (Pos → HashOutput) >>= fun T =>
        pure (evalWithAnswerFn (eagerAnswer κ T) (keygenProgram κ).withQueryLog)}[u = y] := by
  sorry

/-- L3 (e): the replayed keygen log of a table is its keygen cache. -/
theorem hashCacheOfLog_eq_keygenCache (g : Table) :
    hashCacheOfLog (runLog (eagerAnswer g.coins g.answers) (keygenProgram g.coins)) =
      keygenCache g := by
  sorry

/-- L3 (e): keygen's output under a table is the table's root and top searches. -/
theorem keygen_output_eq (g : Table) :
    evalWithAnswerFn (eagerAnswer g.coins g.answers) (keygenProgram g.coins) =
      ((publicKeyOfRest g.rest).root, fun b => Id.run (topSigned (M := Id) g b)) := by
  sorry

/-- L3 (f): a table is its coins and its answers. -/
theorem coins_answers_bijective : Function.Bijective fun g : Table => (g.coins, g.answers) := by
  sorry

/-- L3: the logged keygen run from the empty cache is the eager honest table. -/
theorem keygen_eq_eager (κ : Coins) :
    ∀ y, Pr{let u ← (simulateQ randomOracle (keygenProgram κ).withQueryLog).run ∅}[u = y] =
      Pr{let u ← $ᵗ (Pos → HashOutput) >>= fun T =>
        pure ((evalWithAnswerFn (eagerAnswer κ T) (keygenProgram κ),
            runLog (eagerAnswer κ T) (keygenProgram κ)),
          hashCacheOfLog (runLog (eagerAnswer κ T) (keygenProgram κ)))}[u = y] := by
  sorry

/-- L3, game form: `G0'` is `G1`. -/
theorem G0_true_eq_G1 : Pr{let b ← G0 true A}[b = true] = Pr{let b ← G1 A}[b = true] := by
  sorry

/-! ## L4b, L4a, L4: the oracle form and the mask -/

/-- The answers whose digest is a codeword. -/
noncomputable def acceptedAnswers : Finset HashOutput :=
  Finset.univ.filter fun y => IsCodewordDigest (truncateHash y) = true

/-- The signer's step from one randomizer to the next, `rho -> rho + 1`. -/
def increment : Equiv.Perm Randomness where
  toFun ρ := ρ + 1
  invFun ρ := ρ - 1
  left_inv ρ := BitVec.add_sub_cancel ρ 1
  right_inv ρ := BitVec.sub_add_cancel ρ 1

/-- L4b with V4 (a): the signer's trial loop is the scan of the orbit `R0, R0 + 1, ...`. -/
theorem selectTrial_eq_scan (P : PublicParameter) (a : LeafIndex) (m : Message)
    (base : Randomness) :
    SignerPilot.selectTrial P a m base signingAttemptLimit 0 =
      liftM ((fun o => o.bind fun ry => (TargetSum.decodeDigest (truncateHash ry.2)).map (ry.1, ·)) <$>
        scanWithAnswer acceptedAnswers (fun ρ => encodingInput P a (m, ρ))
          (orbit increment signingAttemptLimit base)) := by
  sorry

/-- L4a: `G1` and its oracle form `G1o` have the same win. -/
theorem G1_eq_G1o : Pr{let b ← G1 A}[b = true] = Pr{let b ← G1o A}[b = true] := by
  sorry

/-- A hash step keeps `bad` once set. -/
theorem hashStep_bad (test mask : Bool) (x : HashInput) (s : RunState) (hs : s.bad = true) :
    ∀ z ∈ support ((hashStep test mask x).run s), z.2.bad = true := by
  intro z hz
  simp only [hashStep, StateT.run, StateT.mk, mem_support_bind_iff] at hz
  obtain ⟨P, -, hz⟩ := hz
  rcases hc : s.cache x with _ | u <;>
    rcases hp : Option.filter (fun hv => s.hidden hv.1) (chainSlot P x) with _ | ⟨h, v⟩ <;>
    cases test <;> cases mask <;>
    simp [hc, hp] at hz <;>
    first
    | (obtain ⟨_, _, rfl⟩ := hz; simp [hs])
    | (obtain ⟨_, _, hz⟩ := hz; split at hz <;> simp at hz <;>
        first | (subst hz; simp [hs]) | (obtain ⟨_, _, rfl⟩ := hz; simp [hs]))
    | (obtain ⟨_, _, _, _, rfl⟩ := hz; simp [hs])
    | (obtain ⟨_, _, o, _, hz⟩ := hz; cases o <;> simp at hz <;>
        first | (subst hz; simp [hs]) | (obtain ⟨_, _, rfl⟩ := hz; simp [hs]))

/-- L4: at every table the masked handler agrees with `G1o`'s until `bad`. -/
theorem implAt_agreeUntilBad (g : Table) :
    QueryImpl.AgreeUntilBad (implAt false g) (implAt true g) fun s => s.bad = true := by
  refine QueryImpl.AgreeUntilBad.of_run_eq_or_bad fun t s hs => ?_
  rcases t with (n | x) | req
  · exact Or.inl rfl
  · change simulateQ (tableAnswer g) ((hashStep true false x).run s) =
        simulateQ (tableAnswer g) ((hashStep true true x).run s) ∨
      ((∀ z ∈ support (simulateQ (tableAnswer g) ((hashStep true false x).run s)), z.2.bad = true) ∧
        ∀ z ∈ support (simulateQ (tableAnswer g) ((hashStep true true x).run s)), z.2.bad = true)
    have hk' : ∀ s' : RunState,
        simulateQ (tableAnswer g) (simulateQ (qread s') (keygenAnswer tabQuery x)) =
          pure (keygenCache g x) := fun s' => by
      rw [simulateQ_tableAnswer_qread_prog]
      exact simulateQ_keygenAnswer_pure g _ (fun _ => rfl) x
    simp only [hashStep, StateT.run, StateT.mk, simulateQ_bind]
    erw [simulateQ_tableAnswer_qread, pure_bind, pure_bind]
    rcases hc : s.cache x with _ | u <;>
      rcases hp : Option.filter (fun hv => s.hidden hv.1)
        (chainSlot (g (Sum.inr RestCell.parameter)) x) with _ | ⟨h, v⟩
    · have hany : ((chainSlot (g (Sum.inr RestCell.parameter)) x).any
          fun hv => s.hidden hv.1) = false := by
        rcases hcs : chainSlot (g (Sum.inr RestCell.parameter)) x with _ | hv
        · rfl
        · rw [hcs] at hp
          simpa [Option.filter] using hp
      left; simp [hp, hany]
    · have hread : simulateQ (tableAnswer g) (qread s (.inl h)) =
          (pure (g (.inl h)) : ProbComp Digest) := simulateQ_tableAnswer_qread g s (.inl h)
      obtain ⟨hcs, hh⟩ := Option.filter_eq_some_iff.mp hp
      have hany : ((chainSlot (g (Sum.inr RestCell.parameter)) x).any
          fun hv => s.hidden hv.1) = true := by
        rw [hcs]; exact hh
      have hsb : s.bad = false := by simpa using hs
      by_cases hv : g (.inl h) = v
      · -- The payload is the hidden value: both steps set `bad`.
        right
        constructor <;> intro z hz <;>
          simp [hp, hany, hread, hv, hk', simulateQ_tableAnswer_sampleIn] at hz
        · rcases hkx : keygenCache g x with _ | w <;>
            simp [hkx, simulateQ_tableAnswer_sampleIn] at hz
          · obtain ⟨y, -, rfl⟩ := hz; rfl
          · subst hz; rfl
        · obtain ⟨y, rfl⟩ := hz; rfl
      · -- Otherwise the input is not keygen's, so both steps draw fresh.
        have hkx : keygenCache g x = none := by
          rcases hkx : keygenCache g x with _ | w
          · rfl
          · exact (hv (keygenAnswer_chainSlot (g := g) (x := x) (u := w) hkx hcs).symm).elim
        left
        simp [hp, hany, hread, hv, hk', hkx, simulateQ_tableAnswer_sampleIn]
    · left; simp [hp]
    · left; simp [hp]
  · exact Or.inl rfl

/-- L4: both handlers keep `bad` once set. -/
theorem implAt_preservesInv_bad (mask : Bool) (g : Table) :
    QueryImpl.PreservesInv (implAt mask g) fun s => s.bad = true := by
  intro t s hs z hz
  change z ∈ support (simulateQ (tableAnswer g) ((implO true mask t).run s)) at hz
  rcases t with (n | x) | req
  · simp [implO] at hz
    obtain ⟨_, _, rfl⟩ := hz
    exact hs
  · exact hashStep_bad true mask x s hs z (support_simulateQ_subset _ _ hz)
  · obtain ⟨hb, -⟩ := signStep_support g (tableAnswer g) (tableAnswer_rest g) req s z hz
    exact hb.trans hs

/-- L4: the win of `G1o` is at most a clean win of `G2` plus `bad`. -/
theorem G1o_le_G2 :
    Pr{let b ← G1o A}[b = true] ≤
      Pr{let z ← G2 A}[Run.win z.2 ∧ ¬Run.bad z.2] + Pr{let z ← G2 A}[Run.bad z.2] := by
  refine prEvent_bind_le_add_of_forall_le _ _ _ _ _ _ _ fun g => ?_
  set oa := advPrime A (publicKeyOfRest g.rest)
  have hag := implAt_agreeUntilBad g
  have h1 := implAt_preservesInv_bad false g
  have h2 := implAt_preservesInv_bad true g
  -- `run2` read on its run state is the run of `implAt true g`.
  have hproj : ∀ P : (Forgery × Bool) × RunState → Prop,
      Pr{let z ← run2 A g >>= fun z => pure (g, z)}[P (z.2.1, z.2.2.1)] =
        Pr{let z ← (simulateQ (implAt true g) oa).run RunState.init}[P z] := by
    intro P
    rw [← extendState_run_proj_eq (implAt true g) (ghostUpdate g) oa RunState.init Ghost.init]
    simp only [run2, impl2, prEvent_norm]
    rfl
  have hwin := hproj fun z => winOf z.1 z.2.log = true ∧ ¬z.2.bad = true
  have hbad := hproj fun z => z.2.bad = true
  simp only at hwin hbad
  calc Pr{let b ← (simulateQ (implAt false g) oa).run RunState.init >>= fun z =>
          pure (winOf z.1 z.2.log)}[b = true]
      = Pr{let z ← (simulateQ (implAt false g) oa).run RunState.init}[
          winOf z.1 z.2.log = true] := by
        simp only [prEvent_norm]
    _ ≤ Pr{let z ← (simulateQ (implAt false g) oa).run RunState.init}[
          winOf z.1 z.2.log = true ∧ ¬z.2.bad = true] +
        Pr{let z ← (simulateQ (implAt false g) oa).run RunState.init}[z.2.bad = true] := by
        refine (prEvent_mono_of_support _ _ _ fun z _ h => ?_).trans (prEvent_or_le _ _ _)
        by_cases hb : z.2.bad = true
        · exact Or.inr hb
        · exact Or.inl ⟨h, hb⟩
    _ = Pr{let z ← (simulateQ (implAt true g) oa).run RunState.init}[
          winOf z.1 z.2.log = true ∧ ¬z.2.bad = true] +
        Pr{let z ← (simulateQ (implAt true g) oa).run RunState.init}[z.2.bad = true] := by
        rw [hag.prEvent_simulateQ_run_and_not_bad_eq h1 h2 oa RunState.init
            fun z => winOf z.1 z.2.log = true,
          hag.prEvent_simulateQ_run_bad_eq h1 h2 oa RunState.init]
    _ = _ := by rw [← hwin, ← hbad]; rfl

/-! ## L5: deferring the hidden values -/

/-- L5, first step: a uniform table is a uniform hidden part and a uniform remaining part. -/
theorem evalDist_table_eq_join :
    ∀ g, Pr{let u ← $ᵗ Table}[u = g] = Pr{let u ← do
      let gH ← $ᵗ HidTable
      let gR ← $ᵗ RestTable
      pure (joinTable gH gR)}[u = g] := by
  sorry

/-! ## L10, L11: probes and hits -/

/-- L10: `bad` costs one `1/N` per probe. -/
theorem prEvent_bad_le :
    Pr{let z ← G2 A}[Run.bad z.2] ≤
      expect (G2 A) (fun z => (z.2.2.1.probes : ℝ≥0∞)) / digestCount := by
  sorry

/-- L11: `Hit` costs one `1/N` per cold target query. -/
theorem prEvent_hit_le :
    Pr{let z ← G2 A}[Run.hit z.2] ≤
      expect (G2 A) (fun z => (z.2.2.2.targetQueries : ℝ≥0∞)) / digestCount := by
  sorry

/-! ## L12 to L15: selection partners -/

/-- L12: `Sel_a` costs the partnered weight and the stopped fresh rate. -/
theorem prEvent_sel_le (a : LeafIndex) :
    Pr{let z ← G2 A}[Run.sel z.2 a] ≤
      expect (G2 A) (fun z => (Outcome.slice z a).Phi) / digestCount +
        expect (G2 A) (fun z => ((Outcome.slice z a).S.card : ℝ≥0∞)) /
          (codewordRate * digestCount) := by
  sorry

/-- L13: the compensated potential bounds the expected partnered weight. -/
theorem expect_Phi_le (a : LeafIndex) :
    digestCount * expect (G2 A) (fun z => (Outcome.slice z a).Phi) ≤
      expect (G2 A) (fun z => ((Outcome.slice z a).V : ℝ≥0∞) * (Outcome.slice z a).H) /
        codewordRate := by
  sorry

/-- L14: the selection mass of a slice. -/
theorem Slice.H_le (sl : Slice) :
    sl.H ≤ sl.n + sl.V * (1 - codewordRate) / codewordRate := by
  sorry

/-- A digest is its two-bit digits and its top bits. -/
private theorem card_digest_eq_card_encodingView :
    Fintype.card Digest = Fintype.card TargetSum.EncodingView := by
  simp [TargetSum.EncodingView]
  norm_num [TargetSum.zeroBits, digestBits, chainLength, winternitzBits, numChains]

private theorem digestView_surjective : Function.Surjective TargetSum.digestView :=
  ((Fintype.bijective_iff_injective_and_card _).2
    ⟨TargetSum.digestView_injective, card_digest_eq_card_encodingView⟩).2

private theorem isCodewordDigest_iff (d : Digest) : IsCodewordDigest d = true ↔
    ∃ x, TargetSum.digestView d = (x, 0) ∧ TargetSum.Valid x := by
  simp only [IsCodewordDigest, Option.isSome_iff_exists, TargetSum.decodeDigest_eq_some_iff]

/-- The codeword digests and the words of the code, through the digits. -/
private noncomputable def codewordEquiv :
    {d : Digest // IsCodewordDigest d = true} ≃ {x : Encoding // TargetSum.sum x = targetSum} :=
  Equiv.ofBijective
    (fun p => ⟨TargetSum.digestEncoding p.1, by
      obtain ⟨x, hv, hx⟩ := (isCodewordDigest_iff p.1).1 p.2
      rw [show TargetSum.digestEncoding p.1 = x from congrArg Prod.fst hv]
      exact hx⟩)
    ⟨fun p q he => by
      obtain ⟨x, hv, -⟩ := (isCodewordDigest_iff p.1).1 p.2
      obtain ⟨x', hv', -⟩ := (isCodewordDigest_iff q.1).1 q.2
      have he' : TargetSum.digestEncoding p.1 = TargetSum.digestEncoding q.1 :=
        congrArg Subtype.val he
      apply Subtype.ext
      apply TargetSum.digestView_injective
      rw [hv, hv']
      have he1 : TargetSum.digestEncoding p.1 = x := congrArg Prod.fst hv
      have he2 : TargetSum.digestEncoding q.1 = x' := congrArg Prod.fst hv'
      rw [← he1, ← he2, he'],
    fun w => by
      obtain ⟨d, hd⟩ := digestView_surjective (w.1, 0)
      exact ⟨⟨d, (isCodewordDigest_iff d).2 ⟨w.1, hd, w.2⟩⟩,
        Subtype.ext (congrArg Prod.fst hd)⟩⟩

/-- The number of codewords: `|C| = 323504418562481994618807509487594`. -/
theorem codeword_card :
    (Finset.univ.filter fun d : Digest => IsCodewordDigest d = true).card =
      323504418562481994618807509487594 := by
  rw [← Fintype.card_subtype, ← TargetSum.codeCount_target, TargetSum.codeCount,
    ← Fintype.card_subtype]
  exact Fintype.card_congr codewordEquiv

/-- `0 < p`. -/
theorem codewordRate_ne_zero : codewordRate ≠ 0 := by
  rw [codewordRate, codeword_card, digestCount]
  exact (ENNReal.div_pos_iff.mpr ⟨by norm_num, ENNReal.natCast_ne_top _⟩).ne'

/-- `p < 1`. -/
theorem codewordRate_lt_one : codewordRate < 1 := by
  rw [codewordRate, codeword_card, digestCount]
  refine ENNReal.div_lt_of_lt_mul ?_
  rw [one_mul]
  exact_mod_cast (by norm_num : (323504418562481994618807509487594 : Nat) < 2 ^ 128)

/-- A slice has no more codeword digests than codeword cells. -/
theorem Slice.card_S_le_V (sl : Slice) : sl.S.card ≤ sl.V := by
  unfold Slice.S Slice.V
  refine Finset.card_biUnion_le.trans ?_
  calc ∑ u ∈ sl.codewordCells, (sl.digest u).toFinset.card
      ≤ ∑ _u ∈ sl.codewordCells, 1 :=
        Finset.sum_le_sum fun u _ => by cases sl.digest u <;> simp
    _ = sl.codewordCells.card := by simp

/-- L15: `theta' < 1` below the trivial range. -/
theorem theta_lt_one (q' : Nat) (hq : q' < 2 ^ 127) : theta q' < 1 := by
  sorry

/-- L15: Wald's identity for the codeword cells of a slice. -/
theorem expect_V_le (a : LeafIndex) :
    expect (G2 A) (fun z => ((Outcome.slice z a).V : ℝ≥0∞)) ≤
      codewordRate * expect (G2 A) (fun z => ((Outcome.slice z a).n : ℝ≥0∞)) := by
  sorry

/-- L15: the second moment bounds the compensated reserve by `theta'` per cell. -/
theorem expect_VH_le (q' : Nat) (hcap : ∀ pk, IsQueryBoundP (advPrime A pk) IsAdvHash q')
    (a : LeafIndex) :
    expect (G2 A) (fun z => ((Outcome.slice z a).V : ℝ≥0∞) * (Outcome.slice z a).H) /
        codewordRate ≤
      theta q' * digestCount * expect (G2 A) (fun z => ((Outcome.slice z a).n : ℝ≥0∞)) := by
  sorry

/-! ## L16: accounting -/

/-- L16, pathwise: each hash query of `A'` pays at most 2 units.

The proof uses the invariant-carrying weighted cap
`IsQueryBoundP.cost_le_mul_of_mem_support_run_simulateQ_of_inv` with the invariant `RevealMono`:
from an unreachable state with a selection but no snapshot a query can cost 3. -/
theorem probes_add_targetQueries_add_cells_le (q' : Nat)
    (hcap : ∀ pk, IsQueryBoundP (advPrime A pk) IsAdvHash q') :
    ∀ z ∈ support (G2 A),
      z.2.2.1.probes + z.2.2.2.targetQueries + 2 * ∑ a, (Outcome.slice z a).n ≤ 2 * q' := by
  sorry

/-- L16, in expectation: probes, cold target queries and `(1 + theta')` per cell cost `2q'/N`. -/
theorem accounting_le (q' : Nat) (hq : q' < 2 ^ 127)
    (hcap : ∀ pk, IsQueryBoundP (advPrime A pk) IsAdvHash q') :
    expect (G2 A) (fun z => (z.2.2.1.probes : ℝ≥0∞)) / digestCount +
        expect (G2 A) (fun z => (z.2.2.2.targetQueries : ℝ≥0∞)) / digestCount +
        ∑ a, (1 + theta q') * expect (G2 A) (fun z => ((Outcome.slice z a).n : ℝ≥0∞)) /
          digestCount ≤
      ((2 * q' : Nat) : ℝ≥0∞) / digestCount := by
  sorry

end XmssSecurity.Fresh
