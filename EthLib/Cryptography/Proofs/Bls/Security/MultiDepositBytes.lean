module

public import EthLib.Cryptography.Proofs.Bls.Security.MultiDeposit
public import EthLib.Cryptography.Proofs.Bls.Security.PopRefinement
import EthLib.Base.Proofs.Forall2

/-!
# Proofs: EthLib's BLS aggregates registered by deposits on bytes, against several honest keys

This carries the multi-key deposit-signature aggregate bound to the bytes that EthLib reads.

The forger wins when an honest key appears unsigned in an accepted fast aggregate.

Every key in the aggregate must also carry an accepted deposit signature on its `(key, extra)` hash.

That hash is the tagged deposit oracle of the group game, not the hash of a deposit signing root.
-/

@[expose] public section

namespace EthLib.Cryptography.Bls.Security.Deposit

open OracleComp OracleSpec ENNReal
open EthLib.Cryptography.Bls EthLib.Cryptography.Bls.Signatures

open scoped Classical

variable {n : ℕ} {D : Type}

/-- The oracles of the multi-key deposit group game over the multiples of the generators. -/
abbrev MultiGroupSpec (n : ℕ) (D : Type) := MultiSpec n ByteArray G1Sub D G2Sub

/-- The oracles of the multi-key deposit byte game. -/
abbrev MultiByteSpec (n : ℕ) (D : Type) := MultiSpec n ByteArray ByteArray D ByteArray

/-- A byte forger against `n` honest keys in the deposit-signature aggregate game.

It sees compressed keys, hashes and signatures.

It returns deposit triples, a message and an aggregate signature. -/
abbrev MultiByteAdversary (n : ℕ) (D : Type) :=
  MultiAdversary n ByteArray ByteArray ByteArray D

/-- Answer the byte oracles through the group oracles.

Coins, message hashes and signing pass through with encoded `G2` answers.

A decodable deposit key uses the group oracle, and other pairs get fresh cached multiples of `g2`.
-/
noncomputable def multiEncodingImpl (n : ℕ) (D : Type) [DecidableEq D] :
    QueryImpl (MultiByteSpec n D)
      (StateT (List ((ByteArray × D) × Scalar)) (OracleComp (MultiGroupSpec n D))) where
  toFun
    | .inl k => liftM (query (spec := MultiGroupSpec n D) (.inl k) :
        OracleComp (MultiGroupSpec n D) (Fin (k + 1)))
    | .inr (.inl (.inl m)) => liftM (G2Sub.encode <$>
        (query (spec := MultiGroupSpec n D) (.inr (.inl (.inl m))) :
          OracleComp (MultiGroupSpec n D) G2Sub))
    | .inr (.inl (.inr p)) => fun cache =>
      match decodeKey p.1 with
      -- Key bytes that decode to a multiple of `g1` get the game's deposit hash of that element.
      --
      -- Distinct such bytes decode to distinct elements, so this is a random oracle on them.
      | some P => (fun σ => (G2Sub.encode σ, cache)) <$>
          (query (spec := MultiGroupSpec n D) (.inr (.inl (.inr (P, p.2)))) :
            OracleComp (MultiGroupSpec n D) G2Sub)
      -- Other pairs get their own lazily drawn uniform answers, from the coins of the game.
      | none =>
        match cache.lookup p with
        | some t => pure (G2Sub.encode (t • g2), cache)
        | none =>
          (fun t => (G2Sub.encode (t • g2), cache ++ [(p, t)])) <$>
            (liftM ($ᵗ Scalar : ProbComp Scalar) : OracleComp (MultiGroupSpec n D) Scalar)
    | .inr (.inr r) => liftM (G2Sub.encode <$>
        (query (spec := MultiGroupSpec n D) (.inr (.inr r)) :
          OracleComp (MultiGroupSpec n D) G2Sub))

variable [DecidableEq D]

/-- Run a byte forger with any output on the encoded honest keys through the encoded oracles. -/
noncomputable def multiEncodedMain {α : Type}
    (main : (Fin n → ByteArray) → OracleComp (MultiByteSpec n D) α)
    (pks : Fin n → G1Sub) : OracleComp (MultiGroupSpec n D) α :=
  (simulateQ (multiEncodingImpl n D) (main fun j => G1Sub.encode (pks j))).run' []

/-- Run a byte forger on the encoded honest keys through the encoded oracles. -/
noncomputable def multiByteMain (adversary : MultiByteAdversary n D) (pks : Fin n → G1Sub) :
    OracleComp (MultiGroupSpec n D) (List (ByteArray × D × ByteArray) × ByteArray × ByteArray) :=
  multiEncodedMain adversary.main pks

/-- Decode the keys and deposit signatures of a forgery, keeping each extra payload `d`.

If any key fails to decode, it returns no keys, so the group forgery loses. -/
noncomputable def decodeDepositKeys (keys : List (ByteArray × D × ByteArray)) :
    List (G1Sub × D × G2Sub) :=
  (keys.mapM fun k => (decodeKey k.1).map fun x => (x, k.2.1, (decodeSignature k.2.2).getD 0)).getD
    []

/-- The run of the byte game for secret scalars `a`, for a forger with any output read by `read`.

After the forger's run, verification hashes each decoded deposit pair and then the message. -/
noncomputable def multiRunAt {α : Type}
    (main : (Fin n → ByteArray) → OracleComp (MultiByteSpec n D) α)
    (read : α → List (ByteArray × D × ByteArray) × ByteArray × ByteArray) (a : Fin n → Scalar) :
    ProbComp ((α × G2Sub × List G2Sub) × MultiState n Scalar G1Sub D ByteArray) :=
  let pks := fun j => a j • g1
  (simulateQ (multiImpl g2 a pks) (do
    let out ← multiEncodedMain main pks
    let hs ← depQueries (decodeDepositKeys (read out).1)
    let h ← query (spec := MultiGroupSpec n D) (.inr (.inl (.inl (read out).2.1)))
    return (out, h, hs))).run MultiState.init

/-- The group forger decodes the byte output.

A signature that fails to decode becomes zero, which can only add wins. -/
noncomputable def MultiByteAdversary.toGroup (adversary : MultiByteAdversary n D) :
    MultiAdversary n G1Sub G2Sub ByteArray D where
  main pks := (fun out => (decodeDepositKeys out.1, out.2.1, (decodeSignature out.2.2).getD 0)) <$>
    multiByteMain adversary pks

/-- Whether a byte forgery wins against `n` honest keys, given the verification hashes.

Some honest key's encoding is among the keys and never signed the message.

Every deposit signature passes byte verification, and the aggregate passes fast aggregate check. -/
noncomputable def multiByteWins (pks : Fin n → G1Sub) (signed : List (Fin n × ByteArray))
    (out : List (ByteArray × D × ByteArray) × ByteArray × ByteArray)
    (h : G2Sub) (hs : List G2Sub) : Bool :=
  let (keys, m, sig) := out
  (List.finRange n).any (fun j =>
      decide (G1Sub.encode (pks j) ∈ keys.map (·.1)) && decide ((j, m) ∉ signed)) &&
    decide (hs.length = keys.length) &&
    (keys.zip hs).all (fun (k, h') => byteVerify k.1 k.2.2 h') &&
    byteFastAggregateVerify (keys.map (·.1)).toArray sig h

/-- The multi-key byte game for secret scalars `a`. -/
noncomputable def multiByteExperimentAt (adversary : MultiByteAdversary n D)
    (a : Fin n → Scalar) : ProbComp (Bool × MultiState n Scalar G1Sub D ByteArray) :=
  (fun z => (multiByteWins (fun j => a j • g1) z.2.msg.signed z.1.1 z.1.2.1 z.1.2.2, z.2)) <$>
    multiRunAt adversary.main id a

/-- The multi-key byte game draws all `n` secret scalars uniformly, zero included. -/
noncomputable def multiByteExperiment (adversary : MultiByteAdversary n D) :
    ProbComp (Bool × MultiState n Scalar G1Sub D ByteArray) := do
  let a ← $ᵗ (Fin n → Scalar)
  multiByteExperimentAt adversary a

/-- The probability that a byte forger wins against `n` honest keys. -/
noncomputable def multiByteForgeAdvantage (adversary : MultiByteAdversary n D) : ℝ≥0∞ :=
  Pr{let z ← multiByteExperiment adversary}[z.1 = true]

/-- Every run of the byte game makes at most `q` non-deposit hashes and `qD` deposit hashes.

The deposit count leaves out pairs whose key bytes do not decode to a multiple of `g1`. -/
def MultiByteHashCallBound (adversary : MultiByteAdversary n D) (q qD : ℕ) : Prop :=
  ∀ z ∈ support (multiByteExperiment adversary), z.2.msg.calls ≤ q ∧ z.2.dep.calls ≤ qD

/-! ## From bytes to the group game -/

omit [DecidableEq D] in
/-- A winning byte forgery decodes to a winning group forgery on the same hashes. -/
theorem multiWins_of_multiByteWins {pks : Fin n → G1Sub} {signed : List (Fin n × ByteArray)}
    {out : List (ByteArray × D × ByteArray) × ByteArray × ByteArray}
    {h : G2Sub} {hs : List G2Sub} (hw : multiByteWins pks signed out h hs = true) :
    multiWins blsScheme pks signed
      ((decodeDepositKeys out.1, out.2.1, (decodeSignature out.2.2).getD 0), h, hs) = true := by
  obtain ⟨keys, m, sig⟩ := out
  simp only [multiByteWins, Bool.and_eq_true, List.any_eq_true, List.mem_finRange, true_and,
    decide_eq_true_eq] at hw
  obtain ⟨⟨⟨⟨j, hpk, hm⟩, hlen⟩, hv⟩, hfa⟩ := hw
  obtain ⟨xs, hxs, hagg⟩ := isDh_of_byteFastAggregateVerify hfa
  rw [List.toList_toArray] at hxs
  obtain ⟨ys, hys, rfl⟩ := exists_mapM_decodeKey_map
    (fun k : ByteArray × D × ByteArray => k.1)
    (fun x k => (x, k.2.1, (decodeSignature k.2.2).getD 0))
    (fun y : G1Sub × D × G2Sub => y.1) (fun _ _ => rfl) keys xs hxs
  have hrel := List.mapM_eq_some_iff_forall₂.mp hys
  have hdec : decodeDepositKeys keys = ys := by rw [decodeDepositKeys, hys, Option.getD_some]
  simp only [multiWins, hdec, Bool.and_eq_true, List.any_eq_true, List.mem_finRange, true_and,
    decide_eq_true_eq]
  refine ⟨⟨⟨⟨j, ?_, hm⟩, hlen.trans hrel.length_eq⟩, 
    all_isDh_of_forall₂_decodeKey (fun k : ByteArray × D × ByteArray => k.1)
      (fun k => k.2.2) (fun x k => (x, k.2.1, (decodeSignature k.2.2).getD 0))
      (fun y : G1Sub × D × G2Sub => y.1) (fun y => y.2.2) (fun _ _ => rfl) (fun _ _ => rfl)
      hrel hs hv⟩, hagg⟩
  obtain ⟨x, hx, hdx⟩ := Base.exists_mem_of_forall₂ (List.mapM_eq_some_iff_forall₂.mp hxs) hpk
  rw [decodeKey_encode, Option.some.injEq] at hdx
  exact hdx ▸ hx

/-- The group run is the byte run with the output decoded, before the same verification hashes. -/
private theorem multiRun_toGroup
    -- A byte forger against `n` keys, and the honest keys `pks`.
    (adversary : MultiByteAdversary n D) (pks : Fin n → G1Sub) :
    -- The run of the decoded group forger on `pks` is the following.
    multiRun adversary.toGroup pks =
      -- The keys, message and signature of the byte output are decoded, after the steps below.
      (fun z => ((decodeDepositKeys z.1.1, z.1.2.1, (decodeSignature z.1.2.2).getD 0),
        z.2.1, z.2.2)) <$>
        (do
          -- The byte forger runs on the encoded keys `pks`.
          let out ← multiByteMain adversary pks
          -- The verification hashes the deposit pair of each decoded key.
          let hs ← depQueries (decodeDepositKeys out.1)
          -- It hashes the message of the output.
          let h ← query (spec := MultiGroupSpec n D) (.inr (.inl (.inl out.2.1)))
          return (out, h, hs)) := by
  simp only [multiRun, MultiByteAdversary.toGroup, map_bind, bind_map_left, map_pure]

/-- The group game for scalars `a` is the byte run with its output decoded. -/
private theorem run_multiExperiment_toGroup (adversary : MultiByteAdversary n D)
    (a : Fin n → Scalar) :
    (simulateQ (multiImpl g2 a (fun j => a j • g1))
      (multiRun adversary.toGroup fun j => a j • g1)).run MultiState.init =
      (fun z => (((decodeDepositKeys z.1.1.1, z.1.1.2.1, (decodeSignature z.1.1.2.2).getD 0),
        z.1.2.1, z.1.2.2), z.2)) <$> multiRunAt adversary.main id a := by
  simp only [multiRun_toGroup, simulateQ_map, StateT.run_map, multiRunAt, multiByteMain, id]

/-- A byte forger wins at most as often as its decoded group forger. -/
theorem multiByteForgeAdvantage_le (adversary : MultiByteAdversary n D) :
    multiByteForgeAdvantage adversary ≤
      multiForgeAdvantage Scalar blsScheme adversary.toGroup := by
  unfold multiByteForgeAdvantage multiForgeAdvantage multiByteExperiment multiByteExperimentAt
    multiExperiment
  rw [prEvent_bind_eq_lintegral_of_discrete, prEvent_bind_eq_lintegral_of_discrete]
  apply MeasureTheory.lintegral_mono
  intro a
  dsimp only
  rw [show blsScheme.g₁ = g1 from rfl, show blsScheme.g₂ = g2 from rfl,
    run_multiExperiment_toGroup]
  simp only [bind_pure_comp, Functor.map_map]
  exact prEvent_mono _ _ _ fun z hw => multiWins_of_multiByteWins hw

/-- The byte game and the game of the decoded forger end in the same states. -/
theorem snd_map_multiByteExperiment (adversary : MultiByteAdversary n D) :
    Prod.snd <$> multiByteExperiment adversary =
      Prod.snd <$> multiExperiment (F := Scalar) blsScheme adversary.toGroup := by
  unfold multiByteExperiment multiByteExperimentAt multiExperiment
  rw [show blsScheme.g₁ = g1 from rfl, show blsScheme.g₂ = g2 from rfl]
  simp only [run_multiExperiment_toGroup, map_bind, bind_pure_comp, Functor.map_map]

/-- A byte forger has a hash-call bound exactly when its decoded forger has the same bound. -/
theorem multiByteHashCallBound_iff (adversary : MultiByteAdversary n D) (q qD : ℕ) :
    MultiByteHashCallBound adversary q qD ↔
      MultiHashCallBound Scalar blsScheme adversary.toGroup q qD :=
  Security.forall_mem_support_snd_iff (snd_map_multiByteExperiment adversary)
    fun s => s.msg.calls ≤ q ∧ s.dep.calls ≤ qD

/-! ## Forgers with any output -/

section Read

variable {α : Type}
  (main : (Fin n → ByteArray) → OracleComp (MultiByteSpec n D) α)
  (read : α → List (ByteArray × D × ByteArray) × ByteArray × ByteArray)

/-- Reading the output after the run is the run of the forger that reads its own output. -/
theorem map_multiRunAt_read (a : Fin n → Scalar) :
    (fun z => ((read z.1.1, z.1.2), z.2)) <$> multiRunAt main read a =
      multiRunAt (fun pks => read <$> main pks) id a := by
  simp only [multiRunAt, multiEncodedMain, simulateQ_bind, simulateQ_map, simulateQ_pure,
    StateT.run_bind, StateT.run_map, StateT.run_pure, StateT.run'_eq, map_bind, map_pure,
    bind_map_left, id]

/-- A game on the run that wins only when the byte game wins is won at most as often. -/
theorem prEvent_multiRunAt_le
    -- A test on the honest keys, the signed messages, the output and the verification hashes.
    (W : (Fin n → G1Sub) → List (Fin n × ByteArray) → α → G2Sub → List G2Sub → Bool)
    -- The test passes only when the byte game wins on the output that `read` reads.
    (hW : ∀ {pks signed x h hs}, W pks signed x h hs = true →
      multiByteWins pks signed (read x) h hs = true) :
    -- The chance that the test passes on a run, for uniform scalars `a` and keys `a j g1`.
    Pr{let z ← (do
        let a ← $ᵗ (Fin n → Scalar)
        (fun (z : (α × G2Sub × List G2Sub) × MultiState n Scalar G1Sub D ByteArray) =>
          (W (fun j => a j • g1) z.2.msg.signed z.1.1 z.1.2.1 z.1.2.2, z.2)) <$>
          multiRunAt main read a)}[z.1 = true] ≤
      -- That is at most the advantage of the byte forger that reads its own output.
      multiByteForgeAdvantage ⟨fun pks => read <$> main pks⟩ := by
  unfold multiByteForgeAdvantage multiByteExperiment multiByteExperimentAt
  simp only [map_bind, Functor.map_map]
  exact Security.prEvent_bind_le_of_map_eq _ (map_multiRunAt_read main read) fun _ _ hw => hW hw

/-- A game on the run ends in the same states as the byte game of the forger that reads. -/
theorem snd_map_multiRunAt
    -- A test on the honest keys, the signed messages, the output and the verification hashes.
    (W : (Fin n → G1Sub) → List (Fin n × ByteArray) → α → G2Sub → List G2Sub → Bool) :
    -- The game that runs the test, for uniform scalars `a`, ends in a distribution of states.
    Prod.snd <$> (do
        let a ← $ᵗ (Fin n → Scalar)
        (fun (z : (α × G2Sub × List G2Sub) × MultiState n Scalar G1Sub D ByteArray) =>
          (W (fun j => a j • g1) z.2.msg.signed z.1.1 z.1.2.1 z.1.2.2, z.2)) <$>
          multiRunAt main read a) =
      -- It is that of the byte game of the forger that reads its own output.
      Prod.snd <$> multiByteExperiment ⟨fun pks => read <$> main pks⟩ := by
  unfold multiByteExperiment multiByteExperimentAt
  simp only [← map_multiRunAt_read, map_bind, Functor.map_map]

end Read

/-- **BLS aggregates registered by deposits are unforgeable on bytes, in the deposit-pair model.**

Each run makes at most `q >= 1` non-deposit and `qD` deposit hash calls, with `2 * qD + 1 <= r`.

Here `r` is the group order, and the advantage is at most `n * (q * coCdh + (q + 4 * qD + 1) / r)`.

Honest scalars are uniform including 0, and each honest key signs deposits only for itself.

One random oracle hashes tagged regular messages and deposit pairs `(key bytes, extra)`. -/
theorem multiByteForgeAdvantage_le_coCdhAdvantage [NeZero n]
    (adversary : MultiByteAdversary n D) {q qD : ℕ} (hq0 : 0 < q)
    (hchar : 2 * qD + 1 ≤ Fr.modulus) (hq : MultiByteHashCallBound adversary q qD) :
    multiByteForgeAdvantage adversary ≤
      n * (q * coCdhAdvantage Scalar g1 g2
        (Pop.reduction (F := Scalar) g2 ((adversary.toGroup.guess Scalar g1).toPop Scalar) q) +
        ((q + 4 * qD + 1 : ℕ) : ℝ≥0∞) * (Fr.modulus : ℝ≥0∞)⁻¹) := by
  have hb := multiForgeAdvantage_le_coCdhAdvantage blsScheme blsScheme_sound
    G1Sub.exists_eq_smul_g1 adversary.toGroup hq0 (by rwa [ZMod.ringChar_zmod_n])
    ((multiByteHashCallBound_iff adversary q qD).mp hq)
  rw [Nat.card_zmod] at hb
  exact (multiByteForgeAdvantage_le adversary).trans hb

end EthLib.Cryptography.Bls.Security.Deposit
