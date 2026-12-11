module

public import EthLib.Cryptography.Proofs.Bls.Security.PopByteGame
public import EthLib.Cryptography.Proofs.Bls.Security.PopMulti

/-!
# Proofs: EthLib's BLS aggregates with proofs of possession against several keys, on bytes

This carries the bound of the aggregate game against `n` honest keys to the bytes that EthLib reads.

The forger wins against an honest key on the condition of the byte game for one key.

<https://datatracker.ietf.org/doc/html/draft-irtf-cfrg-bls-signature-04#section-3.3>
-/

@[expose] public section

namespace EthLib.Cryptography.Bls.Security.Pop

open OracleComp OracleSpec ENNReal
open EthLib.Cryptography.Bls EthLib.Cryptography.Bls.Signatures

open scoped Classical

variable {n : ℕ}

/-- The oracles of the group game against `n` keys over the multiples of the generators. -/
abbrev MultiGroupSpec (n : ℕ) := MultiSpec n ByteArray G1Sub G2Sub

/-- A forger on bytes against `n` keys.

It receives the encoded honest keys and proofs, and its oracles answer with bytes. -/
abbrev MultiByteAdversary (n : ℕ) := MultiAdversary n ByteArray ByteArray ByteArray

/-- The forger's oracles, answered through the group oracles, as for one key. -/
noncomputable def multiEncodingImpl (n : ℕ) :
    QueryImpl (MultiSpec n ByteArray ByteArray ByteArray)
      (StateT (List (ByteArray × Scalar)) (OracleComp (MultiGroupSpec n)))
  | .inl k => liftM (query (spec := MultiGroupSpec n) (.inl k) :
      OracleComp (MultiGroupSpec n) (Fin (k + 1)))
  | .inr (.inl (.inl m)) => liftM (G2Sub.encode <$>
      (query (spec := MultiGroupSpec n) (.inr (.inl (.inl m))) :
        OracleComp (MultiGroupSpec n) G2Sub))
  | .inr (.inl (.inr r)) => liftM (G2Sub.encode <$>
      (query (spec := MultiGroupSpec n) (.inr (.inl (.inr r))) :
        OracleComp (MultiGroupSpec n) G2Sub))
  | .inr (.inr x) => encodedKeyHash
      (fun P => (query (spec := MultiGroupSpec n) (.inr (.inr P)) :
        OracleComp (MultiGroupSpec n) G2Sub))
      (liftM ($ᵗ Scalar : ProbComp Scalar)) x

/-- Run a forger with any output on the encoded honest keys and proofs, through encoded oracles.
-/
noncomputable def multiEncodedMain {α : Type}
    (main : (Fin n → ByteArray) → (Fin n → ByteArray) →
      OracleComp (MultiSpec n ByteArray ByteArray ByteArray) α)
    (pks : Fin n → G1Sub) (proofs : Fin n → G2Sub) : OracleComp (MultiGroupSpec n) α :=
  (simulateQ (multiEncodingImpl n)
    (main (fun j => G1Sub.encode (pks j)) fun j => G2Sub.encode (proofs j))).run' []

/-- The run of the byte game for the secret scalars `a`, for a forger with any output.

The output is read as an aggregate forgery by `read`.

The game hashes the honest keys for their proofs, then runs the forger.

Verification then hashes the message and each decoded key. -/
noncomputable def multiByteRunAt {α : Type}
    (main : (Fin n → ByteArray) → (Fin n → ByteArray) →
      OracleComp (MultiSpec n ByteArray ByteArray ByteArray) α)
    (read : α → List (ByteArray × ByteArray) × ByteArray × ByteArray) (a : Fin n → Scalar) :
    ProbComp ((α × G2Sub × List G2Sub) × MultiState n Scalar G1Sub ByteArray) :=
  (simulateQ (multiImpl g2 a) (do
    let proofs ← honestProofs (M := ByteArray) g1 a
    let out ← multiEncodedMain main (fun j => a j • g1) proofs
    let h ← query (spec := MultiGroupSpec n) (.inr (.inl (.inl (read out).2.1)))
    let hs ← (decodeKeys (read out).1).mapM fun (k : G1Sub × G2Sub) =>
      query (spec := MultiGroupSpec n) (.inr (.inr k.1))
    return (out, h, hs))).run MultiState.init

/-- The group forger decodes the byte output, as for one key. -/
noncomputable def MultiByteAdversary.toGroup (adversary : MultiByteAdversary n) :
    MultiAdversary n G1Sub G2Sub ByteArray where
  main pks proofs := (fun out => (decodeKeys out.1, out.2.1, (decodeSignature out.2.2).getD 0)) <$>
    multiEncodedMain adversary.main pks proofs

/-- Whether a byte forgery wins against some honest key: the byte condition for that key. -/
def multiByteWins (a : Fin n → Scalar) (st : MultiState n Scalar G1Sub ByteArray)
    (out : List (ByteArray × ByteArray) × ByteArray × ByteArray) (h : G2Sub) (hs : List G2Sub) :
    Prop :=
  ∃ j, byteWins (a j • g1) (st.signedBy j) out h hs = true

/-- The probability that a byte forger wins against one of the `n` honest keys. -/
noncomputable def multiByteForgeAdvantage (adversary : MultiByteAdversary n) : ℝ≥0∞ :=
  Pr{let a ← $ᵗ (Fin n → Scalar); let z ← multiByteRunAt adversary.main id a}[
    multiByteWins a z.2 z.1.1 z.1.2.1 z.1.2.2]

/-- Every run of the byte game makes at most `q` message hash calls and `qK` key hash calls.

The key count leaves out the hashes of bytes that do not decode to a multiple of `g1`. -/
def MultiByteHashCallBound (adversary : MultiByteAdversary n) (q qK : ℕ) : Prop :=
  ∀ a, ∀ z ∈ support (multiByteRunAt adversary.main id a),
    z.2.msg.calls ≤ q ∧ z.2.key.calls ≤ qK

/-! ## From bytes to the group game -/

/-- The group game is the byte run with its output decoded. -/
private theorem multiRunAt_toGroup (adversary : MultiByteAdversary n) (a : Fin n → Scalar) :
    multiRunAt blsScheme adversary.toGroup a =
      (fun z => (((decodeKeys z.1.1.1, z.1.1.2.1, (decodeSignature z.1.1.2.2).getD 0),
        z.1.2.1, z.1.2.2), z.2)) <$> multiByteRunAt adversary.main id a := by
  simp only [multiRunAt, multiByteRunAt, multiRun, MultiByteAdversary.toGroup, id,
    simulateQ_bind, simulateQ_pure, StateT.run_bind, StateT.run_pure, map_bind, bind_map_left,
    map_pure]
  rfl

/-- A byte forger wins at most as often as its decoded group forger. -/
theorem multiByteForgeAdvantage_le (adversary : MultiByteAdversary n) :
    multiByteForgeAdvantage adversary ≤
      multiForgeAdvantage Scalar blsScheme adversary.toGroup := by
  let : MeasurableSpace (Fin n → Scalar) := ⊤
  unfold multiByteForgeAdvantage multiForgeAdvantage
  rw [prEvent_bind_of_discrete, prEvent_bind_of_discrete]
  refine MeasureTheory.lintegral_mono fun a => ?_
  rw [multiRunAt_toGroup, Functor.map_map]
  exact prEvent_mono _ _ _ fun z ⟨j, hj⟩ => ⟨j, wins_of_byteWins hj⟩

/-- A byte forger has a hash-call bound exactly when its decoded forger has the same bound. -/
theorem multiByteHashCallBound_iff (adversary : MultiByteAdversary n) (q qK : ℕ) :
    MultiByteHashCallBound adversary q qK ↔
      MultiHashCallBound Scalar blsScheme adversary.toGroup q qK := by
  exact forall_congr' fun a =>
    (forall_mem_support_iff_of_map_eq (multiRunAt_toGroup adversary a).symm
      fun w => w.2.msg.calls ≤ q ∧ w.2.key.calls ≤ qK).symm

/-! ## Forgers with any output -/

section Read

variable {α : Type}
  (main : (Fin n → ByteArray) → (Fin n → ByteArray) →
    OracleComp (MultiSpec n ByteArray ByteArray ByteArray) α)
  (read : α → List (ByteArray × ByteArray) × ByteArray × ByteArray)

/-- Reading the output after the run is the run of the forger that reads its own output. -/
theorem map_multiByteRunAt_read (a : Fin n → Scalar) :
    (fun z => ((read z.1.1, z.1.2), z.2)) <$> multiByteRunAt main read a =
      multiByteRunAt (fun pks proofs => read <$> main pks proofs) id a := by
  simp only [multiByteRunAt, multiEncodedMain, StateT.run_bind, simulateQ_bind, simulateQ_map,
    simulateQ_pure, StateT.run_map, StateT.run_pure, StateT.run'_eq, map_bind, map_pure,
    bind_map_left, id]

/-- A game on the run that wins only when the byte game wins is won at most as often.

The byte game is that of the forger that reads its own output. -/
theorem prEvent_multiByteRunAt_le
    (W : (Fin n → Scalar) → MultiState n Scalar G1Sub ByteArray → α → G2Sub → List G2Sub → Prop)
    (hW : ∀ {a st x h hs}, W a st x h hs → multiByteWins a st (read x) h hs) :
    Pr{let a ← $ᵗ (Fin n → Scalar); let z ← multiByteRunAt main read a}[
        W a z.2 z.1.1 z.1.2.1 z.1.2.2] ≤
      multiByteForgeAdvantage ⟨fun pks proofs => read <$> main pks proofs⟩ := by
  unfold multiByteForgeAdvantage
  exact prEvent_bind_le_of_map_eq _ (map_multiByteRunAt_read main read) fun _ _ hw => hW hw

/-- The runs of the forger that reads its output end in the states of the runs of `main`. -/
theorem multiByteHashCallBound_read_iff (q qK : ℕ) :
    MultiByteHashCallBound ⟨fun pks proofs => read <$> main pks proofs⟩ q qK ↔
      ∀ a, ∀ z ∈ support (multiByteRunAt main read a), z.2.msg.calls ≤ q ∧ z.2.key.calls ≤ qK := by
  exact forall_congr' fun a =>
    forall_mem_support_iff_of_map_eq (map_multiByteRunAt_read main read a) _

end Read

/-- **EthLib's BLS aggregates with proofs of possession against `n` keys, on bytes, from co-CDH.**

This holds in the random oracle model, under the assumptions of the byte game for one key.

Each run makes at most `q` message hash calls and `qK` key hash calls, with `qK` at most `r`.

The advantage is at most `n` times the bound of the byte game for one key, for the guess. -/
theorem multiByteForgeAdvantage_le_coCdhAdvantage [NeZero n] (adversary : MultiByteAdversary n)
    {q qK : ℕ} (hq0 : 0 < q) (hchar : qK ≤ Fr.modulus)
    (hq : MultiByteHashCallBound adversary q qK) :
    multiByteForgeAdvantage adversary ≤
      n * (q * coCdhAdvantage Scalar g1 g2
          (reduction (F := Scalar) g2 (adversary.toGroup.guess Scalar g1) q) +
        ((q + qK - 1 : ℕ) : ℝ≥0∞) * (Fr.modulus : ℝ≥0∞)⁻¹) := by
  have hb := multiForgeAdvantage_le_coCdhAdvantage blsScheme blsScheme_sound
    G1Sub.exists_eq_smul_g1 adversary.toGroup hq0 (by rwa [ZMod.ringChar_zmod_n])
    ((multiByteHashCallBound_iff adversary q qK).mp hq)
  rw [Nat.card_zmod] at hb
  exact (multiByteForgeAdvantage_le adversary).trans hb

end EthLib.Cryptography.Bls.Security.Pop
