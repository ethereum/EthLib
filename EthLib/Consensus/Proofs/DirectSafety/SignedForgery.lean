module

public import EthLib.Consensus.Proofs.DirectSafety.Signatures
public import EthLib.Cryptography.Proofs.Bls.Security.MultiKeyBytes

/-!
# Proofs: a forged header call of two runs reduces to co-CDH

The header calls here are the BLS calls, those of blocks before PQ.

The assumption on the leanXMSS header calls, from PQ, has no reduction yet.

A forger against `n` honest keys picks two runs from one state and one header call of them.

It wins when the call names an honest key that never signed its message, and the check accepts.

The check uses the random oracle's hash of the message in place of the hash to `G2`.

It wins at most `n * q` times as often as a named co-CDH solver, within `q` hash calls.

Source: the one-key game of [Boneh, Lynn, Shacham](https://hovav.net/ucsd/dist/sigs.pdf), §3.
-/

@[expose] public section

namespace EthLib.Consensus.DirectSafety

open OracleComp ENNReal Base
open EthLib.Cryptography.Bls EthLib.Cryptography.Bls.Security

variable {preset : Preset} {n : ℕ}

/-- A configuration, the signature checks, and two runs that split from one shared run. -/
structure TwoRuns (preset : Preset) where
  /-- The configuration of the chain. -/
  config : Config
  /-- The signature checks of the runs. -/
  checks : SignatureChecks
  /-- The genesis state of the shared run. -/
  genesis : ForkedBeaconState preset
  /-- The state where the runs split. -/
  split : ForkedBeaconState preset
  /-- The end of the left run. -/
  leftEnd : ForkedBeaconState preset
  /-- The end of the right run. -/
  rightEnd : ForkedBeaconState preset
  /-- The shared run, from the genesis state to the split. -/
  shared : Run config checks genesis split
  /-- The left run, from the split. -/
  left : Run config checks split leftEnd
  /-- The right run, from the split. -/
  right : Run config checks split rightEnd

/-- The header calls of the two runs: the checks of slashed headers in either run. -/
def TwoRuns.headerCalls (r : TwoRuns preset) : Set (BLSPubkey × ByteArray × BLSSignature) :=
  verifyCalls (r.shared.append r.left) ∪ verifyCalls (r.shared.append r.right)

/-- The values that `f` gives at each step of the shared, left and right runs, each run once. -/
def TwoRuns.stepList {γ : Type} (r : TwoRuns preset)
    (f : ∀ {x y : ForkedBeaconState preset}, Step r.config r.checks x y → List γ) : List γ :=
  r.shared.stepList f ++ r.left.stepList f ++ r.right.stepList f

/-- A value of either full run is a value of the shared, left or right run. -/
theorem TwoRuns.mem_stepList {γ : Type} (r : TwoRuns preset)
    (f : ∀ {x y : ForkedBeaconState preset}, Step r.config r.checks x y → List γ) {value : γ}
    (member : value ∈ (r.shared.append r.left).stepList f ∨
      value ∈ (r.shared.append r.right).stepList f) :
    value ∈ r.stepList f := by
  unfold TwoRuns.stepList
  simp only [Run.stepList_append, List.mem_append] at member ⊢
  tauto

/-- A value of the list of two runs has each property that every value of a run's list has.

The value comes from the list of the shared, left or right run. -/
theorem TwoRuns.of_mem_stepList {γ : Type} (r : TwoRuns preset)
    (f : ∀ {x y : ForkedBeaconState preset}, Step r.config r.checks x y → List γ)
    {P : γ → Prop}
    -- Assume that every value of the list of each run has the property.
    (runs : ∀ {x y : ForkedBeaconState preset} (run : Run r.config r.checks x y),
      ∀ value ∈ run.stepList f, P value)
    {value : γ} (member : value ∈ r.stepList f) : P value := by
  unfold TwoRuns.stepList at member
  simp only [List.mem_append] at member
  rcases member with (listed | listed) | listed <;> exact runs _ _ listed

/-- The list has at most `bound` values for each block of the shared, left and right runs.

This holds when each run gives at most `bound` values for each of its blocks. -/
theorem TwoRuns.length_stepList_le {γ : Type} (r : TwoRuns preset)
    (f : ∀ {x y : ForkedBeaconState preset}, Step r.config r.checks x y → List γ)
    {bound B : Nat}
    -- Assume that each run gives at most `bound` values for each of its blocks.
    (runs : ∀ {x y : ForkedBeaconState preset} (run : Run r.config r.checks x y),
      (run.stepList f).length ≤ run.blockCount * bound)
    -- Assume that the shared, left and right runs have at most `B` blocks.
    (blocks : r.shared.blockCount + r.left.blockCount + r.right.blockCount ≤ B) :
    (r.stepList f).length ≤ B * bound := by
  unfold TwoRuns.stepList
  simp only [List.length_append]
  refine Nat.le_trans (Nat.add_le_add (Nat.add_le_add (runs r.shared) (runs r.left))
    (runs r.right)) ?_
  rw [← Nat.add_mul, ← Nat.add_mul]
  exact Nat.mul_le_mul_right _ blocks

/-- The output of a forger: two runs from one state, under checks the win does not read, and a call.
-/
structure TwoRunsForgery (preset : Preset) extends TwoRuns preset where
  /-- The call that the forger claims: a key, a message and a signature. -/
  call : BLSPubkey × ByteArray × BLSSignature

/-- A forger against `n` honest keys: it gets the encoded keys and the oracles of the game. -/
structure TwoRunsAdversary (preset : Preset) (n : ℕ) where
  /-- The forger's run. -/
  main : (Fin n → ByteArray) →
    OracleComp (MultiSpec n ByteArray ByteArray) (TwoRunsForgery preset)

/-- Whether a forgery wins against the encoded honest keys `pks`, given the hash `h` of its message.

The signed list holds each signing request, with the key that signed and the message. -/
def TwoRunsForgery.Wins (f : TwoRunsForgery preset) (pks : Fin n → ByteArray)
    (signed : List (Fin n × ByteArray)) (h : G2Sub) : Prop :=
  -- The call is a header call of one of the two runs.
  f.call ∈ f.headerCalls ∧
    -- It names an honest key, and no honest key with those bytes signed its message.
    (∃ j, pks j = bytesOfVector f.call.1.bytes) ∧
    (∀ j, pks j = bytesOfVector f.call.1.bytes → (j, f.call.2.1) ∉ signed) ∧
    -- The check on bytes accepts it with the oracle's hash of the message.
    byteVerify (bytesOfVector f.call.1.bytes) (bytesOfVector f.call.2.2) h = true

/-- The game for the secret scalars `a`: the forger's run, then the hash of the call's message. -/
noncomputable def twoRunsExperimentAt (adversary : TwoRunsAdversary preset n)
    (a : Fin n → Scalar) : ProbComp (Bool × MultiState n Scalar ByteArray) := by
  classical
  exact do
    let pks := fun j => a j • g1
    let ((f, h), st) ← (simulateQ (multiImpl g2 a) (do
      let f ← simulateQ (multiEncodingImpl n) (adversary.main fun j => G1Sub.encode (pks j))
      let h ← query (spec := MultiSpec n ByteArray G2Sub) (.inr (.inl f.call.2.1))
      return (f, h))).run MultiState.init
    return (decide (f.Wins (fun j => G1Sub.encode (pks j)) st.signed h), st)

/-- The game draws the secret scalars uniformly, zero included. -/
noncomputable def twoRunsExperiment (adversary : TwoRunsAdversary preset n) :
    ProbComp (Bool × MultiState n Scalar ByteArray) := do
  let a ← $ᵗ (Fin n → Scalar)
  twoRunsExperimentAt adversary a

/-- The probability that the forger's call of two runs forges an honest key. -/
noncomputable def twoRunsForgeAdvantage (adversary : TwoRunsAdversary preset n) : ℝ≥0∞ :=
  Pr{let z ← twoRunsExperiment adversary}[z.1 = true]

/-- Every run of the game makes at most `q` hash calls, the final one included. -/
def TwoRunsHashCallBound (adversary : TwoRunsAdversary preset n) (q : ℕ) : Prop :=
  ∀ z ∈ support (twoRunsExperiment adversary), z.2.calls ≤ q

/-- The forger read as a byte forger: an honest index of the call's key, its message and signature.

A key that names no honest key gives index `0`.

The game of two runs loses there, so the reading wins at least as often. -/
noncomputable def TwoRunsAdversary.toMulti [NeZero n] (adversary : TwoRunsAdversary preset n) :
    MultiByteAdversary n where
  main pks := (fun f =>
    (if h : ∃ j, pks j = bytesOfVector f.call.1.bytes then Classical.choose h else 0,
      f.call.2.1, bytesOfVector f.call.2.2)) <$> adversary.main pks

/-! ## The assumption on the calls of two runs -/

/-- The checks with a hash `H` to `G2`: the single check on bytes against `H` of the message.

Only their single check is used here, and they accept no aggregate. -/
noncomputable def hashChecks (H : ByteArray → G2Sub) : SignatureChecks where
  verify key message signature := byteVerify (bytesOfVector key.bytes)
      (bytesOfVector signature) (H message)
  fastAggregateVerify _ _ _ := false
  xmss := .rejectAll

/-- With the hash to `G2`, the single check is EthLib's. -/
theorem hashChecks_hashPoint_verify :
    (hashChecks hashPoint).verify = SignatureChecks.bls.verify := by
  funext key message signature
  exact byteVerify_hashPoint key message signature

/-- A key signed a message: it is no honest key, or an honest key with its bytes signed it. -/
def HonestSigned (pks : Fin n → ByteArray) (signed : List (Fin n × ByteArray))
    (key : BLSPubkey) (message : ByteArray) : Prop :=
  (∀ j, pks j ≠ bytesOfVector key.bytes) ∨ ∃ j, pks j = bytesOfVector key.bytes ∧
      (j, message) ∈ signed

/-- When the assumption on the header calls of two runs fails, one of their calls wins.

It wins with the hash `H` of its message. -/
theorem exists_wins_of_not_verifySoundOn (f : TwoRunsForgery preset) (pks : Fin n → ByteArray)
    (signed : List (Fin n × ByteArray)) (H : ByteArray → G2Sub)
    (hfail : ¬(hashChecks H).VerifySoundOn
      (· ∈ f.headerCalls)
      (HonestSigned pks signed)) :
    ∃ call, ({ f with call := call } : TwoRunsForgery preset).Wins pks signed (H call.2.1) := by
  simp only [SignatureChecks.VerifySoundOn, not_forall] at hfail
  obtain ⟨key, message, signature, hcall, haccept, hunsigned⟩ := hfail
  simp only [HonestSigned, not_or, not_forall, not_not, not_exists, not_and] at hunsigned
  obtain ⟨⟨j, hj⟩, hfresh⟩ := hunsigned
  exact ⟨(key, message, signature), hcall, ⟨j, hj⟩, hfresh, haccept⟩

/-- When the assumption on the header calls fails for EthLib's checks, one of the calls wins.

It wins with the hash to `G2` of its message in place of the oracle's. -/
theorem exists_wins_of_not_bls_verifySoundOn (f : TwoRunsForgery preset)
    (pks : Fin n → ByteArray) (signed : List (Fin n × ByteArray))
    (hfail : ¬SignatureChecks.bls.VerifySoundOn
      (· ∈ f.headerCalls)
      (HonestSigned pks signed)) :
    ∃ call, ({ f with call := call } : TwoRunsForgery preset).Wins pks signed
      (hashPoint call.2.1) :=
  -- The assumption reads only the single check, which is the same for both checks.
  exists_wins_of_not_verifySoundOn f pks signed hashPoint fun hsound =>
    hfail fun key message signature hcall haccept =>
      hsound key message signature hcall
        ((congrFun (congrFun (congrFun hashChecks_hashPoint_verify key) message)
          signature).trans haccept)

/-! ## The bound -/

/-- A winning call is a winning byte forgery for the same hash and signing requests. -/
theorem multiWins_of_wins [NeZero n] {f : TwoRunsForgery preset} {pks : Fin n → ByteArray}
    {signed : List (Fin n × ByteArray)} {h : G2Sub} (hw : f.Wins pks signed h) :
    (if hj : ∃ j, pks j = bytesOfVector f.call.1.bytes then Classical.choose hj else 0,
      f.call.2.1) ∉ signed ∧
    byteVerify (pks (if hj : ∃ j, pks j = bytesOfVector f.call.1.bytes then
        Classical.choose hj else 0))
      (bytesOfVector f.call.2.2) h = true := by
  obtain ⟨-, hhonest, hfresh, hverify⟩ := hw
  rw [dite_eq_left hhonest]
  -- The chosen index is an honest key with the call's bytes.
  have hkey := Classical.choose_spec hhonest
  rw [hkey]
  exact ⟨hfresh _ hkey, hverify⟩

/-- A forger of two runs wins at most as often as its reading as a byte forger. -/
theorem twoRunsForgeAdvantage_le [NeZero n] (adversary : TwoRunsAdversary preset n) :
    twoRunsForgeAdvantage adversary ≤ multiByteForgeAdvantage adversary.toMulti := by
  classical
  unfold twoRunsForgeAdvantage multiByteForgeAdvantage twoRunsExperiment multiByteExperiment
    twoRunsExperimentAt multiByteExperimentAt
  rw [prEvent_bind_eq_lintegral_of_discrete, prEvent_bind_eq_lintegral_of_discrete]
  apply MeasureTheory.lintegral_mono
  intro a
  simp only [multiByteMain, TwoRunsAdversary.toMulti, simulateQ_bind, simulateQ_map,
    bind_map_left, StateT.run_bind, StateT.run_map, bind_pure_comp, map_bind, Functor.map_map]
  apply prEvent_bind_mono_of_support
  rintro ⟨f, st⟩ _
  apply prEvent_mono
  rintro ⟨h, st'⟩ hw
  obtain ⟨hfresh, hverify⟩ := multiWins_of_wins (of_decide_eq_true hw)
  exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true hfresh, hverify⟩

/-- The game ends in the same states as the byte game of the forger's reading. -/
theorem snd_map_twoRunsExperiment [NeZero n] (adversary : TwoRunsAdversary preset n) :
    Prod.snd <$> twoRunsExperiment adversary =
      Prod.snd <$> multiByteExperiment adversary.toMulti := by
  unfold twoRunsExperiment multiByteExperiment twoRunsExperimentAt multiByteExperimentAt
  simp only [multiByteMain, TwoRunsAdversary.toMulti, simulateQ_bind, simulateQ_map,
    bind_map_left, StateT.run_bind, StateT.run_map, bind_pure_comp, map_bind, Functor.map_map]

/-- **An accepted header call of two runs rarely forges one of `n` honest keys.**

The call is a BLS call, of a block before PQ; leanXMSS calls have no such bound yet.

This holds in the random oracle model, for a forger within `q >= 1` hash calls.

It wins at most `n * q` times as often as a named co-CDH solver. -/
theorem twoRunsForgeAdvantage_le_coCdhAdvantage [NeZero n] (adversary : TwoRunsAdversary preset n)
    {q : ℕ} (hq0 : 0 < q) (hq : TwoRunsHashCallBound adversary q) :
    twoRunsForgeAdvantage adversary ≤
      n * (q * coCdhAdvantage Scalar g1 g2
        (reduction (F := Scalar) g2 (adversary.toMulti.toGroup.guess Scalar g1) q)) :=
  (twoRunsForgeAdvantage_le adversary).trans
    (multiByteForgeAdvantage_le_coCdhAdvantage adversary.toMulti hq0
      ((forall_mem_support_snd_iff (snd_map_twoRunsExperiment adversary)
        fun s => s.calls ≤ q).mp hq))

end EthLib.Consensus.DirectSafety
