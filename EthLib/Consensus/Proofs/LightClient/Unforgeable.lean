module

public import EthLib.Consensus.Proofs.LightClient.Authenticate
public import EthLib.Cryptography.Proofs.Bls.Security.PopMultiBytes

/-!
# Proofs: a light client rarely accepts a forged signature, when every signer proves possession

The theorems on what an update authenticates assume that an accepted aggregate was signed.

No signature scheme gives that with certainty, so this module bounds a game instead.

The bound is not a proof of that assumption, which stays a hypothesis of those theorems.

Each member whose bit is set must carry a valid proof of possession, §3.3.3 of the BLS draft.

<https://datatracker.ietf.org/doc/html/draft-irtf-cfrg-bls-signature-04#section-3.3>

Ethereum registers keys with deposit signatures instead, so the bound does not cover its keys.

A second bound covers `n` honest keys at once, which the forger may place anywhere, at a factor `n`.
-/

@[expose] public section

namespace EthLib.Consensus.LightClientForgery

open OracleComp ENNReal Base
open EthLib.Cryptography.Bls EthLib.Cryptography.Bls.Security
open scoped Classical

variable {preset : Preset} {fork : Fork}

/-- The output of a forger: the inputs of the light client's check, and the proofs of possession.

The proofs are those of the members whose bit is set, in committee order.

The forger chooses everything but the honest key.

It chooses the configuration, the store, the update and the clock. -/
structure Forgery (preset : Preset) (fork : Fork) where
  /-- The configuration of the chain. -/
  config : Config
  /-- The store of the light client. -/
  store : LightClientStore preset fork
  /-- The update that the light client checks. -/
  update : LightClientUpdate preset fork
  /-- The slot of the light client's clock. -/
  currentSlot : Slot
  /-- The root of the genesis validators. -/
  genesisValidatorsRoot : Root
  /-- A proof of possession for each signer. -/
  proofs : List ByteArray

/-- A forger against the light client.

It receives the encoded honest key and its proof, and has the oracles of the aggregate game.

It can ask for signatures under the honest key. -/
structure Adversary (preset : Preset) (fork : Fork) where
  /-- The forger's run. -/
  main : ByteArray → ByteArray →
    OracleComp (Pop.Spec ByteArray ByteArray ByteArray) (Forgery preset fork)

/-- The keys of the members whose bit is set, as bytes. -/
def Forgery.signers (f : Forgery preset fork) : List ByteArray :=
  ((f.store.signatureCommittee f.update).participantKeys
    f.update.syncAggregate.syncCommitteeBits).toList.map (bytesOfVector ·.bytes)

/-- The message that the signers sign: the signing root of the update, as bytes.

If the root cannot be computed, the light client rejects the update, and it is empty. -/
def Forgery.message (f : Forgery preset fork) : ByteArray :=
  match syncCommitteeSigningRoot f.config f.update f.genesisValidatorsRoot with
  | .ok root => bytesOfVector root
  | .error _ => .empty

/-- The forgery read as an aggregate forgery: signers with proofs, the message, the signature. -/
def Forgery.toAggregate (f : Forgery preset fork) :
    List (ByteArray × ByteArray) × ByteArray × ByteArray :=
  (f.signers.zip f.proofs, f.message, bytesOfVector f.update.syncAggregate.syncCommitteeSignature)

/-- The checks of the light client, with the oracle's hash `h` of the message `msg`.

The aggregate check runs fast aggregate verification against `h`, on `msg` only.

The light client never checks a single signature, so that check rejects. -/
noncomputable def oracleChecks (msg : ByteArray) (h : G2Sub) : SignatureChecks where
  verify _ _ _ := false
  fastAggregateVerify keys m sig :=
    decide (m = msg) && byteFastAggregateVerify (keys.map (bytesOfVector ·.bytes))
        (bytesOfVector sig) h
  xmss := .rejectAll

/-- With the hash to `G2` of the message, the aggregate check is the light client's. -/
theorem oracleChecks_hashPoint (msg : ByteArray) (keys : Array BLSPubkey) (sig : BLSSignature) :
    (oracleChecks msg (hashPoint msg)).fastAggregateVerify keys msg sig =
      SignatureChecks.bls.fastAggregateVerify keys msg sig := by
  simp only [oracleChecks, decide_true, Bool.true_and, SignatureChecks.bls,
    byteFastAggregateVerify_hashPoint]

/-- With the hash to `G2` of the signing root, the game's check of an update is the real one. -/
theorem validateLightClientUpdate_oracleChecks {config : Config}
    {store : LightClientStore preset fork} {update : LightClientUpdate preset fork}
    {currentSlot : Slot} {genesisValidatorsRoot : Root} {root : Root}
    -- The update has the signing root `root`.
    (rooted : syncCommitteeSigningRoot config update genesisValidatorsRoot = .ok root) :
    -- The check of the update with the checks of the game, for that root and its hash to `G2`.
    validateLightClientUpdate config
        (oracleChecks (bytesOfVector root) (hashPoint (bytesOfVector root)))
        store update currentSlot genesisValidatorsRoot =
      -- It is the check with the checks of the BLS signature scheme.
      validateLightClientUpdate config SignatureChecks.bls store update currentSlot
        genesisValidatorsRoot := by
  unfold validateLightClientUpdate
  have rooted' : syncCommitteeSigningRoot config update genesisValidatorsRoot = pure root := rooted
  simp only [rooted', pure_bind, oracleChecks_hashPoint]

/-- Whether a forgery wins against the honest key `pk`, given the hashes of verification. -/
noncomputable def wins (pk : G1Sub) (signed : List ByteArray) (f : Forgery preset fork)
    (h : G2Sub) (hs : List G2Sub) : Bool :=
  -- The light client accepts the update, with the oracle's hash `h` of the signing root.
  --
  -- It checks the aggregate against that message hash.
  decide (validateLightClientUpdate f.config (oracleChecks f.message h) f.store f.update
      f.currentSlot f.genesisValidatorsRoot = .ok ()) &&
    -- The honest key is among the signers, and the signing oracle never signed the signing root.
    decide (G1Sub.encode pk ∈ f.signers) && decide (f.message ∉ signed) &&
    -- There is one proof per signer.
    decide (f.proofs.length = f.signers.length) && decide (hs.length = f.signers.length) &&
    -- Each proof passes the proof check on its key hash.
    ((f.signers.zip f.proofs).zip hs).all fun (k, h') => byteVerify k.1 k.2 h'

/-- The game for the secret scalar `a`, as the byte game of aggregates runs it.

After the forger's run, verification hashes the signing root and each decoded signer. -/
noncomputable def experimentAt (adversary : Adversary preset fork) (a : Scalar) :
    ProbComp (Bool × Pop.State Scalar G1Sub ByteArray) :=
  -- The game is the byte game of aggregates, with the update read as an aggregate forgery.
  (fun z => (wins (a • g1) z.2.msg.signed z.1.1 z.1.2.1 z.1.2.2, z.2)) <$>
    Pop.runAt adversary.main Forgery.toAggregate a

/-- The game draws the secret scalar uniformly.

It includes the scalar 0, which is not an EthLib secret key. -/
noncomputable def experiment (adversary : Adversary preset fork) :
    ProbComp (Bool × Pop.State Scalar G1Sub ByteArray) := do
  let a ← $ᵗ Scalar
  experimentAt adversary a

/-- The probability that the light client accepts a forged signature of the honest member.

One member of the committee is honest, and the game protects that one member only. -/
noncomputable def forgeAdvantage (adversary : Adversary preset fork) : ℝ≥0∞ :=
  Pr{let z ← experiment adversary}[z.1 = true]

/-- Every run makes at most `q` message hash calls and `qK` key hash calls.

The counts are those of the byte game of aggregates.

The key count includes one hash per signer at verification. -/
def HashCallBound (adversary : Adversary preset fork) (q qK : ℕ) : Prop :=
  ∀ z ∈ support (experiment adversary), z.2.msg.calls ≤ q ∧ z.2.key.calls ≤ qK

/-- The forger read as a forger of aggregates. -/
def Adversary.toAggregate (adversary : Adversary preset fork) : Pop.ByteAdversary where
  main pk proof := Forgery.toAggregate <$> adversary.main pk proof

/-! ## The bound -/

/-- When the light client accepts the update, the signers' aggregate passes on the hash `h`. -/
theorem Forgery.byteFastAggregateVerify_of_accepted {f : Forgery preset fork} {h : G2Sub}
    (hv : validateLightClientUpdate f.config (oracleChecks f.message h) f.store f.update
      f.currentSlot f.genesisValidatorsRoot = .ok ()) :
    byteFastAggregateVerify f.signers.toArray
      (bytesOfVector f.update.syncAggregate.syncCommitteeSignature) h = true := by
  obtain ⟨_, _, _, _, r, hr, hfa⟩ := validateLightClientUpdate_proves hv
  have hmsg : f.message = bytesOfVector r := by simp only [Forgery.message, hr]
  rw [← hmsg] at hfa
  simp only [oracleChecks, decide_true, Bool.true_and] at hfa
  rw [Forgery.signers, ← Array.toList_map, Array.toArray_toList]
  exact hfa

/-- A winning forgery is a winning aggregate forgery, on the same hashes. -/
theorem byteWins_of_wins {pk : G1Sub} {signed : List ByteArray} {f : Forgery preset fork}
    {h : G2Sub} {hs : List G2Sub} (hw : wins pk signed f h hs = true) :
    Pop.byteWins pk signed f.toAggregate h hs = true := by
  simp only [wins, Bool.and_eq_true, decide_eq_true_eq] at hw
  obtain ⟨⟨⟨⟨⟨hv, hpk⟩, hm⟩, hlen⟩, hlen'⟩, hall⟩ := hw
  have hz : (f.signers.zip f.proofs).map Prod.fst = f.signers := List.map_fst_zip hlen.ge
  have hz' : (f.signers.zip f.proofs).length = f.signers.length := by
    simp only [List.length_zip, hlen, Nat.min_self]
  simp only [Pop.byteWins, Forgery.toAggregate, hz, hz', Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨⟨⟨hpk, decide_eq_true hm⟩, hlen'⟩, hall⟩,
    Forgery.byteFastAggregateVerify_of_accepted hv⟩

/-- A forger wins at most as often as its reading as a forger of aggregates. -/
theorem forgeAdvantage_le_byteForgeAdvantage (adversary : Adversary preset fork) :
    forgeAdvantage adversary ≤ Pop.byteForgeAdvantage adversary.toAggregate :=
  Pop.prEvent_runAt_le adversary.main Forgery.toAggregate wins byteWins_of_wins

/-- The game ends in the same states as the byte game of the forger read as an aggregate forger. -/
theorem snd_map_experiment (adversary : Adversary preset fork) :
    Prod.snd <$> experiment adversary = Prod.snd <$> Pop.byteExperiment adversary.toAggregate :=
  Pop.snd_map_runAt adversary.main Forgery.toAggregate wins

/-- A forger has a hash-call bound exactly when its reading as an aggregate forger has it. -/
theorem hashCallBound_iff (adversary : Adversary preset fork) (q qK : ℕ) :
    HashCallBound adversary q qK ↔ Pop.ByteHashCallBound adversary.toAggregate q qK :=
  forall_mem_support_snd_iff (snd_map_experiment adversary)
    fun s => s.msg.calls ≤ q ∧ s.key.calls ≤ qK

/-- **A light client rarely accepts a forged signature, when every signer proves possession.** -/
theorem forgeAdvantage_le
    -- The forger's signers prove possession, which Ethereum's deposit-signed keys do not.
    (adversary : Adversary preset fork)
    {q qK : ℕ}
    -- The bound `q` on message hash calls is at least 1.
    (hq0 : 0 < q)
    -- The count `qK` is at most `r`, the order of the groups.
    (hchar : qK ≤ Fr.modulus)
    -- The forger makes at most `q` message and `qK` key hash calls, to random oracles into `G2`.
    (hq : HashCallBound adversary q qK) :
    -- The bound is small when co-CDH is hard, if the solver runs in about the forger's time.
    forgeAdvantage adversary ≤
      -- The first term is `q` times the advantage of a co-CDH solver, the aggregate game's variant.
      q * coCdhAdvantage Scalar g1 g2
          -- The solver is built from the forger, and its running time is not proved.
          (Pop.reduction (F := Scalar) g2 adversary.toAggregate.toGroup q) +
        -- The second term is `(q + qK - 1) / r`.
        ((q + qK - 1 : ℕ) : ℝ≥0∞) * (Fr.modulus : ℝ≥0∞)⁻¹ :=
  (forgeAdvantage_le_byteForgeAdvantage adversary).trans
    (Pop.byteForgeAdvantage_le_coCdhAdvantage adversary.toAggregate hq0 hchar
      ((hashCallBound_iff adversary q qK).mp hq))

/-! ## Every honest member -/

/-- A forger against `n` honest keys, which it may place in the committee it chooses.

It receives the encoded honest keys and their proofs, and can ask any of those keys to sign.

It chooses everything else, the other members of the committee included. -/
structure MultiAdversary (preset : Preset) (fork : Fork) (n : ℕ) where
  /-- The forger's run. -/
  main : (Fin n → ByteArray) → (Fin n → ByteArray) →
    OracleComp (Pop.MultiSpec n ByteArray ByteArray ByteArray) (Forgery preset fork)

variable {n : ℕ}

/-- Whether a forgery wins against some honest member `j`, given the hashes of verification.

The light client accepts the update, and the encoding of `j`'s key is among the signers.

The member `j` never signed the signing root, and the proof of every signer passes. -/
def multiWins (a : Fin n → Scalar) (st : Pop.MultiState n Scalar G1Sub ByteArray)
    (f : Forgery preset fork) (h : G2Sub) (hs : List G2Sub) : Prop :=
  ∃ j, wins (a j • g1) (st.signedBy j) f h hs = true

/-- The probability that the light client accepts a forged signature of some honest member.

The game draws the `n` honest secret scalars uniformly and independently. -/
noncomputable def multiForgeAdvantage (adversary : MultiAdversary preset fork n) : ℝ≥0∞ :=
  Pr{let a ← $ᵗ (Fin n → Scalar)
     let z ← Pop.multiByteRunAt adversary.main Forgery.toAggregate a}[
    multiWins a z.2 z.1.1 z.1.2.1 z.1.2.2]

/-- Every run makes at most `q` message hash calls and `qK` key hash calls.

The key count includes the hashes of the honest proofs.

It also includes at most one hash per signer at verification. -/
def MultiHashCallBound (adversary : MultiAdversary preset fork n) (q qK : ℕ) : Prop :=
  ∀ a, ∀ z ∈ support (Pop.multiByteRunAt adversary.main Forgery.toAggregate a),
    z.2.msg.calls ≤ q ∧ z.2.key.calls ≤ qK

/-- The forger read as a forger of aggregates against `n` keys. -/
def MultiAdversary.toAggregate (adversary : MultiAdversary preset fork n) :
    Pop.MultiByteAdversary n where
  main pks proofs := Forgery.toAggregate <$> adversary.main pks proofs

/-- **A light client rarely accepts a forged signature of any of `n` honest members.** -/
theorem multiForgeAdvantage_le [NeZero n]
    -- The forger's signers prove possession, which Ethereum's deposit-signed keys do not.
    (adversary : MultiAdversary preset fork n)
    {q qK : ℕ}
    -- The bound `q` on message hash calls is at least 1.
    (hq0 : 0 < q)
    -- The count `qK` is at most `r`, the order of the groups.
    (hchar : qK ≤ Fr.modulus)
    -- The forger makes at most `q` message and `qK` key hash calls, to random oracles.
    (hq : MultiHashCallBound adversary q qK) :
    -- The bound is small when co-CDH is hard, if the solver runs in about the forger's time.
    multiForgeAdvantage adversary ≤
      -- It is `n` times the bound for one member, for the guessing forger.
      n * (q * coCdhAdvantage Scalar g1 g2
          -- The solver is built from the guessing forger, and its running time is not proved.
          (Pop.reduction (F := Scalar) g2 (adversary.toAggregate.toGroup.guess Scalar g1) q) +
        -- The second term of that bound is `(q + qK - 1) / r`.
        ((q + qK - 1 : ℕ) : ℝ≥0∞) * (Fr.modulus : ℝ≥0∞)⁻¹) :=
  (Pop.prEvent_multiByteRunAt_le adversary.main Forgery.toAggregate multiWins
      fun ⟨j, hj⟩ => ⟨j, byteWins_of_wins hj⟩).trans
    (Pop.multiByteForgeAdvantage_le_coCdhAdvantage adversary.toAggregate hq0 hchar
      ((Pop.multiByteHashCallBound_read_iff adversary.main Forgery.toAggregate q qK).mpr hq))

end EthLib.Consensus.LightClientForgery
