module

public import EthLib.Consensus.Proofs.LightClient.Unforgeable
public import EthLib.Cryptography.Proofs.Bls.Security.MultiDepositBytes

/-!
# Proofs: a light client rarely accepts a forged signature, when every signer has a deposit

This bounds the light client's forgery game when each signer carries a deposit signature.

Its advantage is at most the deposit game's bound against `n` honest keys.

A deposit signs the game's hash of its key and extra data, not the signing root the chain checks.

The light client's check is FastAggregateVerify, §3.3.4 of the BLS draft.

<https://datatracker.ietf.org/doc/html/draft-irtf-cfrg-bls-signature-04#section-3.3.4>
-/

@[expose] public section

namespace EthLib.Consensus.LightClientForgery

open OracleComp ENNReal Base
open EthLib.Cryptography.Bls EthLib.Cryptography.Bls.Security

variable {preset : Preset} {fork : Fork} {n : ℕ} {D : Type} [DecidableEq D]

/-- The output of a forger: the inputs of the light client's check, and a deposit per signer.

A deposit is its extra data and its signature, for the key of the signer at the same place. -/
structure DepositForgery (preset : Preset) (fork : Fork) (D : Type) where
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
  /-- The extra data and the deposit signature of each signer, in committee order. -/
  deposits : List (D × ByteArray)

/-- The forgery without its deposits, read as a forgery with no proofs. -/
def DepositForgery.toForgery (f : DepositForgery preset fork D) : Forgery preset fork :=
  { config := f.config
    store := f.store
    update := f.update
    currentSlot := f.currentSlot
    genesisValidatorsRoot := f.genesisValidatorsRoot
    proofs := [] }

/-- The deposit of each signer, as a triple of its key bytes, extra data and signature. -/
def DepositForgery.depositTriples (f : DepositForgery preset fork D) :
    List (ByteArray × D × ByteArray) :=
  (f.toForgery.signers.zip f.deposits).map fun k => (k.1, k.2.1, k.2.2)

/-- The forgery read as a forgery of aggregates registered by deposits. -/
def DepositForgery.toAggregate (f : DepositForgery preset fork D) :
    List (ByteArray × D × ByteArray) × ByteArray × ByteArray :=
  (f.depositTriples, f.toForgery.message,
    bytesOfVector f.update.syncAggregate.syncCommitteeSignature)

/-- A forger against `n` honest keys, which it may place in the committee it chooses.

It receives the encoded honest keys, and can ask any of them to sign messages and its own deposits.
-/
structure DepositAdversary (preset : Preset) (fork : Fork) (n : ℕ) (D : Type) where
  /-- The forger's run. -/
  main : (Fin n → ByteArray) →
    OracleComp (Deposit.MultiByteSpec n D) (DepositForgery preset fork D)

/-- Whether a forgery wins against the honest keys `pks`, given the hashes of verification.

The light client accepts the update, and some honest key is among the signers.

That key never signed the signing root, and every signer's deposit passes the deposit check. -/
noncomputable def depositWins (pks : Fin n → G1Sub) (signed : List (Fin n × ByteArray))
    (f : DepositForgery preset fork D) (h : G2Sub) (hs : List G2Sub) : Bool :=
  -- The light client accepts the update, with the oracle's hash `h` of the signing root.
  decide (validateLightClientUpdate f.config (oracleChecks f.toForgery.message h) f.store
      f.update f.currentSlot f.genesisValidatorsRoot = .ok ()) &&
    -- Some honest key is among the signers and never signed the signing root.
    (List.finRange n).any (fun j => decide (G1Sub.encode (pks j) ∈ f.toForgery.signers) &&
      decide ((j, f.toForgery.message) ∉ signed)) &&
    -- There is exactly one deposit per signer.
    decide (f.deposits.length = f.toForgery.signers.length) &&
    decide (hs.length = f.toForgery.signers.length) &&
    -- Each deposit signature passes the check on the hash of its deposit pair.
    (f.depositTriples.zip hs).all fun (k, h') => byteVerify k.1 k.2.2 h'

/-- The game for the secret scalars `a`, as the byte game of deposits runs it. -/
noncomputable def depositExperimentAt (adversary : DepositAdversary preset fork n D)
    (a : Fin n → Scalar) :
    ProbComp (Bool × Deposit.MultiState n Scalar G1Sub D ByteArray) :=
  (fun z => (depositWins (fun j => a j • g1) z.2.msg.signed z.1.1 z.1.2.1 z.1.2.2, z.2)) <$>
    Deposit.multiRunAt adversary.main DepositForgery.toAggregate a

/-- The game draws the `n` secret scalars uniformly, zero included. -/
noncomputable def depositExperiment (adversary : DepositAdversary preset fork n D) :
    ProbComp (Bool × Deposit.MultiState n Scalar G1Sub D ByteArray) := do
  let a ← $ᵗ (Fin n → Scalar)
  depositExperimentAt adversary a

/-- The probability that the light client accepts a forged signature of some honest member. -/
noncomputable def depositForgeAdvantage (adversary : DepositAdversary preset fork n D) : ℝ≥0∞ :=
  Pr{let z ← depositExperiment adversary}[z.1 = true]

/-- Every run makes at most `q` message and `qD` deposit hash calls, verification included.

The deposit count leaves out pairs whose key bytes do not decode to a multiple of `g1`. -/
def DepositHashCallBound (adversary : DepositAdversary preset fork n D) (q qD : ℕ) : Prop :=
  ∀ z ∈ support (depositExperiment adversary), z.2.msg.calls ≤ q ∧ z.2.dep.calls ≤ qD

/-- The forger read as a forger of aggregates registered by deposits. -/
def DepositAdversary.toAggregate (adversary : DepositAdversary preset fork n D) :
    Deposit.MultiByteAdversary n D where
  main pks := DepositForgery.toAggregate <$> adversary.main pks

/-! ## The bound -/

omit [DecidableEq D] in
/-- The keys of the deposit triples are the signers, when each signer has a deposit. -/
theorem DepositForgery.map_fst_depositTriples {f : DepositForgery preset fork D}
    (hlen : f.deposits.length = f.toForgery.signers.length) :
    f.depositTriples.map (·.1) = f.toForgery.signers := by
  rw [DepositForgery.depositTriples, List.map_map]
  exact List.map_fst_zip hlen.ge

omit [DecidableEq D] in
/-- A winning forgery is a winning forgery of aggregates registered by deposits. -/
theorem multiByteWins_of_depositWins {pks : Fin n → G1Sub} {signed : List (Fin n × ByteArray)}
    {f : DepositForgery preset fork D} {h : G2Sub} {hs : List G2Sub}
    (hw : depositWins pks signed f h hs = true) :
    Deposit.multiByteWins pks signed f.toAggregate h hs = true := by
  simp only [depositWins, Bool.and_eq_true, decide_eq_true_eq] at hw
  obtain ⟨⟨⟨⟨hv, hpk⟩, hlen⟩, hlen'⟩, hall⟩ := hw
  have hkeys := DepositForgery.map_fst_depositTriples hlen
  have hz' : f.depositTriples.length = f.toForgery.signers.length := by
    rw [← hkeys, List.length_map]
  simp only [Deposit.multiByteWins, DepositForgery.toAggregate, hkeys, hz', hlen',
    Bool.and_eq_true, decide_true, and_true]
  exact ⟨⟨hpk, hall⟩, Forgery.byteFastAggregateVerify_of_accepted hv⟩

/-- A forger wins at most as often as its reading as a forger of aggregates. -/
theorem depositForgeAdvantage_le_multiByteForgeAdvantage
    (adversary : DepositAdversary preset fork n D) :
    depositForgeAdvantage adversary ≤ Deposit.multiByteForgeAdvantage adversary.toAggregate :=
  Deposit.prEvent_multiRunAt_le adversary.main DepositForgery.toAggregate depositWins
    multiByteWins_of_depositWins

/-- A forger has a hash-call bound exactly when its reading as a forger of aggregates has it. -/
theorem depositHashCallBound_iff (adversary : DepositAdversary preset fork n D) (q qD : ℕ) :
    DepositHashCallBound adversary q qD ↔
      Deposit.MultiByteHashCallBound adversary.toAggregate q qD :=
  forall_mem_support_snd_iff
    (Deposit.snd_map_multiRunAt adversary.main DepositForgery.toAggregate depositWins)
    fun s => s.msg.calls ≤ q ∧ s.dep.calls ≤ qD

/-- **A light client rarely accepts a forgery for any of `n` honest keys, with deposits.** -/
theorem depositForgeAdvantage_le [NeZero n]
    -- The forger's honest keys sign deposits only for themselves, as the game assumes.
    (adversary : DepositAdversary preset fork n D)
    {q qD : ℕ}
    -- The bound `q` on message hash calls is at least 1.
    (hq0 : 0 < q)
    -- The count `2 * qD + 1` is at most `r`, the order of the groups.
    (hchar : 2 * qD + 1 ≤ Fr.modulus)
    -- The forger makes at most `q` message and `qD` deposit hash calls, of a key and extra data.
    (hq : DepositHashCallBound adversary q qD) :
    -- This holds in the deposit game's random oracle, which idealises Ethereum's signing roots.
    depositForgeAdvantage adversary ≤
      -- This is `n` times the deposit game's bound for one key, for the guessing forger.
      n * (q * coCdhAdvantage Scalar g1 g2
        -- The bound is small when co-CDH is hard, if the solver runs in about the forger's time.
        (Pop.reduction (F := Scalar) g2
          -- The solver is built from the guessing forger, and its running time is not proved.
          ((adversary.toAggregate.toGroup.guess Scalar g1).toPop Scalar) q) +
        -- The second term of that bound is `(q + 4 * qD + 1) / r`.
        ((q + 4 * qD + 1 : ℕ) : ℝ≥0∞) * (Fr.modulus : ℝ≥0∞)⁻¹) :=
  (depositForgeAdvantage_le_multiByteForgeAdvantage adversary).trans
    (Deposit.multiByteForgeAdvantage_le_coCdhAdvantage adversary.toAggregate hq0 hchar
      ((depositHashCallBound_iff adversary q qD).mp hq))

end EthLib.Consensus.LightClientForgery
