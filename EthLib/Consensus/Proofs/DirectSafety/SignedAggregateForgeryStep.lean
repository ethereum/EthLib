module

public import EthLib.Consensus.Proofs.DirectSafety.SignedAggregateForgery
public import VCVio.OracleComp.QueryTracking.LoggingOracle.Core
import VCVio.OracleComp.SimSemantics.StateT.StateSeparating

/-!
# Proofs: an aggregate call of two runs that wins at the oracle's hashes gives a forger

A forger that outputs two runs from a Phase 0 deposit genesis rarely has an aggregate call that wins.

The step to a forgery hashes each listed call's message and each of its keys' deposit pairs.

Source: the proof-of-possession scheme of draft-irtf-cfrg-bls-signature-04, §3.3.
-/

@[expose] public section

namespace EthLib.Consensus.DirectSafety

open OracleComp OracleSpec ENNReal Base
open EthLib.Cryptography.Bls EthLib.Cryptography.Bls.Security

open scoped Classical

variable {preset : Preset} {n : ℕ}

/-- A forger that outputs two runs from a Phase 0 deposit genesis; the step replaces its call. -/
structure TwoRunsAggregateOnlyAdversary (preset : Preset) (n : ℕ) where
  /-- The forger's run. -/
  main : (Fin n → ByteArray) →
    OracleComp (Deposit.MultiByteSpec n DepositPayload) (TwoRunsAggregateForgery preset)

/-- The run of the forger in the game for the secret scalars `a`, from the empty state. -/
noncomputable def TwoRunsAggregateOnlyAdversary.runAt
    (adversary : TwoRunsAggregateOnlyAdversary preset n) (a : Fin n → Scalar) :
    ProbComp (TwoRunsAggregateForgery preset ×
      Deposit.MultiState n Scalar G1Sub DepositPayload ByteArray) :=
  (simulateQ (Deposit.multiImpl g2 a fun j => a j • g1)
    (Deposit.multiEncodedMain adversary.main fun j => a j • g1)).run Deposit.MultiState.init

/-- Every run of the forger makes at most `q` message hash calls and `qD` deposit hash calls. -/
def TwoRunsAggregateOnlyHashCallBound (adversary : TwoRunsAggregateOnlyAdversary preset n)
    (q qD : ℕ) : Prop :=
  ∀ a, ∀ z ∈ support (adversary.runAt a), z.2.msg.calls ≤ q ∧ z.2.dep.calls ≤ qD

/-- The decoded keys of a call with their deposit payloads and signatures, as verification reads
them. -/
noncomputable def TwoRunsAggregateForgery.depositPairs (f : TwoRunsAggregateForgery preset)
    (call : Array BLSPubkey × ByteArray × BLSSignature) : List (G1Sub × DepositPayload × G2Sub) :=
  Deposit.decodeDepositKeys ({ f with call := call } : TwoRunsAggregateForgery preset).toDepositAggregate.1

/-- One hash call for a call's message, then one for the deposit pair of each of its decoded keys.
-/
noncomputable def hashAggregateCall (f : TwoRunsAggregateForgery preset)
    (call : Array BLSPubkey × ByteArray × BLSSignature) :
    OracleComp (Deposit.MultiByteSpec n DepositPayload) (ByteArray × List ByteArray) := do
  let h ← query (spec := Deposit.MultiByteSpec n DepositPayload) (.inr (.inl (.inl call.2.1)))
  let hs ← (f.depositPairs call).mapM fun k =>
    query (spec := Deposit.MultiByteSpec n DepositPayload)
      (.inr (.inl (.inr (G1Sub.encode k.1, k.2.1))))
  return (h, hs)

/-- The oracle's message hash, read from the table of a state; zero for a message not in it. -/
noncomputable def msgTableHash (st : Deposit.MultiState n Scalar G1Sub DepositPayload ByteArray)
    (message : ByteArray) : G2Sub :=
  scalarLookup message st.msg.table • g2

/-- The oracle's hashes of a call's deposit pairs, read from the table of a state. -/
noncomputable def depTableHashes (st : Deposit.MultiState n Scalar G1Sub DepositPayload ByteArray)
    (pairs : List (G1Sub × DepositPayload × G2Sub)) : List G2Sub :=
  pairs.map fun k => scalarLookup (k.1, k.2.1) st.dep.table • g2

/-- Whether some aggregate call of the runs wins at the oracle's hashes in a state. -/
def WinsAtTable (f : TwoRunsAggregateForgery preset) (pks : Fin n → ByteArray)
    (st : Deposit.MultiState n Scalar G1Sub DepositPayload ByteArray) : Prop :=
  ∃ call, ({ f with call := call } : TwoRunsAggregateForgery preset).Wins pks st.msg.signed
    (msgTableHash st call.2.1) (depTableHashes st (f.depositPairs call))

/-- The game for the secret scalars `a`: the forger's runs, then the hashes of each listed call.

It records whether some aggregate call of the runs wins at the oracle's hashes. -/
noncomputable def twoRunsAggregateFailExperimentAt
    (adversary : TwoRunsAggregateOnlyAdversary preset n)
    (calls : TwoRunsAggregateForgery preset → List (Array BLSPubkey × ByteArray × BLSSignature))
    (a : Fin n → Scalar) :
    ProbComp (Bool × Deposit.MultiState n Scalar G1Sub DepositPayload ByteArray) :=
  (fun z => (decide (WinsAtTable z.1 (fun j => G1Sub.encode (a j • g1)) z.2), z.2)) <$>
    (simulateQ (Deposit.multiImpl g2 a fun j => a j • g1)
      (Deposit.multiEncodedMain (fun pks => do
        let f ← adversary.main pks
        let _ ← (calls f).mapM (hashAggregateCall f)
        return f) fun j => a j • g1)).run Deposit.MultiState.init

/-- The game draws the secret scalars uniformly, zero included. -/
noncomputable def twoRunsAggregateFailExperiment
    (adversary : TwoRunsAggregateOnlyAdversary preset n)
    (calls : TwoRunsAggregateForgery preset → List (Array BLSPubkey × ByteArray × BLSSignature)) :
    ProbComp (Bool × Deposit.MultiState n Scalar G1Sub DepositPayload ByteArray) := do
  let a ← $ᵗ (Fin n → Scalar)
  twoRunsAggregateFailExperimentAt adversary calls a

/-- The probability that some aggregate call of the runs wins at the oracle's hashes. -/
noncomputable def twoRunsAggregateFailProbability
    (adversary : TwoRunsAggregateOnlyAdversary preset n)
    (calls : TwoRunsAggregateForgery preset → List (Array BLSPubkey × ByteArray × BLSSignature)) :
    ℝ≥0∞ :=
  Pr{let z ← twoRunsAggregateFailExperiment adversary calls}[z.1 = true]

/-! ## The forger that finds the winning call -/

/-- The message signing requests of a log of the game's queries, in order. -/
def depositSignRequests (log : QueryLog (Deposit.MultiByteSpec n DepositPayload)) :
    List (Fin n × ByteArray) :=
  log.filterMap fun entry => match entry.1 with
    | .inr (.inr (j, .inl m)) => some (j, m)
    | _ => none

/-- The forger's runs and the log of its queries, then the hashes of the listed calls. -/
noncomputable def TwoRunsAggregateOnlyAdversary.logged
    (adversary : TwoRunsAggregateOnlyAdversary preset n)
    (calls : TwoRunsAggregateForgery preset → List (Array BLSPubkey × ByteArray × BLSSignature))
    (pks : Fin n → ByteArray) :
    OracleComp (Deposit.MultiByteSpec n DepositPayload)
      ((TwoRunsAggregateForgery preset × QueryLog (Deposit.MultiByteSpec n DepositPayload)) ×
        List (ByteArray × List ByteArray)) := do
  let p ← OracleComp.withQueryLog (adversary.main pks)
  let hashes ← (calls p.1).mapM (hashAggregateCall p.1)
  return (p, hashes)

/-- Whether a listed call wins with its decoded hashes and the logged requests. -/
noncomputable def aggregateEntryWins (pks : Fin n → ByteArray) (signed : List (Fin n × ByteArray))
    (f : TwoRunsAggregateForgery preset)
    (entry : (Array BLSPubkey × ByteArray × BLSSignature) × ByteArray × List ByteArray) : Bool :=
  decide (({ f with call := entry.1 } : TwoRunsAggregateForgery preset).Wins pks signed
    ((decodeSignature entry.2.1).getD 0) (entry.2.2.map fun h => (decodeSignature h).getD 0))

/-- The forger's runs with the first listed call that wins, or any call if none. -/
noncomputable def pickAggregateCall (pks : Fin n → ByteArray)
    (calls : TwoRunsAggregateForgery preset → List (Array BLSPubkey × ByteArray × BLSSignature))
    (x : (TwoRunsAggregateForgery preset × QueryLog (Deposit.MultiByteSpec n DepositPayload)) ×
      List (ByteArray × List ByteArray)) : TwoRunsAggregateForgery preset :=
  { x.1.1 with
    call := ((((calls x.1.1).zip x.2).find?
      (aggregateEntryWins pks (depositSignRequests x.1.2) x.1.1)).map Prod.fst).getD default }

/-- The forger that hashes each listed call's message and deposit pairs and outputs the first that
wins. -/
noncomputable def TwoRunsAggregateOnlyAdversary.withCalls
    (adversary : TwoRunsAggregateOnlyAdversary preset n)
    (calls : TwoRunsAggregateForgery preset → List (Array BLSPubkey × ByteArray × BLSSignature)) :
    TwoRunsAggregateAdversary preset n where
  main pks := pickAggregateCall pks calls <$> adversary.logged calls pks

/-! ## What the game records -/

/-- Forgetting the log, the logged run is the forger's run followed by the listed hash calls. -/
private theorem map_logged (adversary : TwoRunsAggregateOnlyAdversary preset n)
    (calls : TwoRunsAggregateForgery preset → List (Array BLSPubkey × ByteArray × BLSSignature))
    (pks : Fin n → ByteArray) :
    (fun x => x.1.1) <$> adversary.logged calls pks = (do
      let f ← adversary.main pks
      let _ ← (calls f).mapM (hashAggregateCall f)
      return f) := by
  unfold TwoRunsAggregateOnlyAdversary.logged
  conv_rhs => rw [← loggingOracle.fst_map_run_simulateQ (adversary.main pks), bind_map_left]
  simp only [map_bind, bind_pure_comp, Functor.map_map]
  rfl

/-- Coins lifted into the game leave its state alone. -/
private theorem run_multiImpl_liftM (a : Fin n → Scalar) {α : Type} (p : ProbComp α)
    (st : Deposit.MultiState n Scalar G1Sub DepositPayload ByteArray) :
    (simulateQ (Deposit.multiImpl g2 a fun j => a j • g1)
        (liftM p : OracleComp (Deposit.MultiGroupSpec n DepositPayload) α)).run st =
      (·, st) <$> p := by
  rw [← OracleComp.liftComp_eq_liftM]
  refine QueryImpl.Stateful.simulateQ_liftComp_run_of_query _ (fun t s => ?_) p st
  rw [liftComp_query]
  change (simulateQ (Deposit.multiImpl g2 a fun j => a j • g1)
    (liftM ((Deposit.MultiGroupSpec n DepositPayload).query (.inl t)))).run s = _
  rw [simulateQ_spec_query]
  rfl

/-- A message hash call of the game keeps the signed list. -/
private theorem signed_of_mem_support_multiHash {m : ByteArray}
    {st : Deposit.MultiState n Scalar G1Sub DepositPayload ByteArray}
    {w : G2Sub × Deposit.MultiState n Scalar G1Sub DepositPayload ByteArray}
    (hw : w ∈ support ((Deposit.multiOnMsg (multiHash (n := n) (F := Scalar) g2 m)).run st)) :
    w.2.msg.signed = st.msg.signed := by
  change w ∈ support ((fun z => (z.1, { st with msg := z.2 })) <$>
    ((fun z => (z.1, { st.msg with table := z.2.table, calls := z.2.calls })) <$>
      hash g2 m ⟨st.msg.table, [], st.msg.calls⟩)) at hw
  simp only [support_map, Set.mem_image] at hw
  obtain ⟨_, ⟨z, -, rfl⟩, rfl⟩ := hw
  rfl

/-- A message signing request of the game is added to the signed list. -/
private theorem signed_of_mem_support_multiSign {a : Fin n → Scalar} {j : Fin n} {m : ByteArray}
    {st : Deposit.MultiState n Scalar G1Sub DepositPayload ByteArray}
    {w : G2Sub × Deposit.MultiState n Scalar G1Sub DepositPayload ByteArray}
    (hw : w ∈ support ((Deposit.multiOnMsg (multiSign (n := n) g2 a (j, m))).run st)) :
    w.2.msg.signed = st.msg.signed ++ [(j, m)] := by
  change w ∈ support ((fun z => (z.1, { st with msg := z.2 })) <$>
    ((fun z => (a j • z.1, { z.2 with signed := z.2.signed ++ [(j, m)] })) <$>
      ((fun z => (z.1, { st.msg with table := z.2.table, calls := z.2.calls })) <$>
        hash g2 m ⟨st.msg.table, [], st.msg.calls⟩))) at hw
  simp only [support_map, Set.mem_image] at hw
  obtain ⟨_, ⟨_, ⟨z, -, rfl⟩, rfl⟩, rfl⟩ := hw
  rfl

/-- A deposit hash call of the game keeps the message part of the state. -/
private theorem msg_of_mem_support_multiDepHash {p : G1Sub × DepositPayload}
    {st : Deposit.MultiState n Scalar G1Sub DepositPayload ByteArray}
    {w : G2Sub × Deposit.MultiState n Scalar G1Sub DepositPayload ByteArray}
    (hw : w ∈ support ((Deposit.multiDepHash (n := n) (F := Scalar) (M := ByteArray) g2 p).run
      st)) : w.2.msg = st.msg := by
  change w ∈ support ((fun z => (z.1, { st with dep := z.2 })) <$> hash g2 p st.dep) at hw
  simp only [support_map, Set.mem_image] at hw
  obtain ⟨z, -, rfl⟩ := hw
  rfl

/-- One query of the game adds its message signing request to the signed list. -/
private theorem signed_of_mem_support_query (a : Fin n → Scalar)
    (t : (Deposit.MultiByteSpec n DepositPayload).Domain) (c : List ((ByteArray × DepositPayload) × Scalar))
    (st : Deposit.MultiState n Scalar G1Sub DepositPayload ByteArray)
    {w : ((Deposit.MultiByteSpec n DepositPayload).Range t × List ((ByteArray × DepositPayload) × Scalar)) ×
      Deposit.MultiState n Scalar G1Sub DepositPayload ByteArray}
    (hw : w ∈ support ((simulateQ (Deposit.multiImpl g2 a fun j => a j • g1)
      ((simulateQ (Deposit.multiEncodingImpl n DepositPayload)
        (query (spec := Deposit.MultiByteSpec n DepositPayload) t)).run c)).run st)) :
    w.2.msg.signed = st.msg.signed ++ depositSignRequests [⟨t, w.1.1⟩] := by
  rcases t with k | (m | p) | ⟨j, m | d⟩
  · simp [Deposit.multiEncodingImpl, Deposit.multiImpl] at hw
    obtain ⟨x, b, hb, rfl⟩ := hw
    change (x, b) ∈ support ((fun y : Fin (k + 1) => (y, st)) <$>
      (query (spec := unifSpec) k : ProbComp (Fin (k + 1)))) at hb
    simp only [support_map, Set.mem_image, Prod.mk.injEq] at hb
    obtain ⟨_, -, -, rfl⟩ := hb
    simp [depositSignRequests]
  · simp [Deposit.multiEncodingImpl, Deposit.multiImpl] at hw
    obtain ⟨_, b, hb, rfl⟩ := hw
    simpa [depositSignRequests] using signed_of_mem_support_multiHash hb
  · simp [Deposit.multiEncodingImpl, StateT.run] at hw
    split at hw
    · simp only [simulateQ_map, simulateQ_spec_query] at hw
      change w ∈ support (StateT.run (_ <$> Deposit.multiDepHash g2 _) st) at hw
      rw [StateT.run_map, support_map] at hw
      obtain ⟨z, hz, rfl⟩ := hw
      simp [depositSignRequests, msg_of_mem_support_multiDepHash hz]
    · split at hw
      · simp only [simulateQ_pure] at hw
        change w ∈ support (StateT.run (pure _ : StateT
          (Deposit.MultiState n Scalar G1Sub DepositPayload ByteArray) ProbComp
          (ByteArray × List ((ByteArray × DepositPayload) × Scalar))) st) at hw
        rw [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hw
        subst hw
        simp [depositSignRequests]
      · simp only [simulateQ_map] at hw
        change w ∈ support (StateT.run (_ <$> simulateQ (Deposit.multiImpl g2 a fun j => a j • g1)
          (liftM ($ᵗ Scalar : ProbComp Scalar) :
            OracleComp (Deposit.MultiGroupSpec n DepositPayload) Scalar)) st) at hw
        rw [StateT.run_map, run_multiImpl_liftM, support_map, support_map] at hw
        obtain ⟨_, ⟨_, -, rfl⟩, rfl⟩ := hw
        simp [depositSignRequests]
  · simp [Deposit.multiEncodingImpl, Deposit.multiImpl] at hw
    obtain ⟨_, b, hb, rfl⟩ := hw
    simpa [depositSignRequests] using signed_of_mem_support_multiSign hb
  · simp [Deposit.multiEncodingImpl, Deposit.multiImpl] at hw
    obtain ⟨_, b, hb, rfl⟩ := hw
    change _ ∈ support ((fun z => (a j • z.1, z.2)) <$>
      (Deposit.multiDepHash g2 (a j • g1, d)).run st) at hb
    simp only [support_map, Set.mem_image, Prod.mk.injEq] at hb
    obtain ⟨z, hz, -, rfl⟩ := hb
    simp [depositSignRequests, msg_of_mem_support_multiDepHash hz]

/-- A logged run of the game adds the logged message signing requests to the signed list. -/
private theorem signed_of_mem_support_withQueryLog (a : Fin n → Scalar) {α : Type}
    (oa : OracleComp (Deposit.MultiByteSpec n DepositPayload) α)
    (c : List ((ByteArray × DepositPayload) × Scalar))
    (st : Deposit.MultiState n Scalar G1Sub DepositPayload ByteArray)
    {z : ((α × QueryLog (Deposit.MultiByteSpec n DepositPayload)) ×
      List ((ByteArray × DepositPayload) × Scalar)) ×
        Deposit.MultiState n Scalar G1Sub DepositPayload ByteArray}
    (hz : z ∈ support ((simulateQ (Deposit.multiImpl g2 a fun j => a j • g1)
      ((simulateQ (Deposit.multiEncodingImpl n DepositPayload) oa.withQueryLog).run c)).run st)) :
    z.2.msg.signed = st.msg.signed ++ depositSignRequests z.1.1.2 := by
  induction oa using OracleComp.inductionOn generalizing c st z with
  | pure x =>
    simp at hz
    subst hz
    simp [depositSignRequests]
  | query_bind t k ih =>
    rw [withQueryLog_bind, withQueryLog_query, bind_assoc] at hz
    simp only [pure_bind, simulateQ_bind, simulateQ_map, StateT.run_bind, StateT.run_map,
      support_bind, support_map, Set.mem_iUnion, Set.mem_image] at hz
    obtain ⟨w, hw, v, hv, rfl⟩ := hz
    rw [ih w.1.1 w.1.2 w.2 hv, signed_of_mem_support_query a t c st hw, List.append_assoc]
    rw [show (Prod.map id (fun x => [⟨t, w.1.1⟩] ++ x) v.1.1).2 = [⟨t, w.1.1⟩] ++ v.1.1.2 from rfl]
    unfold depositSignRequests
    rw [List.filterMap_append]

/-- The deposit hash calls of a list in the group game. -/
private noncomputable def groupDepQueries (l : List (G1Sub × DepositPayload × G2Sub)) :
    OracleComp (Deposit.MultiGroupSpec n DepositPayload) (List G2Sub) :=
  l.mapM fun k => query (spec := Deposit.MultiGroupSpec n DepositPayload) (.inr (.inl (.inr (k.1, k.2.1))))

/-- The hash calls of a listed call in the group game. -/
private noncomputable def groupHashAggregateCall (f : TwoRunsAggregateForgery preset)
    (call : Array BLSPubkey × ByteArray × BLSSignature) :
    OracleComp (Deposit.MultiGroupSpec n DepositPayload) (G2Sub × List G2Sub) := do
  let h ← query (spec := Deposit.MultiGroupSpec n DepositPayload) (.inr (.inl (.inl call.2.1)))
  let hs ← groupDepQueries (f.depositPairs call)
  return (h, hs)

/-- The byte deposit hash calls of encoded keys pass to the group game and keep the cache. -/
private theorem run_simulateQ_depQueries (l : List (G1Sub × DepositPayload × G2Sub))
    (c : List ((ByteArray × DepositPayload) × Scalar)) :
    (simulateQ (Deposit.multiEncodingImpl n DepositPayload) (l.mapM fun k =>
        query (spec := Deposit.MultiByteSpec n DepositPayload)
          (.inr (.inl (.inr (G1Sub.encode k.1, k.2.1)))))).run c =
      (fun hs => (hs.map G2Sub.encode, c)) <$> groupDepQueries l := by
  induction l generalizing c with
  | nil => simp [groupDepQueries]
  | cons k rest ih =>
    simp only [List.mapM_cons, simulateQ_bind, simulateQ_pure, StateT.run_bind, StateT.run_pure,
      ih]
    done

/-! ## The bound -/

/-- **An aggregate call of two runs rarely wins at the oracle's hashes.**

Within `q` and `qD` hash calls, `H` listed calls and `K` listed keys, the bound is the deposit
game's at `q + H + 1` and `qD + 2 * K`. -/
theorem twoRunsAggregateFailProbability_le_coCdhAdvantage [NeZero n]
    (adversary : TwoRunsAggregateOnlyAdversary preset n)
    (calls : TwoRunsAggregateForgery preset → List (Array BLSPubkey × ByteArray × BLSSignature))
    -- The list of each output holds every aggregate call of its runs.
    (hcalls : ∀ a, ∀ z ∈ support (adversary.runAt a), ∀ call,
      call ∈ aggregateCalls (z.1.shared.append z.1.left) ∪
        aggregateCalls (z.1.shared.append z.1.right) → call ∈ calls z.1)
    {q qD H K : ℕ} (hq : TwoRunsAggregateOnlyHashCallBound adversary q qD)
    -- The list has at most `H` calls, with `K` keys in all.
    (hH : ∀ a, ∀ z ∈ support (adversary.runAt a), (calls z.1).length ≤ H ∧
      ((calls z.1).map fun call => call.1.size).sum ≤ K)
    (hchar : 2 * (qD + 2 * K) + 1 ≤ Fr.modulus) :
    twoRunsAggregateFailProbability adversary calls ≤
      n * ((q + H + 1 : ℕ) * coCdhAdvantage Scalar g1 g2
        (Pop.reduction (F := Scalar) g2
          (((adversary.withCalls calls).toMultiDeposit.toGroup.guess Scalar g1).toPop Scalar)
          (q + H + 1)) +
        ((q + H + 1 + 4 * (qD + 2 * K) + 1 : ℕ) : ℝ≥0∞) * (Fr.modulus : ℝ≥0∞)⁻¹) := by
  sorry

end EthLib.Consensus.DirectSafety
