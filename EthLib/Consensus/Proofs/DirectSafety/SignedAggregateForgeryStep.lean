module

public import EthLib.Consensus.Proofs.DirectSafety.AttestationCalls
public import EthLib.Consensus.Proofs.DirectSafety.SignedAggregateForgery
public import EthLib.Cryptography.Proofs.Bls.Security.MultiDepositLog
import EthLib.Base.Proofs.ListFind

/-!
# Proofs: a listed aggregate call of two runs that wins at the oracle's hashes gives a forger

Unless co-CDH is easy, a listed aggregate call of two runs rarely wins at the oracle's hashes.

So does any aggregate call of the runs, when the list holds each of them.

A replay of the blocks of the runs lists their aggregate calls, so a bound on the blocks suffices.

Source: after the proof-of-possession scheme of draft-irtf-cfrg-bls-signature-04, §3.3:
https://datatracker.ietf.org/doc/html/draft-irtf-cfrg-bls-signature-04#section-3.3
-/

@[expose] public section

namespace EthLib.Consensus.DirectSafety

open OracleComp OracleSpec ENNReal Base
open EthLib.Cryptography.Bls EthLib.Cryptography.Bls.Security

open scoped Classical

variable {preset : Preset} {n : ℕ}

/-- A forger that outputs two runs from a Phase 0 deposit genesis; its own call is ignored. -/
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

/-- The decoded keys of a call with their deposit payloads, as the game's verification reads them.
-/
noncomputable def TwoRunsAggregateForgery.depositPairs (f : TwoRunsAggregateForgery preset)
    (call : Array BLSPubkey × ByteArray × BLSSignature) : List (G1Sub × DepositPayload × G2Sub) :=
  Deposit.decodeDepositKeys
    ({ f with call := call } : TwoRunsAggregateForgery preset).toDepositAggregate.1

/-- One hash call for a call's message, then one for the deposit pair of each of its decoded keys.
-/
noncomputable def TwoRunsAggregateForgery.hashCall (f : TwoRunsAggregateForgery preset)
    (call : Array BLSPubkey × ByteArray × BLSSignature) :
    OracleComp (Deposit.MultiByteSpec n DepositPayload) (ByteArray × List ByteArray) := do
  let h ← query (spec := Deposit.MultiByteSpec n DepositPayload) (.inr (.inl (.inl call.2.1)))
  let hs ← (f.depositPairs call).mapM fun k =>
    query (spec := Deposit.MultiByteSpec n DepositPayload)
      (.inr (.inl (.inr (G1Sub.encode k.1, k.2.1))))
  return (h, hs)

/-- The oracle's hashes of a call's deposit pairs, read from the table of a state. -/
noncomputable def depTableHashes (st : Deposit.MultiState n Scalar G1Sub DepositPayload ByteArray)
    (pairs : List (G1Sub × DepositPayload × G2Sub)) : List G2Sub :=
  pairs.map fun k => scalarLookup (k.1, k.2.1) st.dep.table • g2

/-- Whether some listed call wins at the hashes in the tables of a state.

The call is an aggregate call of the runs and names an honest key that never signed its message.

Its deposits pass the byte check, and its aggregate passes the byte fast aggregate check. -/
def TwoRunsAggregateForgery.WinsAtTable (f : TwoRunsAggregateForgery preset)
    (calls : List (Array BLSPubkey × ByteArray × BLSSignature)) (pks : Fin n → ByteArray)
    (st : Deposit.MultiState n Scalar G1Sub DepositPayload ByteArray) : Prop :=
  ∃ call ∈ calls, ({ f with call := call } : TwoRunsAggregateForgery preset).Wins pks
    st.msg.signed (st.msg.tableHash g2 call.2.1) (depTableHashes st (f.depositPairs call))

/-- Whether some aggregate call of the runs wins at the hashes in the tables of a state.

A message or deposit pair left out of the tables reads the zero scalar's hash, the identity. -/
def TwoRunsAggregateForgery.AnyWinsAtTable (f : TwoRunsAggregateForgery preset)
    (pks : Fin n → ByteArray)
    (st : Deposit.MultiState n Scalar G1Sub DepositPayload ByteArray) : Prop :=
  ∃ call, ({ f with call := call } : TwoRunsAggregateForgery preset).Wins pks st.msg.signed
    (st.msg.tableHash g2 call.2.1) (depTableHashes st (f.depositPairs call))

/-- A winning aggregate call of the runs is a listed call that wins, if the list holds every one.
-/
theorem TwoRunsAggregateForgery.winsAtTable_of_wins {f : TwoRunsAggregateForgery preset}
    {calls : List (Array BLSPubkey × ByteArray × BLSSignature)} {pks : Fin n → ByteArray}
    {st : Deposit.MultiState n Scalar G1Sub DepositPayload ByteArray}
    (hcalls : ∀ call, call ∈ aggregateCalls (f.shared.append f.left) ∪
      aggregateCalls (f.shared.append f.right) → call ∈ calls)
    {call : Array BLSPubkey × ByteArray × BLSSignature}
    (hw : ({ f with call := call } : TwoRunsAggregateForgery preset).Wins pks st.msg.signed
      (st.msg.tableHash g2 call.2.1) (depTableHashes st (f.depositPairs call))) :
    f.WinsAtTable calls pks st :=
  ⟨call, hcalls call hw.1, hw⟩

/-- The game for the secret scalars `a`: the forger's runs, then the hashes of each listed call.

It records whether the event holds for the runs, the honest keys and the final state. -/
noncomputable def twoRunsAggregateFailExperimentAt
    (adversary : TwoRunsAggregateOnlyAdversary preset n)
    (calls : TwoRunsAggregateForgery preset → List (Array BLSPubkey × ByteArray × BLSSignature))
    (event : TwoRunsAggregateForgery preset → (Fin n → ByteArray) →
      Deposit.MultiState n Scalar G1Sub DepositPayload ByteArray → Prop)
    (a : Fin n → Scalar) :
    ProbComp (Bool × Deposit.MultiState n Scalar G1Sub DepositPayload ByteArray) :=
  (fun z => (decide (event z.1 (fun j => G1Sub.encode (a j • g1)) z.2), z.2)) <$>
    (simulateQ (Deposit.multiImpl g2 a fun j => a j • g1)
      (Deposit.multiEncodedMain (fun pks => do
        let f ← adversary.main pks
        let _ ← (calls f).mapM f.hashCall
        return f) fun j => a j • g1)).run Deposit.MultiState.init

/-- The game draws the secret scalars uniformly, zero included. -/
noncomputable def twoRunsAggregateFailExperiment
    (adversary : TwoRunsAggregateOnlyAdversary preset n)
    (calls : TwoRunsAggregateForgery preset → List (Array BLSPubkey × ByteArray × BLSSignature))
    (event : TwoRunsAggregateForgery preset → (Fin n → ByteArray) →
      Deposit.MultiState n Scalar G1Sub DepositPayload ByteArray → Prop) :
    ProbComp (Bool × Deposit.MultiState n Scalar G1Sub DepositPayload ByteArray) := do
  let a ← $ᵗ (Fin n → Scalar)
  twoRunsAggregateFailExperimentAt adversary calls event a

/-- The probability that some listed call wins at the oracle's hashes. -/
noncomputable def twoRunsAggregateFailProbability
    (adversary : TwoRunsAggregateOnlyAdversary preset n)
    (calls : TwoRunsAggregateForgery preset → List (Array BLSPubkey × ByteArray × BLSSignature)) :
    ℝ≥0∞ :=
  Pr{let z ← twoRunsAggregateFailExperiment adversary calls
        (fun f => f.WinsAtTable (calls f))}[z.1 = true]

/-- The probability that some aggregate call of the runs wins at the oracle's hashes.

The game hashes the listed calls, and a call left out of the list reads the zero scalar's hashes.
-/
noncomputable def twoRunsAggregateAnyFailProbability
    (adversary : TwoRunsAggregateOnlyAdversary preset n)
    (calls : TwoRunsAggregateForgery preset → List (Array BLSPubkey × ByteArray × BLSSignature)) :
    ℝ≥0∞ :=
  Pr{let z ← twoRunsAggregateFailExperiment adversary calls
        TwoRunsAggregateForgery.AnyWinsAtTable}[z.1 = true]

/-! ## The forger that finds the winning call -/

/-- The forger's runs and the log of its queries, then the hashes of the listed calls. -/
noncomputable def TwoRunsAggregateOnlyAdversary.logged
    (adversary : TwoRunsAggregateOnlyAdversary preset n)
    (calls : TwoRunsAggregateForgery preset → List (Array BLSPubkey × ByteArray × BLSSignature))
    (pks : Fin n → ByteArray) :
    OracleComp (Deposit.MultiByteSpec n DepositPayload)
      ((TwoRunsAggregateForgery preset × QueryLog (Deposit.MultiByteSpec n DepositPayload)) ×
        List (ByteArray × List ByteArray)) := do
  let p ← OracleComp.withQueryLog (adversary.main pks)
  let hashes ← (calls p.1).mapM p.1.hashCall
  return (p, hashes)

/-- Whether a listed call wins with its decoded hashes and the logged requests. -/
noncomputable def TwoRunsAggregateOnlyAdversary.entryWins (pks : Fin n → ByteArray)
    (signed : List (Fin n × ByteArray))
    (f : TwoRunsAggregateForgery preset)
    (entry : (Array BLSPubkey × ByteArray × BLSSignature) × ByteArray × List ByteArray) : Bool :=
  decide (({ f with call := entry.1 } : TwoRunsAggregateForgery preset).Wins pks signed
    ((decodeSignature entry.2.1).getD 0) (entry.2.2.map fun h => (decodeSignature h).getD 0))

/-- The forger's runs with the first listed call that wins, or the default call if none does.
-/
noncomputable def TwoRunsAggregateOnlyAdversary.pickCall (pks : Fin n → ByteArray)
    (calls : TwoRunsAggregateForgery preset → List (Array BLSPubkey × ByteArray × BLSSignature))
    (x : (TwoRunsAggregateForgery preset × QueryLog (Deposit.MultiByteSpec n DepositPayload)) ×
      List (ByteArray × List ByteArray)) : TwoRunsAggregateForgery preset :=
  { x.1.1 with
    call := ((((calls x.1.1).zip x.2).find?
      (TwoRunsAggregateOnlyAdversary.entryWins pks
        (Deposit.MultiByteSpec.signRequests x.1.2) x.1.1)).map
        Prod.fst).getD default }

/-- The forger that hashes each listed call and its deposit pairs, then outputs the first winner.
-/
noncomputable def TwoRunsAggregateOnlyAdversary.withCalls
    (adversary : TwoRunsAggregateOnlyAdversary preset n)
    (calls : TwoRunsAggregateForgery preset → List (Array BLSPubkey × ByteArray × BLSSignature)) :
    TwoRunsAggregateAdversary preset n where
  main pks := TwoRunsAggregateOnlyAdversary.pickCall pks calls <$> adversary.logged calls pks

/-! ## What the game records -/

/-- Forgetting the log, the logged run is the forger's run followed by the listed hash calls. -/
private theorem map_logged (adversary : TwoRunsAggregateOnlyAdversary preset n)
    (calls : TwoRunsAggregateForgery preset → List (Array BLSPubkey × ByteArray × BLSSignature))
    (pks : Fin n → ByteArray) :
    (fun x => x.1.1) <$> adversary.logged calls pks = (do
      let f ← adversary.main pks
      let _ ← (calls f).mapM f.hashCall
      return f) := by
  unfold TwoRunsAggregateOnlyAdversary.logged
  conv_rhs => rw [← loggingOracle.fst_map_run_simulateQ (adversary.main pks), bind_map_left]
  simp only [map_bind, bind_pure_comp, Functor.map_map]
  rfl

/-- The hash calls of a listed call in the group game. -/
private noncomputable def groupHashAggregateCall (f : TwoRunsAggregateForgery preset)
    (call : Array BLSPubkey × ByteArray × BLSSignature) :
    OracleComp (Deposit.MultiGroupSpec n DepositPayload) (G2Sub × List G2Sub) := do
  let h ← query (spec := Deposit.MultiGroupSpec n DepositPayload) (.inr (.inl (.inl call.2.1)))
  let hs ← Deposit.depQueries (f.depositPairs call)
  return (h, hs)

/-- The byte hash calls of the listed calls pass to the group game and keep the cache. -/
private theorem run_simulateQ_hashCalls (f : TwoRunsAggregateForgery preset)
    (l : List (Array BLSPubkey × ByteArray × BLSSignature))
    (c : List ((ByteArray × DepositPayload) × Scalar)) :
    (simulateQ (Deposit.multiEncodingImpl n DepositPayload)
        (l.mapM (f.hashCall (n := n)))).run c =
      (fun r => (r.map fun x => (G2Sub.encode x.1, x.2.map G2Sub.encode), c)) <$>
        l.mapM (groupHashAggregateCall f) := by
  induction l generalizing c with
  | nil => simp
  | cons call rest ih =>
    simp only [List.mapM_cons, simulateQ_bind, simulateQ_pure, StateT.run_bind, StateT.run_pure,
      ih, TwoRunsAggregateForgery.hashCall, groupHashAggregateCall]
    rw [Deposit.run_simulateQ_msgQuery, bind_map_left]
    simp only [Deposit.run_simulateQ_depQueries, bind_map_left, map_bind, map_pure, List.map_cons,
      bind_assoc, pure_bind]
    rfl

/-- The hash calls of the listed calls in the group game answer their final table entries.

The tables only grow, and the signed list is kept.

Each listed call adds one message hash call, and each deposit pair one deposit hash call. -/
private theorem mem_support_groupHashAggregateCalls (a : Fin n → Scalar)
    (f : TwoRunsAggregateForgery preset) :
    ∀ (l : List (Array BLSPubkey × ByteArray × BLSSignature))
      (st : Deposit.MultiState n Scalar G1Sub DepositPayload ByteArray)
      {p : List (G2Sub × List G2Sub) × Deposit.MultiState n Scalar G1Sub DepositPayload ByteArray},
      p ∈ support ((simulateQ (Deposit.multiImpl g2 a fun j => a j • g1)
        (l.mapM (groupHashAggregateCall f))).run st) →
      p.1 = l.map (fun call =>
        (p.2.msg.tableHash g2 call.2.1, depTableHashes p.2 (f.depositPairs call))) ∧
      (∀ call ∈ l, (∃ i s, lookup call.2.1 p.2.msg.table = some (i, s)) ∧
        ∀ k ∈ f.depositPairs call, ∃ i s, lookup (k.1, k.2.1) p.2.dep.table = some (i, s)) ∧
      (∃ r, p.2.msg.table = st.msg.table ++ r) ∧ (∃ r, p.2.dep.table = st.dep.table ++ r) ∧
      p.2.msg.signed = st.msg.signed ∧ p.2.msg.calls = st.msg.calls + l.length ∧
      p.2.dep.calls = st.dep.calls + (l.map fun call => (f.depositPairs call).length).sum
  | [], st, p, hp => by
    simp at hp
    subst hp
    simp
  | call :: rest, st, p, hp => by
    simp only [List.mapM_cons, groupHashAggregateCall, simulateQ_bind, simulateQ_pure,
      StateT.run_bind, StateT.run_pure, support_bind, support_pure, Set.mem_iUnion,
      Set.mem_singleton_iff, bind_assoc, pure_bind] at hp
    obtain ⟨w1, hw1, w2, hw2, v, hv, rfl⟩ := hp
    obtain ⟨⟨i, s, hl, hw1v⟩, ⟨r1, hr1⟩, hs1, hc1, hd1⟩ := Deposit.mem_support_msgQuery a _ _ hw1
    obtain ⟨hw2v, hl2, ⟨r2, hr2⟩, hm2, hc2⟩ := Deposit.mem_support_depQueries a _ _ hw2
    obtain ⟨hv1, hvl, ⟨r3, hr3⟩, ⟨r4, hr4⟩, hvs, hvc, hvd⟩ :=
      mem_support_groupHashAggregateCalls a f rest w2.2 hv
    -- The entries read by this call stay in the final tables.
    have hlv : lookup call.2.1 v.2.msg.table = some (i, s) := by
      rw [hr3, hm2]
      exact lookup_append_of_some r3 hl
    have hdep : ∀ k ∈ f.depositPairs call, ∃ i s,
        lookup (k.1, k.2.1) w2.2.dep.table = some (i, s) ∧
          lookup (k.1, k.2.1) v.2.dep.table = some (i, s) := fun k hk => by
      obtain ⟨i', s', h'⟩ := hl2 k hk
      exact ⟨i', s', h', by rw [hr4]; exact lookup_append_of_some r4 h'⟩
    refine ⟨?_, fun c hc => ?_, ⟨r1 ++ r3, by rw [hr3, hm2, hr1, List.append_assoc]⟩,
      ⟨r2 ++ r4, by rw [hr4, hr2, hd1, List.append_assoc]⟩, by rw [hvs, hm2, hs1], ?_, ?_⟩
    · show (w1.1, w2.1) :: v.1 = _
      rw [List.map_cons, hv1]
      congr 1
      refine Prod.ext ?_ ?_
      · show w1.1 = scalarLookup call.2.1 v.2.msg.table • g2
        rw [hw1v, scalarLookup, hlv]
      · show w2.1 = depTableHashes v.2 (f.depositPairs call)
        rw [hw2v, depTableHashes]
        refine List.map_congr_left fun k hk => ?_
        obtain ⟨i', s', h1, h2⟩ := hdep k hk
        rw [scalarLookup, scalarLookup, h1, h2]
    · rcases List.mem_cons.mp hc with rfl | hc
      · exact ⟨⟨i, s, hlv⟩, fun k hk => by
          obtain ⟨i', s', -, h2⟩ := hdep k hk
          exact ⟨i', s', h2⟩⟩
      · exact hvl c hc
    · show v.2.msg.calls = st.msg.calls + (rest.length + 1)
      rw [hvc, hm2, hc1]
      omega
    · show v.2.dep.calls = st.dep.calls + ((f.depositPairs call).length +
        (rest.map fun call => (f.depositPairs call).length).sum)
      rw [hvd, hc2, hd1]
      omega

/-- An outcome of the logged run: a run of the forger, the logged requests, and the table hashes.
-/
private theorem mem_support_logged (adversary : TwoRunsAggregateOnlyAdversary preset n)
    (calls : TwoRunsAggregateForgery preset → List (Array BLSPubkey × ByteArray × BLSSignature))
    (a : Fin n → Scalar)
    {y : ((TwoRunsAggregateForgery preset × QueryLog (Deposit.MultiByteSpec n DepositPayload)) ×
      List (ByteArray × List ByteArray)) ×
        Deposit.MultiState n Scalar G1Sub DepositPayload ByteArray}
    (hy : y ∈ support ((simulateQ (Deposit.multiImpl g2 a fun j => a j • g1)
      (Deposit.multiEncodedMain (adversary.logged calls) fun j => a j • g1)).run
        Deposit.MultiState.init)) :
    ∃ st1, (y.1.1.1, st1) ∈ support (adversary.runAt a) ∧
      y.2.msg.signed = Deposit.MultiByteSpec.signRequests y.1.1.2 ∧
      y.1.2 = (calls y.1.1.1).map (fun c => (G2Sub.encode (y.2.msg.tableHash g2 c.2.1),
        (depTableHashes y.2 (y.1.1.1.depositPairs c)).map G2Sub.encode)) ∧
      (∀ c ∈ calls y.1.1.1, (∃ i s, lookup c.2.1 y.2.msg.table = some (i, s)) ∧
        ∀ k ∈ y.1.1.1.depositPairs c, ∃ i s, lookup (k.1, k.2.1) y.2.dep.table = some (i, s)) ∧
      y.2.msg.calls = st1.msg.calls + (calls y.1.1.1).length ∧
      y.2.dep.calls = st1.dep.calls +
        ((calls y.1.1.1).map fun c => (y.1.1.1.depositPairs c).length).sum := by
  unfold Deposit.multiEncodedMain TwoRunsAggregateOnlyAdversary.logged at hy
  rw [StateT.run'_eq] at hy
  simp only [simulateQ_bind, simulateQ_pure, StateT.run_bind, StateT.run_pure,
    run_simulateQ_hashCalls, bind_map_left, map_bind, map_pure, support_bind,
    support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hy
  obtain ⟨z1, hz1, p2, hp2, rfl⟩ := hy
  obtain ⟨hp1, hpl, -, -, hps, hpc, hpd⟩ := mem_support_groupHashAggregateCalls a _ _ _ hp2
  have hsig := Deposit.signed_of_mem_support_withQueryLog a _ [] Deposit.MultiState.init hz1
  -- Forgetting the log, the logged run of the forger is its run.
  have hrun : adversary.runAt a = (fun z => (z.1.1.1, z.2)) <$>
      (simulateQ (Deposit.multiImpl g2 a fun j => a j • g1)
        ((simulateQ (Deposit.multiEncodingImpl n DepositPayload)
          (adversary.main fun j => G1Sub.encode (a j • g1)).withQueryLog).run [])).run
        Deposit.MultiState.init := by
    unfold TwoRunsAggregateOnlyAdversary.runAt Deposit.multiEncodedMain
    rw [StateT.run'_eq, simulateQ_map, StateT.run_map, ← Deposit.map_run_withQueryLog,
      Functor.map_map]
  refine ⟨z1.2, ?_, ?_, ?_, hpl, hpc, hpd⟩
  · rw [hrun, support_map]
    exact ⟨z1, hz1, rfl⟩
  · show p2.2.msg.signed = _
    rw [hps, hsig]
    rfl
  · show List.map _ p2.1 = _
    rw [hp1, List.map_map]
    rfl

/-- An outcome of the logged run with the encoding cache, without that cache. -/
private theorem mem_support_logged_of_cache (adversary : TwoRunsAggregateOnlyAdversary preset n)
    (calls : TwoRunsAggregateForgery preset → List (Array BLSPubkey × ByteArray × BLSSignature))
    (a : Fin n → Scalar)
    {y : (((TwoRunsAggregateForgery preset × QueryLog (Deposit.MultiByteSpec n DepositPayload)) ×
      List (ByteArray × List ByteArray)) × List ((ByteArray × DepositPayload) × Scalar)) ×
        Deposit.MultiState n Scalar G1Sub DepositPayload ByteArray}
    (hy : y ∈ support ((simulateQ (Deposit.multiImpl g2 a fun j => a j • g1)
      ((simulateQ (Deposit.multiEncodingImpl n DepositPayload)
        (adversary.logged calls fun j => G1Sub.encode (a j • g1))).run [])).run
          Deposit.MultiState.init)) :
    (y.1.1, y.2) ∈ support ((simulateQ (Deposit.multiImpl g2 a fun j => a j • g1)
      (Deposit.multiEncodedMain (adversary.logged calls) fun j => a j • g1)).run
        Deposit.MultiState.init) := by
  unfold Deposit.multiEncodedMain
  rw [StateT.run'_eq, simulateQ_map, StateT.run_map, support_map]
  exact ⟨y, hy, rfl⟩

/-- When a listed call wins with the table's hashes, the forger's pick is a listed call that wins.
-/
private theorem TwoRunsAggregateOnlyAdversary.pickCall_wins {pks : Fin n → ByteArray}
    {calls : TwoRunsAggregateForgery preset → List (Array BLSPubkey × ByteArray × BLSSignature)}
    {f : TwoRunsAggregateForgery preset} {log : QueryLog (Deposit.MultiByteSpec n DepositPayload)}
    {st : Deposit.MultiState n Scalar G1Sub DepositPayload ByteArray}
    (hsig : Deposit.MultiByteSpec.signRequests log = st.msg.signed)
    {call : Array BLSPubkey × ByteArray × BLSSignature} (hmem : call ∈ calls f)
    (hw : ({ f with call := call } : TwoRunsAggregateForgery preset).Wins pks st.msg.signed
      (st.msg.tableHash g2 call.2.1) (depTableHashes st (f.depositPairs call))) :
    let pick := TwoRunsAggregateOnlyAdversary.pickCall pks calls ((f, log), (calls f).map fun c =>
      (G2Sub.encode (st.msg.tableHash g2 c.2.1),
        (depTableHashes st (f.depositPairs c)).map G2Sub.encode))
    pick.call ∈ calls f ∧ pick.Wins pks st.msg.signed (st.msg.tableHash g2 pick.call.2.1)
      (depTableHashes st (f.depositPairs pick.call)) := by
  intro pick
  obtain ⟨e, hf, he, hwin⟩ := Base.find?_zip_map_of_mem (calls f)
    (fun c => (G2Sub.encode (st.msg.tableHash g2 c.2.1),
      (depTableHashes st (f.depositPairs c)).map G2Sub.encode))
    (TwoRunsAggregateOnlyAdversary.entryWins pks (Deposit.MultiByteSpec.signRequests log) f)
    (fun c => ({ f with call := c } : TwoRunsAggregateForgery preset).Wins pks st.msg.signed
      (st.msg.tableHash g2 c.2.1) (depTableHashes st (f.depositPairs c)))
    (fun c _ => by
      unfold TwoRunsAggregateOnlyAdversary.entryWins
      rw [decide_eq_true_iff, hsig]
      simp only [decodeSignature_encode, Option.getD_some, List.map_map, Function.comp_def]
      simp) hmem hw
  simp only [pick, TwoRunsAggregateOnlyAdversary.pickCall, hf, Option.map_some, Option.getD_some]
  exact ⟨he, hwin⟩

/-- The pick is a listed call, or the default call, which has no keys. -/
private theorem TwoRunsAggregateOnlyAdversary.pickCall_call_mem (pks : Fin n → ByteArray)
    (calls : TwoRunsAggregateForgery preset → List (Array BLSPubkey × ByteArray × BLSSignature))
    (x : (TwoRunsAggregateForgery preset × QueryLog (Deposit.MultiByteSpec n DepositPayload)) ×
      List (ByteArray × List ByteArray)) :
    (TwoRunsAggregateOnlyAdversary.pickCall pks calls x).call ∈ calls x.1.1 ∨
      (TwoRunsAggregateOnlyAdversary.pickCall pks calls x).call = default := by
  unfold TwoRunsAggregateOnlyAdversary.pickCall
  cases hf : ((calls x.1.1).zip x.2).find?
      (TwoRunsAggregateOnlyAdversary.entryWins pks
        (Deposit.MultiByteSpec.signRequests x.1.2) x.1.1) with
  | none => exact .inr rfl
  | some e => exact .inl (List.of_mem_zip (List.mem_of_find?_eq_some hf)).1

/-- The deposit pairs of a call that the pick reads number at most `K` when the listed keys do. -/
private theorem length_depositPairs_pick_le {pks : Fin n → ByteArray}
    {calls : TwoRunsAggregateForgery preset → List (Array BLSPubkey × ByteArray × BLSSignature)}
    (x : (TwoRunsAggregateForgery preset × QueryLog (Deposit.MultiByteSpec n DepositPayload)) ×
      List (ByteArray × List ByteArray)) {K : ℕ}
    (hK : ((calls x.1.1).map fun call => call.1.size).sum ≤ K) :
    (x.1.1.depositPairs (TwoRunsAggregateOnlyAdversary.pickCall pks calls x).call).length ≤ K := by
  refine (Deposit.length_decodeDepositKeys_le _).trans ?_
  simp only [TwoRunsAggregateForgery.toDepositAggregate, List.length_map, Array.length_toList]
  rcases TwoRunsAggregateOnlyAdversary.pickCall_call_mem pks calls x with h | h
  · exact (List.le_sum_of_mem (List.mem_map_of_mem h)).trans hK
  · rw [h]
    exact Nat.zero_le _

/-! ## The bound -/

/-- **A listed aggregate call of two runs rarely wins at the oracle's hashes.**

The bound is the deposit game's at `q + H + 1` message and `qD + 2 * K` deposit hash calls. -/
theorem twoRunsAggregateFailProbability_le_coCdhAdvantage [NeZero n]
    -- The game draws honest scalars uniformly, zero included.
    --
    -- Its honest signer signs deposit pairs only for its own key.
    --
    -- Its deposit oracle hashes tagged pairs of key bytes and extra data, not signing roots.
    --
    -- The runs' checks are not tied to the oracle, so the run conditions only restrict the win.
    (adversary : TwoRunsAggregateOnlyAdversary preset n)
    (calls : TwoRunsAggregateForgery preset → List (Array BLSPubkey × ByteArray × BLSSignature))
    {q qD H K : ℕ} (hq : TwoRunsAggregateOnlyHashCallBound adversary q qD)
    -- For each output of the forger, the list has at most `H` calls.
    --
    -- Its calls have at most `K` keys in all, counting each key every time a call lists it.
    (hH : ∀ a, ∀ z ∈ support (adversary.runAt a), (calls z.1).length ≤ H ∧
      ((calls z.1).map fun call => call.1.size).sum ≤ K)
    (hchar : 2 * (qD + 2 * K) + 1 ≤ Fr.modulus) :
    twoRunsAggregateFailProbability adversary calls ≤
      n * ((q + H + 1 : ℕ) * coCdhAdvantage Scalar g1 g2
        (Pop.reduction (F := Scalar) g2
          (((adversary.withCalls calls).toMultiDeposit.toGroup.guess Scalar g1).toPop Scalar)
          (q + H + 1)) +
        ((q + H + 1 + 4 * (qD + 2 * K) + 1 : ℕ) : ℝ≥0∞) * (Fr.modulus : ℝ≥0∞)⁻¹) := by
  refine le_trans ?_ (twoRunsAggregateForgeAdvantage_le_coCdhAdvantage (adversary.withCalls calls)
    (q := q + H + 1) (qD := qD + 2 * K) (by omega) hchar ?_)
  · unfold twoRunsAggregateFailProbability twoRunsAggregateForgeAdvantage
      twoRunsAggregateFailExperiment twoRunsAggregateExperiment
    rw [prEvent_bind_eq_lintegral_of_discrete, prEvent_bind_eq_lintegral_of_discrete]
    apply MeasureTheory.lintegral_mono
    intro a
    have hmain : (fun pks => do
        let f ← adversary.main pks
        let _ ← (calls f).mapM f.hashCall
        return f) = fun pks => (fun x => x.1.1) <$> adversary.logged calls pks :=
      funext fun pks => (map_logged adversary calls pks).symm
    unfold twoRunsAggregateFailExperimentAt twoRunsAggregateExperimentAt Deposit.multiRunAt
      TwoRunsAggregateOnlyAdversary.withCalls
    rw [hmain]
    simp only [Deposit.multiEncodedMain, simulateQ_map, StateT.run'_eq, StateT.run_map,
      Functor.map_map, simulateQ_bind, StateT.run_bind, map_bind, bind_map_left]
    conv_lhs => rw [map_eq_bind_pure_comp]
    apply prEvent_bind_mono_of_support
    rintro y hy
    obtain ⟨-, -, hsig, hhash, hlook, -, -⟩ := mem_support_logged adversary calls a
      (mem_support_logged_of_cache adversary calls a hy)
    by_cases hwin : y.1.1.1.1.WinsAtTable (calls y.1.1.1.1) (fun j => G1Sub.encode (a j • g1)) y.2
    swap
    · simp [hwin]
    obtain ⟨call, hmem, hw⟩ := hwin
    have hx : y.1.1 = ((y.1.1.1.1, y.1.1.1.2), (calls y.1.1.1.1).map fun c =>
        (G2Sub.encode (y.2.msg.tableHash g2 c.2.1),
          (depTableHashes y.2 (y.1.1.1.1.depositPairs c)).map G2Sub.encode)) :=
      Prod.ext rfl hhash
    obtain ⟨hpmem, hpwin⟩ := TwoRunsAggregateOnlyAdversary.pickCall_wins
      (pks := fun j => G1Sub.encode (a j • g1))
      (calls := calls) hsig.symm hmem hw
    rw [← hx] at hpmem hpwin
    set pick :=
      TwoRunsAggregateOnlyAdversary.pickCall (fun j => G1Sub.encode (a j • g1)) calls y.1.1
    obtain ⟨⟨i, s, hmsg⟩, hdeps⟩ := hlook pick.call hpmem
    refine le_trans (prEvent_le_one _) (ge_of_eq ?_)
    simp only [simulateQ_pure, StateT.run_pure]
    simp only [← map_bind]
    apply prEvent_eq_one_of_forall_mem_support
    intro z hz
    simp only [support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hz
    obtain ⟨w1, hw1, w2, hw2, rfl⟩ := hz
    -- Verification hashes the pick's deposit pairs, then its message, all in the tables.
    obtain ⟨hw1v, -, ⟨r1, hr1⟩, hm1, -⟩ := Deposit.mem_support_depQueries a
      (y.1.1.1.1.depositPairs pick.call) y.2 hw1
    obtain ⟨⟨i2, s2, hl2, hw2v⟩, ⟨r2, hr2⟩, hs2, -, -⟩ :=
      Deposit.mem_support_msgQuery a pick.call.2.1 w1.2 hw2
    have hmsg' : lookup pick.call.2.1 w2.2.msg.table = some (i, s) := by
      rw [hr2, hm1]
      exact lookup_append_of_some r2 hmsg
    rw [hmsg', Option.some.injEq, Prod.mk.injEq] at hl2
    obtain ⟨-, rfl⟩ := hl2
    have hh : w2.1 = y.2.msg.tableHash g2 pick.call.2.1 := by
      rw [hw2v, MultiState.tableHash, scalarLookup, hmsg]
    have hhs : w1.1 = depTableHashes y.2 (y.1.1.1.1.depositPairs pick.call) := by
      rw [hw1v, depTableHashes]
      refine List.map_congr_left fun k hk => ?_
      obtain ⟨i', s', h'⟩ := hdeps k hk
      have h'' : lookup (k.1, k.2.1) w1.2.dep.table = some (i', s') := by
        rw [hr1]
        exact lookup_append_of_some r1 h'
      rw [scalarLookup, scalarLookup, h', h'']
    have hsg : w2.2.msg.signed = y.2.msg.signed := by rw [hs2, hm1]
    show decide (pick.Wins _ w2.2.msg.signed w2.1 w1.1) = true
    rw [hsg, hh, hhs]
    exact decide_eq_true hpwin
  · intro z hz
    unfold twoRunsAggregateExperiment twoRunsAggregateExperimentAt Deposit.multiRunAt
      TwoRunsAggregateOnlyAdversary.withCalls at hz
    simp only [Deposit.multiEncodedMain, simulateQ_map, StateT.run'_eq, StateT.run_map,
      Functor.map_map, simulateQ_bind, StateT.run_bind, map_bind, bind_map_left, simulateQ_pure,
      StateT.run_pure, support_bind, support_map, support_pure, Set.mem_iUnion, Set.mem_image,
      Set.mem_singleton_iff] at hz
    obtain ⟨a, -, y, hy, w1, hw1, w2, hw2, _, rfl, rfl⟩ := hz
    obtain ⟨st1, hrun, -, -, -, hc, hd⟩ := mem_support_logged adversary calls a
      (mem_support_logged_of_cache adversary calls a hy)
    obtain ⟨hq1, hqD⟩ := hq a _ hrun
    obtain ⟨hH1, hK1⟩ := hH a _ hrun
    -- The forger's own pairs number at most `K`, like its listed keys.
    have hpairs : ((calls y.1.1.1.1).map fun c => (y.1.1.1.1.depositPairs c).length).sum ≤ K := by
      refine le_trans (List.sum_le_sum fun c _ => ?_) hK1
      refine (Deposit.length_decodeDepositKeys_le _).trans ?_
      simp [TwoRunsAggregateForgery.toDepositAggregate]
    have hpick := length_depositPairs_pick_le (pks := fun j => G1Sub.encode (a j • g1))
      (calls := calls) y.1.1 hK1
    obtain ⟨-, -, -, hm1, hc1⟩ := Deposit.mem_support_depQueries a
      (y.1.1.1.1.depositPairs (TwoRunsAggregateOnlyAdversary.pickCall _ calls y.1.1).call) y.2 hw1
    obtain ⟨-, -, -, hc2, hd2⟩ := Deposit.mem_support_msgQuery a _ w1.2 hw2
    dsimp only at hc hd hq1 hqD hH1 hK1
    constructor
    · show w2.2.msg.calls ≤ q + H + 1
      rw [hc2, hm1, hc]
      omega
    · show w2.2.dep.calls ≤ qD + 2 * K
      rw [hd2, hc1, hd]
      omega

/-! ## Every aggregate call of the runs -/

/-- An outcome of the game's run holds the runs of an outcome of the forger's run. -/
private theorem exists_mem_support_runAt (adversary : TwoRunsAggregateOnlyAdversary preset n)
    (calls : TwoRunsAggregateForgery preset → List (Array BLSPubkey × ByteArray × BLSSignature))
    (a : Fin n → Scalar)
    {y : TwoRunsAggregateForgery preset ×
      Deposit.MultiState n Scalar G1Sub DepositPayload ByteArray}
    (hy : y ∈ support ((simulateQ (Deposit.multiImpl g2 a fun j => a j • g1)
      (Deposit.multiEncodedMain (fun pks => do
        let f ← adversary.main pks
        let _ ← (calls f).mapM f.hashCall
        return f) fun j => a j • g1)).run Deposit.MultiState.init)) :
    ∃ st, (y.1, st) ∈ support (adversary.runAt a) := by
  have hmain : (fun pks => do
      let f ← adversary.main pks
      let _ ← (calls f).mapM f.hashCall
      return f) = fun pks => (fun x => x.1.1) <$> adversary.logged calls pks :=
    funext fun pks => (map_logged adversary calls pks).symm
  rw [hmain] at hy
  simp only [Deposit.multiEncodedMain, simulateQ_map, StateT.run'_eq, StateT.run_map,
    Functor.map_map, support_map, Set.mem_image] at hy
  obtain ⟨x, hx, rfl⟩ := hy
  obtain ⟨st, hrun, -⟩ := mem_support_logged adversary calls a
    (mem_support_logged_of_cache adversary calls a hx)
  exact ⟨st, hrun⟩

/-- When the list holds every aggregate call, a winning aggregate call is a listed call that wins.
-/
theorem twoRunsAggregateAnyFailProbability_le (adversary : TwoRunsAggregateOnlyAdversary preset n)
    (calls : TwoRunsAggregateForgery preset → List (Array BLSPubkey × ByteArray × BLSSignature))
    -- The list of each output of the forger's run holds every aggregate call of its runs.
    (hcalls : ∀ a, ∀ z ∈ support (adversary.runAt a), ∀ call,
      call ∈ aggregateCalls (z.1.shared.append z.1.left) ∪
        aggregateCalls (z.1.shared.append z.1.right) → call ∈ calls z.1) :
    twoRunsAggregateAnyFailProbability adversary calls ≤
      twoRunsAggregateFailProbability adversary calls := by
  unfold twoRunsAggregateAnyFailProbability twoRunsAggregateFailProbability
    twoRunsAggregateFailExperiment
  rw [prEvent_bind_eq_lintegral_of_discrete, prEvent_bind_eq_lintegral_of_discrete]
  refine MeasureTheory.lintegral_mono fun a => ?_
  unfold twoRunsAggregateFailExperimentAt
  rw [prEvent_map, prEvent_map]
  refine prEvent_mono_of_support _ _ _ fun y hy hwin => ?_
  obtain ⟨st, hrun⟩ := exists_mem_support_runAt adversary calls a hy
  obtain ⟨call, hw⟩ := of_decide_eq_true hwin
  exact decide_eq_true (TwoRunsAggregateForgery.winsAtTable_of_wins (hcalls a (y.1, st) hrun) hw)

/-- **An aggregate call of two runs rarely wins at the oracle's hashes, when a list holds them.**

The bound is the deposit game's at `q + H + 1` message and `qD + 2 * K` deposit hash calls. -/
theorem twoRunsAggregateAnyFailProbability_le_coCdhAdvantage [NeZero n]
    (adversary : TwoRunsAggregateOnlyAdversary preset n)
    (calls : TwoRunsAggregateForgery preset → List (Array BLSPubkey × ByteArray × BLSSignature))
    -- The list of each output of the forger's run holds every aggregate call of its runs.
    --
    -- The list of the forger's output that replays the blocks of its runs is such a list.
    (hcalls : ∀ a, ∀ z ∈ support (adversary.runAt a), ∀ call,
      call ∈ aggregateCalls (z.1.shared.append z.1.left) ∪
        aggregateCalls (z.1.shared.append z.1.right) → call ∈ calls z.1)
    {q qD H K : ℕ} (hq : TwoRunsAggregateOnlyHashCallBound adversary q qD)
    -- For each output of the forger, the list has at most `H` calls.
    --
    -- Its calls have at most `K` keys in all, counting each key every time a call lists it.
    (hH : ∀ a, ∀ z ∈ support (adversary.runAt a), (calls z.1).length ≤ H ∧
      ((calls z.1).map fun call => call.1.size).sum ≤ K)
    (hchar : 2 * (qD + 2 * K) + 1 ≤ Fr.modulus) :
    twoRunsAggregateAnyFailProbability adversary calls ≤
      n * ((q + H + 1 : ℕ) * coCdhAdvantage Scalar g1 g2
        (Pop.reduction (F := Scalar) g2
          (((adversary.withCalls calls).toMultiDeposit.toGroup.guess Scalar g1).toPop Scalar)
          (q + H + 1)) +
        ((q + H + 1 + 4 * (qD + 2 * K) + 1 : ℕ) : ℝ≥0∞) * (Fr.modulus : ℝ≥0∞)⁻¹) :=
  (twoRunsAggregateAnyFailProbability_le adversary calls hcalls).trans
    (twoRunsAggregateFailProbability_le_coCdhAdvantage adversary calls hq hH hchar)

/-- The aggregate calls of the shared, left and right runs of a forger's output.

The calls of the shared run are listed once, not once for each of the two runs. -/
def TwoRunsAggregateForgery.aggregateCallList (f : TwoRunsAggregateForgery preset) :
    List (Array BLSPubkey × ByteArray × BLSSignature) :=
  f.shared.aggregateCallList ++ f.left.aggregateCallList ++ f.right.aggregateCallList

/-- Each aggregate call of the two runs of a forger's output is in their list. -/
theorem TwoRunsAggregateForgery.mem_aggregateCallList (f : TwoRunsAggregateForgery preset)
    {call : Array BLSPubkey × ByteArray × BLSSignature}
    (member : call ∈ aggregateCalls (f.shared.append f.left) ∪
      aggregateCalls (f.shared.append f.right)) :
    call ∈ f.aggregateCallList := by
  unfold TwoRunsAggregateForgery.aggregateCallList
  rcases member with left | right
  · have listed := Run.mem_aggregateCallList left
    rw [Run.aggregateCallList_append] at listed
    simp only [List.mem_append] at listed ⊢
    tauto
  · have listed := Run.mem_aggregateCallList right
    rw [Run.aggregateCallList_append] at listed
    simp only [List.mem_append] at listed ⊢
    tauto

/-- **An aggregate call of the forger's runs rarely wins, when they hold at most `B` blocks.**

The blocks are those of the shared, left and right runs, each counted once.

The bound is the any-call bound at `H = B * c`, with `c` the bound on the calls of a block.

It counts at most `K = H * v` keys, with `v` the bound on the validators of an attestation. -/
theorem twoRunsAggregateAnyFailProbability_le_coCdhAdvantage_of_blockCount_le [NeZero n]
    (adversary : TwoRunsAggregateOnlyAdversary preset n)
    {q qD B : ℕ} (hq : TwoRunsAggregateOnlyHashCallBound adversary q qD)
    -- For each output of the forger, its shared, left and right runs have at most `B` blocks.
    (hB : ∀ a, ∀ z ∈ support (adversary.runAt a),
      z.1.shared.blockCount + z.1.left.blockCount + z.1.right.blockCount ≤ B)
    (hchar : 2 * (qD + 2 * (B * preset.largestAggregateCallsPerBlock * preset.largestAttesters)) +
      1 ≤ Fr.modulus) :
    twoRunsAggregateAnyFailProbability adversary (·.aggregateCallList) ≤
      n * ((q + B * preset.largestAggregateCallsPerBlock + 1 : ℕ) * coCdhAdvantage Scalar g1 g2
        (Pop.reduction (F := Scalar) g2
          (((adversary.withCalls (·.aggregateCallList)).toMultiDeposit.toGroup.guess Scalar
            g1).toPop Scalar)
          (q + B * preset.largestAggregateCallsPerBlock + 1)) +
        ((q + B * preset.largestAggregateCallsPerBlock + 1 +
          4 * (qD + 2 * (B * preset.largestAggregateCallsPerBlock * preset.largestAttesters)) +
            1 : ℕ) : ℝ≥0∞) * (Fr.modulus : ℝ≥0∞)⁻¹) := by
  refine twoRunsAggregateAnyFailProbability_le_coCdhAdvantage adversary _
    (fun _ z _ _ member => z.1.mem_aggregateCallList member) hq (fun a z hz => ?_) hchar
  -- The replay lists at most `H` calls, with at most `K` keys counted each time a call lists them.
  have blocks := hB a z hz
  have sharedCalls := z.1.shared.length_aggregateCallList_le
  have leftCalls := z.1.left.length_aggregateCallList_le
  have rightCalls := z.1.right.length_aggregateCallList_le
  have calls : z.1.aggregateCallList.length ≤ B * preset.largestAggregateCallsPerBlock := by
    unfold TwoRunsAggregateForgery.aggregateCallList
    simp only [List.length_append]
    refine Nat.le_trans (Nat.add_le_add (Nat.add_le_add sharedCalls leftCalls) rightCalls) ?_
    rw [← Nat.add_mul, ← Nat.add_mul]
    exact Nat.mul_le_mul_right _ blocks
  refine ⟨calls, ?_⟩
  have sharedKeys := z.1.shared.keyCount_aggregateCallList_le
  have leftKeys := z.1.left.keyCount_aggregateCallList_le
  have rightKeys := z.1.right.keyCount_aggregateCallList_le
  unfold TwoRunsAggregateForgery.aggregateCallList at calls ⊢
  simp only [List.map_append, List.sum_append]
  simp only [List.length_append] at calls
  refine Nat.le_trans (Nat.add_le_add (Nat.add_le_add sharedKeys leftKeys) rightKeys) ?_
  rw [← Nat.add_mul, ← Nat.add_mul]
  exact Nat.mul_le_mul_right _ calls

end EthLib.Consensus.DirectSafety
