module

public import EthLib.Consensus.Proofs.DirectSafety.AttestationCalls
public import EthLib.Consensus.Proofs.DirectSafety.SignedAggregateForgery
public import EthLib.Cryptography.Proofs.Bls.Security.MultiDepositLog
import EthLib.Base.Proofs.ListFind

/-!
# Proofs: a listed call of two runs that wins at the oracle's hashes gives a forger

Unless co-CDH is easy, a listed call among calls `S` of two runs rarely wins at the oracle's hashes.

So does any call in `S`, such as an aggregate call of the runs, when the list holds each of them.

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

/-- A forger that outputs two runs from a Phase 0 deposit genesis; its own call is ignored.

In its game, the honest signer signs deposit pairs only for its own key.

On Ethereum, its bounds assume honest keys sign only their own deposits and Ethereum signing roots.

They also treat the hash to `G2` of a deposit signing root as the oracle on its tagged pair. -/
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

/-- Whether some listed call wins among calls `S` at the hashes in the tables of a state.

The call is in `S` of the runs and names an honest key that never signed its message.

Its deposits pass the byte check, and its aggregate passes the byte fast aggregate check. -/
def TwoRunsAggregateForgery.WinsAtTableOn
    (S : TwoRuns preset → Set (Array BLSPubkey × ByteArray × BLSSignature))
    (f : TwoRunsAggregateForgery preset)
    (calls : List (Array BLSPubkey × ByteArray × BLSSignature)) (pks : Fin n → ByteArray)
    (st : Deposit.MultiState n Scalar G1Sub DepositPayload ByteArray) : Prop :=
  ∃ call ∈ calls, ({ f with call := call } : TwoRunsAggregateForgery preset).WinsOn S pks
    st.msg.signed (st.msg.tableHash g2 call.2.1) (depTableHashes st (f.depositPairs call))

/-- Whether some call in `S` of the runs wins at the hashes in the tables of a state.

A message or deposit pair left out of the tables reads the zero scalar's hash, the identity. -/
def TwoRunsAggregateForgery.AnyWinsAtTableOn
    (S : TwoRuns preset → Set (Array BLSPubkey × ByteArray × BLSSignature))
    (f : TwoRunsAggregateForgery preset)
    (pks : Fin n → ByteArray)
    (st : Deposit.MultiState n Scalar G1Sub DepositPayload ByteArray) : Prop :=
  ∃ call, ({ f with call := call } : TwoRunsAggregateForgery preset).WinsOn S pks st.msg.signed
    (st.msg.tableHash g2 call.2.1) (depTableHashes st (f.depositPairs call))

/-- A winning call in `S` of the runs is a listed call that wins, if the list holds every one. -/
theorem TwoRunsAggregateForgery.winsAtTableOn_of_winsOn
    -- The calls `S`, a forgery, a list of calls, the honest keys and a state of the oracles.
    {S : TwoRuns preset → Set (Array BLSPubkey × ByteArray × BLSSignature)}
    {f : TwoRunsAggregateForgery preset}
    {calls : List (Array BLSPubkey × ByteArray × BLSSignature)} {pks : Fin n → ByteArray}
    {st : Deposit.MultiState n Scalar G1Sub DepositPayload ByteArray}
    -- The list holds every call in `S` of the runs.
    (hcalls : ∀ call ∈ S f.toTwoRuns, call ∈ calls)
    {call : Array BLSPubkey × ByteArray × BLSSignature}
    -- Some call wins among `S` at the hashes in the tables of the state.
    (hw : ({ f with call := call } : TwoRunsAggregateForgery preset).WinsOn S pks st.msg.signed
      (st.msg.tableHash g2 call.2.1) (depTableHashes st (f.depositPairs call))) :
    -- Some listed call wins among `S` at those hashes.
    f.WinsAtTableOn S calls pks st :=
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

/-- The probability that some listed call wins among calls `S` at the oracle's hashes. -/
noncomputable def twoRunsAggregateFailProbabilityOn
    (S : TwoRuns preset → Set (Array BLSPubkey × ByteArray × BLSSignature))
    (adversary : TwoRunsAggregateOnlyAdversary preset n)
    (calls : TwoRunsAggregateForgery preset → List (Array BLSPubkey × ByteArray × BLSSignature)) :
    ℝ≥0∞ :=
  Pr{let z ← twoRunsAggregateFailExperiment adversary calls
        (fun f => f.WinsAtTableOn S (calls f))}[z.1 = true]

/-- The probability that some call in `S` of the runs wins at the oracle's hashes.

The game hashes the listed calls, and a call left out of the list reads the zero scalar's hashes.
-/
noncomputable def twoRunsAggregateAnyFailProbabilityOn
    (S : TwoRuns preset → Set (Array BLSPubkey × ByteArray × BLSSignature))
    (adversary : TwoRunsAggregateOnlyAdversary preset n)
    (calls : TwoRunsAggregateForgery preset → List (Array BLSPubkey × ByteArray × BLSSignature)) :
    ℝ≥0∞ :=
  Pr{let z ← twoRunsAggregateFailExperiment adversary calls
        (TwoRunsAggregateForgery.AnyWinsAtTableOn S)}[z.1 = true]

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

/-- Whether a listed call wins among calls `S` with its decoded hashes and the logged requests. -/
noncomputable def TwoRunsAggregateOnlyAdversary.entryWinsOn
    (S : TwoRuns preset → Set (Array BLSPubkey × ByteArray × BLSSignature))
    (pks : Fin n → ByteArray)
    (signed : List (Fin n × ByteArray))
    (f : TwoRunsAggregateForgery preset)
    (entry : (Array BLSPubkey × ByteArray × BLSSignature) × ByteArray × List ByteArray) : Bool :=
  decide (({ f with call := entry.1 } : TwoRunsAggregateForgery preset).WinsOn S pks signed
    ((decodeSignature entry.2.1).getD 0) (entry.2.2.map fun h => (decodeSignature h).getD 0))

/-- The forger's runs with the first listed call that wins, or the default call if none does.
-/
noncomputable def TwoRunsAggregateOnlyAdversary.pickCallOn
    (S : TwoRuns preset → Set (Array BLSPubkey × ByteArray × BLSSignature))
    (pks : Fin n → ByteArray)
    (calls : TwoRunsAggregateForgery preset → List (Array BLSPubkey × ByteArray × BLSSignature))
    (x : (TwoRunsAggregateForgery preset × QueryLog (Deposit.MultiByteSpec n DepositPayload)) ×
      List (ByteArray × List ByteArray)) : TwoRunsAggregateForgery preset :=
  { x.1.1 with
    call := ((((calls x.1.1).zip x.2).find?
      (TwoRunsAggregateOnlyAdversary.entryWinsOn S pks
        (Deposit.MultiByteSpec.signRequests x.1.2) x.1.1)).map
        Prod.fst).getD default }

/-- The forger that hashes each listed call and its deposit pairs, then outputs the first winner.
-/
noncomputable def TwoRunsAggregateOnlyAdversary.withCallsOn
    (S : TwoRuns preset → Set (Array BLSPubkey × ByteArray × BLSSignature))
    (adversary : TwoRunsAggregateOnlyAdversary preset n)
    (calls : TwoRunsAggregateForgery preset → List (Array BLSPubkey × ByteArray × BLSSignature)) :
    TwoRunsAggregateAdversary preset n where
  main pks := TwoRunsAggregateOnlyAdversary.pickCallOn S pks calls <$> adversary.logged calls pks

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

/-- The hash calls of the listed calls in the group game answer their final table entries. -/
private theorem mem_support_groupHashAggregateCalls
    -- The secret scalars and a forgery.
    (a : Fin n → Scalar)
    (f : TwoRunsAggregateForgery preset) :
    -- Take a list of calls and a starting state of the oracles.
    ∀ (l : List (Array BLSPubkey × ByteArray × BLSSignature))
      (st : Deposit.MultiState n Scalar G1Sub DepositPayload ByteArray)
      {p : List (G2Sub × List G2Sub) × Deposit.MultiState n Scalar G1Sub DepositPayload ByteArray},
      -- Take an outcome of the hash calls of the list in the group game, from that state.
      p ∈ support ((simulateQ (Deposit.multiImpl g2 a fun j => a j • g1)
        (l.mapM (groupHashAggregateCall f))).run st) →
      -- It answers each call with the hashes in the final tables.
      p.1 = l.map (fun call =>
        (p.2.msg.tableHash g2 call.2.1, depTableHashes p.2 (f.depositPairs call))) ∧
      -- The final message table holds the message of each listed call.
      (∀ call ∈ l, (∃ i s, lookup call.2.1 p.2.msg.table = some (i, s)) ∧
        -- The final deposit table holds each of its deposit pairs.
        ∀ k ∈ f.depositPairs call, ∃ i s, lookup (k.1, k.2.1) p.2.dep.table = some (i, s)) ∧
      -- The message table only grows.
      (∃ r, p.2.msg.table = st.msg.table ++ r) ∧
      -- The deposit table only grows.
      (∃ r, p.2.dep.table = st.dep.table ++ r) ∧
      -- The signed list is kept.
      p.2.msg.signed = st.msg.signed ∧
      -- Each listed call adds one message hash call.
      p.2.msg.calls = st.msg.calls + l.length ∧
      -- Each deposit pair adds one deposit hash call.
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

/-- An outcome of the logged run: a forger run, its logged requests, and the table hashes. -/
private theorem mem_support_logged
    -- The forger, the listed calls of each forgery, and the secret scalars.
    (adversary : TwoRunsAggregateOnlyAdversary preset n)
    (calls : TwoRunsAggregateForgery preset → List (Array BLSPubkey × ByteArray × BLSSignature))
    (a : Fin n → Scalar)
    {y : ((TwoRunsAggregateForgery preset × QueryLog (Deposit.MultiByteSpec n DepositPayload)) ×
      List (ByteArray × List ByteArray)) ×
        Deposit.MultiState n Scalar G1Sub DepositPayload ByteArray}
    -- Assume that `y` is an outcome of the logged run in the game, from the empty state.
    (hy : y ∈ support ((simulateQ (Deposit.multiImpl g2 a fun j => a j • g1)
      (Deposit.multiEncodedMain (adversary.logged calls) fun j => a j • g1)).run
        Deposit.MultiState.init)) :
    -- Its forgery and some state `st1` are an outcome of the forger's run.
    ∃ st1, (y.1.1.1, st1) ∈ support (adversary.runAt a) ∧
      -- The signed list of the final state is the signing requests of the log.
      y.2.msg.signed = Deposit.MultiByteSpec.signRequests y.1.1.2 ∧
      -- The hashes of each listed call are the encoded hashes in the final tables.
      y.1.2 = (calls y.1.1.1).map (fun c => (G2Sub.encode (y.2.msg.tableHash g2 c.2.1),
        (depTableHashes y.2 (y.1.1.1.depositPairs c)).map G2Sub.encode)) ∧
      -- The final message table holds the message of each listed call.
      (∀ c ∈ calls y.1.1.1, (∃ i s, lookup c.2.1 y.2.msg.table = some (i, s)) ∧
        -- The final deposit table holds each of its deposit pairs.
        ∀ k ∈ y.1.1.1.depositPairs c, ∃ i s, lookup (k.1, k.2.1) y.2.dep.table = some (i, s)) ∧
      -- Each listed call adds one message hash call to those of `st1`.
      y.2.msg.calls = st1.msg.calls + (calls y.1.1.1).length ∧
      -- Each of their deposit pairs adds one deposit hash call.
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
private theorem mem_support_logged_of_cache
    -- The forger, the listed calls of each forgery, and the secret scalars.
    (adversary : TwoRunsAggregateOnlyAdversary preset n)
    (calls : TwoRunsAggregateForgery preset → List (Array BLSPubkey × ByteArray × BLSSignature))
    (a : Fin n → Scalar)
    {y : (((TwoRunsAggregateForgery preset × QueryLog (Deposit.MultiByteSpec n DepositPayload)) ×
      List (ByteArray × List ByteArray)) × List ((ByteArray × DepositPayload) × Scalar)) ×
        Deposit.MultiState n Scalar G1Sub DepositPayload ByteArray}
    -- Assume that `y` is an outcome of the logged run in the game, with the final encoding cache.
    (hy : y ∈ support ((simulateQ (Deposit.multiImpl g2 a fun j => a j • g1)
      ((simulateQ (Deposit.multiEncodingImpl n DepositPayload)
        (adversary.logged calls fun j => G1Sub.encode (a j • g1))).run [])).run
          Deposit.MultiState.init)) :
    -- Without that cache, it is an outcome of the logged run in the game.
    (y.1.1, y.2) ∈ support ((simulateQ (Deposit.multiImpl g2 a fun j => a j • g1)
      (Deposit.multiEncodedMain (adversary.logged calls) fun j => a j • g1)).run
        Deposit.MultiState.init) := by
  unfold Deposit.multiEncodedMain
  rw [StateT.run'_eq, simulateQ_map, StateT.run_map, support_map]
  exact ⟨y, hy, rfl⟩

/-- When a listed call wins with the table's hashes, the forger's pick is a listed call that wins.
-/
private theorem TwoRunsAggregateOnlyAdversary.pickCallOn_wins
    -- The calls `S`, the honest keys, and the listed calls of each forgery.
    {S : TwoRuns preset → Set (Array BLSPubkey × ByteArray × BLSSignature)}
    {pks : Fin n → ByteArray}
    {calls : TwoRunsAggregateForgery preset → List (Array BLSPubkey × ByteArray × BLSSignature)}
    -- A forgery, a log of queries, and a state of the oracles.
    {f : TwoRunsAggregateForgery preset} {log : QueryLog (Deposit.MultiByteSpec n DepositPayload)}
    {st : Deposit.MultiState n Scalar G1Sub DepositPayload ByteArray}
    -- The signing requests of the log are the signed list of the state.
    (hsig : Deposit.MultiByteSpec.signRequests log = st.msg.signed)
    -- A listed call of the forgery.
    {call : Array BLSPubkey × ByteArray × BLSSignature} (hmem : call ∈ calls f)
    -- That call wins among `S` at the hashes in the tables of the state.
    (hw : ({ f with call := call } : TwoRunsAggregateForgery preset).WinsOn S pks st.msg.signed
      (st.msg.tableHash g2 call.2.1) (depTableHashes st (f.depositPairs call))) :
    -- The forger picks a call from the log and the encoded table hashes of each listed call.
    let pick := TwoRunsAggregateOnlyAdversary.pickCallOn S pks calls
      ((f, log), (calls f).map fun c =>
      (G2Sub.encode (st.msg.tableHash g2 c.2.1),
        (depTableHashes st (f.depositPairs c)).map G2Sub.encode))
    -- The pick is a listed call.
    pick.call ∈ calls f ∧
      -- It wins among `S` at the hashes in the tables of the state.
      pick.WinsOn S pks st.msg.signed (st.msg.tableHash g2 pick.call.2.1)
        (depTableHashes st (f.depositPairs pick.call)) := by
  intro pick
  obtain ⟨e, hf, he, hwin⟩ := Base.find?_zip_map_of_mem (calls f)
    (fun c => (G2Sub.encode (st.msg.tableHash g2 c.2.1),
      (depTableHashes st (f.depositPairs c)).map G2Sub.encode))
    (TwoRunsAggregateOnlyAdversary.entryWinsOn S pks (Deposit.MultiByteSpec.signRequests log) f)
    (fun c => ({ f with call := c } : TwoRunsAggregateForgery preset).WinsOn S pks st.msg.signed
      (st.msg.tableHash g2 c.2.1) (depTableHashes st (f.depositPairs c)))
    (fun c _ => by
      unfold TwoRunsAggregateOnlyAdversary.entryWinsOn
      rw [decide_eq_true_iff, hsig]
      simp only [decodeSignature_encode, Option.getD_some, List.map_map, Function.comp_def]
      simp) hmem hw
  simp only [pick, TwoRunsAggregateOnlyAdversary.pickCallOn, hf, Option.map_some, Option.getD_some]
  exact ⟨he, hwin⟩

/-- The pick is a listed call, or the default call, which has no keys. -/
private theorem TwoRunsAggregateOnlyAdversary.pickCallOn_call_mem
    -- The calls `S`, the honest keys, and the listed calls of each forgery.
    (S : TwoRuns preset → Set (Array BLSPubkey × ByteArray × BLSSignature))
    (pks : Fin n → ByteArray)
    (calls : TwoRunsAggregateForgery preset → List (Array BLSPubkey × ByteArray × BLSSignature))
    -- A forgery with its log of queries, and the hashes of its listed calls.
    (x : (TwoRunsAggregateForgery preset × QueryLog (Deposit.MultiByteSpec n DepositPayload)) ×
      List (ByteArray × List ByteArray)) :
    -- The picked call is a listed call of the forgery.
    (TwoRunsAggregateOnlyAdversary.pickCallOn S pks calls x).call ∈ calls x.1.1 ∨
      -- Or it is the default call.
      (TwoRunsAggregateOnlyAdversary.pickCallOn S pks calls x).call = default := by
  unfold TwoRunsAggregateOnlyAdversary.pickCallOn
  cases hf : ((calls x.1.1).zip x.2).find?
      (TwoRunsAggregateOnlyAdversary.entryWinsOn S pks
        (Deposit.MultiByteSpec.signRequests x.1.2) x.1.1) with
  | none => exact .inr rfl
  | some e => exact .inl (List.of_mem_zip (List.mem_of_find?_eq_some hf)).1

/-- The deposit pairs of a call that the pick reads number at most `K` when the listed keys do. -/
private theorem length_depositPairs_pick_le
    -- The calls `S`, the honest keys, and the listed calls of each forgery.
    {S : TwoRuns preset → Set (Array BLSPubkey × ByteArray × BLSSignature)}
    {pks : Fin n → ByteArray}
    {calls : TwoRunsAggregateForgery preset → List (Array BLSPubkey × ByteArray × BLSSignature)}
    -- A forgery with its log of queries, the hashes of its listed calls, and a bound `K`.
    (x : (TwoRunsAggregateForgery preset × QueryLog (Deposit.MultiByteSpec n DepositPayload)) ×
      List (ByteArray × List ByteArray)) {K : ℕ}
    -- The listed calls of the forgery hold at most `K` keys in all.
    (hK : ((calls x.1.1).map fun call => call.1.size).sum ≤ K) :
    -- The picked call has at most `K` deposit pairs.
    (x.1.1.depositPairs (TwoRunsAggregateOnlyAdversary.pickCallOn S pks calls x).call).length ≤
      K := by
  refine (Deposit.length_decodeDepositKeys_le _).trans ?_
  simp only [TwoRunsAggregateForgery.toDepositAggregate, List.length_map, Array.length_toList]
  rcases TwoRunsAggregateOnlyAdversary.pickCallOn_call_mem S pks calls x with h | h
  · exact (List.le_sum_of_mem (List.mem_map_of_mem h)).trans hK
  · rw [h]
    exact Nat.zero_le _

/-! ## The bound -/

/-- **A listed call among calls `S` of two runs rarely wins at the oracle's hashes.** -/
theorem twoRunsAggregateFailProbabilityOn_le_coCdhAdvantage [NeZero n]
    -- The calls `S`; the runs' checks are not tied to the oracle, so they only restrict the win.
    (S : TwoRuns preset → Set (Array BLSPubkey × ByteArray × BLSSignature))
    -- A forger whose honest signer signs deposit pairs only for its own key.
    (adversary : TwoRunsAggregateOnlyAdversary preset n)
    (calls : TwoRunsAggregateForgery preset → List (Array BLSPubkey × ByteArray × BLSSignature))
    -- The forger makes at most `q` message hashes and `qD` tagged key and extra-data pair hashes.
    {q qD H K : ℕ} (hq : TwoRunsAggregateOnlyHashCallBound adversary q qD)
    -- For each output of the forger, the list has at most `H` calls.
    (hH : ∀ a, ∀ z ∈ support (adversary.runAt a), (calls z.1).length ≤ H ∧
      -- Its calls have at most `K` keys in all, counting each key every time a call lists it.
      ((calls z.1).map fun call => call.1.size).sum ≤ K)
    -- Assume that `2 * (qD + 2 * K) + 1` is at most the scalar field order `r`.
    (hchar : 2 * (qD + 2 * K) + 1 ≤ Fr.modulus) :
    -- With uniform honest scalars, zero included, a listed call wins among `S` at most this often.
    twoRunsAggregateFailProbabilityOn S adversary calls ≤
      -- It is the deposit game's bound at `q + H + 1` message and `qD + 2 * K` deposit hash calls.
      n * ((q + H + 1 : ℕ) * coCdhAdvantage Scalar g1 g2
        (Pop.reduction (F := Scalar) g2
          (((adversary.withCallsOn S calls).toMultiDeposit.toGroup.guess Scalar g1).toPop Scalar)
          (q + H + 1)) +
        ((q + H + 1 + 4 * (qD + 2 * K) + 1 : ℕ) : ℝ≥0∞) * (Fr.modulus : ℝ≥0∞)⁻¹) := by
  refine le_trans ?_ (twoRunsAggregateForgeAdvantageOn_le_coCdhAdvantage S
    (adversary.withCallsOn S calls)
    (q := q + H + 1) (qD := qD + 2 * K) (by omega) hchar ?_)
  · unfold twoRunsAggregateFailProbabilityOn twoRunsAggregateForgeAdvantageOn
      twoRunsAggregateFailExperiment twoRunsAggregateExperimentOn
    rw [prEvent_bind_eq_lintegral_of_discrete, prEvent_bind_eq_lintegral_of_discrete]
    apply MeasureTheory.lintegral_mono
    intro a
    have hmain : (fun pks => do
        let f ← adversary.main pks
        let _ ← (calls f).mapM f.hashCall
        return f) = fun pks => (fun x => x.1.1) <$> adversary.logged calls pks :=
      funext fun pks => (map_logged adversary calls pks).symm
    unfold twoRunsAggregateFailExperimentAt twoRunsAggregateExperimentAtOn Deposit.multiRunAt
      TwoRunsAggregateOnlyAdversary.withCallsOn
    rw [hmain]
    simp only [Deposit.multiEncodedMain, simulateQ_map, StateT.run'_eq, StateT.run_map,
      Functor.map_map, simulateQ_bind, StateT.run_bind, map_bind, bind_map_left]
    conv_lhs => rw [map_eq_bind_pure_comp]
    apply prEvent_bind_mono_of_support
    rintro y hy
    obtain ⟨-, -, hsig, hhash, hlook, -, -⟩ := mem_support_logged adversary calls a
      (mem_support_logged_of_cache adversary calls a hy)
    by_cases hwin :
      y.1.1.1.1.WinsAtTableOn S (calls y.1.1.1.1) (fun j => G1Sub.encode (a j • g1)) y.2
    swap
    · simp [hwin]
    obtain ⟨call, hmem, hw⟩ := hwin
    have hx : y.1.1 = ((y.1.1.1.1, y.1.1.1.2), (calls y.1.1.1.1).map fun c =>
        (G2Sub.encode (y.2.msg.tableHash g2 c.2.1),
          (depTableHashes y.2 (y.1.1.1.1.depositPairs c)).map G2Sub.encode)) :=
      Prod.ext rfl hhash
    obtain ⟨hpmem, hpwin⟩ := TwoRunsAggregateOnlyAdversary.pickCallOn_wins
      (pks := fun j => G1Sub.encode (a j • g1))
      (calls := calls) hsig.symm hmem hw
    rw [← hx] at hpmem hpwin
    set pick :=
      TwoRunsAggregateOnlyAdversary.pickCallOn S (fun j => G1Sub.encode (a j • g1)) calls y.1.1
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
    show decide (pick.WinsOn S _ w2.2.msg.signed w2.1 w1.1) = true
    rw [hsg, hh, hhs]
    exact decide_eq_true hpwin
  · intro z hz
    unfold twoRunsAggregateExperiment twoRunsAggregateExperimentOn twoRunsAggregateExperimentAtOn
      Deposit.multiRunAt TwoRunsAggregateOnlyAdversary.withCallsOn at hz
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
    have hpick := length_depositPairs_pick_le (S := S) (pks := fun j => G1Sub.encode (a j • g1))
      (calls := calls) y.1.1 hK1
    obtain ⟨-, -, -, hm1, hc1⟩ := Deposit.mem_support_depQueries a
      (y.1.1.1.1.depositPairs (TwoRunsAggregateOnlyAdversary.pickCallOn S _ calls y.1.1).call) y.2
      hw1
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
private theorem exists_mem_support_runAt
    -- The forger, the listed calls of each forgery, and the secret scalars.
    (adversary : TwoRunsAggregateOnlyAdversary preset n)
    (calls : TwoRunsAggregateForgery preset → List (Array BLSPubkey × ByteArray × BLSSignature))
    (a : Fin n → Scalar)
    {y : TwoRunsAggregateForgery preset ×
      Deposit.MultiState n Scalar G1Sub DepositPayload ByteArray}
    -- Assume `y` is an outcome of the game's run: the forger's run, then the listed calls' hashes.
    (hy : y ∈ support ((simulateQ (Deposit.multiImpl g2 a fun j => a j • g1)
      (Deposit.multiEncodedMain (fun pks => do
        let f ← adversary.main pks
        let _ ← (calls f).mapM f.hashCall
        return f) fun j => a j • g1)).run Deposit.MultiState.init)) :
    -- Its forgery and some state are an outcome of the forger's run.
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

/-- When the list holds every call in `S`, a winning call in `S` is a listed call that wins. -/
theorem twoRunsAggregateAnyFailProbabilityOn_le
    (S : TwoRuns preset → Set (Array BLSPubkey × ByteArray × BLSSignature))
    (adversary : TwoRunsAggregateOnlyAdversary preset n)
    (calls : TwoRunsAggregateForgery preset → List (Array BLSPubkey × ByteArray × BLSSignature))
    -- Assume that the list of each output of the forger's run holds every call in `S` of its runs.
    (hcalls : ∀ a, ∀ z ∈ support (adversary.runAt a), ∀ call ∈ S z.1.toTwoRuns, call ∈ calls z.1) :
    -- Some call in `S` wins at most as often as some listed call wins among `S`.
    twoRunsAggregateAnyFailProbabilityOn S adversary calls ≤
      twoRunsAggregateFailProbabilityOn S adversary calls := by
  unfold twoRunsAggregateAnyFailProbabilityOn twoRunsAggregateFailProbabilityOn
    twoRunsAggregateFailExperiment
  rw [prEvent_bind_eq_lintegral_of_discrete, prEvent_bind_eq_lintegral_of_discrete]
  refine MeasureTheory.lintegral_mono fun a => ?_
  unfold twoRunsAggregateFailExperimentAt
  rw [prEvent_map, prEvent_map]
  refine prEvent_mono_of_support _ _ _ fun y hy hwin => ?_
  obtain ⟨st, hrun⟩ := exists_mem_support_runAt adversary calls a hy
  obtain ⟨call, hw⟩ := of_decide_eq_true hwin
  exact decide_eq_true
    (TwoRunsAggregateForgery.winsAtTableOn_of_winsOn (hcalls a (y.1, st) hrun) hw)

/-- **A call in `S` of two runs rarely wins at the oracle's hashes, when a list holds them.** -/
theorem twoRunsAggregateAnyFailProbabilityOn_le_coCdhAdvantage [NeZero n]
    (S : TwoRuns preset → Set (Array BLSPubkey × ByteArray × BLSSignature))
    (adversary : TwoRunsAggregateOnlyAdversary preset n)
    (calls : TwoRunsAggregateForgery preset → List (Array BLSPubkey × ByteArray × BLSSignature))
    -- Assume that the list of each output of the forger's run holds every call in `S` of its runs.
    (hcalls : ∀ a, ∀ z ∈ support (adversary.runAt a), ∀ call ∈ S z.1.toTwoRuns, call ∈ calls z.1)
    -- The forger makes at most `q` message hashes and `qD` tagged key and extra-data pair hashes.
    {q qD H K : ℕ} (hq : TwoRunsAggregateOnlyHashCallBound adversary q qD)
    -- For each output of the forger, the list has at most `H` calls.
    (hH : ∀ a, ∀ z ∈ support (adversary.runAt a), (calls z.1).length ≤ H ∧
      -- Its calls have at most `K` keys in all, counting each key every time a call lists it.
      ((calls z.1).map fun call => call.1.size).sum ≤ K)
    -- Assume that `2 * (qD + 2 * K) + 1` is at most the scalar field order `r`.
    (hchar : 2 * (qD + 2 * K) + 1 ≤ Fr.modulus) :
    -- Some call in `S` wins at the oracle's hashes at most this often.
    twoRunsAggregateAnyFailProbabilityOn S adversary calls ≤
      -- It is the deposit game's bound at `q + H + 1` message and `qD + 2 * K` deposit hash calls.
      n * ((q + H + 1 : ℕ) * coCdhAdvantage Scalar g1 g2
        (Pop.reduction (F := Scalar) g2
          (((adversary.withCallsOn S calls).toMultiDeposit.toGroup.guess Scalar g1).toPop Scalar)
          (q + H + 1)) +
        ((q + H + 1 + 4 * (qD + 2 * K) + 1 : ℕ) : ℝ≥0∞) * (Fr.modulus : ℝ≥0∞)⁻¹) :=
  (twoRunsAggregateAnyFailProbabilityOn_le S adversary calls hcalls).trans
    (twoRunsAggregateFailProbabilityOn_le_coCdhAdvantage S adversary calls hq hH hchar)

/-! ## The forms at the aggregate calls of the runs -/

/-- Whether some listed call wins at the hashes in the tables of a state.

The call is an aggregate call of the runs and names an honest key that never signed its message.

Its deposits pass the byte check, and its aggregate passes the byte fast aggregate check. -/
def TwoRunsAggregateForgery.WinsAtTable (f : TwoRunsAggregateForgery preset)
    (calls : List (Array BLSPubkey × ByteArray × BLSSignature)) (pks : Fin n → ByteArray)
    (st : Deposit.MultiState n Scalar G1Sub DepositPayload ByteArray) : Prop :=
  f.WinsAtTableOn TwoRuns.aggregateCalls calls pks st

/-- Whether some aggregate call of the runs wins at the hashes in the tables of a state.

A message or deposit pair left out of the tables reads the zero scalar's hash, the identity. -/
def TwoRunsAggregateForgery.AnyWinsAtTable (f : TwoRunsAggregateForgery preset)
    (pks : Fin n → ByteArray)
    (st : Deposit.MultiState n Scalar G1Sub DepositPayload ByteArray) : Prop :=
  f.AnyWinsAtTableOn TwoRuns.aggregateCalls pks st

/-- A winning aggregate call of the runs is a listed winner, when the list holds every one. -/
theorem TwoRunsAggregateForgery.winsAtTable_of_wins
    -- A forgery, a list of calls, the honest keys and a state of the oracles.
    {f : TwoRunsAggregateForgery preset}
    {calls : List (Array BLSPubkey × ByteArray × BLSSignature)} {pks : Fin n → ByteArray}
    {st : Deposit.MultiState n Scalar G1Sub DepositPayload ByteArray}
    -- The list holds every aggregate call of the two runs.
    (hcalls : ∀ call, call ∈ aggregateCalls (f.shared.append f.left) ∪
      aggregateCalls (f.shared.append f.right) → call ∈ calls)
    {call : Array BLSPubkey × ByteArray × BLSSignature}
    -- Some call wins at the hashes in the tables of the state.
    (hw : ({ f with call := call } : TwoRunsAggregateForgery preset).Wins pks st.msg.signed
      (st.msg.tableHash g2 call.2.1) (depTableHashes st (f.depositPairs call))) :
    -- Some listed call wins at those hashes.
    f.WinsAtTable calls pks st :=
  TwoRunsAggregateForgery.winsAtTableOn_of_winsOn hcalls hw

/-- The probability that some listed call wins at the oracle's hashes. -/
noncomputable def twoRunsAggregateFailProbability
    (adversary : TwoRunsAggregateOnlyAdversary preset n)
    (calls : TwoRunsAggregateForgery preset → List (Array BLSPubkey × ByteArray × BLSSignature)) :
    ℝ≥0∞ :=
  twoRunsAggregateFailProbabilityOn TwoRuns.aggregateCalls adversary calls

/-- The probability that some aggregate call of the runs wins at the oracle's hashes.

The game hashes the listed calls, and a call left out of the list reads the zero scalar's hashes.
-/
noncomputable def twoRunsAggregateAnyFailProbability
    (adversary : TwoRunsAggregateOnlyAdversary preset n)
    (calls : TwoRunsAggregateForgery preset → List (Array BLSPubkey × ByteArray × BLSSignature)) :
    ℝ≥0∞ :=
  twoRunsAggregateAnyFailProbabilityOn TwoRuns.aggregateCalls adversary calls

/-- Whether a listed call wins with its decoded hashes and the logged requests. -/
noncomputable def TwoRunsAggregateOnlyAdversary.entryWins (pks : Fin n → ByteArray)
    (signed : List (Fin n × ByteArray))
    (f : TwoRunsAggregateForgery preset)
    (entry : (Array BLSPubkey × ByteArray × BLSSignature) × ByteArray × List ByteArray) : Bool :=
  TwoRunsAggregateOnlyAdversary.entryWinsOn TwoRuns.aggregateCalls pks signed f entry

/-- The forger's runs with the first listed call that wins, or the default call if none does.
-/
noncomputable def TwoRunsAggregateOnlyAdversary.pickCall (pks : Fin n → ByteArray)
    (calls : TwoRunsAggregateForgery preset → List (Array BLSPubkey × ByteArray × BLSSignature))
    (x : (TwoRunsAggregateForgery preset × QueryLog (Deposit.MultiByteSpec n DepositPayload)) ×
      List (ByteArray × List ByteArray)) : TwoRunsAggregateForgery preset :=
  TwoRunsAggregateOnlyAdversary.pickCallOn TwoRuns.aggregateCalls pks calls x

/-- The forger that hashes each listed call and its deposit pairs, then outputs the first winner.
-/
noncomputable def TwoRunsAggregateOnlyAdversary.withCalls
    (adversary : TwoRunsAggregateOnlyAdversary preset n)
    (calls : TwoRunsAggregateForgery preset → List (Array BLSPubkey × ByteArray × BLSSignature)) :
    TwoRunsAggregateAdversary preset n :=
  adversary.withCallsOn TwoRuns.aggregateCalls calls

/-- **A listed aggregate call of two runs rarely wins at the oracle's hashes.** -/
theorem twoRunsAggregateFailProbability_le_coCdhAdvantage [NeZero n]
    -- The forger; the runs' checks are not tied to the oracle, so they only restrict its win.
    (adversary : TwoRunsAggregateOnlyAdversary preset n)
    (calls : TwoRunsAggregateForgery preset → List (Array BLSPubkey × ByteArray × BLSSignature))
    -- The forger makes at most `q` message hashes and `qD` tagged key and extra-data pair hashes.
    {q qD H K : ℕ} (hq : TwoRunsAggregateOnlyHashCallBound adversary q qD)
    -- For each output of the forger, the list has at most `H` calls.
    (hH : ∀ a, ∀ z ∈ support (adversary.runAt a), (calls z.1).length ≤ H ∧
      -- Its calls have at most `K` keys in all, counting each key every time a call lists it.
      ((calls z.1).map fun call => call.1.size).sum ≤ K)
    -- Assume that `2 * (qD + 2 * K) + 1` is at most the scalar field order `r`.
    (hchar : 2 * (qD + 2 * K) + 1 ≤ Fr.modulus) :
    -- With uniform honest scalars, zero included, a listed aggregate call wins at most this often.
    twoRunsAggregateFailProbability adversary calls ≤
      -- It is the deposit game's bound at `q + H + 1` message and `qD + 2 * K` deposit hash calls.
      n * ((q + H + 1 : ℕ) * coCdhAdvantage Scalar g1 g2
        (Pop.reduction (F := Scalar) g2
          (((adversary.withCalls calls).toMultiDeposit.toGroup.guess Scalar g1).toPop Scalar)
          (q + H + 1)) +
        ((q + H + 1 + 4 * (qD + 2 * K) + 1 : ℕ) : ℝ≥0∞) * (Fr.modulus : ℝ≥0∞)⁻¹) :=
  twoRunsAggregateFailProbabilityOn_le_coCdhAdvantage TwoRuns.aggregateCalls adversary calls hq hH
    hchar

/-- When the list holds every aggregate call, a winning one is a listed call that wins. -/
theorem twoRunsAggregateAnyFailProbability_le (adversary : TwoRunsAggregateOnlyAdversary preset n)
    (calls : TwoRunsAggregateForgery preset → List (Array BLSPubkey × ByteArray × BLSSignature))
    -- The list of each output of the forger's run holds every aggregate call of its runs.
    (hcalls : ∀ a, ∀ z ∈ support (adversary.runAt a), ∀ call,
      call ∈ aggregateCalls (z.1.shared.append z.1.left) ∪
        aggregateCalls (z.1.shared.append z.1.right) → call ∈ calls z.1) :
    -- Some aggregate call wins at most as often as some listed aggregate call wins.
    twoRunsAggregateAnyFailProbability adversary calls ≤
      twoRunsAggregateFailProbability adversary calls :=
  twoRunsAggregateAnyFailProbabilityOn_le TwoRuns.aggregateCalls adversary calls hcalls

/-- **An aggregate call of two runs rarely wins at the oracle's hashes, when a list holds them.** -/
theorem twoRunsAggregateAnyFailProbability_le_coCdhAdvantage [NeZero n]
    (adversary : TwoRunsAggregateOnlyAdversary preset n)
    (calls : TwoRunsAggregateForgery preset → List (Array BLSPubkey × ByteArray × BLSSignature))
    -- Each output's list holds every aggregate call of its runs, as the replay of its blocks does.
    (hcalls : ∀ a, ∀ z ∈ support (adversary.runAt a), ∀ call,
      call ∈ aggregateCalls (z.1.shared.append z.1.left) ∪
        aggregateCalls (z.1.shared.append z.1.right) → call ∈ calls z.1)
    -- The forger makes at most `q` message hashes and `qD` tagged key and extra-data pair hashes.
    {q qD H K : ℕ} (hq : TwoRunsAggregateOnlyHashCallBound adversary q qD)
    -- For each output of the forger, the list has at most `H` calls.
    (hH : ∀ a, ∀ z ∈ support (adversary.runAt a), (calls z.1).length ≤ H ∧
      -- Its calls have at most `K` keys in all, counting each key every time a call lists it.
      ((calls z.1).map fun call => call.1.size).sum ≤ K)
    -- Assume that `2 * (qD + 2 * K) + 1` is at most the scalar field order `r`.
    (hchar : 2 * (qD + 2 * K) + 1 ≤ Fr.modulus) :
    -- Some aggregate call of the runs wins at the oracle's hashes at most this often.
    twoRunsAggregateAnyFailProbability adversary calls ≤
      -- It is the deposit game's bound at `q + H + 1` message and `qD + 2 * K` deposit hash calls.
      n * ((q + H + 1 : ℕ) * coCdhAdvantage Scalar g1 g2
        (Pop.reduction (F := Scalar) g2
          (((adversary.withCalls calls).toMultiDeposit.toGroup.guess Scalar g1).toPop Scalar)
          (q + H + 1)) +
        ((q + H + 1 + 4 * (qD + 2 * K) + 1 : ℕ) : ℝ≥0∞) * (Fr.modulus : ℝ≥0∞)⁻¹) :=
  twoRunsAggregateAnyFailProbabilityOn_le_coCdhAdvantage TwoRuns.aggregateCalls adversary calls
    hcalls hq hH hchar

/-- The aggregate calls of the shared, left and right runs of a forger's output.

The calls of the shared run are listed once, not once for each of the two runs. -/
def TwoRunsAggregateForgery.aggregateCallList (f : TwoRunsAggregateForgery preset) :
    List (Array BLSPubkey × ByteArray × BLSSignature) :=
  f.stepList Step.aggregateCallList

/-- Each aggregate call of the two runs of a forger's output is in their list. -/
theorem TwoRunsAggregateForgery.mem_aggregateCallList (f : TwoRunsAggregateForgery preset)
    {call : Array BLSPubkey × ByteArray × BLSSignature}
    (member : call ∈ aggregateCalls (f.shared.append f.left) ∪
      aggregateCalls (f.shared.append f.right)) :
    call ∈ f.aggregateCallList :=
  f.mem_stepList _ (member.imp Run.mem_aggregateCallList Run.mem_aggregateCallList)

/-- The aggregate calls of a forger's output list at most an attestation's validators per call.

The count takes each key every time a call lists it. -/
theorem TwoRunsAggregateForgery.keyCount_aggregateCallList_le
    (f : TwoRunsAggregateForgery preset) :
    (f.aggregateCallList.map fun call => call.1.size).sum ≤
      f.aggregateCallList.length * preset.largestAttesters :=
  sum_map_le fun _ => f.of_mem_stepList _ fun _ _ => Run.keys_size_le_of_mem_aggregateCallList

/-- **An aggregate call of the forger's runs rarely wins, when they hold at most `B` blocks.** -/
theorem twoRunsAggregateAnyFailProbability_le_coCdhAdvantage_of_blockCount_le [NeZero n]
    (adversary : TwoRunsAggregateOnlyAdversary preset n)
    -- The forger makes at most `q` message hashes and `qD` tagged key and extra-data pair hashes.
    {q qD B : ℕ} (hq : TwoRunsAggregateOnlyHashCallBound adversary q qD)
    -- For each output, its shared, left and right runs have at most `B` blocks, each counted once.
    (hB : ∀ a, ∀ z ∈ support (adversary.runAt a),
      z.1.shared.blockCount + z.1.left.blockCount + z.1.right.blockCount ≤ B)
    -- `2 * (qD + 2 * K) + 1` is at most the field order, `K = B * c * v` for `c` calls of `v` keys.
    (hchar : 2 * (qD + 2 * (B * preset.largestAggregateCallsPerBlock * preset.largestAttesters)) +
      1 ≤ Fr.modulus) :
    -- Some aggregate call of the runs wins at the oracle's hashes at most this often.
    twoRunsAggregateAnyFailProbability adversary (·.aggregateCallList) ≤
      -- It is `n` times `q + H + 1` co-CDH advantages plus a field term, with `H = B * c`.
      n * ((q + B * preset.largestAggregateCallsPerBlock + 1 : ℕ) * coCdhAdvantage Scalar g1 g2
        (Pop.reduction (F := Scalar) g2
          (((adversary.withCalls (·.aggregateCallList)).toMultiDeposit.toGroup.guess Scalar
            g1).toPop Scalar)
          (q + B * preset.largestAggregateCallsPerBlock + 1)) +
        -- The field term is `q + H + 1 + 4 * (qD + 2 * K) + 1` over the field order.
        ((q + B * preset.largestAggregateCallsPerBlock + 1 +
          4 * (qD + 2 * (B * preset.largestAggregateCallsPerBlock * preset.largestAttesters)) +
            1 : ℕ) : ℝ≥0∞) * (Fr.modulus : ℝ≥0∞)⁻¹) := by
  refine twoRunsAggregateAnyFailProbability_le_coCdhAdvantage adversary _
    (fun _ z _ _ member => z.1.mem_aggregateCallList member) hq (fun a z hz => ?_) hchar
  -- The replay lists at most `H` calls, with at most `K` keys counted each time a call lists them.
  have calls : z.1.aggregateCallList.length ≤ B * preset.largestAggregateCallsPerBlock :=
    z.1.length_stepList_le _ Run.length_aggregateCallList_le (hB a z hz)
  exact ⟨calls, z.1.keyCount_aggregateCallList_le.trans (Nat.mul_le_mul_right _ calls)⟩

end EthLib.Consensus.DirectSafety
