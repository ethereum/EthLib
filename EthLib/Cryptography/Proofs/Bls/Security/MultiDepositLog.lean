module

public import EthLib.Cryptography.Proofs.Bls.Security.MultiDepositBytes
public import VCVio.OracleComp.QueryTracking.LoggingOracle.Core
import VCVio.OracleComp.SimSemantics.StateT.StateSeparating

/-!
# Proofs: the logged queries of a byte forger in the deposit game

The message signed list of the game holds the message signing requests of the forger's log.

Hash calls on encoded keys and messages pass through the byte layer to the group game.
-/

@[expose] public section

namespace EthLib.Cryptography.Bls.Security.Deposit

open OracleComp OracleSpec

variable {n : ℕ} {D : Type} [DecidableEq D]

/-- The message signing requests of a log of the game's queries, in order. -/
def MultiByteSpec.signRequests (log : QueryLog (Deposit.MultiByteSpec n D)) :
    List (Fin n × ByteArray) :=
  log.filterMap fun entry => match entry.1 with
    | .inr (.inr (j, .inl m)) => some (j, m)
    | _ => none

/-- Coins lifted into the game leave its state alone. -/
theorem run_multiImpl_liftM (a : Fin n → Scalar) {α : Type} (p : ProbComp α)
    (st : Deposit.MultiState n Scalar G1Sub D ByteArray) :
    (simulateQ (Deposit.multiImpl g2 a fun j => a j • g1)
        (liftM p : OracleComp (Deposit.MultiGroupSpec n D) α)).run st =
      (·, st) <$> p := by
  rw [← OracleComp.liftComp_eq_liftM]
  refine QueryImpl.Stateful.simulateQ_liftComp_run_of_query _ (fun t s => ?_) p st
  rw [liftComp_query]
  change (simulateQ (Deposit.multiImpl g2 a fun j => a j • g1)
    (liftM ((Deposit.MultiGroupSpec n D).query (.inl t)))).run s = _
  rw [simulateQ_spec_query]
  rfl

omit [DecidableEq D] in
/-- A message hash call of the game keeps the signed list. -/
theorem signed_of_mem_support_multiHash {m : ByteArray}
    {st : Deposit.MultiState n Scalar G1Sub D ByteArray}
    {w : G2Sub × Deposit.MultiState n Scalar G1Sub D ByteArray}
    (hw : w ∈ support ((Deposit.multiOnMsg (multiHash (n := n) (F := Scalar) g2 m)).run st)) :
    w.2.msg.signed = st.msg.signed := by
  change w ∈ support ((fun z => (z.1, { st with msg := z.2 })) <$>
    ((fun z => (z.1, { st.msg with table := z.2.table, calls := z.2.calls })) <$>
      hash g2 m ⟨st.msg.table, [], st.msg.calls⟩)) at hw
  simp only [support_map, Set.mem_image] at hw
  obtain ⟨_, ⟨z, -, rfl⟩, rfl⟩ := hw
  rfl

omit [DecidableEq D] in
/-- A message signing request of the game is added to the signed list. -/
theorem signed_of_mem_support_multiSign {a : Fin n → Scalar} {j : Fin n} {m : ByteArray}
    {st : Deposit.MultiState n Scalar G1Sub D ByteArray}
    {w : G2Sub × Deposit.MultiState n Scalar G1Sub D ByteArray}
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
theorem msg_of_mem_support_multiDepHash {p : G1Sub × D}
    {st : Deposit.MultiState n Scalar G1Sub D ByteArray}
    {w : G2Sub × Deposit.MultiState n Scalar G1Sub D ByteArray}
    (hw : w ∈ support ((Deposit.multiDepHash (n := n) (F := Scalar) (M := ByteArray) g2 p).run
      st)) : w.2.msg = st.msg := by
  change w ∈ support ((fun z => (z.1, { st with dep := z.2 })) <$> hash g2 p st.dep) at hw
  simp only [support_map, Set.mem_image] at hw
  obtain ⟨z, -, rfl⟩ := hw
  rfl

/-- One query of the game adds its message signing request to the signed list. -/
theorem signed_of_mem_support_query (a : Fin n → Scalar)
    (t : (Deposit.MultiByteSpec n D).Domain) (c : List ((ByteArray × D) × Scalar))
    (st : Deposit.MultiState n Scalar G1Sub D ByteArray)
    {w : ((Deposit.MultiByteSpec n D).Range t × List ((ByteArray × D) × Scalar)) ×
      Deposit.MultiState n Scalar G1Sub D ByteArray}
    (hw : w ∈ support ((simulateQ (Deposit.multiImpl g2 a fun j => a j • g1)
      ((simulateQ (Deposit.multiEncodingImpl n D)
        (query (spec := Deposit.MultiByteSpec n D) t)).run c)).run st)) :
    w.2.msg.signed = st.msg.signed ++ MultiByteSpec.signRequests [⟨t, w.1.1⟩] := by
  rcases t with k | (m | p) | ⟨j, m | d⟩
  · simp [Deposit.multiEncodingImpl, Deposit.multiImpl] at hw
    obtain ⟨x, b, hb, rfl⟩ := hw
    change (x, b) ∈ support ((fun y : Fin (k + 1) => (y, st)) <$>
      (query (spec := unifSpec) k : ProbComp (Fin (k + 1)))) at hb
    simp only [support_map, Set.mem_image, Prod.mk.injEq] at hb
    obtain ⟨_, -, -, rfl⟩ := hb
    simp [MultiByteSpec.signRequests]
  · simp [Deposit.multiEncodingImpl, Deposit.multiImpl] at hw
    obtain ⟨_, b, hb, rfl⟩ := hw
    simpa [MultiByteSpec.signRequests] using signed_of_mem_support_multiHash hb
  · simp [Deposit.multiEncodingImpl, StateT.run] at hw
    split at hw
    · simp only [simulateQ_map, simulateQ_spec_query] at hw
      change w ∈ support (StateT.run (_ <$> Deposit.multiDepHash g2 _) st) at hw
      rw [StateT.run_map, support_map] at hw
      obtain ⟨z, hz, rfl⟩ := hw
      simp [MultiByteSpec.signRequests, msg_of_mem_support_multiDepHash hz]
    · split at hw
      · simp only [simulateQ_pure] at hw
        change w ∈ support (StateT.run (pure _ : StateT
          (Deposit.MultiState n Scalar G1Sub D ByteArray) ProbComp
          (ByteArray × List ((ByteArray × D) × Scalar))) st) at hw
        rw [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hw
        subst hw
        simp [MultiByteSpec.signRequests]
      · simp only [simulateQ_map] at hw
        change w ∈ support (StateT.run (_ <$> simulateQ (Deposit.multiImpl g2 a fun j => a j • g1)
          (liftM ($ᵗ Scalar : ProbComp Scalar) :
            OracleComp (Deposit.MultiGroupSpec n D) Scalar)) st) at hw
        rw [StateT.run_map, run_multiImpl_liftM, support_map, support_map] at hw
        obtain ⟨_, ⟨_, -, rfl⟩, rfl⟩ := hw
        simp [MultiByteSpec.signRequests]
  · simp [Deposit.multiEncodingImpl, Deposit.multiImpl] at hw
    obtain ⟨_, b, hb, rfl⟩ := hw
    simpa [MultiByteSpec.signRequests] using signed_of_mem_support_multiSign hb
  · simp [Deposit.multiEncodingImpl, Deposit.multiImpl] at hw
    obtain ⟨_, b, hb, rfl⟩ := hw
    change _ ∈ support ((fun z => (a j • z.1, z.2)) <$>
      (Deposit.multiDepHash g2 (a j • g1, d)).run st) at hb
    simp only [support_map, Set.mem_image, Prod.mk.injEq] at hb
    obtain ⟨z, hz, -, rfl⟩ := hb
    simp [MultiByteSpec.signRequests, msg_of_mem_support_multiDepHash hz]

/-- A logged run of the game adds the logged message signing requests to the signed list. -/
theorem signed_of_mem_support_withQueryLog (a : Fin n → Scalar) {α : Type}
    (oa : OracleComp (Deposit.MultiByteSpec n D) α)
    (c : List ((ByteArray × D) × Scalar))
    (st : Deposit.MultiState n Scalar G1Sub D ByteArray)
    {z : ((α × QueryLog (Deposit.MultiByteSpec n D)) ×
      List ((ByteArray × D) × Scalar)) ×
        Deposit.MultiState n Scalar G1Sub D ByteArray}
    (hz : z ∈ support ((simulateQ (Deposit.multiImpl g2 a fun j => a j • g1)
      ((simulateQ (Deposit.multiEncodingImpl n D) oa.withQueryLog).run c)).run st)) :
    z.2.msg.signed = st.msg.signed ++ MultiByteSpec.signRequests z.1.1.2 := by
  induction oa using OracleComp.inductionOn generalizing c st z with
  | pure x =>
    simp at hz
    subst hz
    simp [MultiByteSpec.signRequests]
  | query_bind t k ih =>
    rw [withQueryLog_bind, withQueryLog_query, bind_assoc] at hz
    simp only [pure_bind, simulateQ_bind, simulateQ_map, StateT.run_bind, StateT.run_map,
      support_bind, support_map, Set.mem_iUnion, Set.mem_image] at hz
    obtain ⟨w, hw, v, hv, rfl⟩ := hz
    rw [ih w.1.1 w.1.2 w.2 hv, signed_of_mem_support_query a t c st hw, List.append_assoc]
    rw [show (Prod.map id (fun x => [⟨t, w.1.1⟩] ++ x) v.1.1).2 = [⟨t, w.1.1⟩] ++ v.1.1.2 from rfl]
    unfold MultiByteSpec.signRequests
    rw [List.filterMap_append]

/-- The deposit hash calls of a list in the group game. -/
noncomputable def depQueries (l : List (G1Sub × D × G2Sub)) :
    OracleComp (Deposit.MultiGroupSpec n D) (List G2Sub) :=
  l.mapM fun k => query (spec := Deposit.MultiGroupSpec n D) (.inr (.inl (.inr (k.1, k.2.1))))

/-- A byte deposit hash call of an encoded key passes to the group game and keeps the cache. -/
theorem run_simulateQ_depQuery (P : G1Sub) (d : D)
    (c : List ((ByteArray × D) × Scalar)) :
    (simulateQ (Deposit.multiEncodingImpl n D)
        (query (spec := Deposit.MultiByteSpec n D)
          (.inr (.inl (.inr (G1Sub.encode P, d)))))).run c =
      (fun σ => (G2Sub.encode σ, c)) <$>
        (query (spec := Deposit.MultiGroupSpec n D) (.inr (.inl (.inr (P, d)))) :
          OracleComp (Deposit.MultiGroupSpec n D) G2Sub) := by
  have hdec := decodeKey_encode P
  generalize G1Sub.encode P = b at hdec ⊢
  rw [simulateQ_HasQuery_query]
  rw [Deposit.multiEncodingImpl.eq_3, StateT.run]
  split
  · rename_i P' hP'
    rw [hdec] at hP'
    cases hP'
    rfl
  · rename_i hnone
    rw [hdec] at hnone
    cases hnone

/-- The byte deposit hash calls of encoded keys pass to the group game and keep the cache. -/
theorem run_simulateQ_depQueries (l : List (G1Sub × D × G2Sub))
    (c : List ((ByteArray × D) × Scalar)) :
    (simulateQ (Deposit.multiEncodingImpl n D) (l.mapM fun k =>
        query (spec := Deposit.MultiByteSpec n D)
          (.inr (.inl (.inr (G1Sub.encode k.1, k.2.1)))))).run c =
      (fun hs => (hs.map G2Sub.encode, c)) <$> depQueries l := by
  induction l generalizing c with
  | nil => simp [depQueries]
  | cons k rest ih =>
    simp only [List.mapM_cons, simulateQ_bind, simulateQ_pure, StateT.run_bind, StateT.run_pure,
      ih]
    rw [run_simulateQ_depQuery, bind_map_left]
    simp only [depQueries, List.mapM_cons, map_bind, map_pure, List.map_cons, bind_map_left]

/-- A byte message hash call passes to the group game and keeps the cache. -/
theorem run_simulateQ_msgQuery (m : ByteArray)
    (c : List ((ByteArray × D) × Scalar)) :
    (simulateQ (Deposit.multiEncodingImpl n D)
        (query (spec := Deposit.MultiByteSpec n D) (.inr (.inl (.inl m))))).run c =
      (fun h => (G2Sub.encode h, c)) <$>
        (query (spec := Deposit.MultiGroupSpec n D) (.inr (.inl (.inl m))) :
          OracleComp (Deposit.MultiGroupSpec n D) G2Sub) := by
  rw [simulateQ_HasQuery_query, Deposit.multiEncodingImpl.eq_2]
  change StateT.run (StateT.lift _) c = _
  rw [StateT.run_lift, bind_pure_comp, monadLift_self, Functor.map_map]

/-- A message hash call of the group game answers its table entry, and touches only that table.
-/
theorem mem_support_msgQuery (a : Fin n → Scalar) (m : ByteArray)
    (st : Deposit.MultiState n Scalar G1Sub D ByteArray)
    {w : G2Sub × Deposit.MultiState n Scalar G1Sub D ByteArray}
    (hw : w ∈ support ((simulateQ (Deposit.multiImpl g2 a fun j => a j • g1)
      (query (spec := Deposit.MultiGroupSpec n D) (.inr (.inl (.inl m))))).run st)) :
    (∃ i s, lookup m w.2.msg.table = some (i, s) ∧ w.1 = s • g2) ∧
      (∃ r, w.2.msg.table = st.msg.table ++ r) ∧ w.2.msg.signed = st.msg.signed ∧
      w.2.msg.calls = st.msg.calls + 1 ∧ w.2.dep = st.dep := by
  rw [simulateQ_HasQuery_query, Deposit.multiImpl.eq_2] at hw
  change w ∈ support ((fun z => (z.1, { st with msg := z.2 })) <$>
    ((fun z => (z.1, { st.msg with table := z.2.table, calls := z.2.calls })) <$>
      hash g2 m ⟨st.msg.table, [], st.msg.calls⟩)) at hw
  simp only [support_map, Set.mem_image] at hw
  obtain ⟨_, ⟨z, hz, rfl⟩, rfl⟩ := hw
  obtain ⟨hl, htable, -, hcalls⟩ := mem_support_hash hz
  refine ⟨hl, ?_, rfl, hcalls, rfl⟩
  rcases htable with h | ⟨e, h⟩
  · exact ⟨[], by simp [h]⟩
  · exact ⟨[e], h⟩

/-- The deposit hash calls of the group game answer their table entries and keep the message part.
-/
theorem mem_support_depQueries (a : Fin n → Scalar)
    (l : List (G1Sub × D × G2Sub))
    (st : Deposit.MultiState n Scalar G1Sub D ByteArray)
    {p : List G2Sub × Deposit.MultiState n Scalar G1Sub D ByteArray}
    (hp : p ∈ support ((simulateQ (Deposit.multiImpl g2 a fun j => a j • g1)
      (depQueries l)).run st)) :
    p.1 = l.map (fun k => scalarLookup (k.1, k.2.1) p.2.dep.table • g2) ∧
      (∀ k ∈ l, ∃ i s, lookup (k.1, k.2.1) p.2.dep.table = some (i, s)) ∧
      (∃ r, p.2.dep.table = st.dep.table ++ r) ∧ p.2.msg = st.msg ∧
      p.2.dep.calls = st.dep.calls + l.length :=
  mem_support_mapM_hash (Deposit.multiImpl g2 a fun j => a j • g1)
    (fun k : G1Sub × D × G2Sub =>
      query (spec := Deposit.MultiGroupSpec n D) (.inr (.inl (.inr (k.1, k.2.1)))))
    (fun k : G1Sub × D × G2Sub => (k.1, k.2.1)) g2 (fun st => st.dep) (fun st => st.msg)
    (fun k st w hw => by
      rw [simulateQ_HasQuery_query, Deposit.multiImpl.eq_3] at hw
      change w ∈ support ((fun z => (z.1, { st with dep := z.2 })) <$>
        hash g2 (k.1, k.2.1) st.dep) at hw
      simp only [support_map, Set.mem_image] at hw
      obtain ⟨z, hz, rfl⟩ := hw
      obtain ⟨hl, htable, -, hcalls⟩ := mem_support_hash hz
      refine ⟨hl, ?_, rfl, hcalls⟩
      rcases htable with h | ⟨e, h⟩
      · exact ⟨[], by simp [h]⟩
      · exact ⟨[e], h⟩) l st p hp

omit [DecidableEq D] in
/-- Decoding the keys of a forgery keeps at most as many keys. -/
theorem length_decodeDepositKeys_le (l : List (ByteArray × D × ByteArray)) :
    (Deposit.decodeDepositKeys l).length ≤ l.length := by
  -- An `Option` map that succeeds keeps the length.
  have hlen : ∀ (l : List (ByteArray × D × ByteArray)) r,
      l.mapM (fun k => (decodeKey k.1).map fun x => (x, k.2.1, (decodeSignature k.2.2).getD 0)) =
        some r → r.length = l.length := by
    intro l
    induction l with
    | nil => simp
    | cons k rest ih =>
      intro r hr
      simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff,
        Option.pure_def, Option.some.injEq] at hr
      obtain ⟨x, -, rs, hrs, rfl⟩ := hr
      simp [ih rs hrs]
  unfold Deposit.decodeDepositKeys
  cases h : l.mapM
      (fun k => (decodeKey k.1).map fun x => (x, k.2.1, (decodeSignature k.2.2).getD 0)) with
  | none => simp
  | some r => simp [hlen l r h]

end EthLib.Cryptography.Bls.Security.Deposit
