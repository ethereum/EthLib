module

public import EthLib.Cryptography.Proofs.Bls.Security.MultiDepositBytes
public import EthLib.Cryptography.Proofs.Bls.Security.MultiKeyLog
import EthLib.Base.Proofs.MapM

/-!
# Proofs: the logged queries of a byte forger in the deposit game

The message signed list of the game holds the message signing requests of the forger's log.

Logging the queries leaves the game's outputs and states as they were.

Hash calls on encoded keys and messages pass through the byte layer to the group game.
-/

@[expose] public section

namespace EthLib.Cryptography.Bls.Security.Deposit

open OracleComp OracleSpec

variable {n : ℕ} {D : Type} [DecidableEq D]

/-- The message signing request of a query of the game, if it is one. -/
def MultiByteSpec.signRequest : (Deposit.MultiByteSpec n D).Domain → Option (Fin n × ByteArray)
  | .inl _ => none
  | .inr (.inl _) => none
  | .inr (.inr (j, .inl m)) => some (j, m)
  | .inr (.inr (_, .inr _)) => none

/-- The message signing requests of a log of the game's queries, in order. -/
def MultiByteSpec.signRequests (log : QueryLog (Deposit.MultiByteSpec n D)) :
    List (Fin n × ByteArray) :=
  log.filterMap fun entry => MultiByteSpec.signRequest entry.1

/-- Coins lifted into the game leave its state alone. -/
theorem run_multiImpl_liftM (a : Fin n → Scalar) {α : Type} (p : ProbComp α)
    (st : Deposit.MultiState n Scalar G1Sub D ByteArray) :
    (simulateQ (Deposit.multiImpl g2 a fun j => a j • g1)
        (liftM p : OracleComp (Deposit.MultiGroupSpec n D) α)).run st =
      (·, st) <$> p :=
  Security.run_simulateQ_liftM_of_coins _ (fun _ _ => rfl) p st

omit [DecidableEq D] in
/-- A step on the message part of the game keeps the deposit part of the state. -/
theorem mem_support_multiOnMsg {α : Type}
    {step : StateT (Security.MultiState n Scalar ByteArray) ProbComp α}
    {st : Deposit.MultiState n Scalar G1Sub D ByteArray}
    {w : α × Deposit.MultiState n Scalar G1Sub D ByteArray}
    (hw : w ∈ support ((Deposit.multiOnMsg step).run st)) :
    ∃ z ∈ support (step.run st.msg), w = (z.1, { st with msg := z.2 }) := by
  change w ∈ support ((fun z => (z.1, { st with msg := z.2 })) <$> step st.msg) at hw
  rw [support_map] at hw
  obtain ⟨z, hz, rfl⟩ := hw
  exact ⟨z, hz, rfl⟩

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
theorem signed_of_mem_support_query
    -- The secret scalars `a` of the honest keys `a j g1`.
    (a : Fin n → Scalar)
    -- A query `t` of the byte game, a cache `c` of the byte layer and a state `st` of the game.
    (t : (Deposit.MultiByteSpec n D).Domain) (c : List ((ByteArray × D) × Scalar))
    (st : Deposit.MultiState n Scalar G1Sub D ByteArray)
    -- An answer with a cache and a state.
    {w : ((Deposit.MultiByteSpec n D).Range t × List ((ByteArray × D) × Scalar)) ×
      Deposit.MultiState n Scalar G1Sub D ByteArray}
    -- `w` is a possible outcome of `t` through the byte layer and the group game.
    (hw : w ∈ support ((simulateQ (Deposit.multiImpl g2 a fun j => a j • g1)
      ((simulateQ (Deposit.multiEncodingImpl n D)
        (query (spec := Deposit.MultiByteSpec n D) t)).run c)).run st)) :
    -- The signed list gains the message signing request of `t`, if `t` is one.
    w.2.msg.signed = st.msg.signed ++ MultiByteSpec.signRequests [⟨t, w.1.1⟩] := by
  rcases t with k | (m | p) | ⟨j, m | d⟩
  · simp only [add_apply_inl, HasQuery.instOfMonadLift_query, simulateQ_query,
      OracleQuery.input_query, OracleQuery.cont_query, multiEncodingImpl, id_map,
      StateT.run_monadLift, monadLift_self, bind_pure_comp, simulateQ_map, multiImpl,
      StateT.run_map, MonadAttach.support_map, Set.mem_image, MonadAttach.mem_support,
      Prod.exists] at hw
    obtain ⟨x, b, hb, rfl⟩ := hw
    change (x, b) ∈ support ((fun y : Fin (k + 1) => (y, st)) <$>
      (query (spec := unifSpec) k : ProbComp (Fin (k + 1)))) at hb
    simp only [support_map, Set.mem_image, Prod.mk.injEq] at hb
    obtain ⟨_, -, -, rfl⟩ := hb
    simp [MultiByteSpec.signRequests, MultiByteSpec.signRequest]
  · simp only [add_apply_inr, add_apply_inl, HasQuery.instOfMonadLift_query, simulateQ_query,
      OracleQuery.input_query, OracleQuery.cont_query, multiEncodingImpl, liftM_map,
      Functor.map_map, id_eq, StateT.run_map, StateT.run_monadLift, monadLift_self,
      bind_pure_comp, simulateQ_map, multiImpl, id_map, MonadAttach.support_map, Set.mem_image,
      MonadAttach.mem_support, Prod.exists, AddSubgroup.exists_zmultiples] at hw
    obtain ⟨_, b, hb, rfl⟩ := hw
    obtain ⟨z, hz, hzb⟩ := mem_support_multiOnMsg hb
    rw [Prod.mk.injEq] at hzb
    obtain ⟨-, rfl⟩ := hzb
    simpa [MultiByteSpec.signRequests, MultiByteSpec.signRequest] using
      signed_of_mem_support_multiHash hz
  · simp only [add_apply_inr, add_apply_inl, StateT.run, HasQuery.instOfMonadLift_query,
      simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, multiEncodingImpl,
      id_map, MonadAttach.mem_support] at hw
    split at hw
    · simp only [simulateQ_map, simulateQ_spec_query] at hw
      change w ∈ support (StateT.run (_ <$> Deposit.multiDepHash g2 _) st) at hw
      rw [StateT.run_map, support_map] at hw
      obtain ⟨z, hz, rfl⟩ := hw
      simp [MultiByteSpec.signRequests, MultiByteSpec.signRequest,
        msg_of_mem_support_multiDepHash hz]
    · split at hw
      · simp only [simulateQ_pure] at hw
        change w ∈ support (StateT.run (pure _ : StateT
          (Deposit.MultiState n Scalar G1Sub D ByteArray) ProbComp
          (ByteArray × List ((ByteArray × D) × Scalar))) st) at hw
        rw [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hw
        subst hw
        simp [MultiByteSpec.signRequests, MultiByteSpec.signRequest]
      · simp only [simulateQ_map] at hw
        change w ∈ support (StateT.run (_ <$> simulateQ (Deposit.multiImpl g2 a fun j => a j • g1)
          (liftM ($ᵗ Scalar : ProbComp Scalar) :
            OracleComp (Deposit.MultiGroupSpec n D) Scalar)) st) at hw
        rw [StateT.run_map, run_multiImpl_liftM, support_map, support_map] at hw
        obtain ⟨_, ⟨_, -, rfl⟩, rfl⟩ := hw
        simp [MultiByteSpec.signRequests, MultiByteSpec.signRequest]
  · simp only [add_apply_inr, HasQuery.instOfMonadLift_query, simulateQ_query,
      OracleQuery.input_query, OracleQuery.cont_query, multiEncodingImpl, liftM_map,
      Functor.map_map, id_eq, StateT.run_map, StateT.run_monadLift, monadLift_self,
      bind_pure_comp, simulateQ_map, multiImpl, id_map, MonadAttach.support_map, Set.mem_image,
      MonadAttach.mem_support, Prod.exists, AddSubgroup.exists_zmultiples] at hw
    obtain ⟨_, b, hb, rfl⟩ := hw
    obtain ⟨z, hz, hzb⟩ := mem_support_multiOnMsg hb
    rw [Prod.mk.injEq] at hzb
    obtain ⟨-, rfl⟩ := hzb
    simpa [MultiByteSpec.signRequests, MultiByteSpec.signRequest] using
      signed_of_mem_support_multiSign hz
  · simp only [add_apply_inr, HasQuery.instOfMonadLift_query, simulateQ_query,
      OracleQuery.input_query, OracleQuery.cont_query, multiEncodingImpl, liftM_map,
      Functor.map_map, id_eq, StateT.run_map, StateT.run_monadLift, monadLift_self,
      bind_pure_comp, simulateQ_map, multiImpl, id_map, MonadAttach.support_map, Set.mem_image,
      MonadAttach.mem_support, Prod.exists, AddSubgroup.exists_zmultiples] at hw
    obtain ⟨_, b, hb, rfl⟩ := hw
    change _ ∈ support ((fun z => (a j • z.1, z.2)) <$>
      (Deposit.multiDepHash g2 (a j • g1, d)).run st) at hb
    simp only [support_map, Set.mem_image, Prod.mk.injEq] at hb
    obtain ⟨z, hz, -, rfl⟩ := hb
    simp [MultiByteSpec.signRequests, MultiByteSpec.signRequest,
      msg_of_mem_support_multiDepHash hz]

/-- A logged run of the game adds the logged message signing requests to the signed list. -/
theorem signed_of_mem_support_withQueryLog
    -- The secret scalars `a` of the honest keys `a j g1`, and a result type.
    (a : Fin n → Scalar) {α : Type}
    -- A computation `oa` of the byte game.
    (oa : OracleComp (Deposit.MultiByteSpec n D) α)
    -- A cache `c` of the byte layer and a state `st` of the game.
    (c : List ((ByteArray × D) × Scalar))
    (st : Deposit.MultiState n Scalar G1Sub D ByteArray)
    -- A result with its query log, a cache and a state.
    {z : ((α × QueryLog (Deposit.MultiByteSpec n D)) ×
      List ((ByteArray × D) × Scalar)) ×
        Deposit.MultiState n Scalar G1Sub D ByteArray}
    -- `z` is a possible outcome of the logged run of `oa` through both layers.
    (hz : z ∈ support ((simulateQ (Deposit.multiImpl g2 a fun j => a j • g1)
      ((simulateQ (Deposit.multiEncodingImpl n D) oa.withQueryLog).run c)).run st)) :
    -- The signed list gains the message signing requests of the log, in order.
    z.2.msg.signed = st.msg.signed ++ MultiByteSpec.signRequests z.1.1.2 :=
  -- The run through both layers is a run on the cache and the state together.
  list_of_mem_support_run_withQueryLog
    (fun oa s => (fun z => (z.1.1, (z.1.2, z.2))) <$>
      (simulateQ (Deposit.multiImpl g2 a fun j => a j • g1)
        ((simulateQ (Deposit.multiEncodingImpl n D) oa).run s.1)).run s.2)
    (fun x s => by simp)
    (fun oa f s => by
      simp only [simulateQ_bind, StateT.run_bind, map_bind, bind_map_left])
    (fun s => s.2.msg.signed) MultiByteSpec.signRequest
    (fun t s w hw => by
      rw [support_map] at hw
      obtain ⟨w', hw', rfl⟩ := hw
      exact signed_of_mem_support_query a t s.1 s.2 hw')
    oa (c, st) (z := (z.1.1, (z.1.2, z.2))) (by rw [support_map]; exact ⟨z, hz, rfl⟩)

/-- Logging the queries leaves the game's outputs, cache and states as they were. -/
theorem map_run_withQueryLog
    -- The secret scalars `a` of the honest keys `a j g1`, and a result type.
    (a : Fin n → Scalar) {α : Type}
    -- A computation `oa` of the byte game, and a cache `c` of the byte layer.
    (oa : OracleComp (Deposit.MultiByteSpec n D) α) (c : List ((ByteArray × D) × Scalar))
    -- A state `st` of the game.
    (st : Deposit.MultiState n Scalar G1Sub D ByteArray) :
    -- The logged run of `oa` through both layers, with its log dropped.
    (fun z => ((z.1.1.1, z.1.2), z.2)) <$>
        (simulateQ (Deposit.multiImpl g2 a fun j => a j • g1)
          ((simulateQ (Deposit.multiEncodingImpl n D) oa.withQueryLog).run c)).run st =
      -- It is the run of `oa` without the log.
      (simulateQ (Deposit.multiImpl g2 a fun j => a j • g1)
        ((simulateQ (Deposit.multiEncodingImpl n D) oa).run c)).run st := by
  conv_rhs => rw [← loggingOracle.fst_map_run_simulateQ oa]
  simp only [simulateQ_map, StateT.run_map]
  rfl

/-- A byte deposit hash call of an encoded key passes to the group game and keeps the cache. -/
theorem run_simulateQ_depQuery
    -- A key `P` of the subgroup, an extra payload `d`, and a cache `c` of the byte layer.
    (P : G1Sub) (d : D)
    (c : List ((ByteArray × D) × Scalar)) :
    -- The byte deposit hash of the encoding of `P` with `d`, from `c`, is the following.
    (simulateQ (Deposit.multiEncodingImpl n D)
        (query (spec := Deposit.MultiByteSpec n D)
          (.inr (.inl (.inr (G1Sub.encode P, d)))))).run c =
      -- It is the group deposit hash of `(P, d)`, with the answer encoded and `c` kept.
      (fun σ => (G2Sub.encode σ, c)) <$>
        (query (spec := Deposit.MultiGroupSpec n D) (.inr (.inl (.inr (P, d)))) :
          OracleComp (Deposit.MultiGroupSpec n D) G2Sub) := by
  -- Prove it for any pair whose key decodes to `P`, so the kernel never evaluates the encoding.
  suffices key : ∀ p : ByteArray × D, decodeKey p.1 = some P →
      (simulateQ (Deposit.multiEncodingImpl n D)
        (query (spec := Deposit.MultiByteSpec n D) (.inr (.inl (.inr p))))).run c =
      (fun σ => (G2Sub.encode σ, c)) <$>
        (query (spec := Deposit.MultiGroupSpec n D) (.inr (.inl (.inr (P, p.2)))) :
          OracleComp (Deposit.MultiGroupSpec n D) G2Sub) from key _ (decodeKey_encode P)
  intro p hdec
  rw [simulateQ_HasQuery_query]
  unfold Deposit.multiEncodingImpl
  rw [QueryImpl.mk_apply]
  dsimp only [StateT.run]
  rw [hdec]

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
  rw [simulateQ_HasQuery_query]
  unfold Deposit.multiEncodingImpl
  rw [QueryImpl.mk_apply]
  change StateT.run (StateT.lift _) c = _
  rw [StateT.run_lift, bind_pure_comp, monadLift_self, Functor.map_map]

/-- A message hash call of the group game answers its table entry and adds one message call. -/
theorem mem_support_msgQuery
    -- The secret scalars `a` of the honest keys `a j g1`, and a message `m`.
    (a : Fin n → Scalar) (m : ByteArray)
    -- A state `st` of the game, and an answer `w` with a state.
    (st : Deposit.MultiState n Scalar G1Sub D ByteArray)
    {w : G2Sub × Deposit.MultiState n Scalar G1Sub D ByteArray}
    -- `w` is a possible outcome of the message hash of `m` from `st`.
    (hw : w ∈ support ((simulateQ (Deposit.multiImpl g2 a fun j => a j • g1)
      (query (spec := Deposit.MultiGroupSpec n D) (.inr (.inl (.inl m))))).run st)) :
    -- The new message table has an entry `(i, s)` for `m`, and the answer is `s g2`.
    (∃ i s, lookup m w.2.msg.table = some (i, s) ∧ w.1 = s • g2) ∧
      -- The message table only grows at its end.
      (∃ r, w.2.msg.table = st.msg.table ++ r) ∧
      -- The signed list stays.
      w.2.msg.signed = st.msg.signed ∧
      -- The count of message calls goes up by one.
      w.2.msg.calls = st.msg.calls + 1 ∧
      -- The deposit part of the state stays.
      w.2.dep = st.dep := by
  rw [simulateQ_HasQuery_query] at hw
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
theorem mem_support_depQueries
    -- The secret scalars `a` of the honest keys `a j g1`.
    (a : Fin n → Scalar)
    -- A list `l` of keys with payloads and signatures.
    (l : List (G1Sub × D × G2Sub))
    -- A state `st` of the game, and answers `p` with a state.
    (st : Deposit.MultiState n Scalar G1Sub D ByteArray)
    {p : List G2Sub × Deposit.MultiState n Scalar G1Sub D ByteArray}
    -- `p` is a possible outcome of the deposit hashes of the pairs of `l` from `st`.
    (hp : p ∈ support ((simulateQ (Deposit.multiImpl g2 a fun j => a j • g1)
      (depQueries l)).run st)) :
    -- Each answer is the scalar of its pair in the new deposit table, times `g2`.
    p.1 = l.map (fun k => scalarLookup (k.1, k.2.1) p.2.dep.table • g2) ∧
      -- Every pair of `l` has an entry in the new deposit table.
      (∀ k ∈ l, ∃ i s, lookup (k.1, k.2.1) p.2.dep.table = some (i, s)) ∧
      -- The deposit table only grows at its end.
      (∃ r, p.2.dep.table = st.dep.table ++ r) ∧
      -- The message part of the state stays.
      p.2.msg = st.msg ∧
      -- The count of deposit calls goes up by the length of `l`.
      p.2.dep.calls = st.dep.calls + l.length :=
  mem_support_mapM_hash (Deposit.multiImpl g2 a fun j => a j • g1)
    (fun k : G1Sub × D × G2Sub =>
      query (spec := Deposit.MultiGroupSpec n D) (.inr (.inl (.inr (k.1, k.2.1)))))
    (fun k : G1Sub × D × G2Sub => (k.1, k.2.1)) g2 (fun st => st.dep) (fun st => st.msg)
    (fun k st w hw => by
      rw [simulateQ_HasQuery_query] at hw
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
  unfold Deposit.decodeDepositKeys
  cases h : l.mapM
      (fun k => (decodeKey k.1).map fun x => (x, k.2.1, (decodeSignature k.2.2).getD 0)) with
  | none => simp
  | some r => simp [EthLib.Base.mapM_some_length h]

end EthLib.Cryptography.Bls.Security.Deposit
