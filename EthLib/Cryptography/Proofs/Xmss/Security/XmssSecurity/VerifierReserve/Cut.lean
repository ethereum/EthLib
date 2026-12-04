module

public import EthLib.Cryptography.Proofs.Xmss.Security.XmssSecurity.Proof.ConsistentQueryBound
public import VCVio.OracleComp.QueryTracking.WeightedCap

/-!
# Proofs: reserving the verifier's calls cuts the adversary's own budget

Take a model game whose budget, after key generation, is `q` hash calls on every run.

Let every accepting verification need `V` calls.

Then a winning run leaves the adversary at most `q - V` calls of its own.

Cutting the adversary off at `q - V` hash queries keeps every winning run.

So the cut adversary wins at least as often (`forge_reserved_le_clip`).

Below `V` the adversary never wins (`forge_reserved_zero`).

Signing requests cost nothing in the cut, since the budget there charges the signer's calls too.
-/

@[expose] public section

open OracleComp OracleSpec ENNReal

namespace XmssSecurity.VerifierReserve

variable {α K : Type}

/-- The adversary's queries in the model: the world's oracles and the signing requests. -/
abbrev Inputs := OracleWorld + SigningSpec

/-- The signing transcript of the model's game. -/
abbrev Log := QueryLog SigningSpec

/-- The cost of an adversary query in the cut: one per hash query, nothing otherwise. -/
def fee : Inputs.Domain → Nat
  | .inl (.inr _) => 1
  | _ => 0

/-- The adversary run until its hash queries reach `q`, with `fallback` once it is cut off. -/
noncomputable def clip (q : Nat) (fallback : α) (p : OracleComp Inputs α) : OracleComp Inputs α :=
  (fun x => x.getD fallback) <$> WeightedCap.capCompOpt fee q p

/-- The rest of the game after an adversary program: its run with the signer, then `k`. -/
abbrev finish (sc : Scheme K) (sk : K) (p : OracleComp Inputs α)
    (k : α → Log → OracleComp OracleWorld Bool) : OracleComp OracleWorld Bool :=
  (simulateQ (forwardOracles + signingOracle sc sk) p).run >>= fun z => k z.1 z.2

/-- One adversary query answered by the game: a forwarded oracle call or a signature. -/
def step (sc : Scheme K) (sk : K) (t : Inputs.Domain) : OracleComp OracleWorld (Inputs.Range t) :=
  match t with
  | .inl w => liftM (OracleWorld.query w)
  | .inr s => sc.sign sk s.leafIndex s.message

/-- The transcript entry of one adversary query: a signing request and its answer, or nothing. -/
def frag (t : Inputs.Domain) (r : Inputs.Range t) : Log :=
  match t with
  | .inl _ => []
  | .inr s => [⟨s, r⟩]

/-- The game after a query is the query's answer, then the game on the rest. -/
theorem finish_query (sc : Scheme K) (sk : K) (t : Inputs.Domain)
    (p : Inputs.Range t → OracleComp Inputs α) (k : α → Log → OracleComp OracleWorld Bool) :
    finish sc sk (liftM (Inputs.query t) >>= p) k =
      step sc sk t >>= fun r => finish sc sk (p r) (fun a tail => k a (frag t r ++ tail)) := by
  unfold finish
  rw [simulateQ_bind, simulateQ_spec_query, WriterT.run_bind']
  cases t with
  | inl w =>
    simp [step, frag, forwardOracles, bind_assoc]
    rfl
  | inr s =>
    simp [step, frag, signingOracle, bind_assoc]

/-- The cut leaves a finished program unchanged. -/
theorem clip_pure (q : Nat) (d a : α) : clip q d (pure a) = pure a := by
  simp [clip, WeightedCap.capCompOpt_pure]

/-- A query the budget can pay is made, and the rest is cut at the remaining budget. -/
theorem clip_pay (q : Nat) (d : α) (t : Inputs.Domain) (p : Inputs.Range t → OracleComp Inputs α)
    (h : fee t ≤ q) : clip q d (liftM (Inputs.query t) >>= p) =
      liftM (Inputs.query t) >>= fun r => clip (q - fee t) d (p r) := by
  simp [clip, WeightedCap.capCompOpt_query_bind, h]

/-- The adversary cut off after `q` own hash queries, answering `d` from then on. -/
noncomputable def clipAdv (q : Nat) (d : Forgery) (a : Adversary) : Adversary :=
  ⟨fun pk => clip q d (a.main pk)⟩

/-- A continuation that wins only when its budget is at least `V`. -/
abbrev Reserve (V : Nat) (k : α → Log → OracleComp OracleWorld Bool) : Prop :=
  ∀ a l cache q, HashQueryBound (k a l) cache q →
    ∀ z ∈ support ((simulateQ romImpl (k a l)).run cache), z.1 = true → V ≤ q

/-- A winning run of the game leaves at least `V` calls for its continuation. -/
theorem finish_reserve (sc : Scheme K) (sk : K) (p : OracleComp Inputs α) (V : Nat)
    (k : α → Log → OracleComp OracleWorld Bool) (hV : Reserve V k)
    (cache : QueryCache HashSpec) (q : Nat) (hb : HashQueryBound (finish sc sk p k) cache q)
    (z) (hz : z ∈ support ((simulateQ romImpl (finish sc sk p k)).run cache))
    (won : z.1 = true) : V ≤ q := by
  unfold finish at hb hz
  rw [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hz
  obtain ⟨y, hy, hz⟩ := hz
  exact hV y.1.1 y.1.2 y.2 q (hashQueryBound_bind_right _ _ _ _ hb y hy) z hz won

/-- Cutting the adversary at `q - V` own hash queries keeps the winning probability. -/
theorem finish_clip_reserved (sc : Scheme K) (sk : K) (d : α) (p : OracleComp Inputs α)
    (V : Nat) :
    ∀ (q : Nat) (cache : QueryCache HashSpec) (k : α → Log → OracleComp OracleWorld Bool),
      Reserve V k → HashQueryBound (finish sc sk p k) cache q →
      Pr{let z ← (simulateQ romImpl (finish sc sk p k)).run cache}[z.1 = true] ≤
      Pr{let z ← (simulateQ romImpl
        (finish sc sk (clip (q - V) d p) k)).run cache}[z.1 = true] := by
  induction p using OracleComp.inductionOn with
  | pure a =>
    intro q cache k _ _
    rw [clip_pure]
  | query_bind t next ih =>
    intro q cache k hV h
    rw [finish_query] at h
    let after (r : Inputs.Range t) := finish sc sk (next r) (fun a tail => k a (frag t r ++ tail))
    -- The query fits the budget, and every answer leaves the rest of the budget for the game.
    have funds : fee t ≤ q ∧ ∀ z ∈ support ((simulateQ romImpl (step sc sk t)).run cache),
        HashQueryBound (after z.1) z.2 (q - fee t) := by
      cases t with
      | inl w =>
        obtain ⟨z, hz⟩ := probComp_support_nonempty ((romImpl w).run cache)
        have h' := hashQueryBound_query_bind w after cache q h
        have hw : fee (.inl w) = EthLib.Cryptography.SufCma.hashCost (hs := HashSpec) w := by
          cases w <;> simp [fee]
        rw [hw]
        exact ⟨(h' z hz).1, fun y hy => (h' y (by simpa [step] using hy)).2⟩
      | inr req =>
        have hs : fee (.inr req) = 0 := by simp [fee]
        simp only [hs, Nat.sub_zero]
        exact ⟨Nat.zero_le _, fun y hy => hashQueryBound_bind_right _ after cache q h y hy⟩
    have shift (r : Inputs.Range t) : Reserve V (fun a tail => k a (frag t r ++ tail)) :=
      fun a l => hV a (frag t r ++ l)
    by_cases paid : fee t ≤ q - V
    · -- The cut makes the query, and the induction applies to every answer.
      rw [clip_pay _ d t next paid, finish_query, finish_query]
      conv_lhs => rw [simulateQ_bind, StateT.run_bind]
      conv_rhs => rw [simulateQ_bind, StateT.run_bind]
      apply prEvent_bind_mono_of_forall_le_of_support
        ((simulateQ romImpl (step sc sk t)).run cache) _ _
        (fun z : Bool × QueryCache HashSpec => z.1 = true)
        (fun z : Bool × QueryCache HashSpec => z.1 = true)
      intro z hz
      simpa only [show q - V - fee t = q - fee t - V by omega] using
        ih z.1 (q - fee t) z.2 _ (shift z.1) (funds.2 z hz)
    · -- The query does not fit: no run from here wins, since a win needs `V` calls left.
      suffices zero : Pr{let z ← (simulateQ romImpl
          (finish sc sk (liftM (Inputs.query t) >>= next) k)).run cache}[z.1 = true] = 0 by
        rw [zero]
        exact zero_le
      apply prEvent_eq_zero_of_forall_mem_support
      intro z hz won
      rw [finish_query, simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hz
      obtain ⟨y, hy, hz⟩ := hz
      have enough := finish_reserve sc sk (next y.1) V _ (shift y.1) y.2 (q - fee t)
        (funds.2 y hy) z hz won
      omega

/-- The final check of the game: a valid transcript, a new forgery and an accepting verifier. -/
def check (sc : Scheme K) (pk : PublicKey) (f : Forgery) (l : Log) :
    OracleComp OracleWorld Bool :=
  (fun b => decide (SigningTranscript.Valid l ∧ ¬SigningTranscript.Contains l f) && b) <$>
    sc.verify pk f.leafIndex f.message f.signature

/-- The game after key generation is `finish` with the final check. -/
theorem rest_eq_finish (sc : Scheme K) (a : Adversary) (pk : PublicKey) (sk : K) :
    Seeded.gameRest sc a pk sk = finish sc sk (a.main pk) (check sc pk) := by
  unfold Seeded.gameRest finish
  apply bind_congr
  rintro ⟨f, l⟩
  simp [check, map_eq_bind_pure_comp]

/-- Every accepting run of the scheme's verifier, from every cache, makes at least `V` calls. -/
abbrev AcceptReserve (V : Nat) (sc : Scheme K) : Prop :=
  ∀ (pk : PublicKey) (f : Forgery) (cache : QueryCache HashSpec) (q : Nat),
    HashQueryBound (sc.verify pk f.leafIndex f.message f.signature) cache q →
    ∀ z ∈ support ((simulateQ romImpl (sc.verify pk f.leafIndex f.message f.signature)).run cache),
      z.1 = true → V ≤ q

/-- The final check wins only with the verifier's reserve left. -/
theorem check_reserve (sc : Scheme K) (V : Nat) (hV : AcceptReserve V sc) (pk : PublicKey) :
    Reserve V (check sc pk) := by
  intro f l cache q hb z hz won
  rw [check, hashQueryBound_map_iff] at hb
  rw [check, simulateQ_map, StateT.run_map, support_map] at hz
  obtain ⟨y, hy, rfl⟩ := hz
  exact hV pk f cache q hb y hy (Bool.and_eq_true_iff.mp won).2

/-- **Cutting the adversary at `q - V` own hash queries keeps its forgery probability.**

`q` bounds the game's calls after key generation, and `V` those of an accepting verification. -/
theorem forge_reserved_le_clip (sc : Scheme K) (V : Nat) (hV : AcceptReserve V sc)
    (q : Nat) (d : Forgery) (a : Adversary) (h : HasAfterKeygenHashQueryBound sc a q) :
    forgeAdvantage sc a ≤ forgeAdvantage sc (clipAdv (q - V) d a) := by
  unfold forgeAdvantage gameCore
  simp only [simulateQ_bind, StateT.run'_eq, prEvent_map, StateT.run_bind]
  apply prEvent_bind_mono_of_forall_le_of_support ((simulateQ romImpl sc.keygen).run ∅) _ _
    (fun z : Bool × QueryCache HashSpec => z.1 = true)
    (fun z : Bool × QueryCache HashSpec => z.1 = true)
  intro key hk
  have hb : HashQueryBound (Seeded.gameRest sc a key.1.1 key.1.2) key.2 q := by
    simp only [HashQueryBound, EthLib.Cryptography.HashSig.simulateQ_countHashQueries]
    exact h key hk
  rw [rest_eq_finish] at hb
  have comp := finish_clip_reserved sc key.1.2 d (a.main key.1.1) V q key.2
    (check sc key.1.1) (check_reserve sc V hV key.1.1) hb
  simpa only [prEvent_map, rest_eq_finish, clipAdv] using comp

/-- **Below the verifier's reserve, no run of the game wins.** -/
theorem forge_reserved_zero (sc : Scheme K) (V : Nat) (hV : AcceptReserve V sc)
    (q : Nat) (a : Adversary) (h : HasAfterKeygenHashQueryBound sc a q) (small : q < V) :
    forgeAdvantage sc a = 0 := by
  unfold forgeAdvantage gameCore
  apply prEvent_eq_zero_of_forall_mem_support
  intro b hb won
  simp only [simulateQ_bind, StateT.run'_eq, StateT.run_bind, support_map] at hb
  obtain ⟨z, hz, rfl⟩ := hb
  rw [mem_support_bind_iff] at hz
  obtain ⟨key, hk, htail⟩ := hz
  have hb : HashQueryBound (Seeded.gameRest sc a key.1.1 key.1.2) key.2 q := by
    simp only [HashQueryBound, EthLib.Cryptography.HashSig.simulateQ_countHashQueries]
    exact h key hk
  rw [rest_eq_finish] at htail hb
  exact (Nat.not_le_of_lt small) (finish_reserve sc key.1.2 (a.main key.1.1) V _
    (check_reserve sc V hV key.1.1) key.2 q hb z htail won)

end XmssSecurity.VerifierReserve
