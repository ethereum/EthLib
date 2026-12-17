module

public import EthLib.Cryptography.Proofs.Bls.Security.PopZeroKey
public import EthLib.Cryptography.Proofs.Bls.Security.PopReduction

/-!
# Proofs: a winning aggregate forgery gives the reduction its answer

The game here fixes the scalar `z` of the message hash at position `j`.

The bound of the game pays for the zero scalars, and bounds the honest count by the key hash calls.
-/

@[expose] public section

namespace EthLib.Cryptography.Bls.Security.Pop

open OracleComp OracleSpec ENNReal

variable {F G₁ G₂ M : Type} [DecidableEq M] [DecidableEq G₁] [Field F] [SampleableType F]
  [AddCommGroup G₁] [Module F G₁] [AddCommGroup G₂] [Module F G₂]

/-- The output of a run: the adversary's keys, message and aggregate, then the hashes. -/
abbrev Output (G₁ G₂ M : Type) := (List (G₁ × G₂) × M × G₂) × G₂ × List G₂

/-- The forged message sits at position `j` of the message table. -/
def At (j : ℕ) (p : Output G₁ G₂ M × State F G₁ M) : Prop :=
  ∃ s, lookup p.1.1.2.1 p.2.msg.table = some (j, s)

/-- The number of copies of the key `pk` among the adversary's keys. -/
def honestCount (pk : G₁) (p : Output G₁ G₂ M × State F G₁ M) : ℕ :=
  (p.1.1.1.map Prod.fst).count pk

omit [AddCommGroup G₁] [Module F G₁] in
/-- The key hash calls of verification answer the table scalar of each key times `g2`. -/
theorem mem_support_mapM_keyHash
    -- The base point, the secret scalar `a`, and the message scalar `z` fixed at position `j`.
    {g₂ : G₂} {a : F} {j : ℕ} {z : F} :
    -- For every list `l` of keys with proofs, state `st` and outcome `p`, it holds.
    ∀ (l : List (G₁ × G₂)) (st : State F G₁ M) (p : List G₂ × State F G₁ M),
      -- `p` is a possible outcome of one key hash per key of `l`, from `st`.
      p ∈ support ((simulateQ (implAt g₂ a j z)
        (l.mapM fun k => query (spec := Spec M G₁ G₂) (.inr (.inr k.1)))).run st) →
      -- Each answer is the scalar of its key in the new key table, times `g2`.
      p.1 = l.map (fun k => scalarLookup k.1 p.2.key.table • g₂) ∧
        -- Every key of `l` has an entry in the new key table.
        (∀ k ∈ l, ∃ i s, lookup k.1 p.2.key.table = some (i, s)) ∧
        -- The key table only grows at its end.
        (∃ r, p.2.key.table = st.key.table ++ r) ∧
        -- The message part of the state stays.
        p.2.msg = st.msg ∧
        -- The count of key hash calls goes up by the length of `l`.
        p.2.key.calls = st.key.calls + l.length :=
  mem_support_mapM_hash (implAt g₂ a j z)
    (fun k => query (spec := Spec M G₁ G₂) (.inr (.inr k.1))) Prod.fst g₂
    State.key State.msg fun k st w hw => by
      rw [simulateQ_HasQuery_query] at hw
      exact Pop.mem_support_keyHash hw

omit [AddCommGroup G₁] [Module F G₁] in
/-- A reachable output comes from the adversary's run, the message hash, then one key hash per key.
-/
theorem mem_support_run_implAt
    -- The base point, the secret scalar `a`, and the message scalar `z` fixed at position `j`.
    {g₂ : G₂} {a : F} {j : ℕ} {z : F}
    -- An adversary, a key `pk` with its proof, a start state `st₀` and an outcome `p`.
    {adversary : Adversary G₁ G₂ M} {pk : G₁} {proof : G₂} {st₀ : State F G₁ M}
    {p : Output G₁ G₂ M × State F G₁ M}
    -- `p` is a possible outcome of the run with its verification hashes, from `st₀`.
    (hp : p ∈ support ((simulateQ (implAt g₂ a j z) (run adversary pk proof)).run st₀)) :
    -- The adversary's run reaches a state `st₁`, and never lowers the count of key hash calls.
    ∃ st₁ : State F G₁ M, st₀.key.calls ≤ st₁.key.calls ∧
      -- The hash of the message from `st₁` has an outcome `w`, whose answer is the hash in `p`.
      ∃ w ∈ support (hashAt g₂ j z p.1.1.2.1 st₁.msg), p.1.2.1 = w.1 ∧
        -- One key hash per key, after `w`, gives the key hashes and the final state of `p`.
        (p.1.2.2, p.2) ∈ support ((simulateQ (implAt g₂ a j z)
          (p.1.1.1.mapM fun k => query (spec := Spec M G₁ G₂) (.inr (.inr k.1)))).run
            { st₁ with msg := w.2 }) := by
  simp only [run, simulateQ_bind, StateT.run_bind, support_bind, Set.mem_iUnion] at hp
  obtain ⟨o, ho, w, hw, v, hv, hp⟩ := hp
  simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hp
  subst hp
  rw [simulateQ_HasQuery_query] at hw
  change w ∈ support ((fun x => (x.1, { o.2 with msg := x.2 })) <$>
    hashAt g₂ j z o.1.2.1 o.2.msg) at hw
  simp only [support_map, Set.mem_image] at hw
  obtain ⟨w', hw', rfl⟩ := hw
  exact ⟨o.2, simulateQ_run_preservesInv _ _ (implAt_preservesInv_keyCalls g₂ a j z st₀.key.calls)
    _ _ le_rfl o ho, w', hw', rfl, hv⟩

omit [AddCommGroup G₁] [Module F G₁] in
/-- At the end of a run, the message hash is its table scalar times `g2`. -/
theorem msgHash_of_mem_support {g₂ : G₂} {a : F} {j : ℕ} {z : F}
    {adversary : Adversary G₁ G₂ M} {pk : G₁} {proof : G₂} {st₀ : State F G₁ M}
    {p : Output G₁ G₂ M × State F G₁ M}
    (hp : p ∈ support ((simulateQ (implAt g₂ a j z) (run adversary pk proof)).run st₀)) :
    ∃ k s, lookup p.1.1.2.1 p.2.msg.table = some (k, s) ∧ p.1.2.1 = s • g₂ := by
  obtain ⟨st₁, -, w, hw, hh, hv⟩ := mem_support_run_implAt hp
  obtain ⟨⟨k, s, hk, hw1⟩, -⟩ := mem_support_hashAt hw
  obtain ⟨-, -, -, hmsg, -⟩ := mem_support_mapM_keyHash _ _ _ hv
  have hmsg' : p.2.msg = w.2 := hmsg
  exact ⟨k, s, hmsg' ▸ hk, hh.trans hw1⟩

omit [AddCommGroup G₁] [Module F G₁] in
/-- At the end of a run, each key hash of the verification is its table scalar times `g2`. -/
theorem keyHashes_of_mem_support {g₂ : G₂} {a : F} {j : ℕ} {z : F}
    {adversary : Adversary G₁ G₂ M} {pk : G₁} {proof : G₂} {st₀ : State F G₁ M}
    {p : Output G₁ G₂ M × State F G₁ M}
    (hp : p ∈ support ((simulateQ (implAt g₂ a j z) (run adversary pk proof)).run st₀)) :
    p.1.2.2 = p.1.1.1.map (fun k => scalarLookup k.1 p.2.key.table • g₂) ∧
      ∀ k ∈ p.1.1.1, ∃ i s, lookup k.1 p.2.key.table = some (i, s) := by
  obtain ⟨st₁, -, w, -, -, hv⟩ := mem_support_run_implAt hp
  obtain ⟨h₁, h₂, -⟩ := mem_support_mapM_keyHash _ _ _ hv
  exact ⟨h₁, h₂⟩

omit [AddCommGroup G₁] [Module F G₁] in
/-- The verification makes one key hash call per key. -/
theorem keyCalls_of_mem_support {g₂ : G₂} {a : F} {j : ℕ} {z : F}
    {adversary : Adversary G₁ G₂ M} {pk : G₁} {proof : G₂} {st₀ : State F G₁ M}
    {p : Output G₁ G₂ M × State F G₁ M}
    (hp : p ∈ support ((simulateQ (implAt g₂ a j z) (run adversary pk proof)).run st₀)) :
    st₀.key.calls + p.1.1.1.length ≤ p.2.key.calls := by
  obtain ⟨st₁, h₁, w, -, -, hv⟩ := mem_support_run_implAt hp
  obtain ⟨-, -, -, -, h₂⟩ := mem_support_mapM_keyHash _ _ _ hv
  have h₃ : p.2.key.calls = st₁.key.calls + p.1.1.1.length := h₂
  omega

/-- A winning run whose forged message sits at position `j` gives the reduction `(a * z) • g2`. -/
theorem extract_of_wins
    -- The scheme is sound: it accepts exactly the co-Diffie-Hellman tuples.
    {scheme : Scheme G₁ G₂} (hsound : scheme.Sound F)
    -- Every element of `G1` is a multiple of `g1`.
    (hgen : ∀ x : G₁, ∃ sk : F, x = sk • scheme.g₁)
    -- An adversary, the honest secret `a`, the message scalar `z` and the honest key scalar `t`.
    {adversary : Adversary G₁ G₂ M} {a z t : F}
    -- The message scalar is not 0.
    (hz : z ≠ 0)
    -- A position `j` and an outcome `p`.
    {j : ℕ} {p : Output G₁ G₂ M × State F G₁ M}
    -- `p` is a possible outcome of the game with `z` fixed at `j`, after the honest key hash.
    (hp : p ∈ support ((simulateQ (implAt scheme.g₂ a j z)
      (run adversary (a • scheme.g₁) (a • (t • scheme.g₂)))).run
        (State.withKey (a • scheme.g₁) t)))
    -- The adversary wins in `p`.
    (hwin : wins scheme (a • scheme.g₁) p.2.msg.signed p.1 = true)
    -- The forged message sits at position `j` of the message table.
    (hj : At j p)
    -- No key other than the honest one has the scalar 0.
    (hzero : ¬ZeroKey (a • scheme.g₁) p.2)
    -- The number of copies of the honest key is not 0 in the scalars.
    (hcount : (honestCount (a • scheme.g₁) p : F) ≠ 0) :
    -- The answer of the reduction on the projected state is `(a * z) g2`.
    extract (a • scheme.g₁) j p.1 (projectState (a • scheme.g₁) j z p.2) =
        (a * z) • scheme.g₂ ∧
      -- The run never signed the message at `j`, so it is before the bad event of the coupling.
      ¬Bad j p.2.msg := by
  -- Take a run that wins with its forged message at position `j`.
  --
  -- The message hash is then `z • g2`.
  obtain ⟨k, s, hk, hh⟩ := msgHash_of_mem_support hp
  obtain ⟨s', hj'⟩ := hj
  rw [hk] at hj'
  obtain ⟨rfl, rfl⟩ : k = j ∧ s = s' := by simpa using hj'
  have hentry : p.2.msg.table[k]? = some (p.1.1.2.1, s) := getElem?_of_lookup hk
  have hsz : s = z := simulateQ_run_preservesInv _ _
    (implAt_preservesInv_scalarAt scheme.g₂ a k z) _ _
    (by simp [State.withKey, Security.State.init]) p hp _ hentry
  subst hsz
  -- Each key hash is its table scalar times `g2`.
  obtain ⟨hhs, hlk⟩ := keyHashes_of_mem_support hp
  simp only [wins, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hwin
  obtain ⟨⟨⟨⟨-, hm⟩, -⟩, hproofs⟩, hagg⟩ := hwin
  refine ⟨?_, fun ⟨e, he, hs⟩ => hm ?_⟩
  · have hext : extract (a • scheme.g₁) k p.1 (projectState (a • scheme.g₁) k s p.2) =
        extractAggregate (a • scheme.g₁)
          (fun x => scalarLookup x (projectState (a • scheme.g₁) k s p.2).key.table)
          p.1.1.1 p.1.1.2.2 := by
      simp [extract, projectState, shiftState, lookup_shift, hk]
    -- So the reduction's answer is `(a * z) • g2`, under the assumptions of the theorem.
    rw [hext, extractAggregate_eq hsound (Z := s • scheme.g₂) (fun x _ => hgen x.1) ?_ hcount
      (hh ▸ hagg), smul_smul]
    intro x hx hne
    obtain ⟨i, u, hu⟩ := hlk x hx
    have hu0 : scalarLookup x.1 p.2.key.table ≠ 0 := by
      rw [scalarLookup, hu]
      rintro rfl
      exact hzero ⟨(x.1, 0), List.mem_of_getElem? (getElem?_of_lookup hu), hne, rfl⟩
    -- Through the projection, a key other than the honest one with table scalar `s` gets `s * z⁻¹`.
    --
    -- Its hash `s • g2` is then that scalar times `z • g2`, as the extraction step needs.
    rw [scalarLookup_projectState]
    simp only [hne, ↓reduceIte]
    rw [smul_smul, mul_assoc, inv_mul_cancel₀ hz, mul_one]
    refine ⟨mul_ne_zero hu0 (inv_ne_zero hz),
      hproofs (x, scalarLookup x.1 p.2.key.table • scheme.g₂) ?_⟩
    rw [hhs, ← List.map_prod_left_eq_zip]
    exact List.mem_map_of_mem hx
  -- A winning run never signed its message, so it is before the bad event of the coupling.
  · rw [hentry] at he
    cases he
    exact hs

/-- **A winning run at `j` is at most as likely as a success of the reduction with the guess `j`.**
-/
theorem prEvent_wins_le_extract
    -- The scheme is sound: it accepts exactly the co-Diffie-Hellman tuples.
    {scheme : Scheme G₁ G₂} (hsound : scheme.Sound F)
    -- Every element of `G1` is a multiple of `g1`.
    (hgen : ∀ x : G₁, ∃ sk : F, x = sk • scheme.g₁)
    -- An adversary.
    (adversary : Adversary G₁ G₂ M)
    -- The honest secret `a` and the honest key scalar `t`.
    (a t : F)
    -- The message scalar `z` is not 0.
    {z : F} (hz : z ≠ 0)
    -- The guessed position `j`.
    (j : ℕ) :
    -- Take the chance of the event below, in the game with `z` at `j` after the honest key hash.
    Pr{let p ← (simulateQ (implAt scheme.g₂ a j z)
        (run adversary (a • scheme.g₁) (a • (t • scheme.g₂)))).run
          (State.withKey (a • scheme.g₁) t)}[
        -- The forged message sits at position `j`, and the adversary wins.
        At j p ∧ wins scheme (a • scheme.g₁) p.2.msg.signed p.1 = true ∧
          -- No other key has the scalar 0, and the honest count is not 0 in the scalars.
          ¬ZeroKey (a • scheme.g₁) p.2 ∧ (honestCount (a • scheme.g₁) p : F) ≠ 0] ≤
      -- The reduction runs with `X2 = a g2`, the challenge `Y = z g2`, and `t` for the honest key.
      Pr{let p ← (simulateQ (embedImpl scheme.g₂ (a • scheme.g₂) (z • scheme.g₂)
          (a • scheme.g₁) j) (run adversary (a • scheme.g₁) (t • (a • scheme.g₂)))).run
            (State.withKey (a • scheme.g₁) t)}[
        -- The bound is the chance that it answers `(a * z) g2`.
        extract (a • scheme.g₁) j p.1 p.2 = (a * z) • scheme.g₂] := by
  conv_rhs => rw [smul_comm t a, ← projectState_withKey (a • scheme.g₁) j z t]
  exact (prEvent_mono_of_support _ _ _ fun p hp ⟨hj, hw, hzk, hc⟩ =>
    extract_of_wins hsound hgen hz hp hw hj hzk hc).trans
      (prEvent_run_projectState_le scheme.g₂ adversary _ a hz j _ _
        fun p => extract (a • scheme.g₁) j p.1 p.2 = (a * z) • scheme.g₂)

end EthLib.Cryptography.Bls.Security.Pop
