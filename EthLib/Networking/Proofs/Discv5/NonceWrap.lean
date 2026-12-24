module

public import EthLib.Networking.Proofs.Discv5.Node
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Intervals

/-!
# `Networking.Proofs.Discv5.NonceWrap`

How often the nonces of one discv5 session repeat once its 32-bit counter wraps.

Source: the section [Session Cache][theory] of `discv5-theory.md` for the layout of the nonce.

The section [Protocol Header][wire] of `discv5-wire.md` requires a unique nonce per message.

[theory]: https://github.com/ethereum/devp2p/blob/9a2eb4d5b9f652063eb28e55753fb877a311e07d/discovery/discv5/discv5-theory.md#session-cache
[wire]: https://github.com/ethereum/devp2p/blob/9a2eb4d5b9f652063eb28e55753fb877a311e07d/discovery/discv5/discv5-wire.md#protocol-header
-/

public section

namespace EthLib.Networking.Discv5

/-- Of `n` messages, at most `(n - 1 - i) / 2^32` later ones share the counter of message `i`. -/
private theorem card_later_same_counter_le (c : UInt32) {n : Nat} (i : Fin n) :
    ((Finset.univ : Finset (Fin n)).filter
      (fun j => i < j ∧ c + UInt32.ofNat i = c + UInt32.ofNat j)).card ≤
      (n - 1 - i) / 2 ^ 32 := by
  -- A later message at distance `2^32 (k + 1)` maps to `k`.
  have key := Finset.card_le_card_of_injOn (fun j : Fin n => ((j : Nat) - i) / 2 ^ 32 - 1)
    (s := (Finset.univ : Finset (Fin n)).filter
      (fun j => i < j ∧ c + UInt32.ofNat i = c + UInt32.ofNat j))
    (t := Finset.range ((n - 1 - i) / 2 ^ 32)) ?_ ?_
  · simpa using key
  · intro j hj
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq,
      counter_add_eq_iff, Fin.lt_def] at hj
    have := j.isLt
    simp only [Finset.coe_range, Set.mem_Iio]
    omega
  · intro j hj j' hj' h
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq,
      counter_add_eq_iff, Fin.lt_def] at hj hj' h
    apply Fin.ext
    omega

/-- Of `n` messages numbered from one counter, at most `n (n - 1) / 2^33` pairs share a counter. -/
theorem card_same_counter_le (c : UInt32) (n : Nat) :
    -- Count the pairs of messages `i < j` whose counters `c + i` and `c + j` are equal.
    ((Finset.univ : Finset (Fin n × Fin n)).filter
      (fun p => p.1 < p.2 ∧ c + UInt32.ofNat p.1 = c + UInt32.ofNat p.2)).card * 2 ^ 33 ≤
      -- There are `n (n - 1) / 2` pairs in all, and one in `2^32` at most share a counter.
      n * (n - 1) := by
  -- Count the pairs by their earlier message.
  have split : ((Finset.univ : Finset (Fin n × Fin n)).filter
      (fun p => p.1 < p.2 ∧ c + UInt32.ofNat p.1 = c + UInt32.ofNat p.2)).card =
      ∑ i : Fin n, ((Finset.univ : Finset (Fin n)).filter
        (fun j => i < j ∧ c + UInt32.ofNat i = c + UInt32.ofNat j)).card := by
    rw [Finset.card_filter, Fintype.sum_prod_type]
    simp only [Finset.card_filter]
  have reflect := Finset.sum_range_reflect (fun i => i) n
  calc _ = ∑ i : Fin n, ((Finset.univ : Finset (Fin n)).filter
        (fun j => i < j ∧ c + UInt32.ofNat i = c + UInt32.ofNat j)).card * 2 ^ 33 := by
        rw [split, Finset.sum_mul]
    _ ≤ ∑ i : Fin n, (n - 1 - (i : Nat)) * 2 := Finset.sum_le_sum fun i _ => by
        have := card_later_same_counter_le c i
        omega
    _ = n * (n - 1) := by
        rw [← Finset.sum_mul, Fin.sum_univ_eq_sum_range (fun i => n - 1 - i) n, reflect,
          Finset.sum_range_id_mul_two]

/-- At most `2^(64 (n - 1))` choices of random bytes give two fixed messages the same 8 bytes. -/
private theorem card_same_tail_le {n : Nat} {i j : Fin n} (hij : i ≠ j) :
    ((Finset.univ : Finset (Fin n → Fin 8 → Fin 256)).filter (fun t => t i = t j)).card ≤
      2 ^ (64 * (n - 1)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := j.isLt; omega⟩
  obtain ⟨z, hz⟩ := Fin.exists_succAbove_eq hij
  -- The bytes of the other messages determine those of message `j`.
  have key := Finset.card_le_card_of_injOn
    (fun t : Fin (m + 1) → Fin 8 → Fin 256 => Fin.removeNth j t)
    (s := (Finset.univ : Finset (Fin (m + 1) → Fin 8 → Fin 256)).filter (fun t => t i = t j))
    (t := Finset.univ) (fun _ _ => by simp) ?_
  · refine key.trans (le_of_eq ?_)
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fun]
    simp only [Fintype.card_fin, Nat.add_sub_cancel]
    norm_num [pow_mul]
  · intro t ht t' ht' h
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at ht ht'
    have hj : t j = t' j := by
      rw [← ht, ← ht', ← hz]
      exact congrFun h z
    rw [← Fin.insertNth_self_removeNth j t, ← Fin.insertNth_self_removeNth j t', hj]
    exact congrArg _ h

/-- A fraction at most `n (n - 1) / 2^97` of the random bytes for `n` messages repeat a nonce. -/
theorem card_nonce_repeat_le (c : UInt32) (n : Nat) :
    -- Count the choices `t` of 8 bytes per message under which two messages share a nonce.
    ((Finset.univ : Finset (Fin n → Fin 8 → Fin 256)).filter (fun t => ∃ i j : Fin n, i < j ∧
        counterNonce (c + UInt32.ofNat i) (Vector.ofFn fun k => UInt8.ofNat (t i k)) =
          counterNonce (c + UInt32.ofNat j) (Vector.ofFn fun k => UInt8.ofNat (t j k)))).card *
      -- There are `2^(64 n)` choices in all.
      2 ^ 97 ≤ n * (n - 1) * 2 ^ (64 * n) := by
  set S := (Finset.univ : Finset (Fin n × Fin n)).filter
    (fun p => p.1 < p.2 ∧ c + UInt32.ofNat p.1 = c + UInt32.ofNat p.2) with hS
  have pairs := card_same_counter_le c n
  rw [← hS] at pairs
  -- A repeat needs a pair with one counter and equal random bytes.
  have sub : (Finset.univ : Finset (Fin n → Fin 8 → Fin 256)).filter
      (fun t => ∃ i j : Fin n, i < j ∧
        counterNonce (c + UInt32.ofNat i) (Vector.ofFn fun k => UInt8.ofNat (t i k)) =
          counterNonce (c + UInt32.ofNat j) (Vector.ofFn fun k => UInt8.ofNat (t j k))) ⊆
      S.biUnion (fun p => (Finset.univ : Finset (Fin n → Fin 8 → Fin 256)).filter
        (fun t => t p.1 = t p.2)) := by
    intro t ht
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
    obtain ⟨i, j, hij, h⟩ := ht
    rw [counterNonce_eq_iff] at h
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, hS]
    refine ⟨(i, j), ⟨hij, h.1⟩, funext fun k => ?_⟩
    show t i k = t j k
    have hk := congrArg (fun v : Vector UInt8 8 => (v[(k : Nat)]'k.isLt).toNat) h.2
    simp only [Vector.getElem_ofFn, UInt8.toNat_ofNat', Fin.eta] at hk
    apply Fin.ext
    have := (t i k).isLt
    have := (t j k).isLt
    omega
  have bound : ∀ p ∈ S, ((Finset.univ : Finset (Fin n → Fin 8 → Fin 256)).filter
      (fun t => t p.1 = t p.2)).card ≤ 2 ^ (64 * (n - 1)) := by
    intro p hp
    simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    exact card_same_tail_le (ne_of_lt hp.1)
  -- The union bound over those pairs.
  have total := (Finset.card_le_card sub).trans
    (Finset.card_biUnion_le.trans (Finset.sum_le_card_nsmul _ _ _ bound))
  rw [smul_eq_mul] at total
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · subst h0
    simp
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    simp only [Nat.add_sub_cancel] at total
    calc _ ≤ S.card * 2 ^ (64 * m) * 2 ^ 97 := Nat.mul_le_mul_right _ total
      _ = S.card * 2 ^ 33 * 2 ^ (64 * (m + 1)) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ pairs

end EthLib.Networking.Discv5
