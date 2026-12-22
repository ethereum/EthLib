module

public import EthLib.Consensus.DepositContract
public import EthLib.Consensus.Proofs.DepositTree
import EthLib.Base.Proofs.ByteOrder

/-!
# Proofs: the tree of the deposit contract

The contract stores one node for each level of its tree, and computes its root from them.

After any deposits from the empty contract, that root is the root of the tree of their leaves.

So the deposit root of the contract is the deposit root of the tree that a node keeps.

A leaf joins the contract exactly when it has room.
-/

@[expose] public section

namespace EthLib.Consensus

open Base DepositMerkleTree

local notation "D" => DEPOSIT_CONTRACT_TREE_DEPTH.toNat

namespace DepositContract

/-- The branch holds, at each level where the count has a bit, the root of the last full subtree. -/
private def Stored (branch : Vector Root D) (leaves : List Root) : Prop :=
  ∀ h (hh : h < D) q r, r < 2 ^ h → leaves.length = q * 2 ^ (h + 1) + 2 ^ h + r →
    branch[h] = (create ((leaves.drop (q * 2 ^ (h + 1))).take (2 ^ h)) h).root

/-- A number with a bit at a level is not a multiple of the power above that level. -/
private theorem no_low_bit {h q r N : Nat} (hr : r < 2 ^ h) (hN : N = q * 2 ^ (h + 1) + 2 ^ h + r)
    (dvd : 2 ^ (h + 1) ∣ N) : False := by
  have below : 2 ^ h + r < 2 ^ (h + 1) := by rw [Nat.pow_succ]; omega
  have rest : N % 2 ^ (h + 1) = 2 ^ h + r := by
    rw [hN, Nat.add_assoc, Nat.mul_add_mod', Nat.mod_eq_of_lt below]
  have := Nat.two_pow_pos h
  have := Nat.mod_eq_zero_of_dvd dvd
  omega

/-- Appending a leaf leaves a window that ends within the old leaves unchanged. -/
private theorem take_drop_snoc {leaves : List Root} {x : Root} {s m : Nat}
    (within : s + m ≤ leaves.length) :
    ((leaves ++ [x]).drop s).take m = (leaves.drop s).take m := by
  rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by simp; omega)]

/-- An odd multiple of a power of two is a multiple of the next power, and the power. -/
private theorem mul_odd (c k : Nat) : (2 * c + 1) * 2 ^ k = c * 2 ^ (k + 1) + 2 ^ k := by
  rw [Nat.pow_succ]
  simp only [Nat.add_mul, Nat.mul_assoc, Nat.mul_comm, Nat.one_mul]

/-- An even multiple of a power of two is a multiple of the next power. -/
private theorem mul_even (c k : Nat) : 2 * c * 2 ^ k = c * 2 ^ (k + 1) := by
  rw [Nat.pow_succ]
  simp only [Nat.mul_assoc, Nat.mul_comm]

/-- The climb of the root reads the stored nodes and gives the root of the tree of all leaves. -/
private theorem rootFrom_eq {branch : Vector Root D} {leaves : List Root}
    (stored : Stored branch leaves) (small : leaves.length < 2 ^ D) :
    ∀ d k, k + d = D → ∀ size t, t < 2 ^ k → leaves.length = size * 2 ^ k + t →
      DepositContract.rootFrom branch k (create (leaves.drop (size * 2 ^ k)) k).root size
        = (create leaves D).root := by
  intro d
  induction d with
  | zero =>
    intro k hk size t ht hl
    obtain rfl : k = D := by omega
    rw [DepositContract.rootFrom]
    simp only [Nat.lt_irrefl, ↓reduceDIte]
    have : size = 0 := by
      apply Classical.byContradiction
      intro ne
      have : 2 ^ D ≤ size * 2 ^ D := Nat.le_mul_of_pos_left _ (by omega)
      omega
    subst this
    simp
  | succ d ih =>
    intro k hk size t ht hl
    have hkD : k < D := by omega
    rw [DepositContract.rootFrom]
    simp only [hkD, ↓reduceDIte]
    have pk : 0 < 2 ^ k := Nat.two_pow_pos k
    by_cases odd : size % 2 = 1
    · simp only [odd, ↓reduceIte]
      obtain ⟨c, rfl⟩ : ∃ c, size = 2 * c + 1 := ⟨size / 2, by omega⟩
      have size2 : (2 * c + 1) / 2 = c := by omega
      rw [size2]
      have hl' : leaves.length = c * 2 ^ (k + 1) + 2 ^ k + t := by rw [hl, mul_odd]
      have br := stored k hkD c t ht hl'
      have start : (2 * c + 1) * 2 ^ k = c * 2 ^ (k + 1) + 2 ^ k := by rw [mul_odd]
      rw [br, start]
      rw [← ih (k + 1) (by omega) c (2 ^ k + t) (by omega) (by rw [hl']; omega)]
      congr 1
      have split := List.take_append_drop (2 ^ k) (leaves.drop (c * 2 ^ (k + 1)))
      rw [List.drop_drop] at *
      conv => rhs; rw [← split]
      rw [root_create_append (by simp; omega) (by simp; omega) (by right; simp; omega)]
    · simp only [odd, ↓reduceIte]
      obtain ⟨c, rfl⟩ : ∃ c, size = 2 * c := ⟨size / 2, by omega⟩
      have size2 : (2 * c) / 2 = c := by omega
      rw [size2]
      have start := mul_even c k
      rw [start]
      have hl' : leaves.length = c * 2 ^ (k + 1) + t := by rw [hl, start]
      rw [← ih (k + 1) (by omega) c t (by omega) hl']
      congr 1
      have := root_create_append (left := leaves.drop (c * 2 ^ (k + 1))) (right := [])
        (height := k) (by simp; omega) (by simp) (by left; rfl)
      rw [List.append_nil] at this
      rw [this]
      simp only [create, DepositMerkleTree.root]

/-- The climb of a new leaf stops at the first level where the count is odd, and stores it there. -/
private theorem insertFrom_spec {branch : Vector Root D} {leaves : List Root} {x : Root}
    (stored : Stored branch leaves) (small : leaves.length + 1 < 2 ^ D) :
    ∀ d k, k + d = D → ∀ size, leaves.length + 1 = size * 2 ^ k → 0 < size →
      ∀ node, node = (create ((leaves ++ [x]).drop (leaves.length + 1 - 2 ^ k)) k).root →
        ∃ b, DepositContract.insertFrom branch k node size = some b ∧ Stored b (leaves ++ [x]) := by
  intro d
  induction d with
  | zero =>
    intro k hk size hN pos node hnode
    obtain rfl : k = D := by omega
    have : 2 ^ D ≤ size * 2 ^ D := Nat.le_mul_of_pos_left _ pos
    omega
  | succ d ih =>
    intro k hk size hN pos node hnode
    have hkD : k < D := by omega
    have pk : 0 < 2 ^ k := Nat.two_pow_pos k
    have p1 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; omega
    rw [DepositContract.insertFrom]
    simp only [hkD, ↓reduceDIte]
    by_cases odd : size % 2 = 1
    · simp only [odd, ↓reduceIte]
      obtain ⟨c, rfl⟩ : ∃ c, size = 2 * c + 1 := ⟨size / 2, by omega⟩
      have hN' := mul_odd c k
      refine ⟨_, rfl, ?_⟩
      intro h hh q r hr hlen
      simp only [List.length_append, List.length_singleton] at hlen
      rcases Nat.lt_trichotomy h k with lt | rfl | gt
      · exfalso
        refine no_low_bit hr hlen ?_
        rw [hN]
        exact Nat.dvd_trans (Nat.pow_dvd_pow 2 (by omega)) (Nat.dvd_mul_left _ _)
      · have hP : 0 < 2 ^ (h + 1) := Nat.two_pow_pos _
        -- Both sides divide the same number by `2 ^ (h + 1)`, with remainders `r` and `0`.
        obtain ⟨rfl, rfl⟩ : q = c ∧ r = 0 := by
          have same : q * 2 ^ (h + 1) + r = c * 2 ^ (h + 1) + 0 := by omega
          have left := (Nat.div_mod_unique hP (a := q * 2 ^ (h + 1) + r) (d := q) (c := r)).mpr
            ⟨by rw [Nat.mul_comm]; omega, by rw [Nat.pow_succ] at hP ⊢; omega⟩
          have right := (Nat.div_mod_unique hP (a := c * 2 ^ (h + 1) + 0) (d := c) (c := 0)).mpr
            ⟨by rw [Nat.mul_comm]; omega, hP⟩
          rw [same] at left
          omega
        rw [Vector.getElem_set_self, hnode]
        have e : leaves.length + 1 - 2 ^ h = q * 2 ^ (h + 1) := by omega
        rw [e, List.take_of_length_le (by simp; omega)]
      · have ne : k ≠ h := by omega
        rw [Vector.getElem_set_ne _ _ ne]
        have rpos : 0 < r := by
          apply Classical.byContradiction
          intro z
          refine no_low_bit (h := k) (q := c) (r := 0) (N := leaves.length + 1) (by omega)
            (by omega) ?_
          have : leaves.length + 1 = (2 * q + 1) * 2 ^ h := by
            have := mul_odd q h
            omega
          rw [this]
          exact Nat.dvd_trans (Nat.pow_dvd_pow 2 (by omega)) (Nat.dvd_mul_left _ _)
        rw [stored h hh q (r - 1) (by omega) (by omega)]
        rw [take_drop_snoc (by omega)]
    · simp only [odd, ↓reduceIte]
      obtain ⟨e, rfl⟩ : ∃ e, size = 2 * (e + 1) := ⟨size / 2 - 1, by omega⟩
      have hN' := mul_even (e + 1) k
      have hN'' : (e + 1) * 2 ^ (k + 1) = e * 2 ^ (k + 1) + 2 ^ (k + 1) := by
        rw [Nat.add_mul, Nat.one_mul]
      have size2 : 2 * (e + 1) / 2 = e + 1 := by omega
      rw [size2]
      have br := stored k hkD e (2 ^ k - 1) (by omega) (by omega)
      have e1 : leaves.length + 1 - 2 ^ k = e * 2 ^ (k + 1) + 2 ^ k := by omega
      refine ih (k + 1) (by omega) (e + 1) (by omega) (by omega) _ ?_
      rw [br, hnode, e1]
      have e2 : leaves.length + 1 - 2 ^ (k + 1) = e * 2 ^ (k + 1) := by omega
      rw [e2]
      have split := List.take_append_drop (2 ^ k) ((leaves ++ [x]).drop (e * 2 ^ (k + 1)))
      rw [List.drop_drop, take_drop_snoc (by omega)] at split
      conv => rhs; rw [← split]
      rw [root_create_append (by simp; omega) (by simp; omega) (by right; simp; omega)]

/-- Pushing leaves from the empty contract stores their subtrees and counts them. -/
private theorem foldlM_pushLeaf_stored (leaves : List Root)
    (bound : leaves.length ≤ MAX_DEPOSIT_COUNT) :
    ∃ contract, leaves.foldlM DepositContract.pushLeaf DepositContract.empty = .ok contract ∧
      contract.depositCount = leaves.length ∧ Stored contract.branch leaves := by
  suffices ∀ n (leaves : List Root), leaves.length = n → leaves.length ≤ MAX_DEPOSIT_COUNT →
      ∃ contract, leaves.foldlM DepositContract.pushLeaf DepositContract.empty = .ok contract ∧
        contract.depositCount = leaves.length ∧ Stored contract.branch leaves from
    this _ leaves rfl bound
  intro n
  induction n with
  | zero =>
    intro leaves hlen _
    obtain rfl : leaves = [] := List.eq_nil_of_length_eq_zero hlen
    refine ⟨DepositContract.empty, rfl, rfl, ?_⟩
    intro h hh q r hr hlen
    have := Nat.two_pow_pos h
    rw [List.length_nil] at hlen
    omega
  | succ n ih =>
    intro whole hlen bound
    have ne : whole ≠ [] := by intro e; subst e; simp at hlen
    obtain ⟨leaves, x, rfl⟩ := List.eq_nil_or_concat whole |>.resolve_left ne
    simp only [List.concat_eq_append, List.length_append, List.length_singleton] at hlen bound ⊢
    obtain ⟨contract, run, count, stored⟩ := ih leaves (by omega) (by omega)
    have maxD := MAX_DEPOSIT_COUNT_add_one
    have small' : leaves.length + 1 < 2 ^ D := by omega
    have last : (leaves ++ [x]).drop (leaves.length + 1 - 2 ^ 0) = [x] := by simp
    obtain ⟨b, climb, storedNew⟩ := insertFrom_spec (x := x) stored small' D 0 (by omega)
      (leaves.length + 1) (by simp) (by omega) x (by rw [last]; rfl)
    refine ⟨⟨b, contract.depositCount + 1⟩, ?_, by simp [count], storedNew⟩
    rw [List.foldlM_append, run]
    simp only [bind, Except.bind, List.foldlM, DepositContract.pushLeaf]
    have notFull : ¬ MAX_DEPOSIT_COUNT ≤ leaves.length := by omega
    simp [notFull, count, climb]
    rfl

/-- Up to `2^32 - 1` leaves join the empty contract, and its tree then has their Merkle root. -/
theorem exists_foldlM_pushLeaf_empty_eq_ok (leaves : List Root)
    (bound : leaves.length ≤ MAX_DEPOSIT_COUNT) :
    ∃ contract, leaves.foldlM DepositContract.pushLeaf DepositContract.empty = .ok contract ∧
      contract.depositCount = leaves.length ∧
      DepositContract.rootFrom contract.branch 0 (zeroNode 0) contract.depositCount =
        (create leaves DEPOSIT_CONTRACT_TREE_DEPTH.toNat).root := by
  obtain ⟨contract, run, count, stored⟩ := foldlM_pushLeaf_stored leaves bound
  refine ⟨contract, run, count, ?_⟩
  have maxD := MAX_DEPOSIT_COUNT_add_one
  have small : leaves.length < 2 ^ D := by
    have := Nat.two_pow_pos D
    omega
  rw [count]
  have := rootFrom_eq stored small D 0 (by omega) leaves.length 0 (by simp) (by simp)
  simp only [Nat.pow_zero, Nat.mul_one, List.drop_length] at this
  exact this

/-- The count as 8 little-endian bytes and 24 zero bytes is the count as 32 little-endian bytes. -/
private theorem toLE_eight_append_zeros {count : Nat} (fits : count < 2 ^ 64) :
    (⟨((ByteOrder.toLE 8 count).toList ++ List.replicate 24 0).toArray, by simp⟩ : Root)
      = ByteOrder.toLE 32 count := by
  apply Vector.toList_inj.mp
  simpa using ByteOrder.toList_toLE_append_replicate 8 24 count
    (by simpa [show 256 ^ 8 = 2 ^ 64 by decide] using fits)

/-- With fewer than `2^64` deposits, the deposit root mixes in the count as SSZ does. -/
theorem mixInCount_rootFrom_eq_getDepositRoot (contract : DepositContract)
    (fits : contract.depositCount < 2 ^ 64) :
    mixInCount (DepositContract.rootFrom contract.branch 0 (zeroNode 0) contract.depositCount)
      contract.depositCount = .ok contract.getDepositRoot := by
  obtain ⟨word, made, bytes⟩ := countWord_of_lt (count := contract.depositCount)
    (Nat.lt_of_lt_of_le fits (Nat.pow_le_pow_right (by omega) (by omega)))
  have same : word = ByteOrder.toLE 32 contract.depositCount := by
    apply Vector.toArray_inj.mp
    have := congrArg ByteArray.data bytes
    exact this
  rw [mixInCount, made]
  simp only [bind, Except.bind, pure, Except.pure, DepositContract.getDepositRoot,
    toLE_eight_append_zeros fits, same]

/-- The deposit root of the contract is the deposit root of the tree that a node keeps.

The contract takes at most `2^32 - 1` of the leaves, which the tree of a node also refuses past. -/
theorem getRoot_eq_getDepositRoot {leaves : List Root} {contract : DepositContract}
    {tree : DepositTree}
    (run : leaves.foldlM DepositContract.pushLeaf DepositContract.empty = .ok contract)
    (pushed : DepositTree.new.pushLeaves leaves = .ok tree) :
    tree.getRoot = .ok contract.getDepositRoot := by
  obtain ⟨bound, rfl⟩ := DepositTree.new_pushLeaves_ok pushed
  obtain ⟨contract', run', counted, rootEq⟩ := exists_foldlM_pushLeaf_empty_eq_ok leaves bound
  rw [run] at run'
  cases run'
  have small : contract.depositCount < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (counted ▸ bound) (by decide)
  have mixed := mixInCount_rootFrom_eq_getDepositRoot contract small
  rw [rootEq, counted] at mixed
  exact mixed

/-- A climb that starts `k` levels below the top, with a count in `[1, 2^k)`, stops at a level. -/
private theorem insertFrom_isSome_aux (k : Nat) :
    ∀ (branch : Vector Root D) (height : Nat) (node : Root) (size : Nat),
      height + k = D → 1 ≤ size → size < 2 ^ k →
      ∃ b, DepositContract.insertFrom branch height node size = some b := by
  induction k with
  | zero => intro _ _ _ size _ h1 h2; simp at h2; omega
  | succ k ih =>
    intro branch height node size hk h1 h2
    have level : height < D := by omega
    rw [DepositContract.insertFrom]
    simp only [level, ↓reduceDIte]
    split
    · exact ⟨_, rfl⟩
    · rename_i even
      rw [Nat.pow_succ] at h2
      exact ih branch (height + 1) _ (size / 2) (by omega) (by omega) (by omega)

/-- A count in `[1, 2^32)` always climbs to a level. -/
private theorem insertFrom_isSome (branch : Vector Root D) (node : Root) (size : Nat)
    (h1 : 1 ≤ size) (h2 : size < 2 ^ D) :
    ∃ b, DepositContract.insertFrom branch 0 node size = some b :=
  insertFrom_isSome_aux _ branch 0 node size (by omega) h1 h2

/-- While the contract holds fewer than `2^32 - 1` deposits, a leaf joins its tree.

The count then grows by one. -/
theorem exists_pushLeaf_eq_ok (contract : DepositContract)
    (room : contract.depositCount < MAX_DEPOSIT_COUNT) (node : Root) :
    ∃ next, contract.pushLeaf node = .ok next ∧
      next.depositCount = contract.depositCount + 1 := by
  have maxD := MAX_DEPOSIT_COUNT_add_one
  obtain ⟨branch, climb⟩ := insertFrom_isSome contract.branch node
    (contract.depositCount + 1) (by omega) (by omega)
  refine ⟨⟨branch, contract.depositCount + 1⟩, ?_, rfl⟩
  have notFull : ¬MAX_DEPOSIT_COUNT ≤ contract.depositCount := by omega
  simp [DepositContract.pushLeaf, notFull, climb]
  rfl

/-- A successful push has room, climbs from level 0 with the new count, and adds one to it. -/
private theorem insertFrom_of_pushLeaf_eq_ok {contract next : DepositContract} {node : Root}
    (pushed : contract.pushLeaf node = .ok next) :
    contract.depositCount < MAX_DEPOSIT_COUNT ∧
      DepositContract.insertFrom contract.branch 0 node (contract.depositCount + 1) =
        some next.branch ∧
      next.depositCount = contract.depositCount + 1 := by
  unfold DepositContract.pushLeaf at pushed
  by_cases full : MAX_DEPOSIT_COUNT ≤ contract.depositCount
  · simp [full, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at pushed
  cases climb : DepositContract.insertFrom contract.branch 0 node (contract.depositCount + 1) with
  | none => simp [full, climb, throw, throwThe, MonadExceptOf.throw] at pushed
  | some branch =>
    simp [full, climb] at pushed
    have e : ({ branch := branch, depositCount := contract.depositCount + 1 } : DepositContract)
        = next := Except.ok.inj pushed
    subst e
    exact ⟨by omega, rfl, rfl⟩

/-- A leaf joins only while the contract holds fewer than `2^32 - 1` deposits.

The count then grows by one. -/
theorem depositCount_of_pushLeaf_eq_ok {contract next : DepositContract} {node : Root}
    (pushed : contract.pushLeaf node = .ok next) :
    contract.depositCount < MAX_DEPOSIT_COUNT ∧
      next.depositCount = contract.depositCount + 1 :=
  let ⟨room, _, count⟩ := insertFrom_of_pushLeaf_eq_ok pushed
  ⟨room, count⟩

/-- A successful climb sets one entry: at the first level where the remaining count is odd. -/
private theorem insertFrom_eq_some_set : ∀ (n h : Nat) (branch : Vector Root D) (node : Root)
    (size : Nat) (updated : Vector Root D),
    -- `n` is the remaining height from `h` to the top of the tree.
    D - h = n →
    -- The climb succeeds with `updated`.
    DepositContract.insertFrom branch h node size = some updated →
    -- Some level below the depth of the tree, and some node `stored` written there.
    ∃ level, ∃ hl : level < D, ∃ stored : Root,
      -- The level is at or above `h`.
      h ≤ level ∧
      -- The climb writes `stored` at that level and leaves every other entry as it was.
      updated = branch.set level stored hl ∧
      -- Bit `level - h` of `size` is set.
      size.testBit (level - h) ∧
      -- For each level `j` in `[h, level)`, bit `j - h` of `size` is clear.
      ∀ j, h ≤ j → j < level → size.testBit (j - h) = false := by
  intro n
  induction n with
  | zero =>
    intro h branch node size updated hn hsome
    rw [DepositContract.insertFrom] at hsome
    simp only [show ¬ h < D by omega, ↓reduceDIte] at hsome
    exact absurd hsome (by simp)
  | succ n ih =>
    intro h branch node size updated hn hsome
    rw [DepositContract.insertFrom] at hsome
    by_cases hlt : h < D
    · rw [dite_eq_left hlt] at hsome
      by_cases hodd : size % 2 = 1
      · rw [ite_eq_left hodd] at hsome
        refine ⟨h, hlt, node, Nat.le_refl h, (Option.some.inj hsome).symm, ?_, ?_⟩
        · rw [Nat.sub_self, Nat.testBit_zero, hodd]; rfl
        · intro j hj1 hj2; omega
      · rw [ite_eq_right hodd] at hsome
        obtain ⟨level, hl, stored, hle, hbranch, hbit, hbelow⟩ :=
          ih (h + 1) branch _ (size / 2) updated (by omega) hsome
        refine ⟨level, hl, stored, by omega, hbranch, ?_, ?_⟩
        · rw [show level - h = (level - (h + 1)) + 1 by omega, ← Nat.testBit_div_two]
          exact hbit
        · intro j hj1 hj2
          by_cases hjh : j = h
          · subst hjh
            rw [Nat.sub_self, Nat.testBit_zero]
            simpa using hodd
          · rw [show j - h = (j - (h + 1)) + 1 by omega, ← Nat.testBit_div_two]
            exact hbelow j (by omega) hj2
    · rw [dite_eq_right hlt] at hsome
      exact absurd hsome (by simp)

/-- The root climb from a level reads only the entries where the count has a set bit. -/
private theorem rootFrom_eq_of_branch_eq_at_set_bits : ∀ (n h : Nat)
    (branch branch' : Vector Root D) (node : Root) (size : Nat),
    -- `n` is the remaining height from `h` to the top of the tree.
    D - h = n →
    -- The branches agree at each level `level ≥ h` where bit `level - h` of `size` is set.
    (∀ level (hl : level < D), h ≤ level →
      size.testBit (level - h) → branch[level]'hl = branch'[level]'hl) →
    -- Both root climbs return the same root.
    DepositContract.rootFrom branch h node size = DepositContract.rootFrom branch' h node size := by
  intro n
  induction n with
  | zero =>
    intro h branch branch' node size hn _
    rw [DepositContract.rootFrom, DepositContract.rootFrom]
    simp only [show ¬ h < D by omega, ↓reduceDIte]
  | succ n ih =>
    intro h branch branch' node size hn hagree
    rw [DepositContract.rootFrom, DepositContract.rootFrom]
    by_cases hlt : h < D
    · rw [dite_eq_left hlt, dite_eq_left hlt]
      have hnode : (if size % 2 = 1 then hashPair branch[h] node
            else hashPair node (zeroNode h)) =
          (if size % 2 = 1 then hashPair branch'[h] node
            else hashPair node (zeroNode h)) := by
        by_cases hodd : size % 2 = 1
        · rw [ite_eq_left hodd, ite_eq_left hodd]
          have hbit : size.testBit (h - h) := by rw [Nat.sub_self, Nat.testBit_zero, hodd]; rfl
          rw [hagree h hlt (Nat.le_refl h) hbit]
        · rw [ite_eq_right hodd, ite_eq_right hodd]
      rw [hnode]
      apply ih (h + 1) branch branch' _ (size / 2) (by omega)
      intro level hl hle hbit
      apply hagree level hl (by omega)
      rw [show level - h = (level - (h + 1)) + 1 by omega, ← Nat.testBit_div_two]
      exact hbit
    · rw [dite_eq_right hlt, dite_eq_right hlt]

/-- Pushing a leaf rewrites only the branch entry at the lowest set bit of the new count. -/
theorem branch_of_pushLeaf_eq_ok {contract next : DepositContract} {node : Root}
    -- Pushing `node` succeeds with `next`.
    (pushed : contract.pushLeaf node = .ok next) :
    -- Some level below the depth of the tree, and some node `stored` written there.
    ∃ level, ∃ hl : level < D, ∃ stored : Root,
      -- The new branch is the old one with the entry at that level replaced by `stored`.
      next.branch = contract.branch.set level stored hl ∧
      -- That level holds a set bit in the new deposit count.
      (contract.depositCount + 1).testBit level ∧
      -- Every lower level holds a clear bit in the new deposit count.
      ∀ j, j < level → (contract.depositCount + 1).testBit j = false := by
  obtain ⟨-, climb, -⟩ := insertFrom_of_pushLeaf_eq_ok pushed
  obtain ⟨level, hl, stored, -, hbranch, hbit, hbelow⟩ :=
    insertFrom_eq_some_set D 0 contract.branch node (contract.depositCount + 1) next.branch rfl
      climb
  simp only [Nat.sub_zero] at hbit hbelow
  exact ⟨level, hl, stored, hbranch, hbit, fun j hj => hbelow j (Nat.zero_le j) hj⟩

/-- Equal counts and branches that agree at the set bits of the count give one deposit root. -/
theorem getDepositRoot_eq_of_branch_eq_at_set_bits {contract contract' : DepositContract}
    -- Both contracts hold the same number of deposits.
    (sameCount : contract.depositCount = contract'.depositCount)
    -- The branches agree at each level where the count has a set bit, and may differ at the others.
    (agree : ∀ level (hl : level < D), contract.depositCount.testBit level →
      contract.branch[level]'hl = contract'.branch[level]'hl) :
    -- The deposit roots are equal.
    contract.getDepositRoot = contract'.getDepositRoot := by
  obtain ⟨branch', count'⟩ := contract'
  dsimp only at sameCount agree ⊢
  subst sameCount
  have sameRoot := rootFrom_eq_of_branch_eq_at_set_bits D 0 contract.branch branch'
    (zeroNode 0) contract.depositCount rfl fun level hl _ hbit =>
      agree level hl (by simpa only [Nat.sub_zero] using hbit)
  unfold DepositContract.getDepositRoot
  rw [sameRoot]

end DepositContract

end EthLib.Consensus
