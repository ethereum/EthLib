module

public import EthLib.Cryptography.SlhDsa
import EthLib.Base.Proofs.ByteList
import EthLib.Cryptography.Proofs.Hash.Keccak.Shake

/-!
# Completeness of SLH-DSA verification

For every valid FIPS 205 SHAKE parameter set and public seed, there is one public root.

Under that root, every message, context, and randomizer has an accepted signature.
-/

@[expose] public section

namespace EthLib.Cryptography.SlhDsa

open EthLib.Cryptography.Hash.Keccak

/-! ## Lists cut into blocks of one length -/

private theorem flatMap_range_congr {β : Type} (g g' : Nat → List β) (k : Nat)
    (h : ∀ i, i < k → g i = g' i) :
    (List.range k).flatMap g = (List.range k).flatMap g' := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_append,
      ih (fun i hi => h i (Nat.lt_succ_of_lt hi))]
    have e := h k (Nat.lt_succ_self k)
    show _ ++ List.flatMap g [k] = _ ++ List.flatMap g' [k]
    rw [List.flatMap_singleton, List.flatMap_singleton, e]

private theorem length_blocks (f : Nat → Bytes) (n : Nat) (hf : ∀ j, (f j).length = n) (h : Nat) :
    ((List.range h).flatMap f).length = h * n := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [List.range_succ, List.flatMap_append, List.length_append, ih, List.flatMap_singleton, hf,
      Nat.succ_mul]

private theorem drop_blocks (f : Nat → Bytes) (n : Nat) (hf : ∀ j, (f j).length = n) (h : Nat)
    (rest : Bytes) (j : Nat) (hj : j < h) :
    ∃ rest', ((List.range h).flatMap f ++ rest).drop (j * n) = f j ++ rest' := by
  induction h generalizing rest with
  | zero => omega
  | succ h ih =>
    rw [List.range_succ, List.flatMap_append, List.append_assoc]
    by_cases hlt : j < h
    · exact ih _ hlt
    · have e : j = h := by omega
      subst e
      refine ⟨rest, ?_⟩
      rw [List.drop_left' (length_blocks f n hf j), List.flatMap_singleton]

private theorem slice_blocks (f : Nat → Bytes) (n : Nat) (hf : ∀ j, (f j).length = n) (h : Nat)
    (rest : Bytes) (j : Nat) (hj : j < h) :
    slice ((List.range h).flatMap f ++ rest) (j * n) n = f j := by
  obtain ⟨rest', e⟩ := drop_blocks f n hf h rest j hj
  show (((List.range h).flatMap f ++ rest).drop (j * n)).take n = f j
  rw [e, List.take_left' (hf j)]

private theorem flatMap_zipIdx_aux {β : Type} (L : List Nat) (G : Nat → Nat → List β) :
    ∀ k, (L.zipIdx k).flatMap (fun x => G x.1 x.2) =
      (List.range L.length).flatMap (fun i => G (L.getD i 0) (k + i)) := by
  induction L with
  | nil => intro _; rfl
  | cons a L ih =>
    intro k
    rw [List.zipIdx_cons, List.flatMap_cons, List.length_cons, List.range_succ_eq_map,
      List.flatMap_cons, List.flatMap_map, ih (k + 1)]
    congr 1
    apply flatMap_range_congr
    intro i _
    simp [Nat.add_assoc, Nat.add_comm 1 i]

private theorem flatMap_zipIdx {β : Type} (L : List Nat) (G : Nat → Nat → List β) :
    L.zipIdx.flatMap (fun x => G x.1 x.2) =
      (List.range L.length).flatMap (fun i => G (L.getD i 0) i) := by
  simpa [Nat.zero_add] using flatMap_zipIdx_aux L G 0

/-! ## The hash and the chains -/

private theorem th_len (p : Params) (seed adrs x : Bytes) :
    (tweakHash p seed adrs x).length = p.n := by
  show (shake256 _ p.n).toList.length = p.n
  rw [EthLib.Base.length_toList_eq_size, shake256_size]

private theorem chain_len (p : Params) (seed : Bytes) (l t kp i : Nat) (steps : Nat) :
    ∀ (x : Bytes) (start : Nat), x.length = p.n →
      (chain p seed l t kp i x start steps).length = p.n := by
  induction steps with
  | zero => intro x start hx; exact hx
  | succ k ih =>
    intro x start hx
    exact ih (tweakHash p seed (address l t WOTS_HASH kp i start) x) (start + 1) (th_len ..)

private theorem chain_add (p : Params) (seed : Bytes) (l t kp i : Nat) (x : Bytes) (s a b : Nat) :
    chain p seed l t kp i (chain p seed l t kp i x s a) (s + a) b =
      chain p seed l t kp i x s (a + b) := by
  delta chain
  rw [← List.foldl_append]
  have e := @List.range'_append s a b 1
  rw [Nat.one_mul] at e
  rw [e]

/-! ## Merkle trees and their paths -/

/-- The node at a height and a position of the tree over `leaf`. -/
private def nd (p : Params) (seed : Bytes) (adrs : Nat → Nat → Bytes) (leaf : Nat → Bytes) :
    Nat → Nat → Bytes
  | 0, i => leaf i
  | z + 1, i =>
    tweakHash p seed (adrs (z + 1) i)
      (nd p seed adrs leaf z (2 * i) ++ nd p seed adrs leaf z (2 * i + 1))

private theorem nd_len (p : Params) (seed : Bytes) (adrs : Nat → Nat → Bytes) (leaf : Nat → Bytes)
    (hl : ∀ i, (leaf i).length = p.n) : ∀ z i, (nd p seed adrs leaf z i).length = p.n
  | 0, i => hl i
  | _ + 1, _ => th_len ..

/-- The position of the sibling of the ancestor at height `j`. -/
private def sib (idx j : Nat) : Nat :=
  if (idx >>> j) % 2 = 0 then (idx >>> j) + 1 else (idx >>> j) - 1

/-- The siblings on the way up from leaf `idx`. -/
private def path (p : Params) (seed : Bytes) (adrs : Nat → Nat → Bytes) (leaf : Nat → Bytes)
    (idx h : Nat) : Bytes :=
  (List.range h).flatMap (fun j => nd p seed adrs leaf j (sib idx j))

private theorem path_len (p : Params) (seed : Bytes) (adrs : Nat → Nat → Bytes) (leaf : Nat → Bytes)
    (hl : ∀ i, (leaf i).length = p.n) (idx h : Nat) :
    (path p seed adrs leaf idx h).length = h * p.n :=
  length_blocks _ _ (fun _ => nd_len p seed adrs leaf hl _ _) h

private theorem climb_succ (p : Params) (seed : Bytes) (adrs : Nat → Nat → Bytes) (idx k : Nat)
    (N P : Bytes) :
    climb p seed adrs idx (k + 1) N P =
      tweakHash p seed (adrs (k + 1) (idx >>> (k + 1)))
        (if (idx >>> k) % 2 = 0 then
          climb p seed adrs idx k N P ++ slice P (k * p.n) p.n
         else slice P (k * p.n) p.n ++ climb p seed adrs idx k N P) := by
  delta climb
  rw [List.range_succ, List.foldl_append]
  rfl

private theorem climb_ok (p : Params) (seed : Bytes) (adrs : Nat → Nat → Bytes) (leaf : Nat → Bytes)
    (hl : ∀ i, (leaf i).length = p.n) (idx h : Nat) (rest : Bytes) :
    climb p seed adrs idx h (leaf idx) (path p seed adrs leaf idx h ++ rest) =
      nd p seed adrs leaf h (idx >>> h) := by
  have key : ∀ k, k ≤ h →
      climb p seed adrs idx k (leaf idx) (path p seed adrs leaf idx h ++ rest) =
        nd p seed adrs leaf k (idx >>> k) := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      rw [climb_succ, ih (by omega)]
      have hs : slice (path p seed adrs leaf idx h ++ rest) (k * p.n) p.n =
          nd p seed adrs leaf k (sib idx k) :=
        slice_blocks _ _ (fun _ => nd_len p seed adrs leaf hl _ _) h rest k (by omega)
      rw [hs]
      have hq : idx >>> (k + 1) = (idx >>> k) / 2 := Nat.shiftRight_succ idx k
      show _ = tweakHash p seed (adrs (k + 1) (idx >>> (k + 1)))
        (nd p seed adrs leaf k (2 * (idx >>> (k + 1))) ++
          nd p seed adrs leaf k (2 * (idx >>> (k + 1)) + 1))
      by_cases hpar : (idx >>> k) % 2 = 0
      · rw [ite_eq_left hpar]
        have e1 : 2 * (idx >>> (k + 1)) = idx >>> k := by omega
        have e2 : sib idx k = 2 * (idx >>> (k + 1)) + 1 := by
          show (if (idx >>> k) % 2 = 0 then (idx >>> k) + 1
            else (idx >>> k) - 1) = _
          rw [ite_eq_left hpar]; omega
        rw [e2, e1]
      · rw [ite_eq_right hpar]
        have e1 : 2 * (idx >>> (k + 1)) + 1 = idx >>> k := by omega
        have e2 : sib idx k = 2 * (idx >>> (k + 1)) := by
          show (if (idx >>> k) % 2 = 0 then (idx >>> k) + 1
            else (idx >>> k) - 1) = _
          rw [ite_eq_right hpar]; omega
        rw [e2, e1]
  exact key h (Nat.le_refl h)
/-! ## WOTS+ -/

/-- The secret value of every chain and of every FORS leaf in this proof. -/
private def sk (p : Params) : Bytes := List.replicate p.n 0

private theorem sk_len (p : Params) : (sk p).length = p.n := List.length_replicate

/-- The digits that `wotsPkFromSig` reads: those of the message, then those of the checksum. -/
private def wdig (p : Params) (msg : Bytes) : List Nat :=
  (List.range p.len1).map (base2b msg p.lgW) ++
    (List.range p.len2).map (base2b
      (toByte ((((List.range p.len1).map (base2b msg p.lgW)).map
        (2 ^ p.lgW - 1 - ·)).sum <<<
        ((8 - p.len2 * p.lgW % 8) % 8)) (octets (p.len2 * p.lgW))) p.lgW)

private theorem wdig_len (p : Params) (msg : Bytes) : (wdig p msg).length = p.len := by
  show List.length (_ ++ _) = p.len1 + p.len2
  rw [List.length_append, List.length_map, List.length_map, List.length_range, List.length_range]

private theorem wdig_lt (p : Params) (msg : Bytes) (i : Nat) :
    (wdig p msg).getD i 0 < 2 ^ p.lgW := by
  have hpos : 0 < 2 ^ p.lgW := Nat.two_pow_pos _
  have hall : ∀ d ∈ wdig p msg, d < 2 ^ p.lgW := by
    intro d hd
    rcases List.mem_append.mp hd with h | h
    · obtain ⟨j, -, rfl⟩ := List.mem_map.mp h
      exact Nat.mod_lt _ hpos
    · obtain ⟨j, -, rfl⟩ := List.mem_map.mp h
      exact Nat.mod_lt _ hpos
  rw [List.getD_eq_getElem?_getD]
  cases h : (wdig p msg)[i]? with
  | none => exact hpos
  | some d => exact hall d (List.mem_of_getElem? h)

/-- The signature of a list of digits: each chain stops at its digit. -/
private def wsig (p : Params) (seed : Bytes) (l t kp : Nat) (L : List Nat) : Bytes :=
  (List.range L.length).flatMap (fun i => chain p seed l t kp i (sk p) 0 (L.getD i 0))

private theorem wsig_len (p : Params) (seed : Bytes) (l t kp : Nat) (L : List Nat) :
    (wsig p seed l t kp L).length = L.length * p.n :=
  length_blocks _ _ (fun _ => chain_len p seed l t kp _ _ _ _ (sk_len p)) _

/-- The public key: the compression of the ends of the chains. -/
private def wpk (p : Params) (seed : Bytes) (l t kp : Nat) : Bytes :=
  tweakHash p seed (address l t WOTS_PK kp 0 0)
    ((List.range p.len).flatMap fun i =>
      chain p seed l t kp i (sk p) 0 (2 ^ p.lgW - 1))

private theorem wots_unfold (p : Params) (seed : Bytes) (l t kp : Nat) (sig msg : Bytes) :
    wotsPkFromSig p seed l t kp sig msg = tweakHash p seed (address l t WOTS_PK kp 0 0)
      ((wdig p msg).zipIdx.flatMap (fun x =>
        chain p seed l t kp x.2 (slice sig (x.2 * p.n) p.n) x.1 (2 ^ p.lgW - 1 - x.1))) := rfl

private theorem wots_ok (p : Params) (seed : Bytes) (l t kp : Nat) (msg : Bytes) :
    wotsPkFromSig p seed l t kp (wsig p seed l t kp (wdig p msg)) msg = wpk p seed l t kp := by
  rw [wots_unfold]
  show tweakHash _ _ _ _ = tweakHash _ _ _ _
  congr 1
  rw [flatMap_zipIdx (wdig p msg) (fun d i =>
    chain p seed l t kp i (slice (wsig p seed l t kp (wdig p msg)) (i * p.n) p.n) d
      (2 ^ p.lgW - 1 - d)), wdig_len]
  apply flatMap_range_congr
  intro i hi
  have hs : slice (wsig p seed l t kp (wdig p msg)) (i * p.n) p.n =
      chain p seed l t kp i (sk p) 0 ((wdig p msg).getD i 0) := by
    have e := slice_blocks
      (fun i => chain p seed l t kp i (sk p) 0 ((wdig p msg).getD i 0)) p.n
      (fun _ => chain_len p seed l t kp _ _ _ _ (sk_len p)) (wdig p msg).length [] i
      (by rw [wdig_len]; exact hi)
    rw [List.append_nil] at e
    exact e
  show chain p seed l t kp i (slice _ _ _) _ _ = _
  rw [hs]
  have hlt := wdig_lt p msg i
  have e := chain_add p seed l t kp i (sk p) 0 ((wdig p msg).getD i 0)
    (2 ^ p.lgW - 1 - (wdig p msg).getD i 0)
  rw [Nat.zero_add] at e
  rw [e]
  congr 1
  omega

/-! ## XMSS -/

/-- The root of the XMSS tree of a layer and a tree index. -/
private def xroot (p : Params) (seed : Bytes) (l t : Nat) : Bytes :=
  nd p seed (address l t TREE 0) (wpk p seed l t) p.xmssHeight 0

/-- The XMSS signature of `msg` at a leaf. -/
private def xsig (p : Params) (seed : Bytes) (l t leaf : Nat) (msg : Bytes) : Bytes :=
  wsig p seed l t leaf (wdig p msg) ++
    path p seed (address l t TREE 0) (wpk p seed l t) leaf p.xmssHeight

private theorem xsig_len (p : Params) (seed : Bytes) (l t leaf : Nat) (msg : Bytes) :
    (xsig p seed l t leaf msg).length = (p.len + p.xmssHeight) * p.n := by
  show List.length (_ ++ _) = _
  rw [List.length_append, wsig_len, wdig_len,
    path_len p seed (address l t TREE 0) (wpk p seed l t) (fun _ => th_len ..),
    Nat.add_mul]

private theorem xmss_ok (p : Params) (seed : Bytes) (l t leaf : Nat) (msg : Bytes)
    (hleaf : leaf < 2 ^ p.xmssHeight) :
    xmssPkFromSig p seed l t leaf (xsig p seed l t leaf msg) msg = xroot p seed l t := by
  have hw : (wsig p seed l t leaf (wdig p msg)).length = p.len * p.n := by
    rw [wsig_len, wdig_len]
  show climb p seed (address l t TREE 0) leaf p.xmssHeight
      (wotsPkFromSig p seed l t leaf ((xsig p seed l t leaf msg).take (p.len * p.n)) msg)
      ((xsig p seed l t leaf msg).drop (p.len * p.n)) = _
  have e1 : (xsig p seed l t leaf msg).take (p.len * p.n) =
      wsig p seed l t leaf (wdig p msg) :=
    List.take_left' hw
  have e2 : (xsig p seed l t leaf msg).drop (p.len * p.n) =
      path p seed (address l t TREE 0) (wpk p seed l t) leaf p.xmssHeight ++ [] := by
    rw [List.append_nil]; exact List.drop_left' hw
  rw [e1, e2, wots_ok, climb_ok p seed _ (wpk p seed l t) (fun _ => th_len ..)]
  have e3 : leaf >>> p.xmssHeight = 0 := by
    rw [Nat.shiftRight_eq_div_pow]; exact Nat.div_eq_of_lt hleaf
  rw [e3]
  rfl

/-! ## FORS -/

/-- A leaf of a FORS tree. -/
private def fleaf (p : Params) (seed : Bytes) (t kp : Nat) (j : Nat) : Bytes :=
  tweakHash p seed (address 0 t FORS_TREE kp 0 j) (sk p)

/-- The FORS public key of a tree and a key pair. -/
private def fpk (p : Params) (seed : Bytes) (t kp : Nat) : Bytes :=
  tweakHash p seed (address 0 t FORS_ROOTS kp 0 0)
    ((List.range p.k).flatMap (fun i =>
      nd p seed (address 0 t FORS_TREE kp) (fleaf p seed t kp) p.a i))

/-- The FORS signature of the digest part `md`. -/
private def fsig (p : Params) (seed : Bytes) (t kp : Nat) (md : Bytes) : Bytes :=
  (List.range p.k).flatMap (fun i => sk p ++
    path p seed (address 0 t FORS_TREE kp) (fleaf p seed t kp)
      (i * 2 ^ p.a + base2b md p.a i) p.a)

private theorem fblock_len (p : Params) (seed : Bytes) (t kp : Nat) (md : Bytes) (i : Nat) :
    (sk p ++ path p seed (address 0 t FORS_TREE kp) (fleaf p seed t kp)
      (i * 2 ^ p.a + base2b md p.a i) p.a).length = (1 + p.a) * p.n := by
  rw [List.length_append, sk_len,
    path_len p seed (address 0 t FORS_TREE kp) (fleaf p seed t kp) (fun _ => th_len ..),
    Nat.add_mul,
    Nat.one_mul]

private theorem fsig_len (p : Params) (seed : Bytes) (t kp : Nat) (md : Bytes) :
    (fsig p seed t kp md).length = p.k * ((1 + p.a) * p.n) :=
  length_blocks _ _ (fun i => fblock_len p seed t kp md i) _

private theorem fors_ok (p : Params) (seed : Bytes) (t kp : Nat) (md : Bytes) :
    forsPkFromSig p seed t kp (fsig p seed t kp md) md = fpk p seed t kp := by
  show tweakHash p seed (address 0 t FORS_ROOTS kp 0 0)
    ((List.range p.k).flatMap (fun i =>
      climb p seed (address 0 t FORS_TREE kp) (i * 2 ^ p.a + base2b md p.a i) p.a
        (tweakHash p seed
          (address 0 t FORS_TREE kp 0 (i * 2 ^ p.a + base2b md p.a i))
          (((fsig p seed t kp md).drop (i * (1 + p.a) * p.n)).take p.n))
        (((fsig p seed t kp md).drop (i * (1 + p.a) * p.n)).drop p.n))) = _
  show _ = tweakHash _ _ _ _
  congr 1
  apply flatMap_range_congr
  intro i hi
  obtain ⟨rest, e⟩ := drop_blocks (fun i => sk p ++
      path p seed (address 0 t FORS_TREE kp) (fleaf p seed t kp)
        (i * 2 ^ p.a + base2b md p.a i) p.a) ((1 + p.a) * p.n)
    (fun i => fblock_len p seed t kp md i) p.k [] i hi
  rw [List.append_nil] at e
  have e' : (fsig p seed t kp md).drop (i * (1 + p.a) * p.n) =
      sk p ++ (path p seed (address 0 t FORS_TREE kp) (fleaf p seed t kp)
        (i * 2 ^ p.a + base2b md p.a i) p.a ++ rest) := by
    rw [Nat.mul_assoc, ← List.append_assoc]; exact e
  show climb _ _ _ _ _ _ _ = _
  rw [e', List.take_left' (sk_len p), List.drop_left' (sk_len p)]
  have hc := climb_ok p seed (address 0 t FORS_TREE kp) (fleaf p seed t kp)
    (fun _ => th_len ..)
    (i * 2 ^ p.a + base2b md p.a i) p.a rest
  have hb : base2b md p.a i < 2 ^ p.a := Nat.mod_lt _ (Nat.two_pow_pos _)
  have e3 : (i * 2 ^ p.a + base2b md p.a i) >>> p.a = i := by
    rw [Nat.shiftRight_eq_div_pow]
    exact Nat.div_eq_of_lt_le (Nat.le_add_right _ _) (by rw [Nat.succ_mul]; omega)
  rw [e3] at hc
  exact hc
/-! ## The hypertree -/

/-- What layer `j` signs, with its tree and its leaf: the fold of `hypertreeRoot`. -/
private def st (p : Params) (seed msg : Bytes) (tree leaf : Nat) : Nat → Bytes × Nat × Nat
  | 0 => (msg, tree, leaf)
  | j + 1 =>
    (xroot p seed j (st p seed msg tree leaf j).2.1,
      (st p seed msg tree leaf j).2.1 >>> p.xmssHeight,
      (st p seed msg tree leaf j).2.1 % 2 ^ p.xmssHeight)

private theorem st_leaf (p : Params) (seed msg : Bytes) (tree leaf : Nat)
    (hleaf : leaf < 2 ^ p.xmssHeight) :
    ∀ j, (st p seed msg tree leaf j).2.2 < 2 ^ p.xmssHeight
  | 0 => hleaf
  | _ + 1 => Nat.mod_lt _ (Nat.two_pow_pos _)

private theorem st_tree (p : Params) (seed msg : Bytes) (tree leaf : Nat) :
    ∀ j, (st p seed msg tree leaf j).2.1 = tree >>> (j * p.xmssHeight)
  | 0 => by rw [Nat.zero_mul]; rfl
  | j + 1 => by
    show (st p seed msg tree leaf j).2.1 >>> p.xmssHeight = _
    rw [st_tree p seed msg tree leaf j, ← Nat.shiftRight_add, Nat.succ_mul]

/-- The hypertree signature: one XMSS signature for each layer. -/
private def hsig (p : Params) (seed msg : Bytes) (tree leaf : Nat) : Bytes :=
  (List.range p.d).flatMap (fun j =>
    xsig p seed j (st p seed msg tree leaf j).2.1 (st p seed msg tree leaf j).2.2
      (st p seed msg tree leaf j).1)

private theorem hsig_len (p : Params) (seed msg : Bytes) (tree leaf : Nat) :
    (hsig p seed msg tree leaf).length = p.d * ((p.len + p.xmssHeight) * p.n) :=
  length_blocks _ _ (fun _ => xsig_len ..) _

private theorem foldl_st (p : Params) (seed msg : Bytes) (tree leaf : Nat)
    (F : Bytes × Nat × Nat → Nat → Bytes × Nat × Nat) (d : Nat)
    (hF : ∀ j, j < d → F (st p seed msg tree leaf j) j = st p seed msg tree leaf (j + 1)) :
    ∀ k, k ≤ d → (List.range k).foldl F (msg, tree, leaf) = st p seed msg tree leaf k := by
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro hk
    rw [List.range_succ, List.foldl_append, ih (by omega)]
    exact hF k (by omega)

private theorem ht_ok (p : Params) (seed msg : Bytes) (tree leaf : Nat) (rest : Bytes)
    (hleaf : leaf < 2 ^ p.xmssHeight) :
    hypertreeRoot p seed (hsig p seed msg tree leaf ++ rest) msg tree leaf =
      (st p seed msg tree leaf p.d).1 := by
  delta hypertreeRoot
  simp only []
  rw [foldl_st p seed msg tree leaf _ p.d ?_ p.d (Nat.le_refl _)]
  intro j hj
  have hs : slice (hsig p seed msg tree leaf ++ rest)
      (j * ((p.len + p.xmssHeight) * p.n))
      ((p.len + p.xmssHeight) * p.n) =
      xsig p seed j (st p seed msg tree leaf j).2.1 (st p seed msg tree leaf j).2.2
        (st p seed msg tree leaf j).1 :=
    slice_blocks _ _ (fun _ => xsig_len ..) p.d rest j hj
  have hx := xmss_ok p seed j (st p seed msg tree leaf j).2.1
    (st p seed msg tree leaf j).2.2
    (st p seed msg tree leaf j).1 (st_leaf p seed msg tree leaf hleaf j)
  show (xmssPkFromSig p seed j (st p seed msg tree leaf j).2.1
      (st p seed msg tree leaf j).2.2
      (slice (hsig p seed msg tree leaf ++ rest)
        (j * ((p.len + p.xmssHeight) * p.n))
        ((p.len + p.xmssHeight) * p.n)) (st p seed msg tree leaf j).1,
      (st p seed msg tree leaf j).2.1 >>> p.xmssHeight,
      (st p seed msg tree leaf j).2.1 % 2 ^ p.xmssHeight) = _
  rw [hs, hx]
  rfl

/-- The public root: the root of the one tree of the top layer. -/
private def rtop (p : Params) (seed : Bytes) : Bytes := xroot p seed (p.d - 1) 0

private theorem st_top (p : Params) (seed msg : Bytes) (tree leaf : Nat) (hd : 0 < p.d)
    (hh : p.h = p.d * p.xmssHeight) (htree : tree < 2 ^ (p.h - p.xmssHeight)) :
    (st p seed msg tree leaf p.d).1 = rtop p seed := by
  obtain ⟨k, hk⟩ : ∃ k, p.d = k + 1 := ⟨p.d - 1, by omega⟩
  have e0 : (st p seed msg tree leaf k).2.1 = 0 := by
    rw [st_tree, Nat.shiftRight_eq_div_pow]
    apply Nat.div_eq_of_lt
    have e : p.h - p.xmssHeight = k * p.xmssHeight := by
      rw [hh, hk, Nat.succ_mul]; omega
    rw [← e]; exact htree
  show _ = xroot p seed (p.d - 1) 0
  rw [hk]
  show xroot p seed k (st p seed msg tree leaf k).2.1 = xroot p seed k 0
  rw [e0]

/-! ## Verification -/

private theorem verifyInternal_app (p : Params) (seed root msg r Fs Hs : Bytes)
    -- The public seed, root, and randomizer each have `p.n` bytes.
    (hseed : seed.length = p.n) (hroot : root.length = p.n) (hr : r.length = p.n)
    -- The FORS signature has the expected byte length.
    (hF : Fs.length = p.k * (1 + p.a) * p.n)
    -- The full signature has `p.sigBytes` bytes.
    (hlen : (r ++ (Fs ++ Hs)).length = p.sigBytes) :
    -- Internal verification splits the signature into randomizer, FORS, and hypertree parts.
    verifyInternal p msg (r ++ (Fs ++ Hs)) (seed ++ root) =
      (hypertreeRoot p seed Hs
        (forsPkFromSig p seed
          (toInt (slice (hashMessage p r seed root msg) (octets (p.k * p.a))
            (octets (p.h - p.xmssHeight))) % 2 ^ (p.h - p.xmssHeight))
          (toInt (slice (hashMessage p r seed root msg)
            (octets (p.k * p.a) + octets (p.h - p.xmssHeight)) (octets p.xmssHeight)) %
              2 ^ p.xmssHeight)
          Fs ((hashMessage p r seed root msg).take (octets (p.k * p.a))))
        (toInt (slice (hashMessage p r seed root msg) (octets (p.k * p.a))
          (octets (p.h - p.xmssHeight))) % 2 ^ (p.h - p.xmssHeight))
        (toInt (slice (hashMessage p r seed root msg)
          (octets (p.k * p.a) + octets (p.h - p.xmssHeight)) (octets p.xmssHeight)) %
            2 ^ p.xmssHeight) == root) := by
  have h1 : (seed ++ root).take p.n = seed := List.take_left' hseed
  have h2 : (seed ++ root).drop p.n = root := List.drop_left' hseed
  have h3 : (r ++ (Fs ++ Hs)).take p.n = r := List.take_left' hr
  have h4 : slice (r ++ (Fs ++ Hs)) p.n (p.k * (1 + p.a) * p.n) = Fs := by
    show ((r ++ (Fs ++ Hs)).drop p.n).take (p.k * (1 + p.a) * p.n) = Fs
    rw [List.drop_left' hr, List.take_left' hF]
  have h5 : (r ++ (Fs ++ Hs)).drop (p.n + p.k * (1 + p.a) * p.n) = Hs := by
    rw [← List.append_assoc]
    exact List.drop_left' (by rw [List.length_append, hr, hF])
  have hpk : (seed ++ root).length = 2 * p.n := by
    rw [List.length_append, hseed, hroot, Nat.two_mul]
  delta verifyInternal
  rw [ite_eq_right (by simp [hlen, hpk])]
  simp only [h1, h2, h3, h4, h5]

private theorem sig_len_eq (p : Params) (hh : p.h = p.d * p.xmssHeight) :
    p.n + (p.k * (1 + p.a) * p.n + p.d * ((p.len + p.xmssHeight) * p.n)) = p.sigBytes := by
  show _ = (1 + p.k * (1 + p.a) + p.h + p.d * p.len) * p.n
  rw [hh]
  simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_assoc]
  omega

/-- Internal verification accepts a signature for every message and randomizer under one root. -/
theorem exists_verifyInternal_eq_true (p : Params)
    -- The hypertree has at least one layer.
    (hd : 0 < p.d)
    -- The layer count divides the total hypertree height.
    (hdiv : p.d ∣ p.h)
    -- The public seed has `p.n` bytes.
    (seed : Bytes) (hseed : seed.length = p.n) :
    -- There is a `p.n`-byte public root chosen independently of the message and randomizer,
    ∃ root : Bytes, root.length = p.n ∧
      -- under which every message and `p.n`-byte randomizer has a valid internal signature.
      ∀ msg r : Bytes, r.length = p.n →
        ∃ sig : Bytes, sig.take p.n = r ∧ sig.length = p.sigBytes ∧
          verifyInternal p msg sig (seed ++ root) = true := by
  have hh : p.h = p.d * p.xmssHeight := (Nat.mul_div_cancel' hdiv).symm
  have hroot : (rtop p seed).length = p.n := nd_len p seed _ _ (fun _ => th_len ..) _ _
  refine ⟨rtop p seed, hroot, fun msg r hr => ?_⟩
  generalize hD : hashMessage p r seed (rtop p seed) msg = digest
  generalize hT : toInt (slice digest (octets (p.k * p.a)) (octets (p.h - p.xmssHeight))) %
    2 ^ (p.h - p.xmssHeight) = tree
  generalize hL : toInt (slice digest (octets (p.k * p.a) + octets (p.h - p.xmssHeight))
    (octets p.xmssHeight)) % 2 ^ p.xmssHeight = leaf
  have htree : tree < 2 ^ (p.h - p.xmssHeight) := by
    rw [← hT]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
  have hleaf : leaf < 2 ^ p.xmssHeight := by
    rw [← hL]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
  have hF : (fsig p seed tree leaf (digest.take (octets (p.k * p.a)))).length =
      p.k * (1 + p.a) * p.n := by rw [fsig_len, Nat.mul_assoc]
  have hlen : (r ++ (fsig p seed tree leaf (digest.take (octets (p.k * p.a))) ++
      hsig p seed (fpk p seed tree leaf) tree leaf)).length = p.sigBytes := by
    rw [List.length_append, List.length_append, hr, hF, hsig_len]
    exact sig_len_eq p hh
  refine ⟨r ++ (fsig p seed tree leaf (digest.take (octets (p.k * p.a))) ++
      hsig p seed (fpk p seed tree leaf) tree leaf), List.take_left' hr, hlen, ?_⟩
  rw [verifyInternal_app p seed (rtop p seed) msg r _ _ hseed hroot hr hF hlen, hD, hT, hL,
    fors_ok]
  have e := ht_ok p seed (fpk p seed tree leaf) tree leaf [] hleaf
  rw [List.append_nil] at e
  rw [e, st_top p seed _ tree leaf hd hh htree]
  exact beq_self_eq_true _

/-- Pure-mode verification accepts a signature for every message, context, and randomizer. -/
theorem exists_verify_eq_true (p : Params)
    -- The hypertree has at least one layer.
    (hd : 0 < p.d)
    -- The layer count divides the total hypertree height.
    (hdiv : p.d ∣ p.h)
    -- The public seed has `p.n` bytes.
    (seed : Bytes) (hseed : seed.length = p.n) :
    -- There is a `p.n`-byte public root chosen before the message, context, and randomizer,
    ∃ root : Bytes, root.length = p.n ∧
      -- under which every message, context up to 255 bytes, and randomizer has a valid signature.
      ∀ msg ctx r : Bytes, ctx.length ≤ 255 → r.length = p.n →
        ∃ sig : Bytes, sig.take p.n = r ∧ sig.length = p.sigBytes ∧
          verify p msg sig ctx (seed ++ root) = true := by
  obtain ⟨root, hroot, hmain⟩ := exists_verifyInternal_eq_true p hd hdiv seed hseed
  refine ⟨root, hroot, fun msg ctx r hctx hr => ?_⟩
  obtain ⟨sig, h1, h2, h3⟩ := hmain ([0, ctx.length.toUInt8] ++ ctx ++ msg) r hr
  refine ⟨sig, h1, h2, ?_⟩
  delta verify
  rw [ite_eq_right (by omega)]
  exact h3

/-- Pure-mode verification is complete for every FIPS 205 SHAKE parameter set. -/
theorem exists_verify_eq_true_of_mem_shakeParamSets {p : Params}
    -- The parameter set is one of the six FIPS 205 SHAKE sets.
    (hp : p ∈ shakeParamSets)
    -- The public seed has `p.n` bytes.
    (seed : Bytes) (hseed : seed.length = p.n) :
    -- There is a `p.n`-byte public root under which every message, context, and randomizer passes.
    ∃ root : Bytes, root.length = p.n ∧
      ∀ msg ctx r : Bytes, ctx.length ≤ 255 → r.length = p.n →
        ∃ sig : Bytes, sig.take p.n = r ∧ sig.length = p.sigBytes ∧
          verify p msg sig ctx (seed ++ root) = true := by
  have hp' : p ∈ [shake128s, shake128f, shake192s, shake192f, shake256s, shake256f] := hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp'
  rcases hp' with rfl | rfl | rfl | rfl | rfl | rfl
  · exact exists_verify_eq_true _ (by decide) ⟨9, rfl⟩ seed hseed
  · exact exists_verify_eq_true _ (by decide) ⟨3, rfl⟩ seed hseed
  · exact exists_verify_eq_true _ (by decide) ⟨9, rfl⟩ seed hseed
  · exact exists_verify_eq_true _ (by decide) ⟨3, rfl⟩ seed hseed
  · exact exists_verify_eq_true _ (by decide) ⟨8, rfl⟩ seed hseed
  · exact exists_verify_eq_true _ (by decide) ⟨4, rfl⟩ seed hseed

end EthLib.Cryptography.SlhDsa

