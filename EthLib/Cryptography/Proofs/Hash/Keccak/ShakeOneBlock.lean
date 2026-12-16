module

public import EthLib.Cryptography.Proofs.Hash.Keccak.OneBlock
public import EthLib.Cryptography.Proofs.Hash.Keccak.Shake

/-!
# Proofs: one-block SHAKE256/320 over a random permutation

A message of at most 135 bytes pads to one block of 136 bytes.

SHAKE256/320 of it is the first 320 bits of one permutation call with suffix `0x1F`.

At `d = 320`, Table 4 of [FIPS 202][fips] gives 160-bit collision strength.

It gives at least 256-bit preimage strength.

[fips]: https://doi.org/10.6028/NIST.FIPS.202
-/

@[expose] public section

namespace EthLib.Cryptography.Hash.Keccak

open OracleComp OracleSpec ENNReal EthLib.Cryptography.LazyPermutation
open EthLib.Base (byteAtOrZero)

/-! ## Digest width and squeezing -/

/-- Digest width of SHAKE256/320 in bytes (`320` bits). -/
abbrev DIGEST_LEN_320 : Nat := 40

/-- Five 64-bit lanes as 40 bytes, each lane least significant byte first. -/
def lanes5Bytes (w : UInt64 × UInt64 × UInt64 × UInt64 × UInt64) : Vector UInt8 DIGEST_LEN_320 :=
  let b (v : UInt64) (j : UInt64) : UInt8 := (v >>> (8 * j)).toUInt8
  #v[b w.1 0, b w.1 1, b w.1 2, b w.1 3, b w.1 4, b w.1 5, b w.1 6, b w.1 7,
     b w.2.1 0, b w.2.1 1, b w.2.1 2, b w.2.1 3, b w.2.1 4, b w.2.1 5, b w.2.1 6, b w.2.1 7,
     b w.2.2.1 0, b w.2.2.1 1, b w.2.2.1 2, b w.2.2.1 3,
     b w.2.2.1 4, b w.2.2.1 5, b w.2.2.1 6, b w.2.2.1 7,
     b w.2.2.2.1 0, b w.2.2.2.1 1, b w.2.2.2.1 2, b w.2.2.2.1 3,
     b w.2.2.2.1 4, b w.2.2.2.1 5, b w.2.2.2.1 6, b w.2.2.2.1 7,
     b w.2.2.2.2 0, b w.2.2.2.2 1, b w.2.2.2.2 2, b w.2.2.2.2 3,
     b w.2.2.2.2 4, b w.2.2.2.2 5, b w.2.2.2.2 6, b w.2.2.2.2 7]

/-- The first 320 bits (40 bytes) of a Keccak state: lanes 0 to 4, least significant byte first. -/
def squeeze320 (S : State) : Vector UInt8 DIGEST_LEN_320 :=
  lanes5Bytes (S.a0, S.a1, S.a2, S.a3, S.a4)

private theorem squeezeBytes_step (f : State → State) (n p : Nat) (S : State) (out : ByteArray)
    (hp : p + 1 < RATE_256) :
    Internal.squeezeBytes f RATE_256 (n + 1) S p out =
      Internal.squeezeBytes f RATE_256 n S (p + 1) (out.push (S.byte p)) := by
  conv_lhs => unfold Internal.squeezeBytes
  simp [hp]

private theorem squeezeBytes_lt_rate_list (f : State → State) (n p : Nat) (S : State)
    (out : ByteArray) (h : p + n < RATE_256) :
    (Internal.squeezeBytes f RATE_256 n S p out).data.toList =
      out.data.toList ++ List.ofFn (n := n) (fun j => S.byte (p + j.val)) := by
  induction n generalizing p out with
  | zero =>
    unfold Internal.squeezeBytes
    simp
  | succ n ih =>
    rw [squeezeBytes_step f n p S out (by omega),
      ih (p + 1) (out.push (S.byte p)) (by omega)]
    simp only [ByteArray.data_push, Array.toList_push, List.append_assoc, List.singleton_append,
      List.ofFn_succ, Fin.val_zero, Fin.val_succ, Nat.add_zero]
    congr 1; congr 1; congr 1; funext j; congr 1; omega

private theorem squeeze320_getElem_eq_byte (S : State) : ∀ (k : Nat) (hk : k < 40),
    (squeeze320 S).toArray.toList[k]'(by simpa [squeeze320, DIGEST_LEN_320] using hk) = S.byte k
  | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl | 3, _ => rfl | 4, _ => rfl
  | 5, _ => rfl | 6, _ => rfl | 7, _ => rfl | 8, _ => rfl | 9, _ => rfl
  | 10, _ => rfl | 11, _ => rfl | 12, _ => rfl | 13, _ => rfl | 14, _ => rfl
  | 15, _ => rfl | 16, _ => rfl | 17, _ => rfl | 18, _ => rfl | 19, _ => rfl
  | 20, _ => rfl | 21, _ => rfl | 22, _ => rfl | 23, _ => rfl | 24, _ => rfl
  | 25, _ => rfl | 26, _ => rfl | 27, _ => rfl | 28, _ => rfl | 29, _ => rfl
  | 30, _ => rfl | 31, _ => rfl | 32, _ => rfl | 33, _ => rfl | 34, _ => rfl
  | 35, _ => rfl | 36, _ => rfl | 37, _ => rfl | 38, _ => rfl | 39, _ => rfl
  | k + 40, hk => absurd hk (by omega)

/-- Squeezing 40 bytes from byte 0 of a state reads its first 320 bits. -/
theorem squeeze320_eq_squeezeBytes (S : State) :
    (⟨(squeeze320 S).toArray⟩ : ByteArray) =
      Internal.squeezeBytes keccakF RATE_256 40 S 0 (ByteArray.emptyWithCapacity 40) := by
  apply ByteArray.ext
  apply Array.toList_inj.mp
  rw [squeezeBytes_lt_rate_list keccakF 40 0 S (ByteArray.emptyWithCapacity 40) (by decide)]
  simp only [show (ByteArray.emptyWithCapacity 40).data.toList = [] from rfl, List.nil_append]
  apply List.ext_getElem (by simp [squeeze320])
  intro i h1 h2
  simp only [List.getElem_ofFn, Nat.zero_add]
  exact squeeze320_getElem_eq_byte S i (by simpa [squeeze320] using h1)

/-! ## One call to the permutation -/

/-- The state `P_0 || 0^c` of SHAKE256 for a one-block message, with suffix byte `0x1F`.

It is the SHAKE256 state only for messages of at most 135 bytes. -/
def shakeOneBlockState (msg : ByteArray) : State :=
  Internal.xorBlockByte RATE_256 (oneBlockState msg) msg.size 0x1E

/-- Below 136 bytes, SHAKE256 absorption is one call to the permutation, whatever it is. -/
theorem shakeSpongeAbsorb_of_size_lt {m : Type → Type} [Monad m] [LawfulMonad m]
    (f : State → m State) {msg : ByteArray} (h : msg.size < RATE_256) :
    Internal.spongeAbsorb f RATE_256 0x1F msg.size (Internal.laneAt msg) =
      f (shakeOneBlockState msg) := by
  have hmod : msg.size % RATE_256 = msg.size := Nat.mod_eq_of_lt h
  have hsb : Internal.stateBeforeLastPermutation f RATE_256 0x01 msg.size (Internal.laneAt msg) =
      pure (oneBlockState msg) := by
    have hn : blockCount RATE_256 msg.size = 1 := by simp [blockCount, Nat.div_eq_of_lt h]
    have hs := stateBeforeLastPermutation_eq_pad f RATE_256 msg
    rw [hn] at hs
    simpa [Internal.absorbBlocks, oneBlockState] using hs
  rw [Internal.spongeAbsorb, stateBeforeLastPermutation_suffix, hsb, map_pure, pure_bind, hmod]
  rfl

/-- Below 136 bytes, SHAKE256/320 is the first 320 bits of one call to Keccak-f[1600]. -/
theorem shake256_320_of_size_lt {msg : ByteArray} (h : msg.size < RATE_256) :
    shake256 msg 40 = ⟨(squeeze320 (keccakF (shakeOneBlockState msg))).toArray⟩ := by
  rw [shake256, shakeSpongeAbsorb_of_size_lt (fun S => pure (keccakF S)) h, Id.run_pure,
    ← squeeze320_eq_squeezeBytes]

/-! ## Encoding and fiber bounds -/

private theorem byte_eq_get (S : State) (k : Nat) (hk : k < 200) :
    S.byte k = (S.get ⟨k / 8, by omega⟩ >>> UInt64.ofNat (8 * (k % 8))).toUInt8 := by
  interval_cases k <;> rfl

private theorem lane_xorBlockByte (S : State) (p : Nat) (hp : p < RATE_256) (b : UInt8)
    (x y : Fin 5) :
    (Internal.xorBlockByte RATE_256 S p b).lane x y =
      if x.val + 5 * y.val = p / 8 then S.lane x y ^^^ (b.toUInt64 <<< UInt64.ofNat (8 * (p % 8)))
      else S.lane x y := by
  unfold Internal.xorBlockByte
  split
  · rw [State.lane_eq_get, State.lane_eq_get, State.get_xorLane, laneIndex_val]
  · unfold RATE_256 at *; omega

/-- Every one-block SHAKE256 state has a zero capacity. -/
theorem shakeOneBlockState_mem_zeroCapacity (msg : ByteArray) :
    shakeOneBlockState msg ∈ zeroCapacity := by
  refine Finset.mem_filter.2 ⟨Finset.mem_univ _, fun x y h => ?_⟩
  unfold shakeOneBlockState Internal.xorBlockByte
  split
  · rename_i hp
    have hbase := (Finset.mem_filter.1 (oneBlockState_mem_zeroCapacity msg)).2 x y h
    rw [State.lane_eq_get, State.get_xorLane]
    have hneq : x.val + 5 * y.val ≠ msg.size / 8 := by unfold RATE_256 at hp; omega
    simp only [laneIndex_val, hneq, ↓reduceIte, ← State.lane_eq_get, hbase]
  · exact (Finset.mem_filter.1 (oneBlockState_mem_zeroCapacity msg)).2 x y h

private theorem byte_xorBlockByte_eq (S : State) (p k : Nat) (hp : p < RATE_256) (hk : k < RATE_256)
    (b : UInt8) :
    (Internal.xorBlockByte RATE_256 S p b).byte k =
      if k = p then S.byte k ^^^ b else S.byte k := by
  have hk200 : k < 200 := by unfold RATE_256 at hk; omega
  rw [byte_eq_get _ k hk200, byte_eq_get _ k hk200]
  unfold Internal.xorBlockByte
  split
  · rw [State.get_xorLane]
    by_cases hdiv : k / 8 = p / 8
    · simp only [hdiv, ↓reduceIte]
      rw [UInt64.shiftRight_xor, UInt64.toUInt8_xor]
      by_cases hkeq : k = p
      · subst hkeq
        simp only [↓reduceIte]
        congr 1
        have hm := Nat.mod_lt k (by decide : 0 < 8)
        apply UInt8.eq_of_toBitVec_eq
        apply BitVec.eq_of_getLsbD_eq
        intro i hi
        have hlt64 : 8 * (k % 8) + i < 64 := by omega
        have hm64 : 8 * (k % 8) % 64 = 8 * (k % 8) := Nat.mod_eq_of_lt (by omega)
        simp [UInt64.toBitVec_toUInt8, UInt64.toBitVec_shiftRight, UInt64.toBitVec_shiftLeft,
          hi, hm64, hlt64]
      · simp only [hkeq, ↓reduceIte]
        have hne : k % 8 ≠ p % 8 := by omega
        have hzero : ((b.toUInt64 <<< UInt64.ofNat (8 * (p % 8))) >>>
            UInt64.ofNat (8 * (k % 8))).toUInt8 = 0 := by
          have hm1 := Nat.mod_lt p (by decide : 0 < 8)
          have hm2 := Nat.mod_lt k (by decide : 0 < 8)
          apply UInt8.eq_of_toBitVec_eq
          apply BitVec.eq_of_getLsbD_eq
          intro i hi
          simp only [UInt64.toBitVec_toUInt8, UInt64.toBitVec_shiftRight, UInt64.toBitVec_shiftLeft,
            UInt8.toBitVec_toUInt64, UInt8.toBitVec_zero, BitVec.getLsbD_zero, hi, decide_true,
            Bool.true_and, BitVec.getLsbD_setWidth]
          simp [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight]
          intro _ hle _
          rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
          · omega
          · exact BitVec.getLsbD_of_ge _ _ (by omega)
        rw [hzero, UInt8.xor_zero]
    · have hkeq : k ≠ p := by omega
      simp only [hdiv, hkeq, ↓reduceIte]
  · unfold RATE_256 at *; omega

private theorem byte_oneBlockState (msg : ByteArray) (k : Nat) (hk : k < RATE_256) :
    (oneBlockState msg).byte k = byteAtOrZero (pad RATE_256 msg) k := by
  have hk200 : k < 200 := by unfold RATE_256 at hk; omega
  have hlt : k / 8 < 17 := by unfold RATE_256 at hk; omega
  have hbyte : (oneBlockState msg).byte k =
      ((oneBlockState msg).lane ⟨(k / 8) % 5, Nat.mod_lt _ (by decide)⟩
        ⟨k / 40, by unfold RATE_256 at hk; omega⟩ >>> UInt64.ofNat (8 * (k % 8))).toUInt8 := by
    rw [byte_eq_get _ k hk200, State.lane_eq_get]
    have hidx : laneIndex ⟨(k / 8) % 5, Nat.mod_lt _ (by decide)⟩
        ⟨k / 40, by unfold RATE_256 at hk; omega⟩ = ⟨k / 8, by omega⟩ := by
      apply Fin.ext
      simp only [laneIndex_val]
      omega
    rw [hidx]
  rw [hbyte, lane_oneBlockState]
  have hxy : (k / 8) % 5 + 5 * (k / 40) = k / 8 := by omega
  simp only [hxy, hlt, ↓reduceIte]
  have hsh : (Internal.laneAt (pad RATE_256 msg) (8 * (k / 8)) >>>
      UInt64.ofNat (8 * (k % 8))).toUInt8 =
      (Internal.bytesOfLane (Internal.laneAt (pad RATE_256 msg) (8 * (k / 8)))).getD (k % 8) 0 := by
    have hm := Nat.mod_lt k (by decide : 0 < 8)
    generalize k % 8 = m at hm
    interval_cases m <;> rfl
  rw [hsh, getD_bytesOfLane_laneAt (pad RATE_256 msg) (8 * (k / 8)) (k % 8)
    (Nat.mod_lt _ (by decide))]
  rw [show 8 * (k / 8) + k % 8 = k by omega]

private theorem byte_shakeOneBlockState {msg : ByteArray} (h : msg.size < RATE_256)
    (k : Nat) (hk : k < RATE_256) :
    (shakeOneBlockState msg).byte k =
      if k = msg.size then byteAtOrZero (pad RATE_256 msg) k ^^^ 0x1E
      else byteAtOrZero (pad RATE_256 msg) k := by
  rw [shakeOneBlockState, byte_xorBlockByte_eq _ _ _ h hk, byte_oneBlockState _ _ hk]

private theorem byteAtOrZero_pad_short {msg : ByteArray} (h : msg.size < RATE_256)
    (k : Nat) (hlo : msg.size ≤ k) (hk : k < RATE_256) :
    byteAtOrZero (pad RATE_256 msg) k = paddingByte RATE_256 msg.size (k - msg.size) := by
  rw [byteAtOrZero_pad_of_le RATE_256 hlo, Nat.mod_eq_of_lt h]
  split
  · rfl
  · omega

/-- Two messages below 136 bytes that give the same SHAKE256 one-block state are equal. -/
theorem shakeOneBlockState_injective {m₁ m₂ : ByteArray} (h₁ : m₁.size < RATE_256)
    (h₂ : m₂.size < RATE_256) (h : shakeOneBlockState m₁ = shakeOneBlockState m₂) :
    m₁ = m₂ := by
  have hsz : m₁.size = m₂.size := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have hb := congrArg (fun S : State => S.byte m₂.size) h
      rw [byte_shakeOneBlockState h₁ m₂.size h₂, byte_shakeOneBlockState h₂ m₂.size h₂] at hb
      simp only [show m₂.size ≠ m₁.size by omega, ↓reduceIte,
        byteAtOrZero_pad_short h₁ m₂.size (by omega) h₂,
        byteAtOrZero_pad_short h₂ m₂.size (Nat.le_refl _) h₂,
        Nat.sub_self, paddingByte, Nat.mod_eq_of_lt h₁, Nat.mod_eq_of_lt h₂] at hb
      have hnz : m₂.size - m₁.size ≠ 0 := by omega
      simp only [hnz, ↓reduceIte] at hb
      split at hb <;> split at hb <;> simp at hb
    · have hb := congrArg (fun S : State => S.byte m₁.size) h
      rw [byte_shakeOneBlockState h₁ m₁.size h₁, byte_shakeOneBlockState h₂ m₁.size h₁] at hb
      simp only [show m₁.size ≠ m₂.size by omega, ↓reduceIte,
        byteAtOrZero_pad_short h₁ m₁.size (Nat.le_refl _) h₁,
        byteAtOrZero_pad_short h₂ m₁.size (by omega) h₁,
        Nat.sub_self, paddingByte, Nat.mod_eq_of_lt h₁, Nat.mod_eq_of_lt h₂] at hb
      have hnz : m₁.size - m₂.size ≠ 0 := by omega
      simp only [hnz, ↓reduceIte] at hb
      split at hb <;> split at hb <;> simp at hb
  have h1 : oneBlockState m₁ = oneBlockState m₂ := by
    have hx := congrArg (fun S => Internal.xorBlockByte RATE_256 S m₁.size 0x1E) h
    simp only [shakeOneBlockState, ← hsz, xorBlockByte_xorBlockByte] at hx
    have hz : (0x1E : UInt8) ^^^ 0x1E = 0 := by decide
    have hzero : ∀ S : State, Internal.xorBlockByte RATE_256 S m₁.size 0 = S := by
      intro S
      apply State.ext_lane
      intro x y
      rw [lane_xorBlockByte S m₁.size h₁ 0 x y]
      have : (0 : UInt8).toUInt64 <<< UInt64.ofNat (8 * (m₁.size % 8)) = 0 := by
        have hm := Nat.mod_lt m₁.size (by decide : 0 < 8)
        generalize m₁.size % 8 = m at hm
        interval_cases m <;> decide
      split <;> simp
    simpa [hz, hzero] using hx
  exact oneBlockState_injective h₁ h₂ h1

/-- Two states with the same 320-bit squeeze share lanes 0 to 4. -/
theorem lane_eq_of_squeeze320_eq {S T : State} (h : squeeze320 S = squeeze320 T) (x : Fin 5) :
    S.lane x 0 = T.lane x 0 := by
  have hb : ∀ k (hk : k < 40), S.byte k = T.byte k := by
    intro k hk
    rw [← squeeze320_getElem_eq_byte S k hk, ← squeeze320_getElem_eq_byte T k hk]
    simp [h]
  apply UInt64.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro bit hbit
  have hi : 8 * x.val + bit / 8 < 40 := by omega
  have hbyte := hb (8 * x.val + bit / 8) hi
  have hS : S.byte (8 * x.val + bit / 8) =
      (S.lane x 0 >>> UInt64.ofNat (8 * (bit / 8))).toUInt8 := by
    have hq : bit / 8 < 8 := by omega
    generalize bit / 8 = q at hq
    fin_cases x <;> interval_cases q <;> rfl
  have hT : T.byte (8 * x.val + bit / 8) =
      (T.lane x 0 >>> UInt64.ofNat (8 * (bit / 8))).toUInt8 := by
    have hq : bit / 8 < 8 := by omega
    generalize bit / 8 = q at hq
    fin_cases x <;> interval_cases q <;> rfl
  rw [hS, hT] at hbyte
  have hget := congrArg (fun b : UInt8 => b.toBitVec.getLsbD (bit % 8)) hbyte
  have hlt8 : bit % 8 < 8 := by omega
  have heq : 8 * (bit / 8) % 64 + bit % 8 = bit := by omega
  simpa [UInt64.toBitVec_toUInt8, UInt64.toBitVec_shiftRight, hlt8, heq] using hget

/-- At most `2^1280` states share a 320-bit digest. -/
theorem card_squeeze320_fiber_le (T : State) :
    (Finset.univ.filter fun S => squeeze320 S = squeeze320 T).card ≤ 2 ^ 1280 := by
  refine (Finset.card_le_card fun S hS => ?_).trans
    ((card_filter_lanes_le (fun _ y => y ≠ 0) T.lane).trans ?_)
  · have hS := (Finset.mem_filter.1 hS).2
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, fun x y h => ?_⟩
    have hy : y = 0 := not_not.1 h
    subst hy
    exact lane_eq_of_squeeze320_eq hS x
  · have : Fintype.card {p : Fin 5 × Fin 5 // p.2 ≠ 0} = 20 := by decide
    rw [this, ← pow_mul]

/-! ## The bounds -/

/-- With permutation `π` in place of Keccak-f[1600], the one-call game matches SHAKE256/320. -/
theorem shakeOneCallHash_eq (π : State → State) (m : ShortMessage) :
    oneCallHash (fun m : ShortMessage => shakeOneBlockState m.1) squeeze320 π m =
      squeeze320 (Id.run (Internal.spongeAbsorb (fun S => pure (π S)) RATE_256 0x1F
        m.1.size (Internal.laneAt m.1))) := by
  rw [oneCallHash, shakeSpongeAbsorb_of_size_lt (fun S => pure (π S)) m.2, Id.run_pure]

/-- **Collisions of one-block SHAKE256/320 over a random permutation.**

The adversary makes `q` calls to the permutation and its inverse.

It finds two distinct messages below 136 bytes with one digest with chance at most this ratio.

The two hashing calls count in `Q = q + 2`.

Bound: `(Q(Q - 1)/2 * 2^1280 + Q * 2^1088) / (2^1600 - Q)`, near `Q(Q - 1)/2^321 + Q/2^512`.

For `Q ≥ 2^1600` the denominator is zero and the bound is trivial. -/
theorem shake256_320_collisionAdvantage_le
    (adversary : PermComp State (ShortMessage × ShortMessage))
    {q : ℕ} (hq : IsQueryBoundP adversary (·.isRight = true) q) :
    collisionAdvantage (fun m : ShortMessage => shakeOneBlockState m.1) squeeze320
        adversary ≤
      (((q + 2).choose 2 * 2 ^ 1280 + (q + 2) * 2 ^ 1088 : ℕ) : ℝ≥0∞) /
        ((2 ^ 1600 - (q + 2) : ℕ) : ℝ≥0∞) := by
  have h := collisionAdvantage_le (F := 2 ^ 1280) (K := 2 ^ 1088) zeroCapacity squeeze320
    (fun m : ShortMessage => shakeOneBlockState m.1)
    (fun m₁ m₂ h => Subtype.ext (shakeOneBlockState_injective m₁.2 m₂.2 h))
    (fun m => shakeOneBlockState_mem_zeroCapacity m.1) card_zeroCapacity_le
    card_squeeze320_fiber_le adversary hq
  rw [card_state] at h
  exact h

/-- **Preimages of one-block SHAKE256/320 over a random permutation.**

The adversary makes `q` calls to the permutation and its inverse.

It finds a message below 136 bytes with the given digest with chance at most this ratio.

The hashing call counts in `Q = q + 1`.

The ratio is `Q (2^1280 + 2^1088) / (2^1600 - Q)`, about `Q / 2^320 + Q / 2^512`.

For `Q ≥ 2^1600` the denominator is zero and the bound is trivial. -/
theorem shake256_320_preimageAdvantage_le
    (adversary : Vector UInt8 DIGEST_LEN_320 → PermComp State ShortMessage)
    (d : Vector UInt8 DIGEST_LEN_320) {q : ℕ}
    (hq : IsQueryBoundP (adversary d) (·.isRight = true) q) :
    preimageAdvantage (fun m : ShortMessage => shakeOneBlockState m.1) squeeze320
        adversary d ≤
      (((q + 1) * (2 ^ 1280 + 2 ^ 1088) : ℕ) : ℝ≥0∞) / ((2 ^ 1600 - (q + 1) : ℕ) : ℝ≥0∞) := by
  have h := preimageAdvantage_le (F := 2 ^ 1280) (K := 2 ^ 1088) zeroCapacity squeeze320
    (fun m : ShortMessage => shakeOneBlockState m.1)
    (fun m => shakeOneBlockState_mem_zeroCapacity m.1) card_zeroCapacity_le
    card_squeeze320_fiber_le adversary d hq
  rw [card_state] at h
  exact h

end EthLib.Cryptography.Hash.Keccak
